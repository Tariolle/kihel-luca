#!/usr/bin/env bash
# The only writable work tree is this Gauss lane. No push, checkout on the user's
# worktree, remote publication or compiler-trusted finite check is needed.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
kihel_pin=927929b7a62949cc539679772aafe18cdd0842fc
pal_pin=064826230832ae3fdbad50cc0b242df1a528839b
math_pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
repo=$(git rev-parse --show-toplevel)
test "$(git -C "$repo" rev-parse HEAD)" = "$kihel_pin"
test -d "$repo/equation-10/lean-app"
mkdir -p .build/olean .build/olean/BrocardKernel
pal=${GAUSS_PALOMAR:-"$here/.build/palomar"}
if [[ ! -d "$pal/.git" ]]; then
    test "$pal" = "$here/.build/palomar"
    git init -q "$pal"
    git -C "$pal" fetch -q --depth=1 https://github.com/Tariolle/brocard-ramanujan.git "$pal_pin"
    git -C "$pal" checkout -q --detach FETCH_HEAD
fi
test "$(git -C "$pal" rev-parse HEAD)" = "$pal_pin"
test "$(cat "$pal/lean-toolchain")" = leanprover/lean4:v4.36.0
if [[ "$pal" == "$here/.build/palomar" ]]; then
    (cd "$pal"; lake exe cache get; lake build LowJets HeightBridge PrimeBook OAI.NumberTheory.Beal.Cyclic.Bridge OAI.NumberTheory.Beal.Cyclic.LocalEstimate OAI.NumberTheory.Beal.SpectralBound.Inequality)
fi
test "$(git -C "$pal/.lake/packages/mathlib" rev-parse HEAD)" = "$math_pin"
lean=${GAUSS_LEAN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
test -x "$lean"
"$lean" --version | tee .build/version.log
grep -F 'version 4.36.0' .build/version.log
grep -F '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' .build/version.log
export LEAN_PATH="$here/.build/olean:$pal/.lake/build/lib/lean:$(find "$pal/.lake/packages" -path '*/build/lib/lean' -type d | paste -sd:)"
for name in KihelReduced KihelBranches KihelNonResidue KihelWeights KihelHeight KihelSpectral KihelCheby KihelMass KihelTotient KihelFactorialCache KihelSieveProduct KihelCover; do
    "$lean" -s 65536 -R "$repo/equation-10/lean-app" -o ".build/olean/$name.olean" "$repo/equation-10/lean-app/$name.lean" 2>&1 | tee ".build/$name.log"
done
for name in GaussPackedCheck GaussFactorialSums GaussProfile GaussCore GaussGapTwo GaussSpectral GaussEven GaussOddLarge GaussDoubleSieve GaussDoubleLarge GaussSmallPrime GaussPrimeWitness GaussFastJump GaussOddSieve GaussOddFast GaussThreeSieve GaussOddProfile GaussOddTight GaussOddKept GaussAssembly GaussCorollaries GaussReducedAssembly GaussKernelOdd GaussKernelOddSound GaussKernelDouble GaussKernelDoubleSound GaussDoubleJoin; do
    "$lean" -s 65536 -R "$here" -o ".build/olean/$name.olean" "$name.lean" 2>&1 | tee ".build/$name.log"
done
if [[ "${1:-}" == analytic ]]; then
    exit 0
fi
g++ -O3 -Wall -Wextra -Werror -std=c++17 odd_double.cpp -o .build/odd-double
g++ -O3 -Wall -Wextra -Werror -std=c++17 odd_gauss.cpp -o .build/odd-gauss
if [[ ! -f .build/double-certificate.bin ]]; then
    .build/odd-double generate 250000000 .build/double-certificate.tmp
    mv .build/double-certificate.tmp .build/double-certificate.bin
fi
if [[ ! -f .build/odd-certificate.bin ]]; then
    .build/odd-gauss generate 1000000 .build/odd-certificate.tmp
    mv .build/odd-certificate.tmp .build/odd-certificate.bin
fi
sha256sum -c certificate.sha256
.build/odd-double verify 250000000 .build/double-certificate.bin | tee .build/double-check.log
.build/odd-gauss verify 1000000 .build/odd-certificate.bin | tee .build/odd-check.log
python3 generate_double_lean.py .build/double-certificate.bin .build/double-full --jump --shard-blocks 64
python3 generate_double_prefix.py .build/double-full 192
python3 generate_double_kernel.py .build/double-full .build/double-kernel-mid --first 192 --stop 400 --aggregate Middle
python3 generate_double_kernel.py .build/double-full .build/double-kernel-tail --first 400 --stop 477 --aggregate Tail
python3 generate_double_assembly.py .build/double-full/GaussDoubleGenerated/Prefix192.lean .build/double-kernel-mid/GaussDoubleKernelGenerated/Middle.lean .build/double-kernel-tail/GaussDoubleKernelGenerated/Tail.lean .build/GaussDoubleAssembled.generated.lean
cmp GaussDoubleAssembled.lean .build/GaussDoubleAssembled.generated.lean
python3 generate_odd_lean.py .build/odd-certificate.bin .build/odd-full --stride 4 --skip-main
python3 generate_kept_lean.py .build/odd-certificate.bin .build/odd-full
python3 generate_kernel_coverage.py .build/odd-full .build/odd-kernel-full
jobs=${GAUSS_JOBS:-2}
threads=${GAUSS_LEAN_THREADS:-1}
python3 replay_generated.py .build/double-full GaussDoubleGenerated --olean .build/double-olean --shared "$pal" --lean "$lean" --jobs "$jobs" --lean-threads "$threads" --max-shards 192 | tee .build/double-prefix192-replay.log
env LEAN_PATH="$here/.build/double-olean:$LEAN_PATH" "$lean" -j "$threads" -s 65536 -R .build/double-full -o .build/double-olean/GaussDoubleGenerated/Prefix192.olean .build/double-full/GaussDoubleGenerated/Prefix192.lean 2>&1 | tee .build/double-prefix192-aggregate.log
for half in mid tail; do
    python3 replay_generated.py ".build/double-kernel-$half" GaussDoubleKernelGenerated --olean ".build/double-kernel-$half-olean" --shared "$pal" --lean "$lean" --jobs "$jobs" --lean-threads "$threads" --lean-memory 1200 | tee ".build/double-kernel-$half-standalone.log"
done
python3 merge_verified_double_roots.py .build/double-kernel-mid-olean .build/double-kernel-tail-olean .build/double-kernel-combined
for phase in snapshot factor early-three three; do
    python3 replay_generated.py .build/odd-full GaussOddGenerated --olean .build/odd-olean --shared "$pal" --lean "$lean" --jobs "$jobs" --lean-threads "$threads" --phase "$phase" | tee ".build/odd-$phase-replay.log"
done
for phase in snapshot kept; do
    python3 replay_generated.py .build/odd-kernel-full GaussOddKernelGenerated --olean .build/odd-kernel-olean --shared "$pal" --lean "$lean" --jobs "$jobs" --lean-threads "$threads" --phase "$phase" --lean-memory 1200 | tee ".build/odd-kernel-$phase.log"
done
for f in BrocardKernel/Base KernelSound BrocardKernel/Part{00..40} BrocardKernel/Certificate KernelSmall LargeReduce BrocardEndpoint Conditional BrocardBound Erdos398Pure; do
    "$lean" -s 65536 -R "$pal" -o ".build/olean/$f.olean" "$pal/$f.lean" 2>&1 | tee ".build/${f//\//-}.log"
done
export LEAN_PATH="$here/.build/double-olean:$here/.build/double-kernel-combined:$here/.build/odd-olean:$here/.build/odd-kernel-olean:$LEAN_PATH"
"$lean" -j "$threads" -s 65536 -R .build/odd-kernel-full -o .build/odd-kernel-olean/GaussOddKernelGenerated/Compatibility.olean .build/odd-kernel-full/GaussOddKernelGenerated/Compatibility.lean 2>&1 | tee .build/odd-kernel-compatibility.log
"$lean" -j "$threads" -s 65536 -R "$here" -o .build/olean/GaussOddSolved.olean GaussOddSolved.lean 2>&1 | tee .build/GaussOddSolved.log
"$lean" -j "$threads" -s 65536 -R "$here" -o .build/olean/GaussDoubleAssembled.olean GaussDoubleAssembled.lean 2>&1 | tee .build/GaussDoubleAssembled.log
"$lean" -s 65536 -R "$here" -o .build/olean/KihelGauss.olean KihelGauss.lean 2>&1 | tee .build/KihelGauss.log
"$lean" -s 65536 -R "$here" CheckKihelGauss.lean 2>&1 | tee .build/check-axioms.log
grep -F 'KihelGauss.classification' .build/check-axioms.log
if grep -E 'sorryAx|ofReduceBool|admit' .build/check-axioms.log; then exit 1; fi
for name in classification brocard kihel_luca_10 odd_double_factorial; do
    grep -Fx "'KihelGauss.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" .build/check-axioms.log
done
