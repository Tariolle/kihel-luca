#!/usr/bin/env bash
# This exact wrapper requires pre-existing, verified Mathlib/OAI/analytic prerequisites.
# It compiles only the private bridge, dispatcher (if necessary), and exact test.
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
orig=$(CDPATH= cd -- "${1:?original divisors source}" && pwd)
pal=$(CDPATH= cd -- "${2:?pinned Palomar checkout}" && pwd)
mathout=$(CDPATH= cd -- "${3:?isolated olean directory containing KihelDivisorsBound and KihelDivisorsLog}" && pwd)
lean=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
mem=${JOIN_MEMORY:-3500}
core=${FAREY_BUILD:-"$here/.build"}
cut=${CUTOFF_CORE_BUILD:-"$here/.cutoff-core"}
out=${FAREY_JOIN_OUT:-"$here/.literal"}
cd "$here"
test "$(git -C "$pal" rev-parse HEAD)" = '064826230832ae3fdbad50cc0b242df1a528839b'
test "$(git -C "$pal/.lake/packages/mathlib" rev-parse HEAD)" = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
"$lean" --version | grep '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
test -s "$core/olean/KihelFareyFinite.olean"
test -s "$cut/olean/Threshold780.olean"
test -s "$mathout/KihelDivisorsBound.olean"
test -s "$mathout/KihelDivisorsLog.olean"
mkdir -p "$out/src" "$out/olean" "$out/log"
export LEAN_PATH="$out/olean:$core/olean:$cut/olean:$mathout:$pal/.lake/build/lib/lean:$(find "$pal/.lake/packages" -path '*/build/lib/lean' -type d | paste -sd:)"
cp -- "$orig/KihelLcmDispatch.lean" "$out/src/KihelLcmDispatch.lean"
lean_module() {
  local n=$1 source=$2
  "$lean" -j 1 -M "$mem" -s 65536 -R "$(dirname "$source")" -o "$out/olean/$n.olean" "$source" 2>&1 | tee "$out/log/$n.log"
}
lean_module KihelLcmDispatch "$out/src/KihelLcmDispatch.lean"
lean_module KihelFareyIdentities "$here/KihelFareyIdentities.lean"
lean_module KihelFareyLiteral "$here/KihelFareyLiteral.lean"
"$lean" -j 1 -M "$mem" -s 65536 -R "$here" "$here/CheckKihelFareyLiteral.lean" 2>&1 | tee "$out/log/CheckKihelFareyLiteral.log"
if grep -E 'sorryAx|ofReduceBool|error:' "$out"/log/*.log; then exit 1; fi
grep -Fx "'KihelDivisors.classification' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/log/CheckKihelFareyLiteral.log"
