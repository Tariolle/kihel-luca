#!/usr/bin/env bash
# Clean or resumable proof replay (Linux, Elan, Git, Python 3.11+).
# Reads one public pinned dependency; does not push or upload anything.
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
pin=064826230832ae3fdbad50cc0b242df1a528839b
mathlib=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
want_cert=7bc51abc42ab766f62066090889ff3f1c40548082c1bfa47e07da293604eb727
if [[ $# -ge 1 ]]; then
  mkdir -p -- "$1"
  work=$(CDPATH= cd -- "$1" && pwd)
else
  work=$(mktemp -d)
fi
jobs=${2:-1}
up=$work/upstream
cert=$work/certificate9.bin
cover=$work/cover
echo "Replay working directory (retained for logs and resume): $work"
if [[ ! -e "$up/.git" ]]; then
  git init -q "$up"
fi
# A failed first fetch leaves a repository without a checked-out commit.
if ! git -C "$up" rev-parse --verify --quiet 'HEAD^{commit}' >/dev/null; then
  git -C "$up" fetch --quiet --depth=1 https://github.com/Tariolle/brocard-ramanujan.git "$pin"
  git -C "$up" checkout --quiet --detach "$pin"
fi
test "$(git -C "$up" rev-parse HEAD)" = "$pin"
test -z "$(git -C "$up" status --porcelain --untracked-files=no)"
test "$(cat "$up/lean-toolchain")" = 'leanprover/lean4:v4.36.0'
python3 - "$up/lake-manifest.json" "$mathlib" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    pkg = next(p for p in json.load(f)['packages'] if p['name'] == 'mathlib')
if pkg['rev'] != sys.argv[2]:
    raise SystemExit(f"Unexpected Mathlib revision {pkg['rev']}")
PY
if [[ -f "$here/certificate9.bin" ]]; then
  cp "$here/certificate9.bin" "$cert"
elif [[ ! -f "$cert" ]]; then
  PYTHONPATH="$here" python3 - "$cert" <<'PY'
import sys
from pathlib import Path
from certificate9 import generate, verify
data = generate()
if verify(data) != 999997:
    raise SystemExit("Unexpected number of certificate exclusions")
if data.itemsize != 4:
    raise SystemExit("Expected 32-bit certificate words")
if sys.byteorder != 'little': data.byteswap()
Path(sys.argv[1]).write_bytes(data.tobytes())
PY
fi
printf '%s  %s\n' "$want_cert" "$cert" | sha256sum -c -
cd "$up"
lean --version
lake exe cache get
# PrimeBook plus the verified global spectral result required by the two local files.
lake build +PrimeBook:olean \
  +OAI.NumberTheory.Beal.SpectralBound.Inequality:olean \
  +OAI.NumberTheory.Beal.Cyclic.LocalEstimate:olean \
  +OAI.NumberTheory.Beal.Cyclic.Bridge:olean
lake env python3 "$here/run_replay9.py" "$cert" "$cover" --jobs "$jobs" --shard 4096
cp "$here/KihelLuca9Analytic.lean" "$here/KihelLuca9Statement.lean" "$here/KihelLuca9.lean" "$cover/"
cat > "$cover/CheckKihelLuca9.lean" <<'LEAN'
import KihelLuca9
open scoped BigOperators
example {n y : ℕ} (hn : 0 < n) :
    (∏ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d ∣ n), d) + 1 = y^2 ↔
      (n = 4 ∧ y = 2) ∨ (n = 5 ∧ y = 5) :=
  KihelLuca9.eq9 hn
#check @KihelLuca9.eq9
#print axioms KihelLuca9.eq9
LEAN
# Use the fixed upstream environment while putting our replay's local .olean first.
lake env bash -c '
  set -euo pipefail
  cd -- "$1"
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  lean -o KihelLuca9Analytic.olean KihelLuca9Analytic.lean 2>&1 | tee KihelLuca9Analytic.log
  lean -o KihelLuca9Statement.olean KihelLuca9Statement.lean 2>&1 | tee KihelLuca9Statement.log
  lean -o KihelLuca9.olean KihelLuca9.lean 2>&1 | tee KihelLuca9.log
  lean CheckKihelLuca9.lean 2>&1 | tee CheckKihelLuca9.log
  grep -F "depends on axioms: [propext, Classical.choice, Quot.sound]" CheckKihelLuca9.log
' bash "$cover"
