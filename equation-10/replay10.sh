#!/usr/bin/env bash
# Clean independent replay of equation (10). Nothing is uploaded or pushed.
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
pin=064826230832ae3fdbad50cc0b242df1a528839b
want_cert=542931eedbbbbeb7b804ea2b875085d6a8b788840674bf1bdc8f125de8c63671
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
git init -q upstream
git -C upstream fetch --quiet --depth=1 https://github.com/Tariolle/brocard-ramanujan.git "$pin"
git -C upstream checkout --quiet --detach FETCH_HEAD
test "$(git -C upstream rev-parse HEAD)" = "$pin"
test "$(cat upstream/lean-toolchain)" = 'leanprover/lean4:v4.36.0'
python3 - "$here/lean-stage/manifest-palomar.json" upstream/lake-manifest.json <<'PY'
import json, sys
with open(sys.argv[1]) as expected, open(sys.argv[2]) as actual:
    assert json.load(actual) == json.load(expected), 'Palomar manifest mismatch'
PY
mkdir app
cp "$here/generate_lean.py" app/
mkdir app/lean-app
cp -- "$here/lean-app/"*.lean app/lean-app/
if [[ -f "$here/certificate.bin.gz" ]]; then
  gzip -dc "$here/certificate.bin.gz" > app/certificate.bin
else
  "${CXX:-c++}" -O3 -std=c++17 -Wall -Wextra -Werror "$here/generate.cpp" -o app/generate
  app/generate app/certificate.bin
fi
test "$(sha256sum app/certificate.bin | cut -d' ' -f1)" = "$want_cert"
python3 app/generate_lean.py --fast
(cd app/lean-app && sha256sum -c "$here/generated_lean_SHA256SUMS.txt" >/dev/null)
cp -R app/lean-app/. upstream/
cd upstream
lean --version
cat >> lakefile.toml <<'LAKE'

[[lean_lib]]
name = "KihelLuca10"
globs = ["KihelLuca10","CheckKihelLuca10","KihelAssembly","KihelBound","KihelFastAssembly","KihelFastFinite","KihelBranches","KihelCheby","KihelCover","KihelExceptions","KihelFactorialCache","KihelFiniteTest","KihelHeight","KihelLarge","KihelMass","KihelNonResidue","KihelReduced","KihelSieveProduct","KihelTotient","KihelWeights","KihelSpectral","KihelGenerated.+"]
LAKE
lake exe cache get
lake build KihelLuca10
lake env lean CheckKihelLuca10.lean | tee check-axioms.log
grep -F "depends on axioms: [propext, Classical.choice, Quot.sound]" check-axioms.log
