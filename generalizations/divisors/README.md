# Kihel–Luca quotient proof: exact Farey finite certificate

Private research delivery; no publication is implied. Toolchain: Lean 4.36.0
commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. Mathlib pin
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Brocard/spectral pin
064826230832ae3fdbad50cc0b242df1a528839b. Kihel input commit
927929b7a62949cc539679772aafe18cdd0842fc.

The exact unbounded `KihelDivisors.classification` and its separate
literal type-check compiled with only propext, Classical.choice and Quot.sound.
Its two parts are the unchanged analytic cutoff and the new finite verifier.
See verification/CheckKihelFareyLiteral.log for the literal statement.


Private Dot VM work only. The original source and analytic cutoff are not modified.

For `Q | T(n)`, set `R = T(n)/Q`, `F = n!/T(n)`. Factor `T(n)` and write `R = r s²`, where `r` is a product of distinct listed primes and `s ≤ S = floor(sqrt(T(n)))`. For `D = F r`, a square would put `y/s` strictly above `sqrt(D)` and at most `sqrt(D+1)`. A certificate gives `a/b < c/d` with `bc - ad = 1`, `b + d > S`, and `a² ≤ D b²`, `(D+1)d² < c²`. Every rational strictly inside that interval has denominator at least `b+d`. Thus one certificate excludes an entire squarefree core, without enumerating any exponent inside its square part. No reliance on approximation accuracy is required: the kernel checks all inequalities as exact integer comparisons. A seeded Newton iteration only compresses numerals and is not assumed correct. Small exceptional brackets at indices 9, 10 and 12 use Core exact square checks.

Example benchmark through the full local finite claim, one pinned Lean process per index with already compiled shared anchors: n=1540 in 0.420 s (54,925 admissible Q, formerly a 1,099-module split); n=4620 in 1.571 s; n=5460 in 2.151 s (each of the latter replaces 19,140,625 raw possibilities). The further compressed witness format compiled n=4620 in 0.951 s and n=5460 in 1.118 s on the same VM. Benchmark logs precede the later straightforward trial-division optimization. No wall-time comparison is asserted against an unrun old full replay for those two points. The existing sparse replay's 19-index 1541–1559 batch took 54.653 s; the old logs contain no exact comparable elapsed time for n=1540 itself.

## Replay on Linux with no Mathlib (finite part)

Required: Python 3 and Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The script defaults to Elan's pinned Lean path; override with `--lean /path/to/lean`. It uses one checking process with a 1080 MiB internal limit by default, generates deterministic interval/group modules, and assembles a complete finite statement over Core definitions. `--build` controls the isolated output tree.

```
# Smoke: new proof covers 9 through 39 (also compiles the <=8 proof)
python3 replay_farey.py --lo 9 --hi 39 --build .smoke --batch 10 --memory 1080
# Exact range 1<=n<8000
python3 replay_farey.py --lo 9 --hi 7999 --batch 10 --memory 1080
```

Run the same second command to resume. Each module is accepted only with its compiled facets and the exact fingerprint of sources/toolchain/dependencies, after each theorem's axiom report passed. The compiler retains its normal trust level; all large checks use `decide +kernel`. An archived stamp is a local replay cache, not a proof replacement: regenerate from source or recheck compiled proof bodies with the pinned kernel when receiving untrusted artifacts.

## Reproduce the checked split

`python3 replay_farey_parallel.py --lo 9 --hi 7999 --batch 10 --memory 1080 --jobs 2`
regenerates all exact finite checks and uses the pinned kernel; it can also run
with `--jobs 1` for lower memory. Cached shards and the final aggregates are
verified by their own source checks, not by an external numerical claim.
`stage_cutoff_core.py` independently rebuilds the original 800 arithmetic
comparisons. For the analytic step, build the exact pinned original repository
inputs (see original-analytic, where supplied) and pass their output to
`bash replay_farey_join.sh <original-analytic> <pinned-palomar> <analytic-olean>`.
On hosts where the old non-module import graph exceeds the memory budget, use
`python3 moduleize_analytic_join.py <original-analytic> <pinned-kihel/equation-10/lean-app> <pinned-palomar>`.
This was the checked path used here. It places only compatibility wrappers in a
separate directory and re-elaborates them with modern Lean module storage;
the mathematical proof text and original repository are unchanged. The analytic
object closure must already be in `<original-analytic>/analytic-deps/olean`.
The unpacked pinned archives on the checking VM were compared byte-for-byte
against the exact public pinned archives (see verification/verified-source-pins.log).
This archive does not redistribute Mathlib, OAI, generated binary proofs or
raw runtime caches. The logs are the assembled, component-by-component replay.
