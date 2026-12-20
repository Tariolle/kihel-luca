# Gauss factorials — checked Lean sources and replay

The exact theorem and its three named corollaries were imported independently
and checked by Lean v4.36.0. Their precise signatures and axiom lists are
in verification/check-axioms.log. The only reported axioms are propext,
Classical.choice and Quot.sound. No native reduction or supplemental axiom
is used. No public deposit or registration is implied by this archive.

The Kihel input commit is 927929b7a62949cc539679772aafe18cdd0842fc.
Use this archive under generalizations/gauss of that checkout.
The Brocard/spectral pin is 064826230832ae3fdbad50cc0b242df1a528839b.
Lean v4.36.0 compiler commit: 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
Mathlib pin: fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

To reproduce in a fresh directory, check out the Kihel input commit above,
extract this package into that checkout's `generalizations/gauss`, and run
`GAUSS_JOBS=2 bash replay_local.sh` with Elan, Python 3 and a C++17 compiler.
If needed first run `elan toolchain install leanprover/lean4:v4.36.0`.
This regenerates the exact finite certificate inputs and then compiles all Lean
shards, including the tail. It does not need artifacts from another machine.
An existing pinned dependency checkout may be selected with GAUSS_PALOMAR.
In the checked run, the VM built double lots 0–399 and independently
replayed the Lean proof bodies of lots 400–476 returned by a manual Windows
run, using freshly rebuilt trusted Init imports. It then rebuilt the tail
aggregate from source, assembled the full cover, and compiled the final
module and separate literal-check file in Lean on Linux. No Windows trust is
required. The complete proof can alternatively be regenerated on one host;
that all-in-one script is the component-by-component replay recipe.
Use a smaller GAUSS_JOBS on memory-constrained environments. Use
bash replay_local.sh analytic for the static steps only.
The optional LP search is not part of proof replay; all selected floor weights
are certified by Lean and the numerical inequalities are kernel-checked.

The two C++ inputs have reproducible hashes in certificate.sha256. The
guarded archive here does not contain binary proofs or raw certificate blobs.
This package concerns only the Gauss proof, not the separate divisors
mission and not a manuscript change. proof.md gives the
mathematical reduction and finite replay scope.
