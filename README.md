# Two product-square equations of Kihel and Luca

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25425632.svg)](https://doi.org/10.5281/zenodo.25425632)

Lean formalizations for equations (9) and (10) of O. Kihel and F. Luca, [*Variants of the Brocard-Ramanujan equation* (2008), p. 362](https://www.numdam.org/item/10.5802/jtnb.631.pdf#page=11). Both ask when a product of positive integers, plus one, is a square. The two products are different.

| Equation | Product P(n) | Lean theorem |
| --- | --- | --- |
| (9), nondivisors | Multiply the integers k with 1 ≤ k ≤ n and k not dividing n. | [`KihelLuca9.eq9`](equation-9/KihelLuca9.lean) |
| (10), reduced residues | Multiply the integers k with 1 ≤ k ≤ n and gcd(k,n) = 1. | [`KihelLuca.equation10`](equation-10/lean-app/KihelLuca10.lean) |

For each equation, if n > 0 and y is a natural number, P(n) + 1 = y² if and only if (n,y) = (4,2) or (5,5). At n = 1, the product is 1 in both equations, so neither has a solution.

## What Lean checks

Each proof derives an explicit bound using a checked spectral-height inequality and checks the remaining cases with a deterministic certificate. Neither proof assumes ABC or Beal's conjecture.

- **(9):** With D the product of the positive divisors of n, a solution would imply D(n! + D) = (Dy)². The finite checker uses modular nonsquareness of that expression on 8 ≤ n < 1,000,000; smaller n are checked separately.
- **(10):** The finite checker uses modular nonsquareness of P(n) + 1 on 1 ≤ n < 1,000,000 when a candidate is not one of the two solutions. The analytic estimate treats the powers of 3 separately, with explicit witnesses for 3¹³ and 3¹⁴. See the [proof notes](equation-10/preuve.md) for a related argument using classical prime bounds.

Verification logs: [(9)](equation-9/verification_lean.txt), [(10)](equation-10/verification_lean.txt). Both public theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. The finite checks use Lean kernel evaluation, not `native_decide`. An external generator makes the candidate certificate, but the proof rechecks its validity and coverage.

## Reproduce

On Linux with Git, Elan, Python 3.11+, and a C++17 compiler:

```sh
bash equation-9/replay9.sh /tmp/kihel-replay9 2
bash equation-10/replay10.sh
```

The first command accepts a working directory and worker count. Use an empty directory for independent replay; the script retains logs and can resume in the same directory. The second runs in a temporary directory. Both use Lean 4.36.0 (611c117b), Mathlib v4.36.0 (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) and the [pinned Brocard Palomar sources](https://github.com/Tariolle/brocard-ramanujan/tree/064826230832ae3fdbad50cc0b242df1a528839b). The theorem and kernel certificate replays were checked with those inputs, using direct Lean orchestration. The convenience shell entry points are rebuild recipes, not claims of a second full clean rebuild through those wrappers. See [the (10) reproduction notes](equation-10/README_Lean.md).

Raw certificate SHA-256 (generated locally, not stored in Git):

```text
(9)  7bc51abc42ab766f62066090889ff3f1c40548082c1bfa47e07da293604eb727
(10) 542931eedbbbbeb7b804ea2b875085d6a8b788840674bf1bdc8f125de8c63671
```

Use `sha256sum -c SHA256SUMS` to check the checked-in source files and logs. See [source provenance](NOTICE.md) for attribution and dependency licenses.

## Contributions

Florent Tariolle selected the two equations, initiated the project, and directed the proof and verification work. Multiple AI agents assisted with the arguments, Lean formalization, and cross-checks. The source and method attributions are listed in [NOTICE.md](NOTICE.md).

## License

The original work in this repository is licensed under the [Apache License, Version 2.0](LICENSE). See [NOTICE.md](NOTICE.md) for third-party attributions and license terms.
