<h1 align="center">Lean Proofs of Two Generalizations of the Brocard–Ramanujan Conjecture</h1>

<p align="center">
  <b>[ <a href="https://arxiv.org/abs/2612.33466">arXiv</a> | <a href="https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000095">Palomar (divisors)</a> | <a href="https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000104">Palomar (Gauss)</a> ]</b>
</p>

`n! + 1` is a square exactly when `n` is 4, 5 or 7 ([previous paper](https://github.com/Tariolle/brocard-ramanujan)). This repository solves two families of equations obtained by removing factors from `n!`.

**Divisor quotients.** Let `T(n)` be the product of the divisors of `n`. For `n ≥ 1` and `Q ∣ T(n)`, **`n!/Q + 1 = y²` has exactly nine solutions `(n, Q, y)`.**

```lean
theorem KihelDivisors.classification (n Q y : ℕ) (hn : 0 < n) (hQ : 0 < Q)
    (hd : Q ∣ ∏ d ∈ n.divisors, d) :
    n.factorial / Q + 1 = y ^ 2 ↔
      (n = 4 ∧ Q = 1 ∧ y = 5) ∨ (n = 4 ∧ Q = 8 ∧ y = 2) ∨
      (n = 5 ∧ Q = 1 ∧ y = 11) ∨ (n = 5 ∧ Q = 5 ∧ y = 5) ∨
      (n = 6 ∧ Q = 2 ∧ y = 19) ∨ (n = 6 ∧ Q = 6 ∧ y = 11) ∨
      (n = 6 ∧ Q = 9 ∧ y = 9) ∨ (n = 7 ∧ Q = 1 ∧ y = 71) ∨
      (n = 8 ∧ Q = 8 ∧ y = 71)
```

**Gauss factorials.** Let `G(n, d)` be the product of the integers from 1 to `n` that are coprime to `d`. For `n ≥ 1` and `d ∣ n`, **`G(n, d) + 1 = y²` has exactly seven solutions `(n, d, y)`.**

```lean
theorem KihelGauss.classification (n d y : ℕ) (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n) :
    (∏ k ∈ Finset.Icc 1 n with k.Coprime d, k) + 1 = y ^ 2 ↔
      (n = 4 ∧ d = 1 ∧ y = 5) ∨ (n = 4 ∧ d = 2 ∧ y = 2) ∨
      (n = 4 ∧ d = 4 ∧ y = 2) ∨ (n = 5 ∧ d = 1 ∧ y = 11) ∨
      (n = 5 ∧ d = 5 ∧ y = 5) ∨ (n = 6 ∧ d = 2 ∧ y = 4) ∨
      (n = 7 ∧ d = 1 ∧ y = 71)
```

## What they solve

| Equation | Special case | Solutions | Lean |
| --- | --- | --- | --- |
| Brocard–Ramanujan, `n! + 1 = y²` | `Q = 1` or `d = 1` | `n = 4, 5, 7` | [`KihelDivisors.brocard`](generalizations/divisors/KihelDivisorsCorollaries.lean#L8) · [`KihelGauss.brocard`](generalizations/gauss/KihelGauss.lean#L39) |
| [Kihel–Luca (2008)](https://doi.org/10.5802/jtnb.631), equation (9): product of the `k ≤ n` that do not divide `n` | `Q = T(n)` | `n = 4, 5` | [`KihelDivisors.kihel_luca_9`](generalizations/divisors/KihelDivisorsCorollaries.lean#L14) |
| [Kihel–Luca (2008)](https://doi.org/10.5802/jtnb.631), equation (10): product of the `k ≤ n` coprime to `n` | `d = n` | `n = 4, 5` | [`KihelGauss.kihel_luca_10`](generalizations/gauss/KihelGauss.lean#L43) |
| Odd double factorials, `(2m−1)!! + 1 = y²` | `d = 2`, `n = 2m` | `3!!, 5!!` | [`KihelGauss.odd_double_factorial`](generalizations/gauss/KihelGauss.lean#L48) |

[Ulas (2012)](https://doi.org/10.1017/S0004972712000512) studied `x!! + A = y²`. [Mingze Gao](https://github.com/JonahGao786/even-double-factorial-brocard) solved the even case for `A = 1` in Lean. Together, the two results show that `x!! + 1` is a square exactly when `x` is 3, 4, 5 or 6.

## How the proofs work

**Bounding `n`.** As in the [Brocard–Ramanujan proof](https://github.com/Tariolle/brocard-ramanujan#how-the-proof-works), a large solution splits the product into two close coprime factors, and OpenAI's spectral height inequality is applied to them in both orientations. Some primes may now be missing from the product, so the proofs use [Hotta's weighted estimates](https://hexagonmath.org/2612.02559v1), which still work when 3 does not divide it.

- *Divisor quotients.* The [weighted bound](generalizations/divisors/original-analytic/KihelDivisorsSpectral.lean#L35), Chebyshev estimates and 800 checked bounds on `lcm(1, …, i)` give [`n < 8,000`](generalizations/divisors/original-analytic/KihelLcmDispatch.lean#L2536).
- *Gauss factorials.* Only the radical `r` of `d` matters. The case `r = 1` is Brocard–Ramanujan, and [even `r > 2` is impossible modulo 4](generalizations/gauss/GaussEven.lean#L69). For `r = 2` the two factors are odd and differ by 2, which needs a [gap-2 version of the bound](generalizations/gauss/GaussSpectral.lean#L15) and gives [`n < 250,000,000`](generalizations/gauss/GaussDoubleLarge.lean#L190). For odd `r ≥ 3`, [congruences](generalizations/gauss/GaussCore.lean#L157) extending Kihel and Luca's Theorem 6 limit the primes dividing `r`, and `n` is below [6,000,000 for `r = 3`](generalizations/gauss/GaussOddLarge.lean#L241) and [350,000 otherwise](generalizations/gauss/GaussOddTight.lean#L218).

**Checking the remaining cases.** Lean's kernel checks every certificate, so the programs that generate them need not be trusted.

- *Divisor quotients.* There are 259,727,825 pairs `(n, Q)` left. Write `T(n)/Q = r s²` with `r` squarefree. One [Farey interval](generalizations/divisors/KihelFareyKernel.lean#L43) excludes a value of `r` for every `s` at once, so 49,978 checks cover all but 70 pairs, which are [checked directly](generalizations/divisors/KihelFareySmall.lean).
- *Gauss factorials.* As in the previous proof, a certificate gives a prime `p ≡ 3 (mod 4)` and a nonzero residue `a` with `G(n, d) + 1 ≡ −a² (mod p)`, which is impossible for a square. For `r = 2`, a filter modulo 4096 first reduces 125,000,000 indices to 13,183,594.

## Verification

Both classifications and their corollaries use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, `native_decide` or extra hypotheses.

| Verification | Lean | Details |
| --- | --- | --- |
| Divisor quotients, component replay | 4.36.0 | [Statement and axioms](generalizations/divisors/verification/CheckKihelFareyLiteral.log) · [All logs](generalizations/divisors/verification) |
| Gauss factorials, component replay | 4.36.0 | [Statements and axioms](generalizations/gauss/verification/check-axioms.log) · [All logs](generalizations/gauss/verification) |
| Divisor quotients, [Palomar Registry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000095) | 4.36.0 | [Self-contained package at `f53303c`](https://github.com/Tariolle/kihel-luca/tree/f53303c93811b0f275d7348f88dce07f2d40792a) |
| Gauss factorials, [Palomar Registry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000104) | 4.36.0 | [Self-contained package at `ef4c64b`](https://github.com/Tariolle/kihel-luca/tree/ef4c64bff8aa3d4ea9351d47e6cb2df40558b24f) |

<details>
<summary>Scope of the checks</summary>

- The two replays were run component by component, not as one build on a single machine. The directory READMEs give the details.
- The two divisor corollaries are proved in [`KihelDivisorsCorollariesCore.lean`](generalizations/divisors/KihelDivisorsCorollariesCore.lean) as consequences of the classification ([log](generalizations/divisors/verification/KihelDivisorsCorollariesCore.log)), then instantiated in [`KihelDivisorsCorollaries.lean`](generalizations/divisors/KihelDivisorsCorollaries.lean).
- Palomar registered version 1 of the divisor-quotient proof on 22 December 2026. It covers the classification and equation (9).
- Palomar registered version 1 of the Gauss proof on 21 December 2026. It covers the classification, equation (10) and the odd double factorials.

</details>

## Reproducing the proofs

The simplest way is to build the self-contained Lake packages. Each branch contains one classification, its generated certificates and all sources other than Mathlib. You need [Elan](https://github.com/leanprover/elan).

```sh
git clone --branch palomar/divisors --single-branch https://github.com/Tariolle/kihel-luca divisors
cd divisors
lake exe cache get
lake build Challenge Solution
```

For the Gauss factorials, use the branch `palomar/gauss` instead. `Challenge.lean` states the theorems and `Solution.lean` proves them.

<details>
<summary>Replaying from the certificate generators</summary>

The sources on `main` regenerate the certificates before checking them. They use Linux, [Lean 4.36.0](https://github.com/leanprover/lean4/commit/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), [Mathlib 4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and the [Brocard–Ramanujan package at `0648262`](https://github.com/Tariolle/brocard-ramanujan/tree/064826230832ae3fdbad50cc0b242df1a528839b).

- **Divisor quotients:** follow [`generalizations/divisors/README.md`](generalizations/divisors/README.md).
- **Gauss factorials:** follow [`generalizations/gauss/README.md`](generalizations/gauss/README.md). The script `replay_local.sh` expects the repository to be checked out at commit [`927929b`](https://github.com/Tariolle/kihel-luca/tree/927929b7a62949cc539679772aafe18cdd0842fc), with the Gauss directory copied into it.

The directories also contain the SHA-256 manifests of the [Zenodo archive](https://doi.org/10.5281/zenodo.25448144). On Linux or macOS, check them from the repository root.

```sh
(cd generalizations/divisors && sha256sum -c SHA256SUMS.txt)
(cd generalizations/gauss && sha256sum -c SHA256SUMS.txt)
```

</details>

## Additional material

[`equation-9/`](equation-9) and [`equation-10/`](equation-10) contain the earlier standalone proofs of Kihel and Luca's two equations, each with a finite check up to `n < 1,000,000` ([Zenodo](https://doi.org/10.5281/zenodo.25425632)). To replay them on Linux, run:

```sh
bash equation-9/replay9.sh /tmp/kihel-replay9 2
bash equation-10/replay10.sh
```

## Citation

```bibtex
@misc{tariolle2026generalizations,
  title  = {{Lean} Proofs of Two Generalizations of the {Brocard-Ramanujan} Conjecture},
  author = {Florent Tariolle},
  year   = {2026},
  eprint = {2612.33466},
  archivePrefix = {arXiv},
  primaryClass = {math.NT},
  url    = {https://arxiv.org/abs/2612.33466}
}
```

## License

Released under [Apache 2.0](LICENSE). [NOTICE.md](NOTICE.md) lists the adapted sources, including OpenAI's Lean library and [Javier Cobos del Álamo's `lean-matveev-theorem`](https://github.com/jcobosmeta/lean-matveev-theorem).
