# Lean Proofs of Two Generalizations of the Brocard–Ramanujan Conjecture

[![DOI (Generalizations v2.0.0)](https://zenodo.org/badge/DOI/10.5281/zenodo.25448144.svg)](https://doi.org/10.5281/zenodo.25448144)
[![DOI (Equations 9–10)](https://zenodo.org/badge/DOI/10.5281/zenodo.25425632.svg)](https://doi.org/10.5281/zenodo.25425632)

**Paper:** [PDF](notes/brocard-generalizations.pdf) · [LaTeX source](notes/brocard-generalizations.tex) · [Bibliography](notes/brocard-generalizations.bib)

Unconditional, kernel-checked Lean 4 classifications for two two-parameter generalizations of the Brocard–Ramanujan conjecture that resolve equations (9) and (10) of O. Kihel and F. Luca, [*Variants of the Brocard–Ramanujan equation* (2008), p. 362](https://www.numdam.org/item/10.5802/jtnb.631.pdf#page=11), as well as the odd double-factorial equation $(2m-1)!! + 1 = y^2$ (M. Ulas, 2012), together with the earlier standalone formalizations of equations (9) and (10).

## Main results

| Family | Equation | Complete solution set | Lean theorem | Verification log |
| --- | --- | --- | --- | --- |
| **Factorial divisor quotients** | $\frac{n!}{Q} + 1 = y^2$, $n \ge 1$, $Q \mid T(n) := \prod_{d \mid n} d$ | $(4,1,5),\,(4,8,2),\,(5,1,11),\,(5,5,5),\,(6,2,19),\,(6,6,11),\,(6,9,9),\,(7,1,71),\,(8,8,71)$ | [`KihelDivisors.classification`](generalizations/divisors/KihelFareyLiteral.lean) | [`CheckKihelFareyLiteral.log`](generalizations/divisors/verification/CheckKihelFareyLiteral.log) |
| **Gauss factorials** | $G(n,d) + 1 = y^2$, $n \ge 1$, $d \mid n$, $G(n,d) := \prod_{\substack{1 \le k \le n \\ \gcd(k,d)=1}} k$ | $(4,1,5),\,(4,2,2),\,(4,4,2),\,(5,1,11),\,(5,5,5),\,(6,2,4),\,(7,1,71)$ | [`KihelGauss.classification`](generalizations/gauss/KihelGauss.lean) | [`check-axioms.log`](generalizations/gauss/verification/check-axioms.log) |
| **Kihel–Luca (9)** (standalone) | $\bigl(\prod_{1 \le k \le n,\, k \nmid n} k\bigr) + 1 = y^2$, $n \ge 1$ | $(4,2),\,(5,5)$ | [`KihelLuca9.eq9`](equation-9/KihelLuca9.lean) | [`equation-9/verification_lean.txt`](equation-9/verification_lean.txt) |
| **Kihel–Luca (10)** (standalone) | $G(n,n) + 1 = y^2$, $n \ge 1$ | $(4,2),\,(5,5)$ | [`KihelLuca.equation10`](equation-10/lean-app/KihelLuca10.lean) | [`equation-10/verification_lean.txt`](equation-10/verification_lean.txt) |

### Specializations and corollaries

- From **`KihelGauss.classification`** (kernel-verified in [`KihelGauss.lean`](generalizations/gauss/KihelGauss.lean) and [`check-axioms.log`](generalizations/gauss/verification/check-axioms.log)):
  - `KihelGauss.brocard` ($d = 1$): $n! + 1 = y^2 \iff (n,y) \in \{(4,5),(5,11),(7,71)\}$ (importing the pinned Brocard–Ramanujan proof).
  - `KihelGauss.kihel_luca_10` ($d = n$): $G(n,n) + 1 = y^2 \iff (n,y) \in \{(4,2),(5,5)\}$.
  - `KihelGauss.odd_double_factorial` ($d = 2$, $n$ even): $(n-1)!! + 1 = y^2 \iff (n,y) \in \{(4,2),(6,4)\}$.
- From **`KihelDivisors.classification`** (specialization lemmas verified in [`KihelDivisorsCorollariesCore.lean`](generalizations/divisors/KihelDivisorsCorollariesCore.lean) / [`KihelDivisorsCorollariesCore.log`](generalizations/divisors/verification/KihelDivisorsCorollariesCore.log), instantiated in [`KihelDivisorsCorollaries.lean`](generalizations/divisors/KihelDivisorsCorollaries.lean)):
  - `KihelDivisors.brocard` ($Q = 1$): $n! + 1 = y^2 \iff (n,y) \in \{(4,5),(5,11),(7,71)\}$.
  - `KihelDivisors.kihel_luca_9` ($Q = T(n)$): $\bigl(\prod_{1 \le k \le n,\, k \nmid n} k\bigr) + 1 = y^2 \iff (n,y) \in \{(4,2),(5,5)\}$.

## What Lean checks

Every proof is **unconditional** (no *abc* or Beal conjecture) and depends solely on the three standard axioms `[propext, Classical.choice, Quot.sound]`, with no `sorry`, no `native_decide`, and no extra axioms. All large finite checks use Lean kernel evaluation (`decide +kernel`).

- **`generalizations/divisors/` (Factorial divisor quotients):**
  - *Analytic cutoff ($n < 8000$):* Combines the weighted $q = 13/4$ spectral-height inequality with explicit Chebyshev bounds for $n \ge 40\,000$ and 800 kernel-checked `lcm` bit-length inequalities covering $8000 \le n < 40\,000$.
  - *Finite verification ($1 \le n < 8000$):* Writing $U = T(n)/Q = r s^2$ with $r$ squarefree and $F(n) = n!/T(n)$, a single exact Farey-interval witness $a/b < c/d$ ($cb - ad = 1$, $b + d > \lfloor \sqrt{T(n)} \rfloor$, $a^2 \le F(n) r b^2$, $(F(n)r + 1)d^2 < c^2$) excludes an entire squarefree core $r$ for all $s$ simultaneously (`KihelFareyKernel.lean`). Across $1 \le n < 8000$, $49\,978$ core checks exclude $259\,727\,755$ pairs and direct square checks cover the remaining $70$ pairs ($n \le 10$ or $n = 12$).
- **`generalizations/gauss/` (Gauss factorials):**
  - Reduces $G(n, d) = G(n, \operatorname{rad}(d))$ to $r = \operatorname{rad}(d)$: even $r > 2$ is ruled out modulo $4$; $r = 1$ imports the pinned Brocard theorem.
  - *Gap-2 branch ($r = 2$, odd double factorials):* Formalizes the gap-2 spectral-height specialization (`GaussGapTwo.lean`) and applies a balanced Chebyshev-type period-$360\,360$ factorial weight profile (`GaussProfile.lean`, 188 integer weights) yielding $n < 2.5 \times 10^8$ without external prime-counting constants; a modulo-$4096$ jump filter (period $2048$, $216$ accepted classes) reduces the finite check to $13\,183\,594$ candidates across $477$ kernel-checked shards.
  - *Odd branch ($r \ge 3$ odd):* Uses Wilson/CRT congruences ($p \equiv \pm 1 \pmod 8$ for prime divisors of composite $r$ or prime $r$ with $n/r$ even), a period-$2520$ profile (`GaussOddProfile.lean`, 48 weights) tightening $r \ne 3$ to $188\,386$ kept pairs ($188\,385$ modular obstructions plus $(5,5)$), and a dedicated $245$-shard recurrence cover ($41$ early + $204$ subsequent) for $r = 3$ up to $n < 6 \times 10^6$.
- **`equation-9/` and `equation-10/`:** Original standalone proofs of Kihel–Luca equations (9) and (10) (each covering $n < 10^6$ via modular nonsquareness certificates).

## Reproduce

All proofs target **Lean `v4.36.0`** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), **Mathlib `v4.36.0`** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), and the [pinned Brocard Palomar snapshot](https://github.com/Tariolle/brocard-ramanujan/tree/064826230832ae3fdbad50cc0b242df1a528839b). Detailed single-host replay instructions are provided in each directory's README:

- **Divisor quotients:** see [`generalizations/divisors/README.md`](generalizations/divisors/README.md) (`replay_farey_parallel.py`, `stage_cutoff_core.py`, `moduleize_analytic_join.py`).
- **Gauss factorials:** see [`generalizations/gauss/README.md`](generalizations/gauss/README.md) (`GAUSS_JOBS=2 bash replay_local.sh`). To preserve byte-for-byte parity with the Zenodo v2.0.0 manifest (`SHA256SUMS.txt`), `replay_local.sh` is left unmodified and asserts that `KIHEL_REPO` is checked out at input commit `927929b7a62949cc539679772aafe18cdd0842fc` (for `equation-10/lean-app/`).
- **Standalone equations (9) and (10):**
  ```sh
  bash equation-9/replay9.sh /tmp/kihel-replay9 2
  bash equation-10/replay10.sh
  ```

### Integrity manifests

- Checked-in archive manifests matching Zenodo v2.0.0 (`10.5281/zenodo.25448144`):
  - `sha256sum -c generalizations/divisors/SHA256SUMS.txt` (883 files)
  - `sha256sum -c generalizations/gauss/SHA256SUMS.txt` (80 files)
- Generated raw certificate SHA-256 hashes (recreated locally during replay, not committed to Git):
  ```text
  equation-9  (certificate9.bin)            7bc51abc42ab766f62066090889ff3f1c40548082c1bfa47e07da293604eb727
  equation-10 (certificate.bin)             542931eedbbbbeb7b804ea2b875085d6a8b788840674bf1bdc8f125de8c63671
  gauss       (.build/double-certificate.bin) ac7f05d35968a320efc9fd2535df2f6f73f22f6896af7268ce7c54d464ba4c9f
  gauss       (.build/odd-certificate.bin)    23c4b2cef33b6c35ad5dd0ddb776c96649847927e97cbeb101d49bb1f91ac50e
  ```

## License

The original work in this repository is licensed under the [Apache License, Version 2.0](LICENSE). See [NOTICE.md](NOTICE.md) and [`generalizations/gauss/vendor-matveev-LICENSE.txt`](generalizations/gauss/vendor-matveev-LICENSE.txt) for third-party attributions and license terms.
