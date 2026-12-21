# Gauss Factorial Generalization of Brocard–Ramanujan

This branch packages the Gauss factorial formalization (Theorem 2 and Corollary 3, resolving Kihel–Luca equation (10) and the odd double-factorial equation) from [`Tariolle/kihel-luca`](https://github.com/Tariolle/kihel-luca) into a self-contained Lake project on **Lean v4.36.0** and **Mathlib v4.36.0** for the [Palomar Registry](https://palomar-registry.org/).

## Verified Statements

- `KihelGauss.classification`: for positive integers $n, d$ with $d \mid n$ and $y \in \mathbb{N}$, $G(n, d) + 1 = y^2$ holds iff $(n, d, y)$ is one of seven explicit triples.
- `KihelGauss.kihel_luca_10`: Kihel–Luca equation (10), $\prod_{1 \le k \le n,\, \gcd(k, n) = 1} k + 1 = y^2 \iff (n, y) \in \{(4, 2), (5, 5)\}$.
- `KihelGauss.odd_double_factorial`: for positive even $n$, $(n - 1)!! + 1 = y^2 \iff (n, y) \in \{(4, 2), (6, 4)\}$.

## Build

```bash
lake exe cache get
lake build Challenge Solution
```
