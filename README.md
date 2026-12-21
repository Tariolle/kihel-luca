# Factorial Divisor-Quotient Generalization of Brocard–Ramanujan

This branch packages the factorial divisor-quotient formalization (Theorem 1 and Corollary 3(2), resolving Kihel–Luca equation (9)) from [`Tariolle/kihel-luca`](https://github.com/Tariolle/kihel-luca) into a self-contained Lake project on **Lean v4.36.0** and **Mathlib v4.36.0** for the [Palomar Registry](https://palomar-registry.org/).

## Verified Statements

- `KihelDivisors.classification`: for positive integers $n, Q$ with $Q \mid T(n) = \prod_{d \mid n} d$ and $y \in \mathbb{N}$, $n!/Q + 1 = y^2$ holds iff $(n, Q, y)$ is one of nine explicit triples.
- `KihelDivisors.kihel_luca_9`: Kihel–Luca equation (9), $\prod_{1 \le k \le n,\, k \nmid n} k + 1 = y^2 \iff (n, y) \in \{(4, 2), (5, 5)\}$.

## Build

```bash
lake exe cache get
lake build Challenge Solution
```
