module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat

public section

/-!
# Factorial Divisor-Quotient Generalization of Brocard–Ramanujan

For positive integers `n, Q` with `Q ∣ T(n) = ∏ d ∈ n.divisors, d` and any
`y : ℕ`, the equation `n! / Q + 1 = y²` holds if and only if `(n, Q, y)` is
one of nine explicit triples. Setting `Q = T(n)` resolves equation (9) of
Kihel and Luca (2008).
-/

open scoped BigOperators Nat

namespace KihelDivisors

/-- Complete classification of `n! / Q + 1 = y²` for `Q ∣ T(n)`. -/
theorem classification (n Q y : ℕ) (hn : 0 < n) (hQ : 0 < Q)
    (hd : Q ∣ ∏ d ∈ n.divisors, d) :
    n.factorial / Q + 1 = y ^ 2 ↔
      (n = 4 ∧ Q = 1 ∧ y = 5) ∨ (n = 4 ∧ Q = 8 ∧ y = 2) ∨
      (n = 5 ∧ Q = 1 ∧ y = 11) ∨ (n = 5 ∧ Q = 5 ∧ y = 5) ∨
      (n = 6 ∧ Q = 2 ∧ y = 19) ∨ (n = 6 ∧ Q = 6 ∧ y = 11) ∨ (n = 6 ∧ Q = 9 ∧ y = 9) ∨
      (n = 7 ∧ Q = 1 ∧ y = 71) ∨ (n = 8 ∧ Q = 8 ∧ y = 71) := by
  sorry

/-- Kihel–Luca equation (9): product of non-divisors of `n` in `{1, ..., n}` plus `1` is a square. -/
theorem kihel_luca_9 (n y : ℕ) (hn : 0 < n) :
    (∏ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ∣ n), k) + 1 = y ^ 2 ↔
      (n = 4 ∧ y = 2) ∨ (n = 5 ∧ y = 5) := by
  sorry

end KihelDivisors
