module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Order.Interval.Finset.Nat

public section

/-!
# Gauss Factorial Generalization of Brocard–Ramanujan

For positive integers `n, d` with `d ∣ n` and any `y : ℕ`, the Gauss factorial
equation `(∏ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k d), k) + 1 = y²`
holds if and only if `(n, d, y)` is one of seven explicit triples.
Setting `d = n` resolves equation (10) of Kihel and Luca (2008), and setting
`d = 2` for positive even `n` resolves the odd double-factorial equation
`(n - 1)!! + 1 = y²`.
-/

open scoped BigOperators Nat

namespace KihelGauss

/-- Complete classification of Gauss factorials `G(n, d) + 1 = y²` for `d ∣ n`. -/
theorem classification (n d y : ℕ) (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n) :
    (∏ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k d), k) + 1 = y ^ 2 ↔
      (n = 4 ∧ d = 1 ∧ y = 5) ∨
      (n = 4 ∧ d = 2 ∧ y = 2) ∨
      (n = 4 ∧ d = 4 ∧ y = 2) ∨
      (n = 5 ∧ d = 1 ∧ y = 11) ∨
      (n = 5 ∧ d = 5 ∧ y = 5) ∨
      (n = 6 ∧ d = 2 ∧ y = 4) ∨
      (n = 7 ∧ d = 1 ∧ y = 71) := by
  sorry

/-- Kihel–Luca equation (10): product of totatives of `n` in `{1, ..., n}` plus `1` is a square. -/
theorem kihel_luca_10 (n y : ℕ) (hn : 0 < n) :
    (∏ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), k) + 1 = y ^ 2 ↔
      (n = 4 ∧ y = 2) ∨ (n = 5 ∧ y = 5) := by
  sorry

/-- Odd double-factorial equation `(n - 1)!! + 1 = y²` for positive even `n`. -/
theorem odd_double_factorial (n y : ℕ) (hn : 0 < n) (he : Even n) :
    (n - 1)‼ + 1 = y ^ 2 ↔ (n = 4 ∧ y = 2) ∨ (n = 6 ∧ y = 4) := by
  sorry

end KihelGauss
