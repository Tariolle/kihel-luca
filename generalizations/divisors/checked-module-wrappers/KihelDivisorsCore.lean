module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section
open scoped BigOperators
namespace KihelDivisors

def T (n : ℕ) : ℕ := ∏ d ∈ n.divisors, d

def F (n : ℕ) : ℕ :=
  ∏ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d ∣ n), d

theorem factorial_eq_interval_prod (n : ℕ) :
    n.factorial = ∏ d ∈ Finset.Icc 1 n, d := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (show 1 ≤ k + 1 by omega), Nat.factorial_succ, ih, Nat.mul_comm]

theorem partition (n : ℕ) : n.factorial = T n * F n := by
  rw [factorial_eq_interval_prod, T, F, Nat.divisors, Finset.Ico_add_one_right_eq_Icc]
  exact (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 n) (fun d => d ∣ n) id).symm

theorem T_dvd_factorial (n : ℕ) : T n ∣ n.factorial := by
  rw [partition]
  exact Nat.dvd_mul_right _ _

theorem quotient_exact {n Q : ℕ} (h : Q ∣ T n) : n.factorial / Q * Q = n.factorial :=
  Nat.div_mul_cancel (h.trans (T_dvd_factorial n))

def Solutions (n Q y : ℕ) : Prop :=
      (n = 4 ∧ Q = 1 ∧ y = 5) ∨
      (n = 4 ∧ Q = 8 ∧ y = 2) ∨
      (n = 5 ∧ Q = 1 ∧ y = 11) ∨
      (n = 5 ∧ Q = 5 ∧ y = 5) ∨
      (n = 6 ∧ Q = 2 ∧ y = 19) ∨
      (n = 6 ∧ Q = 6 ∧ y = 11) ∨
      (n = 6 ∧ Q = 9 ∧ y = 9) ∨
      (n = 7 ∧ Q = 1 ∧ y = 71) ∨
      (n = 8 ∧ Q = 8 ∧ y = 71)

theorem candidates_sound {n Q y : ℕ} (h : Solutions n Q y) :
    n.factorial / Q + 1 = y ^ 2 := by
  rcases h with h | h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;> decide +kernel

/-- Proof interface: both the strict cutoff and finite cover must be discharged. -/
theorem classification_of_bound_and_cover
    (bound : ∀ {n Q y : ℕ}, 0 < n → 0 < Q → Q ∣ T n →
      n.factorial / Q + 1 = y ^ 2 → n < 8000)
    (cover : ∀ {n Q y : ℕ}, 0 < n → n < 8000 → 0 < Q → Q ∣ T n →
      n.factorial / Q + 1 = y ^ 2 → Solutions n Q y)
    (n Q y : ℕ) (hn : 0 < n) (hQ : 0 < Q) (hd : Q ∣ T n) :
    n.factorial / Q + 1 = y ^ 2 ↔ Solutions n Q y := by
  exact ⟨fun h => cover hn (bound hn hQ hd h) hQ hd h, candidates_sound⟩

theorem quotient_factor {F T Q R : ℕ} (hQ : 0 < Q) (hR : T = Q * R) :
    (F * T) / Q = F * R := by
  rw [hR, show F * (Q * R) = (F * R) * Q by ac_rfl]
  exact Nat.mul_div_cancel _ hQ

end KihelDivisors
