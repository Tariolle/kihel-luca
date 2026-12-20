module

public import KihelFareyExact
public import KihelDivisorsLog

@[expose] public section

namespace KihelFarey

/-- The Core factorial used by the certificates is Mathlib's standard factorial. -/
theorem factorial_eq_nat (n : ℕ) : factorial n = n.factorial := by
  change factFrom 1 0 n = n.factorial
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factFrom, ih, Nat.factorial_succ]
    simp only [Nat.zero_add, Nat.mul_comm]

/-- The Core divisor product is the original product over `Nat.divisors`. -/
theorem divProd_eq_T {n : ℕ} (hn : 0 < n) : divProd n = KihelDivisors.T n :=
  (KihelDivisors.T_eq_prodDivPrefix hn).symm

#print axioms factorial_eq_nat
#print axioms divProd_eq_T
end KihelFarey
