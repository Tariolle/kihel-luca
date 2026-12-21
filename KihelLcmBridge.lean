module

public import KihelLcmRecurrence
public import Mathlib.NumberTheory.Chebyshev
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace KihelDivisors

theorem extend_eq_lcmUpto (n : Nat) :
    extend 1 0 n = Nat.lcmUpto n := by
  induction n with
  | zero => simp [extend, Nat.lcmUpto]
  | succ n ih =>
    rw [extend, lcmStep_eq, ih]
    have hset : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [Nat.lcmUpto, Nat.lcmUpto, hset, Finset.lcm_insert]
    simpa only [Nat.zero_add, id_eq, lcm_eq_nat_lcm] using Nat.lcm_comm ((Finset.Icc 1 n).lcm id) (n+1)

end KihelDivisors

#print axioms KihelDivisors.extend_eq_lcmUpto
