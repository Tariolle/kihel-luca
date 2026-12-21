module

/-
Height reduction adapted from Tariolle/kihel-luca at
927929b7a62949cc539679772aafe18cdd0842fc,
equation-10/lean-app/KihelLarge.lean; see upstream LICENSE and NOTICE.
-/
public import KihelDivisorsSetup
public import KihelSpectral
public import OAI.NumberTheory.Beal.Numerics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Kihel

namespace KihelDivisors

private lemma height_small {A B : ℕ} (ha : 0<A) (h : B=A+1) :
    logHt A B 1 ≤ (Real.log A+Real.log B+Real.log 2)/2 := by
  have hB : 0<B := by omega
  have hab : A≤B := by omega
  have h1 : 1≤B := by omega
  have hB2 : B*B ≤ 2*(A*B) := by
    have hBA : B≤2*A := by omega
    exact (Nat.mul_le_mul_right B hBA).trans_eq (by ring)
  have hl := Real.log_le_log (show (0:ℝ)<(B:ℝ)*(B:ℝ) by positivity)
    (show (B:ℝ)*(B:ℝ)≤2*((A:ℝ)*(B:ℝ)) from by exact_mod_cast hB2)
  have hAp : 0<(A:ℝ) := by exact_mod_cast ha
  have hBp : 0<(B:ℝ) := by exact_mod_cast hB
  rw [Real.log_mul hBp.ne' hBp.ne', Real.log_mul (by norm_num) (mul_ne_zero hAp.ne' hBp.ne'),
    Real.log_mul hAp.ne' hBp.ne'] at hl
  simp only [logHt,max_eq_left h1,max_eq_right hab]
  linarith


theorem spectral_quotient_upper {n Q y : ℕ} (hn : 10 ≤ n) (hQ : 0 < Q)
    (hd : Q ∣ T n) (h : n.factorial / Q + 1 = y^2) :
    ∃ X : ℕ, 0 < X ∧ n.factorial / Q = 4*(X*(X+1)) ∧
      (0.069:ℝ)*Real.log ((n.factorial / Q : ℕ):ℝ) < weightMass X (X+1) + 21 := by
  obtain ⟨A,hA,hM⟩ := quotient_split_square hn hQ hd h
  let B := A+1
  have he : B=A+1 := rfl
  have hB : 0<B := by dsimp [B]; omega
  have hAB : PrimitiveSum A B 1 :=
    ⟨hA,hB,by decide,by simp [B],Nat.coprime_one_right _,Nat.coprime_one_right _,Or.inr (Or.inl he)⟩
  have h2 : 2 ∣ A*B := by
    rcases Nat.even_or_odd A with hdvd | ho
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp hdvd) _
    · have hBe : Even B := by rw [he]; exact Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ho)
      exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp hBe) _
  have hx2 := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.mul_ne_zero hA.ne' hB.ne')).mp h2
  rw [Nat.factorization_mul hA.ne' hB.ne',Finsupp.add_apply] at hx2
  refine ⟨A,hA,hM,?_⟩
  change _ < weightMass A B + 21
  have hhead := pair_bound hAB hx2
  have hH := height_small hA he
  have hAP : 0<(A:ℝ) := by exact_mod_cast hA
  have hBP : 0<(B:ℝ) := by exact_mod_cast hB
  have hlog : Real.log ((n.factorial / Q : ℕ):ℝ) = Real.log 4 + Real.log A + Real.log B := by
    rw [hM, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul (by norm_num) (mul_ne_zero hAP.ne' hBP.ne'), Real.log_mul hAP.ne' hBP.ne']
    ring
  have hx : 0 ≤ Real.log A+Real.log B := add_nonneg
    (Real.log_nonneg (by exact_mod_cast hA))
    (Real.log_nonneg (by exact_mod_cast hB))
  have hk : (0.069:ℝ)*Real.log 4 + Real.log 2/6+14+3*Real.log 3 < 21 := by beal_num
  linarith

#print axioms spectral_quotient_upper
end KihelDivisors
