module

/-
Adapted from Tariolle/kihel-luca at 927929b7a62949cc539679772aafe18cdd0842fc,
equation-10/lean-app/KihelCheby.lean; see upstream LICENSE and NOTICE.
-/
public import KihelCheby
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import OAI.NumberTheory.Beal.Numerics

@[expose] public section
set_option maxHeartbeats 6000000
namespace Kihel.Cheby
open scoped Chebyshev

private lemma log_ratio {x b : ℝ} (hb : 1 ≤ b) (hx : b ≤ x) :
    1+Real.log x ≤ (1+Real.log b)*(x/b) := by
  have hB : 0 < b := by linarith
  have hX : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hX hB)
  rw [Real.log_div hX.ne' hB.ne'] at h
  have hb0 := Real.log_nonneg hb
  have hR : 0 ≤ x/b-1 := by apply sub_nonneg.2; exact (le_div_iff₀ hB).2 (by simpa)
  nlinarith [mul_nonneg hb0 hR]

theorem psi_lower_4000 {x : ℝ} (hx : 4000 ≤ x) : (0.90 : ℝ)*x < ψ x := by
  have ha : 0.92129 < a := by unfold a; beal_num
  have hc : 5 * (1+Real.log 4000)/4000 < (0.012 : ℝ) := by beal_num
  have h1 := (T_approx (x:=x) (by linarith : 30 ≤ x)).1
  have h2 := (T_bounds (x:=x) (by linarith : 1 ≤ x)).2
  have h3 := log_ratio (by norm_num : (1:ℝ) ≤ 4000) hx
  have hX : 0 < x := by linarith
  nlinarith [mul_pos (sub_pos.2 ha) hX, mul_pos (sub_pos.2 hc) hX]

theorem psi_upper_40000 {x : ℝ} (hx : 40000 ≤ x) : ψ x < (1.12 : ℝ)*x := by
  have ha : a < 0.922 := by unfold a; beal_num
  have hl : Real.log 4 + 4 < 5.388 := by beal_num
  have hA (t : ℝ) (ht : 30 ≤ t) (htx : t ≤ x) :
      ψ t ≤ (0.922:ℝ)*t + 5*(1+Real.log x) + ψ (t/6) := by
    have h1 := (T_approx ht).2
    have h2 := (T_bounds (by linarith : 1 ≤ t)).1
    have h3 := Real.log_le_log (by linarith : 0 < t) htx
    nlinarith [mul_nonneg (sub_nonneg.2 ha.le) (show 0 ≤ t by linarith)]
  have h0 := hA x (by linarith) le_rfl
  have h1 := hA (x/6) (by linarith) (by linarith)
  have h2 := hA (x/6/6) (by linarith) (by linarith)
  have h3 := hA (x/6/6/6) (by linarith) (by linarith)
  have ht := Chebyshev.psi_le_const_mul_self (show 0 ≤ x/6/6/6/6 by positivity)
  have hX : 0 < x := by linarith
  have hmul := mul_le_mul_of_nonneg_right hl.le (show 0 ≤ x/6/6/6/6 by positivity)
  have hc : 20*(1+Real.log 40000)/40000 < (0.006:ℝ) := by beal_num
  have hL := log_ratio (by norm_num : (1:ℝ) ≤ 40000) hx
  nlinarith [mul_pos (sub_pos.2 hc) hX]

#print axioms psi_lower_4000
#print axioms psi_upper_40000

end Kihel.Cheby
