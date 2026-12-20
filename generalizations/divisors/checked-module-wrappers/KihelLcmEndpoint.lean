module

public import KihelLcmMass
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace KihelDivisors

noncomputable def lowerL (x : ℝ) : ℝ :=
  0.069 * (Real.log x - 1 - Real.log x / Real.sqrt x) -
    (0.736 * Real.log (2*x)+21)/x

private theorem log_ratio_le {a x : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hlog : 1 ≤ Real.log (2*a)) :
    Real.log (2*x)/x ≤ Real.log (2*a)/a := by
  have hx : 0 < x := ha.trans_le hax
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  have hlx : Real.log (2*x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) hx.ne'
  have hla : Real.log (2*a) = Real.log 2 + Real.log a :=
    Real.log_mul (by norm_num) ha.ne'
  have hratio : 1 ≤ x/a := (le_div_iff₀ ha).2 (by simpa)
  have hh := mul_nonneg (sub_nonneg.mpr hratio) (sub_nonneg.mpr hlog)
  have key : Real.log (2*x) ≤ x/a * Real.log (2*a) := by
    nlinarith only [h,hlx,hla,hh]
  apply (div_le_iff₀ hx).2
  convert key using 1
  ring

private theorem L_lower_generic {a x d l u : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hd : 1 ≤ d) (hd2 : d*d ≤ a)
    (hlo : l ≤ Real.log a) (hlog : 1 ≤ Real.log (2*a)) (hhi : Real.log (2*a) ≤ u) :
    0.069*((1-1/d)*l-1) - (0.736*u+21)/a ≤ lowerL x := by
  have hx : 0 < x := ha.trans_le hax
  have hdpos : 0 < d := by linarith
  have hrt : d ≤ Real.sqrt x := (Real.le_sqrt hdpos.le hx.le).2 (by simpa only [pow_two] using hd2.trans hax)
  have hs : 0 < Real.sqrt x := hdpos.trans_le hrt
  have hcoef : 1 - 1/d ≤ 1 - 1/Real.sqrt x := by
    exact sub_le_sub_left (one_div_le_one_div_of_le hdpos hrt) _
  have hcoef0 : 0 ≤ 1 - 1/d := by
    exact sub_nonneg.mpr ((div_le_iff₀ hdpos).2 (by simpa))
  have hloga0 : 0 ≤ Real.log x := Real.log_nonneg (hd.trans (show d ≤ x by
    have dprod := mul_le_mul_of_nonneg_left hd hdpos.le
    linarith [dprod.trans (hd2.trans hax)]))
  have hmain : (1-1/d)*l ≤ (1-1/Real.sqrt x)*Real.log x :=
    (mul_le_mul_of_nonneg_left (hlo.trans (Real.log_le_log ha hax)) hcoef0).trans
      (mul_le_mul_of_nonneg_right hcoef hloga0)
  have hlog' := (log_ratio_le ha hax hlog).trans (div_le_div_of_nonneg_right hhi ha.le)
  have hr := one_div_le_one_div_of_le ha hax
  have hconst := mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ 21 by norm_num)
  rw [lowerL]
  calc
    _ = 0.069*((1-1/d)*l-1) - (0.736*(u/a)+21*(1/a)) := by ring
    _ ≤ 0.069*((1-1/Real.sqrt x)*Real.log x-1) - (0.736*(Real.log (2*x)/x)+21*(1/x)) := by
      linarith only [hmain, hlog', hconst]
    _ = _ := by ring

theorem L_ge_8000 {x : ℝ} (h : 8000 ≤ x) : 0.5406 < lowerL x := by
  have h1 : (8.98719:ℝ) ≤ Real.log 8000 := by beal_num
  have h2 : (1:ℝ) ≤ Real.log (2*8000) := by beal_num
  have h3 : Real.log (2*8000) ≤ (9.68035:ℝ) := by beal_num
  have q := L_lower_generic (a:=8000) (d:=89) (by norm_num) h (by norm_num) (by norm_num) h1 h2 h3
  linarith only [q]

theorem L_ge_40000 {x : ℝ} (h : 40000 ≤ x) : 0.6512 < lowerL x := by
  have h1 : (10.59663:ℝ) ≤ Real.log 40000 := by beal_num
  have h2 : (1:ℝ) ≤ Real.log (2*40000) := by beal_num
  have h3 : Real.log (2*40000) ≤ (11.28979:ℝ) := by beal_num
  have q := L_lower_generic (a:=40000) (d:=200) (by norm_num) h (by norm_num) (by norm_num) h1 h2 h3
  linarith only [q]

#print axioms L_ge_8000
#print axioms L_ge_40000
end KihelDivisors
