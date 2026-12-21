module

/-
Elementary explicit Chebyshev bounds for the cutoff, avoiding any external
prime-distribution premise in Lean. Uses the ratio with 1,2,3,5,30.
-/
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import OAI.NumberTheory.Beal.Numerics

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace Kihel.Cheby

open Nat Finset
open scoped Chebyshev

def band (t : ℕ) : ℤ :=
  (t : ℤ) - (t/2 : ℕ) - (t/3 : ℕ) - (t/5 : ℕ) + (t/30 : ℕ)

private lemma band_period (t : ℕ) : band t = band (t % 30) := by
  have ht := Nat.mod_add_div t 30
  have h2 : t/2 = (t%30)/2+15*(t/30) := by omega
  have h3 : t/3 = (t%30)/3+10*(t/30) := by omega
  have h5 : t/5 = (t%30)/5+6*(t/30) := by omega
  have h30 : (t%30)/30=0 := by omega
  unfold band
  rw [h2,h3,h5,h30]
  omega

private lemma band_bounds (t : ℕ) : 0 ≤ band t ∧ band t ≤ 1 := by
  rw [band_period]
  have h := Nat.mod_lt t (by decide : 0 < 30)
  generalize he : t % 30 = u at *
  interval_cases u <;> decide

private lemma band_one {t : ℕ} (ht : 1 ≤ t) (ht' : t < 6) : band t = 1 := by
  interval_cases t <;> decide

def num (n : ℕ) : ℕ := n.factorial * (n/30).factorial
def den (n : ℕ) : ℕ := (n/2).factorial * (n/3).factorial * (n/5).factorial

private lemma num_pos (n : ℕ) : 0 < num n := by unfold num; positivity
private lemma den_pos (n : ℕ) : 0 < den n := by unfold den; positivity

private lemma band_sum {n p : ℕ} (hp : p.Prime) :
    ((num n).factorization p : ℤ) - ((den n).factorization p : ℤ) =
      ∑ i ∈ Ico 1 (p.log n + 1), band (n / p^i) := by
  have hs (d : ℕ) : ((n/d).factorial.factorization p : ℤ) =
      ∑ i ∈ Ico 1 (p.log n + 1), (((n/p^i)/d : ℕ) : ℤ) := by
    have H : p.log (n/d) < p.log n + 1 :=
      Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_self _ _))
    rw [Nat.factorization_factorial hp H, Nat.cast_sum]
    refine sum_congr rfl ?_
    intro i hi
    simp [Nat.div_div_eq_div_mul, Nat.mul_comm]
  unfold num den
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.add_apply, Nat.cast_add]
  have hs1 := hs 1
  simp only [Nat.div_one] at hs1
  rw [hs1, hs 30, hs 2, hs 3, hs 5]
  simp only [band, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private lemma band_sum_upper {n p : ℕ} :
    (∑ i ∈ Ico 1 (p.log n + 1), band (n / p^i)) ≤ p.log n := by
  have h : (∑ i ∈ Ico 1 (p.log n + 1), band (n / p^i)) ≤
      ∑ _ ∈ Ico 1 (p.log n + 1), (1 : ℤ) :=
    sum_le_sum fun _ _ ↦ (band_bounds _).2
  simpa using h

private lemma band_sum_lower {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    (p.log n : ℤ) - p.log (n/6) ≤ ∑ i ∈ Ico 1 (p.log n + 1), band (n / p^i) := by
  let S := Ico (p.log (n/6) + 1) (p.log n + 1)
  have hh : p.log (n/6) ≤ p.log n := Nat.log_mono_right (Nat.div_le_self _ _)
  have hsub : S ⊆ Ico 1 (p.log n + 1) := by
    intro i hi
    simp only [S, Finset.mem_Ico] at hi ⊢
    omega
  have h1 (i : ℕ) (hi : i ∈ S) : band (n/p^i) = 1 := by
    have h := Finset.mem_Ico.mp hi
    change p.log (n/6)+1 ≤ i ∧ i < p.log n+1 at h
    have hpow : p^i ≤ n := Nat.pow_le_of_le_log hn.ne' (by omega)
    have hpow' : n/6 < p^i := Nat.lt_pow_of_log_lt hp.one_lt (by omega)
    have hp0 : 0 < p^i := pow_pos hp.pos i
    apply band_one
    · exact Nat.div_pos hpow hp0
    · apply (Nat.div_lt_iff_lt_mul hp0).2
      have hh' := (Nat.div_lt_iff_lt_mul (by decide : 0<6)).1 hpow'
      rwa [Nat.mul_comm] at hh'
  calc
    (p.log n : ℤ) - p.log (n/6) = ∑ _ ∈ S, (1 : ℤ) := by
      simp [S, Int.ofNat_sub hh]
    _ = ∑ i ∈ S, band (n/p^i) := by
      apply sum_congr rfl
      intro i hi
      rw [h1 i hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (band_bounds _).1

private lemma right_divisibility (n : ℕ) :
    num n ∣ den n * n.lcmUpto := by
  apply (Nat.factorization_le_iff_dvd (num_pos n).ne'
    (mul_pos (den_pos n) (Nat.lcmUpto_pos n)).ne').1
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (den_pos n).ne' (Nat.lcmUpto_ne_zero n),
        Finsupp.coe_add, Pi.add_apply, Nat.factorization_lcmUpto n hp]
    have hh := band_sum_upper (n:=n) (p:=p)
    rw [← band_sum hp] at hh
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma left_divisibility {n : ℕ} (hn : 0 < n) :
    den n * n.lcmUpto ∣ num n * (n/6).lcmUpto := by
  apply (Nat.factorization_le_iff_dvd (mul_pos (den_pos n) (Nat.lcmUpto_pos n)).ne'
    (mul_pos (num_pos n) (Nat.lcmUpto_pos _)).ne').1
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (den_pos n).ne' (Nat.lcmUpto_ne_zero _),
        Nat.factorization_mul (num_pos n).ne' (Nat.lcmUpto_ne_zero _),
        Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
        Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
    have hh := band_sum_lower hn hp
    rw [← band_sum hp] at hh
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

def ℓ (x : ℝ) : ℝ := Real.log (Nat.floor x).factorial

def T (x : ℝ) : ℝ := ℓ x - ℓ (x/2) - ℓ (x/3) - ℓ (x/5) + ℓ (x/30)

def a : ℝ := Real.log 2/2 + Real.log 3/3 + Real.log 5/5 - Real.log 30/30

private lemma T_nat (x : ℝ) :
    T x = Real.log (num ⌊x⌋₊) - Real.log (den ⌊x⌋₊) := by
  unfold T ℓ num den
  simp only [Nat.floor_div_ofNat]
  simp only [Nat.cast_mul]
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  ring

theorem T_bounds {x : ℝ} (hx : 1 ≤ x) : ψ x - ψ (x/6) ≤ T x ∧ T x ≤ ψ x := by
  let k := Nat.floor x
  have hk : 0 < k := by
    dsimp [k]
    exact lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (n:=1) (by exact_mod_cast hx))
  have hi := left_divisibility hk
  have hu := right_divisibility k
  have hpos : (0:ℝ) < ((den k * k.lcmUpto : ℕ) : ℝ) := by
    exact_mod_cast mul_pos (den_pos k) (Nat.lcmUpto_pos k)
  have hl := Real.log_le_log hpos
    (show ((den k * k.lcmUpto : ℕ):ℝ) ≤ ((num k * (k/6).lcmUpto : ℕ):ℝ) by
      exact_mod_cast Nat.le_of_dvd (mul_pos (num_pos k) (Nat.lcmUpto_pos _)) hi)
  have hr := Real.log_le_log (show (0:ℝ)<(num k : ℕ) by exact_mod_cast num_pos k)
    (show (num k : ℝ) ≤ (den k * k.lcmUpto : ℕ) by
      exact_mod_cast Nat.le_of_dvd (mul_pos (den_pos k) (Nat.lcmUpto_pos k)) hu)
  have hdp : (0:ℝ) < den k := by exact_mod_cast den_pos k
  have hnp : (0:ℝ) < num k := by exact_mod_cast num_pos k
  have hkp : (0:ℝ) < k.lcmUpto := by exact_mod_cast Nat.lcmUpto_pos k
  have h6p : (0:ℝ) < (k/6).lcmUpto := by exact_mod_cast Nat.lcmUpto_pos (k/6)
  simp only [Nat.cast_mul] at hl hr
  rw [Real.log_mul hdp.ne' hkp.ne', Real.log_mul hnp.ne' h6p.ne'] at hl
  rw [Real.log_mul hdp.ne' hkp.ne'] at hr
  have p1 : ψ x = Real.log k.lcmUpto := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  have p6 : ψ (x/6) = Real.log (k/6).lcmUpto := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
    congr 1
    rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, Nat.floor_div_natCast]
  rw [p1, p6, T_nat]
  dsimp [k] at hl hr ⊢
  constructor <;> linarith

private def L (x : ℝ) := x * Real.log x - x

private lemma approx_ℓ {x y : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) :
    -(1+Real.log x) ≤ ℓ y - L y ∧ ℓ y - L y ≤ 1+Real.log x := by
  have ha := Real.le_sum_log hy
  have hb := Real.sum_log_le hy
  rw [Real.sum_log_eq_log_factorial] at ha hb
  have hxy := Real.log_le_log (show 0<y by linarith) hyx
  unfold ℓ L
  constructor <;> linarith

private lemma L_cancel {x : ℝ} (hx : 0 < x) :
    L x - L (x/2) - L (x/3) - L (x/5) + L (x/30) = a*x := by
  unfold L a
  rw [Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num),
      Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num)]
  ring

theorem T_approx {x : ℝ} (hx : 30 ≤ x) :
    a*x - 5*(1+Real.log x) ≤ T x ∧ T x ≤ a*x + 5*(1+Real.log x) := by
  have h1 := approx_ℓ (show 1 ≤ x by linarith) (show x ≤ x by rfl)
  have h2 := approx_ℓ (show 1 ≤ x/2 by linarith) (show x/2 ≤ x by linarith)
  have h3 := approx_ℓ (show 1 ≤ x/3 by linarith) (show x/3 ≤ x by linarith)
  have h5 := approx_ℓ (show 1 ≤ x/5 by linarith) (show x/5 ≤ x by linarith)
  have h30 := approx_ℓ (show 1 ≤ x/30 by linarith) (show x/30 ≤ x by linarith)
  have he := L_cancel (show 0 < x by linarith)
  unfold T
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h5.1,h5.2,h30.1,h30.2]

private lemma log_ratio {x b : ℝ} (hb : 1 ≤ b) (hx : b ≤ x) :
    1+Real.log x ≤ (1+Real.log b)*(x/b) := by
  have hB : 0 < b := by linarith
  have hX : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hX hB)
  rw [Real.log_div hX.ne' hB.ne'] at h
  have hb0 := Real.log_nonneg hb
  have hR : 0 ≤ x/b-1 := by apply sub_nonneg.2; exact (le_div_iff₀ hB).2 (by simpa)
  nlinarith [mul_nonneg hb0 hR]

theorem psi_lower {x : ℝ} (hx : 70000 ≤ x) : (0.92 : ℝ)*x < ψ x := by
  have ha : 0.92129 < a := by unfold a; beal_num
  have hc : 5 * (1+Real.log 70000)/70000 < (0.00087 : ℝ) := by beal_num
  have h1 := (T_approx (x:=x) (by linarith : 30 ≤ x)).1
  have h2 := (T_bounds (x:=x) (by linarith : 1 ≤ x)).2
  have h3 := log_ratio (by norm_num : (1:ℝ) ≤ 70000) hx
  have hX : 0 < x := by linarith
  nlinarith [mul_pos (sub_pos.2 ha) hX, mul_pos (sub_pos.2 hc) hX]

theorem psi_upper {x : ℝ} (hx : 1000000 ≤ x) : ψ x < (1.108 : ℝ)*x := by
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
  have h4 := hA (x/6/6/6/6) (by linarith) (by linarith)
  have ht := Chebyshev.psi_le_const_mul_self (show 0 ≤ x/6/6/6/6/6 by positivity)
  have hX : 0 < x := by linarith
  have hmul := mul_le_mul_of_nonneg_right hl.le (show 0 ≤ x/6/6/6/6/6 by positivity)
  have hc : 25*(1+Real.log 1000000)/1000000 < (0.000375:ℝ) := by beal_num
  have hL := log_ratio (by norm_num : (1:ℝ) ≤ 1000000) hx
  nlinarith [mul_pos (sub_pos.2 hc) hX]

#print axioms T_bounds
#print axioms psi_lower
#print axioms psi_upper

end Kihel.Cheby

