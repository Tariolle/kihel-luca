module

/-
Derives the weighted local estimate used for the Gauss factorial.
Reuses LowJets, from Tariolle/brocard-ramanujan at 064826230832ae3fdbad50cc0b242df1a528839b.
The score and its local validity are from OpenAI Math, Apache-2.0.
The numerical weights and choice of q = 13/4 are taken from K. Zen-U Hotta,
"The Brocard–Ramanujan Equation and the Separation of Factorials from Perfect Powers", §§2–4.
-/
public import LowJets
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace OAI.NumberTheory.Beal.Cyclic.Kihel

open Shape DegreeSix Real

def q : ℝ := 13 / 4

def slope (s : Bool) : ℝ := if s then 0.328488 else 0.142857

def err : ℕ → ℝ
  | 0 => 0
  | 1 => 0.736
  | 2 => 0.472
  | 3 => 0.400
  | 4 => 0.328
  | 5 => 0.270
  | 6 => 0.230
  | 7 => 0.199
  | 8 => 0.173
  | 9 => 0.154
  | _ => 0.138

def small (s : Bool) : ℕ → ℝ
  | 0 => 0
  | 1 => -1 / 2
  | 2 => 0
  | 3 => if s then 0.449881 else 0.165816
  | 4 => if s then 0.899740 else 0.331633
  | 5 => if s then 1.319801 else 0.497450
  | 6 => if s then 1.705702 else 0.663267
  | 7 => if s then 2.073880 else 0.829084
  | 8 => if s then 2.431557 else 0.993666
  | 9 => if s then 2.782459 else 1.153554
  | _ => if s then 3.128720 else 1.309916

def baseGain (s : Bool) (k : ℕ) : ℝ :=
  if k ≤ 10 then small s k else small s 10 + slope s * ((k : ℝ) - 10)

def wildGain (s : Bool) (k : ℕ) : ℝ :=
  if k < 5 then -3 / 2 else slope s * ((k : ℝ) - 5)

private def rlo (s : Bool) : ℝ := if s then 3.02446579 else 1.74617613
private def d (k : ℕ) : ℝ := (k : ℝ) / 2 - 1
private def c (s : Bool) (k : ℕ) : ℝ :=
  min ((k : ℝ) / 2) (((1 + rlo s) / 2) * d k)

private lemma coord (s : Bool) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ d k ∧ d k ≤ c s k ∧ c s k ≤ (k : ℝ) / 2 := by
  have hh : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 ≤ d k := by unfold d; linarith
  refine ⟨hd, le_min (by unfold d; linarith) ?_, min_le_left _ _⟩
  have hs : 1 ≤ (1+rlo s)/2 := by cases s <;> norm_num [rlo]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hd

private lemma small_bound (s : Bool) {k : ℕ} (h3 : 3 ≤ k) (h10 : k ≤ 10) :
    small s k ≤ score q (hex.weightLog s) (c s k) (d k) := by
  interval_cases k <;> cases s <;> norm_num [small, q, weightLog, score, c, d, rlo, min_def] <;>
    beal_num

private lemma slope_bound (s : Bool) :
    2 * slope s ≤ score q (hex.weightLog s) 1 1 := by
  cases s <;> norm_num [slope, score, q, weightLog] <;> beal_num

private lemma sqrt_increase {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    sqrt (a*b) + h ≤ sqrt ((a+h)*(b+h)) := by
  have hnn : 0 ≤ sqrt (a*b) + h := by positivity
  have hprod : 0 ≤ (a+h)*(b+h) := by positivity
  have hab : 0 ≤ a*b := mul_nonneg ha hb
  have hmean : sqrt (a*b) ≤ (a+b)/2 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by linarith, by nlinarith [sq_nonneg (a-b)]⟩
  have hdelta : 0 ≤ h*(a+b-2*sqrt (a*b)) := mul_nonneg hh (by linarith)
  apply (Real.le_sqrt hnn hprod).2
  nlinarith [Real.sq_sqrt hab]

private lemma shift_bound (s : Bool) {u v h : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (hh : 0 ≤ h) :
    score q (hex.weightLog s) u v + (2 * slope s) * h ≤
      score q (hex.weightLog s) (u+h) (v+h) := by
  have hq : 0 < q - 1 := by norm_num [q]
  have hbase := slope_bound s
  have hrad := sqrt_increase hv (show 0 ≤ 2*u-v by linarith) hh
  let r := exp (-(hex.weightLog s) / 2) * sqrt q
  have hr : 0 ≤ r := by positivity
  have he : 2*(r*1-1)/(q-1) = score q (hex.weightLog s) 1 1 := by
    unfold r score
    norm_num
  have hm := mul_le_mul_of_nonneg_right hbase hh
  rw [← he] at hm
  have hmul := mul_le_mul_of_nonneg_left hrad hr
  have hterm : r * sqrt (v*(2*u-v)) - u + (r-1)*h ≤
      r * sqrt ((v+h)*((2*u-v)+h)) - (u+h) := by nlinarith
  unfold score
  rw [show 2*(u+h)-(v+h) = (2*u-v)+h by ring]
  change 2*(r*sqrt (v*(2*u-v))-u)/(q-1) + 2*slope s*h ≤
    2*(r*sqrt ((v+h)*((2*u-v)+h))-(u+h))/(q-1)
  have ha := (le_div_iff₀ hq).1 (show 2*slope s*h ≤
      2*(r-1)*h/(q-1) by convert hm using 1 <;> ring)
  apply (le_div_iff₀ hq).2
  have hx : (2*(r*sqrt (v*(2*u-v))-u)/(q-1))*(q-1) =
    2*(r*sqrt (v*(2*u-v))-u) := by field_simp [hq.ne']
  rw [add_mul, hx]
  linarith

variable {p : Nat.Primes} {z : PadicAlgCl p.val}

theorem tame_mark (hp : p.val ≠ 3) (s : Bool) {k : ℕ} (hk : 0 < k)
    (h : JBound (z - ε s) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1)) :
    hex.Local p q z (baseGain s k) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hw : hex.wild p.val = 0 := by simp [wild, n, hp]
  have hd0 : hex.vd p.val = 0 := by simp [vd, hw]
  have hf0 : hex.vf p.val s = 0 := by cases s <;> simp [vf, hd0]
  have hm : hex.vd p.val < (k : ℝ)/2 - hex.wild p.val := by rw [hw,hd0]; linarith
  have hdep : hex.depth p.val s ((k : ℝ)/2) = (k : ℝ)/2 := by simp [depth, hw, hd0, hf0]
  by_cases hk2 : k ≤ 2
  · have hc : baseGain s k ≤ 2 * hex.vf p.val s + min 0 (hex.depth p.val s ((k : ℝ)/2) - 1) := by
      rw [hf0, hdep]
      interval_cases k <;> norm_num [baseGain, small]
    exact .light s h hm hc
  by_cases hk10 : k ≤ 10
  · have hc := coord s (show 2 ≤ k by omega)
    rw [baseGain, if_pos hk10]
    refine .active s (c s k) (d k) h hm (by rw [hdep]; exact hc.2.2) (by rw [hdep]; rfl)
      hc.1 hc.2.1 ?_
    rw [hf0, mul_zero, zero_add]
    exact small_bound s (by omega) hk10
  · have hK : (10 : ℝ) ≤ k := by exact_mod_cast (show 10 ≤ k by omega)
    let a : ℝ := ((k : ℝ)-10)/2
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have hc := coord s (show 2 ≤ 10 by decide)
    refine .active s (c s 10+a) (d 10+a) h hm ?_ ?_ (add_nonneg hc.1 ha)
      (by linarith [hc.2.1]) ?_
    · rw [hdep]
      dsimp [a]
      norm_num at hc ⊢
      linarith [hc.2.2]
    · rw [hdep]
      unfold d
      dsimp [a]
      norm_num
      linarith
    · rw [hf0, mul_zero, zero_add, baseGain, if_neg hk10]
      have hsmall := small_bound s (show 3 ≤ 10 by decide) (show 10 ≤ 10 by decide)
      have hh := shift_bound s hc.1 hc.2.1 ha
      dsimp [a] at hh
      linarith

theorem wild_mark (hp : p.val = 3) (s : Bool) {k : ℕ} (hk : 5 ≤ k)
    (h : JBound (z - ε s) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1)) :
    hex.Local p q z (wildGain s k) := by
  have hK : (5 : ℝ) ≤ k := by exact_mod_cast hk
  rw [wildGain, if_neg (by omega : ¬ k < 5)]
  refine Local.scaled s ((k : ℝ)/2-5/2) 1 (2 * slope s) h ?_
    (by linarith) (by norm_num) le_rfl ?_ ?_ (slope_bound s) ?_
  · norm_num [vd, wild, n, hp]; linarith
  · cases s <;> norm_num [depth, vd, vf, wild, n, hp] <;> linarith
  · cases s <;> norm_num [depth, vd, vf, wild, n, hp] <;> linarith
  · cases s <;> norm_num [slope, vd, vf, wild, n, hp] <;> linarith

lemma tame_avg (k : ℕ) :
    0.23567 * (k : ℝ) - err k ≤ (baseGain true k + baseGain false k)/2 := by
  by_cases h : k ≤ 10
  · interval_cases k <;> norm_num [baseGain, small, err]
  have hh : (10 : ℝ) ≤ k := by exact_mod_cast (show 10 ≤ k by omega)
  rw [baseGain, baseGain, if_neg h, if_neg h]
  have he : err k = 0.138 := by
    have hk : ∃ t, k = t+10 := ⟨k-10, by omega⟩
    obtain ⟨t, rfl⟩ := hk
    rfl
  rw [he]
  norm_num [small, slope]
  linarith

lemma err_nonneg (k : ℕ) : 0 ≤ err k := by
  rcases k with _ | k
  · norm_num [err]
  rcases k with _ | k
  · norm_num [err]
  rcases k with _ | k
  · norm_num [err]
  rcases k with _ | k
  · norm_num [err]
  rcases k with _ | k
  · norm_num [err]
  rcases k with _ | k
  · norm_num [err]
  rcases k with _ | k
  · norm_num [err]
  rcases k with _ | k
  · norm_num [err]
  rcases k with _ | k
  · norm_num [err]
  rcases k with _ | k
  · norm_num [err]
  norm_num [err]

lemma wild_avg (k : ℕ) :
    0.23567 * (k : ℝ) - err k - 3 ≤ (wildGain true k + wildGain false k)/2 := by
  by_cases hk : k < 5
  · have h : (5 : ℝ) ≥ k := by exact_mod_cast hk.le
    simp only [wildGain, hk, if_true]
    linarith [err_nonneg k]
  have hK : (5 : ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
  norm_num [wildGain, hk, slope]
  linarith [err_nonneg k]

#print axioms tame_mark
#print axioms wild_mark
#print axioms tame_avg
#print axioms wild_avg

end OAI.NumberTheory.Beal.Cyclic.Kihel

