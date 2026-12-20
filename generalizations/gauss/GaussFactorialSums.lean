module
public import GaussPackedCheck
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
/-
Adapted from jcobosmeta/lean-matveev-theorem at
3bb563d2a1dcf0fe2f340e1fbb8582d819c54b6f, Apache-2.0.
Changes: migration to Lean modules, and isolation of reusable lemmas.
See vendor-matveev-LICENSE.txt.
-/

open Finset Real
open ArithmeticFunction hiding log
namespace Matveev.RS12
open Matveev.PackedCheck
/-- `T(N) = Σ_{n ≤ N} log n`. -/
noncomputable def T (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, log n

lemma T_eq (N : ℕ) : T N = ∑ m ∈ Ioc 0 N, Λ m * ((N / m : ℕ) : ℝ) := by
  rw [T, ← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
  rfl

lemma T_div {N d : ℕ} (hd : 0 < d) :
    T (N / d) = ∑ m ∈ Ioc 0 N, Λ m * ((N / m / d : ℕ) : ℝ) := by
  rw [T_eq]
  have e : ∀ m, N / d / m = N / m / d := fun m ↦ Nat.div_right_comm N d m
  simp only [e]
  refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self N d)) fun m hm hm' ↦ ?_
  have hlt : N / d < m := by
    by_contra h
    exact hm' (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, not_lt.mp h⟩)
  rw [← e, Nat.div_eq_of_lt hlt, Nat.cast_zero, mul_zero]

lemma sum_T (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1) (N : ℕ) :
    (l.map fun t ↦ (t.2 : ℝ) * T (N / t.1)).sum =
      ∑ m ∈ Ioc 0 N, Λ m * ((E l (N / m) : ℤ) : ℝ) := by
  induction l with
  | nil => simp [E]
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs),
      T_div (hl t List.mem_cons_self), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [E, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

lemma psi_nat (N : ℕ) : Chebyshev.psi N = ∑ m ∈ Ioc 0 N, Λ m := by
  rw [Chebyshev.psi, Nat.floor_natCast]


/-- `|T(⌊N/d⌋) − (y log y − y)| ≤ log N + 1`, `y = N/d ≥ 1`. -/
lemma abs_T_sub_le {N d : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    |T (N / d) - ((N / d : ℝ) * log (N / d) - N / d)| ≤ log N + 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN : (0 : ℝ) < N := hd'.trans_le (Nat.cast_le.mpr hdN)
  have hy : (1 : ℝ) ≤ N / d := (one_le_div hd').mpr (Nat.cast_le.mpr hdN)
  have hT : T (N / d) = ∑ n ∈ Ioc 0 ⌊(N / d : ℝ)⌋₊, log n := by
    rw [T, Nat.floor_div_eq_div]
  have hle : log (N / d : ℝ) ≤ log N :=
    log_le_log (by positivity) (div_le_self hN.le (by exact_mod_cast hd))
  have h1 := sum_log_le hy
  have h2 := le_sum_log hy
  rw [hT, abs_le]
  constructor <;> linarith

/-- The main term of the weighted sum. -/
lemma sum_main (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1) {N : ℕ} (hN : 0 < N) :
    (l.map fun t ↦ (t.2 : ℝ) * ((N / t.1 : ℝ) * log (N / t.1) - N / t.1)).sum =
      (N * log N - N) * (l.map fun t ↦ (t.2 : ℝ) / t.1).sum -
        N * (l.map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  induction l with
  | nil => simp
  | cons t l ih =>
    have hd : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hl t List.mem_cons_self).ne'
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs), log_div hN' hd]
    field_simp
    ring

lemma sum_T_le (l : List (ℕ × ℤ)) {N : ℕ} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ≤ N) :
    (l.map fun t ↦ (t.2 : ℝ) * T (N / t.1)).sum ≤
      (l.map fun t ↦ (t.2 : ℝ) * ((N / t.1 : ℝ) * log (N / t.1) - N / t.1)).sum +
        ((l.map fun t ↦ |t.2|).sum : ℤ) * (log N + 1) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨hd, hdN⟩ := hl t List.mem_cons_self
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    have h2 := abs_T_sub_le hd hdN
    have h3 : (t.2 : ℝ) * (T (N / t.1) - ((N / t.1 : ℝ) * log (N / t.1) - N / t.1)) ≤
        |(t.2 : ℝ)| * (log N + 1) :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_abs]
    rw [add_mul]
    linarith

/-- The exponent of `p` in `d` (for `d < p^16`). -/
def ex (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, d => if d % p = 0 then ex p k (d / p) + 1 else 0

/-- `d = 2^a 3^b 5^c 7^e 11^f 13^g`. -/
def smooth (d : ℕ) : ℕ :=
  2 ^ ex 2 16 d * 3 ^ ex 3 16 d * 5 ^ ex 5 16 d * 7 ^ ex 7 16 d * 11 ^ ex 11 16 d * 13 ^ ex 13 16 d


lemma log_smooth (d : ℕ) : log (smooth d) = ex 2 16 d * log 2 + ex 3 16 d * log 3 +
    ex 5 16 d * log 5 + ex 7 16 d * log 7 + ex 11 16 d * log 11 + ex 13 16 d * log 13 := by
  unfold smooth
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  simp only [log_pow]

/-- `−Σ w(d) (M/d) e_p(d)`. -/
def coef (p : ℕ) (l : List (ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ t.2 * ((360360 / t.1 : ℕ) : ℤ) * (ex p 16 t.1 : ℤ)).sum


lemma sum_log_eq (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ 360360)
    (hs : ∀ t ∈ l, smooth t.1 = t.1) :
    360360 * (l.map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum =
      coef 2 l * log 2 + coef 3 l * log 3 + coef 5 l * log 5 + coef 7 l * log 7 +
        coef 11 l * log 11 + coef 13 l * log 13 := by
  induction l with
  | nil => simp [coef]
  | cons t l ih =>
    have h1 := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))
      fun s h ↦ hs s (List.mem_cons_of_mem _ h)
    obtain ⟨hd, hdvd⟩ := hl t List.mem_cons_self
    have hd' : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hq : ((360360 / t.1 : ℕ) : ℝ) = 360360 / t.1 := by
      rw [Nat.cast_div hdvd hd']; norm_num
    have hlog := log_smooth t.1
    rw [hs t List.mem_cons_self] at hlog
    simp only [coef, List.map_cons, List.sum_cons] at h1 ⊢
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, h1, hq, hlog]
    ring

lemma sum_inv_eq (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ 360360) :
    360360 * (l.map fun t ↦ (t.2 : ℝ) / t.1).sum =
      (((l.map fun t ↦ t.2 * ((360360 / t.1 : ℕ) : ℤ)).sum : ℤ) : ℝ) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    obtain ⟨hd, hdvd⟩ := hl t List.mem_cons_self
    have hd' : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hq : ((360360 / t.1 : ℕ) : ℝ) = 360360 / t.1 := by
      rw [Nat.cast_div hdvd hd']; norm_num
    simp only [List.map_cons, List.sum_cons]
    rw [mul_add, h1, Int.cast_add, Int.cast_mul, Int.cast_natCast, hq]
    ring


end Matveev.RS12

