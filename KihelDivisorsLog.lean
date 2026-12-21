module

/-
Factorial and divisor-cardinality arguments adapted from Tariolle/kihel-luca
at 927929b7a62949cc539679772aafe18cdd0842fc,
equation-9/KihelLuca9PackedPilot.lean and KihelLuca9Analytic.lean.
See the upstream LICENSE and NOTICE.
-/
public import KihelDivisorsCore
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace KihelDivisors
open Real
open scoped BigOperators

def prodDivPrefix (n k : Nat) : Nat :=
  (((List.range k).map Nat.succ).filter (fun d => n % d == 0)).prod

def divisorList (n : Nat) : List Nat :=
  ((List.range n).map Nat.succ).filter (fun d => n%d == 0)

def tauList (n : Nat) : Nat := (divisorList n).length

theorem mem_divisorList {n d : Nat} (hn : 0 < n) :
    d ∈ divisorList n ↔ d ∣ n := by
  simp only [divisorList, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · exact And.right
  · intro hd
    have hpos := Nat.pos_of_dvd_of_pos hd hn
    have hle := Nat.le_of_dvd hn hd
    exact ⟨⟨d-1, by omega, by omega⟩, hd⟩

theorem divisorList_nodup (n : Nat) : (divisorList n).Nodup := by
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun h hn => h (Nat.succ.inj hn)) List.nodup_range

theorem divisorList_div_perm {n : Nat} (hn : 0 < n) :
    ((divisorList n).map (fun d => n/d)).Perm (divisorList n) := by
  have hnd := divisorList_nodup n
  have hmap : ((divisorList n).map (fun d => n/d)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ hnd
    intro a b ha hb hne he
    exact hne ((Nat.div_eq_iff_eq_of_dvd_dvd (by omega)
      ((mem_divisorList hn).mp ha) ((mem_divisorList hn).mp hb)).mp he)
  apply (List.perm_ext_iff_of_nodup hmap hnd).mpr
  intro d
  rw [List.mem_map, mem_divisorList hn]
  constructor
  · rintro ⟨d', hd', rfl⟩
    exact Nat.div_dvd_of_dvd ((mem_divisorList hn).mp hd')
  · intro hd
    exact ⟨n/d, (mem_divisorList hn).mpr (Nat.div_dvd_of_dvd hd),
      Nat.div_div_self hd (by omega)⟩

theorem product_perm {l l' : List Nat} (h : l.Perm l') : l.prod = l'.prod := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Nat.mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem pair_product (n : Nat) (l : List Nat) (h : ∀ d ∈ l, d∣n) :
    l.prod * (l.map fun d => n/d).prod = n^l.length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have hd := h d (by simp)
    have hl := ih (fun q hq => h q (by simp [hq]))
    simp only [List.prod_cons, List.map_cons, List.length_cons, Nat.pow_succ]
    calc
      d*l.prod*((n/d)*(l.map fun p => n/p).prod) =
          d*(n/d)*(l.prod*(l.map fun p => n/p).prod) := by ac_rfl
      _ = n^l.length*n := by rw [Nat.mul_div_cancel' hd, hl, Nat.mul_comm]

theorem divisor_product_squared {n : Nat} (hn : 0 < n) :
    (prodDivPrefix n n)^2 = n^(tauList n) := by
  have hp := product_perm (divisorList_div_perm hn)
  have he := pair_product n (divisorList n) (fun d hd => (mem_divisorList hn).mp hd)
  rw [hp] at he
  simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, tauList, divisorList, prodDivPrefix] using he

theorem tau_le_twice_sqrt {n : Nat} (hn : 0 < n) :
    tauList n ≤ 2*n.sqrt := by
  let p := fun d : Nat => decide (d ≤ n.sqrt)
  let lo := (divisorList n).filter p
  let hi := (divisorList n).filter (fun d => !p d)
  let bound := (List.range n.sqrt).map Nat.succ
  have inside {d : Nat} (h0 : 0 < d) (hd : d ≤ n.sqrt) : d ∈ bound :=
    List.mem_map.mpr ⟨d-1, List.mem_range.mpr (by omega), by omega⟩
  have hlo : lo.length ≤ n.sqrt := by
    have H := List.Nodup.length_le_of_subset (List.Pairwise.filter p (divisorList_nodup n))
      (l₂:=bound) (by
        intro d hd
        obtain ⟨hm,hp⟩ := List.mem_filter.mp hd
        exact inside (Nat.pos_of_dvd_of_pos ((mem_divisorList hn).mp hm) hn)
          (by simpa [p] using hp))
    simpa [lo,bound] using H
  have hhi : hi.length ≤ n.sqrt := by
    have hnd : (hi.map (fun d => n/d)).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (List.Pairwise.filter (fun d => !p d) (divisorList_nodup n))
      intro a b ha hb hne he
      exact hne ((Nat.div_eq_iff_eq_of_dvd_dvd (by omega)
        ((mem_divisorList hn).mp (List.mem_filter.mp ha).1)
        ((mem_divisorList hn).mp (List.mem_filter.mp hb).1)).mp he)
    have H := hnd.length_le_of_subset (l₂:=bound) (by
      intro q hq
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hq
      obtain ⟨hm,hp⟩ := List.mem_filter.mp hd
      have hndvd := (mem_divisorList hn).mp hm
      have hbig : n.sqrt < d := by simpa [p] using hp
      have hsmall : n/d ≤ n.sqrt := by
        by_cases H : n/d ≤ n.sqrt
        · exact H
        · have hh := Nat.mul_le_mul (by omega : n.sqrt+1 ≤ d)
            (by omega : n.sqrt+1 ≤ n/d)
          rw [Nat.mul_div_cancel' hndvd] at hh
          exact False.elim ((Nat.not_le_of_lt (Nat.lt_succ_sqrt n)) hh)
      exact inside (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hndvd) hn) hsmall)
    simpa [bound] using H
  have hsum : lo.length+hi.length = tauList n := by
    simpa [lo,hi,tauList] using (List.filter_append_perm p (divisorList n)).length_eq
  omega

private theorem brocard_fact_log (n : ℕ) :
    (n:ℝ) * (log (n:ℝ) - 1) ≤ log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne')]
    by_cases hn : n = 0
    · subst n
      simp
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hv : 0 < (n:ℝ) + 1 := by positivity
    have hb := Real.log_le_sub_one_of_pos (div_pos hv hn')
    rw [Real.log_div hv.ne' hn'.ne'] at hb
    have hd := mul_le_mul_of_nonneg_right hb hn'.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hn'.ne'] at hd
    rw [Nat.cast_succ]
    linarith only [hd, ih]


theorem T_eq_prodDivPrefix {n : ℕ} (hn : 0 < n) :
    T n = prodDivPrefix n n := by
  classical
  have he : (divisorList n).toFinset = n.divisors := by
    ext d
    rw [List.mem_toFinset, mem_divisorList hn, Nat.mem_divisors]
    exact ⟨fun h => ⟨h,hn.ne'⟩, And.left⟩
  rw [T, ← he, List.prod_toFinset (fun d => d) (divisorList_nodup n)]
  simp [divisorList, prodDivPrefix]

theorem divisor_log {n : ℕ} (hn : 0<n) :
    log (T n : ℝ) ≤ Real.sqrt (n:ℝ) * log (n:ℝ) := by
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hnS : ((n.sqrt : ℕ):ℝ) ≤ Real.sqrt (n:ℝ) :=
    (Real.le_sqrt (by positivity) hn0).mpr (by rw [pow_two]; exact_mod_cast Nat.sqrt_le n)
  have hTau : (tauList n:ℝ) ≤ 2*Real.sqrt (n:ℝ) := by
    have HR : (tauList n : ℝ) ≤ 2 * (n.sqrt : ℝ) := by exact_mod_cast tau_le_twice_sqrt hn
    linarith
  have hlog0 : 0 ≤ log (n:ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn)
  have hmul := mul_le_mul_of_nonneg_right hTau hlog0
  have hD := divisor_product_squared hn
  rw [← T_eq_prodDivPrefix hn] at hD
  have hDR : (T n:ℝ)^2 = (n:ℝ) ^ (tauList n) := by exact_mod_cast hD
  have hLog := congrArg Real.log hDR
  rw [Real.log_pow,Real.log_pow] at hLog
  norm_num at hLog
  linarith only [hLog,hmul]

theorem quotient_log_lower {n Q : ℕ} (hn : 0<n) (hQ : 0<Q) (hd : Q ∣ T n) :
    (n:ℝ)*(log (n:ℝ)-1) - Real.sqrt (n:ℝ)*log (n:ℝ) ≤
      log ((n.factorial / Q : ℕ):ℝ) := by
  have he := quotient_exact hd
  have hp := Nat.factorial_pos n
  have hT : 0 < T n := Nat.pos_of_ne_zero (fun hz => by
    rw [partition, hz, zero_mul] at hp
    omega)
  have hQP : 0 < n.factorial/Q := Nat.pos_of_ne_zero (fun hz => by
    rw [hz, zero_mul] at he
    omega)
  have hlog := congrArg (fun t : ℕ => Real.log (t:ℝ)) he
  push_cast at hlog
  rw [Real.log_mul (by exact_mod_cast hQP.ne') (by exact_mod_cast hQ.ne')] at hlog
  have h1 := brocard_fact_log n
  have h2 := divisor_log hn
  have h3 := Real.log_le_log (show (0:ℝ) < Q by exact_mod_cast hQ)
    (show (Q:ℝ) ≤ T n by exact_mod_cast Nat.le_of_dvd hT hd)
  linarith only [hlog,h1,h2,h3]

#print axioms quotient_log_lower
end KihelDivisors
