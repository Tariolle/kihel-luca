/-
Analytic adaptation for Kihel–Luca (9). The height aggregation and endpoint patterns
are adapted from Tariolle/brocard-ramanujan, 064826230832ae3fdbad50cc0b242df1a528839b
(PrimeBook.lean and BrocardEndpoint.lean), Apache-2.0. The spectral inequality is verified in the pinned upstream proof sources.
-/
import KihelLuca9PackedPilot
import PrimeBook
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Beal.Numerics
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity


namespace KihelLuca9.FastDivisor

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

#print axioms tau_le_twice_sqrt
end KihelLuca9.FastDivisor

namespace KihelLuca9.Analytic
open scoped BigOperators
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
open OAI.NumberTheory.Beal.Cyclic.Brocard
open KihelLuca9.FastDivisor

def divisorProd (n : ℕ) : ℕ := prodDivPrefix n n

theorem fac_eq_factorial (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac,ih,Nat.factorial_succ,Nat.mul_comm]

theorem factorial_split (n : ℕ) : n.factorial = prodNondiv n * divisorProd n := by
  rw [← fac_eq_factorial]
  exact factorial_partition n n

theorem divisor_pos (n : ℕ) : 0 < divisorProd n := by
  have H := Nat.factorial_pos n
  rw [factorial_split] at H
  exact Nat.pos_of_ne_zero (fun he => by simp [he] at H)

theorem prime_dvd_divisorProd {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p ∣ divisorProd n) : p ∣ n := by
  have H : p ∣ divisorProd n ^ 2 := by
    rw [pow_two]
    exact dvd_trans hd (dvd_mul_right _ _)
  rw [divisorProd, divisor_product_squared hn] at H
  exact hp.dvd_of_dvd_pow H

theorem valuation_partition {n A J : ℕ} (h : PrimitiveSum A J 1)
    (hf : prodNondiv n = 4*(A*J)) (p : ℕ) :
    n.factorial.factorization p =
    (if p=2 then 2 else 0)+(A.factorization p + J.factorization p)+(divisorProd n).factorization p := by
  have ha := h.a_pos.ne'
  have hj := h.b_pos.ne'
  rw [factorial_split n,hf,Nat.factorization_mul (by positivity) (divisor_pos n).ne',
      Nat.factorization_mul (by decide) (mul_ne_zero ha hj),
      Nat.factorization_mul ha hj, show 4 = 2^2 from rfl, Nat.prime_two.factorization_pow]
  simp [Finsupp.single_apply,eq_comm]

def supportProxy (n : ℕ) : ℕ := n * (n.choose (n/2)*(n+1))

theorem fac_ge_nondiv {n p k : ℕ} (hp : p.Prime) (hk : p*k ≤ n) :
    k ≤ n.factorial.factorization p := by
  have H := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero (p*k))
    (Nat.factorial_ne_zero n)).mpr (Nat.factorial_dvd_factorial hk) p
  rw [Nat.factorization_factorial_mul hp] at H
  omega

theorem prime_cost_nondiv {n A J : ℕ} (hn : 0 < n)
    (h : PrimitiveSum A J 1) (hf : prodNondiv n = 4*(A*J))
    (h2 : 2 ≤ A.factorization 2 + J.factorization 2) (p : Nat.Primes) :
    let k := A.factorization p.val + J.factorization p.val
    (0 < k → 1 ≤ (primorial n).factorization p.val) ∧
    (k = 1 → 1 ≤ (supportProxy n).factorization p.val) := by
  have hp := p.property
  have aux := valuation_partition h hf p.val
  have hsmall : 0 < A.factorization p.val + J.factorization p.val → p.val ≤ n := by
    intro hk
    by_contra! hnp
    rw [Nat.factorization_factorial_eq_zero_of_lt hnp] at aux
    omega
  constructor
  · intro hk
    exact hp.factorization_pos_of_dvd (primorial_ne_zero _) (hp.dvd_primorial_iff.mpr (hsmall hk))
  · intro h1
    have HB : 0 < n.choose (n/2) := Nat.choose_pos (by omega)
    apply hp.factorization_pos_of_dvd (by unfold supportProxy; positivity)
    dsimp [supportProxy]
    by_cases hD : p.val ∣ divisorProd n
    · exact dvd_mul_of_dvd_left (prime_dvd_divisorProd hp hn hD) _
    · have hp2 : p.val ≠ 2 := by
        intro he
        rw [he] at h1
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hD,add_zero,ite_eq_right hp2,zero_add,h1] at aux
      have hlo : n/2 < p.val := by
        by_contra! hh
        have := fac_ge_nondiv (n:=n) (k:=2) hp (by omega)
        omega
      have hhi := hsmall (by omega)
      apply dvd_mul_of_dvd_right
      by_cases hpC : n-n/2 < p.val
      · exact dvd_mul_of_dvd_left (hp.dvd_choose hlo hpC hhi) _
      · apply dvd_mul_of_dvd_right
        exact ⟨2, by omega⟩

#print axioms prime_cost_nondiv
lemma numerical_cost_nondiv (p : Nat.Primes) (k a b : ℕ)
    (ha : 0 < k → 1 ≤ a) (hb : k = 1 → 1 ≤ b) :
    0.464 * (k:ℝ) - 0.928 * a - 0.536 * b - 1.392 * (if p.val = 3 then 1 else 0) ≤
      gain p true k + gain p false k := by
  have ha0 : (0:ℝ) ≤ a := by positivity
  have hb0 : (0:ℝ) ≤ b := by positivity
  by_cases hk0 : k = 0
  · subst k
    by_cases hp : p.val = 3 <;> norm_num [gain,hp] <;> linarith
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha (by omega)
  by_cases hk1 : k = 1
  · have h2 : (1:ℝ) ≤ b := by exact_mod_cast hb hk1
    subst k
    by_cases hp : p.val = 3 <;> norm_num [gain,hp] <;> linarith
  by_cases hp : p.val = 3 <;> norm_num [gain, rate, hp, hk0, hk1] <;> linarith

lemma pair_cost_nondiv {n A J : ℕ} (hn : 0 < n) (h : PrimitiveSum A J 1)
    (hf : prodNondiv n = 4*(A*J))
    (h2 : 2 ≤ A.factorization 2 + J.factorization 2) (p : Nat.Primes) :
    0.464 * ((A.factorization p.val : ℝ) + J.factorization p.val) -
      0.928 * (primorial n).factorization p.val -
      0.536 * (supportProxy n).factorization p.val -
      1.392 * (if p.val = 3 then 1 else 0) ≤
      contribution A J p + contribution J A p := by
  have ⟨ha,hb⟩ := prime_cost_nondiv hn h hf h2 p
  have cost := numerical_cost_nondiv p _ _ _ ha hb
  push_cast at cost
  by_cases pa : p.val ∣ A
  · have pj : ¬p.val ∣ J := fun hj =>
      p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa hj)
    simpa [contribution, Nat.factorization_eq_zero_of_not_dvd pj,
      show gain p false 0 = 0 from rfl, show gain p true 0 = 0 from rfl] using cost
  · simpa [contribution, Nat.factorization_eq_zero_of_not_dvd pa,
      show gain p false 0 = 0 from rfl, show gain p true 0 = 0 from rfl,
      add_comm] using cost

lemma compare_nondiv {f g : Nat.Primes → ℝ} {a b : ℝ}
    (hf : HasPrimeSum f a) (hg : HasPrimeSum g b) (h : ∀ p, f p ≤ g p) : a ≤ b := by
  rw [← hf.eq, ← hg.eq, primeSum, primeSum]
  refine finsum_le_finsum (hf.fin.mul_left _) (hg.fin.mul_left _) ?_
  intro p
  exact mul_le_mul_of_nonneg_right (h p) (log_nonneg (by exact_mod_cast p.property.one_le))

theorem pair_bound_nondiv {n A J : ℕ} (hg : Global Shape.Local)
    (hn : 0 < n) (h : PrimitiveSum A J 1)
    (hf : prodNondiv n = 4*(A*J))
    (h2 : 2 ≤ A.factorization 2 + J.factorization 2)
    (h3 : 5 ≤ A.factorization 3 + J.factorization 3) :
    0.464 * (log A + log J) ≤
      2 * (max (logHt A J 1 / 3) 10 + 2.333) +
      0.928 * log (primorial n) +
      0.536 * log (supportProxy n : ℝ) + 1.392 * log 3 := by
  have hp := ((((HasPrimeSum.factorization A).add (HasPrimeSum.factorization J)).const_mul 0.464).sub
    ((HasPrimeSum.factorization (primorial n)).const_mul 0.928))
  have hs := (hp.sub ((HasPrimeSum.factorization (supportProxy n)).const_mul 0.536)).sub
    (HasPrimeSum.three.const_mul 1.392)
  have hf1 : HasPrimeSum (contribution A J) (primeSum (contribution A J)) :=
    ⟨finite_contribution A J, rfl⟩
  have hf2 : HasPrimeSum (contribution J A) (primeSum (contribution J A)) :=
    ⟨finite_contribution J A, rfl⟩
  have hsum := compare_nondiv hs (hf1.add hf2) (pair_cost_nondiv hn h hf h2)
  have hleft := height_of_global hg h (by omega) h3
  have hright := height_of_global hg h.bac (by omega) (by omega)
  have eq : logHt J A 1 = logHt A J 1 := by rw [logHt,logHt,max_left_comm]
  rw [eq] at hright
  linarith


#print axioms pair_bound_nondiv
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

private theorem brocard_log_primorial (n : ℕ) :
    log (primorial n) ≤ 1.388 * n := by
  have hp : (0:ℝ) < primorial n := by exact_mod_cast primorial_pos n
  have hc : (primorial n:ℝ) ≤ (4:ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
  have hb := Real.log_le_log hp hc
  rw [Real.log_pow] at hb
  have hu : log 4 ≤ (1.388 : ℝ) := by beal_num
  rw [mul_comm (1.388:ℝ)]
  exact hb.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n))

private theorem brocard_log_binomial (n : ℕ) :
    log ((n.choose (n/2) * (n+1):ℕ):ℝ) ≤ 0.695 * n + 14 := by
  have hp : (0:ℝ) < n.choose (n/2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have hc : (n.choose (n/2):ℝ) ≤ (2:ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_two_pow n (n/2)
  have hb := Real.log_le_log hp hc
  rw [Real.log_pow] at hb
  have hu : log 2 ≤ (0.694 : ℝ) := by beal_num
  have h2 := hb.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n))
  have hv : 0 < (n:ℝ) + 1 := by positivity
  have hi := Real.log_le_sub_one_of_pos (div_pos hv (by norm_num : (0:ℝ) < 1000000))
  rw [Real.log_div hv.ne' (by norm_num)] at hi
  have ht : log 1000000 ≤ (14 : ℝ) := by beal_num
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.log_mul hp.ne' hv.ne']
  linarith only [h2, hi, ht, Nat.cast_nonneg (α := ℝ) n]


theorem divisor_log_upper {n : ℕ} (hn : 1000000 ≤ n) :
    log (divisorProd n : ℝ) ≤ 0.014 * (n:ℝ) := by
  let s : ℝ := Real.sqrt (n:ℝ)
  have hnR : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hs : (1000:ℝ) ≤ s := (Real.le_sqrt (by norm_num) hn0).mpr (by norm_num; exact hn)
  have hs0 : 0 < s := by linarith
  have hnS : ((n.sqrt : ℕ):ℝ) ≤ s :=
    (Real.le_sqrt (by positivity) hn0).mpr (by rw [pow_two]; exact_mod_cast Nat.sqrt_le n)
  have hTau : (tauList n:ℝ) ≤ 2*s := by
    have H := tau_le_twice_sqrt (by omega : 0<n)
    have HR : (tauList n : ℝ) ≤ 2 * (n.sqrt : ℝ) := by exact_mod_cast H
    linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hs0 (by norm_num : (0:ℝ) < 1000))
  rw [Real.log_div hs0.ne' (by norm_num)] at hl
  have h1000 : log (1000:ℝ) ≤ 7 := by beal_num
  have hsl : log s = log (n:ℝ) / 2 := Real.log_sqrt hn0
  have hln : log (n:ℝ) ≤ 0.014 * s := by linarith only [hl,h1000,hs,hsl]
  have hlog0 : 0 ≤ log (n:ℝ) := Real.log_nonneg (by linarith)
  have hmul := mul_le_mul hTau hln hlog0 (by linarith : 0 ≤ 2*s)
  have hs2 : s^2 = (n:ℝ) := Real.sq_sqrt hn0
  have hmul' : (tauList n:ℝ) * log (n:ℝ) ≤ 0.028 * (n:ℝ) := by
    calc
      _ ≤ (2*s) * (0.014*s) := hmul
      _ = 0.028 * s^2 := by ring
      _ = _ := by rw [hs2]
  have hD := divisor_product_squared (by omega : 0<n)
  have hDR : (divisorProd n : ℝ)^2 = (n:ℝ) ^ (tauList n) := by exact_mod_cast hD
  have hLog := congrArg Real.log hDR
  rw [Real.log_pow,Real.log_pow] at hLog
  norm_num at hLog
  linarith only [hLog,hmul']

theorem supportProxy_log_upper {n : ℕ} (hn : 1000000 ≤ n) :
    log (supportProxy n : ℝ) ≤ (0.695+0.000014)*n + 14 := by
  have hnR : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  have hc : log (1000000:ℝ) ≤ 14 := by beal_num
  have ht := Real.log_le_sub_one_of_pos (div_pos hnp (by norm_num : (0:ℝ) < 1000000))
  rw [Real.log_div hnp.ne' (by norm_num)] at ht
  have hlog : log (n:ℝ) ≤ 0.000014 * n := by linarith
  have hB : 0 < (n.choose (n/2)*(n+1):ℕ) := by
    have := Nat.choose_pos (show n/2 ≤ n by omega)
    positivity
  rw [supportProxy,Nat.cast_mul,Real.log_mul hnp.ne' (by exact_mod_cast hB.ne')]
  linarith only [hlog, brocard_log_binomial n]

theorem nondiv_endpoint {n X : ℕ} (hn : 1000000 ≤ n) (hx : 0 < X)
    (hf : prodNondiv n = 4*(X*(X+1))) :
    2 * (max (log ((X+1:ℕ):ℝ) / 3) 10 + 2.333) + 0.928 * log (primorial n) +
      0.536 * log (supportProxy n : ℝ) + 1.392 * log 3 <
    0.464 * (log X + log ((X+1:ℕ):ℝ)) := by
  have hnR : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : (13.8:ℝ) ≤ log n :=
    le_trans (by beal_num : (13.8:ℝ) ≤ log 1000000)
      (Real.log_le_log (by norm_num) hnR)
  have hfR : (n.factorial:ℝ) = 4 * (X * ((X+1:ℕ):ℝ)) * (divisorProd n:ℝ) := by
    exact_mod_cast ((factorial_split n).trans (congrArg (· * divisorProd n) hf))
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast Nat.succ_le_of_lt hx
  have hxp : (0:ℝ) < X := by exact_mod_cast hx
  have hyp : (0:ℝ) < ((X+1:ℕ):ℝ) := by positivity
  have hdp : (0:ℝ) < divisorProd n := by exact_mod_cast divisor_pos n
  have h1 := brocard_fact_log n
  rw [hfR, Real.log_mul (by positivity) hdp.ne',
    Real.log_mul (by norm_num) (mul_pos hxp hyp).ne',
    Real.log_mul hxp.ne' hyp.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have hxy : 12.786 * (n:ℝ) - 3 ≤ log X + log ((X+1:ℕ):ℝ) := by
    linarith only [h1,h2,h3,divisor_log_upper hn]
  have hyx : log ((X+1:ℕ):ℝ) ≤ 1 + log X := by
    have hle : ((X+1:ℕ):ℝ) ≤ 2*X := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hx']
    have hle' := Real.log_le_log hyp hle
    rw [Real.log_mul (by norm_num) hxp.ne'] at hle'
    linarith only [hle',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hmy : max (log ((X+1:ℕ):ℝ)/3) 10 ≤ log ((X+1:ℕ):ℝ)/3+10 := by
    have hny := Real.log_nonneg (by exact_mod_cast Nat.succ_pos X : (1:ℝ) ≤ ((X+1:ℕ):ℝ))
    exact max_le (by linarith only) (by linarith only [hny])
  linarith only [hnR,hxy,hyx,hmy,brocard_log_primorial n,supportProxy_log_upper hn,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

#print axioms divisor_log_upper
#print axioms nondiv_endpoint


theorem positive_valuations {X : ℕ} (hx : 0 < X)
    (h8 : 8 ∣ X*(X+1)) (h243 : 243 ∣ X*(X+1)) :
    2 ≤ X.factorization 2 + (X+1).factorization 2 ∧
    5 ≤ X.factorization 3 + (X+1).factorization 3 := by
  have hp : (X*(X+1)) ≠ 0 := mul_ne_zero hx.ne' (Nat.succ_ne_zero X)
  have he2 := ((Nat.factorization_le_iff_dvd (by decide : (8:ℕ) ≠ 0) hp).mpr h8) 2
  have he3 := ((Nat.factorization_le_iff_dvd (by decide : (243:ℕ) ≠ 0) hp).mpr h243) 3
  rw [show (8:ℕ) = 2^3 by decide, Nat.prime_two.factorization_pow,
    Nat.factorization_mul hx.ne' (Nat.succ_ne_zero X)] at he2
  rw [show (243:ℕ) = 3^5 by decide, Nat.prime_three.factorization_pow,
    Nat.factorization_mul hx.ne' (Nat.succ_ne_zero X)] at he3
  simp only [Finsupp.add_apply,Finsupp.single_apply] at he2 he3
  exact ⟨le_trans (by decide : 2 ≤ 3) he2,he3⟩

theorem bound_of_global (hg : Global Shape.Local)
    {n y : ℕ} (hy : prodNondiv n + 1 = y^2) : n < 1000000 := by
  by_contra! hn
  obtain ⟨X,hx,hF,h2,h3⟩ := prepare_large hn hy
  have h : PrimitiveSum X (X+1) 1 :=
    ⟨hx,by omega,by omega,by simp [Nat.coprime_self_add_right],
      by simp,by simp,Or.inr (Or.inl rfl)⟩
  obtain ⟨hv2,hv3⟩ := positive_valuations hx h2 h3
  have hb := pair_bound_nondiv hg (n:=n) (by omega) h hF hv2 hv3
  rw [logHt,max_eq_left (show 1 ≤ X+1 by omega),max_eq_right (show X ≤ X+1 by omega)] at hb
  exact (not_lt.mpr hb) (nondiv_endpoint hn hx hF)

#print axioms bound_of_global

/-- The actual, verified OAI inequality supplies the abstract global bound. -/
theorem spectral_global : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

/-- All solutions of equation (9) have index strictly below one million. -/
theorem bound {n y : ℕ} (hy : prodNondiv n + 1 = y^2) : n < 1000000 :=
  bound_of_global spectral_global hy

#print axioms spectral_global
#print axioms bound
end KihelLuca9.Analytic
