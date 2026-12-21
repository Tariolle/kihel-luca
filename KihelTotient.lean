module
public import KihelBranches
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import OAI.NumberTheory.Beal.Numerics

/-! Explicit lower bound for the totient factorial in the remaining branches of (10). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxErrors 40

namespace Kihel.Reduced

open Finset Nat
open scoped Nat

def admissiblePrime (p : ℕ) : Prop := p.Prime ∧ (p%8=1 ∨ p%8=7)

private def first (i : ℕ) : ℕ :=
  if i=0 then 7 else if i=1 then 17 else if i=2 then 23 else if i=3 then 31 else 41

private lemma first_exhaust {i p : ℕ} (hi : i<5) (hp : admissiblePrime p)
    (hlt : p < first i) : p ∈ (range i).image first := by
  obtain ⟨hp,hp8⟩ := hp
  interval_cases i
  all_goals norm_num [first] at hlt
  all_goals interval_cases p
  all_goals norm_num at hp8
  all_goals first | decide | (revert hp; decide)

private lemma rank_ge {S : Finset ℕ} (Hadm : ∀ p∈S, admissiblePrime p)
    (i : Fin S.card) (hi : i.val<5) :
    first i.val ≤ S.orderEmbOfFin rfl i := by
  by_contra! h
  let e := (S.orderEmbOfFin rfl).toEmbedding
  have hs : (Iic i).map e ⊆ (range i.val).image first := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    exact first_exhaust hi (Hadm _ (S.orderEmbOfFin_mem rfl j)) <|
      lt_of_le_of_lt ((S.orderEmbOfFin rfl).monotone (mem_Iic.mp hj)) h
  have hc := (card_le_card hs).trans (card_image_le (s:=range i.val) (f:=first))
  rw [card_map, Fin.card_Iic, card_range] at hc
  omega

private def f (p : ℕ) : ℝ := ((p-1:ℕ):ℝ)/p
private def ρ (S : Finset ℕ) : ℝ := ∏ p∈S, f p
private def Q (S : Finset ℕ) : ℕ := ∏ p∈S, (p-1)

private lemma f_pos {p : ℕ} (hp : 2≤p) : 0 < f p := by
  unfold f
  exact _root_.div_pos (by exact_mod_cast (show 0<p-1 by omega))
    (by exact_mod_cast (show 0<p by omega))

private lemma f_mono {p q : ℕ} (hp : 0<p) (hpq : p≤q) : f p ≤ f q := by
  have hq : 0<q := hp.trans_le hpq
  have hp0 : 0<(p:ℝ) := by exact_mod_cast hp
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq
  have hpq' : (p:ℝ)≤q := by exact_mod_cast hpq
  unfold f
  rw [Nat.cast_sub (show 1≤p by omega), Nat.cast_sub (show 1≤q by omega), Nat.cast_one]
  rw [div_le_div_iff₀ hp0 hq0]
  nlinarith

private lemma ρ_pos {S : Finset ℕ} (h : ∀ p∈S, admissiblePrime p) : 0 < ρ S := by
  unfold ρ
  exact prod_pos fun p hp ↦ f_pos (h p hp).1.two_le

private lemma Q_pos {S : Finset ℕ} (h : ∀ p∈S, admissiblePrime p) : 0 < Q S := by
  unfold Q
  exact prod_pos fun p hp ↦ by have := (h p hp).1.two_le; omega

private lemma ρ_first {S : Finset ℕ} (h : ∀ p∈S, admissiblePrime p) (hS : S.card ≤ 5) :
    (∏ i ∈ range S.card, f (first i)) ≤ ρ S := by
  rw [Finset.prod_range (fun i : ℕ ↦ f (first i))]
  have he : ρ S = ∏ i : Fin S.card, f (S.orderEmbOfFin rfl i) := by
    conv_lhs => rw [ρ, ← Finset.map_orderEmbOfFin_univ S rfl,Finset.prod_map]
    rfl
  rw [he]
  refine prod_le_prod₀ (s:=Finset.univ) (fun i _ ↦ (f_pos ?_).le)
    (fun i _ ↦ f_mono ?_ (rank_ge h i (by have := i.isLt; omega)))
  all_goals unfold first; split_ifs <;> decide

private lemma Q_first {S : Finset ℕ} (h : ∀ p∈S, admissiblePrime p) (hS : S.card ≤ 5) :
    (∏ i ∈ range S.card, (first i-1)) ≤ Q S := by
  rw [Finset.prod_range (fun i : ℕ ↦ first i - 1)]
  have he : Q S = ∏ i : Fin S.card, (S.orderEmbOfFin rfl i-1) := by
    conv_lhs => rw [Q, ← Finset.map_orderEmbOfFin_univ S rfl,Finset.prod_map]
    rfl
  rw [he]
  exact prod_le_prod (s:=Finset.univ) fun i _ ↦
    Nat.sub_le_sub_right (rank_ge h i (by have := i.isLt; omega)) 1

private lemma Q_large {S : Finset ℕ} (hS : 5 ≤ S.card)
    (h : ∀ p∈S, admissiblePrime p) :
    (0.72:ℝ)*13 < ρ S * (Real.log (Q S) - 1) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h5 : S.card=5
    · have hρ := ρ_first h h5.le
      have hQ := Q_first h h5.le
      rw [h5] at hρ hQ
      norm_num [Finset.prod_range_succ,first,f] at hρ hQ
      have hρ' : (0.72:ℝ)<ρ S := by linarith
      have h' : (2534400:ℝ) ≤ Q S := by exact_mod_cast hQ
      have hQ' : (14:ℝ)<Real.log (Q S) :=
        (show (14:ℝ)<Real.log 2534400 by beal_num).trans_le
          (Real.log_le_log (by norm_num) h')
      nlinarith [mul_pos (sub_pos.2 hρ') (show 0<(13:ℝ) by norm_num),
        mul_pos (ρ_pos h) (sub_pos.2 hQ')]
    have hne : S.Nonempty := card_pos.mp (by omega)
    let p := S.max' hne
    let T := S.erase p
    have hp : p∈S := S.max'_mem hne
    have ht : T ⊂ S := erase_ssubset hp
    have he : insert p T = S := insert_erase hp
    have hT : 5 ≤ T.card := by
      have hh := card_erase_of_mem hp
      dsimp [T]; omega
    have hTp (q : ℕ) (hq : q∈T) : q<p := S.lt_max'_of_mem_erase_max' hne hq
    have hTm : ∀ q∈T, admissiblePrime q := fun q hq ↦ h q (mem_of_mem_erase hq)
    have hpc : 2≤p := (h p hp).1.two_le
    have hp' : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
    have htcard : T.card ≤ p-1 := by
      have hsub : T ⊆ Ico 1 p := fun q hq ↦ mem_Ico.mpr
        ⟨(hTm q hq).1.one_le,hTp q hq⟩
      simpa using card_le_card hsub
    have hQ : Q T ≤ (p-1)^T.card := by
      rw [Q, ← Finset.prod_const]
      exact prod_le_prod fun q hq ↦
        Nat.sub_le_sub_right (hTp q hq).le 1
    have p1 : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast (show 0<p-1 by omega)
    have hn1 : (1:ℝ) ≤ ((p-1:ℕ):ℝ) := by exact_mod_cast (show 1≤p-1 by omega)
    have hlogs := Real.log_le_log (show (0:ℝ)<Q T by exact_mod_cast Q_pos hTm)
      (by exact_mod_cast hQ : (Q T:ℝ) ≤ (((p-1:ℕ):ℝ)^T.card))
    rw [Real.log_pow] at hlogs
    have htcard' : (T.card : ℝ) ≤ ((p-1:ℕ):ℝ) := by exact_mod_cast htcard
    have hbound := hlogs.trans (mul_le_mul_of_nonneg_right htcard' (Real.log_nonneg hn1))
    have hρ : ρ S = f p * ρ T := by rw [← he,ρ,prod_insert (notMem_erase _ _), ← ρ]
    have hQe : Q S = (p-1)*Q T := by rw [← he,Q,prod_insert (notMem_erase _ _),← Q]
    have hqt : (0:ℝ)<Q T := by exact_mod_cast Q_pos hTm
    have hdelta : 0 ≤ (((p-1:ℕ):ℝ)*Real.log ((p-1:ℕ):ℝ) - Real.log (Q T)+1) := by linarith
    have hmon : ρ T*(Real.log (Q T)-1) ≤ ρ S*(Real.log (Q S)-1) := by
      rw [hρ,hQe, Nat.cast_mul, Real.log_mul p1.ne' hqt.ne',f]
      apply (le_of_mul_le_mul_right ?_ hp')
      calc
        (ρ T * (Real.log (Q T) - 1)) * (p:ℝ) ≤
          ((ρ T * (Real.log (Q T) - 1)) * (p:ℝ)) +
          ρ T * ((((p-1:ℕ):ℝ))*Real.log ((p-1:ℕ):ℝ) - Real.log (Q T)+1) :=
          le_add_of_nonneg_right (mul_nonneg (ρ_pos hTm).le hdelta)
        _ = ((((p-1:ℕ):ℝ)/(p:ℝ)*ρ T)*
          (Real.log ((p-1:ℕ):ℝ)+Real.log (Q T)-1))*(p:ℝ) := by
          rw [Nat.cast_sub (show 1≤p by omega),Nat.cast_one]
          field_simp [hp'.ne']
          ring
    exact (ih T ht hT hTm).trans_le hmon

private lemma ρ_small {S : Finset ℕ} (h1 : S.card≤4)
    (h : ∀ p∈S, admissiblePrime p) : (0.7467:ℝ)<ρ S := by
  have hh := ρ_first h (by omega)
  generalize he : S.card = k at *
  interval_cases k <;> norm_num [Finset.prod_range_succ, first, f] at hh <;> linarith

private lemma totient_ratio {n : ℕ} (hn : 0<n) :
    (n.totient:ℝ) = n*ρ n.primeFactors := by
  have hh := congrArg (fun x:ℚ ↦ (x:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at hh
  rw [hh,ρ]
  congr 1
  apply prod_congr rfl
  intro p hp
  have hp1 := (prime_of_mem_primeFactors hp).one_le
  have hp0 : (0:ℝ)<p := by exact_mod_cast (prime_of_mem_primeFactors hp).pos
  rw [f,Nat.cast_sub hp1,Nat.cast_one]
  field_simp

private lemma Q_le_totient {n : ℕ} (hn : 0<n) : Q n.primeFactors ≤ n.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul, ← Q]
  exact Nat.le_mul_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
    (Finset.prod_pos fun p hp ↦ (prime_of_mem_primeFactors hp).pos))

private lemma fact_log {n : ℕ} (hn : 1<n) :
    (n.totient:ℝ)*(Real.log (n.totient)-1) ≤ Real.log (R n) := by
  have h := Real.le_sum_log_nat n.totient
  rw [Real.sum_log_eq_log_factorial] at h
  apply le_trans (by linarith : (n.totient:ℝ)*(Real.log n.totient-1) ≤ Real.log n.totient.factorial)
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast fact_totient_le_R hn)

theorem log_R_admissible {n : ℕ} (hn : 1000000≤n)
    (h : ∀ p∈n.primeFactors, admissiblePrime p) :
    (0.645:ℝ)*n < 0.069 * Real.log (R n) := by
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ht := totient_ratio (show 0<n by omega)
  have hR := fact_log (show 1<n by omega)
  have hh : (0.645:ℝ)/0.069 < ρ n.primeFactors*(Real.log n.totient-1) := by
    by_cases hs : 5 ≤ n.primeFactors.card
    · have hL := Q_large hs h
      have hlog := Real.log_le_log (show (0:ℝ)<Q n.primeFactors by exact_mod_cast Q_pos h)
        (by exact_mod_cast Q_le_totient (show 0<n by omega) :
          (Q n.primeFactors:ℝ) ≤ n.totient)
      nlinarith [mul_le_mul_of_nonneg_left hlog (ρ_pos h).le]
    have hρ := ρ_small (by omega) h
    have h1 : (746700:ℝ) ≤ n.totient := by
      rw [ht]
      have hN' : (1000000:ℝ)≤n := by exact_mod_cast hn
      nlinarith [mul_le_mul_of_nonneg_right hρ.le hN.le,
        mul_le_mul_of_nonneg_left hN' (show (0:ℝ)≤0.7467 by norm_num)]
    have h2 := (show (13.52:ℝ)<Real.log 746700 by beal_num).trans_le
      (Real.log_le_log (by norm_num) h1)
    nlinarith [mul_pos (sub_pos.2 hρ) (show (0:ℝ)<12.52 by norm_num),
      mul_pos (ρ_pos h) (sub_pos.2 h2)]
  have hrw : (n.totient:ℝ)*(Real.log n.totient-1) =
      (n:ℝ)*(ρ n.primeFactors*(Real.log n.totient-1)) := by rw [ht]; ring
  rw [hrw] at hR
  nlinarith [mul_pos (sub_pos.2 hh) hN]

theorem log_R_primePow {n p a : ℕ} (hn : 1000000≤n) (hp : p.Prime) (ha : 0<a)
    (he : p^a=n) (h : 5≤p ∨ p=3 ∧ 6000000≤n) :
    (0.645:ℝ)*n < 0.069 * Real.log (R n) := by
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have he2 : (n.totient:ℝ) = (n:ℝ)*f p := by
    rw [← he, Nat.totient_prime_pow hp ha]
    unfold f
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    simp [pow_succ]
    field_simp [show (p:ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
  have hR := fact_log (show 1<n by omega)
  have hh : (0.645:ℝ)/0.069 < f p*(Real.log n.totient-1) := by
    rcases h with hp5 | ⟨rfl,hn6⟩
    · have hρ : (0.8:ℝ)≤f p := (by norm_num [f] : (0.8:ℝ) ≤ f 5).trans (f_mono (by decide) hp5)
      have h1 : (800000:ℝ) ≤ n.totient := by
        rw [he2]
        have hN' : (1000000:ℝ)≤n := by exact_mod_cast hn
        nlinarith [mul_le_mul_of_nonneg_right hρ hN.le,
          mul_le_mul_of_nonneg_left hN' (show (0:ℝ)≤0.8 by norm_num)]
      have h2 := (show (13.52:ℝ)<Real.log 800000 by beal_num).trans_le
        (Real.log_le_log (by norm_num) h1)
      nlinarith [mul_le_mul_of_nonneg_right hρ (by norm_num : (0:ℝ)≤12.52),
        mul_pos (f_pos hp.two_le) (sub_pos.2 h2)]
    · have h1 : (4000000:ℝ) ≤ n.totient := by
        rw [he2]; norm_num [f]; have hN' : (6000000:ℝ)≤n := by exact_mod_cast hn6
        linarith
      have h2 := (show (15.2:ℝ)<Real.log 4000000 by beal_num).trans_le
        (Real.log_le_log (by norm_num) h1)
      norm_num [f]
      linarith
  have hrw : (n.totient:ℝ)*(Real.log n.totient-1) =
      (n:ℝ)*(f p*(Real.log n.totient-1)) := by rw [he2]; ring
  rw [hrw] at hR
  nlinarith [mul_pos (sub_pos.2 hh) hN]

end Kihel.Reduced
