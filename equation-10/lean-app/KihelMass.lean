module
public import KihelHeight
public import KihelCheby
public import KihelBranches
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single dominating valuation profile for the odd prime-power and
    admissible composite branches. Prime powers are charged by ψ, not θ. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Kihel.Reduced

open Finset Nat
open scoped Nat Chebyshev ArithmeticFunction
open OAI.NumberTheory.Beal.Cyclic.Kihel

def stepK (i : ℕ) : ℕ := [2,4,5,7,8,10,11,13,14][i]!
def stepD (i : ℕ) : ℝ := (([264,72,72,58,40,31,26,19,16][i]! : ℕ):ℝ)/1000

private lemma step_range (i : Fin 9) : 1 ≤ stepK i.val ∧ stepK i.val ≤ 14 := by
  have hi := i.isLt
  generalize i.val=j at *
  interval_cases j <;> decide

private lemma stepD_nonneg (i : Fin 9) : 0 ≤ stepD i.val := by
  unfold stepD; positivity

private lemma table_count {b i : ℕ} (hb : 3≤b) (hi : i<9) :
    i+2 ≤ ((Ioc 0 (stepK i)).filter (fun k ↦ ¬b∣k)).card := by
  by_cases hb14 : b≤14
  · interval_cases i <;> interval_cases b <;> decide
  · have hh : stepK i ≤ 14 := (step_range ⟨i,hi⟩).2
    have H : ((Ioc 0 (stepK i)).filter (fun k ↦ ¬b∣k)) = Ioc 0 (stepK i) := by
      apply filter_true_of_mem
      intro k hk hk'
      have h := mem_Ioc.mp hk
      have hh' := Nat.le_of_dvd h.1 hk'
      omega
    rw [H]
    simp only [Nat.card_Ioc, tsub_zero]
    interval_cases i <;> decide

theorem small_coprime_list {n : ℕ} (hn : 2<n) (ho : Odd n)
    (h : IsPrimePow n ∨ ∀ p∈n.primeFactors, p%8=1 ∨ p%8=7) :
    ∃ b : ℕ, 3≤b ∧ ∀ k : ℕ, 0<k → k≤14 → ¬b∣k → n.Coprime k := by
  rcases h with hpw | ha
  · obtain ⟨p,u,hp,hu,he⟩ := (isPrimePow_nat_iff n).mp hpw
    have hp3 : 3≤p := by
      have hpp := hp.two_le
      by_contra! h
      have e : p=2 := by omega
      rw [e] at he
      have hd : 2∣n := he ▸ dvd_pow_self 2 (by omega)
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
    exact ⟨p,hp3,fun k _ _ hk ↦ he ▸ (coprime_pow_left_iff (by omega) p k).mpr
      (hp.coprime_iff_not_dvd.mpr hk)⟩
  · refine ⟨7,by decide,?_⟩
    intro k hk0 hk14 h7
    by_contra hc
    obtain ⟨p,hp,hpn,hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpa := ha p (Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩)
    have hple := (Nat.le_of_dvd hk0 hpk).trans hk14
    have hp7 : p=7 := by
      interval_cases p
      all_goals norm_num at hpa
      all_goals first | decide | (revert hp; decide)
    exact h7 (hp7 ▸ hpk)

theorem factor_step {n b p : ℕ} (hb : 3≤b)
    (hcop : ∀ k : ℕ, 0<k → k≤14 → ¬b∣k → n.Coprime k)
    (hp : p.Prime) (hpn : ¬p∣n) (i : Fin 9) (he : p*stepK i.val≤n) :
    i.val+2 ≤ (R n).factorization p := by
  have hcount := table_count hb i.isLt
  have hz : ((Ioc 0 (stepK i.val)).filter (fun k ↦ ¬b∣k)) ⊆
      indices n ∩ Ioc 0 (stepK i.val) := by
    intro k hk
    obtain ⟨hk0,hk1⟩ := mem_Ioc.mp (mem_filter.mp hk).1
    have hkb := (mem_filter.mp hk).2
    have hkn := (Nat.mul_le_mul_right (stepK i.val) hp.one_le).trans he
    exact mem_inter.mpr ⟨mem_indices.mpr ⟨hk0,hk1.trans (by simpa using hkn),
      hcop k hk0 (hk1.trans (step_range i).2) hkb⟩,(mem_filter.mp hk).1⟩
  exact hcount.trans ((card_le_card hz).trans (factor_count hp hpn he))

private def profile (n p : ℕ) : ℝ :=
  0.736 - ∑ i : Fin 9, if p*stepK i.val≤n then stepD i.val else 0

private lemma coeff_sum : ∑ i : Fin 9, stepD i.val = (0.598:ℝ) := by
  norm_num [Fin.sum_univ_succ,stepD]

private lemma profile_nonneg (n p : ℕ) : 0 ≤ profile n p := by
  have h : (∑ i : Fin 9, if p*stepK i.val≤n then stepD i.val else 0) ≤
      ∑ i : Fin 9, stepD i.val := by
    apply sum_le_sum
    intro i _
    split <;> simp [stepD_nonneg]
  rw [coeff_sum] at h
  unfold profile
  linarith

private lemma err_table (k : ℕ) :
    err k ≤ (0.736:ℝ) - ∑ i : Fin 9, if i.val+2≤k then stepD i.val else 0 := by
  by_cases h : k<10
  · interval_cases k <;> norm_num [err, Fin.sum_univ_succ,stepD]
  · have hh : ∀ i : Fin 9, i.val+2≤k := fun i ↦ by have := i.isLt; omega
    simp_rw [if_pos (hh _),coeff_sum]
    obtain ⟨t, rfl⟩ : ∃ t, k=t+10 := ⟨k-10,by omega⟩
    change (0.138:ℝ) ≤ _
    norm_num

private lemma err_le_profile {n p k : ℕ} (h : ∀ i : Fin 9, p*stepK i.val≤n → i.val+2≤k) :
    err k ≤ profile n p := by
  apply (err_table _).trans
  unfold profile
  apply sub_le_sub_left
  apply sum_le_sum
  intro i _
  by_cases hi : p*stepK i.val≤n
  · simp [hi,h i hi]
  · simp [hi]; split <;> simp [stepD_nonneg]

private lemma profile_sum (n : ℕ) :
    (∑ p ∈ Ioc 0 n, profile n p * Λ p) =
      0.736*ψ (n:ℝ) - ∑ i : Fin 9, stepD i.val * ψ ((n:ℝ)/stepK i.val) := by
  have H (i : Fin 9) :
      (∑ p ∈ Ioc 0 n, (if p*stepK i.val≤n then stepD i.val else (0:ℝ))*Λ p) =
        stepD i.val * ψ ((n:ℝ)/stepK i.val) := by
    have hi : 0<stepK i.val := (step_range i).1
    have ht : (Ioc 0 n).filter (fun p ↦ p*stepK i.val≤n) = Ioc 0 (n/stepK i.val) := by
      ext k
      simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hi]
      constructor
      · intro h; exact ⟨h.1.1,h.2⟩
      · intro h
        have hle := (Nat.mul_le_mul_left k (step_range i).1).trans h.2
        exact ⟨⟨h.1,by simpa using hle⟩,h.2⟩
    simp_rw [ite_mul,zero_mul,← Finset.sum_filter,ht]
    rw [← Finset.mul_sum, Chebyshev.psi, Nat.floor_div_eq_div]
  unfold profile
  simp_rw [sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [H,← Finset.mul_sum]
  simp [Chebyshev.psi]

theorem mass_bound {n A B : ℕ} (hn : 1000000≤n)
    (hs : ∀ p : Nat.Primes, 0 < A.factorization p.val+B.factorization p.val →
      p.val≤n ∧ ∀ i : Fin 9, p.val*stepK i.val≤n → i.val+2≤A.factorization p.val+B.factorization p.val) :
    weightMass A B < (0.6446:ℝ)*n := by
  classical
  have hf : weightMass A B =
      ∑ p ∈ (Ioc 0 n).filter Nat.Prime, err (A.factorization p+B.factorization p)*Real.log p := by
    unfold weightMass OAI.NumberTheory.Beal.Cyclic.primeSum loss
    refine (finsum_subtype_eq_finsum_cond (f := fun p : ℕ ↦
      err (A.factorization p+B.factorization p)*Real.log p) Nat.Prime).trans ?_
    apply finsum_cond_eq_sum_of_cond_iff
    intro p hp
    constructor
    · intro h
      have hm : 0<A.factorization p+B.factorization p := by
        by_contra! he
        have h0 : A.factorization p+B.factorization p=0 := by omega
        exact hp (by simp [h0,err])
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h.pos,(hs ⟨p,h⟩ hm).1⟩,h⟩
    · exact fun h ↦ (mem_filter.mp h).2
  rw [hf]
  have h1 : (∑ p ∈ (Ioc 0 n).filter Nat.Prime,
      err (A.factorization p+B.factorization p)*Real.log p) ≤
      ∑ p ∈ Ioc 0 n, profile n p*Λ p := by
    rw [Finset.sum_filter]
    refine sum_le_sum fun p _ ↦ ?_
    by_cases hp : p.Prime
    · rw [if_pos hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hp.one_le))
      by_cases hm : 0<A.factorization p+B.factorization p
      · exact err_le_profile ((hs ⟨p,hp⟩ hm).2)
      · have h0 : A.factorization p+B.factorization p=0 := by omega
        simpa [h0, err] using profile_nonneg n p
    · simp [hp, mul_nonneg (profile_nonneg n p) (ArithmeticFunction.vonMangoldt_nonneg)]
  rw [profile_sum] at h1
  apply h1.trans_lt
  have hn' : (1000000:ℝ)≤n := by exact_mod_cast hn
  have hb := Kihel.Cheby.psi_upper hn'
  have hlow (i : Fin 9) : 0.92*((n:ℝ)/stepK i.val) ≤ ψ ((n:ℝ)/stepK i.val) := by
    have hi : (stepK i.val:ℝ)≤14 := by exact_mod_cast (step_range i).2
    have hi0 : 0<(stepK i.val:ℝ) := by exact_mod_cast (step_range i).1
    apply (Kihel.Cheby.psi_lower ?_).le
    apply (le_div_iff₀ hi0).2
    linarith
  have hc : (∑ i : Fin 9, stepD i.val * (0.92*((n:ℝ)/stepK i.val))) ≤
      ∑ i : Fin 9, stepD i.val * ψ ((n:ℝ)/stepK i.val) := by
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hlow i) (stepD_nonneg i)
  norm_num [Fin.sum_univ_succ,stepK,stepD] at hc ⊢
  linarith

end Kihel.Reduced
