module

/-
Adapted from Tariolle/kihel-luca at 927929b7a62949cc539679772aafe18cdd0842fc,
equation-10/lean-app/KihelMass.lean; see upstream LICENSE and NOTICE.
-/
public import KihelDivisorsSpectral
public import KihelLcmMass
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

noncomputable section
namespace KihelDivisors
open Finset Nat
open scoped Nat Chebyshev ArithmeticFunction
open OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Kihel

def stepK (i : ℕ) : ℕ := [2,3,4,5,6,7,8,9,10][i]!
def stepD (i : ℕ) : ℝ := (([264,72,72,58,40,31,26,19,16][i]! : ℕ):ℝ)/1000

private lemma step_range (i : Fin 9) : 1 ≤ stepK i.val ∧ stepK i.val ≤ 10 := by
  have hi := i.isLt
  generalize i.val=j at *
  interval_cases j <;> decide

private lemma stepD_nonneg (i : Fin 9) : 0 ≤ stepD i.val := by
  unfold stepD; positivity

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


private lemma factorial_ge {n p k : ℕ} (hp : p.Prime) (hk : p*k ≤ n) :
    k ≤ n.factorial.factorization p := by
  have H := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero (p*k))
    (Nat.factorial_ne_zero n)).mpr (Nat.factorial_dvd_factorial hk) p
  rw [Nat.factorization_factorial_mul hp] at H
  omega

theorem upper_mass {n Q A : ℕ} (hn : 0 < n) (hQ : 0 < Q) (hd : Q ∣ T n)
    (hA : 0 < A) (hM : n.factorial / Q = 4*(A*(A+1))) :
    weightMass A (A+1) ≤ lowerW n + 0.736 * Real.log (2*(n:ℝ)) := by
  classical
  let base : Nat.Primes → ℝ := fun p => if p.val ≤ n then profile n p.val else 0
  have hf : base.HasFiniteSupport := by
    refine ((Set.finite_le_nat n).preimage Subtype.val_injective.injOn).subset ?_
    intro p hp
    by_contra he
    exact hp (by have he' : ¬ p.val ≤ n := he; simp [base, he'])
  have hj : HasPrimeSum base (primeSum base) := ⟨hf,rfl⟩
  have hcorr := (HasPrimeSum.factorization (2*n)).const_mul 0.736
  have hp0 (p : Nat.Primes) : 0 ≤ base p := by
    unfold base
    split <;> simp [profile_nonneg]
  have hbound (p : Nat.Primes) : loss A (A+1) p ≤
      base p + 0.736 * ((2*n).factorization p.val : ℝ) := by
    by_cases hbad : p.val ∣ 2*n
    · have hfac := (p.property.dvd_iff_one_le_factorization (by omega : 2*n ≠ 0)).mp hbad
      have hfac' : (1:ℝ) ≤ ((2*n).factorization p.val : ℝ) := by exact_mod_cast hfac
      have he := (err_table (A.factorization p.val + (A+1).factorization p.val)).trans
        (sub_le_self _ (sum_nonneg (fun i _ => by split <;> simp [stepD_nonneg])))
      dsimp [loss]
      linarith only [he, hfac', hp0 p]
    · have hAB := Nat.factorization_mul hA.ne' (Nat.succ_ne_zero A)
      have hfac := quotient_factorization_off_bad hQ hd p.property hbad hA hM
      rw [hAB,Finsupp.add_apply] at hfac
      by_cases hp : p.val ≤ n
      · have hb := err_le_profile (n := n) (p := p.val)
          (k := A.factorization p.val + (A+1).factorization p.val)
          (fun i hi => by
            have hz := factorial_ge p.property hi
            rw [hfac] at hz
            have he : stepK i.val = i.val+2 := by
              have hi' := i.isLt
              generalize i.val=j at *
              interval_cases j <;> decide
            rw [← he]
            simpa only [Nat.succ_eq_add_one] using hz)
        simpa [loss, base, hp, Nat.factorization_eq_zero_of_not_dvd hbad] using hb
      · have hz := Nat.factorization_factorial_eq_zero_of_lt (by omega : n < p.val)
        rw [hfac] at hz
        simp [loss, base, hp, hz, err, Nat.factorization_eq_zero_of_not_dvd hbad]
  have hs := hj.add hcorr
  have ht : weightMass A (A+1) ≤ primeSum base + 0.736*Real.log ((2*n:ℕ):ℝ) := by
    rw [← hs.eq]
    exact finsum_le_finsum ((loss_finite _ _).mul_left _) (hs.fin.mul_left _)
      (fun p => mul_le_mul_of_nonneg_right (hbound p)
        (Real.log_nonneg (by exact_mod_cast p.property.one_le)))
  have hb : primeSum base =
      ∑ p ∈ (Ioc 0 n).filter Nat.Prime, profile n p*Real.log p := by
    unfold primeSum
    refine (finsum_subtype_eq_finsum_cond (f := fun p : ℕ ↦
      (if p≤n then profile n p else 0)*Real.log p) Nat.Prime).trans ?_
    have he := finsum_cond_eq_sum_of_cond_iff (p := Nat.Prime) (t := (Ioc 0 n).filter Nat.Prime)
      (f := fun p : ℕ ↦ (if p≤n then profile n p else 0)*Real.log p) ?_
    · refine he.trans (Finset.sum_congr rfl ?_)
      intro p hp
      have hk := (mem_Ioc.mp (mem_filter.mp hp).1).2
      simp [hk]
    · intro p hp
      constructor
      · intro hp'
        have hk : p ≤ n := by by_contra h; simp [h] at hp
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp'.pos,hk⟩,hp'⟩
      · exact fun h => (mem_filter.mp h).2
  have hw : primeSum base ≤ ∑ p ∈ Ioc 0 n, profile n p*Λ p := by
    rw [hb, Finset.sum_filter]
    refine sum_le_sum fun p _ ↦ ?_
    by_cases hp : p.Prime
    · rw [if_pos hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp, mul_nonneg (profile_nonneg n p) ArithmeticFunction.vonMangoldt_nonneg]
  rw [profile_sum] at hw
  norm_num [Fin.sum_univ_succ,stepK,stepD,lowerW] at hw ⊢
  push_cast at ht
  linarith only [ht,hw]

#print axioms upper_mass
end KihelDivisors
