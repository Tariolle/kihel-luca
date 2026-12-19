module
public import KihelMass
public import KihelTotient
public import KihelHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OAI.NumberTheory.Beal.Numerics

/-! Large-case conclusion before importing the full global spectral theorem.
The two remaining powers of three need the same kind of finite witness as small n. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Kihel.Reduced

open Finset Nat
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Kihel

private lemma from_square {n y : ℕ} (hn : 32≤n) (ho : Odd n) (hy : R n+1=y^2) :
    ∃ A B : ℕ, PrimitiveSum A B 1 ∧ B=A+1 ∧ R n=4*(A*B) ∧
      13 ≤ A.factorization 2+B.factorization 2 := by
  have hd := twoPow_dvd_reduced hn ho
  have h2 : 2∣R n := by exact (by decide : 2 ∣ 2^15).trans hd
  have hyg : Odd y := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hh := Nat.even_iff.mp he
    have hr := Nat.mod_eq_zero_of_dvd h2
    have hyy := congrArg (·%2) hy
    simp [Nat.add_mod, pow_two, Nat.mul_mod, hr, hh] at hyy
  obtain ⟨A,hA⟩ := hyg
  let B := A+1
  have hRA : R n = 4*(A*B) := by
    have h : (2*A+1)^2=4*(A*B)+1 := by dsimp [B]; ring
    rw [hA,h] at hy
    omega
  have hAP : 0<A := by
    have hh := R_pos n
    by_contra! h
    have h0 : A=0 := by omega
    rw [hRA,h0,zero_mul,mul_zero] at hh
    omega
  have hB : 0<B := by dsimp [B]; omega
  refine ⟨A,B,⟨hAP,hB,by decide,?_,coprime_one_right _,coprime_one_right _,Or.inr (Or.inl rfl)⟩,rfl,hRA,?_⟩
  · simp [B]
  have hpos := R_ne_zero n
  have h15 := (Nat.prime_two.pow_dvd_iff_le_factorization hpos).mp hd
  rw [hRA,Nat.factorization_mul (by decide : (4:ℕ)≠0) (mul_ne_zero hAP.ne' hB.ne'),
      Nat.factorization_mul hAP.ne' hB.ne',Finsupp.add_apply,Finsupp.add_apply] at h15
  have hc : (4:ℕ).factorization 2 = 2 := by
    change (2^2:ℕ).factorization 2 = 2
    rw [Nat.factorization_pow,Finsupp.smul_apply, Nat.prime_two.factorization_self, smul_eq_mul, mul_one]
  omega

private lemma massData {n A B : ℕ} (h : PrimitiveSum A B 1) (hR : R n=4*(A*B))
    (h2 : 13≤A.factorization 2+B.factorization 2)
    {b : ℕ} (hb : 3≤b) (hc : ∀ k : ℕ, 0<k → k≤14 → ¬b∣k → n.Coprime k)
    (p : Nat.Primes) (hp : 0<A.factorization p.val+B.factorization p.val) :
    p.val≤n ∧ ∀ i : Fin 9, p.val*stepK i.val≤n → i.val+2≤A.factorization p.val+B.factorization p.val := by
  have hfact := Nat.factorization_mul h.a_pos.ne' h.b_pos.ne'
  have hf : (A*B).factorization p.val = A.factorization p.val+B.factorization p.val := by
    simp only [hfact,Finsupp.add_apply]
  have hpd : p.val ∣ A*B :=
    (p.property.dvd_iff_one_le_factorization (mul_ne_zero h.a_pos.ne' h.b_pos.ne')).mpr (hf.symm ▸ hp)
  have hpR : p.val ∣ R n := hR ▸ dvd_mul_of_dvd_right hpd 4
  refine ⟨prime_in_R_le p.property hpR,?_⟩
  intro i hi
  by_cases hp2 : p.val=2
  · rw [hp2]
    have hi0 := i.isLt
    omega
  have hp4 : (4:ℕ).factorization p.val=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    apply hp2
    have h := p.property.dvd_of_dvd_pow (show p.val ∣ 2^2 from hd)
    exact (Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp h
  have he : (R n).factorization p.val = A.factorization p.val+B.factorization p.val := by
    rw [hR,Nat.factorization_mul (by decide : (4:ℕ)≠0)
      (mul_ne_zero h.a_pos.ne' h.b_pos.ne'),Finsupp.add_apply,hp4,zero_add,hf]
  rw [← he]
  exact factor_step hb hc p.property (prime_in_R_not_dvd p.property hpR) i hi

private lemma height_small {A B : ℕ} (ha : 0<A) (h : B=A+1) :
    logHt A B 1 ≤ (Real.log A+Real.log B+Real.log 2)/2 := by
  have hB : 0<B := by omega
  have hab : A≤B := by omega
  have h1 : 1≤B := by omega
  have hB2 : B*B ≤ 2*(A*B) := by
    have hBA : B≤2*A := by omega
    exact (Nat.mul_le_mul_right B hBA).trans_eq (by ring)
  have hl := Real.log_le_log (show (0:ℝ)<(B:ℝ)*(B:ℝ) by positivity)
    (show (B:ℝ)*(B:ℝ)≤2*((A:ℝ)*(B:ℝ)) from by exact_mod_cast hB2)
  have hAp : 0<(A:ℝ) := by exact_mod_cast ha
  have hBp : 0<(B:ℝ) := by exact_mod_cast hB
  rw [Real.log_mul hBp.ne' hBp.ne', Real.log_mul (by norm_num) (mul_ne_zero hAp.ne' hBp.ne'),
    Real.log_mul hAp.ne' hBp.ne'] at hl
  simp only [logHt,max_eq_left h1,max_eq_right hab]
  linarith

theorem upper_of_global (hg : Global Shape.Local) {n y : ℕ}
    (hn : 1000000≤n) (ho : Odd n) (hy : R n+1=y^2)
    (hsmall : IsPrimePow n ∨ ∀ p∈n.primeFactors, p%8=1 ∨ p%8=7) :
    (0.069:ℝ)*Real.log (R n) < (0.6446:ℝ)*n+21 := by
  obtain ⟨A,B,hAB,he,hR,h2⟩ := from_square (by omega) ho hy
  obtain ⟨b,hb,hc⟩ := small_coprime_list (by omega) ho hsmall
  have hmass := mass_bound hn (massData hAB hR h2 hb hc)
  have hhead := pair_bound_of_global hg hAB (by omega)
  have hH := height_small hAB.a_pos he
  have hAP : 0<(A:ℝ) := by exact_mod_cast hAB.a_pos
  have hBP : 0<(B:ℝ) := by exact_mod_cast hAB.b_pos
  have hlog : Real.log (R n) = Real.log 4 + Real.log A + Real.log B := by
    rw [hR, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul (by norm_num) (mul_ne_zero hAP.ne' hBP.ne'), Real.log_mul hAP.ne' hBP.ne']
    ring
  have hx : 0 ≤ Real.log A+Real.log B := add_nonneg
    (Real.log_nonneg (by exact_mod_cast hAB.a_pos))
    (Real.log_nonneg (by exact_mod_cast hAB.b_pos))
  have hk : (0.069:ℝ)*Real.log 4 + Real.log 2/6+14+3*Real.log 3 < 21 := by beal_num
  linarith

theorem large_or_two_of_global (hg : Global Shape.Local) {n y : ℕ}
    (hn : 1000000≤n) (hy : R n+1=y^2) :
    n = 1594323 ∨ n = 4782969 := by
  have ho : Odd n := Nat.not_even_iff_odd.mp (fun h ↦ even_impossible (by omega) h hy)
  have hN : (1000000:ℝ)≤n := by exact_mod_cast hn
  by_cases hp : IsPrimePow n
  · obtain ⟨p,a,hp',ha,he⟩ := (isPrimePow_nat_iff n).mp hp
    have hp3 : 3≤p := by
      have hh := hp'.two_le
      by_contra! h
      have ht : p=2 := by omega
      rw [ht] at he
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr
        (he ▸ dvd_pow_self (2:ℕ) (by omega)))
    have hh := upper_of_global hg hn ho hy (Or.inl hp)
    by_cases h5 : 5≤p
    · have hL := log_R_primePow hn hp' (by omega) he (Or.inl h5)
      linarith
    have hp3' : p=3 := by
      interval_cases p
      · decide
      · exact False.elim ((by decide : ¬Nat.Prime 4) hp')
    subst p
    have hnn : n<6000000 := by
      by_contra! h
      have hL := log_R_primePow hn hp' (by omega) he (Or.inr ⟨rfl,h⟩)
      linarith
    have ha13 : 13≤a := by
      by_contra! h
      have hle : 3^a≤3^12 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [he] at hle
      norm_num at hle
      omega
    have ha14 : a≤14 := by
      by_contra! h
      have hle : 3^15≤3^a := Nat.pow_le_pow_right (by decide) (by omega)
      rw [he] at hle
      norm_num at hle
      omega
    have hA : a=13 ∨ a=14 := by omega
    rcases hA with rfl | rfl <;> norm_num at he ⊢ <;> omega
  · have hadm : ∀ p∈n.primeFactors,p%8=1 ∨ p%8=7 :=
      fun p hp' ↦ admissible (by omega) ho hp hy hp'
    have hU := upper_of_global hg hn ho hy (Or.inr hadm)
    have hL := log_R_admissible hn (fun p hp' ↦ ⟨prime_of_mem_primeFactors hp',hadm p hp'⟩)
    linarith

#print axioms upper_of_global
#print axioms large_or_two_of_global

end Kihel.Reduced
