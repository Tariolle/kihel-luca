module

/- Adaptation of the Kihel--Luca (10) odd spectral reduction to an arbitrary odd
   squarefree divisor r of n. The cardinality retains the n/r factor. -/
public import GaussCore
public import KihelSpectral
import all KihelMass
import all KihelTotient
import OAI.NumberTheory.Beal.Numerics

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KihelGauss
open Finset Nat
open scoped Nat
open Kihel.Reduced
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Kihel

private lemma gauss_factor_step {n r b p : ℕ} (hb : 3≤b)
    (hcop : ∀ k : ℕ, 0<k → k≤14 → ¬b∣k → r.Coprime k)
    (hp : p.Prime) (hpr : ¬p∣r) (i : Fin 9) (he : p*stepK i.val≤n) :
    i.val+2 ≤ (G n r).factorization p := by
  have hcount := Kihel.Reduced.table_count hb i.isLt
  have hz : ((Ioc 0 (stepK i.val)).filter (fun k ↦ ¬b∣k)) ⊆
      idx n r ∩ Ioc 0 (stepK i.val) := by
    intro k hk
    obtain ⟨hk0,hk1⟩ := mem_Ioc.mp (mem_filter.mp hk).1
    have hkb := (mem_filter.mp hk).2
    have hkn := (Nat.mul_le_mul_right (stepK i.val) hp.one_le).trans he
    exact mem_inter.mpr ⟨mem_idx.mpr ⟨hk0,hk1.trans (by simpa using hkn),
      hcop k hk0 (hk1.trans (Kihel.Reduced.step_range i).2) hkb⟩,(mem_filter.mp hk).1⟩
  exact hcount.trans ((card_le_card hz).trans (factor_count hp hpr he))

private lemma from_square {n r y : ℕ} (hn : 32≤n) (ho : Odd r) (hy : G n r+1=y^2) :
    ∃ A B : ℕ, PrimitiveSum A B 1 ∧ B=A+1 ∧ G n r=4*(A*B) ∧
      13 ≤ A.factorization 2+B.factorization 2 := by
  have hd := twoPow_dvd hn ho
  have h2 : 2∣G n r := by exact (by decide : 2 ∣ 2^15).trans hd
  have hyg : Odd y := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hh := Nat.even_iff.mp he
    have hr := Nat.mod_eq_zero_of_dvd h2
    have hyy := congrArg (·%2) hy
    simp [Nat.add_mod, pow_two, Nat.mul_mod, hr, hh] at hyy
  obtain ⟨A,hA⟩ := hyg
  let B := A+1
  have hRA : G n r = 4*(A*B) := by
    have h : (2*A+1)^2=4*(A*B)+1 := by dsimp [B]; ring
    rw [hA,h] at hy
    omega
  have hAP : 0<A := by
    have hh := G_pos n r
    by_contra! h
    have h0 : A=0 := by omega
    rw [hRA,h0,zero_mul,mul_zero] at hh
    omega
  have hB : 0<B := by dsimp [B]; omega
  refine ⟨A,B,⟨hAP,hB,by decide,?_,coprime_one_right _,coprime_one_right _,Or.inr (Or.inl rfl)⟩,rfl,hRA,?_⟩
  · simp [B]
  have hpos := (G_pos n r).ne'
  have h15 := (Nat.prime_two.pow_dvd_iff_le_factorization hpos).mp hd
  rw [hRA,Nat.factorization_mul (by decide : (4:ℕ)≠0) (mul_ne_zero hAP.ne' hB.ne'),
      Nat.factorization_mul hAP.ne' hB.ne',Finsupp.add_apply,Finsupp.add_apply] at h15
  have hc : (4:ℕ).factorization 2 = 2 := by
    change (2^2:ℕ).factorization 2 = 2
    rw [Nat.factorization_pow,Finsupp.smul_apply, Nat.prime_two.factorization_self, smul_eq_mul, mul_one]
  omega

private lemma massData {n r A B : ℕ} (h : PrimitiveSum A B 1) (hR : G n r=4*(A*B))
    (h2 : 13≤A.factorization 2+B.factorization 2)
    {b : ℕ} (hb : 3≤b) (hc : ∀ k : ℕ, 0<k → k≤14 → ¬b∣k → r.Coprime k)
    (p : Nat.Primes) (hp : 0<A.factorization p.val+B.factorization p.val) :
    p.val≤n ∧ ∀ i : Fin 9, p.val*stepK i.val≤n → i.val+2≤A.factorization p.val+B.factorization p.val := by
  have hfact := Nat.factorization_mul h.a_pos.ne' h.b_pos.ne'
  have hf : (A*B).factorization p.val = A.factorization p.val+B.factorization p.val := by
    simp only [hfact,Finsupp.add_apply]
  have hpd : p.val ∣ A*B :=
    (p.property.dvd_iff_one_le_factorization (mul_ne_zero h.a_pos.ne' h.b_pos.ne')).mpr (hf.symm ▸ hp)
  have hpR : p.val ∣ G n r := hR ▸ dvd_mul_of_dvd_right hpd 4
  refine ⟨prime_in_G_le p.property hpR,?_⟩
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
  have he : (G n r).factorization p.val = A.factorization p.val+B.factorization p.val := by
    rw [hR,Nat.factorization_mul (by decide : (4:ℕ)≠0)
      (mul_ne_zero h.a_pos.ne' h.b_pos.ne'),Finsupp.add_apply,hp4,zero_add,hf]
  rw [← he]
  exact gauss_factor_step hb hc p.property (prime_in_G_not_dvd p.property hpR) i hi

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


private lemma find_coprime_list {r : ℕ} (hr : 0<r) (ho : Odd r)
    (hs : IsPrimePow r ∨ ∀ p∈r.primeFactors, p%8=1 ∨ p%8=7) :
    ∃ b : ℕ, 3≤b ∧ ∀ k : ℕ, 0<k → k≤14 → ¬b∣k → r.Coprime k := by
  by_cases he : r=1
  · subst r
    exact ⟨3,by decide,fun k _ _ _ ↦ Nat.coprime_one_left k⟩
  have hh : r%2=1 := Nat.odd_iff.mp ho
  exact small_coprime_list (by omega) ho hs

theorem odd_analytic_upper {n r y : ℕ} (hn : 1000000≤n) (hr : 0<r)
    (ho : Odd r) (hy : G n r+1=y^2)
    (hsmall : IsPrimePow r ∨ ∀ p∈r.primeFactors, p%8=1 ∨ p%8=7) :
    (0.069:ℝ)*Real.log (G n r) < (0.6446:ℝ)*n+21 := by
  obtain ⟨A,B,hAB,he,hR,h2⟩ := from_square (by omega) ho hy
  obtain ⟨b,hb,hc⟩ := find_coprime_list hr ho hsmall
  have hmass := mass_bound hn (massData hAB hR h2 hb hc)
  have hhead := OAI.NumberTheory.Beal.Cyclic.Kihel.pair_bound hAB (by omega)
  have hH := height_small hAB.a_pos he
  have hAP : 0<(A:ℝ) := by exact_mod_cast hAB.a_pos
  have hBP : 0<(B:ℝ) := by exact_mod_cast hAB.b_pos
  have hlog : Real.log (G n r) = Real.log 4 + Real.log A + Real.log B := by
    rw [hR,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
        Real.log_mul (by norm_num) (mul_ne_zero hAP.ne' hBP.ne'),Real.log_mul hAP.ne' hBP.ne']
    ring
  have hx : 0 ≤ Real.log A+Real.log B := add_nonneg
    (Real.log_nonneg (by exact_mod_cast hAB.a_pos))
    (Real.log_nonneg (by exact_mod_cast hAB.b_pos))
  have hk : (0.069:ℝ)*Real.log 4+Real.log 2/6+14+3*Real.log 3<21 := by beal_num
  linarith

private lemma fact_log (n r : ℕ) :
    ((idx n r).card:ℝ)*(Real.log (idx n r).card-1) ≤ Real.log (G n r) := by
  let c:=(idx n r).card
  have hh := Real.le_sum_log_nat c
  rw [Real.sum_log_eq_log_factorial] at hh
  apply le_trans (by linarith : (c:ℝ)*(Real.log c-1)≤Real.log c.factorial)
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos c)
    (by exact_mod_cast fact_card_le_G n r)

private lemma ratio_block {n r : ℕ} (hr : 0<r) (hd : r∣n) :
    ((idx n r).card:ℝ)=n*Kihel.Reduced.ρ r.primeFactors := by
  rw [card_idx hr hd,Nat.cast_mul,Kihel.Reduced.totient_ratio hr,← mul_assoc,← Nat.cast_mul,
    Nat.div_mul_cancel hd]

private lemma log_admissible {n r : ℕ} (hn : 1000000≤n) (hr : 0<r) (hd : r∣n)
    (h : ∀ p∈r.primeFactors, admissiblePrime p) :
    (0.645:ℝ)*n < 0.069*Real.log (G n r) := by
  let c:=(idx n r).card
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ht := ratio_block hr hd
  change (c:ℝ)=n*Kihel.Reduced.ρ r.primeFactors at ht
  have hR := fact_log n r
  change (c:ℝ)*(Real.log c-1)≤Real.log (G n r) at hR
  have hh : (0.645:ℝ)/0.069 < Kihel.Reduced.ρ r.primeFactors*(Real.log c-1) := by
    by_cases hs : 5 ≤ r.primeFactors.card
    · have hL := Kihel.Reduced.Q_large hs h
      have hQ : Kihel.Reduced.Q r.primeFactors ≤ c := by
        dsimp [c]
        rw [card_idx hr hd]
        exact (Kihel.Reduced.Q_le_totient hr).trans
          (Nat.le_mul_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hr))
      have hlog := Real.log_le_log (show (0:ℝ)<Kihel.Reduced.Q r.primeFactors by
        exact_mod_cast Kihel.Reduced.Q_pos h)
        (show (Kihel.Reduced.Q r.primeFactors:ℝ)≤(c:ℝ) by exact_mod_cast hQ)
      nlinarith [mul_le_mul_of_nonneg_left hlog (Kihel.Reduced.ρ_pos h).le]
    have hρ := Kihel.Reduced.ρ_small (by omega) h
    have h1 : (746700:ℝ)≤c := by
      rw [ht]
      have hN' : (1000000:ℝ)≤n := by exact_mod_cast hn
      nlinarith [mul_le_mul_of_nonneg_right hρ.le hN.le,
        mul_le_mul_of_nonneg_left hN' (show (0:ℝ)≤0.7467 by norm_num)]
    have h2 := (show (13.52:ℝ)<Real.log 746700 by beal_num).trans_le
      (Real.log_le_log (by norm_num) h1)
    nlinarith [mul_pos (sub_pos.2 hρ) (show 0<(12.52:ℝ) by norm_num),
      mul_pos (Kihel.Reduced.ρ_pos h) (sub_pos.2 h2)]
  nth_rw 1 [ht] at hR
  rw [mul_assoc] at hR
  nlinarith [mul_pos (sub_pos.2 hh) hN]

private lemma isPrime_of_squarefree_primePow {r : ℕ} (hs : Squarefree r)
    (hp : IsPrimePow r) : r.Prime := by
  obtain ⟨p,a,hp,ha,hpa⟩ := (isPrimePow_nat_iff r).mp hp
  have ha1 := (Nat.squarefree_pow_iff hp.ne_one ha.ne').mp (hpa ▸ hs)
  rw [ha1.2,pow_one] at hpa
  exact hpa ▸ hp

private lemma log_prime {n p : ℕ} (hn : 1000000≤n) (hp : p.Prime) (hd : p∣n)
    (h : 5≤p ∨ p=3 ∧ 6000000≤n) :
    (0.645:ℝ)*n < 0.069*Real.log (G n p) := by
  let c:=(idx n p).card
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ht : (c:ℝ)=(n:ℝ)*Kihel.Reduced.f p := by
    have hh := ratio_block hp.pos hd
    simpa [c,hp.primeFactors,Kihel.Reduced.ρ] using hh
  have hR := fact_log n p
  change (c:ℝ)*(Real.log c-1)≤_ at hR
  have hh : (0.645:ℝ)/0.069 < Kihel.Reduced.f p*(Real.log c-1) := by
    rcases h with hp5 | ⟨rfl,hn6⟩
    · have hρ : (0.8:ℝ)≤Kihel.Reduced.f p :=
        (by norm_num [Kihel.Reduced.f] : (0.8:ℝ)≤Kihel.Reduced.f 5).trans
          (Kihel.Reduced.f_mono (by decide) hp5)
      have h1 : (800000:ℝ)≤c := by
        rw [ht]
        have hN' : (1000000:ℝ)≤n := by exact_mod_cast hn
        nlinarith [mul_le_mul_of_nonneg_right hρ hN.le,
          mul_le_mul_of_nonneg_left hN' (show (0:ℝ)≤0.8 by norm_num)]
      have h2 := (show (13.52:ℝ)<Real.log 800000 by beal_num).trans_le
        (Real.log_le_log (by norm_num) h1)
      nlinarith [mul_le_mul_of_nonneg_right hρ (by norm_num : (0:ℝ)≤12.52),
        mul_pos (Kihel.Reduced.f_pos hp.two_le) (sub_pos.2 h2)]
    · have h1 : (4000000:ℝ)≤c := by
        rw [ht]; norm_num [Kihel.Reduced.f]
        have hN' : (6000000:ℝ)≤n := by exact_mod_cast hn6
        linarith
      have h2 := (show (15.2:ℝ)<Real.log 4000000 by beal_num).trans_le
        (Real.log_le_log (by norm_num) h1)
      norm_num [Kihel.Reduced.f]
      linarith
  nth_rw 1 [ht] at hR
  rw [mul_assoc] at hR
  nlinarith [mul_pos (sub_pos.2 hh) hN]

theorem odd_bound {n r y : ℕ} (hr : 0<r) (hf : Squarefree r) (hd : r∣n)
    (ho : Odd r) (hy : G n r+1=y^2) :
    n<1000000 ∨ (r=3 ∧ n<6000000) := by
  by_cases hn : n<1000000
  · exact Or.inl hn
  right
  have hn' : 1000000≤n := by omega
  have hnR : (1000000:ℝ)≤n := by exact_mod_cast hn'
  by_cases hp : IsPrimePow r
  · have hpr := isPrime_of_squarefree_primePow hf hp
    have hu := odd_analytic_upper hn' hr ho hy (Or.inl hp)
    by_contra! h
    have ht : 5≤r ∨ r=3 ∧ 6000000≤n := by
      by_cases h5 : 5≤r
      · exact Or.inl h5
      · have ho' := Nat.odd_iff.mp ho
        have htwo := hpr.two_le
        have hr3 : r=3 := by omega
        exact Or.inr ⟨hr3,by omega⟩
    have hl := log_prime hn' hpr hd ht
    linarith
  · have hh (p : ℕ) (hp' : p∈r.primeFactors) : p%8=1 ∨ p%8=7 := by
      by_cases he : r=1
      · simp [he] at hp'
      · have hm := Nat.odd_iff.mp ho
        exact odd_admissible (by omega) ho hd hp hy p hp'
    have hU := odd_analytic_upper hn' hr ho hy (Or.inr hh)
    have hL := log_admissible hn' hr hd (fun p hp' ↦ ⟨prime_of_mem_primeFactors hp',hh p hp'⟩)
    linarith

#print axioms odd_analytic_upper
#print axioms odd_bound
end KihelGauss
