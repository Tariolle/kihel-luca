module

/- Lower-cost finite coverage for odd squarefree radicals other than 3. -/
public import GaussOddProfile
public import GaussCore
import all GaussOddLarge
import all KihelTotient
import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KihelGauss
open Finset Nat
open scoped Nat Chebyshev ArithmeticFunction
open Kihel.Reduced
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Kihel

private lemma count_small_b {b c : ℕ} (hb : 5≤b) (hc : c≤12) :
    c-c/5≤((Ioc 0 c).filter fun k ↦ ¬b∣k).card := by
  by_cases hb12 : b≤12
  · interval_cases b <;> interval_cases c <;> decide +kernel
  · have hh : ((Ioc 0 c).filter fun k ↦ ¬b∣k)=Ioc 0 c := by
      apply filter_true_of_mem
      intro k hk hd
      have hh := Nat.le_of_dvd (mem_Ioc.mp hk).1 hd
      have ht := (mem_Ioc.mp hk).2
      omega
    rw [hh,Nat.card_Ioc,tsub_zero]
    omega

private lemma prime_bound_tight {n r b p : ℕ} (hb : 5≤b)
    (hc : ∀ k : ℕ, 0<k → k≤14 → ¬b∣k → r.Coprime k)
    (hp : p.Prime) (hpr : ¬p∣r) (c : ℕ) (hc12 : c≤12) (hcn : c≤n/p) :
    c-c/5≤(G n r).factorization p := by
  have he : p*c≤n := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hcn
  have ht := count_small_b hb hc12
  have hs : ((Ioc 0 c).filter fun k ↦ ¬b∣k) ⊆ idx n r ∩ Ioc 0 c := by
    intro k hk
    obtain ⟨hk0,hk12⟩ := mem_Ioc.mp (mem_filter.mp hk).1
    have hk' : k≤n := hk12.trans (hcn.trans (Nat.div_le_self _ _))
    exact mem_inter.mpr ⟨mem_idx.mpr ⟨hk0,hk',hc k hk0 (by omega) (mem_filter.mp hk).2⟩,
      (mem_filter.mp hk).1⟩
  exact ht.trans ((card_le_card hs).trans (factor_count hp hpr he))

private lemma err_antitone_pos {a b : ℕ} (ha : 1≤a) (hab : a≤b) : err b≤err a := by
  by_cases hb : b<10
  · have hh : a<10 := by omega
    interval_cases a <;> interval_cases b <;> norm_num [err] at *
  · have he : err b=0.138 := by
      obtain ⟨k,rfl⟩ : ∃ k,b=k+10 := ⟨b-10,by omega⟩
      rfl
    rw [he]
    by_cases ha' : a<10
    · interval_cases a <;> norm_num [err]
    · obtain ⟨k,rfl⟩ : ∃ k,a=k+10 := ⟨a-10,by omega⟩
      rfl

private lemma tail_const {a : ℕ} (ha : 10≤a) : err a=0.138 := by
  obtain ⟨k,rfl⟩ : ∃ k,a=k+10 := ⟨a-10,by omega⟩
  rfl

private lemma massBoundTight {n r A B b : ℕ} (hn : 80000≤n)
    (h : PrimitiveSum A B 1) (hR : G n r=4*(A*B))
    (h2 : 13≤A.factorization 2+B.factorization 2)
    (hb : 5≤b) (hc : ∀ k : ℕ, 0<k → k≤14 → ¬b∣k → r.Coprime k) :
    weightMass A B < (0.588:ℝ)*n := by
  classical
  have hfact := Nat.factorization_mul h.a_pos.ne' h.b_pos.ne'
  have hf (p : ℕ) : (A*B).factorization p=A.factorization p+B.factorization p := by
    simp [hfact]
  have hs (p : Nat.Primes) (hpos : 0<A.factorization p.val+B.factorization p.val) :
      p.val≤n ∧ ¬p.val∣r := by
    have hpd : p.val ∣ A*B :=
      (p.property.dvd_iff_one_le_factorization (mul_ne_zero h.a_pos.ne' h.b_pos.ne')).mpr
        (hf p.val ▸ hpos)
    have hpg : p.val∣G n r := hR ▸ dvd_mul_of_dvd_right hpd 4
    exact ⟨prime_in_G_le p.property hpg,prime_in_G_not_dvd p.property hpg⟩
  have hh : weightMass A B = ∑ p ∈ (Ioc 0 n).filter Nat.Prime,
      err (A.factorization p+B.factorization p)*Real.log p := by
    unfold weightMass primeSum loss
    refine (finsum_subtype_eq_finsum_cond (f := fun p : ℕ ↦
      err (A.factorization p+B.factorization p)*Real.log p) Nat.Prime).trans ?_
    apply finsum_cond_eq_sum_of_cond_iff
    intro p hp
    constructor
    · intro hp'
      have hpos : 0<A.factorization p+B.factorization p := by
        by_contra! h0
        have h00 : A.factorization p+B.factorization p=0 := by omega
        exact hp (by simp [h00,err])
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp'.pos,(hs ⟨p,hp'⟩ hpos).1⟩,hp'⟩
    · exact fun hp' ↦ (mem_filter.mp hp').2
  rw [hh]
  apply lt_of_le_of_lt ?_ (OddProfile.upper n hn)
  rw [Finset.sum_filter]
  apply sum_le_sum
  intro p hp
  by_cases hpp : p.Prime
  · rw [if_pos hpp,ArithmeticFunction.vonMangoldt_apply_prime hpp]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hpp.one_le))
    let j:=n/p
    let a:=A.factorization p+B.factorization p
    change err a≤err (j-j/5)
    by_cases h0 : a=0
    · simpa [h0,err] using err_nonneg (j-j/5)
    by_cases hp2 : p=2
    · have ha' : 10≤a := by simpa [a,hp2] using (show 10≤A.factorization 2+B.factorization 2 by omega)
      have hj' : 10≤j-j/5 := by dsimp [j]; rw [hp2]; omega
      rw [tail_const ha',tail_const hj']
    have hp4 : (4:ℕ).factorization p=0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      apply hp2
      exact (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp
        (hpp.dvd_of_dvd_pow (show p∣2^2 from hd))
    have ha : (G n r).factorization p=a := by
      rw [hR,Nat.factorization_mul (by decide : (4:ℕ)≠0) (mul_ne_zero h.a_pos.ne' h.b_pos.ne'),
        Finsupp.add_apply,hp4,zero_add,hf]
    have hn' := (mem_Ioc.mp hp).2
    have hj0 : 1≤j := (Nat.one_le_div_iff hpp.pos).mpr hn'
    have hpr : ¬p∣r := (hs ⟨p,hpp⟩ (Nat.pos_of_ne_zero h0)).2
    by_cases hj : j≤12
    · have he := prime_bound_tight hb hc hpp hpr j hj (by rfl)
      rw [ha] at he
      exact err_antitone_pos (by omega) he
    · have he := prime_bound_tight hb hc hpp hpr 12 (by decide) (by change 12≤j; omega)
      rw [ha] at he
      have ha' : 10≤a := by norm_num at he; exact he
      rw [tail_const ha',tail_const (by omega : 10≤j-j/5)]
  · simp [hpp,mul_nonneg (err_nonneg _) ArithmeticFunction.vonMangoldt_nonneg]

private lemma exists_b {r : ℕ} (hr : 1<r) (ho : Odd r) (hr3 : r≠3)
    (hp : r.Prime ∨ ∀ p∈r.primeFactors, admissiblePrime p) :
    ∃ b : ℕ, 5≤b ∧ ∀ k : ℕ, 0<k → k≤14 → ¬b∣k → r.Coprime k := by
  rcases hp with hrp|h
  · have hrr := Nat.odd_iff.mp ho
    exact ⟨r,by omega,fun k _ _ hk ↦ hrp.coprime_iff_not_dvd.mpr hk⟩
  · refine ⟨7,by decide,?_⟩
    intro k hk0 hk14 h7
    by_contra hc
    obtain ⟨p,hp,hpn,hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hpa := (h p (Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩)).2
    have hple := (Nat.le_of_dvd hk0 hpk).trans hk14
    have hp7 : p=7 := by
      interval_cases p
      all_goals norm_num at hpa
      all_goals first | decide | (revert hp; decide)
    exact h7 (hp7 ▸ hpk)

private lemma analytic_tight {n r y : ℕ} (hn : 80000≤n) (hr : 1<r) (ho : Odd r) (hr3 : r≠3)
    (hsmall : r.Prime ∨ ∀ p∈r.primeFactors, admissiblePrime p) (hy : G n r+1=y^2) :
    (0.069:ℝ)*Real.log (G n r) < (0.588:ℝ)*n+21 := by
  obtain ⟨A,B,hAB,he,hR,h2⟩ := from_square (by omega) ho hy
  obtain ⟨b,hb,hc⟩ := exists_b hr ho hr3 hsmall
  have hm := massBoundTight hn hAB hR h2 hb hc
  have hhead := OAI.NumberTheory.Beal.Cyclic.Kihel.pair_bound hAB (by omega)
  have hH := height_small hAB.a_pos he
  have hAP : 0<(A:ℝ) := by exact_mod_cast hAB.a_pos
  have hBP : 0<(B:ℝ) := by exact_mod_cast hAB.b_pos
  have hlog : Real.log (G n r) = Real.log 4+Real.log A+Real.log B := by
    rw [hR,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
        Real.log_mul (by norm_num) (mul_ne_zero hAP.ne' hBP.ne'),
        Real.log_mul hAP.ne' hBP.ne']
    ring
  have hx : 0≤Real.log A+Real.log B := add_nonneg
    (Real.log_nonneg (by exact_mod_cast hAB.a_pos)) (Real.log_nonneg (by exact_mod_cast hAB.b_pos))
  have hk : (0.069:ℝ)*Real.log 4+Real.log 2/6+14+3*Real.log 3<21 := by beal_num
  linarith

private lemma lower_from_ratio {n r L : ℕ} {u V : ℝ} (hn : L≤n) (hL : 0<L)
    (hr : 0<r) (hd : r∣n) (hu : 0<u) (hV : 1<V)
    (hρ : u≤ρ r.primeFactors) (hlog : V<Real.log (u*L))
    (hnum : (0.589:ℝ)<0.069*u*(V-1)) :
    (0.589:ℝ)*n <0.069*Real.log (G n r) := by
  let c:=(idx n r).card
  have hnR : (L:ℝ)≤n := by exact_mod_cast hn
  have hLR : (0:ℝ)<L := by exact_mod_cast hL
  have hn0 : (0:ℝ)<n := hLR.trans_le hnR
  have hct := ratio_block hr hd
  change (c:ℝ)=n*ρ r.primeFactors at hct
  have hcu : u*n≤(c:ℝ) := by
    rw [hct,mul_comm u]
    exact mul_le_mul_of_nonneg_left hρ hn0.le
  have hcL : u*L≤(c:ℝ) := (mul_le_mul_of_nonneg_left hnR hu.le).trans hcu
  have hl := hlog.trans_le (Real.log_le_log (mul_pos hu hLR) hcL)
  have hmul := mul_le_mul hcu (show V-1≤Real.log (c:ℕ)-1 by linarith)
    (show 0≤V-1 by linarith) (Nat.cast_nonneg c)
  have hfact := fact_log n r
  change (c:ℝ)*(Real.log (c:ℕ)-1)≤_ at hfact
  nlinarith [mul_lt_mul_of_pos_right hnum hn0]

private lemma lower_many {n r : ℕ} (hn : 0<n) (hr : 0<r) (hd : r∣n)
    (hk : 5≤r.primeFactors.card) (h : ∀ p∈r.primeFactors, admissiblePrime p) :
    (0.589:ℝ)*n <0.069*Real.log (G n r) := by
  let c:=(idx n r).card
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hρ := ρ_pos h
  have hct := ratio_block hr hd
  change (c:ℝ)=n*ρ r.primeFactors at hct
  have hQ : Q r.primeFactors≤c := by
    dsimp [c]
    rw [card_idx hr hd]
    exact (Q_le_totient hr).trans
      (Nat.le_mul_of_pos_left _ (Nat.div_pos (Nat.le_of_dvd hn hd) hr))
  have hlog := Real.log_le_log (show (0:ℝ)<Q r.primeFactors by exact_mod_cast Q_pos h)
    (show (Q r.primeFactors:ℝ)≤(c:ℝ) by exact_mod_cast hQ)
  have hlow := Q_large hk h
  have ht := mul_le_mul_of_nonneg_left (sub_le_sub_right hlog 1) hρ.le
  have hF := fact_log n r
  change (c:ℝ)*(Real.log (c:ℕ)-1)≤_ at hF
  nth_rw 1 [hct] at hF
  rw [mul_assoc] at hF
  have hh : (0.589:ℝ)<0.069*(ρ r.primeFactors*(Real.log (c:ℕ)-1)) := by linarith
  nlinarith [mul_lt_mul_of_pos_right hh hn0]

theorem odd_tight_bound {n r y : ℕ} (hr : 1<r) (hf : Squarefree r) (hd : r∣n)
    (ho : Odd r) (hr3 : r≠3) (hy : G n r+1=y^2) :
    n<80000 ∨ (r=5 ∧ n<150000) ∨ (¬r.Prime ∧ n<350000) := by
  by_cases hn : n<80000
  · exact Or.inl hn
  have hn' : 80000≤n := by omega
  have hnR : (80000:ℝ)≤n := by exact_mod_cast hn'
  have hr0 : 0<r := by omega
  by_cases hp : r.Prime
  · have hu := analytic_tight hn' hr ho hr3 (Or.inl hp) hy
    by_cases h5 : r=5
    · right; left
      refine ⟨h5,?_⟩
      by_contra! hn5
      have hρ : (0.8:ℝ)≤ρ r.primeFactors := by
        rw [hp.primeFactors,ρ,prod_singleton,h5]
        norm_num [f]
      have hlog : (11.69:ℝ)<Real.log ((0.8:ℝ)*(150000:ℕ)) := by beal_num
      have hh := lower_from_ratio (L:=150000) hn5 (by decide) hr0 hd (by norm_num)
        (by norm_num) hρ hlog (by norm_num)
      linarith
    have hrr := Nat.odd_iff.mp ho
    have hr7 : 7≤r := by omega
    have hρ : (6/7:ℝ)≤ρ r.primeFactors := by
      rw [hp.primeFactors,ρ,prod_singleton]
      exact (by norm_num [f] : (6/7:ℝ)≤f 7).trans (f_mono (by decide) hr7)
    have hlog : (11.13:ℝ)<Real.log ((6/7:ℝ)*(80000:ℕ)) := by beal_num
    have hh := lower_from_ratio hn' (by decide) hr0 hd (by norm_num)
      (by norm_num) hρ hlog (by norm_num)
    linarith
  · right; right
    refine ⟨hp,?_⟩
    by_contra! hn350
    have h := odd_admissible (by have := Nat.odd_iff.mp ho; omega : 2<r) ho hd
      (fun hrp ↦ hp (isPrime_of_squarefree_primePow hf hrp)) hy
    have had (p : ℕ) (hp : p∈r.primeFactors) : admissiblePrime p :=
      ⟨Nat.prime_of_mem_primeFactors hp,h p hp⟩
    have hu := analytic_tight hn' hr ho hr3 (Or.inr had) hy
    have hh : (0.589:ℝ)*n<0.069*Real.log (G n r) := by
      by_cases hk : 5≤r.primeFactors.card
      · exact lower_many (by omega) hr0 hd hk had
      have hρ := (ρ_small (by omega) had).le
      have hlog : (12.47:ℝ)<Real.log ((0.7467:ℝ)*(350000:ℕ)) := by beal_num
      exact lower_from_ratio hn350 (by decide) hr0 hd (by norm_num) (by norm_num)
        hρ hlog (by norm_num)
    linarith

#print axioms odd_tight_bound
end KihelGauss
