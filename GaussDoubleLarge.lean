module

/- The odd double-factorial bound, with arbitrary natural square root. -/
public import GaussDoubleSieve
public import GaussProfile
public import GaussSpectral
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Tactic.IntervalCases
import OAI.NumberTheory.Beal.Numerics

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KihelGauss
open Finset Nat Real
open scoped Nat Chebyshev ArithmeticFunction
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Kihel

private lemma from_double_square {m y : ℕ} (hy : oddProd m+1=y^2) :
    ∃ A B : ℕ, PrimitiveSum A B 2 ∧ B=A+2 ∧ oddProd m=A*B := by
  have hh : 0<oddProd m := G_two m ▸ G_pos (2*m) 2
  have he : Even y := by
    have hg : oddProd m % 2=1 := Nat.odd_iff.mp (odd_oddProd m)
    have hmod := congrArg (·%2) hy
    rw [Nat.add_mod,hg,show (1:ℕ)%2=1 by decide,Nat.pow_mod] at hmod
    by_cases hz : y%2=0
    · exact Nat.even_iff.mpr hz
    · have h1 : y%2=1 := by omega
      rw [h1] at hmod
      norm_num at hmod
  have hy2 : 2≤y := by
    by_contra! h
    interval_cases y <;> norm_num at hy <;> omega
  let A:=y-1
  let B:=y+1
  have hA : 0<A := by dsimp [A]; omega
  have hB : 0<B := by dsimp [B]; omega
  have hB2 : B=A+2 := by dsimp [A,B]; omega
  have ha2 : A.Coprime 2 := by
    apply (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
    have hh := Nat.even_iff.mp he
    dsimp [A]
    omega
  have hab : A.Coprime B := by rw [hB2,Nat.add_comm,Nat.coprime_add_self_right]; exact ha2
  have hb2 : B.Coprime 2 := by rw [hB2,Nat.coprime_add_self_left]; exact ha2
  refine ⟨A,B,⟨hA,hB,by decide,hab,hb2,ha2,Or.inr (Or.inl hB2)⟩,hB2,?_⟩
  have hY : y=A+1 := by dsimp [A]; omega
  have hxy : y^2=A*B+1 := by rw [hB2,hY]; ring
  omega

private lemma height_gap_two {A B : ℕ} (ha : 0<A) (h : B=A+2) :
    logHt A B 2 ≤ (Real.log A+Real.log B+Real.log 3)/2 := by
  have hB : 0<B := by omega
  have hab : A≤B := by omega
  have h2 : 2≤B := by omega
  have hB2 : B*B ≤ 3*(A*B) := by
    have hBA : B≤3*A := by omega
    exact (Nat.mul_le_mul_right B hBA).trans_eq (by ring)
  have hl := Real.log_le_log (show (0:ℝ)<(B:ℝ)*(B:ℝ) by positivity)
    (show (B:ℝ)*(B:ℝ)≤3*((A:ℝ)*(B:ℝ)) from by exact_mod_cast hB2)
  have hAp : 0<(A:ℝ) := by exact_mod_cast ha
  have hBp : 0<(B:ℝ) := by exact_mod_cast hB
  rw [Real.log_mul hBp.ne' hBp.ne',Real.log_mul (by norm_num) (mul_ne_zero hAp.ne' hBp.ne'),
    Real.log_mul hAp.ne' hBp.ne'] at hl
  simp only [logHt,max_eq_left h2,max_eq_right hab]
  linarith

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

private lemma prime_count_double {n p : ℕ} (hp : p.Prime) (hp2 : p≠2) :
    (n/p+1)/2 ≤ (G n 2).factorization p := by
  let j := n/p
  let c := (j+1)/2
  have hp0 : 0<p := hp.pos
  have hj : p*j≤n := by
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp0).mp (show j≤n/p by rfl)
  have hpd : ¬p∣2 := fun hh ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
  have hcount : c ≤ (idx n 2 ∩ Ioc 0 j).card := by
    let rs := (range c).image (fun i ↦ 2*i+1)
    have hcard : rs.card=c := by
      dsimp [rs]
      rw [Finset.card_image_of_injOn (show Set.InjOn (fun i : ℕ ↦ 2*i+1) ↑(range c) from by
        intro a _ b _ he; change 2*a+1=2*b+1 at he; omega),card_range]
    rw [← hcard]
    apply card_le_card
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have hh := mem_range.mp hi
    have hi0 : 0<2*i+1 := by omega
    have hi1 : 2*i+1≤j := by dsimp [c] at hh; omega
    exact mem_inter.mpr ⟨mem_idx.mpr ⟨hi0,hi1.trans (Nat.div_le_self _ _),
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)⟩,mem_Ioc.mpr ⟨hi0,hi1⟩⟩
  exact hcount.trans (factor_count hp hpd hj)

private lemma double_mass {m A B : ℕ} (hm : 250000000≤2*m)
    (h : PrimitiveSum A B 2) (he : G (2*m) 2=A*B) :
    weightMass A B < (0.632:ℝ)*(2*m:ℕ) := by
  classical
  let n:=2*m
  have hf (p : ℕ) : (G n 2).factorization p=A.factorization p+B.factorization p := by
    dsimp [n]; rw [he,Nat.factorization_mul h.a_pos.ne' h.b_pos.ne',Finsupp.add_apply]
  have hs : ∀ p : Nat.Primes, 0<A.factorization p.val+B.factorization p.val → p.val≤n := by
    intro p hp
    have hpd := (p.property.dvd_iff_one_le_factorization (G_pos n 2).ne').mpr (hf p.val ▸ hp)
    exact prime_in_G_le p.property hpd
  have hsum : weightMass A B =
      ∑ p ∈ (Ioc 0 n).filter Nat.Prime, err (A.factorization p+B.factorization p)*Real.log p := by
    unfold weightMass primeSum loss
    refine (finsum_subtype_eq_finsum_cond (f := fun p : ℕ ↦
      err (A.factorization p+B.factorization p)*Real.log p) Nat.Prime).trans ?_
    apply finsum_cond_eq_sum_of_cond_iff
    intro p hp
    constructor
    · intro h'
      have hm' : 0<A.factorization p+B.factorization p := by
        by_contra! h_0
        have h0 : A.factorization p+B.factorization p=0 := by omega
        exact hp (by simp [h0,err])
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h'.pos,hs ⟨p,h'⟩ hm'⟩,h'⟩
    · exact fun h' ↦ (mem_filter.mp h').2
  rw [hsum]
  apply lt_of_le_of_lt ?_ (Profile.upper n hm)
  rw [Finset.sum_filter]
  apply sum_le_sum
  intro p hp
  by_cases hpp : p.Prime
  · rw [if_pos hpp,ArithmeticFunction.vonMangoldt_apply_prime hpp]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hpp.one_le))
    by_cases hp2 : p=2
    · have hz : (G n 2).factorization p=0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpd
        exact (prime_in_G_not_dvd hpp hpd) (hp2 ▸ dvd_rfl)
      rw [← hf,hz]
      exact (by simpa [err] using err_nonneg ((n/p+1)/2))
    · have hn := (mem_Ioc.mp hp).2
      have h1 : 1≤(n/p+1)/2 := by have := (Nat.one_le_div_iff hpp.pos).mpr hn; omega
      rw [← hf]
      exact err_antitone_pos h1 (prime_count_double hpp hp2)
  · simp [hpp,mul_nonneg (err_nonneg _) ArithmeticFunction.vonMangoldt_nonneg]

private lemma oddProd_factorial_le (m : ℕ) :
    (2*m).factorial ≤ (2*m+1)*oddProd m^2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,oddProd_succ]
    calc
      _ ≤ (2*m+1+1)*((2*m+1)*((2*m+1)*oddProd m^2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ ≤ (2*m+1+1+1)*((2*m+1)*((2*m+1)*oddProd m^2)) := by gcongr; omega
      _ = _ := by ring

private lemma double_log_lower {m : ℕ} (hm : 250000000≤2*m) :
    (0.6326:ℝ)*(2*m:ℕ) - 1 < 0.069 * Real.log (oddProd m) := by
  let n:=2*m
  have hG : (0:ℝ)<oddProd m := by
    rw [← G_two]
    exact_mod_cast G_pos (2*m) 2
  have hF : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hn : (250000000:ℝ)≤n := by exact_mod_cast hm
  have h1 := Real.log_le_log hF (show (n.factorial:ℝ)≤((n:ℝ)+1)*(oddProd m:ℝ)^2 by
    exact_mod_cast oddProd_factorial_le m)
  rw [Real.log_mul (by positivity) (pow_ne_zero _ hG.ne'),Real.log_pow] at h1
  have h2 := Real.le_sum_log_nat n
  rw [Real.sum_log_eq_log_factorial] at h2
  have hlog : (19.3369:ℝ)<log (250000000:ℝ) := by beal_num
  have h3 := hlog.trans_le (Real.log_le_log (by norm_num) hn)
  have hrat := Real.log_le_sub_one_of_pos (show (0:ℝ)<((n:ℝ)+1)/250000000 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hrat
  have hhi : Real.log (250000000:ℝ)<20 := by beal_num
  have hn0 : (0:ℝ)<n := by linarith
  have h4 := mul_le_mul_of_nonneg_right (show (19.3369:ℝ)-1≤Real.log n-1 by linarith) hn0.le
  change (0.6326:ℝ)*(n:ℕ)-1 < _
  norm_num at h1
  nlinarith only [h1,h2,h4,hrat,hhi,hn]

theorem double_bound {m y : ℕ} (h : G (2*m) 2+1=y^2) :
    2*m<250000000 := by
  by_contra! hb
  have h' := h
  rw [G_two] at h'
  obtain ⟨A,B,hAB,h2,hAB'⟩ := from_double_square h'
  have hg := GapTwo.pair_bound hAB
  have hm := double_mass hb hAB ((G_two m).trans hAB')
  have hH := height_gap_two hAB.a_pos h2
  have ha : 0<(A:ℝ) := by exact_mod_cast hAB.a_pos
  have hb' : 0<(B:ℝ) := by exact_mod_cast hAB.b_pos
  have hsum : Real.log (oddProd m)=Real.log A+Real.log B := by
    rw [hAB',Nat.cast_mul,Real.log_mul ha.ne' hb'.ne']
  have h0 : 0 ≤ Real.log (oddProd m) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1≤oddProd m from (G_two m) ▸ G_pos (2*m) 2)
  have ht : (14:ℝ)+3*Real.log 3+2*Real.log 2+Real.log 3/6<21 := by beal_num
  have hL := double_log_lower hb
  have hn : (250000000:ℝ)≤((2*m:ℕ):ℝ) := by exact_mod_cast hb
  linarith

#print axioms double_bound
end KihelGauss
