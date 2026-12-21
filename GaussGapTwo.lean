module

/-
The cyclic hexagonal height bound for two odd positive integers at distance 2.
Adapted from KihelHeight and the pinned Brocard modules HeightBridge and LowJets.
The OAI spectral framework is Apache-2.0; the profile follows Hotta.
-/
public import KihelHeight
import all HeightBridge
import all LowJets
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace OAI.NumberTheory.Beal.Cyclic.Kihel.GapTwo

open Shape DegreeSix Real
open Brocard (coarseRoot jets unitRoot weakRoot weakTwoDiv)
variable {A B : ℕ} {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ}

private lemma prod_eq (hd : Y - X = (2:ℕ)) (hx : x^2 = X) (hy : y^2 = Y) :
    (y+x)*(y-x) = 2 := by
  rw [← sq_sub_sq, hy, hx, ← Int.cast_sub, hd]
  norm_num

/-- At odd places, the extra factor 2 is a unit. -/
private lemma odd_jets (hp : p.val ≠ 2) (h : PrimitiveSum A B 2)
    (hX : X.natAbs = A) (hY : Y.natAbs = B) (hd : Y-X = (2:ℕ))
    (hx : x^2 = X) (hy : y^2 = Y) :
    VExact p.val (y+x) 0 ∧ VExact p.val (y-x) 0 ∧
    JBound ((y+x)/(y-x)-1) ((A.factorization p.val : ℝ)/2)
      ((A.factorization p.val : ℝ)/2-1) ∧
    JBound ((y+x)/(y-x)- -1) ((B.factorization p.val : ℝ)/2)
      ((B.factorization p.val : ℝ)/2-1) := by
  have ha := coarseRoot (p:=p) hX h.a_pos hx
  have hb := coarseRoot (p:=p) hY h.b_pos hy
  have hc : VExact p.val ((y+x)*(y-x)) 0 := by
    rw [prod_eq hd hx hy]
    simpa [w,hp] using (two p)
  obtain ⟨hr,ht⟩ := unit_factors hc (hb.add ha).val (hb.sub ha).val
  have ht' := (hb.sub ha).exact ht
  refine ⟨hr,ht,?_,?_⟩
  · rw [show (y+x)/(y-x)-1 = 2*x/(y-x) by field_simp [ht.ne]; ring]
    exact weakTwoDiv (weakRoot hX h.a_pos hx) ht'
  · rw [show (y+x)/(y-x)- -1 = 2*y/(y-x) by field_simp [ht.ne]; ring]
    exact weakTwoDiv (weakRoot hY h.b_pos hy) ht'

/-- The two conjugate expressions for the quotient have integral coefficients at 2.
    The input roots give derivative depth -2, rather than charging the denominator. -/
private lemma at_two (hp : p.val = 2) (h : PrimitiveSum A B 2)
    (hX : X.natAbs = A) (hY : Y.natAbs = B) (hd : Y-X = (2:ℕ))
    (hx : x^2 = X) (hy : y^2 = Y) :
    hex.Local p q ((y+x)/(y-x)) (-2) ∧
      0 ≤ hex.padMin (y+x) (y-x) ∧ hex.padMin (y+x) (y-x) ≤ 1/3 := by
  have ha : JBound x 0 (-2) := by simpa [w,hp,show (-1:ℝ)-1 = -2 by norm_num] using (coarseRoot (p:=p) hX h.a_pos hx)
  have hb : JBound y 0 (-2) := by simpa [w,hp,show (-1:ℝ)-1 = -2 by norm_num] using (coarseRoot (p:=p) hY h.b_pos hy)
  have hxy : JBound (x*y) 0 (-2) := by simpa using ha.mul hb
  let t : ℤ := Y-1
  have hb' : (t : PadicAlgCl p.val) = y^2-1 := by simp [t,hy]
  have hc := prod_eq hd hx hy
  obtain ⟨hr,ht⟩ := mul_ne_zero_iff.mp
    (show (y+x)*(y-x) ≠ 0 by rw [hc]; norm_num)
  have he : y^2-x^2 = 2 := by rw [sq_sub_sq,hc]
  have hf : (y+x)/(y-x) = (t:PadicAlgCl p.val)+x*y := by
    apply (div_eq_iff ht).2
    rw [hb']
    linear_combination -y * he
  have hg : (y-x)/(y+x) = (t:PadicAlgCl p.val)-x*y := by
    apply (div_eq_iff hr).2
    rw [hb']
    linear_combination -y * he
  have hj : JBound (t:PadicAlgCl p.val) 0 (-2) :=
    (JBound.intCast t).mono le_rfl (by norm_num)
  have h1 := hj.add hxy
  have h2 := hj.sub hxy
  rw [← hf] at h1
  rw [← hg] at h2
  have hu : ((y+x)/(y-x))*((y-x)/(y+x)) = 1 := by field_simp
  obtain ⟨hz,_⟩ := unit_factors (x:= (y+x)/(y-x)) (y:= (y-x)/(y+x))
    (by rw [hu]; exact JExact.one.val) h1.val h2.val
  have hnon (u : PadicAlgCl p.val) (hh : VBound p.val u 0) : 0 ≤ padVal u := by
    have hu : ‖u‖ ≤ 1 := by simpa [VBound] using hh
    unfold padVal
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hu))
      (Real.log_nonneg (by exact_mod_cast p.property.one_le))
  have hs : padVal (y+x) + padVal (y-x) = 1 := by
    have htwo : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [w,hp] using two p
    have hhh := htwo.padVal
    rw [← hc] at hhh
    unfold padVal at hhh ⊢
    rw [norm_mul, Real.log_mul (norm_pos_iff.mpr hr).ne' (norm_pos_iff.mpr ht).ne'] at hhh
    rw [← add_div, ← neg_add]; exact hhh
  refine ⟨.inactive (show JExact ((y+x)/(y-x)) 0 (0-2) by
    simpa using h1.exact hz) (by norm_num) (by norm_num [vd,wild,n,hp]),?_,?_⟩
  · unfold padMin
    exact mul_nonneg (by norm_num [n]) (le_min (hnon _ (hb.add ha).val) (hnon _ (hb.sub ha).val))
  · simp only [padMin, n, Nat.cast_ofNat]
    linarith [min_le_left (padVal (y+x)) (padVal (y-x)),
              min_le_right (padVal (y+x)) (padVal (y-x))]

def gainTwo (A B : ℕ) (p : Nat.Primes) : ℝ :=
    pairGain A B p - 2*(if p.val=2 then 1 else 0)

def capTwo (p : Nat.Primes) : ℝ := (1/3)*(if p.val=2 then 1 else 0)

private lemma zero_two (h : PrimitiveSum A B 2) : A.factorization 2 = 0 ∧ B.factorization 2 = 0 := by
  have zz {K : ℕ} (hh : K.Coprime 2) : K.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hh.symm)
  exact ⟨zz h.ac,zz h.bc⟩

private lemma inactive_three (hp : p.val = 3) {m : ℕ} (hm : m < 5) (s : Bool)
    (hz : JExact ((y+x)/(y-x)) 0 (0-1)) :
    hex.Local p q ((y+x)/(y-x)) (wildGain s m) := by
  refine .inactive hz (by norm_num) ?_
  norm_num [vd, wild, n, hp, wildGain, hm]

theorem oriented_local (h : PrimitiveSum A B 2)
    (hX : X.natAbs = A) (hY : Y.natAbs = B) (hd : Y-X = (2:ℕ))
    (hx : x^2 = X) (hy : y^2 = Y) :
    hex.Local p q ((y+x)/(y-x)) (gainTwo A B p) ∧
      0 ≤ hex.padMin (y+x) (y-x) ∧ hex.padMin (y+x) (y-x) ≤ capTwo p := by
  have zero_tame (s : Bool) : baseGain s 0 = 0 := by simp [baseGain, small]
  by_cases hp : p.val=2
  · have hs := zero_two h
    simpa [gainTwo, pairGain, hp, hs.1, hs.2, capTwo, zero_tame] using
      at_two hp h hX hY hd hx hy
  rw [capTwo, if_neg hp, mul_zero, gainTwo, if_neg hp, mul_zero, sub_zero]
  obtain ⟨hr, ht, near, far⟩ := odd_jets hp h hX hY hd hx hy
  have hpad : hex.padMin (y+x) (y-x) = 0 := by
    rw [padMin,hr.padVal,ht.padVal,min_self,mul_zero]
  refine ⟨?_,by rw [hpad],by rw [hpad]⟩
  have exclusive (ha : p.val ∣ A) : ¬ p.val ∣ B := fun hb =>
      p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd ha hb)
  by_cases hp3 : p.val = 3
  · have ha' := coarseRoot (p:=p) hX h.a_pos hx
    have hb' := coarseRoot (p:=p) hY h.b_pos hy
    have hz : JExact ((y+x)/(y-x)) 0 (0-1) := by
      simpa [w,hp] using ((hb'.add ha').exact hr).div ((hb'.sub ha').exact ht)
    rw [pairGain, if_pos hp3]
    by_cases ha : A.factorization p.val = 0
    · rw [if_pos ha]
      by_cases hb : B.factorization p.val < 5
      · exact inactive_three hp3 hb false hz
      · exact wild_mark hp3 false (by omega) far
    · rw [if_neg ha]
      by_cases hs : A.factorization p.val < 5
      · exact inactive_three hp3 hs true hz
      · exact wild_mark hp3 true (by omega) near
  · rw [pairGain, if_neg hp3]
    by_cases ha : p.val ∣ A
    · rw [Nat.factorization_eq_zero_of_not_dvd (exclusive ha), zero_tame, add_zero]
      exact tame_mark hp3 true (p.property.factorization_pos_of_dvd h.a_pos.ne' ha) near
    · have ha' := Nat.factorization_eq_zero_of_not_dvd ha
      rw [ha', zero_tame, zero_add]
      by_cases hb : p.val ∣ B
      · exact tame_mark hp3 false (p.property.factorization_pos_of_dvd h.b_pos.ne' hb) far
      · have hb' := Nat.factorization_eq_zero_of_not_dvd hb
        have hu := (unitRoot hX h.a_pos hx ha' hp).bound
        have hv := (unitRoot hY h.b_pos hy hb' hp).bound
        have hz : JExact ((y+x)/(y-x)) 0 (0-0) := by
          simpa using ((hv.add hu).exact hr).div ((hv.sub hu).exact ht)
        rw [hb', zero_tame]
        exact .inactive hz le_rfl (by norm_num [vd, wild, n, hp3])

private lemma overhead :
    log 2 + hex.delta + max 0 (log 3 + budget q) ≤ 4 := by
  unfold delta budget q
  norm_num [e] <;> beal_num

private lemma height_of_global (hg : Global Shape.Local)
    (h : PrimitiveSum A B 2) : primeSum (gainTwo A B) ≤ logHt A B 2 / 3 + 14 := by
  obtain ⟨X,Y,hX,hY,hd⟩ := signed h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0<2 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0<2 by decide)
  obtain ⟨ω,hω⟩ := hex.exists_root Qbar
  obtain ⟨R,card,mem,stable,avoid⟩ := envelope ω hx hy
    (by have := h.a_pos; omega) (by have := h.b_pos; omega) (by omega)
  let L := logHt A B 2 / 3 + 10
  have hn := HasPrimeSum.two.const_mul (1/3)
  have hg' := (show HasPrimeSum (pairGain A B) (primeSum (pairGain A B)) from
    ⟨gain_finite A B,rfl⟩).sub (HasPrimeSum.two.const_mul 2)
  have hh : primeSum (gainTwo A B) ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n:ℝ)*R.card/2) + budget q) := by
    apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x)
      q _ (gainTwo A B) capTwo hω stable avoid (fun _ ↦ mem) (by norm_num [q])
      hg'.fin hn.fin
    · intro _ σ
      rw [map_add,map_sub]
      exact (arch h hX hY hd (by rw [←map_pow,hx,map_intCast])
        (by rw [←map_pow,hy,map_intCast])).trans (by dsimp [L]; linarith)
    · intro pr σ
      simp only [map_add,map_sub]
      obtain ⟨loc,pad0,pad⟩ := oriented_local (p:=pr) (x:=σ x) (y:=σ y) h hX hY hd
        (by rw [←map_pow,hx,map_intCast]) (by rw [←map_pow,hy,map_intCast])
      refine ⟨fun _ ↦ gainTwo A B pr, fun _ ↦ ⟨loc,pad⟩, ?_⟩
      simp only [Fintype.card_unit,Nat.cast_one,one_mul,Finset.univ_unique,Finset.sum_singleton]
      linarith
    · have hL : 0 ≤ logHt A B 2 := by
        apply log_nonneg
        exact_mod_cast (show (1:ℕ) ≤ max A (max B 2) from
          le_trans (by decide : (1:ℕ)≤2) (le_trans (le_max_right B 2) (le_max_right A (max B 2))))
      rw [show primeSum capTwo = (1/3:ℝ)*log 2 from hn.eq]
      dsimp [L]
      linarith [log_pos (show (1:ℝ)<2 by norm_num)]
  rw [card,show (hex.n:ℝ)*((2:ℕ):ℝ)/2=3 by norm_num [n]] at hh
  dsimp [L] at hh
  linarith [overhead]

private lemma pair_cost (h : PrimitiveSum A B 2) (p : Nat.Primes) :
    0.23567 * ((A.factorization p.val : ℝ)+B.factorization p.val) - loss A B p -
      3 * (if p.val = 3 then 1 else 0) ≤ (pairGain A B p + pairGain B A p)/2 := by
  have hsplit : A.factorization p.val = 0 ∨ B.factorization p.val = 0 := by
    by_cases ha : p.val ∣ A
    · apply Or.inr
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hb
      exact p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd ha hb)
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd ha)
  by_cases hp : p.val = 3
  · rcases hsplit with ha | hb
    · by_cases hb : B.factorization p.val = 0
      · simp only [hp] at ha hb
        norm_num [pairGain, hp, ha, hb, wildGain, loss, err]
      · simp only [hp] at ha hb
        simpa [pairGain, hp, ha, hb, loss, add_comm] using wild_avg (B.factorization 3)
    · by_cases ha : A.factorization p.val = 0
      · simp only [hp] at ha hb
        norm_num [pairGain, hp, ha, hb, wildGain, loss, err]
      · simp only [hp] at ha hb
        simpa [pairGain, hp, ha, hb, loss] using wild_avg (A.factorization 3)
  · rcases hsplit with ha | hb
    · simpa [pairGain, hp, ha, baseGain, small, loss, add_comm] using tame_avg (B.factorization p.val)
    · simpa [pairGain, hp, hb, baseGain, small, loss] using tame_avg (A.factorization p.val)

theorem pair_bound_of_global (hg : Global Shape.Local) (h : PrimitiveSum A B 2) :
    0.23567 * (log A + log B) ≤
      logHt A B 2 / 3 + 14 + weightMass A B + 3*log 3 + 2*log 2 := by
  have hw : HasPrimeSum (loss A B) (weightMass A B) := ⟨loss_finite A B, rfl⟩
  have ha : HasPrimeSum (pairGain A B) (primeSum (pairGain A B)) := ⟨gain_finite A B,rfl⟩
  have hb : HasPrimeSum (pairGain B A) (primeSum (pairGain B A)) := ⟨gain_finite B A,rfl⟩
  have hc := HasPrimeSum.two.const_mul 2
  have hL := (((HasPrimeSum.factorization A).add (HasPrimeSum.factorization B)).const_mul 0.23567
    |>.sub hw).sub (HasPrimeSum.three.const_mul 3)
  have hR := (ha.add hb).div_const 2
  have hsum : 0.23567 * (log A + log B) - weightMass A B - 3*log 3 ≤
      (primeSum (pairGain A B) + primeSum (pairGain B A))/2 := by
    rw [← hL.eq, ← hR.eq,primeSum,primeSum]
    refine finsum_le_finsum (hL.fin.mul_left _) (hR.fin.mul_left _) ?_
    intro p
    exact mul_le_mul_of_nonneg_right (pair_cost h p)
      (log_nonneg (by exact_mod_cast p.property.one_le))
  have hh := height_of_global hg h
  have hh' := height_of_global hg h.bac
  have he : logHt B A 2 = logHt A B 2 := by rw [logHt,logHt,max_left_comm]
  rw [he] at hh'
  change primeSum _ ≤ _ at hh hh'
  rw [show primeSum (gainTwo A B) = _ from (ha.sub hc).eq] at hh
  rw [show primeSum (gainTwo B A) = _ from (hb.sub hc).eq] at hh'
  linarith

#print axioms oriented_local
#print axioms pair_bound_of_global
end OAI.NumberTheory.Beal.Cyclic.Kihel.GapTwo
