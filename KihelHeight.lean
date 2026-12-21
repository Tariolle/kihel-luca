module

/-
Generic weighted height bound for a consecutive pair with even product.
Reuses LowJets and HeightBridge, from Tariolle/brocard-ramanujan, 064826230832ae3fdbad50cc0b242df1a528839b.
OAI cyclic framework by OpenAI under Apache-2.0; weight profile uses the q=13/4 estimate of Hotta.
-/
public import KihelWeights
import all HeightBridge
import all LowJets
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace OAI.NumberTheory.Beal.Cyclic.Kihel

open Shape DegreeSix Real
open Brocard (coarseRoot jets unitRoot)

def pairGain (A B : ℕ) (p : Nat.Primes) : ℝ :=
  if p.val = 3 then
    if A.factorization p.val = 0 then wildGain false (B.factorization p.val)
    else wildGain true (A.factorization p.val)
  else baseGain true (A.factorization p.val) + baseGain false (B.factorization p.val)

def loss (A B : ℕ) (p : Nat.Primes) : ℝ :=
  err (A.factorization p.val + B.factorization p.val)

theorem loss_finite (A B : ℕ) : (loss A B).HasFiniteSupport := by
  refine ((HasPrimeSum.factorization A).fin.union (HasPrimeSum.factorization B).fin).subset ?_
  intro p h
  by_contra he
  simp [Function.mem_support] at he
  exact h (by simp [loss, he.1, he.2, err])

theorem gain_finite (A B : ℕ) : (pairGain A B).HasFiniteSupport := by
  refine (((HasPrimeSum.factorization A).fin.union (HasPrimeSum.factorization B).fin).union
    HasPrimeSum.three.fin).subset ?_
  intro p h
  by_contra he
  simp [Function.mem_support] at he
  by_cases hp : p.val = 3
  · simp [hp] at he
  · exact h (by simp [pairGain, hp, he.1.1, he.1.2, baseGain, small])

variable {A B : ℕ} {p : Nat.Primes} {x y : PadicAlgCl p.val} {X Y : ℤ}

private lemma div_weak (hp : p.val ≠ 2) (h : PrimitiveSum A B 1)
    (hX : X.natAbs = A) (hY : Y.natAbs = B) (hx : x^2 = X) (hy : y^2 = Y)
    (hr : VExact p.val (y+x) 0) (ht : VExact p.val (y-x) 0) :
    JExact ((y+x)/(y-x)) 0 (0-1) := by
  have ha := coarseRoot (p:=p) hX h.a_pos hx
  have hb := coarseRoot (p:=p) hY h.b_pos hy
  simpa [w, hp] using ((hb.add ha).exact hr).div ((hb.sub ha).exact ht)

private lemma zero_jet (hp : p.val ≠ 2) (h : PrimitiveSum A B 1)
    (hX : X.natAbs = A) (hY : Y.natAbs = B) (hx : x^2 = X) (hy : y^2 = Y)
    (ha : A.factorization p.val = 0) (hb : B.factorization p.val = 0)
    (hr : VExact p.val (y+x) 0) (ht : VExact p.val (y-x) 0) :
    JExact ((y+x)/(y-x)) 0 (0-0) := by
  have hu := (unitRoot hX h.a_pos hx ha hp).bound
  have hv := (unitRoot hY h.b_pos hy hb hp).bound
  simpa using ((hv.add hu).exact hr).div ((hv.sub hu).exact ht)

private lemma wild_inactive (hp : p.val = 3) {m : ℕ} (hm : m < 5) (s : Bool)
    (hz : JExact ((y+x)/(y-x)) 0 (0-1)) :
    hex.Local p q ((y+x)/(y-x)) (wildGain s m) := by
  refine .inactive hz (by norm_num) ?_
  norm_num [vd, wild, n, hp, wildGain, hm]

theorem oriented_local (h : PrimitiveSum A B 1)
    (h2 : 1 ≤ A.factorization 2 + B.factorization 2)
    (hX : X.natAbs = A) (hY : Y.natAbs = B) (hd : Y-X = (1:ℕ))
    (hx : x^2 = X) (hy : y^2 = Y) :
    hex.Local p q ((y+x)/(y-x)) (pairGain A B p) ∧ hex.padMin (y+x) (y-x) = 0 := by
  obtain ⟨hr, ht, near, far⟩ := jets (p := p) h hX hY hd hx hy
  refine ⟨?_, by rw [padMin,hr.padVal,ht.padVal,min_self,mul_zero]⟩
  have zero_tame (s : Bool) : baseGain s 0 = 0 := by simp [baseGain, small]
  have exclusive (ha : p.val ∣ A) : ¬ p.val ∣ B := fun hb =>
      p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd ha hb)
  by_cases hp3 : p.val = 3
  · have hp2 : p.val ≠ 2 := by omega
    have hz := div_weak hp2 h hX hY hx hy hr ht
    rw [pairGain, if_pos hp3]
    by_cases ha : A.factorization p.val = 0
    · rw [if_pos ha]
      by_cases hb : B.factorization p.val < 5
      · exact wild_inactive hp3 hb false hz
      · exact wild_mark hp3 false (by omega) far
    · rw [if_neg ha]
      by_cases hs : A.factorization p.val < 5
      · exact wild_inactive hp3 hs true hz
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
        have hp2 : p.val ≠ 2 := by
          intro e; rw [e] at ha' hb'; omega
        have hz := zero_jet hp2 h hX hY hx hy ha' hb' hr ht
        rw [hb', zero_tame]
        exact .inactive hz le_rfl (by norm_num [vd, wild, n, hp3])

private lemma overhead :
    log 2 + hex.delta + max 0 (log 3 + budget q) ≤ 4 := by
  unfold delta budget q
  norm_num [e] <;> beal_num

theorem height_of_global (hg : Global Shape.Local)
    (h : PrimitiveSum A B 1) (h2 : 1 ≤ A.factorization 2 + B.factorization 2) :
    primeSum (pairGain A B) ≤ logHt A B 1 / 3 + 14 := by
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)
  let L := logHt A B 1 / 3 + 10
  have hb : primeSum (pairGain A B) ≤
      log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget q) := by
    apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) q _ (pairGain A B)
      (fun _ ↦ 0) hω stable avoid (fun _ ↦ mem) (by norm_num [q])
      (gain_finite A B) HasPrimeSum.zero.fin
    · intro _ σ
      rw [map_add, map_sub]
      exact (arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
        (by rw [← map_pow, hy, map_intCast])).trans (by dsimp [L]; linarith)
    · intro pr σ
      simp only [map_add, map_sub]
      obtain ⟨loc, pad⟩ := oriented_local (p:=pr) (x:=σ x) (y:=σ y) h h2 hX hY hd
        (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
      exact ⟨fun _ ↦ pairGain A B pr, fun _ ↦ ⟨loc, pad.le⟩, by simp [pad]⟩
    · have hL : 0 ≤ logHt A B 1 := by
        apply log_nonneg
        exact_mod_cast (show (1 : ℕ) ≤ max A (max B 1) from le_trans (le_max_right B 1) (le_max_right A (max B 1)))
      rw [HasPrimeSum.zero.eq]
      dsimp [L]
      linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  rw [card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
  dsimp [L] at hb
  linarith [overhead]

private lemma pair_cost (h : PrimitiveSum A B 1) (p : Nat.Primes) :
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

def weightMass (A B : ℕ) : ℝ := primeSum (loss A B)

theorem pair_bound_of_global (hg : Global Shape.Local) (h : PrimitiveSum A B 1)
    (h2 : 1 ≤ A.factorization 2 + B.factorization 2) :
    0.23567 * (log A + log B) ≤
    logHt A B 1 / 3 + 14 + weightMass A B + 3 * log 3 := by
  have hw : HasPrimeSum (loss A B) (weightMass A B) := ⟨loss_finite A B, rfl⟩
  have hfa : HasPrimeSum (pairGain A B) (primeSum (pairGain A B)) := ⟨gain_finite A B, rfl⟩
  have hfb : HasPrimeSum (pairGain B A) (primeSum (pairGain B A)) := ⟨gain_finite B A, rfl⟩
  have hL := (((HasPrimeSum.factorization A).add (HasPrimeSum.factorization B)).const_mul 0.23567
    |>.sub hw).sub (HasPrimeSum.three.const_mul 3)
  have hR := (hfa.add hfb).div_const 2
  have hsum : 0.23567 * (log A + log B) - weightMass A B - 3 * log 3 ≤
      (primeSum (pairGain A B) + primeSum (pairGain B A))/2 := by
    rw [← hL.eq, ← hR.eq, primeSum, primeSum]
    refine finsum_le_finsum (hL.fin.mul_left _) (hR.fin.mul_left _) ?_
    intro p
    exact mul_le_mul_of_nonneg_right (pair_cost h p) (log_nonneg (by exact_mod_cast p.property.one_le))
  have hright := height_of_global hg h.bac (by omega)
  have he : logHt B A 1 = logHt A B 1 := by rw [logHt,logHt,max_left_comm]
  rw [he] at hright
  linarith [height_of_global hg h h2]

#print axioms oriented_local
#print axioms height_of_global
#print axioms pair_bound_of_global

end OAI.NumberTheory.Beal.Cyclic.Kihel

