module

/- Odd double factorial and its small-state, pure-kernel residue recurrence. -/
public import GaussCore
public import KihelNonResidue
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
namespace KihelGauss
open Finset Nat
open scoped BigOperators Nat

def oddProd (m : ℕ) : ℕ := ∏ i ∈ range m, (2*i+1)
lemma oddProd_zero : oddProd 0=1 := by simp [oddProd]
lemma oddProd_succ (m : ℕ) : oddProd (m+1) = oddProd m*(2*m+1) := by
  rw [oddProd,prod_range_succ]; rfl

theorem G_two (m : ℕ) : G (2*m) 2 = oddProd m := by
  rw [G_eq,oddProd]
  symm
  apply prod_bij (fun i _ ↦ 2*i+1)
  · intro i hi
    have hh := mem_range.mp hi
    exact mem_idx.mpr ⟨by omega,by omega,Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)⟩
  · intro a _ b _ he
    omega
  · intro k hk
    obtain ⟨hk0,hk2,hkc⟩ := mem_idx.mp hk
    have hk' : ¬2∣k := Nat.prime_two.coprime_iff_not_dvd.mp hkc
    refine ⟨k/2,mem_range.mpr (by omega),by omega⟩
  · simp

lemma odd_oddProd (m : ℕ) : Odd (oddProd m) := by
  induction m with
  | zero => simp [oddProd]
  | succ m ih => rw [oddProd_succ]; exact ih.mul ⟨m,by omega⟩

namespace DoubleSieve

def advance (M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,x => x
  | k+1,m,x => advance M k (m+1) (x*(2*m+1)%M)

lemma advance_spec (M d m : ℕ) :
    advance M d m (oddProd m%M) = oddProd (m+d)%M := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    rw [advance,Nat.mod_mul_mod,← oddProd_succ,ih,Nat.add_right_comm]
    rfl

def delta : ℕ := 4096
def period : ℕ := 2048
def atPeriod (m : ℕ) : ℕ := advance delta (m%period) 0 1

private lemma one_period : oddProd period % delta=1 := by
  have hh := advance_spec delta period 0
  rw [oddProd_zero,zero_add,show 1%delta=1 by decide] at hh
  rw [← hh]
  decide +kernel

theorem periodic (m : ℕ) : oddProd (m+period)%delta=oddProd m%delta := by
  induction m with
  | zero => simpa [oddProd_zero,delta] using one_period
  | succ m ih =>
    rw [show m+1+period=(m+period)+1 by omega,oddProd_succ,oddProd_succ,
      Nat.mul_mod,ih,← Nat.mul_mod]
    have hm : (2*(m+period)+1)%delta=(2*m+1)%delta := by
      unfold period delta; omega
    rw [Nat.mul_mod,hm,← Nat.mul_mod]

lemma periodic_mul (m j : ℕ) :
    oddProd (m+period*j)%delta=oddProd m%delta := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,periodic,ih]

lemma atPeriod_spec (m : ℕ) : atPeriod m = oddProd m%delta := by
  unfold atPeriod
  rw [← show oddProd 0 % delta=1 by decide,advance_spec,zero_add]
  conv_rhs => rw [← Nat.mod_add_div m period,periodic_mul]

/-- Packed square masks avoid recomputing a deduplicated list in each kernel row.
    Soundness only needs every square to be marked; in particular 0 is marked. -/
def squareMask : ℕ := 0x202021202020212020202120203021202020212020202120202021202030212020202120202021202020212020302120202021202020213020202120203021202020212020202120202021202030212020202120202021202020212020302120202021202020212020202120203021202020212020202130202021202030212020202120202021202020212020302120202021202020212020202120203021202020212020202120202021202030212020202120202021302020212020302120202021202020212020202120203021202020212020202120202021202030213020202120202021202020212020302120202021202020213020202120203021202020212020202120202021202030212020202120202021202020212020302120202021202020212020202120203021202020212020202130202021202030212020202120202021202020212020302120202021202020212020202120203021202020212020202120202021202030212020202120202021302020212020302130202021202020212020202120203021202020212020202120202021202030212020202120202021202020212020302120202021202020213020202120203021202020212020202120202021202030212020202120202021202020212020302130202021202020212020202120203021202020212020202130202021202030213
def squareHit (r : ℕ) : Bool := Nat.testBit squareMask r
def squareCheck : ℕ → ℕ → Bool
  | 0,_ => true
  | k+1,y => squareHit (y^2%delta) && squareCheck k (y+1)

private lemma squareMask_checked : squareCheck delta 0=true := by decide +kernel

private theorem squareCheck_sound {s k : ℕ} (h : squareCheck k s=true) :
    ∀ a, s≤a → a<s+k → squareHit (a^2%delta)=true := by
  induction k generalizing s with
  | zero => intros; omega
  | succ k ih =>
    rw [squareCheck,Bool.and_eq_true] at h
    intro a ha hb
    rcases Nat.eq_or_lt_of_le ha with rfl|ht
    · exact h.1
    · exact ih h.2 a (by omega) (by omega)

def accepts (m : ℕ) : Bool := squareHit ((atPeriod m+1)%delta)

theorem accepts_of_square {m y : ℕ} (h : oddProd m+1=y^2) : accepts m = true := by
  have hh := squareCheck_sound squareMask_checked (y%delta) (Nat.zero_le _)
    (by simpa using Nat.mod_lt y (show 0<delta by decide))
  rw [← Nat.pow_mod y 2 delta,← h,Nat.add_mod (oddProd m) 1 delta] at hh
  simpa [accepts,atPeriod_spec,show 1%delta=1 by decide] using hh

/-- Use a packed bitset for the periodic filter in the main certificate. -/
def bit (w m : ℕ) : Bool := Nat.testBit w (m%period)
def bitCheck (w : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | k+1,m,x => (bit w m == squareHit ((x+1)%delta)) &&
      bitCheck w k (m+1) (x*(2*m+1)%delta)

private lemma bitCheck_sound {w k m : ℕ} (h : bitCheck w k m (oddProd m%delta)=true) :
    ∀ j, m≤j → j<m+k → bit w j = squareHit ((oddProd j%delta+1)%delta) := by
  induction k generalizing m with
  | zero => intros; omega
  | succ k ih =>
    rw [bitCheck,Bool.and_eq_true,beq_iff_eq,Nat.mod_mul_mod,← oddProd_succ] at h
    intro j hj hj'
    rcases Nat.eq_or_lt_of_le hj with rfl|hs
    · exact h.1
    · exact ih h.2 j (by omega) (by omega)

theorem bit_sound {w m y : ℕ} (hw : bitCheck w period 0 1=true)
    (hy : oddProd m+1=y^2) : bit w m=true := by
  have hb : bit w m = bit w (m%period) := by simp [bit]
  rw [hb]
  have h0 : oddProd 0 % delta = 1 := by decide
  have hh := bitCheck_sound (h0 ▸ hw) (m%period) (Nat.zero_le _)
    (by simpa using Nat.mod_lt m (show 0<period by decide))
  rw [hh]
  simpa [accepts,atPeriod,← h0,advance_spec] using accepts_of_square hy

/- The search generates a single q ≡ 3 (mod 4), and a > 0 with
   x + 1 + a² = 0 modulo q, where x is the current odd product.
   The paired recurrence below checks the row and its next state together. -/
structure PrimeSet where
  modulus : ℕ
  pick : ℕ → ℕ
  count : ℕ

structure PrimeSet.Valid (M : PrimeSet) : Prop where
  fact (i : ℕ) (hi : i<M.count) : (M.pick i).Prime ∧ M.pick i % 4=3 ∧ 2<M.pick i ∧ M.pick i ∣ M.modulus

def row (M : PrimeSet) (x w : ℕ) : Bool :=
  let i := w % M.count
  let a := w / M.count
  let p := M.pick i
  decide (i < M.count) && decide (0 < a) && decide (a < p) && (x+1+a^2)%p == 0

def scan (M : PrimeSet) (bits radix : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => true
  | k+1,m,x,words =>
    let next := x*(2*m+1)%M.modulus
    if m=2 ∨ m=3 ∨ bit bits m=false then scan M bits radix k (m+1) next words
    else row M x (words%radix) && scan M bits radix k (m+1) next (words/radix)

theorem row_residue_sound {M : PrimeSet} (hM : M.Valid) {R w : ℕ}
    (hh : row M (R % M.modulus) w=true) :
    ∀ y : ℕ, R+1 ≠ y^2 := by
  unfold row at hh
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
  obtain ⟨hp,hp3,hp2,hpM⟩ := hM.fact (w%M.count) hh.1.1.1
  apply Kihel.Certificate.witness _ _ (R%M.modulus) (w/M.count)
    hp hp3 hp2 hh.1.1.2 hh.1.2 _ hh.2
  exact (Nat.mod_mod_of_dvd _ hpM).symm

private theorem row_sound {M : PrimeSet} (hM : M.Valid) {m w : ℕ}
    (hh : row M (oddProd m % M.modulus) w=true) :
    ∀ y : ℕ, oddProd m+1 ≠ y^2 := by
  unfold row at hh
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
  obtain ⟨hp,hp3,hp2,hpM⟩ := hM.fact (w%M.count) hh.1.1.1
  apply Kihel.Certificate.witness _ _ (oddProd m%M.modulus) (w/M.count)
    hp hp3 hp2 hh.1.1.2 hh.1.2 _ hh.2
  exact (Nat.mod_mod_of_dvd _ hpM).symm

theorem scan_sound {M : PrimeSet} (hM : M.Valid) {bits radix k m words : ℕ}
    (hb : bitCheck bits period 0 1=true)
    (hh : scan M bits radix k m (oddProd m % M.modulus) words=true) :
    ∀ j, m≤j → j<m+k → ∀ y : ℕ, oddProd j+1=y^2 → j=2 ∨ j=3 := by
  induction k generalizing m words with
  | zero => intros; omega
  | succ k ih =>
    rw [scan,Nat.mod_mul_mod,← oddProd_succ] at hh
    split at hh
    · rename_i hskip
      intro j hj hj' y hy
      rcases Nat.eq_or_lt_of_le hj with rfl|hgt
      · rcases hskip with h2|h3|hno
        · exact Or.inl h2
        · exact Or.inr h3
        · have hk : bit bits m=true := bit_sound (w:=bits) (m:=m) (y:=y) hb hy
          exact False.elim (Bool.noConfusion (hno.symm.trans hk))
      · exact ih hh j (by omega) (by omega) y hy
    · simp only [Bool.and_eq_true] at hh
      intro j hj hj' y hy
      rcases Nat.eq_or_lt_of_le hj with rfl|hgt
      · exact False.elim (row_sound hM hh.1 y hy)
      · exact ih hh.2 j (by omega) (by omega) y hy

/-- A chunk checks its right-hand state separately, facilitating resumption. -/
inductive Checked (M : PrimeSet) (bits radix : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | chunk (start len x words : ℕ)
      (ok : scan M bits radix len start x words=true) :
      Checked M bits radix start (start+len) x (advance M.modulus len start x)
  | join {i j k x y z : ℕ} :
      Checked M bits radix i j x y → Checked M bits radix j k y z →
      Checked M bits radix i k x z

theorem Checked.sound {M : PrimeSet} (hM : M.Valid) {bits radix i k x z : ℕ}
    (hb : bitCheck bits period 0 1=true) (hh : Checked M bits radix i k x z)
    (hx : x=oddProd i%M.modulus) : z=oddProd k%M.modulus ∧
      ∀ j, i≤j → j<k → ∀ y, oddProd j+1=y^2 → j=2 ∨ j=3 := by
  induction hh with
  | chunk start len x words ok =>
    subst x
    exact ⟨advance_spec _ _ _,scan_sound hM hb ok⟩
  | @join i j k x y z hl hr il ir =>
    obtain ⟨hy,hl'⟩ := il hx
    obtain ⟨hz,hr'⟩ := ir hy
    refine ⟨hz,fun t ht hk y he ↦ ?_⟩
    by_cases hj : t<j
    · exact hl' t ht hj y he
    · exact hr' t (by omega) hk y he

/-- Also validate the continuation state in the same Boolean traversal. -/
def scanFull (M : PrimeSet) (bits radix finish : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,x,_ => x==finish
  | k+1,m,x,words =>
    let next := x*(2*m+1)%M.modulus
    if m=2 ∨ m=3 ∨ bit bits m=false then scanFull M bits radix finish k (m+1) next words
    else row M x (words%radix) && scanFull M bits radix finish k (m+1) next (words/radix)

private theorem full_sound {M : PrimeSet} {bits radix finish k m x words : ℕ}
    (h : scanFull M bits radix finish k m x words=true) :
    scan M bits radix k m x words=true ∧ advance M.modulus k m x=finish := by
  induction k generalizing m x words with
  | zero => exact ⟨rfl,beq_iff_eq.mp h⟩
  | succ k ih =>
    rw [scanFull] at h
    rw [scan,advance]
    split at h
    · rename_i hskip
      rw [if_pos hskip]
      exact ih h
    · rename_i hgo
      rw [if_neg hgo, Bool.and_eq_true]
      rw [Bool.and_eq_true] at h
      exact ⟨⟨h.1,(ih h.2).1⟩,(ih h.2).2⟩

theorem Checked.fastChunk {M : PrimeSet} {bits radix start len x endx words : ℕ}
    (h : scanFull M bits radix endx len start x words=true) :
    Checked M bits radix start (start+len) x endx := by
  obtain ⟨ho,he⟩ := full_sound h
  rw [← he]
  exact .chunk start len x words ho

/-- This interval join lemma makes the fixed boundary indices explicit. -/
theorem Checked.joinWith {M : PrimeSet} {bits radix i j k x y z : ℕ}
    (h1 : Checked M bits radix i j x y) (h2 : Checked M bits radix j k y z) :
    Checked M bits radix i k x z := .join h1 h2

#print axioms periodic
#print axioms Checked.sound
end DoubleSieve
end KihelGauss
