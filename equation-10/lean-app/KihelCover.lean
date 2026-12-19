module
/-
Verified interval coverage for a certificate made of packed 32-bit words.
Independent of the arithmetic sieve. No native computation.
-/
public import Lean

@[expose] public section
set_option autoImplicit false
namespace Kihel.Certificate

def radix : Nat := 4294967296

def scan (test : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, n, w => test n (w % radix) && scan test k (n+1) (w / radix)

def Covered (test : Nat → Nat → Bool) (start stop : Nat) : Prop :=
  ∀ i, start ≤ i → i < stop → ∃ w, test i w = true

inductive Cover (test : Nat → Nat → Bool) : Nat → Nat → Prop
  | chunk (start len words : Nat) (ok : scan test len start words = true) :
      Cover test start (start+len)
  | join {start mid stop} :
      Cover test start mid → Cover test mid stop → Cover test start stop

theorem scan_sound {test : Nat → Nat → Bool} {k n words : Nat}
    (h : scan test k n words = true) : Covered test n (n+k) := by
  induction k generalizing n words with
  | zero =>
    intro i hi hj
    omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro i hni hil
    rcases Nat.eq_or_lt_of_le hni with rfl | hh
    · exact ⟨words % radix, h.1⟩
    · exact ih h.2 i (by omega) (by omega)

theorem Cover.sound {test : Nat → Nat → Bool} {l r : Nat} (h : Cover test l r) :
    Covered test l r := by
  induction h with
  | chunk start len words ok => exact scan_sound ok
  | @join start mid stop _ _ ih1 ih2 =>
    intro i hi hj
    by_cases h : i < mid
    · exact ih1 i hi h
    · exact ih2 i (by omega) hj

theorem Cover.apply_to {test : Nat → Nat → Bool} {P : Nat → Prop} {l r : Nat}
    (h : Cover test l r) (sound : ∀ i w, test i w = true → P i) :
    ∀ i, l ≤ i → i < r → P i := by
  intro i hi hj
  obtain ⟨w, hw⟩ := h.sound i hi hj
  exact sound i w hw

#print axioms Cover.sound
#print axioms Cover.apply_to

end Kihel.Certificate

