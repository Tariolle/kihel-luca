module

public import Init

@[expose] public section
namespace KihelFarey

/-- The numerators are represented relative to one integer part. -/
structure Gap where
  base : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

/-- A determinant-one interval outside [√D,√(D+1)], with no small denominator inside. -/
def Gap.check (w : Gap) (D S : Nat) : Bool :=
  decide (0 < w.b ∧ 0 < w.d ∧ w.c*w.b = w.a*w.d+1 ∧ S < w.b+w.d ∧
    (w.base*w.b+w.a)^2 ≤ D*w.b^2 ∧ (D+1)*w.d^2 < (w.base*w.d+w.c)^2)

/-- Determinant-one interval denominator bound, using only natural arithmetic. -/
theorem denominator_bound {a b c d x y : Nat} (hdet : c*b = a*d+1)
    (hleft : a*y < x*b) (hright : x*d < c*y) : b+d ≤ y := by
  have h₁ := Nat.mul_le_mul_right d (show a*y+1 ≤ x*b by omega)
  have h₂ := Nat.mul_le_mul_right b (show x*d+1 ≤ c*y by omega)
  have hs : (a*y)*d+(x*d)*b+(b+d) ≤ (x*b)*d+(c*y)*b := by
    calc
      _ = (a*y+1)*d+(x*d+1)*b := by simp only [Nat.add_mul, Nat.one_mul]; ac_rfl
      _ ≤ _ := Nat.add_le_add h₁ h₂
  have he : (x*b)*d+(c*y)*b = (a*y)*d+(x*d)*b+y := by
    calc
      _ = (x*d)*b+(c*b)*y := by ac_rfl
      _ = _ := by rw [hdet, Nat.add_mul, Nat.one_mul]; ac_rfl
  rw [he] at hs
  omega

private theorem lt_of_sq_lt {a b : Nat} (h : a^2 < b^2) : a < b := by
  by_cases hb : a < b
  · exact hb
  · exact False.elim (Nat.not_lt_of_ge (Nat.pow_le_pow_left (by omega : b≤a) 2) h)

/-- Checks one squarefree core simultaneously, with no modular or exact-sqrt assumptions. -/
theorem Gap.sound {w : Gap} {D S s y : Nat} (hc : w.check D S = true)
    (hs : 0 < s) (hS : s ≤ S) : D*s^2+1 ≠ y^2 := by
  obtain ⟨hb,hd,hd0,hcap,hlo,hhi⟩ := of_decide_eq_true hc
  intro h
  let a := w.base*w.b+w.a
  let c := w.base*w.d+w.c
  have hdet : c*w.b = a*w.d+1 := by
    dsimp [a,c]
    rw [Nat.add_mul, Nat.add_mul, hd0]
    ac_rfl
  have hb2 : 0 < w.b^2 := Nat.pow_pos hb
  have hs2 : 0 < s^2 := Nat.pow_pos hs
  have hleft : a*s < y*w.b := by
    apply lt_of_sq_lt
    calc
      (a*s)^2 = a^2*s^2 := Nat.mul_pow ..
      _ ≤ (D*w.b^2)*s^2 := Nat.mul_le_mul_right _ hlo
      _ = (D*s^2)*w.b^2 := by ac_rfl
      _ < (D*s^2+1)*w.b^2 := Nat.mul_lt_mul_of_pos_right (by omega) hb2
      _ = (y*w.b)^2 := by rw [h,Nat.mul_pow]
  have hright : y*w.d < c*s := by
    have hbnd : y^2 ≤ (D+1)*s^2 := by
      rw [← h, Nat.add_mul, Nat.one_mul]
      omega
    apply lt_of_sq_lt
    calc
      (y*w.d)^2 = y^2*w.d^2 := Nat.mul_pow ..
      _ ≤ ((D+1)*s^2)*w.d^2 := Nat.mul_le_mul_right _ hbnd
      _ = ((D+1)*w.d^2)*s^2 := by ac_rfl
      _ < c^2*s^2 := Nat.mul_lt_mul_of_pos_right hhi hs2
      _ = (c*s)^2 := (Nat.mul_pow ..).symm
  have he := denominator_bound hdet hleft hright
  omega

/-- Simple Newton iteration, used only to compress generated witnesses.
`Gap.check` rechecks its output, so no numerical property is assumed. -/
def rootFrom (D z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => let next := (z+D/z)/2
    if next < z then rootFrom D next k else z

/-- All choices of the odd exponent parities. -/
def cores : List Nat → List Nat
  | [] => [1]
  | p :: ps => let rs := cores ps; rs ++ rs.map (p*·)

#print axioms Gap.sound
end KihelFarey
