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

/-- One progressive-precision Newton inverse-square-root step (division-free). -/
def invStep (D k x p q : Nat) : Nat :=
  let dBits := Nat.add q 8
  let sD := Nat.sub (Nat.mul 2 k) dBits
  let dHi := Nat.shiftRight D sD
  let x2 := Nat.mul x x
  let shT := Nat.sub (Nat.sub (Nat.mul 2 (Nat.add k p)) sD) q
  let t := Nat.shiftRight (Nat.mul dHi x2) shT
  let corr := Nat.sub (Nat.mul 3 (Nat.pow 2 q)) t
  Nat.shiftRight (Nat.mul x corr) (Nat.add p 1)

def invLoop (D k target : Nat) : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | fuel + 1, x, p =>
    match Nat.ble target p with
    | true => x
    | false =>
      let q2 := Nat.sub (Nat.mul 2 p) 2
      let q := match Nat.ble q2 target with | true => q2 | false => target
      invLoop D k target fuel (invStep D k x p q) q

def adjDown (D : Nat) : Nat → Nat → Nat → Nat
  | 0, r, _ => r
  | fuel + 1, r, r2 =>
    match Nat.ble r2 D with
    | true => r
    | false =>
      let r2' := Nat.add (Nat.sub r2 (Nat.mul 2 r)) 1
      adjDown D fuel (Nat.sub r 1) r2'

def adjUp (D : Nat) : Nat → Nat → Nat → Nat
  | 0, r, _ => r
  | fuel + 1, r, r2 =>
    let nxt := Nat.add (Nat.add r2 (Nat.mul 2 r)) 1
    match Nat.ble nxt D with
    | false => r
    | true => adjUp D fuel (Nat.add r 1) nxt

/-- Division-free square-root witness reconstruction from a 32-bit top seed and shift.
`Gap.check` rechecks its output, so no numerical property is assumed. -/
def rootShift (D seed shift : Nat) : Nat :=
  match Nat.ble shift 20 with
  | true => rootFrom D (Nat.mul seed (Nat.pow 2 shift)) 16
  | false =>
    let k := Nat.add shift 32
    let target := Nat.add k 6
    let x0 := Nat.div 1152921504606846976 seed
    let x := invLoop D k target 25 x0 28
    let sTop := Nat.sub k 8
    let r := Nat.shiftRight (Nat.mul (Nat.shiftRight D sTop) x) (Nat.sub (Nat.add k target) sTop)
    let r2 := Nat.mul r r
    match Nat.ble r2 D with
    | false => adjDown D 64 r r2
    | true => adjUp D 64 r r2

/-- All choices of the odd exponent parities. -/
def cores : List Nat → List Nat
  | [] => [1]
  | p :: ps => let rs := cores ps; rs ++ rs.map (p*·)

#print axioms Gap.sound
end KihelFarey
