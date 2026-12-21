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

/-- Both endpoint tests share the same large square. -/
def endpointSq (r b a : Nat) : Nat :=
  r*r*(b*b) + a*(2*(r*b)+a)

private theorem endpointSq_eq (r b a : Nat) : endpointSq r b a = (r*b+a)^2 := by
  unfold endpointSq
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.two_mul, Nat.mul_add]
  ac_rfl

/-- A determinant-one interval outside [√D,√(D+1)], with no small denominator inside. -/
def Gap.check (w : Gap) (D S : Nat) : Bool :=
  decide (0 < w.b ∧ 0 < w.d ∧ w.c*w.b = w.a*w.d+1 ∧ S < w.b+w.d ∧
    endpointSq w.base w.b w.a ≤ D*w.b^2 ∧ (D+1)*w.d^2 < endpointSq w.base w.d w.c)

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
  rw [endpointSq_eq] at hlo hhi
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

/-- Reconstruct the integer part from a short inverse square root seed.
At index i, x approximates 2^(k+p)/√D. Doubling precision from p to q
uses the leading q+8 bits of D. The final 32 guard bits reduce rounding
errors. Correctness depends only on the two inequalities in Gap.check. -/
def invStep (D k x p q : Nat) : Nat :=
  let s := Nat.sub (Nat.mul 2 k) (Nat.add q 8)
  let top := Nat.shiftRight D s
  let scale := Nat.sub (Nat.sub (Nat.mul 2 (Nat.add k p)) s) q
  let t := Nat.shiftRight (Nat.mul top (Nat.mul x x)) scale
  let corr := Nat.sub (Nat.shiftLeft 3 q) t
  Nat.shiftRight (Nat.mul x corr) (Nat.add p 1)

def rootShift (D seed k count : Nat) : Nat :=
  let prec := fun i => Nat.add (Nat.shiftRight (Nat.add k 29) i) 3
  let x := Nat.rec (motive := fun _ => Nat) seed (fun i x =>
    let j := Nat.sub count (Nat.succ i)
    invStep D k x (prec (Nat.succ j)) (prec j)) count
  let s := Nat.sub k 40
  Nat.shiftRight (Nat.mul (Nat.shiftRight D s) x) (Nat.add k 72)

/-- All choices of the odd exponent parities. -/
def cores : List Nat → List Nat
  | [] => [1]
  | p :: ps => let rs := cores ps; rs ++ rs.map (p*·)

#print axioms Gap.sound
end KihelFarey
