module

public import Init

@[expose] public section
namespace KihelDivisors

def extend (seed start : Nat) : Nat → Nat
  | 0 => seed
  | k+1 => Nat.lcm (extend seed start k) (start+k+1)

theorem extend_add (seed start a b : Nat) :
    extend seed start (a+b) = extend (extend seed start a) (start+a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, extend, extend, ih]
    simp only [Nat.add_assoc]

#print axioms extend_add
end KihelDivisors
