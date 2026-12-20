module

/- Init-only checker for the complete odd double-factorial sieve. -/
public import GaussKernelOdd

@[expose] public section
set_option autoImplicit false
namespace KihelGauss.KernelDouble
open KernelOdd (PrimeSet)

def period : Nat := 2048

def row (M : PrimeSet) (x w : Nat) : Bool :=
  let i := w % M.count
  let a := w / M.count
  let p := M.pick i
  decide (i < M.count) && decide (0 < a) && decide (a < p) && (x+1+a^2)%p == 0

def gapProd : Nat → Nat → Nat
  | 0,_ => 1
  | k+1,m => (2*m+1)*gapProd k (m+1)

def jump (M d m x : Nat) : Nat := x*gapProd d m%M

def scanSlots (M : PrimeSet) (radix stop endx : Nat) : List Nat → Nat → Nat → Nat → Bool
  | [],m,x,_ => decide (m≤stop) && jump M.modulus (stop-m) m x == endx
  | j::rest,m,x,w =>
    let z := jump M.modulus (j-m) m x
    if m≤j then
      if j=2 ∨ j=3 then scanSlots M radix stop endx rest j z w
      else row M z (w%radix) && scanSlots M radix stop endx rest j z (w/radix)
    else false

def repeatOffsets (base : List Nat) : Nat → List Nat
  | 0 => []
  | k+1 => repeatOffsets base k ++ base.map (fun x ↦ k*period+x)

def blockSlots (base : List Nat) (start len : Nat) : List Nat :=
  (((repeatOffsets base ((len+period-1)/period)).filter (·<len)).map (start+·))

def checkJump (M : PrimeSet) (base : List Nat) (radix start len x endx w : Nat) : Bool :=
  scanSlots M radix (start+len) endx (blockSlots base start len) start x w

inductive Checked (M : PrimeSet) (base : List Nat) (radix : Nat) : Nat → Nat → Nat → Nat → Prop
  | chunk (start len x endx w : Nat) (alignment : start%period=0)
      (ok : checkJump M base radix start len x endx w=true) :
      Checked M base radix start (start+len) x endx
  | join {i j k x y z : Nat} : Checked M base radix i j x y → Checked M base radix j k y z →
      Checked M base radix i k x z

end KihelGauss.KernelDouble
