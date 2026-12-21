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

def checkJumpSlow (M : PrimeSet) (base : List Nat) (radix start len x endx w : Nat) : Bool :=
  scanSlots M radix (start+len) endx (blockSlots base start len) start x w

def mask40 : Nat := 0xffffffffff
def mask36w : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def rowFast (M : PrimeSet) (x w : Nat) : Bool :=
  let i := Nat.land w 31
  let a := Nat.shiftRight w 5
  let p := M.pick i
  match Nat.ble 1 a with
  | false => false
  | true =>
    match Nat.ble (Nat.add a 1) p with
    | false => false
    | true => Nat.beq (Nat.mod (Nat.add (Nat.add x 1) (Nat.mul a a)) p) 0

def prod4 (a : Nat) : Nat :=
  Nat.mul (Nat.mul a (Nat.add a 2)) (Nat.mul (Nat.add a 4) (Nat.add a 6))

def prod8 (a : Nat) : Nat :=
  Nat.mul (prod4 a) (prod4 (Nat.add a 8))

def gapRec : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, a => Nat.mul a (gapRec k (Nat.add a 2))

def gapFast (d a : Nat) : Nat :=
  match Nat.beq d 1 with
  | true => a
  | false =>
  match Nat.beq d 16 with
  | true => Nat.mul (prod8 a) (prod8 (Nat.add a 16))
  | false =>
  match Nat.beq d 15 with
  | true => Nat.mul (Nat.mul (prod8 a) (prod4 (Nat.add a 16)))
      (Nat.mul (Nat.mul (Nat.add a 24) (Nat.add a 26)) (Nat.add a 28))
  | false =>
  match Nat.beq d 12 with
  | true => Nat.mul (prod8 a) (prod4 (Nat.add a 16))
  | false =>
  match Nat.beq d 3 with
  | true => Nat.mul (Nat.mul a (Nat.add a 2)) (Nat.add a 4)
  | false =>
  match Nat.beq d 2 with
  | true => Nat.mul a (Nat.add a 2)
  | false =>
  match Nat.beq d 13 with
  | true => Nat.mul (Nat.mul (prod8 a) (prod4 (Nat.add a 16))) (Nat.add a 24)
  | false => gapRec d a

def jumpFast (M d m x : Nat) : Nat :=
  Nat.mod (Nat.mul x (gapFast d (Nat.add (Nat.mul 2 m) 1))) M

def takeExact (M : PrimeSet) (pStart : Nat) (cont : List Nat → Nat → Nat → Bool) :
    Nat → List Nat → Nat → Nat → Nat → Bool
  | 0, l, m, x, _ => cont l m x
  | _+1, [], _, _, _ => false
  | n+1, o :: rest, m, x, ws =>
    match Nat.ble o 2047 with
    | false => false
    | true =>
      let j := Nat.add pStart o
      match Nat.ble m j with
      | false => false
      | true =>
        let z := jumpFast M.modulus (Nat.sub j m) m x
        match rowFast M z (Nat.land ws mask40) with
        | false => false
        | true => takeExact M pStart cont n rest j z (Nat.shiftRight ws 40)

def scanPeriod216 (M : PrimeSet) (pStart : Nat) (base : List Nat)
    (cont : Nat → Nat → Nat → Bool) (m x w : Nat) : Bool :=
  takeExact M pStart (fun l1 m1 x1 =>
  takeExact M pStart (fun l2 m2 x2 =>
  takeExact M pStart (fun l3 m3 x3 =>
  takeExact M pStart (fun l4 m4 x4 =>
  takeExact M pStart (fun l5 m5 x5 =>
  takeExact M pStart (fun l6 m6 x6 =>
    match l6 with
    | [] => cont m6 x6 (Nat.shiftRight w 8640)
    | _ :: _ => false)
    36 l5 m5 x5 (Nat.land (Nat.shiftRight w 7200) mask36w))
    36 l4 m4 x4 (Nat.land (Nat.shiftRight w 5760) mask36w))
    36 l3 m3 x3 (Nat.land (Nat.shiftRight w 4320) mask36w))
    36 l2 m2 x2 (Nat.land (Nat.shiftRight w 2880) mask36w))
    36 l1 m1 x1 (Nat.land (Nat.shiftRight w 1440) mask36w))
    36 base m x (Nat.land w mask36w)

def checkJump (M : PrimeSet) (base : List Nat) (radix start len x endx w : Nat) : Bool :=
  match Nat.beq len 4096 with
  | false => checkJumpSlow M base radix start len x endx w
  | true =>
    match Nat.ble 4 start with
    | false => checkJumpSlow M base radix start len x endx w
    | true =>
      match Nat.beq radix 1099511627776 with
      | false => checkJumpSlow M base radix start len x endx w
      | true =>
        match Nat.beq M.count 32 with
        | false => checkJumpSlow M base radix start len x endx w
        | true =>
          let stop := Nat.add start 4096
          scanPeriod216 M start base (fun m1 x1 w1 =>
            scanPeriod216 M (Nat.add start 2048) base (fun m2 x2 _ =>
              match Nat.ble m2 stop with
              | false => false
              | true => Nat.beq (jumpFast M.modulus (Nat.sub stop m2) m2 x2) endx)
            m1 x1 w1) start x w

inductive Checked (M : PrimeSet) (base : List Nat) (radix : Nat) : Nat → Nat → Nat → Nat → Prop
  | chunk (start len x endx w : Nat) (alignment : start%period=0)
      (ok : checkJump M base radix start len x endx w=true) :
      Checked M base radix start (start+len) x endx
  | join {i j k x y z : Nat} : Checked M base radix i j x y → Checked M base radix j k y z →
      Checked M base radix i k x z

end KihelGauss.KernelDouble
