module

/- The core double-factorial checker is an implementation of the original sparse checker. -/
public import GaussKernelDouble
public import GaussFastJump
public import GaussKernelOddSound

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KihelGauss.KernelDouble

private theorem row_eq (M : DoubleSieve.PrimeSet) (x w : ℕ) :
    row (KernelOdd.ofSet M) x w=DoubleSieve.row M x w := rfl

private theorem gapProd_eq (k m : ℕ) : gapProd k m=DoubleSieve.gapProd k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [gapProd,DoubleSieve.gapProd,ih]

private theorem jump_eq (M d m x : ℕ) : jump M d m x=DoubleSieve.jump M d m x := by
  simp [jump,DoubleSieve.jump,gapProd_eq]

private theorem scanSlots_eq (M : DoubleSieve.PrimeSet) (radix stop endx : ℕ) (S : List ℕ) (m x w : ℕ) :
    scanSlots (KernelOdd.ofSet M) radix stop endx S m x w=
      DoubleSieve.scanSlots M radix stop endx S m x w := by
  induction S generalizing m x w with
  | nil => simp [scanSlots,DoubleSieve.scanSlots,KernelOdd.ofSet,jump_eq]
  | cons j S ih =>
    have hm : (KernelOdd.ofSet M).modulus=M.modulus := rfl
    simp only [scanSlots,DoubleSieve.scanSlots,hm,jump_eq,row_eq,ih]

private theorem repeatOffsets_eq (base : List ℕ) (k : ℕ) :
    repeatOffsets base k=DoubleSieve.repeatOffsets base k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatOffsets,DoubleSieve.repeatOffsets,period,DoubleSieve.period,ih]

private theorem blockSlots_eq (base : List ℕ) (s l : ℕ) :
    blockSlots base s l=DoubleSieve.blockSlots base s l := by
  simp [blockSlots,DoubleSieve.blockSlots,period,DoubleSieve.period,repeatOffsets_eq]

private theorem checkJump_eq (M : DoubleSieve.PrimeSet) (base : List ℕ) (radix start len x endx w : ℕ) :
    checkJump (KernelOdd.ofSet M) base radix start len x endx w=
      DoubleSieve.checkJump M base radix start len x endx w := by
  simp [checkJump,DoubleSieve.checkJump,scanSlots_eq,blockSlots_eq]

theorem Checked.to_math {M : DoubleSieve.PrimeSet} {bits radix i k x y : ℕ} {base : List ℕ}
    (h : Checked (KernelOdd.ofSet M) base radix i k x y) (hM : M.Valid)
    (hb : DoubleSieve.bitCheck bits DoubleSieve.period 0 1=true)
    (ho : DoubleSieve.offsetCheck bits base=true) : DoubleSieve.Verified M i k x y := by
  induction h with
  | chunk s l x y w ha hc =>
    exact DoubleSieve.Verified.sparseChunk hM hb ho ha (checkJump_eq M base radix s l x y w ▸ hc)
  | join _ _ ih ih' => exact .join ih ih'

#print axioms Checked.to_math
end KihelGauss.KernelDouble
