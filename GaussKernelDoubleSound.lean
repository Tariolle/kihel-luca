module

/- The core double-factorial checker is an implementation of the original sparse checker. -/
public import GaussKernelDouble
public import GaussFastJump
public import GaussKernelOddSound

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KihelGauss.KernelDouble

private theorem checkJump_eq (M : DoubleSieve.PrimeSet) (base : List ℕ) (radix start len x endx w : ℕ) :
    checkJump (KernelOdd.ofSet M) base radix start len x endx w=
      DoubleSieve.checkJump M base radix start len x endx w := rfl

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
