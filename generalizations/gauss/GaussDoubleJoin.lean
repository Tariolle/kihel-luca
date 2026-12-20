module

/- Composition of the exact half-open intervals: VM prefix, VM middle, PC tail.
   These proof arguments are discharged only by independently checked certificates. -/
public import GaussKernelDoubleSound

@[expose] public section
set_option autoImplicit false
namespace KihelGauss.KernelDouble

theorem joinThree {M : DoubleSieve.PrimeSet} {bits radix x a b z : ℕ} {offsets : List ℕ}
    (hM : M.Valid) (hb : DoubleSieve.bitCheck bits DoubleSieve.period 0 1=true)
    (ho : DoubleSieve.offsetCheck bits offsets=true)
    (hprefix : DoubleSieve.Verified M 0 50331648 x a)
    (middle : Checked (KernelOdd.ofSet M) offsets radix 50331648 104857600 a b)
    (tail : Checked (KernelOdd.ofSet M) offsets radix 104857600 125000000 b z) :
    DoubleSieve.Verified M 0 125000000 x z :=
  hprefix.join ((middle.to_math hM hb ho).join (tail.to_math hM hb ho))

#print axioms joinThree
end KihelGauss.KernelDouble
