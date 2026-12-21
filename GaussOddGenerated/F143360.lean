module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F143360 : Fac.Good primes.modulus stride snapshot 143360 145408 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 143360 128 (by decide +kernel)) (Fac.Good.block 143488 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 143616 128 (by decide +kernel)) (Fac.Good.block 143744 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 143872 128 (by decide +kernel)) (Fac.Good.block 144000 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 144128 128 (by decide +kernel)) (Fac.Good.block 144256 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 144384 128 (by decide +kernel)) (Fac.Good.block 144512 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 144640 128 (by decide +kernel)) (Fac.Good.block 144768 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 144896 128 (by decide +kernel)) (Fac.Good.block 145024 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 145152 128 (by decide +kernel)) (Fac.Good.block 145280 128 (by decide +kernel))))))

end GaussOddGenerated
