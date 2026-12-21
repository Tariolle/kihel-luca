module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F235520 : Fac.Good primes.modulus stride snapshot 235520 237568 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 235520 128 (by decide +kernel)) (Fac.Good.block 235648 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 235776 128 (by decide +kernel)) (Fac.Good.block 235904 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 236032 128 (by decide +kernel)) (Fac.Good.block 236160 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 236288 128 (by decide +kernel)) (Fac.Good.block 236416 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 236544 128 (by decide +kernel)) (Fac.Good.block 236672 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 236800 128 (by decide +kernel)) (Fac.Good.block 236928 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 237056 128 (by decide +kernel)) (Fac.Good.block 237184 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 237312 128 (by decide +kernel)) (Fac.Good.block 237440 128 (by decide +kernel))))))

end GaussOddGenerated
