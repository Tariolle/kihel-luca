module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F186368 : Fac.Good primes.modulus stride snapshot 186368 188416 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 186368 128 (by decide +kernel)) (Fac.Good.block 186496 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 186624 128 (by decide +kernel)) (Fac.Good.block 186752 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 186880 128 (by decide +kernel)) (Fac.Good.block 187008 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 187136 128 (by decide +kernel)) (Fac.Good.block 187264 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 187392 128 (by decide +kernel)) (Fac.Good.block 187520 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 187648 128 (by decide +kernel)) (Fac.Good.block 187776 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 187904 128 (by decide +kernel)) (Fac.Good.block 188032 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 188160 128 (by decide +kernel)) (Fac.Good.block 188288 128 (by decide +kernel))))))

end GaussOddGenerated
