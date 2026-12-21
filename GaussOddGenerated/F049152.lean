module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F049152 : Fac.Good primes.modulus stride snapshot 49152 51200 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 49152 128 (by decide +kernel)) (Fac.Good.block 49280 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 49408 128 (by decide +kernel)) (Fac.Good.block 49536 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 49664 128 (by decide +kernel)) (Fac.Good.block 49792 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 49920 128 (by decide +kernel)) (Fac.Good.block 50048 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 50176 128 (by decide +kernel)) (Fac.Good.block 50304 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 50432 128 (by decide +kernel)) (Fac.Good.block 50560 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 50688 128 (by decide +kernel)) (Fac.Good.block 50816 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 50944 128 (by decide +kernel)) (Fac.Good.block 51072 128 (by decide +kernel))))))

end GaussOddGenerated
