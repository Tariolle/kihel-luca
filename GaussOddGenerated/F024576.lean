module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F024576 : Fac.Good primes.modulus stride snapshot 24576 26624 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 24576 128 (by decide +kernel)) (Fac.Good.block 24704 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 24832 128 (by decide +kernel)) (Fac.Good.block 24960 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 25088 128 (by decide +kernel)) (Fac.Good.block 25216 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 25344 128 (by decide +kernel)) (Fac.Good.block 25472 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 25600 128 (by decide +kernel)) (Fac.Good.block 25728 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 25856 128 (by decide +kernel)) (Fac.Good.block 25984 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 26112 128 (by decide +kernel)) (Fac.Good.block 26240 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 26368 128 (by decide +kernel)) (Fac.Good.block 26496 128 (by decide +kernel))))))

end GaussOddGenerated
