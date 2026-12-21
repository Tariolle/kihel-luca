module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F081920 : Fac.Good primes.modulus stride snapshot 81920 83968 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 81920 128 (by decide +kernel)) (Fac.Good.block 82048 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 82176 128 (by decide +kernel)) (Fac.Good.block 82304 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 82432 128 (by decide +kernel)) (Fac.Good.block 82560 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 82688 128 (by decide +kernel)) (Fac.Good.block 82816 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 82944 128 (by decide +kernel)) (Fac.Good.block 83072 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 83200 128 (by decide +kernel)) (Fac.Good.block 83328 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 83456 128 (by decide +kernel)) (Fac.Good.block 83584 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 83712 128 (by decide +kernel)) (Fac.Good.block 83840 128 (by decide +kernel))))))

end GaussOddGenerated
