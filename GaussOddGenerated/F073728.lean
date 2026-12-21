module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F073728 : Fac.Good primes.modulus stride snapshot 73728 75776 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 73728 128 (by decide +kernel)) (Fac.Good.block 73856 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 73984 128 (by decide +kernel)) (Fac.Good.block 74112 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 74240 128 (by decide +kernel)) (Fac.Good.block 74368 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 74496 128 (by decide +kernel)) (Fac.Good.block 74624 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 74752 128 (by decide +kernel)) (Fac.Good.block 74880 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 75008 128 (by decide +kernel)) (Fac.Good.block 75136 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 75264 128 (by decide +kernel)) (Fac.Good.block 75392 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 75520 128 (by decide +kernel)) (Fac.Good.block 75648 128 (by decide +kernel))))))

end GaussOddGenerated
