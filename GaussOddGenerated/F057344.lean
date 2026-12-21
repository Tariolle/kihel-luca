module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F057344 : Fac.Good primes.modulus stride snapshot 57344 59392 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 57344 128 (by decide +kernel)) (Fac.Good.block 57472 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 57600 128 (by decide +kernel)) (Fac.Good.block 57728 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 57856 128 (by decide +kernel)) (Fac.Good.block 57984 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 58112 128 (by decide +kernel)) (Fac.Good.block 58240 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 58368 128 (by decide +kernel)) (Fac.Good.block 58496 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 58624 128 (by decide +kernel)) (Fac.Good.block 58752 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 58880 128 (by decide +kernel)) (Fac.Good.block 59008 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 59136 128 (by decide +kernel)) (Fac.Good.block 59264 128 (by decide +kernel))))))

end GaussOddGenerated
