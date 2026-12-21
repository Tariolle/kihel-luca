module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F153600 : Fac.Good primes.modulus stride snapshot 153600 155648 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 153600 128 (by decide +kernel)) (Fac.Good.block 153728 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 153856 128 (by decide +kernel)) (Fac.Good.block 153984 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 154112 128 (by decide +kernel)) (Fac.Good.block 154240 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 154368 128 (by decide +kernel)) (Fac.Good.block 154496 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 154624 128 (by decide +kernel)) (Fac.Good.block 154752 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 154880 128 (by decide +kernel)) (Fac.Good.block 155008 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 155136 128 (by decide +kernel)) (Fac.Good.block 155264 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 155392 128 (by decide +kernel)) (Fac.Good.block 155520 128 (by decide +kernel))))))

end GaussOddGenerated
