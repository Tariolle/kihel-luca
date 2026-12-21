module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F112640 : Fac.Good primes.modulus stride snapshot 112640 114688 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 112640 128 (by decide +kernel)) (Fac.Good.block 112768 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 112896 128 (by decide +kernel)) (Fac.Good.block 113024 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 113152 128 (by decide +kernel)) (Fac.Good.block 113280 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 113408 128 (by decide +kernel)) (Fac.Good.block 113536 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 113664 128 (by decide +kernel)) (Fac.Good.block 113792 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 113920 128 (by decide +kernel)) (Fac.Good.block 114048 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 114176 128 (by decide +kernel)) (Fac.Good.block 114304 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 114432 128 (by decide +kernel)) (Fac.Good.block 114560 128 (by decide +kernel))))))

end GaussOddGenerated
