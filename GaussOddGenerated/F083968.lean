module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F083968 : Fac.Good primes.modulus stride snapshot 83968 86016 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 83968 128 (by decide +kernel)) (Fac.Good.block 84096 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 84224 128 (by decide +kernel)) (Fac.Good.block 84352 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 84480 128 (by decide +kernel)) (Fac.Good.block 84608 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 84736 128 (by decide +kernel)) (Fac.Good.block 84864 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 84992 128 (by decide +kernel)) (Fac.Good.block 85120 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 85248 128 (by decide +kernel)) (Fac.Good.block 85376 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 85504 128 (by decide +kernel)) (Fac.Good.block 85632 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 85760 128 (by decide +kernel)) (Fac.Good.block 85888 128 (by decide +kernel))))))

end GaussOddGenerated
