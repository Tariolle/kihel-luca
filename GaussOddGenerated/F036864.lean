module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F036864 : Fac.Good primes.modulus stride snapshot 36864 38912 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 36864 128 (by decide +kernel)) (Fac.Good.block 36992 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 37120 128 (by decide +kernel)) (Fac.Good.block 37248 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 37376 128 (by decide +kernel)) (Fac.Good.block 37504 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 37632 128 (by decide +kernel)) (Fac.Good.block 37760 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 37888 128 (by decide +kernel)) (Fac.Good.block 38016 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 38144 128 (by decide +kernel)) (Fac.Good.block 38272 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 38400 128 (by decide +kernel)) (Fac.Good.block 38528 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 38656 128 (by decide +kernel)) (Fac.Good.block 38784 128 (by decide +kernel))))))

end GaussOddGenerated
