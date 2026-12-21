module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F053248 : Fac.Good primes.modulus stride snapshot 53248 55296 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 53248 128 (by decide +kernel)) (Fac.Good.block 53376 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 53504 128 (by decide +kernel)) (Fac.Good.block 53632 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 53760 128 (by decide +kernel)) (Fac.Good.block 53888 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 54016 128 (by decide +kernel)) (Fac.Good.block 54144 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 54272 128 (by decide +kernel)) (Fac.Good.block 54400 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 54528 128 (by decide +kernel)) (Fac.Good.block 54656 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 54784 128 (by decide +kernel)) (Fac.Good.block 54912 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 55040 128 (by decide +kernel)) (Fac.Good.block 55168 128 (by decide +kernel))))))

end GaussOddGenerated
