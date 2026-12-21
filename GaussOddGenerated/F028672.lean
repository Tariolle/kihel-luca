module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F028672 : Fac.Good primes.modulus stride snapshot 28672 30720 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 28672 128 (by decide +kernel)) (Fac.Good.block 28800 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 28928 128 (by decide +kernel)) (Fac.Good.block 29056 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 29184 128 (by decide +kernel)) (Fac.Good.block 29312 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 29440 128 (by decide +kernel)) (Fac.Good.block 29568 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 29696 128 (by decide +kernel)) (Fac.Good.block 29824 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 29952 128 (by decide +kernel)) (Fac.Good.block 30080 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 30208 128 (by decide +kernel)) (Fac.Good.block 30336 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 30464 128 (by decide +kernel)) (Fac.Good.block 30592 128 (by decide +kernel))))))

end GaussOddGenerated
