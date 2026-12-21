module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F118784 : Fac.Good primes.modulus stride snapshot 118784 120832 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 118784 128 (by decide +kernel)) (Fac.Good.block 118912 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 119040 128 (by decide +kernel)) (Fac.Good.block 119168 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 119296 128 (by decide +kernel)) (Fac.Good.block 119424 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 119552 128 (by decide +kernel)) (Fac.Good.block 119680 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 119808 128 (by decide +kernel)) (Fac.Good.block 119936 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 120064 128 (by decide +kernel)) (Fac.Good.block 120192 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 120320 128 (by decide +kernel)) (Fac.Good.block 120448 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 120576 128 (by decide +kernel)) (Fac.Good.block 120704 128 (by decide +kernel))))))

end GaussOddGenerated
