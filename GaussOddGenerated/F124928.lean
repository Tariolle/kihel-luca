module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F124928 : Fac.Good primes.modulus stride snapshot 124928 126976 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 124928 128 (by decide +kernel)) (Fac.Good.block 125056 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 125184 128 (by decide +kernel)) (Fac.Good.block 125312 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 125440 128 (by decide +kernel)) (Fac.Good.block 125568 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 125696 128 (by decide +kernel)) (Fac.Good.block 125824 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 125952 128 (by decide +kernel)) (Fac.Good.block 126080 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 126208 128 (by decide +kernel)) (Fac.Good.block 126336 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 126464 128 (by decide +kernel)) (Fac.Good.block 126592 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 126720 128 (by decide +kernel)) (Fac.Good.block 126848 128 (by decide +kernel))))))

end GaussOddGenerated
