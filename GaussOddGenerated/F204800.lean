module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F204800 : Fac.Good primes.modulus stride snapshot 204800 206848 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 204800 128 (by decide +kernel)) (Fac.Good.block 204928 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 205056 128 (by decide +kernel)) (Fac.Good.block 205184 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 205312 128 (by decide +kernel)) (Fac.Good.block 205440 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 205568 128 (by decide +kernel)) (Fac.Good.block 205696 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 205824 128 (by decide +kernel)) (Fac.Good.block 205952 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 206080 128 (by decide +kernel)) (Fac.Good.block 206208 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 206336 128 (by decide +kernel)) (Fac.Good.block 206464 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 206592 128 (by decide +kernel)) (Fac.Good.block 206720 128 (by decide +kernel))))))

end GaussOddGenerated
