module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F059392 : Fac.Good primes.modulus stride snapshot 59392 61440 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 59392 128 (by decide +kernel)) (Fac.Good.block 59520 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 59648 128 (by decide +kernel)) (Fac.Good.block 59776 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 59904 128 (by decide +kernel)) (Fac.Good.block 60032 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 60160 128 (by decide +kernel)) (Fac.Good.block 60288 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 60416 128 (by decide +kernel)) (Fac.Good.block 60544 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 60672 128 (by decide +kernel)) (Fac.Good.block 60800 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 60928 128 (by decide +kernel)) (Fac.Good.block 61056 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 61184 128 (by decide +kernel)) (Fac.Good.block 61312 128 (by decide +kernel))))))

end GaussOddGenerated
