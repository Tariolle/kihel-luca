module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F188416 : Fac.Good primes.modulus stride snapshot 188416 190464 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 188416 128 (by decide +kernel)) (Fac.Good.block 188544 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 188672 128 (by decide +kernel)) (Fac.Good.block 188800 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 188928 128 (by decide +kernel)) (Fac.Good.block 189056 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 189184 128 (by decide +kernel)) (Fac.Good.block 189312 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 189440 128 (by decide +kernel)) (Fac.Good.block 189568 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 189696 128 (by decide +kernel)) (Fac.Good.block 189824 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 189952 128 (by decide +kernel)) (Fac.Good.block 190080 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 190208 128 (by decide +kernel)) (Fac.Good.block 190336 128 (by decide +kernel))))))

end GaussOddGenerated
