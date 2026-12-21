module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F012288 : Fac.Good primes.modulus stride snapshot 12288 14336 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 12288 128 (by decide +kernel)) (Fac.Good.block 12416 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 12544 128 (by decide +kernel)) (Fac.Good.block 12672 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 12800 128 (by decide +kernel)) (Fac.Good.block 12928 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 13056 128 (by decide +kernel)) (Fac.Good.block 13184 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 13312 128 (by decide +kernel)) (Fac.Good.block 13440 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 13568 128 (by decide +kernel)) (Fac.Good.block 13696 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 13824 128 (by decide +kernel)) (Fac.Good.block 13952 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 14080 128 (by decide +kernel)) (Fac.Good.block 14208 128 (by decide +kernel))))))

end GaussOddGenerated
