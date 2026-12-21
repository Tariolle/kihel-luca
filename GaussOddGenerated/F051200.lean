module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F051200 : Fac.Good primes.modulus stride snapshot 51200 53248 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 51200 128 (by decide +kernel)) (Fac.Good.block 51328 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 51456 128 (by decide +kernel)) (Fac.Good.block 51584 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 51712 128 (by decide +kernel)) (Fac.Good.block 51840 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 51968 128 (by decide +kernel)) (Fac.Good.block 52096 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 52224 128 (by decide +kernel)) (Fac.Good.block 52352 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 52480 128 (by decide +kernel)) (Fac.Good.block 52608 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 52736 128 (by decide +kernel)) (Fac.Good.block 52864 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 52992 128 (by decide +kernel)) (Fac.Good.block 53120 128 (by decide +kernel))))))

end GaussOddGenerated
