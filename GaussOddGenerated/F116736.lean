module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F116736 : Fac.Good primes.modulus stride snapshot 116736 118784 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 116736 128 (by decide +kernel)) (Fac.Good.block 116864 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 116992 128 (by decide +kernel)) (Fac.Good.block 117120 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 117248 128 (by decide +kernel)) (Fac.Good.block 117376 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 117504 128 (by decide +kernel)) (Fac.Good.block 117632 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 117760 128 (by decide +kernel)) (Fac.Good.block 117888 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 118016 128 (by decide +kernel)) (Fac.Good.block 118144 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 118272 128 (by decide +kernel)) (Fac.Good.block 118400 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 118528 128 (by decide +kernel)) (Fac.Good.block 118656 128 (by decide +kernel))))))

end GaussOddGenerated
