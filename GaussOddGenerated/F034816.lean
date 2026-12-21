module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F034816 : Fac.Good primes.modulus stride snapshot 34816 36864 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 34816 128 (by decide +kernel)) (Fac.Good.block 34944 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 35072 128 (by decide +kernel)) (Fac.Good.block 35200 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 35328 128 (by decide +kernel)) (Fac.Good.block 35456 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 35584 128 (by decide +kernel)) (Fac.Good.block 35712 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 35840 128 (by decide +kernel)) (Fac.Good.block 35968 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 36096 128 (by decide +kernel)) (Fac.Good.block 36224 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 36352 128 (by decide +kernel)) (Fac.Good.block 36480 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 36608 128 (by decide +kernel)) (Fac.Good.block 36736 128 (by decide +kernel))))))

end GaussOddGenerated
