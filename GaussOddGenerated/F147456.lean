module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F147456 : Fac.Good primes.modulus stride snapshot 147456 149504 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 147456 128 (by decide +kernel)) (Fac.Good.block 147584 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 147712 128 (by decide +kernel)) (Fac.Good.block 147840 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 147968 128 (by decide +kernel)) (Fac.Good.block 148096 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 148224 128 (by decide +kernel)) (Fac.Good.block 148352 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 148480 128 (by decide +kernel)) (Fac.Good.block 148608 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 148736 128 (by decide +kernel)) (Fac.Good.block 148864 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 148992 128 (by decide +kernel)) (Fac.Good.block 149120 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 149248 128 (by decide +kernel)) (Fac.Good.block 149376 128 (by decide +kernel))))))

end GaussOddGenerated
