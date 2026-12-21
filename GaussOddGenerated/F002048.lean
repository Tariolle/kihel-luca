module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F002048 : Fac.Good primes.modulus stride snapshot 2048 4096 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 2048 128 (by decide +kernel)) (Fac.Good.block 2176 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 2304 128 (by decide +kernel)) (Fac.Good.block 2432 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 2560 128 (by decide +kernel)) (Fac.Good.block 2688 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 2816 128 (by decide +kernel)) (Fac.Good.block 2944 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 3072 128 (by decide +kernel)) (Fac.Good.block 3200 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 3328 128 (by decide +kernel)) (Fac.Good.block 3456 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 3584 128 (by decide +kernel)) (Fac.Good.block 3712 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 3840 128 (by decide +kernel)) (Fac.Good.block 3968 128 (by decide +kernel))))))

end GaussOddGenerated
