module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F241664 : Fac.Good primes.modulus stride snapshot 241664 243712 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 241664 128 (by decide +kernel)) (Fac.Good.block 241792 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 241920 128 (by decide +kernel)) (Fac.Good.block 242048 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 242176 128 (by decide +kernel)) (Fac.Good.block 242304 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 242432 128 (by decide +kernel)) (Fac.Good.block 242560 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 242688 128 (by decide +kernel)) (Fac.Good.block 242816 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 242944 128 (by decide +kernel)) (Fac.Good.block 243072 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 243200 128 (by decide +kernel)) (Fac.Good.block 243328 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 243456 128 (by decide +kernel)) (Fac.Good.block 243584 128 (by decide +kernel))))))

end GaussOddGenerated
