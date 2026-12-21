module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F145408 : Fac.Good primes.modulus stride snapshot 145408 147456 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 145408 128 (by decide +kernel)) (Fac.Good.block 145536 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 145664 128 (by decide +kernel)) (Fac.Good.block 145792 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 145920 128 (by decide +kernel)) (Fac.Good.block 146048 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 146176 128 (by decide +kernel)) (Fac.Good.block 146304 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 146432 128 (by decide +kernel)) (Fac.Good.block 146560 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 146688 128 (by decide +kernel)) (Fac.Good.block 146816 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 146944 128 (by decide +kernel)) (Fac.Good.block 147072 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 147200 128 (by decide +kernel)) (Fac.Good.block 147328 128 (by decide +kernel))))))

end GaussOddGenerated
