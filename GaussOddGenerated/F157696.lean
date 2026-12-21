module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F157696 : Fac.Good primes.modulus stride snapshot 157696 159744 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 157696 128 (by decide +kernel)) (Fac.Good.block 157824 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 157952 128 (by decide +kernel)) (Fac.Good.block 158080 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 158208 128 (by decide +kernel)) (Fac.Good.block 158336 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 158464 128 (by decide +kernel)) (Fac.Good.block 158592 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 158720 128 (by decide +kernel)) (Fac.Good.block 158848 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 158976 128 (by decide +kernel)) (Fac.Good.block 159104 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 159232 128 (by decide +kernel)) (Fac.Good.block 159360 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 159488 128 (by decide +kernel)) (Fac.Good.block 159616 128 (by decide +kernel))))))

end GaussOddGenerated
