module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F237568 : Fac.Good primes.modulus stride snapshot 237568 239616 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 237568 128 (by decide +kernel)) (Fac.Good.block 237696 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 237824 128 (by decide +kernel)) (Fac.Good.block 237952 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 238080 128 (by decide +kernel)) (Fac.Good.block 238208 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 238336 128 (by decide +kernel)) (Fac.Good.block 238464 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 238592 128 (by decide +kernel)) (Fac.Good.block 238720 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 238848 128 (by decide +kernel)) (Fac.Good.block 238976 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 239104 128 (by decide +kernel)) (Fac.Good.block 239232 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 239360 128 (by decide +kernel)) (Fac.Good.block 239488 128 (by decide +kernel))))))

end GaussOddGenerated
