module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F212992 : Fac.Good primes.modulus stride snapshot 212992 215040 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 212992 128 (by decide +kernel)) (Fac.Good.block 213120 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 213248 128 (by decide +kernel)) (Fac.Good.block 213376 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 213504 128 (by decide +kernel)) (Fac.Good.block 213632 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 213760 128 (by decide +kernel)) (Fac.Good.block 213888 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 214016 128 (by decide +kernel)) (Fac.Good.block 214144 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 214272 128 (by decide +kernel)) (Fac.Good.block 214400 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 214528 128 (by decide +kernel)) (Fac.Good.block 214656 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 214784 128 (by decide +kernel)) (Fac.Good.block 214912 128 (by decide +kernel))))))

end GaussOddGenerated
