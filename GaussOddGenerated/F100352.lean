module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F100352 : Fac.Good primes.modulus stride snapshot 100352 102400 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 100352 128 (by decide +kernel)) (Fac.Good.block 100480 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 100608 128 (by decide +kernel)) (Fac.Good.block 100736 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 100864 128 (by decide +kernel)) (Fac.Good.block 100992 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 101120 128 (by decide +kernel)) (Fac.Good.block 101248 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 101376 128 (by decide +kernel)) (Fac.Good.block 101504 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 101632 128 (by decide +kernel)) (Fac.Good.block 101760 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 101888 128 (by decide +kernel)) (Fac.Good.block 102016 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 102144 128 (by decide +kernel)) (Fac.Good.block 102272 128 (by decide +kernel))))))

end GaussOddGenerated
