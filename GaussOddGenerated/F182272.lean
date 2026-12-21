module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F182272 : Fac.Good primes.modulus stride snapshot 182272 184320 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 182272 128 (by decide +kernel)) (Fac.Good.block 182400 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 182528 128 (by decide +kernel)) (Fac.Good.block 182656 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 182784 128 (by decide +kernel)) (Fac.Good.block 182912 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 183040 128 (by decide +kernel)) (Fac.Good.block 183168 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 183296 128 (by decide +kernel)) (Fac.Good.block 183424 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 183552 128 (by decide +kernel)) (Fac.Good.block 183680 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 183808 128 (by decide +kernel)) (Fac.Good.block 183936 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 184064 128 (by decide +kernel)) (Fac.Good.block 184192 128 (by decide +kernel))))))

end GaussOddGenerated
