module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F215040 : Fac.Good primes.modulus stride snapshot 215040 217088 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 215040 128 (by decide +kernel)) (Fac.Good.block 215168 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 215296 128 (by decide +kernel)) (Fac.Good.block 215424 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 215552 128 (by decide +kernel)) (Fac.Good.block 215680 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 215808 128 (by decide +kernel)) (Fac.Good.block 215936 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 216064 128 (by decide +kernel)) (Fac.Good.block 216192 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 216320 128 (by decide +kernel)) (Fac.Good.block 216448 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 216576 128 (by decide +kernel)) (Fac.Good.block 216704 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 216832 128 (by decide +kernel)) (Fac.Good.block 216960 128 (by decide +kernel))))))

end GaussOddGenerated
