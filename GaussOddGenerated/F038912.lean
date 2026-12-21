module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F038912 : Fac.Good primes.modulus stride snapshot 38912 40960 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 38912 128 (by decide +kernel)) (Fac.Good.block 39040 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 39168 128 (by decide +kernel)) (Fac.Good.block 39296 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 39424 128 (by decide +kernel)) (Fac.Good.block 39552 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 39680 128 (by decide +kernel)) (Fac.Good.block 39808 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 39936 128 (by decide +kernel)) (Fac.Good.block 40064 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 40192 128 (by decide +kernel)) (Fac.Good.block 40320 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 40448 128 (by decide +kernel)) (Fac.Good.block 40576 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 40704 128 (by decide +kernel)) (Fac.Good.block 40832 128 (by decide +kernel))))))

end GaussOddGenerated
