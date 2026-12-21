module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F247808 : Fac.Good primes.modulus stride snapshot 247808 249856 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 247808 128 (by decide +kernel)) (Fac.Good.block 247936 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 248064 128 (by decide +kernel)) (Fac.Good.block 248192 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 248320 128 (by decide +kernel)) (Fac.Good.block 248448 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 248576 128 (by decide +kernel)) (Fac.Good.block 248704 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 248832 128 (by decide +kernel)) (Fac.Good.block 248960 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 249088 128 (by decide +kernel)) (Fac.Good.block 249216 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 249344 128 (by decide +kernel)) (Fac.Good.block 249472 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 249600 128 (by decide +kernel)) (Fac.Good.block 249728 128 (by decide +kernel))))))

end GaussOddGenerated
