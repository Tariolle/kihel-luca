module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F192512 : Fac.Good primes.modulus stride snapshot 192512 194560 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 192512 128 (by decide +kernel)) (Fac.Good.block 192640 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 192768 128 (by decide +kernel)) (Fac.Good.block 192896 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 193024 128 (by decide +kernel)) (Fac.Good.block 193152 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 193280 128 (by decide +kernel)) (Fac.Good.block 193408 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 193536 128 (by decide +kernel)) (Fac.Good.block 193664 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 193792 128 (by decide +kernel)) (Fac.Good.block 193920 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 194048 128 (by decide +kernel)) (Fac.Good.block 194176 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 194304 128 (by decide +kernel)) (Fac.Good.block 194432 128 (by decide +kernel))))))

end GaussOddGenerated
