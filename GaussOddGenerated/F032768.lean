module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F032768 : Fac.Good primes.modulus stride snapshot 32768 34816 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 32768 128 (by decide +kernel)) (Fac.Good.block 32896 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 33024 128 (by decide +kernel)) (Fac.Good.block 33152 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 33280 128 (by decide +kernel)) (Fac.Good.block 33408 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 33536 128 (by decide +kernel)) (Fac.Good.block 33664 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 33792 128 (by decide +kernel)) (Fac.Good.block 33920 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 34048 128 (by decide +kernel)) (Fac.Good.block 34176 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 34304 128 (by decide +kernel)) (Fac.Good.block 34432 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 34560 128 (by decide +kernel)) (Fac.Good.block 34688 128 (by decide +kernel))))))

end GaussOddGenerated
