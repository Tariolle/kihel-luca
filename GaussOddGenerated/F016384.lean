module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F016384 : Fac.Good primes.modulus stride snapshot 16384 18432 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 16384 128 (by decide +kernel)) (Fac.Good.block 16512 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 16640 128 (by decide +kernel)) (Fac.Good.block 16768 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 16896 128 (by decide +kernel)) (Fac.Good.block 17024 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 17152 128 (by decide +kernel)) (Fac.Good.block 17280 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 17408 128 (by decide +kernel)) (Fac.Good.block 17536 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 17664 128 (by decide +kernel)) (Fac.Good.block 17792 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 17920 128 (by decide +kernel)) (Fac.Good.block 18048 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 18176 128 (by decide +kernel)) (Fac.Good.block 18304 128 (by decide +kernel))))))

end GaussOddGenerated
