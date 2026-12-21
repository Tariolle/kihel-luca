module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F079872 : Fac.Good primes.modulus stride snapshot 79872 81920 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 79872 128 (by decide +kernel)) (Fac.Good.block 80000 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 80128 128 (by decide +kernel)) (Fac.Good.block 80256 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 80384 128 (by decide +kernel)) (Fac.Good.block 80512 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 80640 128 (by decide +kernel)) (Fac.Good.block 80768 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 80896 128 (by decide +kernel)) (Fac.Good.block 81024 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 81152 128 (by decide +kernel)) (Fac.Good.block 81280 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 81408 128 (by decide +kernel)) (Fac.Good.block 81536 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 81664 128 (by decide +kernel)) (Fac.Good.block 81792 128 (by decide +kernel))))))

end GaussOddGenerated
