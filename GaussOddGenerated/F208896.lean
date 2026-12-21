module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F208896 : Fac.Good primes.modulus stride snapshot 208896 210944 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 208896 128 (by decide +kernel)) (Fac.Good.block 209024 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 209152 128 (by decide +kernel)) (Fac.Good.block 209280 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 209408 128 (by decide +kernel)) (Fac.Good.block 209536 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 209664 128 (by decide +kernel)) (Fac.Good.block 209792 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 209920 128 (by decide +kernel)) (Fac.Good.block 210048 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 210176 128 (by decide +kernel)) (Fac.Good.block 210304 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 210432 128 (by decide +kernel)) (Fac.Good.block 210560 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 210688 128 (by decide +kernel)) (Fac.Good.block 210816 128 (by decide +kernel))))))

end GaussOddGenerated
