module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F106496 : Fac.Good primes.modulus stride snapshot 106496 108544 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 106496 128 (by decide +kernel)) (Fac.Good.block 106624 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 106752 128 (by decide +kernel)) (Fac.Good.block 106880 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 107008 128 (by decide +kernel)) (Fac.Good.block 107136 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 107264 128 (by decide +kernel)) (Fac.Good.block 107392 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 107520 128 (by decide +kernel)) (Fac.Good.block 107648 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 107776 128 (by decide +kernel)) (Fac.Good.block 107904 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 108032 128 (by decide +kernel)) (Fac.Good.block 108160 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 108288 128 (by decide +kernel)) (Fac.Good.block 108416 128 (by decide +kernel))))))

end GaussOddGenerated
