module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F026624 : Fac.Good primes.modulus stride snapshot 26624 28672 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 26624 128 (by decide +kernel)) (Fac.Good.block 26752 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 26880 128 (by decide +kernel)) (Fac.Good.block 27008 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 27136 128 (by decide +kernel)) (Fac.Good.block 27264 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 27392 128 (by decide +kernel)) (Fac.Good.block 27520 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 27648 128 (by decide +kernel)) (Fac.Good.block 27776 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 27904 128 (by decide +kernel)) (Fac.Good.block 28032 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 28160 128 (by decide +kernel)) (Fac.Good.block 28288 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 28416 128 (by decide +kernel)) (Fac.Good.block 28544 128 (by decide +kernel))))))

end GaussOddGenerated
