module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F169984 : Fac.Good primes.modulus stride snapshot 169984 172032 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 169984 128 (by decide +kernel)) (Fac.Good.block 170112 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 170240 128 (by decide +kernel)) (Fac.Good.block 170368 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 170496 128 (by decide +kernel)) (Fac.Good.block 170624 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 170752 128 (by decide +kernel)) (Fac.Good.block 170880 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 171008 128 (by decide +kernel)) (Fac.Good.block 171136 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 171264 128 (by decide +kernel)) (Fac.Good.block 171392 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 171520 128 (by decide +kernel)) (Fac.Good.block 171648 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 171776 128 (by decide +kernel)) (Fac.Good.block 171904 128 (by decide +kernel))))))

end GaussOddGenerated
