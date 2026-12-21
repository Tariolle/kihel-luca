module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F198656 : Fac.Good primes.modulus stride snapshot 198656 200704 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 198656 128 (by decide +kernel)) (Fac.Good.block 198784 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 198912 128 (by decide +kernel)) (Fac.Good.block 199040 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 199168 128 (by decide +kernel)) (Fac.Good.block 199296 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 199424 128 (by decide +kernel)) (Fac.Good.block 199552 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 199680 128 (by decide +kernel)) (Fac.Good.block 199808 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 199936 128 (by decide +kernel)) (Fac.Good.block 200064 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 200192 128 (by decide +kernel)) (Fac.Good.block 200320 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 200448 128 (by decide +kernel)) (Fac.Good.block 200576 128 (by decide +kernel))))))

end GaussOddGenerated
