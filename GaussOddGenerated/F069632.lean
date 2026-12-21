module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F069632 : Fac.Good primes.modulus stride snapshot 69632 71680 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 69632 128 (by decide +kernel)) (Fac.Good.block 69760 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 69888 128 (by decide +kernel)) (Fac.Good.block 70016 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 70144 128 (by decide +kernel)) (Fac.Good.block 70272 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 70400 128 (by decide +kernel)) (Fac.Good.block 70528 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 70656 128 (by decide +kernel)) (Fac.Good.block 70784 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 70912 128 (by decide +kernel)) (Fac.Good.block 71040 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 71168 128 (by decide +kernel)) (Fac.Good.block 71296 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 71424 128 (by decide +kernel)) (Fac.Good.block 71552 128 (by decide +kernel))))))

end GaussOddGenerated
