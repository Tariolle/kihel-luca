module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F129024 : Fac.Good primes.modulus stride snapshot 129024 131072 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 129024 128 (by decide +kernel)) (Fac.Good.block 129152 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 129280 128 (by decide +kernel)) (Fac.Good.block 129408 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 129536 128 (by decide +kernel)) (Fac.Good.block 129664 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 129792 128 (by decide +kernel)) (Fac.Good.block 129920 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 130048 128 (by decide +kernel)) (Fac.Good.block 130176 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 130304 128 (by decide +kernel)) (Fac.Good.block 130432 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 130560 128 (by decide +kernel)) (Fac.Good.block 130688 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 130816 128 (by decide +kernel)) (Fac.Good.block 130944 128 (by decide +kernel))))))

end GaussOddGenerated
