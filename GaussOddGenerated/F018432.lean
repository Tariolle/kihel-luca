module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F018432 : Fac.Good primes.modulus stride snapshot 18432 20480 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 18432 128 (by decide +kernel)) (Fac.Good.block 18560 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 18688 128 (by decide +kernel)) (Fac.Good.block 18816 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 18944 128 (by decide +kernel)) (Fac.Good.block 19072 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 19200 128 (by decide +kernel)) (Fac.Good.block 19328 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 19456 128 (by decide +kernel)) (Fac.Good.block 19584 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 19712 128 (by decide +kernel)) (Fac.Good.block 19840 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 19968 128 (by decide +kernel)) (Fac.Good.block 20096 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 20224 128 (by decide +kernel)) (Fac.Good.block 20352 128 (by decide +kernel))))))

end GaussOddGenerated
