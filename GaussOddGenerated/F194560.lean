module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F194560 : Fac.Good primes.modulus stride snapshot 194560 196608 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 194560 128 (by decide +kernel)) (Fac.Good.block 194688 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 194816 128 (by decide +kernel)) (Fac.Good.block 194944 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 195072 128 (by decide +kernel)) (Fac.Good.block 195200 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 195328 128 (by decide +kernel)) (Fac.Good.block 195456 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 195584 128 (by decide +kernel)) (Fac.Good.block 195712 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 195840 128 (by decide +kernel)) (Fac.Good.block 195968 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 196096 128 (by decide +kernel)) (Fac.Good.block 196224 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 196352 128 (by decide +kernel)) (Fac.Good.block 196480 128 (by decide +kernel))))))

end GaussOddGenerated
