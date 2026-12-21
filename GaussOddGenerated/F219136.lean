module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F219136 : Fac.Good primes.modulus stride snapshot 219136 221184 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 219136 128 (by decide +kernel)) (Fac.Good.block 219264 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 219392 128 (by decide +kernel)) (Fac.Good.block 219520 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 219648 128 (by decide +kernel)) (Fac.Good.block 219776 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 219904 128 (by decide +kernel)) (Fac.Good.block 220032 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 220160 128 (by decide +kernel)) (Fac.Good.block 220288 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 220416 128 (by decide +kernel)) (Fac.Good.block 220544 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 220672 128 (by decide +kernel)) (Fac.Good.block 220800 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 220928 128 (by decide +kernel)) (Fac.Good.block 221056 128 (by decide +kernel))))))

end GaussOddGenerated
