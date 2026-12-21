module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F043008 : Fac.Good primes.modulus stride snapshot 43008 45056 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 43008 128 (by decide +kernel)) (Fac.Good.block 43136 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 43264 128 (by decide +kernel)) (Fac.Good.block 43392 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 43520 128 (by decide +kernel)) (Fac.Good.block 43648 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 43776 128 (by decide +kernel)) (Fac.Good.block 43904 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 44032 128 (by decide +kernel)) (Fac.Good.block 44160 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 44288 128 (by decide +kernel)) (Fac.Good.block 44416 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 44544 128 (by decide +kernel)) (Fac.Good.block 44672 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 44800 128 (by decide +kernel)) (Fac.Good.block 44928 128 (by decide +kernel))))))

end GaussOddGenerated
