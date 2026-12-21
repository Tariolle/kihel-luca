module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F075776 : Fac.Good primes.modulus stride snapshot 75776 77824 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 75776 128 (by decide +kernel)) (Fac.Good.block 75904 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 76032 128 (by decide +kernel)) (Fac.Good.block 76160 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 76288 128 (by decide +kernel)) (Fac.Good.block 76416 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 76544 128 (by decide +kernel)) (Fac.Good.block 76672 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 76800 128 (by decide +kernel)) (Fac.Good.block 76928 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 77056 128 (by decide +kernel)) (Fac.Good.block 77184 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 77312 128 (by decide +kernel)) (Fac.Good.block 77440 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 77568 128 (by decide +kernel)) (Fac.Good.block 77696 128 (by decide +kernel))))))

end GaussOddGenerated
