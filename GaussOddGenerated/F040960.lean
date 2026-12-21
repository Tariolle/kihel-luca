module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F040960 : Fac.Good primes.modulus stride snapshot 40960 43008 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 40960 128 (by decide +kernel)) (Fac.Good.block 41088 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 41216 128 (by decide +kernel)) (Fac.Good.block 41344 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 41472 128 (by decide +kernel)) (Fac.Good.block 41600 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 41728 128 (by decide +kernel)) (Fac.Good.block 41856 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 41984 128 (by decide +kernel)) (Fac.Good.block 42112 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 42240 128 (by decide +kernel)) (Fac.Good.block 42368 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 42496 128 (by decide +kernel)) (Fac.Good.block 42624 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 42752 128 (by decide +kernel)) (Fac.Good.block 42880 128 (by decide +kernel))))))

end GaussOddGenerated
