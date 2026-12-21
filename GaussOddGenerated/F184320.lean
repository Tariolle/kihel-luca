module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F184320 : Fac.Good primes.modulus stride snapshot 184320 186368 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 184320 128 (by decide +kernel)) (Fac.Good.block 184448 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 184576 128 (by decide +kernel)) (Fac.Good.block 184704 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 184832 128 (by decide +kernel)) (Fac.Good.block 184960 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 185088 128 (by decide +kernel)) (Fac.Good.block 185216 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 185344 128 (by decide +kernel)) (Fac.Good.block 185472 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 185600 128 (by decide +kernel)) (Fac.Good.block 185728 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 185856 128 (by decide +kernel)) (Fac.Good.block 185984 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 186112 128 (by decide +kernel)) (Fac.Good.block 186240 128 (by decide +kernel))))))

end GaussOddGenerated
