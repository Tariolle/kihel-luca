module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F196608 : Fac.Good primes.modulus stride snapshot 196608 198656 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 196608 128 (by decide +kernel)) (Fac.Good.block 196736 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 196864 128 (by decide +kernel)) (Fac.Good.block 196992 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 197120 128 (by decide +kernel)) (Fac.Good.block 197248 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 197376 128 (by decide +kernel)) (Fac.Good.block 197504 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 197632 128 (by decide +kernel)) (Fac.Good.block 197760 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 197888 128 (by decide +kernel)) (Fac.Good.block 198016 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 198144 128 (by decide +kernel)) (Fac.Good.block 198272 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 198400 128 (by decide +kernel)) (Fac.Good.block 198528 128 (by decide +kernel))))))

end GaussOddGenerated
