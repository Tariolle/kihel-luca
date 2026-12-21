module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F163840 : Fac.Good primes.modulus stride snapshot 163840 165888 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 163840 128 (by decide +kernel)) (Fac.Good.block 163968 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 164096 128 (by decide +kernel)) (Fac.Good.block 164224 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 164352 128 (by decide +kernel)) (Fac.Good.block 164480 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 164608 128 (by decide +kernel)) (Fac.Good.block 164736 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 164864 128 (by decide +kernel)) (Fac.Good.block 164992 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 165120 128 (by decide +kernel)) (Fac.Good.block 165248 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 165376 128 (by decide +kernel)) (Fac.Good.block 165504 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 165632 128 (by decide +kernel)) (Fac.Good.block 165760 128 (by decide +kernel))))))

end GaussOddGenerated
