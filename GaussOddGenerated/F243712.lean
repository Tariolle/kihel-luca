module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F243712 : Fac.Good primes.modulus stride snapshot 243712 245760 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 243712 128 (by decide +kernel)) (Fac.Good.block 243840 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 243968 128 (by decide +kernel)) (Fac.Good.block 244096 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 244224 128 (by decide +kernel)) (Fac.Good.block 244352 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 244480 128 (by decide +kernel)) (Fac.Good.block 244608 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 244736 128 (by decide +kernel)) (Fac.Good.block 244864 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 244992 128 (by decide +kernel)) (Fac.Good.block 245120 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 245248 128 (by decide +kernel)) (Fac.Good.block 245376 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 245504 128 (by decide +kernel)) (Fac.Good.block 245632 128 (by decide +kernel))))))

end GaussOddGenerated
