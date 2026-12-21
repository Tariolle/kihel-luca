module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F180224 : Fac.Good primes.modulus stride snapshot 180224 182272 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 180224 128 (by decide +kernel)) (Fac.Good.block 180352 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 180480 128 (by decide +kernel)) (Fac.Good.block 180608 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 180736 128 (by decide +kernel)) (Fac.Good.block 180864 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 180992 128 (by decide +kernel)) (Fac.Good.block 181120 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 181248 128 (by decide +kernel)) (Fac.Good.block 181376 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 181504 128 (by decide +kernel)) (Fac.Good.block 181632 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 181760 128 (by decide +kernel)) (Fac.Good.block 181888 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 182016 128 (by decide +kernel)) (Fac.Good.block 182144 128 (by decide +kernel))))))

end GaussOddGenerated
