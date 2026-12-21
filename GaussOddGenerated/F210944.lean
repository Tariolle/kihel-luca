module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F210944 : Fac.Good primes.modulus stride snapshot 210944 212992 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 210944 128 (by decide +kernel)) (Fac.Good.block 211072 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 211200 128 (by decide +kernel)) (Fac.Good.block 211328 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 211456 128 (by decide +kernel)) (Fac.Good.block 211584 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 211712 128 (by decide +kernel)) (Fac.Good.block 211840 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 211968 128 (by decide +kernel)) (Fac.Good.block 212096 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 212224 128 (by decide +kernel)) (Fac.Good.block 212352 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 212480 128 (by decide +kernel)) (Fac.Good.block 212608 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 212736 128 (by decide +kernel)) (Fac.Good.block 212864 128 (by decide +kernel))))))

end GaussOddGenerated
