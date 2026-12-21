module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F131072 : Fac.Good primes.modulus stride snapshot 131072 133120 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 131072 128 (by decide +kernel)) (Fac.Good.block 131200 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 131328 128 (by decide +kernel)) (Fac.Good.block 131456 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 131584 128 (by decide +kernel)) (Fac.Good.block 131712 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 131840 128 (by decide +kernel)) (Fac.Good.block 131968 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 132096 128 (by decide +kernel)) (Fac.Good.block 132224 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 132352 128 (by decide +kernel)) (Fac.Good.block 132480 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 132608 128 (by decide +kernel)) (Fac.Good.block 132736 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 132864 128 (by decide +kernel)) (Fac.Good.block 132992 128 (by decide +kernel))))))

end GaussOddGenerated
