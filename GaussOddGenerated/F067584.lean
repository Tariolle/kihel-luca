module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F067584 : Fac.Good primes.modulus stride snapshot 67584 69632 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 67584 128 (by decide +kernel)) (Fac.Good.block 67712 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 67840 128 (by decide +kernel)) (Fac.Good.block 67968 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 68096 128 (by decide +kernel)) (Fac.Good.block 68224 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 68352 128 (by decide +kernel)) (Fac.Good.block 68480 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 68608 128 (by decide +kernel)) (Fac.Good.block 68736 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 68864 128 (by decide +kernel)) (Fac.Good.block 68992 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 69120 128 (by decide +kernel)) (Fac.Good.block 69248 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 69376 128 (by decide +kernel)) (Fac.Good.block 69504 128 (by decide +kernel))))))

end GaussOddGenerated
