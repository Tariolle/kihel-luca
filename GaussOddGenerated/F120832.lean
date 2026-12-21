module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F120832 : Fac.Good primes.modulus stride snapshot 120832 122880 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 120832 128 (by decide +kernel)) (Fac.Good.block 120960 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 121088 128 (by decide +kernel)) (Fac.Good.block 121216 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 121344 128 (by decide +kernel)) (Fac.Good.block 121472 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 121600 128 (by decide +kernel)) (Fac.Good.block 121728 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 121856 128 (by decide +kernel)) (Fac.Good.block 121984 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 122112 128 (by decide +kernel)) (Fac.Good.block 122240 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 122368 128 (by decide +kernel)) (Fac.Good.block 122496 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 122624 128 (by decide +kernel)) (Fac.Good.block 122752 128 (by decide +kernel))))))

end GaussOddGenerated
