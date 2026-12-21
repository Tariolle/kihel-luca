module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F008192 : Fac.Good primes.modulus stride snapshot 8192 10240 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 8192 128 (by decide +kernel)) (Fac.Good.block 8320 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 8448 128 (by decide +kernel)) (Fac.Good.block 8576 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 8704 128 (by decide +kernel)) (Fac.Good.block 8832 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 8960 128 (by decide +kernel)) (Fac.Good.block 9088 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 9216 128 (by decide +kernel)) (Fac.Good.block 9344 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 9472 128 (by decide +kernel)) (Fac.Good.block 9600 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 9728 128 (by decide +kernel)) (Fac.Good.block 9856 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 9984 128 (by decide +kernel)) (Fac.Good.block 10112 128 (by decide +kernel))))))

end GaussOddGenerated
