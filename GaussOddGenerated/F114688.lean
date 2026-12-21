module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F114688 : Fac.Good primes.modulus stride snapshot 114688 116736 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 114688 128 (by decide +kernel)) (Fac.Good.block 114816 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 114944 128 (by decide +kernel)) (Fac.Good.block 115072 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 115200 128 (by decide +kernel)) (Fac.Good.block 115328 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 115456 128 (by decide +kernel)) (Fac.Good.block 115584 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 115712 128 (by decide +kernel)) (Fac.Good.block 115840 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 115968 128 (by decide +kernel)) (Fac.Good.block 116096 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 116224 128 (by decide +kernel)) (Fac.Good.block 116352 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 116480 128 (by decide +kernel)) (Fac.Good.block 116608 128 (by decide +kernel))))))

end GaussOddGenerated
