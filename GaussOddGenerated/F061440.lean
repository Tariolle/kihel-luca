module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F061440 : Fac.Good primes.modulus stride snapshot 61440 63488 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 61440 128 (by decide +kernel)) (Fac.Good.block 61568 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 61696 128 (by decide +kernel)) (Fac.Good.block 61824 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 61952 128 (by decide +kernel)) (Fac.Good.block 62080 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 62208 128 (by decide +kernel)) (Fac.Good.block 62336 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 62464 128 (by decide +kernel)) (Fac.Good.block 62592 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 62720 128 (by decide +kernel)) (Fac.Good.block 62848 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 62976 128 (by decide +kernel)) (Fac.Good.block 63104 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 63232 128 (by decide +kernel)) (Fac.Good.block 63360 128 (by decide +kernel))))))

end GaussOddGenerated
