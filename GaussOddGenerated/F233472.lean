module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F233472 : Fac.Good primes.modulus stride snapshot 233472 235520 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 233472 128 (by decide +kernel)) (Fac.Good.block 233600 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 233728 128 (by decide +kernel)) (Fac.Good.block 233856 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 233984 128 (by decide +kernel)) (Fac.Good.block 234112 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 234240 128 (by decide +kernel)) (Fac.Good.block 234368 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 234496 128 (by decide +kernel)) (Fac.Good.block 234624 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 234752 128 (by decide +kernel)) (Fac.Good.block 234880 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 235008 128 (by decide +kernel)) (Fac.Good.block 235136 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 235264 128 (by decide +kernel)) (Fac.Good.block 235392 128 (by decide +kernel))))))

end GaussOddGenerated
