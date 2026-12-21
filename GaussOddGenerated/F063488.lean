module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F063488 : Fac.Good primes.modulus stride snapshot 63488 65536 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 63488 128 (by decide +kernel)) (Fac.Good.block 63616 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 63744 128 (by decide +kernel)) (Fac.Good.block 63872 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 64000 128 (by decide +kernel)) (Fac.Good.block 64128 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 64256 128 (by decide +kernel)) (Fac.Good.block 64384 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 64512 128 (by decide +kernel)) (Fac.Good.block 64640 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 64768 128 (by decide +kernel)) (Fac.Good.block 64896 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 65024 128 (by decide +kernel)) (Fac.Good.block 65152 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 65280 128 (by decide +kernel)) (Fac.Good.block 65408 128 (by decide +kernel))))))

end GaussOddGenerated
