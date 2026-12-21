module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F206848 : Fac.Good primes.modulus stride snapshot 206848 208896 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 206848 128 (by decide +kernel)) (Fac.Good.block 206976 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 207104 128 (by decide +kernel)) (Fac.Good.block 207232 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 207360 128 (by decide +kernel)) (Fac.Good.block 207488 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 207616 128 (by decide +kernel)) (Fac.Good.block 207744 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 207872 128 (by decide +kernel)) (Fac.Good.block 208000 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 208128 128 (by decide +kernel)) (Fac.Good.block 208256 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 208384 128 (by decide +kernel)) (Fac.Good.block 208512 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 208640 128 (by decide +kernel)) (Fac.Good.block 208768 128 (by decide +kernel))))))

end GaussOddGenerated
