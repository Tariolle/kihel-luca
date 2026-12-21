module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F077824 : Fac.Good primes.modulus stride snapshot 77824 79872 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 77824 128 (by decide +kernel)) (Fac.Good.block 77952 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 78080 128 (by decide +kernel)) (Fac.Good.block 78208 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 78336 128 (by decide +kernel)) (Fac.Good.block 78464 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 78592 128 (by decide +kernel)) (Fac.Good.block 78720 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 78848 128 (by decide +kernel)) (Fac.Good.block 78976 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 79104 128 (by decide +kernel)) (Fac.Good.block 79232 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 79360 128 (by decide +kernel)) (Fac.Good.block 79488 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 79616 128 (by decide +kernel)) (Fac.Good.block 79744 128 (by decide +kernel))))))

end GaussOddGenerated
