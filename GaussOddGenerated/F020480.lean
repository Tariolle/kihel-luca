module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F020480 : Fac.Good primes.modulus stride snapshot 20480 22528 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 20480 128 (by decide +kernel)) (Fac.Good.block 20608 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 20736 128 (by decide +kernel)) (Fac.Good.block 20864 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 20992 128 (by decide +kernel)) (Fac.Good.block 21120 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 21248 128 (by decide +kernel)) (Fac.Good.block 21376 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 21504 128 (by decide +kernel)) (Fac.Good.block 21632 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 21760 128 (by decide +kernel)) (Fac.Good.block 21888 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 22016 128 (by decide +kernel)) (Fac.Good.block 22144 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 22272 128 (by decide +kernel)) (Fac.Good.block 22400 128 (by decide +kernel))))))

end GaussOddGenerated
