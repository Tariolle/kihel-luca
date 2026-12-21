module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F200704 : Fac.Good primes.modulus stride snapshot 200704 202752 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 200704 128 (by decide +kernel)) (Fac.Good.block 200832 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 200960 128 (by decide +kernel)) (Fac.Good.block 201088 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 201216 128 (by decide +kernel)) (Fac.Good.block 201344 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 201472 128 (by decide +kernel)) (Fac.Good.block 201600 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 201728 128 (by decide +kernel)) (Fac.Good.block 201856 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 201984 128 (by decide +kernel)) (Fac.Good.block 202112 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 202240 128 (by decide +kernel)) (Fac.Good.block 202368 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 202496 128 (by decide +kernel)) (Fac.Good.block 202624 128 (by decide +kernel))))))

end GaussOddGenerated
