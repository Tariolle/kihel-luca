module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F174080 : Fac.Good primes.modulus stride snapshot 174080 176128 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 174080 128 (by decide +kernel)) (Fac.Good.block 174208 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 174336 128 (by decide +kernel)) (Fac.Good.block 174464 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 174592 128 (by decide +kernel)) (Fac.Good.block 174720 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 174848 128 (by decide +kernel)) (Fac.Good.block 174976 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 175104 128 (by decide +kernel)) (Fac.Good.block 175232 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 175360 128 (by decide +kernel)) (Fac.Good.block 175488 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 175616 128 (by decide +kernel)) (Fac.Good.block 175744 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 175872 128 (by decide +kernel)) (Fac.Good.block 176000 128 (by decide +kernel))))))

end GaussOddGenerated
