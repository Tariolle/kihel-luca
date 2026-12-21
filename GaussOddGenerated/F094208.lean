module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F094208 : Fac.Good primes.modulus stride snapshot 94208 96256 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 94208 128 (by decide +kernel)) (Fac.Good.block 94336 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 94464 128 (by decide +kernel)) (Fac.Good.block 94592 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 94720 128 (by decide +kernel)) (Fac.Good.block 94848 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 94976 128 (by decide +kernel)) (Fac.Good.block 95104 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 95232 128 (by decide +kernel)) (Fac.Good.block 95360 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 95488 128 (by decide +kernel)) (Fac.Good.block 95616 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 95744 128 (by decide +kernel)) (Fac.Good.block 95872 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 96000 128 (by decide +kernel)) (Fac.Good.block 96128 128 (by decide +kernel))))))

end GaussOddGenerated
