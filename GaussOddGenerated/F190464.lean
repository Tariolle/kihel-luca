module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F190464 : Fac.Good primes.modulus stride snapshot 190464 192512 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 190464 128 (by decide +kernel)) (Fac.Good.block 190592 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 190720 128 (by decide +kernel)) (Fac.Good.block 190848 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 190976 128 (by decide +kernel)) (Fac.Good.block 191104 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 191232 128 (by decide +kernel)) (Fac.Good.block 191360 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 191488 128 (by decide +kernel)) (Fac.Good.block 191616 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 191744 128 (by decide +kernel)) (Fac.Good.block 191872 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 192000 128 (by decide +kernel)) (Fac.Good.block 192128 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 192256 128 (by decide +kernel)) (Fac.Good.block 192384 128 (by decide +kernel))))))

end GaussOddGenerated
