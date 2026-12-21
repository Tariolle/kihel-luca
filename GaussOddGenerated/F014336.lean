module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F014336 : Fac.Good primes.modulus stride snapshot 14336 16384 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 14336 128 (by decide +kernel)) (Fac.Good.block 14464 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 14592 128 (by decide +kernel)) (Fac.Good.block 14720 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 14848 128 (by decide +kernel)) (Fac.Good.block 14976 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 15104 128 (by decide +kernel)) (Fac.Good.block 15232 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 15360 128 (by decide +kernel)) (Fac.Good.block 15488 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 15616 128 (by decide +kernel)) (Fac.Good.block 15744 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 15872 128 (by decide +kernel)) (Fac.Good.block 16000 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 16128 128 (by decide +kernel)) (Fac.Good.block 16256 128 (by decide +kernel))))))

end GaussOddGenerated
