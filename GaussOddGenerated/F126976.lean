module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F126976 : Fac.Good primes.modulus stride snapshot 126976 129024 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 126976 128 (by decide +kernel)) (Fac.Good.block 127104 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 127232 128 (by decide +kernel)) (Fac.Good.block 127360 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 127488 128 (by decide +kernel)) (Fac.Good.block 127616 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 127744 128 (by decide +kernel)) (Fac.Good.block 127872 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 128000 128 (by decide +kernel)) (Fac.Good.block 128128 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 128256 128 (by decide +kernel)) (Fac.Good.block 128384 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 128512 128 (by decide +kernel)) (Fac.Good.block 128640 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 128768 128 (by decide +kernel)) (Fac.Good.block 128896 128 (by decide +kernel))))))

end GaussOddGenerated
