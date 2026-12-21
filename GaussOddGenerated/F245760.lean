module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F245760 : Fac.Good primes.modulus stride snapshot 245760 247808 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 245760 128 (by decide +kernel)) (Fac.Good.block 245888 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 246016 128 (by decide +kernel)) (Fac.Good.block 246144 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 246272 128 (by decide +kernel)) (Fac.Good.block 246400 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 246528 128 (by decide +kernel)) (Fac.Good.block 246656 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 246784 128 (by decide +kernel)) (Fac.Good.block 246912 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 247040 128 (by decide +kernel)) (Fac.Good.block 247168 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 247296 128 (by decide +kernel)) (Fac.Good.block 247424 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 247552 128 (by decide +kernel)) (Fac.Good.block 247680 128 (by decide +kernel))))))

end GaussOddGenerated
