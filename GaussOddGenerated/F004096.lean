module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F004096 : Fac.Good primes.modulus stride snapshot 4096 6144 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 4096 128 (by decide +kernel)) (Fac.Good.block 4224 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 4352 128 (by decide +kernel)) (Fac.Good.block 4480 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 4608 128 (by decide +kernel)) (Fac.Good.block 4736 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 4864 128 (by decide +kernel)) (Fac.Good.block 4992 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 5120 128 (by decide +kernel)) (Fac.Good.block 5248 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 5376 128 (by decide +kernel)) (Fac.Good.block 5504 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 5632 128 (by decide +kernel)) (Fac.Good.block 5760 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 5888 128 (by decide +kernel)) (Fac.Good.block 6016 128 (by decide +kernel))))))

end GaussOddGenerated
