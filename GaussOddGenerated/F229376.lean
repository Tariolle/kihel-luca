module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F229376 : Fac.Good primes.modulus stride snapshot 229376 231424 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 229376 128 (by decide +kernel)) (Fac.Good.block 229504 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 229632 128 (by decide +kernel)) (Fac.Good.block 229760 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 229888 128 (by decide +kernel)) (Fac.Good.block 230016 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 230144 128 (by decide +kernel)) (Fac.Good.block 230272 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 230400 128 (by decide +kernel)) (Fac.Good.block 230528 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 230656 128 (by decide +kernel)) (Fac.Good.block 230784 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 230912 128 (by decide +kernel)) (Fac.Good.block 231040 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 231168 128 (by decide +kernel)) (Fac.Good.block 231296 128 (by decide +kernel))))))

end GaussOddGenerated
