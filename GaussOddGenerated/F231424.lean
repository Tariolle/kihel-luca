module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F231424 : Fac.Good primes.modulus stride snapshot 231424 233472 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 231424 128 (by decide +kernel)) (Fac.Good.block 231552 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 231680 128 (by decide +kernel)) (Fac.Good.block 231808 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 231936 128 (by decide +kernel)) (Fac.Good.block 232064 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 232192 128 (by decide +kernel)) (Fac.Good.block 232320 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 232448 128 (by decide +kernel)) (Fac.Good.block 232576 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 232704 128 (by decide +kernel)) (Fac.Good.block 232832 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 232960 128 (by decide +kernel)) (Fac.Good.block 233088 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 233216 128 (by decide +kernel)) (Fac.Good.block 233344 128 (by decide +kernel))))))

end GaussOddGenerated
