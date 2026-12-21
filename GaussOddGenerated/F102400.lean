module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F102400 : Fac.Good primes.modulus stride snapshot 102400 104448 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 102400 128 (by decide +kernel)) (Fac.Good.block 102528 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 102656 128 (by decide +kernel)) (Fac.Good.block 102784 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 102912 128 (by decide +kernel)) (Fac.Good.block 103040 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 103168 128 (by decide +kernel)) (Fac.Good.block 103296 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 103424 128 (by decide +kernel)) (Fac.Good.block 103552 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 103680 128 (by decide +kernel)) (Fac.Good.block 103808 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 103936 128 (by decide +kernel)) (Fac.Good.block 104064 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 104192 128 (by decide +kernel)) (Fac.Good.block 104320 128 (by decide +kernel))))))

end GaussOddGenerated
