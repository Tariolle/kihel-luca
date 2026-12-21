module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F006144 : Fac.Good primes.modulus stride snapshot 6144 8192 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 6144 128 (by decide +kernel)) (Fac.Good.block 6272 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 6400 128 (by decide +kernel)) (Fac.Good.block 6528 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 6656 128 (by decide +kernel)) (Fac.Good.block 6784 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 6912 128 (by decide +kernel)) (Fac.Good.block 7040 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 7168 128 (by decide +kernel)) (Fac.Good.block 7296 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 7424 128 (by decide +kernel)) (Fac.Good.block 7552 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 7680 128 (by decide +kernel)) (Fac.Good.block 7808 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 7936 128 (by decide +kernel)) (Fac.Good.block 8064 128 (by decide +kernel))))))

end GaussOddGenerated
