module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F000000 : Fac.Good primes.modulus stride snapshot 0 2048 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 0 128 (by decide +kernel)) (Fac.Good.block 128 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 256 128 (by decide +kernel)) (Fac.Good.block 384 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 512 128 (by decide +kernel)) (Fac.Good.block 640 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 768 128 (by decide +kernel)) (Fac.Good.block 896 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 1024 128 (by decide +kernel)) (Fac.Good.block 1152 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 1280 128 (by decide +kernel)) (Fac.Good.block 1408 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 1536 128 (by decide +kernel)) (Fac.Good.block 1664 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 1792 128 (by decide +kernel)) (Fac.Good.block 1920 128 (by decide +kernel))))))

end GaussOddGenerated
