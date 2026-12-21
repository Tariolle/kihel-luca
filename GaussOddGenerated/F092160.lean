module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F092160 : Fac.Good primes.modulus stride snapshot 92160 94208 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 92160 128 (by decide +kernel)) (Fac.Good.block 92288 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 92416 128 (by decide +kernel)) (Fac.Good.block 92544 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 92672 128 (by decide +kernel)) (Fac.Good.block 92800 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 92928 128 (by decide +kernel)) (Fac.Good.block 93056 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 93184 128 (by decide +kernel)) (Fac.Good.block 93312 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 93440 128 (by decide +kernel)) (Fac.Good.block 93568 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 93696 128 (by decide +kernel)) (Fac.Good.block 93824 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 93952 128 (by decide +kernel)) (Fac.Good.block 94080 128 (by decide +kernel))))))

end GaussOddGenerated
