module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F141312 : Fac.Good primes.modulus stride snapshot 141312 143360 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 141312 128 (by decide +kernel)) (Fac.Good.block 141440 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 141568 128 (by decide +kernel)) (Fac.Good.block 141696 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 141824 128 (by decide +kernel)) (Fac.Good.block 141952 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 142080 128 (by decide +kernel)) (Fac.Good.block 142208 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 142336 128 (by decide +kernel)) (Fac.Good.block 142464 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 142592 128 (by decide +kernel)) (Fac.Good.block 142720 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 142848 128 (by decide +kernel)) (Fac.Good.block 142976 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 143104 128 (by decide +kernel)) (Fac.Good.block 143232 128 (by decide +kernel))))))

end GaussOddGenerated
