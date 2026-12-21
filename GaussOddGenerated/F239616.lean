module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F239616 : Fac.Good primes.modulus stride snapshot 239616 241664 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 239616 128 (by decide +kernel)) (Fac.Good.block 239744 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 239872 128 (by decide +kernel)) (Fac.Good.block 240000 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 240128 128 (by decide +kernel)) (Fac.Good.block 240256 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 240384 128 (by decide +kernel)) (Fac.Good.block 240512 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 240640 128 (by decide +kernel)) (Fac.Good.block 240768 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 240896 128 (by decide +kernel)) (Fac.Good.block 241024 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 241152 128 (by decide +kernel)) (Fac.Good.block 241280 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 241408 128 (by decide +kernel)) (Fac.Good.block 241536 128 (by decide +kernel))))))

end GaussOddGenerated
