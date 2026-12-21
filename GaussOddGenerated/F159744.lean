module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F159744 : Fac.Good primes.modulus stride snapshot 159744 161792 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 159744 128 (by decide +kernel)) (Fac.Good.block 159872 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 160000 128 (by decide +kernel)) (Fac.Good.block 160128 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 160256 128 (by decide +kernel)) (Fac.Good.block 160384 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 160512 128 (by decide +kernel)) (Fac.Good.block 160640 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 160768 128 (by decide +kernel)) (Fac.Good.block 160896 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 161024 128 (by decide +kernel)) (Fac.Good.block 161152 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 161280 128 (by decide +kernel)) (Fac.Good.block 161408 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 161536 128 (by decide +kernel)) (Fac.Good.block 161664 128 (by decide +kernel))))))

end GaussOddGenerated
