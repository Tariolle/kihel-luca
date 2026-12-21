module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F096256 : Fac.Good primes.modulus stride snapshot 96256 98304 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 96256 128 (by decide +kernel)) (Fac.Good.block 96384 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 96512 128 (by decide +kernel)) (Fac.Good.block 96640 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 96768 128 (by decide +kernel)) (Fac.Good.block 96896 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 97024 128 (by decide +kernel)) (Fac.Good.block 97152 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 97280 128 (by decide +kernel)) (Fac.Good.block 97408 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 97536 128 (by decide +kernel)) (Fac.Good.block 97664 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 97792 128 (by decide +kernel)) (Fac.Good.block 97920 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 98048 128 (by decide +kernel)) (Fac.Good.block 98176 128 (by decide +kernel))))))

end GaussOddGenerated
