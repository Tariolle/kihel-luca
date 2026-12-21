module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F176128 : Fac.Good primes.modulus stride snapshot 176128 178176 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 176128 128 (by decide +kernel)) (Fac.Good.block 176256 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 176384 128 (by decide +kernel)) (Fac.Good.block 176512 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 176640 128 (by decide +kernel)) (Fac.Good.block 176768 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 176896 128 (by decide +kernel)) (Fac.Good.block 177024 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 177152 128 (by decide +kernel)) (Fac.Good.block 177280 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 177408 128 (by decide +kernel)) (Fac.Good.block 177536 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 177664 128 (by decide +kernel)) (Fac.Good.block 177792 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 177920 128 (by decide +kernel)) (Fac.Good.block 178048 128 (by decide +kernel))))))

end GaussOddGenerated
