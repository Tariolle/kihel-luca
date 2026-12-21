module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F098304 : Fac.Good primes.modulus stride snapshot 98304 100352 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 98304 128 (by decide +kernel)) (Fac.Good.block 98432 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 98560 128 (by decide +kernel)) (Fac.Good.block 98688 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 98816 128 (by decide +kernel)) (Fac.Good.block 98944 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 99072 128 (by decide +kernel)) (Fac.Good.block 99200 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 99328 128 (by decide +kernel)) (Fac.Good.block 99456 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 99584 128 (by decide +kernel)) (Fac.Good.block 99712 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 99840 128 (by decide +kernel)) (Fac.Good.block 99968 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 100096 128 (by decide +kernel)) (Fac.Good.block 100224 128 (by decide +kernel))))))

end GaussOddGenerated
