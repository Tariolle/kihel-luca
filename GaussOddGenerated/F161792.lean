module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F161792 : Fac.Good primes.modulus stride snapshot 161792 163840 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 161792 128 (by decide +kernel)) (Fac.Good.block 161920 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 162048 128 (by decide +kernel)) (Fac.Good.block 162176 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 162304 128 (by decide +kernel)) (Fac.Good.block 162432 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 162560 128 (by decide +kernel)) (Fac.Good.block 162688 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 162816 128 (by decide +kernel)) (Fac.Good.block 162944 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 163072 128 (by decide +kernel)) (Fac.Good.block 163200 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 163328 128 (by decide +kernel)) (Fac.Good.block 163456 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 163584 128 (by decide +kernel)) (Fac.Good.block 163712 128 (by decide +kernel))))))

end GaussOddGenerated
