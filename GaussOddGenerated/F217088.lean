module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F217088 : Fac.Good primes.modulus stride snapshot 217088 219136 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 217088 128 (by decide +kernel)) (Fac.Good.block 217216 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 217344 128 (by decide +kernel)) (Fac.Good.block 217472 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 217600 128 (by decide +kernel)) (Fac.Good.block 217728 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 217856 128 (by decide +kernel)) (Fac.Good.block 217984 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 218112 128 (by decide +kernel)) (Fac.Good.block 218240 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 218368 128 (by decide +kernel)) (Fac.Good.block 218496 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 218624 128 (by decide +kernel)) (Fac.Good.block 218752 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 218880 128 (by decide +kernel)) (Fac.Good.block 219008 128 (by decide +kernel))))))

end GaussOddGenerated
