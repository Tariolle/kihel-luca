module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F137216 : Fac.Good primes.modulus stride snapshot 137216 139264 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 137216 128 (by decide +kernel)) (Fac.Good.block 137344 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 137472 128 (by decide +kernel)) (Fac.Good.block 137600 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 137728 128 (by decide +kernel)) (Fac.Good.block 137856 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 137984 128 (by decide +kernel)) (Fac.Good.block 138112 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 138240 128 (by decide +kernel)) (Fac.Good.block 138368 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 138496 128 (by decide +kernel)) (Fac.Good.block 138624 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 138752 128 (by decide +kernel)) (Fac.Good.block 138880 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 139008 128 (by decide +kernel)) (Fac.Good.block 139136 128 (by decide +kernel))))))

end GaussOddGenerated
