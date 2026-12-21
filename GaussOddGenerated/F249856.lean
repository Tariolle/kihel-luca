module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F249856 : Fac.Good primes.modulus stride snapshot 249856 250000 := (Fac.Good.join (Fac.Good.block 249856 128 (by decide +kernel)) (Fac.Good.block 249984 16 (by decide +kernel)))

end GaussOddGenerated
