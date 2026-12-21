module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F202752 : Fac.Good primes.modulus stride snapshot 202752 204800 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 202752 128 (by decide +kernel)) (Fac.Good.block 202880 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 203008 128 (by decide +kernel)) (Fac.Good.block 203136 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 203264 128 (by decide +kernel)) (Fac.Good.block 203392 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 203520 128 (by decide +kernel)) (Fac.Good.block 203648 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 203776 128 (by decide +kernel)) (Fac.Good.block 203904 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 204032 128 (by decide +kernel)) (Fac.Good.block 204160 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 204288 128 (by decide +kernel)) (Fac.Good.block 204416 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 204544 128 (by decide +kernel)) (Fac.Good.block 204672 128 (by decide +kernel))))))

end GaussOddGenerated
