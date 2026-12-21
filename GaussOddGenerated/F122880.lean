module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F122880 : Fac.Good primes.modulus stride snapshot 122880 124928 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 122880 128 (by decide +kernel)) (Fac.Good.block 123008 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 123136 128 (by decide +kernel)) (Fac.Good.block 123264 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 123392 128 (by decide +kernel)) (Fac.Good.block 123520 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 123648 128 (by decide +kernel)) (Fac.Good.block 123776 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 123904 128 (by decide +kernel)) (Fac.Good.block 124032 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 124160 128 (by decide +kernel)) (Fac.Good.block 124288 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 124416 128 (by decide +kernel)) (Fac.Good.block 124544 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 124672 128 (by decide +kernel)) (Fac.Good.block 124800 128 (by decide +kernel))))))

end GaussOddGenerated
