module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F086016 : Fac.Good primes.modulus stride snapshot 86016 88064 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 86016 128 (by decide +kernel)) (Fac.Good.block 86144 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 86272 128 (by decide +kernel)) (Fac.Good.block 86400 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 86528 128 (by decide +kernel)) (Fac.Good.block 86656 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 86784 128 (by decide +kernel)) (Fac.Good.block 86912 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 87040 128 (by decide +kernel)) (Fac.Good.block 87168 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 87296 128 (by decide +kernel)) (Fac.Good.block 87424 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 87552 128 (by decide +kernel)) (Fac.Good.block 87680 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 87808 128 (by decide +kernel)) (Fac.Good.block 87936 128 (by decide +kernel))))))

end GaussOddGenerated
