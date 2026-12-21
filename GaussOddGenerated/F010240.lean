module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F010240 : Fac.Good primes.modulus stride snapshot 10240 12288 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 10240 128 (by decide +kernel)) (Fac.Good.block 10368 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 10496 128 (by decide +kernel)) (Fac.Good.block 10624 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 10752 128 (by decide +kernel)) (Fac.Good.block 10880 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 11008 128 (by decide +kernel)) (Fac.Good.block 11136 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 11264 128 (by decide +kernel)) (Fac.Good.block 11392 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 11520 128 (by decide +kernel)) (Fac.Good.block 11648 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 11776 128 (by decide +kernel)) (Fac.Good.block 11904 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 12032 128 (by decide +kernel)) (Fac.Good.block 12160 128 (by decide +kernel))))))

end GaussOddGenerated
