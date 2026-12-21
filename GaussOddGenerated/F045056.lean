module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F045056 : Fac.Good primes.modulus stride snapshot 45056 47104 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 45056 128 (by decide +kernel)) (Fac.Good.block 45184 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 45312 128 (by decide +kernel)) (Fac.Good.block 45440 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 45568 128 (by decide +kernel)) (Fac.Good.block 45696 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 45824 128 (by decide +kernel)) (Fac.Good.block 45952 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 46080 128 (by decide +kernel)) (Fac.Good.block 46208 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 46336 128 (by decide +kernel)) (Fac.Good.block 46464 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 46592 128 (by decide +kernel)) (Fac.Good.block 46720 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 46848 128 (by decide +kernel)) (Fac.Good.block 46976 128 (by decide +kernel))))))

end GaussOddGenerated
