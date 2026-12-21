module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F172032 : Fac.Good primes.modulus stride snapshot 172032 174080 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 172032 128 (by decide +kernel)) (Fac.Good.block 172160 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 172288 128 (by decide +kernel)) (Fac.Good.block 172416 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 172544 128 (by decide +kernel)) (Fac.Good.block 172672 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 172800 128 (by decide +kernel)) (Fac.Good.block 172928 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 173056 128 (by decide +kernel)) (Fac.Good.block 173184 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 173312 128 (by decide +kernel)) (Fac.Good.block 173440 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 173568 128 (by decide +kernel)) (Fac.Good.block 173696 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 173824 128 (by decide +kernel)) (Fac.Good.block 173952 128 (by decide +kernel))))))

end GaussOddGenerated
