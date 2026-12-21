module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F221184 : Fac.Good primes.modulus stride snapshot 221184 223232 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 221184 128 (by decide +kernel)) (Fac.Good.block 221312 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 221440 128 (by decide +kernel)) (Fac.Good.block 221568 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 221696 128 (by decide +kernel)) (Fac.Good.block 221824 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 221952 128 (by decide +kernel)) (Fac.Good.block 222080 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 222208 128 (by decide +kernel)) (Fac.Good.block 222336 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 222464 128 (by decide +kernel)) (Fac.Good.block 222592 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 222720 128 (by decide +kernel)) (Fac.Good.block 222848 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 222976 128 (by decide +kernel)) (Fac.Good.block 223104 128 (by decide +kernel))))))

end GaussOddGenerated
