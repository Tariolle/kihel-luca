module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F151552 : Fac.Good primes.modulus stride snapshot 151552 153600 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 151552 128 (by decide +kernel)) (Fac.Good.block 151680 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 151808 128 (by decide +kernel)) (Fac.Good.block 151936 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 152064 128 (by decide +kernel)) (Fac.Good.block 152192 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 152320 128 (by decide +kernel)) (Fac.Good.block 152448 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 152576 128 (by decide +kernel)) (Fac.Good.block 152704 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 152832 128 (by decide +kernel)) (Fac.Good.block 152960 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 153088 128 (by decide +kernel)) (Fac.Good.block 153216 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 153344 128 (by decide +kernel)) (Fac.Good.block 153472 128 (by decide +kernel))))))

end GaussOddGenerated
