module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F071680 : Fac.Good primes.modulus stride snapshot 71680 73728 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 71680 128 (by decide +kernel)) (Fac.Good.block 71808 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 71936 128 (by decide +kernel)) (Fac.Good.block 72064 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 72192 128 (by decide +kernel)) (Fac.Good.block 72320 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 72448 128 (by decide +kernel)) (Fac.Good.block 72576 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 72704 128 (by decide +kernel)) (Fac.Good.block 72832 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 72960 128 (by decide +kernel)) (Fac.Good.block 73088 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 73216 128 (by decide +kernel)) (Fac.Good.block 73344 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 73472 128 (by decide +kernel)) (Fac.Good.block 73600 128 (by decide +kernel))))))

end GaussOddGenerated
