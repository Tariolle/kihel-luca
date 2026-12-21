module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F022528 : Fac.Good primes.modulus stride snapshot 22528 24576 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 22528 128 (by decide +kernel)) (Fac.Good.block 22656 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 22784 128 (by decide +kernel)) (Fac.Good.block 22912 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 23040 128 (by decide +kernel)) (Fac.Good.block 23168 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 23296 128 (by decide +kernel)) (Fac.Good.block 23424 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 23552 128 (by decide +kernel)) (Fac.Good.block 23680 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 23808 128 (by decide +kernel)) (Fac.Good.block 23936 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 24064 128 (by decide +kernel)) (Fac.Good.block 24192 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 24320 128 (by decide +kernel)) (Fac.Good.block 24448 128 (by decide +kernel))))))

end GaussOddGenerated
