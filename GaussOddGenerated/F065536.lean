module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F065536 : Fac.Good primes.modulus stride snapshot 65536 67584 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 65536 128 (by decide +kernel)) (Fac.Good.block 65664 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 65792 128 (by decide +kernel)) (Fac.Good.block 65920 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 66048 128 (by decide +kernel)) (Fac.Good.block 66176 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 66304 128 (by decide +kernel)) (Fac.Good.block 66432 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 66560 128 (by decide +kernel)) (Fac.Good.block 66688 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 66816 128 (by decide +kernel)) (Fac.Good.block 66944 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 67072 128 (by decide +kernel)) (Fac.Good.block 67200 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 67328 128 (by decide +kernel)) (Fac.Good.block 67456 128 (by decide +kernel))))))

end GaussOddGenerated
