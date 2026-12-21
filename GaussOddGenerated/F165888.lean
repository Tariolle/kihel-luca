module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F165888 : Fac.Good primes.modulus stride snapshot 165888 167936 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 165888 128 (by decide +kernel)) (Fac.Good.block 166016 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 166144 128 (by decide +kernel)) (Fac.Good.block 166272 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 166400 128 (by decide +kernel)) (Fac.Good.block 166528 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 166656 128 (by decide +kernel)) (Fac.Good.block 166784 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 166912 128 (by decide +kernel)) (Fac.Good.block 167040 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 167168 128 (by decide +kernel)) (Fac.Good.block 167296 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 167424 128 (by decide +kernel)) (Fac.Good.block 167552 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 167680 128 (by decide +kernel)) (Fac.Good.block 167808 128 (by decide +kernel))))))

end GaussOddGenerated
