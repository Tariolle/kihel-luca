module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F167936 : Fac.Good primes.modulus stride snapshot 167936 169984 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 167936 128 (by decide +kernel)) (Fac.Good.block 168064 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 168192 128 (by decide +kernel)) (Fac.Good.block 168320 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 168448 128 (by decide +kernel)) (Fac.Good.block 168576 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 168704 128 (by decide +kernel)) (Fac.Good.block 168832 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 168960 128 (by decide +kernel)) (Fac.Good.block 169088 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 169216 128 (by decide +kernel)) (Fac.Good.block 169344 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 169472 128 (by decide +kernel)) (Fac.Good.block 169600 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 169728 128 (by decide +kernel)) (Fac.Good.block 169856 128 (by decide +kernel))))))

end GaussOddGenerated
