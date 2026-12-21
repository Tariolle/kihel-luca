module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F047104 : Fac.Good primes.modulus stride snapshot 47104 49152 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 47104 128 (by decide +kernel)) (Fac.Good.block 47232 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 47360 128 (by decide +kernel)) (Fac.Good.block 47488 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 47616 128 (by decide +kernel)) (Fac.Good.block 47744 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 47872 128 (by decide +kernel)) (Fac.Good.block 48000 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 48128 128 (by decide +kernel)) (Fac.Good.block 48256 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 48384 128 (by decide +kernel)) (Fac.Good.block 48512 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 48640 128 (by decide +kernel)) (Fac.Good.block 48768 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 48896 128 (by decide +kernel)) (Fac.Good.block 49024 128 (by decide +kernel))))))

end GaussOddGenerated
