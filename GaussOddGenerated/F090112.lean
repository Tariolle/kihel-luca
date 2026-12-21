module
public import GaussOddGenerated.Snapshot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem F090112 : Fac.Good primes.modulus stride snapshot 90112 92160 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 90112 128 (by decide +kernel)) (Fac.Good.block 90240 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 90368 128 (by decide +kernel)) (Fac.Good.block 90496 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 90624 128 (by decide +kernel)) (Fac.Good.block 90752 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 90880 128 (by decide +kernel)) (Fac.Good.block 91008 128 (by decide +kernel))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.block 91136 128 (by decide +kernel)) (Fac.Good.block 91264 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 91392 128 (by decide +kernel)) (Fac.Good.block 91520 128 (by decide +kernel)))) (Fac.Good.join (Fac.Good.join (Fac.Good.block 91648 128 (by decide +kernel)) (Fac.Good.block 91776 128 (by decide +kernel))) (Fac.Good.join (Fac.Good.block 91904 128 (by decide +kernel)) (Fac.Good.block 92032 128 (by decide +kernel))))))

end GaussOddGenerated
