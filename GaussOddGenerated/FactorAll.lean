module
public import GaussOddGenerated.F000000
public import GaussOddGenerated.F002048
public import GaussOddGenerated.F004096
public import GaussOddGenerated.F006144
public import GaussOddGenerated.F008192
public import GaussOddGenerated.F010240
public import GaussOddGenerated.F012288
public import GaussOddGenerated.F014336
public import GaussOddGenerated.F016384
public import GaussOddGenerated.F018432
public import GaussOddGenerated.F020480
public import GaussOddGenerated.F022528
public import GaussOddGenerated.F024576
public import GaussOddGenerated.F026624
public import GaussOddGenerated.F028672
public import GaussOddGenerated.F030720
public import GaussOddGenerated.F032768
public import GaussOddGenerated.F034816
public import GaussOddGenerated.F036864
public import GaussOddGenerated.F038912
public import GaussOddGenerated.F040960
public import GaussOddGenerated.F043008
public import GaussOddGenerated.F045056
public import GaussOddGenerated.F047104
public import GaussOddGenerated.F049152
public import GaussOddGenerated.F051200
public import GaussOddGenerated.F053248
public import GaussOddGenerated.F055296
public import GaussOddGenerated.F057344
public import GaussOddGenerated.F059392
public import GaussOddGenerated.F061440
public import GaussOddGenerated.F063488
public import GaussOddGenerated.F065536
public import GaussOddGenerated.F067584
public import GaussOddGenerated.F069632
public import GaussOddGenerated.F071680
public import GaussOddGenerated.F073728
public import GaussOddGenerated.F075776
public import GaussOddGenerated.F077824
public import GaussOddGenerated.F079872
public import GaussOddGenerated.F081920
public import GaussOddGenerated.F083968
public import GaussOddGenerated.F086016

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open Kihel.Certificate
theorem factAll : Fac.Good primes.modulus stride snapshot 0 88064 := (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join F000000 F002048) (Fac.Good.join F004096 (Fac.Good.join F006144 F008192))) (Fac.Good.join (Fac.Good.join F010240 F012288) (Fac.Good.join F014336 (Fac.Good.join F016384 F018432)))) (Fac.Good.join (Fac.Good.join (Fac.Good.join F020480 F022528) (Fac.Good.join F024576 (Fac.Good.join F026624 F028672))) (Fac.Good.join (Fac.Good.join F030720 (Fac.Good.join F032768 F034816)) (Fac.Good.join F036864 (Fac.Good.join F038912 F040960))))) (Fac.Good.join (Fac.Good.join (Fac.Good.join (Fac.Good.join F043008 F045056) (Fac.Good.join F047104 (Fac.Good.join F049152 F051200))) (Fac.Good.join (Fac.Good.join F053248 (Fac.Good.join F055296 F057344)) (Fac.Good.join F059392 (Fac.Good.join F061440 F063488)))) (Fac.Good.join (Fac.Good.join (Fac.Good.join F065536 F067584) (Fac.Good.join F069632 (Fac.Good.join F071680 F073728))) (Fac.Good.join (Fac.Good.join F075776 (Fac.Good.join F077824 F079872)) (Fac.Good.join F081920 (Fac.Good.join F083968 F086016))))))
theorem fac_correct (i : ℕ) (hi : i≤350000) :
    factorialAt i%primes.modulus = i.factorial%primes.modulus := by
  rw [factorialAt,Fac.Good.readAt_spec factAll (by decide +kernel) i (by unfold stride; omega)]
  simp
#print axioms fac_correct

end GaussOddGenerated
