module
public import GaussOddGenerated.E000001
public import GaussOddGenerated.E008193
public import GaussOddGenerated.E016385
public import GaussOddGenerated.E024577
public import GaussOddGenerated.E032769
public import GaussOddGenerated.E040961
public import GaussOddGenerated.E049153
public import GaussOddGenerated.E057345
public import GaussOddGenerated.E065537
public import GaussOddGenerated.E073729
public import GaussOddGenerated.E081921
public import GaussOddGenerated.E090113
public import GaussOddGenerated.E098305
public import GaussOddGenerated.E106497
public import GaussOddGenerated.E114689
public import GaussOddGenerated.E122881
public import GaussOddGenerated.E131073
public import GaussOddGenerated.E139265
public import GaussOddGenerated.E147457
public import GaussOddGenerated.E155649
public import GaussOddGenerated.E163841
public import GaussOddGenerated.E172033
public import GaussOddGenerated.E180225
public import GaussOddGenerated.E188417
public import GaussOddGenerated.E196609
public import GaussOddGenerated.E204801
public import GaussOddGenerated.E212993
public import GaussOddGenerated.E221185
public import GaussOddGenerated.E229377
public import GaussOddGenerated.E237569
public import GaussOddGenerated.E245761
public import GaussOddGenerated.E253953
public import GaussOddGenerated.E262145
public import GaussOddGenerated.E270337
public import GaussOddGenerated.E278529
public import GaussOddGenerated.E286721
public import GaussOddGenerated.E294913
public import GaussOddGenerated.E303105
public import GaussOddGenerated.E311297
public import GaussOddGenerated.E319489
public import GaussOddGenerated.E327681

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddGenerated

open KihelGauss.ThreeSieve
theorem earlyThree : Verified primes 1 333334 2 189536980576994656640461290379270743508750188034012166807683738918198293083541060076917112803202141225877250838188693228282307361362298401074430757819594118 := (Verified.join (Verified.join (Verified.join (Verified.join (Verified.join E000001 E008193) (Verified.join E016385 (Verified.join E024577 E032769))) (Verified.join (Verified.join E040961 E049153) (Verified.join E057345 (Verified.join E065537 E073729)))) (Verified.join (Verified.join (Verified.join E081921 E090113) (Verified.join E098305 (Verified.join E106497 E114689))) (Verified.join (Verified.join E122881 E131073) (Verified.join E139265 (Verified.join E147457 E155649))))) (Verified.join (Verified.join (Verified.join (Verified.join E163841 E172033) (Verified.join E180225 (Verified.join E188417 E196609))) (Verified.join (Verified.join E204801 E212993) (Verified.join E221185 (Verified.join E229377 E237569)))) (Verified.join (Verified.join (Verified.join E245761 E253953) (Verified.join E262145 (Verified.join E270337 E278529))) (Verified.join (Verified.join E286721 (Verified.join E294913 E303105)) (Verified.join E311297 (Verified.join E319489 E327681))))))
theorem startEarly : 2=prod3 1%primes.modulus := by decide +kernel
#print axioms earlyThree
#print axioms startEarly

end GaussOddGenerated
