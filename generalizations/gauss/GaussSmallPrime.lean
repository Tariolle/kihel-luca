module

/- Prime test from the public, pinned Kihel--Luca finite proof, isolated so
   the Gauss proof need not import its full computed factorial certificate. -/
public import KihelCover
public import KihelReduced

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace KihelGauss.SmallPrime
open Finset Nat
def pa : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

private def trialPa (i _ : ℕ) : Bool := pa%i==0 || !decide i.Prime
private theorem paCheck : Kihel.Certificate.Cover trialPa 2 1001 :=
  Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 2 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 34 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 66 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 98 32 0 (by decide +kernel)))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 130 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 162 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 194 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 226 32 0 (by decide +kernel))))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 258 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 290 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 322 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 354 32 0 (by decide +kernel)))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 386 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 418 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 450 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 482 32 0 (by decide +kernel)))))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 514 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 546 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 578 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 610 32 0 (by decide +kernel)))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 642 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 674 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 706 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 738 32 0 (by decide +kernel))))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 770 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 802 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 834 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 866 32 0 (by decide +kernel)))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 898 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 930 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 962 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 994 7 0 (by decide +kernel))))))

theorem smallPrime {n : ℕ} (h2 : 2≤n) (hn : n<1000000) (h : n.gcd pa=1) :
    n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h2,?_⟩
  intro m hm hmN hmn
  let p:=m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p∣m := minFac_dvd m
  have p1 := hp.two_le
  have ms : n.sqrt < 1000 := Nat.sqrt_lt.mpr hn
  have ple : p≤1000 := (Nat.le_of_dvd (by omega) pd).trans (hmN.trans ms.le)
  obtain ⟨w, hw⟩ := paCheck.sound p p1 (by omega)
  have hpA : p∣pa := by simpa [trialPa,hp,Nat.dvd_iff_mod_eq_zero] using hw
  exact hp.not_dvd_one (h ▸ Nat.dvd_gcd (pd.trans hmn) hpA)


end KihelGauss.SmallPrime
