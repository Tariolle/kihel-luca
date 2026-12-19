module
public import KihelFiniteTest
public import KihelCover
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Associated
import KernelSound

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Kihel.Certificate.Finite
open Finset Nat
open Kihel.Reduced

def pa : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
def pb : ℕ := 7910377854945887713932192244257645940913717249159286195921561446525581904854467563415788874095702339773485156620236259580031209493761456869753485773581345177628871428179279550919764542565028165463110296243034741770
private def bd : List ℕ := [2,3,5,11,13,19,29,37,43,53,59,61,67,83,101,107,109,131,139,149,157,163,173,179,181,197,211,227,229,251,269,277,283,293,307,317,331,347,349,373,379,389,397,419,421,443,461,467,491,499,509,523,541,547,557,563,571,587,613,619,643,653,659,661,677,683,691,701,709,733,739,757,773,787,797,811,821,827,829,853,859,877,883,907,941,947,971,997]
private def forbidden : Finset ℕ := bd.toFinset
private theorem pb_eq : pb = ∏ p∈forbidden, p := by decide +kernel
private theorem badPrimes : bd.all (fun p ↦ decide (p.Prime ∧ ¬(p%8=1 ∨ p%8=7))) = true := by
  decide +kernel
private theorem badPrime (p : ℕ) (h : p∈forbidden) : p.Prime ∧ ¬(p%8=1 ∨ p%8=7) :=
  of_decide_eq_true (List.all_eq_true.mp badPrimes p (List.mem_toFinset.mp h))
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

private theorem pb_squarefree : Squarefree pb := by
  have primeOf (p : ℕ) (h : p∈forbidden) : p.Prime := (badPrime p h).1
  rw [pb_eq]
  exact squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq ↦ coprime_iff_isRelPrime.mp ((coprime_primes (primeOf _ hp) (primeOf _ hq)).mpr hpq))
    fun p hp ↦ (primeOf _ hp).prime.squarefree

theorem bad_not_pow {n : ℕ} (hd : 1<n.gcd pb)
    (hn : n ≠ (n.gcd pb)^(Nat.log (n.gcd pb) n)) : ¬IsPrimePow n := by
  intro h
  obtain ⟨p,a,hp,ha,hpa⟩ := (isPrimePow_nat_iff n).mp h
  let d := n.gcd pb
  have hdn : d∣n := Nat.gcd_dvd_left n pb
  have hsq := pb_squarefree.squarefree_of_dvd (Nat.gcd_dvd_right n pb)
  have hdpa : d∣p^a := hpa.symm ▸ hdn
  obtain ⟨k,hka,hk⟩ := (Nat.dvd_prime_pow hp).mp hdpa
  have hk0 : k≠0 := by
    intro he
    have hh : d=1 := by simp [hk,he]
    change 1<d at hd
    omega
  have hk1 := ((Nat.squarefree_pow_iff hp.ne_one hk0).mp (hk ▸ hsq)).2
  have he : n.gcd pb=p := by change d=p; simpa [hk1] using hk
  apply hn
  rw [he,← hpa,Nat.log_pow hp.one_lt]

theorem bad_forbidden {n : ℕ} (hn : 4<n) (ho : Odd n) (hd : 1<n.gcd pb)
    (hx : n ≠ (n.gcd pb)^(Nat.log (n.gcd pb) n))
    {y : ℕ} (hy : R n+1=y^2) : False := by
  let g := n.gcd pb
  let p := g.minFac
  have hp : p.Prime := Nat.minFac_prime (show g≠1 by omega)
  have hpd : p∣g := Nat.minFac_dvd g
  have hpn := hpd.trans (Nat.gcd_dvd_left n pb)
  have hdv : p∣∏ q∈forbidden,q := pb_eq ▸ hpd.trans (Nat.gcd_dvd_right n pb)
  obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdv
  have hqp : q.Prime := (badPrime q hq).1
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hdiv
  exact (badPrime q hq).2 (hpq ▸ admissible (by omega) ho (bad_not_pow hd hx)
    hy (Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩))

private lemma R_prime {p : ℕ} (hp : p.Prime) : R p = (p-1).factorial := by
  unfold R
  rw [indices_eq hp.one_lt, ← Finset.prod_Ico_id_eq_factorial, Nat.sub_add_cancel hp.one_le]
  congr 1
  ext i
  simp only [mem_filter,mem_range,mem_Ico,hp.coprime_iff_not_dvd]
  constructor
  · intro ⟨hi,hp'⟩
    refine ⟨?_,hi⟩
    by_contra! h
    have hz : i=0 := by omega
    exact hp' (hz ▸ dvd_zero p)
  · intro ⟨hi,hl⟩
    exact ⟨hl,fun hd ↦ (Nat.not_le_of_lt hl) (Nat.le_of_dvd hi hd)⟩

def testFast (read : ℕ→ℕ) (n w : ℕ) : Bool :=
  if n=4 ∨ n=5 ∨ (4<n ∧ n%2=0) then true else
  if 4 < n ∧ 1 < n.gcd pb ∧ n ≠ (n.gcd pb)^(Nat.log (n.gcd pb) n) then true else
  if 2 ≤ n ∧ n.gcd pa = 1 then
    let p := BrocardKernel.primeFor (w-1)
    let a := (w-1)/32
    0 < w && 0 < a && a < p && (fac read (n-1)+1+a^2)%p == 0
  else test read n w

theorem testFast_sound {read : ℕ → ℕ} (h : Fac.Good M stride read 0 limit) (h0 : read 0=1%M)
    {n w : ℕ} (hn : 0<n) (hlt : n<1000000) (ht : testFast read n w=true) :
    n=4 ∨ n=5 ∨ ∀ y : ℕ, R n+1 ≠ y^2 := by
  unfold testFast at ht
  split at ht
  · exact test_sound (w:=w) h h0 hn hlt (by unfold test; rwa [if_pos ‹n=4 ∨ n=5 ∨ (4<n ∧ n%2=0)›])
  rename_i hfirst
  split at ht
  · rename_i hbad
    have hodd : Odd n := Nat.not_even_iff_odd.mp <| fun he ↦ hfirst (Or.inr (Or.inr ⟨hbad.1,Nat.even_iff.mp he⟩))
    exact Or.inr (Or.inr (fun y hy ↦ bad_forbidden hbad.1 hodd hbad.2.1 hbad.2.2 hy))
  split at ht
  · rename_i hg
    let p := BrocardKernel.primeFor (w-1)
    let a := (w-1)/32
    obtain ⟨hp,hp3,hd,hp2⟩ := BrocardKernel.facts (w-1)
    have hdiv : p∣M := by unfold p M; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
    have hr : R n %p = (fac read (n-1))%p :=
      (R_prime (smallPrime hg.1 hlt hg.2)) ▸ (fac_spec h h0 hdiv (by omega)).symm
    exact Or.inr (Or.inr (witness p (R n) (fac read (n-1)) a hp hp3 hp2 ht.1.1.2 ht.1.2 hr ht.2))
  · exact test_sound h h0 hn hlt ht

#print axioms testFast_sound
end Kihel.Certificate.Finite
