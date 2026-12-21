module

/- Certified division-free checking of every odd nontrivial squarefree radical
   of a supplied complete factorization of n. -/
public import GaussDoubleSieve
public import KihelSieveProduct
public import KihelFactorialCache
public import GaussSmallPrime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
namespace KihelGauss.OddSieve
open Finset Nat
open scoped BigOperators Nat
open Kihel.Certificate
open KihelGauss.DoubleSieve (PrimeSet)

def checkedPrime (p : ℕ) : Bool :=
  if p≤1000 then decide p.Prime else decide (p<1000000) && (p.gcd SmallPrime.pa==1)

private lemma checkedPrime_sound {p : ℕ} (h : checkedPrime p=true) : p.Prime := by
  unfold checkedPrime at h
  split at h
  · exact of_decide_eq_true h
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact SmallPrime.smallPrime (by omega) h.1 h.2

def decode : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,t => if t=0 then [] else (t%1048576)::decode k (t/1048576)

def subsets : List ℕ → List (List ℕ)
  | [] => [[]]
  | p::l => subsets l ++ (subsets l).map (p::·)

def oddSupport (l : List ℕ) : List ℕ := (l.dedup.filter (fun p ↦ p%2=1)).reverse

private lemma filter_subsets (l : List ℕ) (f : ℕ → Bool) : l.filter f ∈ subsets l := by
  induction l with
  | nil => simp [subsets]
  | cons p l ih =>
    rw [List.filter_cons,subsets,List.mem_append]
    split <;> simp only [List.mem_map]
    · exact Or.inr ⟨l.filter f,ih,rfl⟩
    · exact Or.inl ih

private lemma factor_support {l : List ℕ} {n r : ℕ} (hn : 0<n) (hr : 0<r)
    (hf : l.prod=n) (hP : ∀ p∈l, p.Prime) (hd : r∣n) (ho : Odd r) :
    (((oddSupport l).filter (fun p ↦ p∣r)).toFinset) = r.primeFactors := by
  ext p
  have hp0 (h : p∈l) : p.Prime := hP p h
  have hperm := Nat.primeFactorsList_unique hf hP
  simp only [List.mem_toFinset,List.mem_filter,oddSupport,List.mem_reverse,List.mem_dedup,
    decide_eq_true_eq,Nat.mem_primeFactors_of_ne_zero hr.ne']
  constructor
  · rintro ⟨⟨hl,_⟩,hp⟩
    exact ⟨hp0 hl,hp⟩
  · rintro ⟨hp,hpr⟩
    have hl := hperm.mem_iff.mpr ((Nat.mem_primeFactorsList_iff_dvd hn.ne' hp).mpr
      (hpr.trans hd))
    have hp2 : p≠2 := by
      intro he
      rw [he] at hpr
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpr)
    have hpo := hp.odd_of_ne_two hp2
    exact ⟨⟨hl,Nat.odd_iff.mp hpo⟩,hpr⟩

private lemma as_base {n r : ℕ} {S : List ℕ} (hr : 0<r) (hS : S.toFinset=r.primeFactors) :
    G n r=baseProduct S n 1 := by
  rw [G_eq,baseProduct]
  congr 1
  ext k
  suffices hh : r.Coprime k ↔ ∀ p∈S, ¬p∣k by
    simp [mem_idx,mem_filter,mem_Ioc,List.all_eq_true,Nat.dvd_iff_mod_eq_zero,and_assoc,hh]
  constructor
  · intro h p hp hd
    have hp' : p∈r.primeFactors := hS ▸ List.mem_toFinset.mpr hp
    exact (Nat.prime_of_mem_primeFactors hp').not_dvd_one
      (h.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp') hd)
  · intro h
    by_contra ht
    obtain ⟨p,hp,hpr,hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp ht
    have hp' : p∈r.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpr,hr.ne'⟩
    exact h p (List.mem_toFinset.mp (hS.symm ▸ hp')) hpk

def testSubset (M : PrimeSet) (fac : ℕ→ℕ) (n : ℕ) (S : List ℕ) (w : ℕ) : Bool :=
  if n=5 ∧ S.prod=5 then true else
    let i := (w-1)%M.count
    let a := (w-1)/M.count
    let p := M.pick i
    let z := productWord p fac n 1 S
    decide (0<w) && decide (i<M.count) && decide (0<a) && decide (a<p) &&
      decide (z.2%p≠0) && (z.1+z.2*(1+a^2))%p==0

private lemma subset_sound {M : PrimeSet} (hM : M.Valid) {fac : ℕ→ℕ} {n r : ℕ}
    {S : List ℕ} (hr : 0<r) (hS : S.toFinset=r.primeFactors) (hnod : S.Nodup)
    (hprod : S.prod=r)
    (hfac : ∀ p, p∣M.modulus → ∀ i≤n, fac i%p=i.factorial%p)
    {w y : ℕ} (h : testSubset M fac n S w=true) (hy : G n r+1=y^2) :
    n=5 ∧ r=5 := by
  unfold testSubset at h
  split at h
  · simpa [hprod] using (show n=5 ∧ S.prod=5 from ‹_›)
  · let i := (w-1)%M.count
    let a := (w-1)/M.count
    let p := M.pick i
    have hh : 0<w ∧ i<M.count ∧ 0<a ∧ a<p ∧
        (productWord p fac n 1 S).2%p≠0 ∧
        ((productWord p fac n 1 S).1+(productWord p fac n 1 S).2*(1+a^2))%p=0 := by
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      tauto
    obtain ⟨hp,hp3,hp2,hpM⟩ := hM.fact i hh.2.1
    letI : Fact p.Prime := ⟨hp⟩
    have hpp (q : ℕ) (hq : q∈S) : q.Prime :=
      Nat.prime_of_mem_primeFactors (hS ▸ List.mem_toFinset.mpr hq)
    have hW := productWord_spec (hfac p hpM) (show (0:ℕ)<1 by decide) hnod hpp
      (fun p _ ↦ Nat.coprime_one_left p)
    have hG := as_base hr hS (n:=n)
    rw [← hG] at hW
    have hal : (a:ZMod p)≠0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff]
      exact fun ha ↦ (not_le_of_gt hh.2.2.2.1) (Nat.le_of_dvd hh.2.2.1 ha)
    have hB : ((productWord p fac n 1 S).2:ZMod p)≠0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
      exact hh.2.2.2.2.1
    have hSQ := congrArg (fun x : ℕ ↦ (x:ZMod p)) hy
    have hZ := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hh.2.2.2.2.2)
    push_cast at hSQ hZ
    rw [← hW] at hZ
    have hEq : (y:ZMod p)^2 + (a:ZMod p)^2=0 := by
      apply (_root_.mul_eq_zero.mp ?_).resolve_left hB
      rw [← hSQ]
      linear_combination hZ
    exfalso
    apply negOne hp hp3 hp2 (x:=(y:ZMod p)/(a:ZMod p))
    rw [div_pow,div_eq_iff (pow_ne_zero 2 hal),neg_one_mul]
    exact eq_neg_of_add_eq_zero_left hEq

def scanSubsets (M : PrimeSet) (fac : ℕ→ℕ) (n : ℕ) : List (List ℕ) → ℕ → Bool
  | [],_ => true
  | S::rest,w =>
    if S=[] then scanSubsets M fac n rest w else
    testSubset M fac n S (w%4294967296) && scanSubsets M fac n rest (w/4294967296)

private theorem subset_checked {M : PrimeSet} {fac : ℕ→ℕ} {n w : ℕ}
    {l : List (List ℕ)} (h : scanSubsets M fac n l w=true) :
    ∀ S∈l, S≠[] → ∃ z, testSubset M fac n S z=true := by
  induction l generalizing w with
  | nil => simp
  | cons S l ih =>
    rw [scanSubsets] at h
    split at h
    · rename_i he
      intro R hR hR'
      rcases List.mem_cons.mp hR with rfl|hm
      · exact False.elim (hR' he)
      · exact ih h R hm hR'
    · simp only [Bool.and_eq_true] at h
      intro R hR hR'
      rcases List.mem_cons.mp hR with rfl|hm
      · exact ⟨w%4294967296,h.1⟩
      · exact ih h.2 R hm hR'

def testRow (M : PrimeSet) (fac : ℕ→ℕ) (n f w : ℕ) : Bool :=
  let l := decode 20 f
  (l.prod==n) && l.all checkedPrime && scanSubsets M fac n (subsets (oddSupport l)) w

theorem row_sound {M : PrimeSet} (hM : M.Valid) {fac : ℕ→ℕ}
    {n f w r y : ℕ} (hn : 0<n) (hr : 1<r) (hf : Squarefree r)
    (hd : r∣n) (ho : Odd r)
    (hfac : ∀ p, p∣M.modulus → ∀ i≤n, fac i%p=i.factorial%p)
    (h : testRow M fac n f w=true) (hy : G n r+1=y^2) :
    n=5 ∧ r=5 := by
  let l:=decode 20 f
  have hh : (l.prod=n ∧ l.all checkedPrime=true) ∧
      scanSubsets M fac n (subsets (oddSupport l)) w=true := by
    simpa only [testRow,Bool.and_eq_true,beq_iff_eq] using h
  have hP (p : ℕ) (hp : p∈l) : p.Prime :=
    checkedPrime_sound (List.all_eq_true.mp hh.1.2 p hp)
  let S:=(oddSupport l).filter (fun p ↦ p∣r)
  have he : S.toFinset=r.primeFactors := factor_support hn (by omega) hh.1.1 hP hd ho
  have hnod : S.Nodup := by
    unfold S oddSupport
    exact (List.nodup_reverse.mpr ((List.nodup_dedup l).filter _)).filter _
  have hx : S.prod=r := by
    rw [← List.map_id S,← List.prod_toFinset id hnod,he]
    exact Nat.prod_primeFactors_of_squarefree hf
  have hs : S≠[] := by
    intro he
    rw [he,List.prod_nil] at hx
    omega
  obtain ⟨z,hz⟩ := subset_checked hh.2 S (filter_subsets (oddSupport l) _) hs
  exact subset_sound hM (by omega) he hnod hx hfac hz hy

def scanRows (M : PrimeSet) (fac : ℕ→ℕ) : ℕ → List (ℕ×ℕ) → Bool
  | _,[] => true
  | n,(f,w)::l => testRow M fac n f w && scanRows M fac (n+1) l

inductive Covered (M : PrimeSet) (fac : ℕ→ℕ) : ℕ → ℕ → Prop
  | chunk (start : ℕ) (rows : List (ℕ×ℕ)) (ok : scanRows M fac start rows=true) :
      Covered M fac start (start+rows.length)
  | join {i j k : ℕ} : Covered M fac i j → Covered M fac j k → Covered M fac i k

private lemma scanRows_sound {M : PrimeSet} {fac : ℕ→ℕ} {l : List (ℕ×ℕ)} {start : ℕ}
    (h : scanRows M fac start l=true) :
    ∀ n, start≤n → n<start+l.length → ∃ f w, testRow M fac n f w=true := by
  induction l generalizing start with
  | nil => intro n hn ht; simp at ht; omega
  | cons a l ih =>
    rcases a with ⟨f,w⟩
    rw [scanRows,Bool.and_eq_true] at h
    intro n hn ht
    rcases Nat.eq_or_lt_of_le hn with rfl|hn
    · exact ⟨f,w,h.1⟩
    · simp only [List.length_cons] at ht
      exact ih h.2 n (by omega) (by omega)

theorem Covered.sound {M : PrimeSet} {fac : ℕ→ℕ} {start stop : ℕ}
    (h : Covered M fac start stop) :
    ∀ n, start≤n → n<stop → ∃ f w, testRow M fac n f w=true := by
  induction h with
  | chunk i l ok => exact scanRows_sound ok
  | @join i j k hl hr il ir =>
    intro n hn hk
    by_cases hj : n<j
    · exact il n hn hj
    · exact ir n (by omega) hk

#print axioms row_sound
#print axioms Covered.sound
end KihelGauss.OddSieve
