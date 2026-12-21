module

/- A justified gate: remove radical 3 to its dedicated recurrence, and
   avoid modular witnesses where elementary reduction already excludes a square. -/
public import GaussOddFast
import GaussOddTight
import all GaussOddSieve
import all GaussOddFast
import Mathlib.NumberTheory.Wilson

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
namespace KihelGauss.OddSieve
open Finset Nat
open scoped BigOperators Nat
open KihelGauss.DoubleSieve (PrimeSet)

def residue8 (p : ℕ) : Bool := p%8==1 || p%8==7

def keepBasic (n : ℕ) (S : List ℕ) : Bool :=
  if S=[3] then false else
  if S.length≤1 ∧ n%2=1 then true else S.all residue8

private lemma prime_even_admissible {n p y : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p∣n)
    (he : Even n) (hy : G n p+1=y^2) : p%8=1 ∨ p%8=7 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 : p≠2 := by intro q; exact (by decide : ¬Odd (2:ℕ)) (q ▸ ho)
  have hs : idx p p = Ico 1 ((p-1)+1) := by
    ext k
    simp only [mem_idx,mem_Ico,hp.coprime_iff_not_dvd]
    constructor
    · rintro ⟨h0,h1,h2⟩
      have hh : k≠p := fun h ↦ h2 (h ▸ dvd_rfl)
      omega
    · rintro ⟨h0,h1⟩
      exact ⟨by omega,by omega,fun hd ↦ by
        have hpp := Nat.le_of_dvd (show 0<k by omega) hd
        omega⟩
  have hR : (Kihel.Reduced.R p : ZMod p) = -1 := by
    rw [← G_diag,G_eq,hs,Finset.prod_Ico_id_eq_factorial,ZMod.wilsons_lemma]
  obtain ⟨m,hm⟩ := hd
  have hmE : Even m := ((Nat.even_mul.mp (hm ▸ he))).resolve_left
    (Nat.not_even_iff_odd.mpr ho)
  have hg : (G n p : ZMod p)=1 := by
    rw [hm,mul_comm p m,cast_blocks m p hp.pos,hR,neg_one_pow_eq_pow_mod_two,
      Nat.even_iff.mp hmE,pow_zero]
  have hw := congrArg (fun x : ℕ ↦ (x:ZMod p)) hy
  push_cast at hw
  rw [hg,one_add_one_eq_two] at hw
  exact (ZMod.exists_sq_eq_two_iff hp2).mp ⟨y,by simpa [pow_two] using hw⟩

private lemma prime_of_squarefree_primePow {r : ℕ} (hf : Squarefree r)
    (hp : IsPrimePow r) : r.Prime := by
  obtain ⟨p,a,hp,ha,hpa⟩ := (isPrimePow_nat_iff r).mp hp
  have h1 := (Nat.squarefree_pow_iff hp.ne_one ha.ne').mp (hpa ▸ hf)
  rw [h1.2,pow_one] at hpa
  exact hpa ▸ hp

private lemma keepBasic_sound {n r y : ℕ} {S : List ℕ}
    (hr : 1<r) (hf : Squarefree r) (hd : r∣n) (ho : Odd r) (hn3 : r≠3)
    (hS : S.toFinset=r.primeFactors) (hnod : S.Nodup) (hprod : S.prod=r)
    (hy : G n r+1=y^2) : keepBasic n S=true := by
  have hne : S≠[3] := by
    rintro rfl
    simp at hprod
    exact hn3 hprod.symm
  unfold keepBasic
  rw [if_neg hne]
  split
  · rfl
  · rename_i hnot
    apply List.all_eq_true.mpr
    intro p hp
    have hpf : p∈r.primeFactors := hS ▸ List.mem_toFinset.mpr hp
    have hres : p%8=1 ∨ p%8=7 := by
      by_cases hpow : IsPrimePow r
      · have hpr := prime_of_squarefree_primePow hf hpow
        have hlen : S.length=1 := by
          rw [← List.toFinset_card_of_nodup hnod,hS,hpr.primeFactors,Finset.card_singleton]
        have hnE : Even n := Nat.even_iff.mpr (by omega)
        have hpp : p=r := by simpa [hpr.primeFactors] using hpf
        subst p
        exact prime_even_admissible hpr ho hd hnE hy
      · exact odd_admissible (by
          by_contra! h
          have hh := Nat.odd_iff.mp ho
          omega) ho hd hpow hy p hpf
    simpa [residue8] using hres

def timeKeep (n : ℕ) (S : List ℕ) : Bool :=
  decide (n<80000) || (S==[5] && decide (n<150000)) ||
    (decide (1<S.length) && decide (n<350000))

def keep (n : ℕ) (S : List ℕ) : Bool := keepBasic n S && timeKeep n S

private lemma keep_sound {n r y : ℕ} {S : List ℕ}
    (hr : 1<r) (hf : Squarefree r) (hd : r∣n) (ho : Odd r) (hn3 : r≠3)
    (hS : S.toFinset=r.primeFactors) (hnod : S.Nodup) (hprod : S.prod=r)
    (hy : G n r+1=y^2) : keep n S=true := by
  rw [keep,Bool.and_eq_true]
  refine ⟨keepBasic_sound hr hf hd ho hn3 hS hnod hprod hy,?_⟩
  rcases odd_tight_bound hr hf hd ho hn3 hy with hn|⟨h5,hn5⟩|⟨hp,hn350⟩
  · simp [timeKeep,hn]
  · have hpr : r.Prime := by rw [h5]; decide +kernel
    have hc : S.length=1 := by
      rw [← List.toFinset_card_of_nodup hnod,hS,hpr.primeFactors,Finset.card_singleton]
    obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp hc
    have hq : q=5 := by simpa [h5] using hprod
    simp [timeKeep,hq,hn5]
  · have hc : 1<S.length := by
      cases S with
      | nil => simp at hprod; omega
      | cons q l =>
        cases l with
        | nil =>
          have hq : q=r := by simpa using hprod
          have hm : q∈r.primeFactors := hS ▸ (by simp)
          exact False.elim (hp (hq ▸ Nat.prime_of_mem_primeFactors hm))
        | cons a t => simp
    simp [timeKeep,hc,hn350]

def scanKept (M : PrimeSet) (fac : ℕ→ℕ) (n : ℕ) : List (List ℕ)→ℕ→Bool
  | [],_ => true
  | S::rest,w =>
    if S=[] then scanKept M fac n rest w else
    if keep n S then subsetQuick M fac n S (w%4294967296) &&
      scanKept M fac n rest (w/4294967296) else scanKept M fac n rest w

private theorem subset_kept {M : PrimeSet} {fac : ℕ→ℕ} {n w : ℕ}
    {l : List (List ℕ)} (h : scanKept M fac n l w=true) :
    ∀ S∈l, S≠[] → keep n S=true → ∃ z, testSubset M fac n S z=true := by
  induction l generalizing w with
  | nil => simp
  | cons S l ih =>
    rw [scanKept] at h
    split at h
    · rename_i he
      intro R hR hR' hk
      rcases List.mem_cons.mp hR with rfl|hm
      · exact False.elim (hR' he)
      · exact ih h R hm hR' hk
    · split at h
      · simp only [Bool.and_eq_true] at h
        intro R hR hR' hk
        rcases List.mem_cons.mp hR with rfl|hm
        · exact ⟨w%4294967296,by simpa [subsetQuick_eq] using h.1⟩
        · exact ih h.2 R hm hR' hk
      · rename_i hnot
        intro R hR hR' hk
        rcases List.mem_cons.mp hR with rfl|hm
        · contradiction
        · exact ih h R hm hR' hk

def testKept (M : PrimeSet) (fac : ℕ→ℕ) (n f w : ℕ) : Bool :=
  let l := decode 20 f
  (l.prod==n) && l.all checkedPrime && scanKept M fac n (subsets (oddSupport l)) w

theorem kept_row_sound {M : PrimeSet} (hM : M.Valid) {fac : ℕ→ℕ}
    {n f w r y : ℕ} (hn : 0<n) (hr : 1<r) (hf : Squarefree r)
    (hd : r∣n) (ho : Odd r) (hn3 : r≠3)
    (hfac : ∀ p, p∣M.modulus → ∀ i≤n, fac i%p=i.factorial%p)
    (h : testKept M fac n f w=true) (hy : G n r+1=y^2) :
    n=5 ∧ r=5 := by
  let l:=decode 20 f
  have hh : (l.prod=n ∧ l.all checkedPrime=true) ∧
      scanKept M fac n (subsets (oddSupport l)) w=true := by
    simpa only [testKept,Bool.and_eq_true,beq_iff_eq] using h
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
  have hk := keep_sound hr hf hd ho hn3 he hnod hx hy
  obtain ⟨z,hz⟩ := subset_kept hh.2 S (filter_subsets (oddSupport l) _) hs hk
  exact subset_sound hM (by omega) he hnod hx hfac hz hy

def scanKeptRows (M : PrimeSet) (fac : ℕ→ℕ) : ℕ → List (ℕ×ℕ) → Bool
  | _,[] => true
  | n,(f,w)::l => testKept M fac n f w && scanKeptRows M fac (n+1) l

inductive Kept (M : PrimeSet) (fac : ℕ→ℕ) : ℕ → ℕ → Prop
  | chunk (start : ℕ) (rows : List (ℕ×ℕ)) (ok : scanKeptRows M fac start rows=true) :
      Kept M fac start (start+rows.length)
  | join {i j k : ℕ} : Kept M fac i j → Kept M fac j k → Kept M fac i k

private lemma scanKeptRows_sound {M : PrimeSet} {fac : ℕ→ℕ} {l : List (ℕ×ℕ)} {start : ℕ}
    (h : scanKeptRows M fac start l=true) :
    ∀ n, start≤n → n<start+l.length → ∃ f w, testKept M fac n f w=true := by
  induction l generalizing start with
  | nil => intro n hn ht; simp at ht; omega
  | cons a l ih =>
    rcases a with ⟨f,w⟩
    rw [scanKeptRows,Bool.and_eq_true] at h
    intro n hn ht
    rcases Nat.eq_or_lt_of_le hn with rfl|hn
    · exact ⟨f,w,h.1⟩
    · simp only [List.length_cons] at ht
      exact ih h.2 n (by omega) (by omega)

theorem Kept.sound {M : PrimeSet} {fac : ℕ→ℕ} {start stop : ℕ}
    (h : Kept M fac start stop) :
    ∀ n, start≤n → n<stop → ∃ f w, testKept M fac n f w=true := by
  induction h with
  | chunk i l ok => exact scanKeptRows_sound ok
  | @join i j k hl hr il ir =>
    intro n hn hk
    by_cases hj : n<j
    · exact il n hn hj
    · exact ir n (by omega) hk

#print axioms kept_row_sound
#print axioms Kept.sound
end KihelGauss.OddSieve
