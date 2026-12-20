module

/- Compact, kernel-reducible evaluator for the same odd-radical witness check.
   In particular, skip the repeated modular exponentiation of 1 in every subset. -/
public import GaussOddSieve

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KihelGauss.OddSieve
open KihelGauss.DoubleSieve (PrimeSet)
open Kihel.Certificate

def powFuel (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1%p
  | k+1,d,e =>
    if e=0 then 1%p else
    let a := powFuel p k (d*d%p) (e/2)
    if e%2=1 then a*d%p else a

private theorem powFuel_eq (p k : ℕ) {d e : ℕ} (h : e<2^k) :
    powFuel p k d e = Nat.powMod d e p := by
  induction k generalizing d e with
  | zero =>
    have hz : e=0 := by simp at h; omega
    subst e
    simp [powFuel, Nat.powMod_zero]
  | succ k ih =>
    have he : e/2<2^k := by rw [pow_succ] at h; omega
    rw [powFuel, Nat.powMod.eq_def]
    split <;> simp [ih he]

def powQuick (p d e : ℕ) : ℕ :=
  if e<1048576 then powFuel p 20 d e else Nat.powMod d e p

private theorem powQuick_eq (p d e : ℕ) : powQuick p d e = Nat.powMod d e p := by
  unfold powQuick
  split
  · exact powFuel_eq p 20 ‹e<1048576›
  · rfl

def productQuick (p : ℕ) (fac : ℕ→ℕ) (n d : ℕ) : List ℕ→ℕ×ℕ
  | [] => if d=1 then (fac n%p,1) else ((fac (n/d)*powQuick p d (n/d))%p,1)
  | r::S =>
    let (a,b) := productQuick p fac n d S
    let (c,e) := productQuick p fac n (d*r) S
    ((a*e)%p,(b*c)%p)

private theorem productQuick_eq (p : ℕ) (fac : ℕ→ℕ) (n d : ℕ) (S : List ℕ) :
    productQuick p fac n d S = productWord p fac n d S := by
  induction S generalizing d with
  | nil =>
    by_cases h : d=1
    · simp [productQuick,productWord,h,Nat.powMod_def,Nat.mod_mod]
    · simp [productQuick,productWord,h,powQuick_eq]
  | cons r S ih =>
    simp [productQuick,productWord,ih]

def subsetQuick (M : PrimeSet) (fac : ℕ→ℕ) (n : ℕ) (S : List ℕ) (w : ℕ) : Bool :=
  if n=5 ∧ S.prod=5 then true else
    let i := (w-1)%M.count
    let a := (w-1)/M.count
    let p := M.pick i
    let z := productQuick p fac n 1 S
    decide (0<w) && decide (i<M.count) && decide (0<a) && decide (a<p) &&
      decide (z.2%p≠0) && (z.1+z.2*(1+a^2))%p==0

private theorem subsetQuick_eq (M : PrimeSet) (fac : ℕ→ℕ) (n : ℕ) (S : List ℕ) (w : ℕ) :
    subsetQuick M fac n S w = testSubset M fac n S w := by
  simp [subsetQuick,testSubset,productQuick_eq]

def subsetsQuick (M : PrimeSet) (fac : ℕ→ℕ) (n : ℕ) : List (List ℕ) → ℕ → Bool
  | [],_ => true
  | S::rest,w =>
    if S=[] then subsetsQuick M fac n rest w else
    subsetQuick M fac n S (w%4294967296) && subsetsQuick M fac n rest (w/4294967296)

private theorem subsetsQuick_eq {M : PrimeSet} {fac : ℕ→ℕ} {n : ℕ} (l : List (List ℕ)) (w : ℕ) :
    subsetsQuick M fac n l w = scanSubsets M fac n l w := by
  induction l generalizing w with
  | nil => rfl
  | cons S l ih => simp [subsetsQuick,scanSubsets,subsetQuick_eq,ih]

def testQuick (M : PrimeSet) (fac : ℕ→ℕ) (n f w : ℕ) : Bool :=
  let l := decode 20 f
  (l.prod==n) && l.all checkedPrime && subsetsQuick M fac n (subsets (oddSupport l)) w

private theorem testQuick_eq (M : PrimeSet) (fac : ℕ→ℕ) (n f w : ℕ) :
    testQuick M fac n f w = testRow M fac n f w := by
  simp [testQuick,testRow,subsetsQuick_eq]

def scanQuick (M : PrimeSet) (fac : ℕ→ℕ) : ℕ→List (ℕ×ℕ)→Bool
  | _,[] => true
  | n,(f,w)::l => testQuick M fac n f w && scanQuick M fac (n+1) l

private theorem scanQuick_eq {M : PrimeSet} {fac : ℕ→ℕ} (n : ℕ) (l : List (ℕ×ℕ)) :
    scanQuick M fac n l = scanRows M fac n l := by
  induction l generalizing n with
  | nil => rfl
  | cons fw l ih => rcases fw with ⟨f,w⟩; simp [scanQuick,scanRows,testQuick_eq,ih]

theorem Covered.chunkQuick {M : PrimeSet} {fac : ℕ→ℕ} (n : ℕ) (l : List (ℕ×ℕ))
    (ok : scanQuick M fac n l=true) : Covered M fac n (n+l.length) :=
  .chunk n l (scanQuick_eq n l ▸ ok)

#print axioms Covered.chunkQuick
end KihelGauss.OddSieve
