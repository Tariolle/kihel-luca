module

/- Proof that the low-memory Init-only row checker implements the mathematical gate exactly. -/
public import GaussKernelOdd
public import GaussOddKept
import Mathlib.Data.List.Dedup

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
namespace KihelGauss.KernelOdd

def ofSet (M : DoubleSieve.PrimeSet) : PrimeSet := ⟨M.modulus,M.pick,M.count⟩

private def testMask (p _ : ℕ) : Bool := smallPrimeBits.testBit p == decide p.Prime
private theorem maskCheck : Kihel.Certificate.Cover testMask 0 1001 :=
  (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 0 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 32 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 64 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 96 32 0 (by decide +kernel)))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 128 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 160 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 192 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 224 32 0 (by decide +kernel))))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 256 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 288 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 320 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 352 32 0 (by decide +kernel)))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 384 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 416 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 448 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 480 32 0 (by decide +kernel)))))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 512 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 544 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 576 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 608 32 0 (by decide +kernel)))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 640 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 672 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 704 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 736 32 0 (by decide +kernel))))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 768 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 800 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 832 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 864 32 0 (by decide +kernel)))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 896 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 928 32 0 (by decide +kernel))) (Kihel.Certificate.Cover.join (Kihel.Certificate.Cover.chunk 960 32 0 (by decide +kernel)) (Kihel.Certificate.Cover.chunk 992 9 0 (by decide +kernel)))))))

private theorem checkedPrime_eq (p : ℕ) :
    checkedPrime p = OddSieve.checkedPrime p := by
  by_cases hp : p≤1000
  · rcases maskCheck.sound p (by omega) (by omega) with ⟨w,hw⟩
    unfold testMask at hw
    simp [checkedPrime,OddSieve.checkedPrime,hp,beq_iff_eq.mp hw]
  · have hpa : pa=SmallPrime.pa := rfl
    simp [checkedPrime,OddSieve.checkedPrime,hp,hpa]

private theorem dedupLast_eq (l : List ℕ) : dedupLast l = l.dedup := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : p∈l
    · simp [dedupLast,h,ih,List.dedup_cons_of_mem h]
    · simp [dedupLast,h,ih,List.dedup_cons_of_notMem h]

private theorem decode_eq (k w : ℕ) : decode k w=OddSieve.decode k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [decode,OddSieve.decode,ih]

private theorem subsets_eq (S : List ℕ) : subsets S=OddSieve.subsets S := by
  induction S with
  | nil => rfl
  | cons p S ih => simp [subsets,OddSieve.subsets,ih]

private theorem oddSupport_eq (l : List ℕ) : oddSupport l=OddSieve.oddSupport l := by
  simp [oddSupport,OddSieve.oddSupport,dedupLast_eq]

private theorem powFuel_eq (p k d e : ℕ) : powFuel p k d e=OddSieve.powFuel p k d e := by
  induction k generalizing d e with
  | zero => rfl
  | succ k ih => simp [powFuel,OddSieve.powFuel,ih]

private theorem powQuick_eq (p d e : ℕ) : powQuick p d e=OddSieve.powQuick p d e := by
  simp [powQuick,OddSieve.powQuick,powFuel_eq]

private theorem productQuick_eq (p : ℕ) (fac : ℕ→ℕ) (n d : ℕ) (S : List ℕ) :
    productQuick p fac n d S=OddSieve.productQuick p fac n d S := by
  induction S generalizing d with
  | nil => simp [productQuick,OddSieve.productQuick,powQuick_eq]
  | cons r S ih => simp [productQuick,OddSieve.productQuick,ih]

private theorem subsetQuick_eq (M : DoubleSieve.PrimeSet) (fac : ℕ→ℕ) (n : ℕ) (S : List ℕ) (w : ℕ) :
    subsetQuick (ofSet M) fac n S w=OddSieve.subsetQuick M fac n S w := by
  simp only [subsetQuick,OddSieve.subsetQuick,ofSet,productQuick_eq]
  with_unfolding_all rfl

private theorem keep_eq (n : ℕ) (S : List ℕ) : keep n S=OddSieve.keep n S := by
  rfl

private theorem scanKept_eq (M : DoubleSieve.PrimeSet) (fac : ℕ→ℕ) (n : ℕ) (S : List (List ℕ)) (w : ℕ) :
    scanKept (ofSet M) fac n S w=OddSieve.scanKept M fac n S w := by
  induction S generalizing w with
  | nil => rfl
  | cons p S ih => simp [scanKept,OddSieve.scanKept,ih,keep_eq,subsetQuick_eq]

private theorem testKept_eq (M : DoubleSieve.PrimeSet) (fac : ℕ→ℕ) (n f w : ℕ) :
    testKept (ofSet M) fac n f w=OddSieve.testKept M fac n f w := by
  have hp : checkedPrime=OddSieve.checkedPrime := funext checkedPrime_eq
  simp only [testKept,OddSieve.testKept,scanKept_eq,decode_eq,subsets_eq,oddSupport_eq,hp]

private theorem scanKeptRows_eq (M : DoubleSieve.PrimeSet) (fac : ℕ→ℕ) (n : ℕ) (L : List (ℕ×ℕ)) :
    scanKeptRows (ofSet M) fac n L=OddSieve.scanKeptRows M fac n L := by
  induction L generalizing n with
  | nil => rfl
  | cons a L ih => rcases a with ⟨f,w⟩; simp [scanKeptRows,OddSieve.scanKeptRows,testKept_eq,ih]

private theorem advance_eq (M k n x : ℕ) :
    advance M k n x=Kihel.Certificate.Fac.advance M k n x := by
  induction k generalizing n x with
  | zero => rfl
  | succ k ih => simp [advance,Kihel.Certificate.Fac.advance,ih]

theorem readAt_eq (M stride : ℕ) (read : ℕ→ℕ) (i : ℕ) :
    readAt M stride read i=Kihel.Certificate.Fac.readAt M stride read i := by
  simp [readAt,Kihel.Certificate.Fac.readAt,advance_eq]

theorem Kept.to_math {M : DoubleSieve.PrimeSet} {fac : ℕ→ℕ} {a b : ℕ}
    (h : Kept (ofSet M) fac a b) : OddSieve.Kept M fac a b := by
  induction h with
  | chunk n L ok => exact .chunk n L (scanKeptRows_eq M fac n L ▸ ok)
  | join _ _ ih ih' => exact .join ih ih'

#print axioms Kept.to_math
#print axioms readAt_eq
end KihelGauss.KernelOdd
