module

/- Init-only finite checker. No imports of Mathlib or the analytic argument. -/
public import Init

@[expose] public section
set_option autoImplicit false
namespace KihelGauss.KernelOdd
structure PrimeSet where
  modulus : Nat
  pick : Nat → Nat
  count : Nat

def dedupLast : List Nat → List Nat
  | [] => []
  | p::l => if l.contains p then dedupLast l else p::dedupLast l

def smallPrimeBits : Nat := 0x20808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
def pa : Nat := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
def checkedPrime (p : Nat) : Bool :=
  if p≤1000 then smallPrimeBits.testBit p else decide (p<1000000) && (p.gcd pa==1)

def advance (M : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k+1, n, x => advance M k (n+1) (x*(n+1)%M)

def readAt (M stride : Nat) (read : Nat → Nat) (i : Nat) : Nat :=
  advance M (i%stride) (stride*(i/stride)) (read (i/stride))

def decode : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,t => if t=0 then [] else (t%1048576)::decode k (t/1048576)

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | p::l => subsets l ++ (subsets l).map (p::·)

def oddSupport (l : List Nat) : List Nat := ((dedupLast l).filter (fun p ↦ p%2=1)).reverse

def powFuel (p : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 1%p
  | k+1,d,e =>
    if e=0 then 1%p else
    let a := powFuel p k (d*d%p) (e/2)
    if e%2=1 then a*d%p else a

def powQuick (p d e : Nat) : Nat :=
  if e<1048576 then powFuel p 20 d e else Nat.powMod d e p

def productQuick (p : Nat) (fac : Nat→Nat) (n d : Nat) : List Nat→Nat×Nat
  | [] => if d=1 then (fac n%p,1) else ((fac (n/d)*powQuick p d (n/d))%p,1)
  | r::S =>
    let (a,b) := productQuick p fac n d S
    let (c,e) := productQuick p fac n (d*r) S
    ((a*e)%p,(b*c)%p)

def subsetQuick (M : PrimeSet) (fac : Nat→Nat) (n : Nat) (S : List Nat) (w : Nat) : Bool :=
  if n=5 ∧ S.prod=5 then true else
    let i := (w-1)%M.count
    let a := (w-1)/M.count
    let p := M.pick i
    let z := productQuick p fac n 1 S
    decide (0<w) && decide (i<M.count) && decide (0<a) && decide (a<p) &&
      decide (z.2%p≠0) && (z.1+z.2*(1+a^2))%p==0

def residue8 (p : Nat) : Bool := p%8==1 || p%8==7

def keepBasic (n : Nat) (S : List Nat) : Bool :=
  if S=[3] then false else
  if S.length≤1 ∧ n%2=1 then true else S.all residue8

def timeKeep (n : Nat) (S : List Nat) : Bool :=
  decide (n<80000) || (S==[5] && decide (n<150000)) ||
    (decide (1<S.length) && decide (n<350000))

def keep (n : Nat) (S : List Nat) : Bool := keepBasic n S && timeKeep n S

def scanKept (M : PrimeSet) (fac : Nat→Nat) (n : Nat) : List (List Nat)→Nat→Bool
  | [],_ => true
  | S::rest,w =>
    if S=[] then scanKept M fac n rest w else
    if keep n S then subsetQuick M fac n S (w%4294967296) &&
      scanKept M fac n rest (w/4294967296) else scanKept M fac n rest w

def testKept (M : PrimeSet) (fac : Nat→Nat) (n f w : Nat) : Bool :=
  let l := decode 20 f
  (l.prod==n) && l.all checkedPrime && scanKept M fac n (subsets (oddSupport l)) w

def scanKeptRows (M : PrimeSet) (fac : Nat→Nat) : Nat → List (Nat×Nat) → Bool
  | _,[] => true
  | n,(f,w)::l => testKept M fac n f w && scanKeptRows M fac (n+1) l

inductive Kept (M : PrimeSet) (fac : Nat→Nat) : Nat → Nat → Prop
  | chunk (start : Nat) (rows : List (Nat×Nat)) (ok : scanKeptRows M fac start rows=true) :
      Kept M fac start (start+rows.length)
  | join {i j k : Nat} : Kept M fac i j → Kept M fac j k → Kept M fac i k

end KihelGauss.KernelOdd
