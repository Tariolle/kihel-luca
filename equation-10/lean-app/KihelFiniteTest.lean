module
public import KihelSieveProduct
public import KihelFactorialCache
public import KihelBranches
public import BrocardKernel.Base
import KernelSound

@[expose] public section
set_option autoImplicit false

namespace Kihel.Certificate.Finite
open Kihel.Reduced

def M : ℕ := BrocardKernel.bigM * 1594331 * 4783043
def stride : ℕ := 64
def limit : ℕ := 24911

def fac (read : ℕ → ℕ) (n : ℕ) : ℕ :=
  Fac.readAt M stride read n

theorem fac_spec {read : ℕ → ℕ} (h : Fac.Good M stride read 0 limit)
    (h0 : read 0 = 1 % M) {p n : ℕ} (hp : p∣M) (hn : n≤1594323) :
    fac read n % p = n.factorial%p := by
  rw [fac,h.readAt_spec h0 _ (by unfold stride limit; omega), Nat.mod_mod_of_dvd _ hp]

def test (read : ℕ → ℕ) (n w : ℕ) : Bool :=
  if n=4 ∨ n=5 ∨ (4<n ∧ n%2=0) then true else
    let p := BrocardKernel.primeFor (w-1)
    let a := (w-1)/32
    let (b,c) := reducedWord p (fac read) n
    0 < w && 0 < a && a < p && c%p != 0 && (b+c*(1+a^2))%p == 0

theorem test_sound {read : ℕ → ℕ} (h : Fac.Good M stride read 0 limit) (h0 : read 0=1%M)
    {n w : ℕ} (hn : 0<n) (hlt : n<1000000) (ht : test read n w=true) :
    n=4 ∨ n=5 ∨ ∀ y : ℕ, R n+1 ≠ y^2 := by
  by_cases hx : n=4 ∨ n=5 ∨ (4<n ∧ n%2=0)
  · rcases hx with h4 | h5 | he
    · exact Or.inl h4
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr (fun y hy ↦ even_impossible he.1 (Nat.even_iff.mpr he.2) hy))
  let p := BrocardKernel.primeFor (w-1)
  let a := (w-1)/32
  obtain ⟨hp,hp3,hd,hp2⟩ := BrocardKernel.facts (w-1)
  have hdiv : p∣M := by unfold p M; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  simp only [test,ite_eq_right hx, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq] at ht
  exact Or.inr (Or.inr fun y ↦ witness_fraction p n y a (fac read) hn hp hp3 hp2
    ht.1.1.1.2 ht.1.1.2 (fun i hi ↦ fac_spec h h0 hdiv (by omega)) ht.1.2 ht.2)

end Kihel.Certificate.Finite
