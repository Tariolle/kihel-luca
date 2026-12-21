module

/- Finite Lucas primality certificates, with all modular powers kernel-reduced. -/
public import Mathlib.NumberTheory.LucasPrimality
public import Init.Data.Nat.PowMod
import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
set_option autoImplicit false
namespace KihelGauss.PrimeWitness

private lemma prime_in_list {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (hl : ∀ q∈l, q.Prime) (hd : p∣l.prod) : p∈l := by
  induction l with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons q l ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · have hq := hl q (by simp)
      rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem q (ih (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)) h)

theorem prove (p a : ℕ) (l : List ℕ) (hf : l.prod=p-1)
    (hP : ∀ q∈l, q.Prime) (ha : Nat.powMod a (p-1) p = 1%p)
    (hW : ∀ q∈l, Nat.powMod a ((p-1)/q) p ≠ 1%p) : p.Prime := by
  apply lucas_primality p (a:ZMod p)
  · have hh := (ZMod.natCast_eq_natCast_iff' (a^(p-1)) 1 p).mpr (by
      rw [← Nat.powMod_def]; exact ha)
    simpa only [Nat.cast_pow,Nat.cast_one] using hh
  · intro q hq hqd he
    have hh := prime_in_list hq l hP (hf ▸ hqd)
    apply hW q hh
    rw [Nat.powMod_def]
    apply (ZMod.natCast_eq_natCast_iff' (a^((p-1)/q)) 1 p).mp
    simpa only [Nat.cast_pow,Nat.cast_one] using he

#print axioms prove
end KihelGauss.PrimeWitness
