module

/- Even radical with at least one odd prime: the original period has G≡1 mod 4,
   and shifting whole blocks preserves it because the number of units is even. -/
public import GaussCore
import all KihelBranches
import Mathlib.Tactic.IntervalCases

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KihelGauss
open Finset Nat
open scoped BigOperators Nat

private lemma block_mod_four {s : ℕ} (hs : 1<s) (ho : Odd s) (a : ℕ) :
    (∏ k ∈ idx (2*s) (2*s), (((a*(2*s)+k:ℕ):ZMod 4))) = 1 := by
  let r:=2*s
  have hr0 : 0<r := by unfold r; omega
  have he : Even r := by unfold r; exact ⟨s,by omega⟩
  have ho' := Nat.odd_iff.mp ho
  have hr2 : r%4=2 := by unfold r; omega
  have hr4 : 4<r := by unfold r; omega
  obtain ⟨ell,hc,hπ⟩ := Kihel.Reduced.pair_product hr4 he
  have hR : (Kihel.Reduced.R r : ZMod 4)=1 := by
    rw [hπ,← ZMod.natCast_mod r 4,hr2]
    norm_num
  have hc' : (∏ k ∈ idx r r, (k : ZMod 4))=1 := by
    rw [idx_diag,← Nat.cast_prod,← Kihel.Reduced.R,hR]
  change (∏ k∈idx r r, (((a*r+k:ℕ):ZMod 4)))=1
  simp only [Nat.cast_add]
  by_cases ha : Even a
  · have ham := Nat.even_iff.mp ha
    have hrm : (a*r)%4=0 := by
      rw [Nat.mul_mod,hr2]
      have h := Nat.mod_mod_of_dvd a (by decide : 2∣4)
      have hh := Nat.mod_lt a (by decide : 0<4)
      omega
    rw [← ZMod.natCast_mod (a*r) 4,hrm]
    simpa using hc'
  have ham : a%2=1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp ha)
  have hrm : (a*r)%4=2 := by
    rw [Nat.mul_mod,hr2]
    have h := Nat.mod_mod_of_dvd a (by decide : 2∣4)
    have hh := Nat.mod_lt a (by decide : 0<4)
    omega
  rw [← ZMod.natCast_mod (a*r) 4,hrm]
  have hcard : Even (idx r r).card := card_diag hr0 ▸ Nat.totient_even (by omega)
  calc
    _ = ∏ k ∈ idx r r, -(k : ZMod 4) := by
      apply prod_congr rfl
      intro k hk
      have hkc := (mem_idx.mp hk).2.2
      have hkr : 2∣r := even_iff_two_dvd.mp he
      have hkodd : k%2=1 := by
        by_contra! hh
        have hke : 2∣k := Nat.dvd_of_mod_eq_zero (by omega)
        exact (by decide : ¬2∣1) (hkc.gcd_eq_one ▸ Nat.dvd_gcd hkr hke)
      have h := Nat.mod_mod_of_dvd k (by decide : 2∣4)
      have hh := Nat.mod_lt k (by decide : 0<4)
      have hk13 : k%4=1 ∨ k%4=3 := by omega
      rw [← ZMod.natCast_mod k 4]
      rcases hk13 with e|e <;> rw [e] <;> decide
    _ = (-1:ZMod 4)^(idx r r).card * ∏ k∈idx r r, (k:ZMod 4) := by
      rw [← Finset.prod_const,← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun _ _ ↦ (neg_one_mul _).symm
    _ = 1 := by rw [hcard.neg_one_pow,one_mul,hc']

theorem even_rad_composite_impossible {n r y : ℕ} (hr : 0<r) (hq : Squarefree r)
    (he : Even r) (ht : r≠2) (hd : r∣n) (hy : G n r+1=y^2) : False := by
  obtain ⟨s,hs⟩ := even_iff_two_dvd.mp he
  have hs0 : 0<s := by omega
  have hs1 : 1<s := by omega
  have hso : Odd s := Nat.not_even_iff_odd.mp fun hs2 ↦
    (Nat.squarefree_iff_prime_squarefree.mp hq 2 Nat.prime_two)
      (hs ▸ Nat.mul_dvd_mul_left 2 (even_iff_two_dvd.mp hs2))
  obtain ⟨t,hn⟩ := hd
  have hn' : n=t*r := by rw [hn,Nat.mul_comm]
  have h1 : (G n r : ZMod 4)=1 := by
    rw [hn',G_eq,Nat.cast_prod,block_product t r hr]
    have hh (i : ℕ) : (∏ k∈idx r r, (((i*r+k:ℕ):ZMod 4)))=1 := by
      rw [hs]; exact block_mod_four hs1 hso i
    simp only [← Nat.cast_mul,← Nat.cast_add,hh,prod_const,one_pow]
  have hh := congrArg (fun x:ℕ ↦ (x:ZMod 4)) hy
  push_cast at hh
  rw [h1,one_add_one_eq_two] at hh
  exact (by decide : ∀ z:ZMod 4, z^2≠2) (y:ZMod 4) hh.symm

#print axioms even_rad_composite_impossible
end KihelGauss
