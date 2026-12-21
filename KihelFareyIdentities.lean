module

public import KihelFareyExact
public import KihelDivisorsLog

@[expose] public section

namespace KihelFarey

/-- The Core factorial used by the certificates is Mathlib's standard factorial. -/
theorem factorial_eq_nat (n : ℕ) : factorial n = n.factorial := by
  change factFrom 1 0 n = n.factorial
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factFrom, ih, Nat.factorial_succ]
    simp only [Nat.zero_add, Nat.mul_comm]

open KihelDivisors in
/-- Splitting at the square root enumerates the original divisors exactly once. -/
theorem divProd_eq_T {n : ℕ} (hn : 0 < n) : divProd n = KihelDivisors.T n := by
  let p := fun d : ℕ => decide (d ≤ n.sqrt)
  let q := fun d : ℕ => decide (n.sqrt < n/d)
  have mem {d : ℕ} : d ∈ smallDivisors n ↔ d ∣ n ∧ d ≤ n.sqrt := by
    simp only [smallDivisors, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq,
      ← Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨⟨k,hk,rfl⟩,hd⟩
      exact ⟨hd,hk⟩
    · rintro ⟨hd,hs⟩
      have := Nat.pos_of_dvd_of_pos hd hn
      exact ⟨⟨d-1, by omega, by omega⟩,hd⟩
  have nd : (smallDivisors n).Nodup := by
    apply List.Pairwise.filter
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h he => h (Nat.succ.inj he)) List.nodup_range
  have nd' : (((smallDivisors n).filter q).map (fun d => n/d)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (nd.filter q)
    intro a b ha hb hne he
    exact hne ((Nat.div_eq_iff_eq_of_dvd_dvd hn.ne'
      (mem.mp (List.mem_filter.mp ha).1).1 (mem.mp (List.mem_filter.mp hb).1).1).mp he)
  rw [T_eq_prodDivPrefix hn]
  apply product_perm
  apply List.Perm.trans _ (List.filter_append_perm p (divisorList n))
  apply List.Perm.append
  · apply (List.perm_ext_iff_of_nodup nd ((divisorList_nodup n).filter p)).mpr
    intro d
    simp only [List.mem_filter, mem_divisorList hn, p, decide_eq_true_eq, mem]
  · apply (List.perm_ext_iff_of_nodup nd' ((divisorList_nodup n).filter _)).mpr
    intro d
    simp [p, q, mem, mem_divisorList hn]
    constructor
    · rintro ⟨a,⟨⟨ha,_⟩,hs⟩,rfl⟩
      exact ⟨Nat.div_dvd_of_dvd ha,hs⟩
    · rintro ⟨hd,hs⟩
      have he := Nat.div_div_self hd hn.ne'
      refine ⟨n/d,⟨⟨Nat.div_dvd_of_dvd hd,?_⟩,he.symm ▸ hs⟩,he⟩
      by_contra h
      have hmul := Nat.mul_le_mul hs (Nat.lt_of_not_ge h)
      rw [Nat.mul_div_cancel' hd] at hmul
      exact Nat.not_le_of_lt (Nat.lt_succ_sqrt n) hmul

#print axioms factorial_eq_nat
#print axioms divProd_eq_T
end KihelFarey
