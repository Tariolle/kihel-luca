module
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Algebra.Order.Ring.Abs


@[expose] public section
/-
Adapted from jcobosmeta/lean-matveev-theorem at
3bb563d2a1dcf0fe2f340e1fbb8582d819c54b6f, Apache-2.0.
Changes: migration to Lean modules, and isolation of reusable lemmas.
See vendor-matveev-LICENSE.txt.
-/
/-!
# A bitwise check that a floor sum is nonnegative over a whole period

Used for the bound `rosser_schoenfeld_psi` (`docs/blueprint/rosser-schoenfeld.md`).

Let `E(n) = Σ a ⌊n/d⌋` over a list of `(d, a)` with `d ∣ M` and `Σ a M/d = 0` ("balanced"). Pack the
values `E(n) + 2^w − b(n)`, `n < M`, into the digits of one number `X` in base `B = 2^{w+1}`.
* The geometric sums give `X` in closed form (`E_geom`), with one term for each `d`.
* By balance `|E| ≤ Σ|a|`, so the digits do not overflow (`abs_E_le`).
* `b(n) ≤ E(n)` for all `n < M` iff the top bit of every digit is set, which is one `&&&`.

`packed_sound`: the check is sound. Balance is needed: without it, a wrong list can pass the test.
-/

open Finset

namespace Matveev

namespace PackedCheck

/-- `Σ_{n<M} f(n) B^n`. -/
def pack (B M : ℕ) (f : ℕ → ℕ) : ℕ := ∑ n ∈ range M, f n * B ^ n

lemma pack_lt {B M : ℕ} (_hB : 0 < B) {f : ℕ → ℕ} (hf : ∀ n < M, f n < B) : pack B M f < B ^ M := by
  induction M with
  | zero => simp [pack]
  | succ M ih =>
    have h1 := ih fun n hn ↦ hf n (by omega)
    have h2 := hf M (by omega)
    unfold pack at h1 ⊢
    rw [sum_range_succ, pow_succ]
    calc _ < B ^ M + f M * B ^ M := by omega
      _ = (f M + 1) * B ^ M := by ring
      _ ≤ B * B ^ M := Nat.mul_le_mul_right _ h2
      _ = B ^ M * B := mul_comm _ _

/-- The digits of `pack`. -/
lemma pack_div_mod {B M : ℕ} (hB : 0 < B) {f : ℕ → ℕ} (hf : ∀ n < M, f n < B) {n : ℕ} (hn : n < M) :
    pack B M f / B ^ n % B = f n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have hlow : pack B n f < B ^ n := pack_lt hB fun i hi ↦ hf i (by omega)
  have hsplit : pack B (n + k + 1) f =
      pack B n f + B ^ n * (f n + B * ∑ i ∈ range k, f (n + 1 + i) * B ^ i) := by
    unfold pack
    rw [show n + k + 1 = n + (k + 1) by ring, sum_range_add, sum_range_succ', mul_add, mul_sum,
      mul_sum]
    simp only [add_zero]
    rw [add_comm (∑ i ∈ range k, _), mul_comm (f n)]
    congr 2
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show n + (i + 1) = n + 1 + i by ring]
    ring
  rw [hsplit, Nat.add_mul_div_left _ _ (pow_pos hB n), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf n hn)]

/-- The bitwise test: all the digits are at least `2^w`. -/
lemma le_of_land_eq {w M : ℕ} {f : ℕ → ℕ} (hf : ∀ n < M, f n < 2 ^ (w + 1))
    (h : pack (2 ^ (w + 1)) M f &&& pack (2 ^ (w + 1)) M (fun _ ↦ 2 ^ w) =
      pack (2 ^ (w + 1)) M fun _ ↦ 2 ^ w) {n : ℕ} (hn : n < M) : 2 ^ w ≤ f n := by
  have key : ∀ g : ℕ → ℕ, (∀ n < M, g n < 2 ^ (w + 1)) →
      (pack (2 ^ (w + 1)) M g).testBit ((w + 1) * n + w) = (g n).testBit w := by
    intro g hg
    have h1 := pack_div_mod (pow_pos two_pos (w + 1)) hg hn
    rw [← pow_mul] at h1
    rw [← h1, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [add_comm]
  have hH : (2 : ℕ) ^ w < 2 ^ (w + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have e := congrArg (fun x ↦ x.testBit ((w + 1) * n + w)) h
  simp only [Nat.testBit_land] at e
  rw [key f hf, key _ fun _ _ ↦ hH, Nat.testBit_two_pow_self, Bool.and_true] at e
  exact Nat.ge_two_pow_of_testBit e

/-- `(B − 1) Σ_{n<dq} (⌊n/d⌋ + 1) B^n = q B^{dq} − Σ_{j<q} B^{dj}`. -/
lemma floor_geom (B : ℤ) {d : ℕ} (hd : 0 < d) (q : ℕ) :
    (B - 1) * ∑ n ∈ range (d * q), (((n / d : ℕ) : ℤ) + 1) * B ^ n =
      q * B ^ (d * q) - ∑ j ∈ range q, B ^ (d * j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hblock : ∑ i ∈ range d, (((d * q + i) / d : ℕ) + 1 : ℤ) * B ^ (d * q + i) =
        (q + 1) * B ^ (d * q) * ∑ i ∈ range d, B ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt (mem_range.mp hi), add_zero, pow_add]
      ring
    rw [Nat.mul_succ, sum_range_add, mul_add, ih, sum_range_succ, hblock]
    have hg : (B - 1) * ∑ i ∈ range d, B ^ i = B ^ d - 1 := by
      rw [mul_comm]; exact geom_sum_mul B d
    have : (B - 1) * ((q + 1) * B ^ (d * q) * ∑ i ∈ range d, B ^ i) =
        (q + 1) * B ^ (d * q) * (B ^ d - 1) := by rw [← hg]; ring
    rw [this, pow_add]
    push_cast
    ring

/-- `E(n) = Σ a ⌊n/d⌋`. -/
def E (l : List (ℕ × ℤ)) (n : ℕ) : ℤ := (l.map fun t ↦ t.2 * ((n / t.1 : ℕ) : ℤ)).sum

/-- If `Σ a M/d = 0`, then `|E(n)| ≤ Σ |a|`. -/
lemma abs_E_le {l : List (ℕ × ℤ)} {M : ℕ} (hM : 0 < M) (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M)
    (hbal : (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0) (n : ℕ) :
    |E l n| ≤ (l.map fun t ↦ |t.2|).sum := by
  have key : ∀ l : List (ℕ × ℤ), (∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) →
      |E l n * M - n * (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum| ≤
        (l.map fun t ↦ |t.2|).sum * M := by
    intro l
    induction l with
    | nil => simp [E]
    | cons t l ih =>
      intro hl
      have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
      obtain ⟨hd, q, hq⟩ := hl t List.mem_cons_self
      have hMd : M / t.1 = q := by rw [hq]; exact Nat.mul_div_cancel_left q hd
      simp only [E, List.map_cons, List.sum_cons] at h1 ⊢
      have hdm : ((n : ℕ) : ℤ) = t.1 * ((n / t.1 : ℕ) : ℤ) + ((n % t.1 : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod n t.1).symm
      have hr0 : (0 : ℤ) ≤ ((n % t.1 : ℕ) : ℤ) := Int.natCast_nonneg _
      have hrd : ((n % t.1 : ℕ) : ℤ) ≤ t.1 := by exact_mod_cast (Nat.mod_lt n hd).le
      have hMq : (M : ℤ) = t.1 * q := by exact_mod_cast hq
      have h2 : |t.2 * ((n / t.1 : ℕ) : ℤ) * M - n * (t.2 * ((M / t.1 : ℕ) : ℤ))| ≤ |t.2| * M := by
        have e : t.2 * ((n / t.1 : ℕ) : ℤ) * M - n * (t.2 * ((M / t.1 : ℕ) : ℤ)) =
            t.2 * -(((n % t.1 : ℕ) : ℤ) * q) := by
          rw [hMd, hMq]
          linear_combination (-(t.2 * (q : ℤ))) * hdm
        rw [e, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hr0 (Int.natCast_nonneg q)), hMq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrd (Int.natCast_nonneg q)) (abs_nonneg _)
      have h3 := abs_add_le
        (t.2 * ((n / t.1 : ℕ) : ℤ) * M - n * (t.2 * ((M / t.1 : ℕ) : ℤ)))
        ((l.map fun t ↦ t.2 * ((n / t.1 : ℕ) : ℤ)).sum * M -
          n * (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum)
      refine (le_of_eq (congrArg abs ?_)).trans (h3.trans ((add_le_add h2 h1).trans (le_of_eq ?_)))
      · ring
      · ring
  have h := key l hl
  rw [hbal, mul_zero, sub_zero, abs_mul, Nat.abs_cast] at h
  exact le_of_mul_le_mul_right h (by exact_mod_cast hM)

/-- `(B − 1) Σ_{n<M} (E(n) + Σ a) B^n = B^M Σ a M/d − Σ a Σ_j B^{dj}`. -/
lemma E_geom (B : ℤ) {M : ℕ} {l : List (ℕ × ℤ)} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) :
    (B - 1) * ∑ n ∈ range M, (E l n + (l.map Prod.snd).sum) * B ^ n =
      B ^ M * (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum -
        (l.map fun t ↦ t.2 * ∑ j ∈ range (M / t.1), B ^ (t.1 * j)).sum := by
  induction l with
  | nil => simp [E]
  | cons t l ih =>
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    obtain ⟨hd, q, hq⟩ := hl t List.mem_cons_self
    have hMd : M / t.1 = q := by rw [hq]; exact Nat.mul_div_cancel_left q hd
    have h2 := floor_geom B hd q
    rw [← hq] at h2
    have hs : ∑ n ∈ range M, (E (t :: l) n + ((t :: l).map Prod.snd).sum) * B ^ n =
        t.2 * ∑ n ∈ range M, (((n / t.1 : ℕ) : ℤ) + 1) * B ^ n +
          ∑ n ∈ range M, (E l n + (l.map Prod.snd).sum) * B ^ n := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun n _ ↦ ?_
      simp only [E, List.map_cons, List.sum_cons]
      ring
    rw [hs, mul_add, h1, mul_left_comm, h2]
    simp only [List.map_cons, List.sum_cons, hMd]
    ring

/-- **The packed check is sound.** `X` is the number the kernel computes. -/
theorem packed_sound {w M : ℕ} (hM : 0 < M) {l : List (ℕ × ℤ)}
    (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M)
    (hbal : (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0) {c : ℕ} (b : ℕ → ℕ)
    (hb : ∀ n, b n ≤ c) (hsize : (l.map fun t ↦ |t.2|).sum + c < 2 ^ w) {X : ℕ}
    (hX : ((2 : ℤ) ^ (w + 1) - 1) * (X + pack (2 ^ (w + 1)) M b) =
      ((2 : ℤ) ^ (w + 1) - 1) * (pack (2 ^ (w + 1)) M fun _ ↦ 2 ^ w) -
        (l.map Prod.snd).sum * (((2 : ℤ) ^ (w + 1)) ^ M - 1) -
        (l.map fun t ↦ t.2 * ∑ j ∈ range (M / t.1), ((2 : ℤ) ^ (w + 1)) ^ (t.1 * j)).sum)
    (hland : X &&& pack (2 ^ (w + 1)) M (fun _ ↦ 2 ^ w) = pack (2 ^ (w + 1)) M fun _ ↦ 2 ^ w)
    {n : ℕ} (hn : n < M) : (b n : ℤ) ≤ E l n := by
  set B : ℤ := (2 : ℤ) ^ (w + 1) with hB
  have hE := fun n ↦ abs_E_le hM hl hbal n
  -- the digits
  have hpos : ∀ n, 0 ≤ E l n + 2 ^ w - b n := fun n ↦ by
    have h1 := (abs_le.mp (hE n)).1
    have h2 : (b n : ℤ) ≤ c := by exact_mod_cast hb n
    linarith
  set f : ℕ → ℕ := fun n ↦ (E l n + 2 ^ w - b n).toNat with hf
  have hfZ : ∀ n, (f n : ℤ) = E l n + 2 ^ w - b n := fun n ↦ Int.toNat_of_nonneg (hpos n)
  have hflt : ∀ n < M, f n < 2 ^ (w + 1) := fun n _ ↦ by
    have h1 := (abs_le.mp (hE n)).2
    have h2 : (0 : ℤ) ≤ b n := Int.natCast_nonneg _
    have h3 : (0 : ℤ) ≤ c := Int.natCast_nonneg _
    have h4 : (f n : ℤ) < 2 ^ (w + 1) := by rw [hfZ, pow_succ]; linarith
    exact_mod_cast h4
  have hB1 : B - 1 ≠ 0 := by
    have : (2 : ℤ) ^ 1 ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hgeom : (B - 1) * ∑ n ∈ range M, B ^ n = B ^ M - 1 := by
    rw [mul_comm]; exact geom_sum_mul B M
  have hcast : ∀ g : ℕ → ℕ, ((pack (2 ^ (w + 1)) M g : ℕ) : ℤ) =
      ∑ n ∈ range M, (g n : ℤ) * B ^ n := fun g ↦ by simp [pack, hB]
  have hXf : X = pack (2 ^ (w + 1)) M f := by
    have hg := E_geom B hl
    rw [hbal, mul_zero, zero_sub] at hg
    have h1 : (X : ℤ) + (pack (2 ^ (w + 1)) M b : ℕ) =
        ((pack (2 ^ (w + 1)) M f : ℕ) : ℤ) + (pack (2 ^ (w + 1)) M b : ℕ) := by
      apply mul_left_cancel₀ hB1
      rw [hX, hcast f, hcast b, hcast, ← sum_add_distrib]
      have e : ∑ n ∈ range M, ((f n : ℤ) * B ^ n + (b n : ℤ) * B ^ n) =
          ∑ n ∈ range M, (E l n + (l.map Prod.snd).sum) * B ^ n +
            (∑ n ∈ range M, ((2 ^ w : ℕ) : ℤ) * B ^ n -
              (l.map Prod.snd).sum * ∑ n ∈ range M, B ^ n) := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [hfZ]; push_cast; ring
      rw [e, mul_add, hg]
      linear_combination (l.map Prod.snd).sum * hgeom
    exact_mod_cast add_right_cancel h1
  rw [hXf] at hland
  have h := le_of_land_eq hflt hland hn
  have h' : (2 : ℤ) ^ w ≤ f n := by exact_mod_cast h
  rw [hfZ] at h'
  linarith

end PackedCheck

end Matveev

/-!
# The period check, in a form the kernel can evaluate

`check w M K c neg pos` is a `Bool` built from `ℕ` operations only, for the weights `−v` at `d`
(`(d, v) ∈ neg`) and `v` at `d` (`(d, v) ∈ pos`). If it is `true`, then
`c·[1 ≤ n < K] ≤ E(n)` for every `n < M` (`check_sound`), and `0 ≤ E(n)` for every `n`
(`check_nonneg`, by periodicity).

The theorems are about arbitrary lists, so that the elaborator never meets the large numbers; a
concrete check is evaluated with `decide +kernel`. Besides the bitwise test, `check` verifies that
the `d` divide `M`, that the weights are balanced, that the digits do not overflow, and the identity
(`hX` of `packed_sound`) that defines the packed number.
-/

open Finset

namespace Matveev

namespace PackedCheck

/-- `(B^M − 1)/(B^d − 1)`, `B = 2^{w+1}`. -/
def geo (w M d : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ w) M)) 1)
    (Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ w) d)) 1)

/-- `Σ v · geo d`. -/
def geoSum (w M : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun t r ↦ Nat.add (Nat.mul t.2 (geo w M t.1)) r) 0

/-- `Σ v · M/d`. -/
def quotSum (M : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun t r ↦ Nat.add (Nat.mul t.2 (Nat.div M t.1)) r) 0

/-- `Σ v`. -/
def valSum (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun t r ↦ Nat.add t.2 r) 0

/-- All the `d` are positive divisors of `M`. -/
def divs (M : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  l.foldr (fun t r ↦ and (and (Nat.ble 1 t.1) (Nat.beq (Nat.mod M t.1) 0)) r) true

/-- `B^M − 1`. -/
def top (w M : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ w) M)) 1

/-- `Σ_{n<M} 2^w B^n`. -/
def hi (w M : ℕ) : ℕ := Nat.mul (Nat.pow 2 w) (geo w M 1)

/-- `Σ_{1≤n<K} c B^n`. -/
def ind (w K c : ℕ) : ℕ := Nat.mul c (Nat.sub (geo w K 1) 1)

/-- The packed number. -/
def packed (w M K c : ℕ) (neg pos : List (ℕ × ℕ)) : ℕ :=
  Nat.sub (Nat.add (Nat.div (Nat.sub
    (Nat.add (geoSum w M neg) (Nat.mul (valSum neg) (top w M)))
    (Nat.add (geoSum w M pos) (Nat.mul (valSum pos) (top w M))))
      (Nat.sub (Nat.pow 2 (Nat.succ w)) 1)) (hi w M)) (ind w K c)

/-- The whole check, given the packed number `X`. -/
def checkAt (w M K c : ℕ) (neg pos : List (ℕ × ℕ)) (X : ℕ) : Bool :=
  and (and (and (divs M neg) (divs M pos)) (and (Nat.beq (quotSum M neg) (quotSum M pos))
    (and (Nat.ble (Nat.succ (Nat.add (Nat.add (valSum neg) (valSum pos)) c)) (Nat.pow 2 w))
      (and (Nat.ble 1 K) (Nat.ble K M)))))
  (and (Nat.beq
    (Nat.add (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ w)) 1) (Nat.add X (ind w K c)))
      (Nat.add (geoSum w M pos) (Nat.mul (valSum pos) (top w M))))
    (Nat.add (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ w)) 1) (hi w M))
      (Nat.add (geoSum w M neg) (Nat.mul (valSum neg) (top w M)))))
  (Nat.beq (Nat.land X (hi w M)) (hi w M)))

/-- The whole check. -/
def check (w M K c : ℕ) (neg pos : List (ℕ × ℕ)) : Bool :=
  checkAt w M K c neg pos (packed w M K c neg pos)

/-- The weights: `−v` for `neg`, `v` for `pos`. -/
def weights (neg pos : List (ℕ × ℕ)) : List (ℕ × ℤ) :=
  neg.map (fun t ↦ (t.1, -(t.2 : ℤ))) ++ pos.map fun t ↦ (t.1, (t.2 : ℤ))

lemma geo_eq (w : ℕ) {M d : ℕ} (hd : 0 < d) (h : d ∣ M) :
    geo w M d = ∑ j ∈ range (M / d), (2 ^ (w + 1)) ^ (d * j) := by
  obtain ⟨q, rfl⟩ := h
  have h2 : 2 ≤ (2 ^ (w + 1)) ^ d := by
    rw [← pow_mul]
    exact le_self_pow₀ (by norm_num) (Nat.mul_pos (Nat.succ_pos w) hd).ne'
  have e := Nat.geomSum_eq h2 q
  rw [Nat.mul_div_cancel_left q hd]
  simp only [pow_mul]
  rw [e]
  change (2 ^ ((w + 1) * (d * q)) - 1) / (2 ^ ((w + 1) * d) - 1) = _
  rw [pow_mul, pow_mul, pow_mul]

lemma divs_iff {M : ℕ} {l : List (ℕ × ℕ)} (h : divs M l = true) :
    ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [divs, List.foldr_cons, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨Nat.le_of_ble_eq_true h1, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)⟩
    · exact ih h3 s hs

lemma geoSum_eq (w : ℕ) {M : ℕ} {l : List (ℕ × ℕ)} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) :
    ((geoSum w M l : ℕ) : ℤ) = (l.map fun t ↦
      (t.2 : ℤ) * ∑ j ∈ range (M / t.1), ((2 : ℤ) ^ (w + 1)) ^ (t.1 * j)).sum := by
  induction l with
  | nil => simp [geoSum]
  | cons t l ih =>
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    obtain ⟨hd, hdvd⟩ := hl t List.mem_cons_self
    have e : geoSum w M (t :: l) = t.2 * geo w M t.1 + geoSum w M l := rfl
    rw [e, Nat.cast_add, Nat.cast_mul, h1, geo_eq w hd hdvd]
    simp

lemma quotSum_eq (M : ℕ) (l : List (ℕ × ℕ)) :
    ((quotSum M l : ℕ) : ℤ) = (l.map fun t ↦ (t.2 : ℤ) * ((M / t.1 : ℕ) : ℤ)).sum := by
  induction l with
  | nil => simp [quotSum]
  | cons t l ih =>
    have e : quotSum M (t :: l) = t.2 * (M / t.1) + quotSum M l := rfl
    rw [e, Nat.cast_add, Nat.cast_mul, ih]
    simp

lemma valSum_eq (l : List (ℕ × ℕ)) : ((valSum l : ℕ) : ℤ) = (l.map fun t ↦ (t.2 : ℤ)).sum := by
  induction l with
  | nil => simp [valSum]
  | cons t l ih =>
    have e : valSum (t :: l) = t.2 + valSum l := rfl
    rw [e, Nat.cast_add, ih]
    simp

lemma sum_map_neg' {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map fun t ↦ -f t).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Sums over the weights. -/
lemma sum_weights (neg pos : List (ℕ × ℕ)) (g : ℕ → ℤ) :
    ((weights neg pos).map fun t ↦ t.2 * g t.1).sum =
      (pos.map fun t ↦ (t.2 : ℤ) * g t.1).sum - (neg.map fun t ↦ (t.2 : ℤ) * g t.1).sum := by
  rw [weights, List.map_append, List.sum_append, List.map_map, List.map_map]
  have e : (neg.map ((fun t : ℕ × ℤ ↦ t.2 * g t.1) ∘ fun t ↦ (t.1, -(t.2 : ℤ)))).sum =
      -(neg.map fun t ↦ (t.2 : ℤ) * g t.1).sum := by
    rw [← sum_map_neg']
    congr 2
    funext t
    simp
  rw [e]
  simp only [Function.comp_def]
  ring

lemma checkAt_sound {w M K c : ℕ} {neg pos : List (ℕ × ℕ)} {X : ℕ}
    (h : checkAt w M K c neg pos X = true) :
    (∀ t ∈ weights neg pos, 0 < t.1 ∧ t.1 ∣ M) ∧
      ((weights neg pos).map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0 ∧ 0 < M ∧
      ∀ n < M, ((if 1 ≤ n ∧ n < K then c else 0 : ℕ) : ℤ) ≤ E (weights neg pos) n := by
  simp only [checkAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hn, hp⟩, hbal, hsize, hK1, hKM⟩, hX, hland⟩ := h
  replace hn := divs_iff hn
  replace hp := divs_iff hp
  replace hbal := Nat.eq_of_beq_eq_true hbal
  replace hsize := Nat.le_of_ble_eq_true hsize
  replace hK1 := Nat.le_of_ble_eq_true hK1
  replace hKM := Nat.le_of_ble_eq_true hKM
  replace hX := Nat.eq_of_beq_eq_true hX
  replace hland := Nat.eq_of_beq_eq_true hland
  have hM : 0 < M := by omega
  have hl : ∀ t ∈ weights neg pos, 0 < t.1 ∧ t.1 ∣ M := by
    intro t ht
    rw [weights, List.mem_append, List.mem_map, List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact hn s hs
    · exact hp s hs
  have hbal' : ((weights neg pos).map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0 := by
    rw [sum_weights neg pos fun d ↦ ((M / d : ℕ) : ℤ), ← quotSum_eq, ← quotSum_eq, hbal, sub_self]
  refine ⟨hl, hbal', hM, fun n hn' ↦ ?_⟩
  -- the size condition
  have habs : ((weights neg pos).map fun t ↦ |t.2|).sum = (valSum neg + valSum pos : ℕ) := by
    rw [weights, List.map_append, List.sum_append, List.map_map, List.map_map, Nat.cast_add,
      valSum_eq, valSum_eq]
    congr 1
    · congr 2; funext t; simp
    · congr 2; funext t; simp
  have hsum : ((weights neg pos).map Prod.snd).sum = (valSum pos : ℤ) - valSum neg := by
    have e := sum_weights neg pos fun _ ↦ 1
    simp only [mul_one] at e
    rw [valSum_eq, valSum_eq, ← e]
  set b : ℕ → ℕ := fun n ↦ if 1 ≤ n ∧ n < K then c else 0 with hb
  -- the packed constants
  have hB : 2 ≤ 2 ^ (w + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero w)
  have hgeo : ∀ N, geo w N 1 = ∑ j ∈ range N, (2 ^ (w + 1)) ^ j := fun N ↦ by
    have := geo_eq w one_pos (one_dvd N)
    simpa using this
  have hhi : hi w M = pack (2 ^ (w + 1)) M fun _ ↦ 2 ^ w := by
    change 2 ^ w * geo w M 1 = _
    rw [hgeo, pack, mul_sum]
  have hind : ind w K c = pack (2 ^ (w + 1)) M b := by
    change c * (geo w K 1 - 1) = _
    have h1 : pack (2 ^ (w + 1)) M b = ∑ n ∈ range K, b n * (2 ^ (w + 1)) ^ n := by
      rw [pack]
      refine (sum_subset (range_subset_range.mpr hKM) fun n _ hn ↦ ?_).symm
      have : ¬(1 ≤ n ∧ n < K) := fun h ↦ hn (mem_range.mpr h.2)
      simp [hb, this]
    rw [h1, hgeo]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hK1
    have e0 : b 0 = 0 := by simp [hb]
    rw [hk, sum_range_succ', sum_range_succ', pow_zero, Nat.add_sub_cancel, mul_sum, e0, zero_mul,
      add_zero]
    refine sum_congr rfl fun i hi ↦ ?_
    have : 1 ≤ i + 1 ∧ i + 1 < K := by have := mem_range.mp hi; omega
    simp only [hb]
    rw [ite_eq_left this]
  refine packed_sound (w := w) hM hl hbal' b (c := c) (fun n ↦ ?_) ?_ (X := X) ?_ ?_ hn'
  · simp only [hb]; split_ifs <;> omega
  · rw [habs]
    have hs : valSum neg + valSum pos + c < 2 ^ w := hsize
    exact_mod_cast hs
  · have h1 : (2 ^ (w + 1) - 1) * (X + ind w K c) + (geoSum w M pos + valSum pos * top w M) =
        (2 ^ (w + 1) - 1) * hi w M + (geoSum w M neg + valSum neg * top w M) := hX
    have ht : ((top w M : ℕ) : ℤ) = ((2 : ℤ) ^ (w + 1)) ^ M - 1 := by
      change ((2 ^ ((w + 1) * M) - 1 : ℕ) : ℤ) = _
      rw [Nat.cast_sub Nat.one_le_two_pow, ← pow_mul]
      push_cast
      ring
    have hZ := congrArg (fun x : ℕ ↦ (x : ℤ)) h1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ (w + 1)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, ht] at hZ
    have hS := sum_weights neg pos fun d ↦ ∑ j ∈ range (M / d), ((2 : ℤ) ^ (w + 1)) ^ (d * j)
    rw [← geoSum_eq w hn, ← geoSum_eq w hp] at hS
    rw [hS, hsum, ← hind, ← hhi]
    linear_combination hZ
  · rw [← hhi]; exact hland

/-- **Soundness of the period check** on one period. -/
theorem check_sound {w M K c : ℕ} {neg pos : List (ℕ × ℕ)} (h : check w M K c neg pos = true)
    {n : ℕ} (hn : n < M) :
    ((if 1 ≤ n ∧ n < K then c else 0 : ℕ) : ℤ) ≤ E (weights neg pos) n :=
  (checkAt_sound h).2.2.2 n hn

lemma E_mod {l : List (ℕ × ℤ)} {M : ℕ} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M)
    (hbal : (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0) (n : ℕ) :
    E l n = E l (n % M) := by
  have key : ∀ l : List (ℕ × ℤ), (∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) → E l n =
      E l (n % M) + (n / M : ℕ) * (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum := by
    intro l
    induction l with
    | nil => simp [E]
    | cons t l ih =>
      intro hl
      have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
      obtain ⟨hd, q, hq⟩ := hl t List.mem_cons_self
      have hMd : M / t.1 = q := by rw [hq]; exact Nat.mul_div_cancel_left q hd
      have e : n / t.1 = n % M / t.1 + n / M * q := by
        conv_lhs => rw [← Nat.mod_add_div n M]
        rw [show n % M + M * (n / M) = n % M + t.1 * (n / M * q) by
          conv_lhs => rw [show M * (n / M) = t.1 * q * (n / M) by rw [← hq]]
          ring]
        exact Nat.add_mul_div_left _ _ hd
      simp only [E, List.map_cons, List.sum_cons] at h1 ⊢
      rw [h1, hMd, e]
      push_cast
      ring
  rw [key l hl, hbal, mul_zero, add_zero]

/-- **Soundness of the period check** for every `n`. -/
theorem check_nonneg {w M K c : ℕ} {neg pos : List (ℕ × ℕ)} (h : check w M K c neg pos = true)
    (n : ℕ) : 0 ≤ E (weights neg pos) n := by
  obtain ⟨hl, hbal, hM, hE⟩ := checkAt_sound h
  rw [E_mod hl hbal]
  exact (Int.natCast_nonneg _).trans (hE _ (Nat.mod_lt n hM))

/-!
## Chunked period check

Verifies `b(i) ≤ E(a + i)` on a sub-block `[a, a + S)` using `S`-digit packed integers
and division-free binary-doubling geometric sums. This keeps peak memory tiny in external
verified kernels even for large periods such as `M = 360360`.
-/

/-- `∑_{j<m} (2^step)^j` computed by binary doubling (no `Nat.div` on big integers). -/
def geomPow2 : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, step, m =>
    match Nat.beq m 0 with
    | true => 0
    | false =>
      match Nat.beq m 1 with
      | true => 1
      | false =>
        let h := Nat.div m 2
        let s := geomPow2 fuel step h
        let sh := Nat.add s (Nat.mul s (Nat.pow 2 (Nat.mul step h)))
        match Nat.beq (Nat.mod m 2) 0 with
        | true => sh
        | false => Nat.add sh (Nat.pow 2 (Nat.mul step (Nat.mul 2 h)))

lemma geomPow2_eq : ∀ (fuel step m : ℕ), m < 2 ^ fuel →
    geomPow2 fuel step m = ∑ j ∈ range m, (2 ^ step) ^ j
  | 0, _, m, hm => by
    have : m = 0 := by omega
    subst this; simp [geomPow2]
  | fuel + 1, step, m, hm => by
    by_cases h0 : m = 0
    · subst h0; simp [geomPow2]
    by_cases h1 : m = 1
    · subst h1; simp [geomPow2]
    have hbeq0 : Nat.beq m 0 = false := by
      cases hb : Nat.beq m 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h0
    have hbeq1 : Nat.beq m 1 = false := by
      cases hb : Nat.beq m 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h1
    have hlt : m / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega
    have ih := geomPow2_eq fuel step (m / 2) hlt
    have hdoub : (∑ j ∈ range (m / 2), (2 ^ step) ^ j) +
        (∑ j ∈ range (m / 2), (2 ^ step) ^ j) * (2 ^ step) ^ (m / 2) =
        ∑ j ∈ range (2 * (m / 2)), (2 ^ step) ^ j := by
      rw [two_mul, sum_range_add, sum_mul]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [pow_add, mul_comm]
    have hpow1 : Nat.pow 2 (Nat.mul step (m / 2)) = (2 ^ step) ^ (m / 2) := by
      change 2 ^ (step * (m / 2)) = _; rw [pow_mul]
    have hpow2 : Nat.pow 2 (Nat.mul step (Nat.mul 2 (m / 2))) = (2 ^ step) ^ (2 * (m / 2)) := by
      change 2 ^ (step * (2 * (m / 2))) = _; rw [pow_mul]
    rw [geomPow2, hbeq0, hbeq1]
    dsimp only
    change (match Nat.beq (m % 2) 0 with
      | true => geomPow2 fuel step (m / 2) +
          geomPow2 fuel step (m / 2) * Nat.pow 2 (Nat.mul step (m / 2))
      | false => geomPow2 fuel step (m / 2) +
          geomPow2 fuel step (m / 2) * Nat.pow 2 (Nat.mul step (m / 2)) +
          Nat.pow 2 (Nat.mul step (Nat.mul 2 (m / 2)))) = _
    rw [ih, hpow1, hpow2, hdoub]
    by_cases he : m % 2 = 0
    · have hbe : Nat.beq (m % 2) 0 = true := by simp [he]
      rw [hbe]
      dsimp only
      rw [show 2 * (m / 2) = m by omega]
    · have hbe : Nat.beq (m % 2) 0 = false := by
        cases hb : Nat.beq (m % 2) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) he
      rw [hbe]
      dsimp only
      have hm_eq : m = 2 * (m / 2) + 1 := by omega
      conv_rhs => rw [hm_eq, sum_range_succ]

lemma floor_geom_shift (B : ℤ) {d : ℕ} (hd : 0 < d) (a : ℕ) :
    ∀ S : ℕ, 0 < S →
      (B - 1) * ∑ i ∈ range S, (((a + i) / d : ℕ) : ℤ) * B ^ i =
        ((a / d : ℕ) : ℤ) * (B ^ S - 1) +
        (((a % d + (S - 1)) / d : ℕ) : ℤ) * B ^ S -
        (if (a % d + (S - 1)) / d = 0 then 0
          else B ^ (d - a % d) * ∑ j ∈ range ((a % d + (S - 1)) / d), (B ^ d) ^ j) := by
  intro S hS
  induction S with
  | zero => omega
  | succ S ih =>
    cases S with
    | zero =>
      have hr : a % d < d := Nat.mod_lt a hd
      have hm : (a % d + 0) / d = 0 := Nat.div_eq_of_lt (by omega)
      simp; ring
    | succ k =>
      have hS' : 0 < k + 1 := Nat.succ_pos k
      have hprev := ih hS'
      rw [sum_range_succ, mul_add, hprev]
      set q0 := a / d
      set r0 := a % d
      set m0 := (r0 + k) / d
      set m1 := (r0 + (k + 1)) / d
      have hr0 : r0 < d := Nat.mod_lt a hd
      have hdiv : (a + (k + 1)) / d = q0 + m1 := by
        have ha : a = d * q0 + r0 := (Nat.div_add_mod a d).symm
        rw [show a + (k + 1) = r0 + (k + 1) + d * q0 by omega,
          Nat.add_mul_div_left _ _ hd, add_comm]
      rw [hdiv]
      have hsub1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hsub2 : k + 1 + 1 - 1 = k + 1 := Nat.add_sub_cancel (k + 1) 1
      rw [hsub1, hsub2]
      by_cases hdvd : d ∣ (r0 + (k + 1))
      · obtain ⟨t, ht⟩ := hdvd
        have htpos : 0 < t := by
          rcases Nat.eq_zero_or_pos t with rfl | hp
          · simp at ht
          · exact hp
        have hm1 : m1 = t := by
          dsimp [m1]; rw [ht, Nat.mul_div_cancel_left _ hd]
        have hm0 : m0 = t - 1 := by
          dsimp [m0]
          have hdt : d * t = d * (t - 1) + d := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega]
            rw [Nat.mul_add, mul_one]
          have hstep : r0 + k = d * (t - 1) + (d - 1) := by omega
          rw [hstep, add_comm, Nat.add_mul_div_left _ _ hd,
            Nat.div_eq_of_lt (by omega : d - 1 < d), zero_add]
        have hm1_succ : m1 = m0 + 1 := by omega
        have hk_eq : k + 1 = (d - r0) + d * m0 := by
          have h1 : d * (m0 + 1) = r0 + (k + 1) := by rw [← hm1_succ, hm1, ← ht]
          have h2 : d * m0 + d = r0 + (k + 1) := by linarith
          omega
        have hpow : B ^ (k + 1) = B ^ (d - r0) * (B ^ d) ^ m0 := by
          rw [hk_eq, pow_add, pow_mul]
        have hne : m1 ≠ 0 := by omega
        change (q0 : ℤ) * (B ^ (k + 1) - 1) + (m0 : ℤ) * B ^ (k + 1) -
            (if m0 = 0 then 0 else B ^ (d - r0) * ∑ j ∈ range m0, (B ^ d) ^ j) +
            (B - 1) * ((((q0 + m1 : ℕ) : ℤ)) * B ^ (k + 1)) =
          (q0 : ℤ) * (B ^ (k + 1 + 1) - 1) + (m1 : ℤ) * B ^ (k + 1 + 1) -
            (if m1 = 0 then 0 else B ^ (d - r0) * ∑ j ∈ range m1, (B ^ d) ^ j)
        rw [ite_eq_right hne, hm1_succ, sum_range_succ, mul_add, ← hpow, pow_succ]
        by_cases hm0z : m0 = 0
        · rw [hm0z]; simp; ring
        · rw [ite_eq_right hm0z]; push_cast; ring
      · have hm_eq : m1 = m0 := by
          dsimp [m1, m0]
          have hrem : (r0 + (k + 1)) % d ≠ 0 := fun h ↦ hdvd (Nat.dvd_of_mod_eq_zero h)
          have h1 := Nat.div_add_mod (r0 + (k + 1)) d
          have h2 := Nat.div_add_mod (r0 + k) d
          have hlt1 := Nat.mod_lt (r0 + (k + 1)) hd
          have hlt2 := Nat.mod_lt (r0 + k) hd
          have : d * ((r0 + (k + 1)) / d) < d * ((r0 + k) / d + 1) := by
            rw [Nat.mul_succ]; omega
          have hle1 : (r0 + (k + 1)) / d ≤ (r0 + k) / d :=
            Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left hd).mp this)
          have hle2 : (r0 + k) / d ≤ (r0 + (k + 1)) / d := Nat.div_le_div_right (by omega)
          omega
        change (q0 : ℤ) * (B ^ (k + 1) - 1) + (m0 : ℤ) * B ^ (k + 1) -
            (if m0 = 0 then 0 else B ^ (d - r0) * ∑ j ∈ range m0, (B ^ d) ^ j) +
            (B - 1) * ((((q0 + m1 : ℕ) : ℤ)) * B ^ (k + 1)) =
          (q0 : ℤ) * (B ^ (k + 1 + 1) - 1) + (m1 : ℤ) * B ^ (k + 1 + 1) -
            (if m1 = 0 then 0 else B ^ (d - r0) * ∑ j ∈ range m1, (B ^ d) ^ j)
        rw [hm_eq, pow_succ]
        push_cast
        ring

def addPosBlk (S a BS BS1 : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (d, v) :: rest, acc =>
    let q0 := Nat.div a d
    let r0 := Nat.mod a d
    let m := Nat.div (Nat.add r0 (Nat.sub S 1)) d
    let p := Nat.add (Nat.mul q0 BS1) (Nat.mul m BS)
    addPosBlk S a BS BS1 rest (Nat.add acc (Nat.mul v p))

def addNegBlk (fuel w1 S a : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (d, v) :: rest, acc =>
    let r0 := Nat.mod a d
    let m := Nat.div (Nat.add r0 (Nat.sub S 1)) d
    let n :=
      match Nat.beq m 0 with
      | true => 0
      | false =>
        Nat.mul (geomPow2 fuel (Nat.mul w1 d) m) (Nat.pow 2 (Nat.mul w1 (Nat.sub d r0)))
    addNegBlk fuel w1 S a rest (Nat.add acc (Nat.mul v n))

lemma addPosBlk_eq (w S a : ℕ) (l : List (ℕ × ℕ)) (acc : ℕ) :
    ((addPosBlk S a (Nat.pow 2 (Nat.mul (Nat.succ w) S))
      (Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ w) S)) 1) l acc : ℕ) : ℤ) =
      (acc : ℤ) + (l.map fun t ↦ (t.2 : ℤ) * (((a / t.1 : ℕ) : ℤ) * (((2 : ℤ) ^ (w + 1)) ^ S - 1) +
        (((a % t.1 + (S - 1)) / t.1 : ℕ) : ℤ) * ((2 : ℤ) ^ (w + 1)) ^ S)).sum := by
  induction l generalizing acc with
  | nil => simp [addPosBlk]
  | cons t l ih =>
    rcases t with ⟨d, v⟩
    simp only [addPosBlk, List.map_cons, List.sum_cons]
    rw [ih]
    have hBS : ((Nat.pow 2 (Nat.mul (Nat.succ w) S) : ℕ) : ℤ) = ((2 : ℤ) ^ (w + 1)) ^ S := by
      change ((2 ^ ((w + 1) * S) : ℕ) : ℤ) = _
      rw [pow_mul]; push_cast; rfl
    have hBS1 : ((Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ w) S)) 1 : ℕ) : ℤ) =
        ((2 : ℤ) ^ (w + 1)) ^ S - 1 := by
      change ((2 ^ ((w + 1) * S) - 1 : ℕ) : ℤ) = _
      rw [Nat.cast_sub Nat.one_le_two_pow, ← pow_mul]; push_cast; rfl
    change ((acc + v * (a / d * (Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ w) S)) 1) +
      (a % d + (S - 1)) / d * Nat.pow 2 (Nat.mul (Nat.succ w) S)) : ℕ) : ℤ) + _ = _
    push_cast [hBS, hBS1]
    ring

lemma addNegBlk_eq (fuel w S a : ℕ) (hfuel : S < 2 ^ fuel)
    (l : List (ℕ × ℕ)) (hl : ∀ t ∈ l, 0 < t.1) (acc : ℕ) :
    ((addNegBlk fuel (Nat.succ w) S a l acc : ℕ) : ℤ) =
      (acc : ℤ) + (l.map fun t ↦ (t.2 : ℤ) *
        (if (a % t.1 + (S - 1)) / t.1 = 0 then 0
          else ((2 : ℤ) ^ (w + 1)) ^ (t.1 - a % t.1) *
            ∑ j ∈ range ((a % t.1 + (S - 1)) / t.1), (((2 : ℤ) ^ (w + 1)) ^ t.1) ^ j)).sum := by
  induction l generalizing acc with
  | nil => simp [addNegBlk]
  | cons t l ih =>
    rcases t with ⟨d, v⟩
    have hd : 0 < d := hl (d, v) List.mem_cons_self
    have hl' : ∀ s ∈ l, 0 < s.1 := fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    simp only [addNegBlk, List.map_cons, List.sum_cons]
    rw [ih hl']
    set r0 := a % d
    set m := (r0 + (S - 1)) / d
    have hm_lt : m < 2 ^ fuel := by
      have hr0 : r0 < d := Nat.mod_lt a hd
      by_cases hS0 : S = 0
      · subst hS0
        have : m = 0 := Nat.div_eq_of_lt (by omega)
        omega
      · have hS1 : 1 ≤ S := by omega
        have hd1 : 1 ≤ d := hd
        have hlt : r0 + (S - 1) < d * S := by
          have : d + S ≤ d * S + 1 := by nlinarith
          omega
        have hltS : m < S := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact hlt)
        omega
    have hterm : ((match Nat.beq m 0 with
        | true => 0
        | false => Nat.mul (geomPow2 fuel (Nat.mul (Nat.succ w) d) m)
            (Nat.pow 2 (Nat.mul (Nat.succ w) (Nat.sub d r0))) : ℕ) : ℤ) =
        if m = 0 then 0
        else ((2 : ℤ) ^ (w + 1)) ^ (d - r0) * ∑ j ∈ range m, (((2 : ℤ) ^ (w + 1)) ^ d) ^ j := by
      by_cases hm0 : m = 0
      · simp [hm0]
      · have hbm : Nat.beq m 0 = false := by
          cases hb : Nat.beq m 0
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) hm0
        rw [hbm, ite_eq_right hm0]
        dsimp only
        change ((geomPow2 fuel ((w + 1) * d) m * 2 ^ ((w + 1) * (d - r0)) : ℕ) : ℤ) = _
        rw [geomPow2_eq fuel ((w + 1) * d) m hm_lt]
        push_cast
        rw [mul_comm]
        congr 1
        · rw [pow_mul]
        · refine sum_congr rfl fun j _ ↦ ?_
          rw [pow_mul]
    change ((acc + v * (match Nat.beq m 0 with
      | true => 0
      | false => Nat.mul (geomPow2 fuel (Nat.mul (Nat.succ w) d) m)
          (Nat.pow 2 (Nat.mul (Nat.succ w) (Nat.sub d r0)))) : ℕ) : ℤ) + _ = _
    rw [Nat.cast_add, Nat.cast_mul, hterm]
    ring

def checkBlockPre (fuel w S B1 BS BS1 hi ind a : ℕ) (neg pos : List (ℕ × ℕ)) : Bool :=
  let w1 := Nat.succ w
  let lhs := addNegBlk fuel w1 S a neg (addPosBlk S a BS BS1 pos (Nat.mul B1 hi))
  let rhs := addPosBlk S a BS BS1 neg (addNegBlk fuel w1 S a pos (Nat.mul B1 ind))
  let X := Nat.div (Nat.sub lhs rhs) B1
  and (Nat.beq (Nat.add (Nat.mul B1 X) rhs) lhs) (Nat.beq (Nat.land X hi) hi)

def checkBlock (fuel w S a k0 c : ℕ) (neg pos : List (ℕ × ℕ)) : Bool :=
  let w1 := Nat.succ w
  let B1 := Nat.sub (Nat.pow 2 w1) 1
  let BS := Nat.pow 2 (Nat.mul w1 S)
  let BS1 := Nat.sub BS 1
  let hi := Nat.mul (Nat.pow 2 w) (Nat.div BS1 B1)
  let ind := Nat.mul c (Nat.div (Nat.sub BS (Nat.pow 2 (Nat.mul w1 k0))) B1)
  checkBlockPre fuel w S B1 BS BS1 hi ind a neg pos

def checkManyPre (fuel w S B1 BS BS1 hi ind : ℕ) (neg pos : List (ℕ × ℕ)) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k + 1 =>
    match checkBlockPre fuel w S B1 BS BS1 hi ind a neg pos with
    | false => false
    | true => checkManyPre fuel w S B1 BS BS1 hi ind neg pos (Nat.add a S) k

def checkMany (fuel w S a k c : ℕ) (neg pos : List (ℕ × ℕ)) : Bool :=
  let w1 := Nat.succ w
  let B1 := Nat.sub (Nat.pow 2 w1) 1
  let BS := Nat.pow 2 (Nat.mul w1 S)
  let BS1 := Nat.sub BS 1
  let hi := Nat.mul (Nat.pow 2 w) (Nat.div BS1 B1)
  let ind := Nat.mul c (Nat.div BS1 B1)
  checkManyPre fuel w S B1 BS BS1 hi ind neg pos a k

lemma checkBlock_sound {fuel w M S a k0 c : ℕ} {neg pos : List (ℕ × ℕ)}
    (hM : 0 < M) (hS : 0 < S) (hfuel : S < 2 ^ fuel) (hk0 : k0 ≤ S)
    (hl : ∀ t ∈ weights neg pos, 0 < t.1 ∧ t.1 ∣ M)
    (hbal : ((weights neg pos).map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0)
    (hsize : valSum neg + valSum pos + c < 2 ^ w)
    (h : checkBlock fuel w S a k0 c neg pos = true) :
    ∀ i < S, ((if k0 ≤ i then c else 0 : ℕ) : ℤ) ≤ E (weights neg pos) (a + i) := by
  have hpos_d : ∀ t ∈ pos, 0 < t.1 := fun t ht ↦
    (hl (t.1, (t.2 : ℤ)) (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨t, ht, rfl⟩)))).1
  have hneg_d : ∀ t ∈ neg, 0 < t.1 := fun t ht ↦
    (hl (t.1, -(t.2 : ℤ)) (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨t, ht, rfl⟩)))).1
  unfold checkBlock checkBlockPre at h
  simp only [Bool.and_eq_true] at h
  have hXeq := Nat.eq_of_beq_eq_true h.1
  have hland := Nat.eq_of_beq_eq_true h.2
  set w1 := Nat.succ w
  set B1 := Nat.sub (Nat.pow 2 w1) 1
  set BS := Nat.pow 2 (Nat.mul w1 S)
  set BS1 := Nat.sub BS 1
  set hiV := Nat.mul (Nat.pow 2 w) (Nat.div BS1 B1)
  set indV := Nat.mul c (Nat.div (Nat.sub BS (Nat.pow 2 (Nat.mul w1 k0))) B1)
  set lhs := addNegBlk fuel w1 S a neg (addPosBlk S a BS BS1 pos (Nat.mul B1 hiV))
  set rhs := addPosBlk S a BS BS1 neg (addNegBlk fuel w1 S a pos (Nat.mul B1 indV))
  set X := Nat.div (Nat.sub lhs rhs) B1
  set B : ℤ := (2 : ℤ) ^ (w + 1)
  set b : ℕ → ℕ := fun i ↦ if k0 ≤ i then c else 0
  have habs : ((weights neg pos).map fun t ↦ |t.2|).sum = (valSum neg + valSum pos : ℕ) := by
    rw [weights, List.map_append, List.sum_append, List.map_map, List.map_map, Nat.cast_add,
      valSum_eq, valSum_eq]
    congr 1 <;> (congr 2; funext t; simp)
  have hE := fun n ↦ abs_E_le hM hl hbal n
  have hpos_f : ∀ i, 0 ≤ E (weights neg pos) (a + i) + 2 ^ w - b i := fun i ↦ by
    have h1 := (abs_le.mp (hE (a + i))).1
    have h2 : (b i : ℤ) ≤ c := by dsimp [b]; split_ifs <;> omega
    have h3 : (valSum neg + valSum pos + c : ℤ) < 2 ^ w := by exact_mod_cast hsize
    rw [habs] at h1; push_cast at h1; linarith
  set f : ℕ → ℕ := fun i ↦ (E (weights neg pos) (a + i) + 2 ^ w - b i).toNat
  have hfZ : ∀ i, (f i : ℤ) = E (weights neg pos) (a + i) + 2 ^ w - b i := fun i ↦
    Int.toNat_of_nonneg (hpos_f i)
  have hflt : ∀ i < S, f i < 2 ^ (w + 1) := fun i _ ↦ by
    have h1 := (abs_le.mp (hE (a + i))).2
    have h2 : (0 : ℤ) ≤ b i := Int.natCast_nonneg _
    have h3 : (valSum neg + valSum pos + c : ℤ) < 2 ^ w := by exact_mod_cast hsize
    rw [habs] at h1; push_cast at h1
    have h4 : (f i : ℤ) < 2 ^ (w + 1) := by rw [hfZ, pow_succ]; linarith
    exact_mod_cast h4
  have hB2 : 2 ≤ 2 ^ (w + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero w)
  have hgeoN : ∀ N, Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w1 N)) 1) B1 =
      ∑ j ∈ range N, (2 ^ (w + 1)) ^ j := fun N ↦ by
    have := geo_eq w one_pos (one_dvd N)
    simpa [geo, w1, B1] using this
  have hhi : hiV = pack (2 ^ (w + 1)) S fun _ ↦ 2 ^ w := by
    change 2 ^ w * Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w1 S)) 1) B1 = _
    rw [hgeoN S, pack, mul_sum]
  have hind : indV = pack (2 ^ (w + 1)) S b := by
    have hsub : Nat.div (Nat.sub BS (Nat.pow 2 (Nat.mul w1 k0))) B1 =
        ∑ i ∈ range S, if k0 ≤ i then (2 ^ (w + 1)) ^ i else 0 := by
      have hpow_le : (2 ^ (w + 1)) ^ k0 ≤ (2 ^ (w + 1)) ^ S :=
        Nat.pow_le_pow_right (by omega) hk0
      have hpart : (∑ i ∈ range S, if k0 ≤ i then (2 ^ (w + 1)) ^ i else 0) +
          ∑ i ∈ range k0, (2 ^ (w + 1)) ^ i = ∑ i ∈ range S, (2 ^ (w + 1)) ^ i := by
        have hs1 : ∑ i ∈ range S, (if k0 ≤ i then (2 ^ (w + 1)) ^ i else 0) +
            ∑ i ∈ range S, (if k0 ≤ i then 0 else (2 ^ (w + 1)) ^ i) =
            ∑ i ∈ range S, (2 ^ (w + 1)) ^ i := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ by split_ifs <;> simp
        have hs2 : ∑ i ∈ range S, (if k0 ≤ i then 0 else (2 ^ (w + 1)) ^ i) =
            ∑ i ∈ range k0, (2 ^ (w + 1)) ^ i := by
          rw [← sum_filter_not_add_sum_filter (range S) (fun i ↦ k0 ≤ i)]
          have hf1 : (range S).filter (fun i ↦ ¬k0 ≤ i) = range k0 := by
            ext i; simp only [mem_filter, mem_range]; omega
          rw [hf1]
          have hz : ∑ i ∈ (range S).filter (fun i ↦ k0 ≤ i),
              (if k0 ≤ i then 0 else (2 ^ (w + 1)) ^ i) = 0 :=
            sum_eq_zero fun i hi ↦ by simp [(mem_filter.mp hi).2]
          rw [hz, add_zero]
          refine sum_congr rfl fun i hi ↦ by
            have : ¬k0 ≤ i := by have := mem_range.mp hi; omega
            simp [this]
        linarith
      have hmulZ : (B - 1) * ((∑ i ∈ range S, if k0 ≤ i then (2 ^ (w + 1)) ^ i else 0 : ℕ) : ℤ) =
          B ^ S - B ^ k0 := by
        have hgS : (∑ i ∈ range S, B ^ i) * (B - 1) = B ^ S - 1 := geom_sum_mul B S
        have hgk : (∑ i ∈ range k0, B ^ i) * (B - 1) = B ^ k0 - 1 := geom_sum_mul B k0
        have hpZ : ((∑ i ∈ range S, if k0 ≤ i then (2 ^ (w + 1)) ^ i else 0 : ℕ) : ℤ) +
            ∑ i ∈ range k0, B ^ i = ∑ i ∈ range S, B ^ i := by
          have := congrArg (fun x : ℕ ↦ (x : ℤ)) hpart
          push_cast [B] at this ⊢
          exact this
        linear_combination hgS - hgk + (B - 1) * hpZ
      have hmul : (2 ^ (w + 1) - 1) * (∑ i ∈ range S, if k0 ≤ i then (2 ^ (w + 1)) ^ i else 0) =
          (2 ^ (w + 1)) ^ S - (2 ^ (w + 1)) ^ k0 := by
        have h1 : (((2 ^ (w + 1) - 1) * (∑ i ∈ range S, if k0 ≤ i then (2 ^ (w + 1)) ^ i else 0) : ℕ) : ℤ) =
            (((2 ^ (w + 1)) ^ S - (2 ^ (w + 1)) ^ k0 : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ (w + 1)), Nat.cast_sub hpow_le]
          push_cast [B] at hmulZ ⊢
          exact hmulZ
        exact_mod_cast h1
      have hBS_eq : BS = (2 ^ (w + 1)) ^ S := by change 2 ^ ((w + 1) * S) = _; rw [pow_mul]
      have hBk_eq : Nat.pow 2 (Nat.mul w1 k0) = (2 ^ (w + 1)) ^ k0 := by
        change 2 ^ ((w + 1) * k0) = _; rw [pow_mul]
      have hB1_eq : B1 = 2 ^ (w + 1) - 1 := rfl
      change Nat.div (BS - Nat.pow 2 (Nat.mul w1 k0)) B1 = _
      rw [hBS_eq, hBk_eq, hB1_eq, ← hmul]
      exact Nat.mul_div_cancel_left _ (by omega)
    change c * Nat.div (Nat.sub BS (Nat.pow 2 (Nat.mul w1 k0))) B1 = _
    rw [hsub, pack, mul_sum]
    refine sum_congr rfl fun i _ ↦ by dsimp [b]; split_ifs <;> ring
  have hE_sum : (B - 1) * ∑ i ∈ range S, E (weights neg pos) (a + i) * B ^ i =
      ((pos.map fun t ↦ (t.2 : ℤ) * (((a / t.1 : ℕ) : ℤ) * (B ^ S - 1) +
        (((a % t.1 + (S - 1)) / t.1 : ℕ) : ℤ) * B ^ S)).sum +
       (neg.map fun t ↦ (t.2 : ℤ) * (if (a % t.1 + (S - 1)) / t.1 = 0 then 0
        else B ^ (t.1 - a % t.1) * ∑ j ∈ range ((a % t.1 + (S - 1)) / t.1), (B ^ t.1) ^ j)).sum) -
      ((neg.map fun t ↦ (t.2 : ℤ) * (((a / t.1 : ℕ) : ℤ) * (B ^ S - 1) +
        (((a % t.1 + (S - 1)) / t.1 : ℕ) : ℤ) * B ^ S)).sum +
       (pos.map fun t ↦ (t.2 : ℤ) * (if (a % t.1 + (S - 1)) / t.1 = 0 then 0
        else B ^ (t.1 - a % t.1) * ∑ j ∈ range ((a % t.1 + (S - 1)) / t.1), (B ^ t.1) ^ j)).sum) := by
    have hlist : ∀ l : List (ℕ × ℕ), (∀ t ∈ l, 0 < t.1) →
        (B - 1) * ∑ i ∈ range S, (l.map fun t ↦ (t.2 : ℤ) * (((a + i) / t.1 : ℕ) : ℤ)).sum * B ^ i =
        (l.map fun t ↦ (t.2 : ℤ) * (((a / t.1 : ℕ) : ℤ) * (B ^ S - 1) +
          (((a % t.1 + (S - 1)) / t.1 : ℕ) : ℤ) * B ^ S)).sum -
        (l.map fun t ↦ (t.2 : ℤ) * (if (a % t.1 + (S - 1)) / t.1 = 0 then 0
          else B ^ (t.1 - a % t.1) * ∑ j ∈ range ((a % t.1 + (S - 1)) / t.1), (B ^ t.1) ^ j)).sum := by
      intro l hl'
      induction l with
      | nil => simp
      | cons t l ih =>
        have hd := hl' t List.mem_cons_self
        have ih' := ih fun s hs ↦ hl' s (List.mem_cons_of_mem _ hs)
        have hfg := floor_geom_shift B hd a S hS
        have hstep : ∑ i ∈ range S, ((t :: l).map fun s ↦ (s.2 : ℤ) * (((a + i) / s.1 : ℕ) : ℤ)).sum * B ^ i =
            (t.2 : ℤ) * ∑ i ∈ range S, (((a + i) / t.1 : ℕ) : ℤ) * B ^ i +
            ∑ i ∈ range S, (l.map fun s ↦ (s.2 : ℤ) * (((a + i) / s.1 : ℕ) : ℤ)).sum * B ^ i := by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun i _ ↦ by simp only [List.map_cons, List.sum_cons]; ring
        rw [hstep, mul_add, mul_left_comm, hfg, ih']
        simp only [List.map_cons, List.sum_cons]
        ring
    have hsplit : ∑ i ∈ range S, E (weights neg pos) (a + i) * B ^ i =
        (∑ i ∈ range S, (pos.map fun t ↦ (t.2 : ℤ) * (((a + i) / t.1 : ℕ) : ℤ)).sum * B ^ i) -
        (∑ i ∈ range S, (neg.map fun t ↦ (t.2 : ℤ) * (((a + i) / t.1 : ℕ) : ℤ)).sum * B ^ i) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      have he := sum_weights neg pos fun d ↦ (((a + i) / d : ℕ) : ℤ)
      change E (weights neg pos) (a + i) * B ^ i = _
      unfold E
      rw [he]; ring
    rw [hsplit, mul_sub, hlist pos hpos_d, hlist neg hneg_d]
    ring
  have hB1Z : ((B1 : ℕ) : ℤ) = B - 1 := by
    change ((2 ^ (w + 1) - 1 : ℕ) : ℤ) = _
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
  have hlhsZ : (lhs : ℤ) = (B - 1) * (hiV : ℤ) +
      (pos.map fun t ↦ (t.2 : ℤ) * (((a / t.1 : ℕ) : ℤ) * (B ^ S - 1) +
        (((a % t.1 + (S - 1)) / t.1 : ℕ) : ℤ) * B ^ S)).sum +
      (neg.map fun t ↦ (t.2 : ℤ) * (if (a % t.1 + (S - 1)) / t.1 = 0 then 0
        else B ^ (t.1 - a % t.1) * ∑ j ∈ range ((a % t.1 + (S - 1)) / t.1), (B ^ t.1) ^ j)).sum := by
    dsimp only [lhs, B]
    rw [addNegBlk_eq fuel w S a hfuel neg hneg_d, addPosBlk_eq w S a pos]
    change ((B1 * hiV : ℕ) : ℤ) + _ + _ = _
    rw [Nat.cast_mul, hB1Z]
  have hrhsZ : (rhs : ℤ) = (B - 1) * (indV : ℤ) +
      (pos.map fun t ↦ (t.2 : ℤ) * (if (a % t.1 + (S - 1)) / t.1 = 0 then 0
        else B ^ (t.1 - a % t.1) * ∑ j ∈ range ((a % t.1 + (S - 1)) / t.1), (B ^ t.1) ^ j)).sum +
      (neg.map fun t ↦ (t.2 : ℤ) * (((a / t.1 : ℕ) : ℤ) * (B ^ S - 1) +
        (((a % t.1 + (S - 1)) / t.1 : ℕ) : ℤ) * B ^ S)).sum := by
    dsimp only [rhs, B]
    rw [addPosBlk_eq w S a neg, addNegBlk_eq fuel w S a hfuel pos hpos_d]
    change ((B1 * indV : ℕ) : ℤ) + _ + _ = _
    rw [Nat.cast_mul, hB1Z]
  have hcast : ∀ g : ℕ → ℕ, ((pack (2 ^ (w + 1)) S g : ℕ) : ℤ) =
      ∑ i ∈ range S, (g i : ℤ) * B ^ i := fun g ↦ by simp [pack, B]
  have hB1ne : B - 1 ≠ 0 := by
    have : (2 : ℤ) ^ 1 ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hXZ : (B - 1) * (X : ℤ) + (rhs : ℤ) = (lhs : ℤ) := by
    have hZ := congrArg (fun x : ℕ ↦ (x : ℤ)) hXeq
    change ((B1 * X + rhs : ℕ) : ℤ) = (lhs : ℤ) at hZ
    rw [Nat.cast_add, Nat.cast_mul, hB1Z] at hZ
    exact hZ
  have hXf : X = pack (2 ^ (w + 1)) S f := by
    have h1 : (X : ℤ) = (pack (2 ^ (w + 1)) S f : ℤ) := by
      apply mul_left_cancel₀ hB1ne
      rw [hcast f]
      have hpack : ∑ i ∈ range S, (f i : ℤ) * B ^ i =
          (∑ i ∈ range S, E (weights neg pos) (a + i) * B ^ i) +
          ((pack (2 ^ (w + 1)) S fun _ ↦ 2 ^ w : ℕ) : ℤ) -
          ((pack (2 ^ (w + 1)) S b : ℕ) : ℤ) := by
        rw [hcast, hcast, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ by rw [hfZ]; push_cast; ring
      rw [hpack, mul_sub, mul_add, hE_sum, ← hhi, ← hind]
      linarith [hXZ, hlhsZ, hrhsZ]
    exact_mod_cast h1
  rw [hXf, hhi] at hland
  intro i hi
  have hle := le_of_land_eq hflt hland hi
  have h' : (2 : ℤ) ^ w ≤ f i := by exact_mod_cast hle
  rw [hfZ] at h'
  linarith

lemma checkMany_sound {fuel w M S a k c : ℕ} {neg pos : List (ℕ × ℕ)}
    (hM : 0 < M) (hS : 0 < S) (hfuel : S < 2 ^ fuel)
    (hl : ∀ t ∈ weights neg pos, 0 < t.1 ∧ t.1 ∣ M)
    (hbal : ((weights neg pos).map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0)
    (hsize : valSum neg + valSum pos + c < 2 ^ w)
    (h : checkMany fuel w S a k c neg pos = true) :
    ∀ i < k * S, (c : ℤ) ≤ E (weights neg pos) (a + i) := by
  unfold checkMany at h
  induction k generalizing a with
  | zero => intro i hi; simp at hi
  | succ k ih =>
    simp only [checkManyPre] at h
    split at h
    · contradiction
    · rename_i hblk
      have hblk' : checkBlock fuel w S a 0 c neg pos = true := by
        unfold checkBlock
        have h0 : Nat.pow 2 (Nat.mul (Nat.succ w) 0) = 1 := by simp
        simpa [h0] using hblk
      have hfirst := checkBlock_sound hM hS hfuel (Nat.zero_le S) hl hbal hsize hblk'
      have hrest := ih h
      intro i hi
      by_cases hiS : i < S
      · simpa using hfirst i hiS
      · have h2 := hrest (i - S) (by rw [Nat.succ_mul] at hi; omega)
        have hadd : Nat.add a S + (i - S) = a + i := by change a + S + (i - S) = a + i; omega
        rwa [hadd] at h2

end PackedCheck

end Matveev

