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

end PackedCheck

end Matveev

