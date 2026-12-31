/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FuzzyLogic.Residuum

/-!
# The sorites paradox with degrees

Let `a i` be the degree to which `i` grains make a heap. The premises of the sorites are that `n`
grains make a heap and that, for each `i < n`, if `i + 1` grains make a heap then so do `i` grains.
The conclusion is that no grains make a heap.

* `sorites_bound`: the conclusion is at least as true as the conjunction of all premises.
* `lukasiewicz_sorites`: with the Łukasiewicz t-norm the first premise can be fully true, each
  conditional true to the degree `1 - 1/n`, and the conclusion fully false.
* `exists_residuum_eq_zero`: with a left-continuous t-norm without zero divisors, for example the
  Gödel or the product t-norm, this is impossible. If the first premise is fully true and the
  conclusion fully false, then one of the conditionals is fully false.
* `iterate_lukasiewicz`: `k` premises of degree `1 - 1/n` together have the degree `1 - k/n`.

## References

* J. A. Goguen, *The logic of inexact concepts*, Synthese 19 (1969)
-/

@[expose] public section

namespace FuzzyLogic

open unitInterval TNorm

/-- The conjunction of the first `n` members of a sequence of degrees. -/
def TNorm.iterate (T : TNorm) (f : ℕ → I) : ℕ → I
  | 0 => 1
  | n + 1 => T (f n) (T.iterate f n)

variable {T : TNorm}

/-- **The sorites as a valid argument.** The conjunction of the conditionals `a (i + 1) ⇒ a i` for
`i < n` and of `a n` is at most as true as `a 0`. -/
theorem sorites_bound (hT : T.LeftContinuous) (a : ℕ → I) (n : ℕ) :
    T (T.iterate (fun i => T.residuum (a (i + 1)) (a i)) n) (a n) ≤ a 0 := by
  induction n with
  | zero => exact (T.left_one _).le
  | succ n ih =>
    refine le_trans ?_ ih
    rw [TNorm.iterate, T.comm (T.residuum _ _), T.assoc, T.comm (T.residuum _ _)]
    exact T.mono le_rfl (hT.mul_residuum_le _ _)

/-- Without zero divisors, a sorites from `1` to `0` has a conditional that is fully false. -/
theorem exists_residuum_eq_zero (hT : T.LeftContinuous)
    (hz : ∀ x y, T x y = 0 → x = 0 ∨ y = 0) {a : ℕ → I} {n : ℕ} (h1 : a n = 1) (h0 : a 0 = 0) :
    ∃ i < n, T.residuum (a (i + 1)) (a i) = 0 := by
  by_contra! hne
  have hit : ∀ m ≤ n, T.iterate (fun i => T.residuum (a (i + 1)) (a i)) m ≠ 0 := by
    intro m hm
    induction m with
    | zero => exact one_ne_zero
    | succ m ih => exact fun h => (hz _ _ h).elim (hne m hm) (ih (Nat.le_of_succ_le hm))
  have := sorites_bound hT a n
  rw [h1, T.right_one, h0] at this
  exact hit n le_rfl (le_antisymm this nonneg')

/-- The degree to which `i` grains make a heap, if `n` grains surely do and each grain counts the
same: `i / n`, at most `1`. -/
noncomputable def heap (n i : ℕ) : I :=
  ⟨min 1 (i / n), le_min zero_le_one (by positivity), min_le_left _ _⟩

theorem heap_self {n : ℕ} (hn : n ≠ 0) : heap n n = 1 :=
  Subtype.ext (by simp [heap, hn])

theorem heap_zero (n : ℕ) : heap n 0 = 0 :=
  Subtype.ext (by simp [heap])

/-- **The sorites in Łukasiewicz logic.** With `heap n` the first premise is fully true, each of the
`n` conditionals has the degree `1 - 1/n`, and the conclusion is fully false. -/
theorem lukasiewicz_sorites {n : ℕ} (hn : n ≠ 0) : heap n n = 1 ∧ heap n 0 = 0 ∧
    ∀ i < n, (lukasiewicz.residuum (heap n (i + 1)) (heap n i) : ℝ) = 1 - 1 / n := by
  refine ⟨heap_self hn, heap_zero n, fun i hi => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h1 : ((i + 1 : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hi)
  have h2 : (i : ℝ) / n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hi.le)
  rw [coe_residuum_lukasiewicz]
  simp only [heap]
  rw [min_eq_right h1, min_eq_right h2]
  have h3 : (1 - ((i + 1 : ℕ) : ℝ) / n + i / n) = 1 - 1 / n := by
    push_cast; ring
  rw [h3, min_eq_right (by linarith [one_div_pos.mpr hn'])]

/-- In Łukasiewicz logic small errors add up: `k` premises of degree `1 - 1/n` have together the
degree `1 - k/n`. -/
theorem iterate_lukasiewicz {n : ℕ} (c : I) (hc : (c : ℝ) = 1 - 1 / n) {k : ℕ} (hk : k ≤ n) :
    (lukasiewicz.iterate (fun _ => c) k : ℝ) = 1 - k / n := by
  induction k with
  | zero => simp [TNorm.iterate]
  | succ k ih =>
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_lt_of_le k.succ_pos hk
    have h1 : ((k + 1 : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hk)
    rw [TNorm.iterate, coe_lukasiewicz, hc, ih (Nat.le_of_succ_le hk)]
    push_cast at h1 ⊢
    rw [max_eq_right (by rw [add_div] at h1; linarith)]
    ring

/-- With the minimum, repeating a premise costs nothing. -/
theorem iterate_godel (c : I) {k : ℕ} (hk : k ≠ 0) : godel.iterate (fun _ => c) k = c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  induction k with
  | zero => exact godel.right_one c
  | succ k ih =>
    rw [TNorm.iterate, ih k.succ_ne_zero, godel_apply, min_self]

/-- With the product, `k` premises of degree `c` have together the degree `c ^ k`. -/
theorem iterate_product (c : I) (k : ℕ) : product.iterate (fun _ => c) k = c ^ k := by
  induction k with
  | zero => exact (pow_zero c).symm
  | succ k ih => rw [TNorm.iterate, ih, product_apply, pow_succ']

end FuzzyLogic
