/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FuzzyLogic

/-! Worked examples: values of the three basic t-norms and their residua, a heap of a thousand
grains, and derivations in BL. -/

namespace FuzzyLogicTest

open FuzzyLogic TNorm Formula unitInterval

/-- The degree `3/10`. -/
noncomputable def low : I := ⟨3 / 10, by norm_num, by norm_num⟩

/-- The degree `4/5`. -/
noncomputable def high : I := ⟨4 / 5, by norm_num, by norm_num⟩

theorem low_le_high : low ≤ high := show (3 / 10 : ℝ) ≤ 4 / 5 by norm_num

theorem not_high_le_low : ¬ high ≤ low := fun h =>
  absurd (show (4 / 5 : ℝ) ≤ 3 / 10 from h) (by norm_num)

/-! ### Conjunction: the three basic t-norms differ -/

example : godel low high = low := min_eq_left low_le_high

example : (product low high : ℝ) = 6 / 25 := by
  change (3 / 10 * (4 / 5) : ℝ) = _; norm_num

example : (lukasiewicz low high : ℝ) = 1 / 10 := by
  rw [coe_lukasiewicz]; norm_num [low, high]

example : (nilpotentMin low high : ℝ) = 3 / 10 := by
  rw [nilpotentMin_apply, ite_eq_right (by norm_num [low, high]), min_eq_left low_le_high]; rfl

example : drastic low high = 0 := by
  rw [drastic_apply, ite_eq_right, ite_eq_right] <;>
    exact fun h => by have := congrArg Subtype.val h; norm_num [low, high] at this

/-! ### Implication -/

/-- An implication from less to more true is fully true, for all left-continuous t-norms. -/
example : godel.residuum low high = 1 ∧ product.residuum low high = 1 ∧
    lukasiewicz.residuum low high = 1 :=
  ⟨isContinuous_godel.leftContinuous.residuum_eq_one_iff.mpr low_le_high,
    isContinuous_product.leftContinuous.residuum_eq_one_iff.mpr low_le_high,
    isContinuous_lukasiewicz.leftContinuous.residuum_eq_one_iff.mpr low_le_high⟩

example : godel.residuum high low = low := by
  rw [residuum_godel_apply, ite_eq_right not_high_le_low]

example : (product.residuum high low : ℝ) = 3 / 8 := by
  rw [coe_residuum_product, ite_eq_right not_high_le_low]; norm_num [low, high]

example : (lukasiewicz.residuum high low : ℝ) = 1 / 2 := by
  rw [coe_residuum_lukasiewicz]; norm_num [low, high]

/-- The residuum of the nilpotent minimum: `max (1 - 4/5) (3/10)`. -/
example : nilpotentMin.residuum high low = low := by
  rw [residuum_nilpotentMin_apply, ite_eq_right not_high_le_low, max_eq_right]
  change (1 - 4 / 5 : ℝ) ≤ 3 / 10
  norm_num

/-! ### Negation -/

example : (lukasiewicz.neg low : ℝ) = 7 / 10 := by
  rw [neg_lukasiewicz, coe_symm_eq]; norm_num [low]

/-- In Gödel logic whatever is true to some degree has a fully false negation. -/
example : godel.neg low = 0 := by
  rw [isContinuous_godel.leftContinuous.neg_eq godel_eq_zero, ite_eq_right]
  exact fun h => by have := congrArg Subtype.val h; norm_num [low] at this

/-! ### A heap of a thousand grains -/

/-- Each step of the argument is true to the degree `0.999`, and still the conclusion is false. -/
example : heap 1000 1000 = 1 ∧ heap 1000 0 = 0 ∧
    ∀ i < 1000, (lukasiewicz.residuum (heap 1000 (i + 1)) (heap 1000 i) : ℝ) = 999 / 1000 := by
  obtain ⟨h1, h0, h⟩ := lukasiewicz_sorites (n := 1000) (by norm_num)
  refine ⟨h1, h0, fun i hi => (h i hi).trans (by norm_num)⟩

/-- In Gödel logic the same argument has a step that is fully false. -/
example : ∃ i < 1000, godel.residuum (heap 1000 (i + 1)) (heap 1000 i) = 0 :=
  exists_residuum_eq_zero isContinuous_godel.leftContinuous godel_eq_zero
    (heap_self (by norm_num)) (heap_zero _)

/-- Five hundred steps of degree `0.999` leave the Łukasiewicz degree `1/2`. -/
example (c : I) (hc : (c : ℝ) = 1 - 1 / 1000) :
    (lukasiewicz.iterate (fun _ => c) 500 : ℝ) = 1 / 2 := by
  have := iterate_lukasiewicz (n := 1000) (k := 500) c (by exact_mod_cast hc) (by norm_num)
  rw [this]; norm_num

/-! ### Derivations in BL -/

variable {α : Type} (φ ψ χ : Formula α)

/-- The weak conjunction implies both members. -/
example : Provable ∅ (φ.min ψ ⟶ φ) ∧ Provable ∅ (φ.min ψ ⟶ ψ) :=
  ⟨.a2 _ _, (Provable.a4 φ ψ).trans (.a2 _ _)⟩

/-- The strong conjunction implies the weak one. -/
example : Provable ∅ (φ ＆ ψ ⟶ φ.min ψ) :=
  .conj_mono (.refl φ) (.weaken ψ φ)

/-- `φ` and `φ → (φ → ψ)` give `ψ` by using `φ` twice: `φ² → ψ` is provable. -/
example : ∃ n, Provable {φ ⟶ φ ⟶ ψ} (φ.pow n ⟶ ψ) :=
  provable_insert_iff.mp
    (.mp (.mp (.hyp (.inr rfl)) (.hyp (.inl rfl))) (.hyp (.inl rfl)))

/-- With excluded middle Peirce's law is provable, by the completeness theorem. -/
example : Provable (∅ ∪ excludedMiddle α) (((φ ⟶ ψ) ⟶ φ) ⟶ φ) :=
  provable_excludedMiddle_iff.mpr fun _ _ => by simp only [Formula.Holds]; tauto

end FuzzyLogicTest
