/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FuzzyLogic

/-! Sanity checks: the definitions have instances and non-instances, and the hypotheses of the main
theorems can be met and are needed. -/

namespace FuzzyLogicTest

open FuzzyLogic TNorm Formula unitInterval

/-! ### T-norms -/

/-- The five t-norms are different, and the order is a chain here. -/
example : drastic ≤ lukasiewicz ∧ lukasiewicz ≤ product ∧ product ≤ godel :=
  ⟨drastic_le _, lukasiewicz_le_product, le_godel _⟩

theorem half_ne_one : half ≠ 1 := fun h => by simpa using congrArg Subtype.val h
theorem half_ne_zero : half ≠ 0 := fun h => by simpa using congrArg Subtype.val h

example : lukasiewicz ≠ product := fun h => by
  have := congrArg (fun T : TNorm => ((T half half : I) : ℝ)) h
  simp only [coe_lukasiewicz, product_apply, Set.Icc.coe_mul, coe_half] at this
  norm_num at this

example : product ≠ godel := fun h => by
  have := congrArg (fun T : TNorm => ((T half half : I) : ℝ)) h
  simp only [godel_apply, min_self, product_apply, Set.Icc.coe_mul, coe_half] at this
  norm_num at this

/-- The average has no unit `1`, so it is not a t-norm: `min` bounds every t-norm. -/
example (T : TNorm) : ¬ ∀ x y, (T x y : ℝ) = (x + y) / 2 := fun h => by
  have h1 := h 1 0
  rw [T.right_zero] at h1
  norm_num at h1

/-! ### Continuity: the two notions differ, and one of them can fail altogether -/

example : godel.LeftContinuous ∧ godel.IsContinuous :=
  ⟨isContinuous_godel.leftContinuous, isContinuous_godel⟩

example : nilpotentMin.LeftContinuous ∧ ¬ nilpotentMin.IsContinuous :=
  ⟨leftContinuous_nilpotentMin, not_isContinuous_nilpotentMin⟩

example : ¬ drastic.LeftContinuous := not_leftContinuous_drastic

/-- For the drastic product the supremum in the definition of the residuum is not attained: modus
ponens fails, although `residuum` is defined. -/
example : ¬ drastic half (drastic.residuum half 0) ≤ 0 := by
  have h1 : drastic.residuum half 0 = 1 := by
    refine le_antisymm unitInterval.le_one' (le_of_forall_lt_imp_le_of_dense fun z hz => ?_)
    refine le_sSup ?_
    change drastic half z ≤ 0
    rw [drastic_apply, ite_eq_right half_ne_one, ite_eq_right hz.ne]
  rw [h1, drastic.right_one]
  exact fun h => half_ne_zero (le_antisymm h unitInterval.nonneg')

/-! ### The laws that single out a t-norm -/

/-- Contraction holds for the minimum and fails for the product. -/
example : (∀ x, x ≤ godel x x) ∧ ¬ ∀ x, x ≤ product x x :=
  ⟨forall_le_mul_self_iff.mpr rfl, fun h => by
    have : (1 / 2 : ℝ) ≤ 1 / 2 * (1 / 2) := h half
    norm_num at this⟩

/-- Double negation is a tautology for Łukasiewicz and not for Gödel. -/
example : IsTautology lukasiewicz (neg (neg (atom ())) ⟶ atom ()) ∧
    ¬ IsTautology godel (neg (neg (atom ())) ⟶ atom ()) := by
  refine ⟨(isTautology_doubleNegation_iff () isContinuous_lukasiewicz.leftContinuous).mpr
    neg_neg_lukasiewicz, fun h => ?_⟩
  exact absurd (h.evalFin_godel (n := 2) (by norm_num) fun _ => 1) (by decide)

/-- The weak excluded middle holds for the product and fails for Łukasiewicz. -/
example : (∀ x, product.neg x ⊔ product.neg (product.neg x) = 1) ∧
    ¬ ∀ x, lukasiewicz.neg x ⊔ lukasiewicz.neg (lukasiewicz.neg x) = 1 := by
  refine ⟨isContinuous_product.leftContinuous.forall_neg_sup_neg_neg_iff.mpr product_eq_zero,
    fun h => ?_⟩
  have := h half
  rw [neg_neg_lukasiewicz, neg_lukasiewicz, symm_half, sup_idem] at this
  exact half_ne_one this

/-- Divisibility needs continuity. -/
example : ¬ ∀ x y, nilpotentMin x (nilpotentMin.residuum x y) = min x y := fun h =>
  not_isContinuous_nilpotentMin (leftContinuous_nilpotentMin.isContinuous_iff_divisible.mpr h)

/-! ### BL -/

/-- BL is consistent, and so is its extension by excluded middle. -/
example : ¬ Provable ∅ (bot : Formula ℕ) ∧ ¬ Provable (∅ ∪ excludedMiddle ℕ) bot :=
  ⟨fun h => zero_ne_one (h.isTautology isContinuous_godel fun _ => 0),
    fun h => provable_excludedMiddle_iff.mp h (fun _ => True) (by simp)⟩

/-- Axiom A4 is a tautology of a left-continuous t-norm only if the t-norm is continuous. So the
soundness theorem needs continuity, and BL is not sound for the nilpotent minimum. -/
theorem isContinuous_of_isTautology_a4 {T : TNorm} (hT : T.LeftContinuous)
    (h : IsTautology T
      (atom 0 ＆ (atom 0 ⟶ atom 1) ⟶ atom 1 ＆ (atom 1 ⟶ atom 0) : Formula (Fin 2))) :
    T.IsContinuous := by
  refine hT.isContinuous_iff_divisible.mpr fun x y => ?_
  have key (a b : I) : T a (T.residuum a b) ≤ T b (T.residuum b a) :=
    hT.residuum_eq_one_iff.mp (h ![a, b])
  refine le_antisymm (le_min (T.le_left _ _) (hT.mul_residuum_le x y)) ?_
  rcases le_total x y with hxy | hyx
  · rw [hT.residuum_eq_one_iff.mpr hxy, T.right_one]
    exact min_le_left x y
  · refine le_trans ?_ (key y x)
    rw [hT.residuum_eq_one_iff.mpr hyx, T.right_one]
    exact min_le_right x y

example : ¬ IsTautology nilpotentMin
    (atom 0 ＆ (atom 0 ⟶ atom 1) ⟶ atom 1 ＆ (atom 1 ⟶ atom 0) : Formula (Fin 2)) := fun h =>
  not_isContinuous_nilpotentMin (isContinuous_of_isTautology_a4 leftContinuous_nilpotentMin h)

/-- The premises of the soundness theorem can be met by a nonempty set of additional axioms: `p`
and `p → q` give `q`. -/
example (v : ℕ → I) (h0 : v 0 = 1) (h1 : v 0 ≤ v 1) : (atom 1).eval product v = 1 := by
  have : Provable {atom 0, atom 0 ⟶ atom 1} (atom 1) := .mp (.hyp (.inr rfl)) (.hyp (.inl rfl))
  refine this.sound isContinuous_product v ?_
  rintro ψ (rfl | rfl)
  · exact h0
  · exact isContinuous_product.leftContinuous.residuum_eq_one_iff.mpr h1

/-- The exponent in the deduction theorem is needed: `p ⊢ p & p`, but `p → p & p` is not provable
without contraction. -/
example : Provable {atom ()} (atom () ＆ atom ()) ∧ ¬ Provable ∅ (atom () ⟶ atom () ＆ atom ()) :=
  ⟨((Provable.conj_intro _ _).mp (.hyp rfl)).mp (.hyp rfl), not_provable_contraction ()⟩

/-- The weak and the strong conjunction have different values. -/
example : ((atom ()).min (atom ())).eval lukasiewicz (fun _ => half) = half ∧
    (atom () ＆ atom ()).eval lukasiewicz (fun _ => half) = 0 := by
  refine ⟨by rw [eval_min _ isContinuous_lukasiewicz, inf_idem]; rfl, Subtype.ext ?_⟩
  change max 0 (1 / 2 + 1 / 2 - 1 : ℝ) = 0
  norm_num

/-- A classical tautology that is not a tautology of any continuous t-norm. -/
example : (∀ v, ((atom ()).max (neg (atom ()))).Holds v) ∧
    ¬ IsTautology product ((atom ()).max (neg (atom ()))) :=
  ⟨fun _ => holds_max.mpr (Classical.em _), not_isTautology_excludedMiddle () isContinuous_product⟩

end FuzzyLogicTest
