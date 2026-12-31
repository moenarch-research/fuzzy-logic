/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FuzzyLogic.TNorm

/-!
# Residua

The residuum `x ⇒ y` of a t-norm is the largest `z` with `T x z ≤ y`. It is the reading of "if" that
fits `T` as a reading of "and".

* `TNorm.residuum`: the supremum of all `z` with `T x z ≤ y`, for every t-norm.
* `TNorm.leftContinuous_iff_exists_residuum`: there is an operation `r` with
  `T x z ≤ y ↔ z ≤ r x y` iff the t-norm is left-continuous. Then `r` is the residuum.
* `TNorm.residuum_godel_apply`, `TNorm.residuum_product_apply`,
  `TNorm.coe_residuum_lukasiewicz`: the residua of the three basic t-norms.
* `TNorm.LeftContinuous.prelinearity`: `(x ⇒ y) ⊔ (y ⇒ x) = 1`.
* `TNorm.LeftContinuous.isContinuous_iff_divisible`: a left-continuous t-norm is continuous iff
  `x * (x ⇒ y) = min x y` for all `x` and `y`.
* `TNorm.LeftContinuous.sup_neg_eq_one_iff` and others: which laws of negation and contraction hold.

## References

* P. Hájek, *Metamathematics of Fuzzy Logic* (1998), chapter 2
* E. P. Klement, R. Mesiar and E. Pap, *Triangular Norms* (2000)
-/

@[expose] public section

namespace FuzzyLogic

namespace TNorm

open unitInterval Set

variable {T : TNorm} {x y z : I}

/-- The residuum of a t-norm: the supremum of all `z` with `T x z ≤ y`. -/
noncomputable def residuum (T : TNorm) (x y : I) : I :=
  sSup {z | T x z ≤ y}

/-- The negation that belongs to a t-norm: `x ⇒ 0`. -/
noncomputable def neg (T : TNorm) (x : I) : I :=
  T.residuum x 0

/-- An operation with the adjunction property is the residuum. -/
theorem residuum_eq_of_galoisConnection {r : I → I → I} (h : ∀ x, GaloisConnection (T x) (r x)) :
    T.residuum = r := by
  funext x y
  refine le_antisymm (sSup_le fun z hz => (h x z y).mp hz) (le_sSup ?_)
  exact (h x).l_u_le y

/-- For a left-continuous t-norm the residuum has the adjunction property. -/
theorem LeftContinuous.galoisConnection (h : T.LeftContinuous) (x : I) :
    GaloisConnection (T x) (T.residuum x) := by
  intro z y
  refine ⟨fun hz => le_sSup hz, fun hz => (T.mono_right x hz).trans ?_⟩
  have hlub := leftContinuous_iff_leftOrdContinuous.mp h x (s := {z | T x z ≤ y})
    ⟨0, by simp⟩ (isLUB_sSup _)
  exact hlub.2 (by rintro _ ⟨u, hu, rfl⟩; exact hu)

/-- **A t-norm has a residuum iff it is left-continuous.** The left side is continuity from the
left in each argument. The right side is the adjunction `T x z ≤ y ↔ z ≤ r x y`. -/
theorem leftContinuous_iff_exists_residuum :
    T.LeftContinuous ↔ ∃ r : I → I → I, ∀ x, GaloisConnection (T x) (r x) := by
  refine ⟨fun h => ⟨T.residuum, h.galoisConnection⟩, fun ⟨r, hr⟩ => ?_⟩
  exact leftContinuous_iff_leftOrdContinuous.mpr fun x s u _ hu => (hr x).isLUB_l_image hu

/-- A t-norm is left-continuous iff its residuum has the adjunction property. -/
theorem leftContinuous_iff_galoisConnection :
    T.LeftContinuous ↔ ∀ x, GaloisConnection (T x) (T.residuum x) :=
  ⟨LeftContinuous.galoisConnection, fun h => leftContinuous_iff_exists_residuum.mpr ⟨_, h⟩⟩

/-! ### Explicit residua -/

/-- The residuum of the minimum is the Gödel implication: `1` if `x ≤ y`, and `y` otherwise. -/
theorem galoisConnection_godel (x : I) :
    GaloisConnection (godel x) fun y => if x ≤ y then 1 else y := by
  intro z y
  rw [godel_apply]
  dsimp only
  split_ifs with h
  · simp [h, le_one']
  · simp [h]

/-- The Gödel implication. -/
theorem residuum_godel_apply (x y : I) : godel.residuum x y = if x ≤ y then 1 else y := by
  rw [residuum_eq_of_galoisConnection galoisConnection_godel]

/-- The residuum of the Łukasiewicz t-norm is `min 1 (1 - x + y)`. -/
theorem galoisConnection_lukasiewicz (x : I) : GaloisConnection (lukasiewicz x) fun y =>
    ⟨min 1 (1 - x + y), le_min zero_le_one (add_nonneg (one_sub_nonneg x) y.2.1),
      min_le_left _ _⟩ := by
  intro z y
  change max 0 (x + z - 1 : ℝ) ≤ y ↔ (z : ℝ) ≤ min 1 (1 - (x : ℝ) + y)
  have := y.2.1; have := z.2.2
  rw [max_le_iff, le_min_iff]
  constructor <;> rintro ⟨-, h⟩ <;> constructor <;> linarith

/-- The Łukasiewicz implication `min 1 (1 - x + y)`. -/
theorem coe_residuum_lukasiewicz (x y : I) :
    (lukasiewicz.residuum x y : ℝ) = min 1 (1 - x + y : ℝ) := by
  rw [residuum_eq_of_galoisConnection galoisConnection_lukasiewicz]

/-- The residuum of the product is `1` if `x ≤ y`, and `y / x` otherwise. -/
theorem galoisConnection_product (x : I) : GaloisConnection (product x) fun y =>
    if h : x ≤ y then 1 else ⟨y / x, div_mem y.2.1 x.2.1 (le_of_not_ge h)⟩ := by
  intro z y
  dsimp only
  split_ifs with h
  · simp [le_one', (product.le_left x z).trans h]
  · have hx : (0 : ℝ) < x := lt_of_le_of_lt y.2.1 (lt_of_not_ge h)
    change (x * z : ℝ) ≤ y ↔ (z : ℝ) ≤ y / x
    rw [le_div_iff₀ hx, mul_comm]

/-- The Goguen implication: `1` if `x ≤ y`, and `y / x` otherwise. -/
theorem coe_residuum_product (x y : I) :
    (product.residuum x y : ℝ) = if x ≤ y then 1 else (y / x : ℝ) := by
  rw [residuum_eq_of_galoisConnection galoisConnection_product]
  dsimp only
  split_ifs <;> rfl

/-- The residuum of the nilpotent minimum is `1` if `x ≤ y`, and `max (1 - x) y` otherwise. -/
theorem galoisConnection_nilpotentMin (x : I) :
    GaloisConnection (nilpotentMin x) fun y => if x ≤ y then 1 else max (σ x) y := by
  intro z y
  rw [nilpotentMin_apply]
  dsimp only
  split_ifs with h h' h'
  · exact iff_of_true nonneg' le_one'
  · refine iff_of_true nonneg' (le_max_of_le_left ?_)
    change (z : ℝ) ≤ 1 - x
    linarith
  · simp [h', le_one']
  · have : ¬ z ≤ σ x := fun hz => h (by
      have : (z : ℝ) ≤ 1 - x := hz
      linarith)
    simp [h', this]

/-- The residuum of the nilpotent minimum is Fodor's implication. -/
theorem residuum_nilpotentMin_apply (x y : I) :
    nilpotentMin.residuum x y = if x ≤ y then 1 else max (σ x) y := by
  rw [residuum_eq_of_galoisConnection galoisConnection_nilpotentMin]

/-- The nilpotent minimum is left-continuous. -/
theorem leftContinuous_nilpotentMin : nilpotentMin.LeftContinuous :=
  leftContinuous_iff_exists_residuum.mpr ⟨_, galoisConnection_nilpotentMin⟩

/-- The drastic product is not left-continuous, so it has no residuum in the sense of the
adjunction. -/
theorem not_leftContinuous_drastic : ¬ drastic.LeftContinuous := by
  intro h
  have hgc := h.galoisConnection half
  have hhalf : half ≠ 1 := fun h => by simpa using congrArg Subtype.val h
  -- everything below `1` is allowed, so the supremum `1` would have to be allowed as well
  have h1 : (1 : I) ≤ drastic.residuum half 0 := by
    refine le_of_forall_lt_imp_le_of_dense fun z hz => (hgc z 0).mp ?_
    rw [drastic_apply, ite_eq_right hhalf, ite_eq_right hz.ne]
  have := (hgc 1 0).mpr h1
  rw [right_one] at this
  have h2 : (1 / 2 : ℝ) ≤ 0 := this
  norm_num at h2

/-! ### Laws of residuated t-norms -/

namespace LeftContinuous

variable (h : T.LeftContinuous)
include h

/-- The adjunction between a left-continuous t-norm and its residuum. -/
theorem le_residuum_iff : z ≤ T.residuum x y ↔ T x z ≤ y :=
  (h.galoisConnection x z y).symm

/-- Modus ponens. -/
theorem mul_residuum_le (x y : I) : T x (T.residuum x y) ≤ y :=
  (h.galoisConnection x).l_u_le y

/-- An implication is fully true iff the antecedent is at most as true as the consequent. -/
theorem residuum_eq_one_iff : T.residuum x y = 1 ↔ x ≤ y := by
  rw [← T.right_one x, ← h.le_residuum_iff, T.right_one]
  exact ⟨fun h => h.ge, fun h => le_antisymm unitInterval.le_one' h⟩

/-- An implication from full truth has the value of its consequent. -/
theorem one_residuum (y : I) : T.residuum 1 y = y :=
  eq_of_forall_le_iff fun z => by rw [h.le_residuum_iff, T.left_one]

/-- The residuum is antitone in the antecedent and monotone in the consequent. -/
theorem residuum_mono {x' y' : I} (hx : x' ≤ x) (hy : y ≤ y') :
    T.residuum x y ≤ T.residuum x' y' :=
  h.le_residuum_iff.mpr ((T.mono hx le_rfl).trans ((h.mul_residuum_le x y).trans hy))

/-- Currying: `(x * y) ⇒ z = x ⇒ (y ⇒ z)`. -/
theorem residuum_mul (x y z : I) : T.residuum (T x y) z = T.residuum x (T.residuum y z) :=
  eq_of_forall_le_iff fun w => by
    rw [h.le_residuum_iff, h.le_residuum_iff, h.le_residuum_iff, T.comm x y, T.assoc]

/-- **Prelinearity.** -/
theorem prelinearity (x y : I) : T.residuum x y ⊔ T.residuum y x = 1 := by
  rcases le_total x y with hxy | hxy
  · rw [h.residuum_eq_one_iff.mpr hxy, sup_eq_left.mpr unitInterval.le_one']
  · rw [h.residuum_eq_one_iff.mpr hxy, sup_eq_right.mpr unitInterval.le_one']

/-- The maximum can be defined from the minimum and the residuum. -/
theorem max_eq (x y : I) : max x y = min (T.residuum (T.residuum x y) y)
    (T.residuum (T.residuum y x) x) := by
  have key {a b : I} (hab : a ≤ b) : b = min (T.residuum (T.residuum a b) b)
      (T.residuum (T.residuum b a) a) := by
    rw [h.residuum_eq_one_iff.mpr hab, h.one_residuum]
    refine (min_eq_left (h.le_residuum_iff.mpr ?_)).symm
    rw [T.comm]
    exact h.mul_residuum_le b a
  rcases le_total x y with hxy | hxy
  · rw [max_eq_right hxy]; exact key hxy
  · rw [max_eq_left hxy, min_comm]; exact key hxy

/-- **Divisibility characterises continuity.** A left-continuous t-norm is continuous iff
`x * (x ⇒ y) = min x y` for all `x` and `y`. -/
theorem isContinuous_iff_divisible :
    T.IsContinuous ↔ ∀ x y, T x (T.residuum x y) = min x y := by
  constructor
  · intro hc x y
    rcases le_total x y with hxy | hyx
    · rw [h.residuum_eq_one_iff.mpr hxy, T.right_one, min_eq_left hxy]
    · rw [min_eq_right hyx]
      refine le_antisymm (h.mul_residuum_le x y) ?_
      -- by the intermediate value theorem `y` is a value of `T x`
      obtain ⟨z, -, hz⟩ := intermediate_value_Icc (unitInterval.nonneg' : 0 ≤ (1 : I))
        (hc.continuous_right x).continuousOn (show y ∈ Icc (T x 0) (T x 1) by
          rw [T.right_zero, T.right_one]
          exact mem_Icc.mpr ⟨unitInterval.nonneg', hyx⟩)
      calc y = T x z := hz.symm
        _ ≤ _ := T.mono_right x (h.le_residuum_iff.mpr hz.le)
  · intro hd
    refine isContinuous_iff.mpr fun x => ?_
    -- `T x` maps the unit interval monotonically onto `[0, x]`
    let f : I → Iic x := fun y => ⟨T x y, T.le_left x y⟩
    have hf : Continuous f := Monotone.continuous_of_surjective
      (fun y z hyz => T.mono_right x hyz) fun y => ⟨T.residuum x y, Subtype.ext (by
        change T x (T.residuum x y) = y
        rw [hd]
        exact min_eq_right y.2)⟩
    exact continuous_subtypeVal.comp hf

/-! ### Negation, excluded middle and contraction -/

/-- Only full falsity has a negation that is fully true. -/
theorem neg_eq_one_iff : T.neg x = 1 ↔ x = 0 := by
  rw [neg, h.residuum_eq_one_iff]
  exact ⟨fun hx => le_antisymm hx unitInterval.nonneg', fun hx => hx.le⟩

/-- The strong conjunction of a degree with its negation is `0`. -/
theorem mul_neg (x : I) : T x (T.neg x) = 0 :=
  le_antisymm (h.mul_residuum_le x 0) unitInterval.nonneg'

/-- **Excluded middle holds only for classical truth values**, whatever the t-norm. -/
theorem sup_neg_eq_one_iff : x ⊔ T.neg x = 1 ↔ x = 0 ∨ x = 1 := by
  rw [← h.neg_eq_one_iff, or_comm]
  constructor
  · intro hx
    rcases max_choice x (T.neg x) with h' | h'
    · exact .inl (h' ▸ hx)
    · exact .inr (h' ▸ hx)
  · rintro (hx | hx) <;> rw [hx]
    · exact sup_eq_left.mpr unitInterval.le_one'
    · exact sup_eq_right.mpr unitInterval.le_one'

/-- The weak excluded middle `¬x ∨ ¬¬x` holds iff the t-norm has no zero divisors. -/
theorem forall_neg_sup_neg_neg_iff : (∀ x, T.neg x ⊔ T.neg (T.neg x) = 1) ↔
    ∀ x y, T x y = 0 → x = 0 ∨ y = 0 := by
  constructor
  · intro hw x y hxy
    rcases (h.sup_neg_eq_one_iff.mp (hw x)) with hx | hx
    · refine .inr (le_antisymm (hx ▸ h.le_residuum_iff.mpr hxy.le) unitInterval.nonneg')
    · exact .inl (h.neg_eq_one_iff.mp hx)
  · intro hz x
    refine h.sup_neg_eq_one_iff.mpr ?_
    exact (hz x _ (h.mul_neg x)).symm.imp_right h.neg_eq_one_iff.mpr

end LeftContinuous

/-- The nilpotent minimum is not continuous: divisibility fails for `1/2` and `1/4`. -/
theorem not_isContinuous_nilpotentMin : ¬ nilpotentMin.IsContinuous := by
  intro h
  let q : I := ⟨1 / 4, by norm_num, by norm_num⟩
  have hq : ¬ half ≤ q := fun h => by
    have : (1 / 2 : ℝ) ≤ 1 / 4 := h
    norm_num at this
  have hq' : max (σ half) q = half := by
    rw [symm_half]
    exact max_eq_left (le_of_not_ge hq)
  have := (leftContinuous_nilpotentMin.isContinuous_iff_divisible.mp h) half q
  rw [residuum_nilpotentMin_apply, ite_eq_right hq, hq', nilpotentMin_apply,
    ite_eq_left (by simp [coe_half]; norm_num), min_eq_right (le_of_not_ge hq)] at this
  have : (0 : ℝ) = 1 / 4 := congrArg Subtype.val this
  norm_num at this

/-- **Contraction characterises the minimum**: `x ≤ x * x` holds for all `x` iff the t-norm is
the Gödel t-norm. -/
theorem forall_le_mul_self_iff : (∀ x, x ≤ T x x) ↔ T = godel := by
  rw [← forall_self_eq_iff]
  exact forall_congr' fun x => ⟨fun h => le_antisymm (T.le_left x x) h, fun h => h.ge⟩

/-- The negation of the Łukasiewicz t-norm is `1 - x`. -/
theorem neg_lukasiewicz (x : I) : lukasiewicz.neg x = σ x := by
  ext
  rw [neg, coe_residuum_lukasiewicz, coe_symm_eq]
  simpa using x.2.1

/-- Double negation holds in Łukasiewicz logic. -/
theorem neg_neg_lukasiewicz (x : I) : lukasiewicz.neg (lukasiewicz.neg x) = x := by
  rw [neg_lukasiewicz, neg_lukasiewicz, symm_symm]

/-- Without zero divisors the negation has only the values `0` and `1`. -/
theorem LeftContinuous.neg_eq (h : T.LeftContinuous) (hz : ∀ x y, T x y = 0 → x = 0 ∨ y = 0)
    (x : I) : T.neg x = if x = 0 then 1 else 0 := by
  split_ifs with hx
  · exact h.neg_eq_one_iff.mpr hx
  · exact (hz x _ (h.mul_neg x)).resolve_left hx

/-- The minimum has no zero divisors. -/
theorem godel_eq_zero (x y : I) (h : godel x y = 0) : x = 0 ∨ y = 0 := by
  rcases min_choice x y with h' | h'
  · exact .inl (h' ▸ h)
  · exact .inr (h' ▸ h)

/-- The product has no zero divisors. -/
theorem product_eq_zero (x y : I) (h : product x y = 0) : x = 0 ∨ y = 0 :=
  mul_eq_zero.mp h

end TNorm

end FuzzyLogic
