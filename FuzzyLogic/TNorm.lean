/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Topology.UnitInterval

/-!
# Triangular norms

A triangular norm (t-norm) is a commutative, associative, monotone operation on the unit interval
with unit `1`. It is the usual reading of "and" in fuzzy logic.

* `TNorm`: the t-norms, ordered pointwise.
* `TNorm.godel`, `TNorm.lukasiewicz`, `TNorm.product`: the three basic continuous t-norms.
* `TNorm.nilpotentMin`: Fodor's nilpotent minimum, left-continuous but not continuous.
* `TNorm.drastic`: the drastic product.
* `TNorm.le_godel`, `TNorm.drastic_le`: the minimum is the greatest t-norm, the drastic product the
  least.
* `TNorm.LeftContinuous`, `TNorm.IsContinuous`: continuity from the left in each argument, and
  continuity as a function of two variables.
* `TNorm.isContinuous_iff`: for a t-norm, continuity in one argument is enough.

## References

* E. P. Klement, R. Mesiar and E. Pap, *Triangular Norms* (2000)
* P. Hájek, *Metamathematics of Fuzzy Logic* (1998), chapter 2
* J. Fodor, *Contrapositive symmetry of fuzzy implications*, Fuzzy Sets and Systems 69 (1995)
-/

@[expose] public section

namespace FuzzyLogic

open unitInterval Set Filter Topology

/-- A triangular norm on the unit interval. -/
@[ext]
structure TNorm where
  /-- the operation -/
  toFun : I → I → I
  /-- a t-norm is commutative -/
  comm' : ∀ x y, toFun x y = toFun y x
  /-- a t-norm is associative -/
  assoc' : ∀ x y z, toFun (toFun x y) z = toFun x (toFun y z)
  /-- a t-norm is monotone in the second argument, and so in both -/
  mono' : ∀ x, Monotone (toFun x)
  /-- `1` is the unit -/
  right_one' : ∀ x, toFun x 1 = x

namespace TNorm

instance : CoeFun TNorm fun _ => I → I → I := ⟨toFun⟩

section Basic

variable (T : TNorm) (x y z : I)

theorem comm : T x y = T y x := T.comm' x y

theorem assoc : T (T x y) z = T x (T y z) := T.assoc' x y z

@[simp] theorem right_one : T x 1 = x := T.right_one' x

@[simp] theorem left_one : T 1 x = x := by rw [T.comm, T.right_one]

theorem mono_right : Monotone (T x) := T.mono' x

variable {x y z} in
/-- A t-norm is monotone in both arguments together. -/
theorem mono {x' y' : I} (hx : x ≤ x') (hy : y ≤ y') : T x y ≤ T x' y' :=
  calc T x y ≤ T x y' := T.mono_right x hy
    _ = T y' x := T.comm x y'
    _ ≤ T y' x' := T.mono_right y' hx
    _ = T x' y' := T.comm y' x'

/-- A t-norm lies below its first argument. -/
theorem le_left : T x y ≤ x := by
  simpa using T.mono_right x (le_one' : y ≤ 1)

theorem le_right : T x y ≤ y := T.comm x y ▸ T.le_left y x

@[simp] theorem right_zero : T x 0 = 0 := le_antisymm (T.le_right x 0) nonneg'

@[simp] theorem left_zero : T 0 x = 0 := le_antisymm (T.le_left 0 x) nonneg'

end Basic

/-- T-norms are ordered pointwise. -/
instance : PartialOrder TNorm :=
  PartialOrder.lift toFun fun _ _ => TNorm.ext

theorem le_def {S T : TNorm} : S ≤ T ↔ ∀ x y, S x y ≤ T x y := Iff.rfl

/-! ### Examples -/

/-- The Gödel t-norm: the minimum. -/
def godel : TNorm where
  toFun x y := min x y
  comm' := min_comm
  assoc' := min_assoc
  mono' _ _ _ h := min_le_min le_rfl h
  right_one' _ := min_eq_left le_one'

/-- The product t-norm. -/
def product : TNorm where
  toFun x y := x * y
  comm' := mul_comm
  assoc' := mul_assoc
  mono' _ _ _ h := mul_le_mul_right h _
  right_one' := mul_one

/-- The Łukasiewicz t-norm `max 0 (x + y - 1)`. -/
def lukasiewicz : TNorm where
  toFun x y := ⟨max 0 (x + y - 1), le_max_left _ _,
    max_le zero_le_one (by linarith [x.2.2, y.2.2])⟩
  comm' x y := Subtype.ext (by simp only [add_comm (x : ℝ)])
  assoc' x y z := Subtype.ext <| by
    have := x.2.2; have := z.2.2
    simp only
    rcases max_cases 0 ((x : ℝ) + y - 1) with h | h <;>
      rcases max_cases 0 ((y : ℝ) + z - 1) with h' | h' <;>
      rw [h.1, h'.1] <;> grind
  mono' x y z h := Subtype.coe_le_coe.mp (max_le_max le_rfl (by
    have : (y : ℝ) ≤ z := h
    linarith))
  right_one' x := Subtype.ext (by simp [x.2.1])

/-- Fodor's nilpotent minimum: `min x y` if `x + y > 1`, and `0` otherwise. -/
noncomputable def nilpotentMin : TNorm where
  toFun x y := if (x + y : ℝ) ≤ 1 then 0 else min x y
  comm' x y := by simp only [add_comm (x : ℝ), min_comm]
  assoc' x y z := by
    have := x.2.2; have := y.2.2; have := z.2.2; have := x.2.1; have := y.2.1; have := z.2.1
    have hmin (a b : I) : ((min a b : I) : ℝ) = min (a : ℝ) b := by
      rcases le_total a b with h | h
      · rw [min_eq_left h, min_eq_left (show (a : ℝ) ≤ b from h)]
      · rw [min_eq_right h, min_eq_right (show (b : ℝ) ≤ a from h)]
    ext
    split_ifs <;> simp_all <;> grind
  mono' x y z h := by
    have h' : (y : ℝ) ≤ z := h
    dsimp only
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact nonneg'
    · exact absurd (by linarith) h₁
    · exact min_le_min le_rfl h
  right_one' x := by
    split_ifs with h
    · exact (le_antisymm (show x ≤ 0 from show (x : ℝ) ≤ 0 by simpa using h) nonneg').symm
    · exact min_eq_left le_one'

open Classical in
/-- The drastic product: `0` unless one of the arguments is `1`. -/
noncomputable def drastic : TNorm where
  toFun x y := if x = 1 then y else if y = 1 then x else 0
  comm' x y := by split_ifs <;> simp_all
  assoc' x y z := by split_ifs <;> simp_all
  mono' x y z h := by
    dsimp only
    split_ifs with h₁ h₂ h₃ h₃
    · exact h
    · exact le_rfl
    · exact absurd (le_antisymm le_one' (h₂ ▸ h)) h₃
    · exact nonneg'
    · exact le_rfl
  right_one' x := by split_ifs <;> simp_all

instance : Inhabited TNorm := ⟨godel⟩

variable (T : TNorm) (x y : I)

theorem godel_apply : godel x y = min x y := rfl

theorem product_apply : product x y = x * y := rfl

theorem coe_lukasiewicz : ((lukasiewicz x y : I) : ℝ) = max 0 (x + y - 1 : ℝ) := rfl

theorem nilpotentMin_apply : nilpotentMin x y = if (x + y : ℝ) ≤ 1 then 0 else min x y := rfl

open Classical in
theorem drastic_apply : drastic x y = if x = 1 then y else if y = 1 then x else 0 := rfl

/-- The minimum is the greatest t-norm. -/
theorem le_godel : T ≤ godel := fun x y => le_min (T.le_left x y) (T.le_right x y)

/-- The drastic product is the least t-norm. -/
theorem drastic_le : drastic ≤ T := fun x y => by
  rw [drastic_apply]
  split_ifs with h h'
  · rw [h, T.left_one]
  · rw [h', T.right_one]
  · exact nonneg'

/-- The Łukasiewicz t-norm lies below the product. -/
theorem lukasiewicz_le_product : lukasiewicz ≤ product := fun x y =>
  max_le (x * y : I).2.1 (by
    have := mul_nonneg (one_sub_nonneg x) (one_sub_nonneg y)
    change (x + y - 1 : ℝ) ≤ x * y
    linarith)

/-- The minimum is the only t-norm in which every element is idempotent. -/
theorem forall_self_eq_iff : (∀ x, T x x = x) ↔ T = godel := by
  refine ⟨fun h => le_antisymm T.le_godel fun x y => ?_, fun h x => ?_⟩
  · calc min x y = T (min x y) (min x y) := (h _).symm
      _ ≤ T x y := T.mono (min_le_left x y) (min_le_right x y)
  · rw [h, godel_apply, min_self]

/-! ### Continuity -/

/-- The t-norm is continuous from the left in its second argument. By commutativity this is the
same as in the first argument. -/
def LeftContinuous : Prop :=
  ∀ x y, ContinuousWithinAt (T x) (Iic y) y

/-- The t-norm is continuous as a function of two variables. -/
def IsContinuous : Prop :=
  Continuous fun p : I × I => T p.1 p.2

variable {T}

/-- Left-continuity in the sense of topology is left-continuity in the sense of order: suprema are
preserved. -/
theorem leftContinuous_iff_leftOrdContinuous :
    T.LeftContinuous ↔ ∀ x, LeftOrdContinuous (T x) :=
  forall_congr' fun x =>
    ⟨(T.mono_right x).leftOrdContinuous, fun h _ => h.continuousWithinAt_Iic⟩

theorem IsContinuous.continuous_right (h : T.IsContinuous) (x : I) : Continuous (T x) :=
  h.comp (continuous_const.prodMk continuous_id)

/-- A continuous t-norm is left-continuous. -/
theorem IsContinuous.leftContinuous (h : T.IsContinuous) : T.LeftContinuous :=
  fun x _ => (h.continuous_right x).continuousWithinAt

/-- A monotone function that is continuous at `x` and larger than `a` there is still larger than
`a` at some point that is eventually below. -/
private theorem exists_eventually_ge {f : I → I} (hf : Continuous f) {a x : I} (ha : a < f x) :
    ∃ u, a < f u ∧ ∀ᶠ v in 𝓝 x, u ≤ v := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, ha, .of_forall fun _ => nonneg'⟩
  · obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (hf.isOpen_preimage _ isOpen_Ioi
      |>.mem_nhds ha) ⟨0, unitInterval.pos_iff_ne_zero.mpr hx⟩
    obtain ⟨u, hlu, hux⟩ := exists_between hl
    exact ⟨u, hsub ⟨hlu, hux.le⟩, eventually_ge_nhds hux⟩

/-- The dual of `exists_eventually_ge`. -/
private theorem exists_eventually_le {f : I → I} (hf : Continuous f) {a x : I} (ha : f x < a) :
    ∃ u, f u < a ∧ ∀ᶠ v in 𝓝 x, v ≤ u := by
  rcases eq_or_ne x 1 with rfl | hx
  · exact ⟨1, ha, .of_forall fun _ => le_one'⟩
  · obtain ⟨l, hl, hsub⟩ := exists_Ico_subset_of_mem_nhds (hf.isOpen_preimage _ isOpen_Iio
      |>.mem_nhds ha) ⟨1, unitInterval.lt_one_iff_ne_one.mpr hx⟩
    obtain ⟨u, hxu, hul⟩ := exists_between hl
    exact ⟨u, hsub ⟨hxu.le, hul⟩, eventually_le_nhds hxu⟩

/-- For a t-norm, continuity in one argument already gives continuity in two variables. -/
theorem isContinuous_iff : T.IsContinuous ↔ ∀ x, Continuous (T x) := by
  refine ⟨fun h => h.continuous_right, fun h => ?_⟩
  have h' (y : I) : Continuous fun x => T x y := by simpa only [T.comm _ y] using h y
  refine continuous_iff_continuousAt.mpr fun ⟨x, y⟩ => tendsto_order.mpr ⟨fun a ha => ?_,
    fun a ha => ?_⟩
  · obtain ⟨u, hu, hxu⟩ := exists_eventually_ge (h' y) ha
    obtain ⟨v, hv, hyv⟩ := exists_eventually_ge (h u) hu
    filter_upwards [hxu.prod_nhds hyv] with p hp using hv.trans_le (T.mono hp.1 hp.2)
  · obtain ⟨u, hu, hxu⟩ := exists_eventually_le (h' y) ha
    obtain ⟨v, hv, hyv⟩ := exists_eventually_le (h u) hu
    filter_upwards [hxu.prod_nhds hyv] with p hp using (T.mono hp.1 hp.2).trans_lt hv

/-- The minimum is continuous. -/
theorem isContinuous_godel : godel.IsContinuous :=
  continuous_fst.min continuous_snd

/-- The product is continuous. -/
theorem isContinuous_product : product.IsContinuous :=
  Continuous.subtype_mk
    ((continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)) _

/-- The Łukasiewicz t-norm is continuous. -/
theorem isContinuous_lukasiewicz : lukasiewicz.IsContinuous :=
  Continuous.subtype_mk (continuous_const.max
    (((continuous_subtypeVal.comp continuous_fst).add
      (continuous_subtypeVal.comp continuous_snd)).sub continuous_const)) _

end TNorm

end FuzzyLogic
