/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FuzzyLogic.Residuum
public import Mathlib.Data.Set.Insert

/-!
# Hájek's basic logic BL

The formulas are built from atoms and falsity with a strong conjunction and an implication. A t-norm
interprets the conjunction and its residuum the implication.

* `Formula.eval`: the degree of truth of a formula.
* `Provable Γ φ`: `φ` is provable in BL from the formulas in `Γ`, with Hájek's axioms A1–A7 and
  modus ponens.
* `Provable.sound`: BL is sound for every continuous t-norm.
* `provable_insert_iff`: the local deduction theorem, `Γ, φ ⊢ ψ` iff `Γ ⊢ φⁿ → ψ` for some `n`.
* `isTautology_contraction_iff`, `not_isTautology_excludedMiddle`,
  `isTautology_doubleNegation_iff`: what the characteristic axioms of Gödel, classical and
  Łukasiewicz logic say about the t-norm.

BL is known to be complete for continuous t-norms (Cignoli, Esteva, Godo and Torrens 2000). That is
not proved here.

## References

* P. Hájek, *Metamathematics of Fuzzy Logic* (1998), chapter 2
* R. Cignoli, F. Esteva, L. Godo and A. Torrens, *Basic Fuzzy Logic is the logic of continuous
  t-norms and their residua*, Soft Computing 4 (2000)
-/

@[expose] public section

namespace FuzzyLogic

open unitInterval

universe u

/-- Formulas of basic logic over a type `α` of atoms. -/
inductive Formula (α : Type u) : Type u
  /-- a propositional atom -/
  | atom (p : α)
  /-- falsity `0` -/
  | bot
  /-- the strong conjunction `φ & ψ` -/
  | conj (φ ψ : Formula α)
  /-- the implication `φ → ψ` -/
  | imp (φ ψ : Formula α)
  deriving DecidableEq

namespace Formula

@[inherit_doc] scoped infixr:60 " ⟶ " => Formula.imp

@[inherit_doc] scoped infixl:70 " ＆ " => Formula.conj

variable {α : Type u}

instance : Inhabited (Formula α) := ⟨bot⟩

/-- Truth: `0 → 0`. -/
def top : Formula α := bot ⟶ bot

/-- Negation: `φ → 0`. -/
def neg (φ : Formula α) : Formula α := φ ⟶ bot

/-- The weak conjunction `φ & (φ → ψ)`. Its value is the minimum. -/
def min (φ ψ : Formula α) : Formula α := φ ＆ (φ ⟶ ψ)

/-- The disjunction `((φ → ψ) → ψ) ∧ ((ψ → φ) → φ)`, with the weak conjunction. Its value is the
maximum. -/
def max (φ ψ : Formula α) : Formula α := min ((φ ⟶ ψ) ⟶ ψ) ((ψ ⟶ φ) ⟶ φ)

/-- The strong power `φⁿ = φ & (φ & …)`, with `φ⁰ = ⊤`. -/
def pow (φ : Formula α) : ℕ → Formula α
  | 0 => top
  | n + 1 => φ ＆ pow φ n

/-- The degree of truth of a formula, for given degrees of the atoms. -/
noncomputable def eval (T : TNorm) (v : α → I) : Formula α → I
  | atom p => v p
  | bot => 0
  | conj φ ψ => T (φ.eval T v) (ψ.eval T v)
  | imp φ ψ => T.residuum (φ.eval T v) (ψ.eval T v)

end Formula

open Formula

variable {α : Type u} {Γ Δ : Set (Formula α)} {φ ψ χ : Formula α}

/-- `φ` is a 1-tautology of the t-norm: it has the value `1` whatever the values of the atoms. -/
def IsTautology (T : TNorm) (φ : Formula α) : Prop :=
  ∀ v, φ.eval T v = 1

/-- Provability in Hájek's basic logic BL from a set of additional axioms. -/
inductive Provable (Γ : Set (Formula α)) : Formula α → Prop
  /-- an additional axiom -/
  | hyp {φ : Formula α} : φ ∈ Γ → Provable Γ φ
  /-- modus ponens -/
  | mp {φ ψ : Formula α} : Provable Γ (φ ⟶ ψ) → Provable Γ φ → Provable Γ ψ
  /-- A1: transitivity of the implication -/
  | a1 (φ ψ χ : Formula α) : Provable Γ ((φ ⟶ ψ) ⟶ (ψ ⟶ χ) ⟶ φ ⟶ χ)
  /-- A2: a conjunction implies its first member -/
  | a2 (φ ψ : Formula α) : Provable Γ (φ ＆ ψ ⟶ φ)
  /-- A3: the conjunction is commutative -/
  | a3 (φ ψ : Formula α) : Provable Γ (φ ＆ ψ ⟶ ψ ＆ φ)
  /-- A4: the weak conjunction is commutative (divisibility) -/
  | a4 (φ ψ : Formula α) : Provable Γ (φ ＆ (φ ⟶ ψ) ⟶ ψ ＆ (ψ ⟶ φ))
  /-- A5a: uncurrying -/
  | a5a (φ ψ χ : Formula α) : Provable Γ ((φ ⟶ ψ ⟶ χ) ⟶ φ ＆ ψ ⟶ χ)
  /-- A5b: currying -/
  | a5b (φ ψ χ : Formula α) : Provable Γ ((φ ＆ ψ ⟶ χ) ⟶ φ ⟶ ψ ⟶ χ)
  /-- A6: proof by cases on `φ → ψ` or `ψ → φ` (prelinearity) -/
  | a6 (φ ψ χ : Formula α) : Provable Γ (((φ ⟶ ψ) ⟶ χ) ⟶ ((ψ ⟶ φ) ⟶ χ) ⟶ χ)
  /-- A7: from falsity anything follows -/
  | a7 (φ : Formula α) : Provable Γ (bot ⟶ φ)

/-! ### Values of the defined connectives -/

section Eval

variable {T : TNorm} (v : α → I)

theorem eval_neg : (neg φ).eval T v = T.neg (φ.eval T v) := rfl

/-- Truth has the value `1`. -/
theorem eval_top (hT : T.LeftContinuous) : (top : Formula α).eval T v = 1 :=
  hT.residuum_eq_one_iff.mpr le_rfl

/-- For a continuous t-norm the value of the weak conjunction is the minimum. -/
theorem eval_min (hT : T.IsContinuous) :
    (φ.min ψ).eval T v = φ.eval T v ⊓ ψ.eval T v :=
  hT.leftContinuous.isContinuous_iff_divisible.mp hT _ _

/-- For a continuous t-norm the value of the disjunction is the maximum. -/
theorem eval_max (hT : T.IsContinuous) :
    (φ.max ψ).eval T v = φ.eval T v ⊔ ψ.eval T v :=
  (eval_min v hT).trans (hT.leftContinuous.max_eq _ _).symm

end Eval

/-- **Soundness of BL for continuous t-norms.** If the additional axioms have the value `1`, then so
does everything provable from them. -/
theorem Provable.sound {T : TNorm} (hT : T.IsContinuous) (h : Provable Γ φ) (v : α → I)
    (hv : ∀ ψ ∈ Γ, ψ.eval T v = 1) : φ.eval T v = 1 := by
  have hl := hT.leftContinuous
  have hd := hl.isContinuous_iff_divisible.mp hT
  induction h with
  | hyp h => exact hv _ h
  | mp _ _ ih₁ ih₂ =>
    have := hl.residuum_eq_one_iff.mp ih₁
    exact le_antisymm unitInterval.le_one' (ih₂ ▸ this)
  | a1 φ ψ χ =>
    simp only [eval, hl.residuum_eq_one_iff, hl.le_residuum_iff]
    generalize φ.eval T v = x, ψ.eval T v = y, χ.eval T v = z
    calc T x (T (T.residuum y z) (T.residuum x y))
        = T (T x (T.residuum x y)) (T.residuum y z) := by
          rw [T.comm (T.residuum y z), T.assoc]
      _ ≤ T y (T.residuum y z) := T.mono (hl.mul_residuum_le x y) le_rfl
      _ ≤ z := hl.mul_residuum_le y z
  | a2 => exact hl.residuum_eq_one_iff.mpr (T.le_left _ _)
  | a3 => exact hl.residuum_eq_one_iff.mpr (T.comm _ _).le
  | a4 =>
    refine hl.residuum_eq_one_iff.mpr ?_
    simp only [eval, hd]
    exact (min_comm _ _).le
  | a5a => exact hl.residuum_eq_one_iff.mpr (hl.residuum_mul _ _ _).ge
  | a5b => exact hl.residuum_eq_one_iff.mpr (hl.residuum_mul _ _ _).le
  | a6 φ ψ χ =>
    simp only [eval, hl.residuum_eq_one_iff, hl.le_residuum_iff]
    generalize φ.eval T v = x, ψ.eval T v = y, χ.eval T v = z
    rcases le_total x y with h | h
    · rw [hl.residuum_eq_one_iff.mpr h, hl.one_residuum]
      exact T.le_right _ _
    · rw [hl.residuum_eq_one_iff.mpr h, hl.one_residuum]
      exact T.le_left _ _
  | a7 => exact hl.residuum_eq_one_iff.mpr unitInterval.nonneg'

/-- What BL proves without additional axioms is a tautology of every continuous t-norm. -/
theorem Provable.isTautology (h : Provable ∅ φ) {T : TNorm} (hT : T.IsContinuous) :
    IsTautology T φ :=
  fun v => h.sound hT v (by simp)

/-! ### Derived theorems of BL and the deduction theorem -/

namespace Provable

/-- More axioms prove more. -/
theorem mono (h : Provable Γ φ) (hΓ : Γ ⊆ Δ) : Provable Δ φ := by
  induction h with
  | hyp h => exact .hyp (hΓ h)
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | a1 => exact .a1 _ _ _
  | a2 => exact .a2 _ _
  | a3 => exact .a3 _ _
  | a4 => exact .a4 _ _
  | a5a => exact .a5a _ _ _
  | a5b => exact .a5b _ _ _
  | a6 => exact .a6 _ _ _
  | a7 => exact .a7 _

/-- Implication is transitive. -/
theorem trans (h : Provable Γ (φ ⟶ ψ)) (h' : Provable Γ (ψ ⟶ χ)) : Provable Γ (φ ⟶ χ) :=
  ((a1 φ ψ χ).mp h).mp h'

theorem curry (h : Provable Γ (φ ＆ ψ ⟶ χ)) : Provable Γ (φ ⟶ ψ ⟶ χ) :=
  (a5b φ ψ χ).mp h

theorem uncurry (h : Provable Γ (φ ⟶ ψ ⟶ χ)) : Provable Γ (φ ＆ ψ ⟶ χ) :=
  (a5a φ ψ χ).mp h

/-- Weakening: `φ → (ψ → φ)`. -/
theorem weaken (φ ψ : Formula α) : Provable Γ (φ ⟶ ψ ⟶ φ) :=
  (a2 φ ψ).curry

/-- The premises of an implication can be exchanged. -/
theorem swap (h : Provable Γ (φ ⟶ ψ ⟶ χ)) : Provable Γ (ψ ⟶ φ ⟶ χ) :=
  ((a3 ψ φ).trans h.uncurry).curry

theorem refl (φ : Formula α) : Provable Γ (φ ⟶ φ) :=
  (weaken φ (φ ⟶ φ ⟶ φ)).swap.mp (weaken φ φ)

theorem top_intro : Provable Γ (top : Formula α) := refl bot

/-- Modus ponens as an implication. -/
theorem mp_imp (φ ψ : Formula α) : Provable Γ ((φ ⟶ ψ) ＆ φ ⟶ ψ) :=
  (refl (φ ⟶ ψ)).uncurry

/-- Two formulas prove their strong conjunction. -/
theorem conj_intro (φ ψ : Formula α) : Provable Γ (φ ⟶ ψ ⟶ φ ＆ ψ) :=
  (refl (φ ＆ ψ)).curry

/-- A strong conjunction implies its second member. -/
theorem conj_right (φ ψ : Formula α) : Provable Γ (φ ＆ ψ ⟶ ψ) :=
  (a3 φ ψ).trans (a2 ψ φ)

/-- The conjunction is monotone. -/
theorem conj_mono {φ' ψ' : Formula α} (h : Provable Γ (φ ⟶ φ')) (h' : Provable Γ (ψ ⟶ ψ')) :
    Provable Γ (φ ＆ ψ ⟶ φ' ＆ ψ') :=
  (h.trans (h'.trans (conj_intro φ' ψ').swap).swap).uncurry

/-- The strong conjunction is associative, in one direction. -/
theorem conj_assoc (φ ψ χ : Formula α) : Provable Γ (φ ＆ ψ ＆ χ ⟶ φ ＆ (ψ ＆ χ)) := by
  have h : Provable Γ (φ ⟶ ψ ⟶ χ ⟶ φ ＆ (ψ ＆ χ)) :=
    (conj_intro φ (ψ ＆ χ)).trans (a5b ψ χ _)
  exact h.uncurry.uncurry

theorem conj_assoc' (φ ψ χ : Formula α) : Provable Γ (φ ＆ (ψ ＆ χ) ⟶ φ ＆ ψ ＆ χ) := by
  have h : Provable Γ (φ ⟶ ψ ⟶ χ ⟶ φ ＆ ψ ＆ χ) := (conj_intro (φ ＆ ψ) χ).curry
  exact (h.trans (a5a ψ χ _)).uncurry

/-- Powers add up: `φⁿ⁺ᵐ → φⁿ & φᵐ`. -/
theorem pow_add (φ : Formula α) (n m : ℕ) : Provable Γ (φ.pow (n + m) ⟶ φ.pow n ＆ φ.pow m) := by
  induction n with
  | zero =>
    rw [Nat.zero_add]
    exact (conj_intro top (φ.pow m)).mp top_intro
  | succ n ih =>
    rw [Nat.succ_add]
    exact (conj_mono (refl φ) ih).trans (conj_assoc' _ _ _)

end Provable

/-- **Local deduction theorem.** `ψ` is provable from `Γ` and `φ` iff `φⁿ → ψ` is provable from `Γ`
for some `n`. A single `φ` need not be enough, since contraction can fail. -/
theorem provable_insert_iff :
    Provable (insert φ Γ) ψ ↔ ∃ n, Provable Γ (φ.pow n ⟶ ψ) := by
  constructor
  · intro h
    have lift {χ : Formula α} (h : Provable Γ χ) : ∃ n, Provable Γ (φ.pow n ⟶ χ) :=
      ⟨0, (Provable.weaken χ _).mp h⟩
    induction h with
    | hyp h =>
      rcases h with rfl | h
      · exact ⟨1, .a2 _ _⟩
      · exact lift (.hyp h)
    | mp _ _ ih₁ ih₂ =>
      obtain ⟨n, hn⟩ := ih₁
      obtain ⟨m, hm⟩ := ih₂
      exact ⟨n + m, (Provable.pow_add φ n m).trans
        ((Provable.conj_mono hn hm).trans (Provable.mp_imp _ _))⟩
    | a1 => exact lift (.a1 _ _ _)
    | a2 => exact lift (.a2 _ _)
    | a3 => exact lift (.a3 _ _)
    | a4 => exact lift (.a4 _ _)
    | a5a => exact lift (.a5a _ _ _)
    | a5b => exact lift (.a5b _ _ _)
    | a6 => exact lift (.a6 _ _ _)
    | a7 => exact lift (.a7 _)
  · rintro ⟨n, hn⟩
    refine (hn.mono (Set.subset_insert φ Γ)).mp ?_
    have hφ : Provable (insert φ Γ) φ := .hyp (Set.mem_insert φ Γ)
    clear hn
    induction n with
    | zero => exact .top_intro
    | succ n ih => exact ((Provable.conj_intro φ _).mp hφ).mp ih

/-! ### Characteristic axioms of stronger logics -/

section Characteristic

variable {T : TNorm} (p : α)

/-- Contraction `p → p & p`, the axiom that leads from BL to Gödel logic, is a tautology of a
left-continuous t-norm iff the t-norm is the minimum. -/
theorem isTautology_contraction_iff (hT : T.LeftContinuous) :
    IsTautology T (atom p ⟶ atom p ＆ atom p) ↔ T = TNorm.godel := by
  rw [← TNorm.forall_le_mul_self_iff]
  exact ⟨fun h x => hT.residuum_eq_one_iff.mp (h fun _ => x),
    fun h v => hT.residuum_eq_one_iff.mpr (h (v p))⟩

/-- Double negation `¬¬p → p`, the axiom that leads from BL to Łukasiewicz logic, is a tautology iff
the negation of the t-norm is an involution. -/
theorem isTautology_doubleNegation_iff (hT : T.LeftContinuous) :
    IsTautology T (neg (neg (atom p)) ⟶ atom p) ↔ Function.Involutive T.neg := by
  have key (x : I) : x ≤ T.neg (T.neg x) :=
    hT.le_residuum_iff.mpr (T.comm _ _ ▸ (hT.mul_neg x).le)
  exact ⟨fun h x => le_antisymm (hT.residuum_eq_one_iff.mp (h fun _ => x)) (key x),
    fun h v => hT.residuum_eq_one_iff.mpr (h (v p)).le⟩

/-- Excluded middle has the value `1` only when the atom has the value `0` or `1`. -/
theorem eval_excludedMiddle_iff (hT : T.IsContinuous) (v : α → I) :
    ((atom p).max (neg (atom p))).eval T v = 1 ↔ v p = 0 ∨ v p = 1 := by
  rw [eval_max v hT, eval_neg]
  exact hT.leftContinuous.sup_neg_eq_one_iff

/-- Excluded middle is not a tautology of any continuous t-norm. -/
theorem not_isTautology_excludedMiddle (hT : T.IsContinuous) :
    ¬ IsTautology T ((atom p).max (neg (atom p))) := by
  intro h
  have := (eval_excludedMiddle_iff p hT _).mp (h fun _ => half)
  rcases this with h | h <;> simpa using congrArg Subtype.val h

/-- Excluded middle is not provable in BL. -/
theorem not_provable_excludedMiddle : ¬ Provable ∅ ((atom p).max (neg (atom p))) := fun h =>
  not_isTautology_excludedMiddle p TNorm.isContinuous_godel
    (h.isTautology TNorm.isContinuous_godel)

/-- Contraction is not provable in BL. -/
theorem not_provable_contraction : ¬ Provable ∅ (atom p ⟶ atom p ＆ atom p) := fun h => by
  have h' := (isTautology_contraction_iff p TNorm.isContinuous_product.leftContinuous).mp
    (h.isTautology TNorm.isContinuous_product)
  have := congrArg (fun T : TNorm => ((T half half : I) : ℝ)) h'
  simp only [TNorm.godel_apply, min_self, TNorm.product_apply, Set.Icc.coe_mul, coe_half] at this
  norm_num at this

/-- Double negation is not provable in BL. -/
theorem not_provable_doubleNegation : ¬ Provable ∅ (neg (neg (atom p)) ⟶ atom p) := fun h => by
  have hT := TNorm.isContinuous_godel.leftContinuous
  have := (isTautology_doubleNegation_iff p hT).mp (h.isTautology TNorm.isContinuous_godel) half
  rw [hT.neg_eq TNorm.godel_eq_zero, hT.neg_eq TNorm.godel_eq_zero] at this
  split_ifs at this <;> simpa using congrArg Subtype.val this

end Characteristic

end FuzzyLogic
