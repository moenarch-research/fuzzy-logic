/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FuzzyLogic
import Mathlib.Data.Fintype.Pi

/-! Exhaustive checks with finitely many truth values: the axioms of BL, and laws that hold in one
logic and fail in another. Every failure is a failure on the unit interval as well, by
`IsTautology.evalFin_lukasiewicz` and `IsTautology.evalFin_godel`. -/

namespace FuzzyLogicTest

open FuzzyLogic TNorm Formula

/-- The two finite implications are the residua of the two finite conjunctions: `k` is at most
`i ⇒ j` iff the conjunction of `i` and `k` is at most `j`. This determines an implication. -/
example : ∀ i j k : Fin 6,
    (lukConj i k ≤ j ↔ k ≤ lukImp i j) ∧ (min i k ≤ j ↔ k ≤ godelImp i j) := by
  decide +kernel

/-- The finite Łukasiewicz conjunction is commutative and associative, and `n` is its unit. -/
example : ∀ i j k : Fin 6, lukConj i j = lukConj j i ∧
    lukConj (lukConj i j) k = lukConj i (lukConj j k) ∧ lukConj i 5 = i := by
  decide +kernel

/-- Shorthand for atoms. -/
local notation "p" => (atom 0 : Formula (Fin 3))
/-- Shorthand for atoms. -/
local notation "q" => (atom 1 : Formula (Fin 3))
/-- Shorthand for atoms. -/
local notation "r" => (atom 2 : Formula (Fin 3))

/-- The formula has the greatest value in the Łukasiewicz chain with `n + 1` elements. -/
def validLuk (n : ℕ) (φ : Formula (Fin 3)) : Prop :=
  ∀ v : Fin 3 → Fin (n + 1), evalFin lukConj lukImp v φ = Fin.last n

/-- The formula has the greatest value in the Gödel chain with `n + 1` elements. -/
def validGodel (n : ℕ) (φ : Formula (Fin 3)) : Prop :=
  ∀ v : Fin 3 → Fin (n + 1), evalFin min godelImp v φ = Fin.last n

instance (n : ℕ) (φ : Formula (Fin 3)) : Decidable (validLuk n φ) := by
  unfold validLuk; infer_instance

instance (n : ℕ) (φ : Formula (Fin 3)) : Decidable (validGodel n φ) := by
  unfold validGodel; infer_instance

theorem not_isTautology_lukasiewicz {n : ℕ} (hn : n ≠ 0) {φ : Formula (Fin 3)}
    (h : ¬ validLuk n φ) : ¬ IsTautology lukasiewicz φ := fun ht =>
  h fun v => ht.evalFin_lukasiewicz hn v

theorem not_isTautology_godel {n : ℕ} (hn : n ≠ 0) {φ : Formula (Fin 3)}
    (h : ¬ validGodel n φ) : ¬ IsTautology godel φ := fun ht =>
  h fun v => ht.evalFin_godel hn v

/-- The axioms A1 to A7 of BL for three atoms. -/
def axioms : List (Formula (Fin 3)) :=
  [(p ⟶ q) ⟶ (q ⟶ r) ⟶ p ⟶ r, p ＆ q ⟶ p, p ＆ q ⟶ q ＆ p, p ＆ (p ⟶ q) ⟶ q ＆ (q ⟶ p),
    (p ⟶ q ⟶ r) ⟶ p ＆ q ⟶ r, (p ＆ q ⟶ r) ⟶ p ⟶ q ⟶ r,
    ((p ⟶ q) ⟶ r) ⟶ ((q ⟶ p) ⟶ r) ⟶ r, bot ⟶ p]

/-- All axioms hold for all 125 valuations with five truth values, in both logics. -/
example : ∀ φ ∈ axioms, validLuk 4 φ := by decide +kernel
example : ∀ φ ∈ axioms, validGodel 4 φ := by decide +kernel

/-- Contraction: Gödel, not Łukasiewicz. -/
example : validGodel 4 (p ⟶ p ＆ p) ∧ ¬ IsTautology lukasiewicz (p ⟶ p ＆ p) :=
  ⟨by decide +kernel, not_isTautology_lukasiewicz (n := 2) (by decide) (by decide +kernel)⟩

/-- Double negation: Łukasiewicz, not Gödel. -/
example : validLuk 4 (neg (neg p) ⟶ p) ∧ ¬ IsTautology godel (neg (neg p) ⟶ p) :=
  ⟨by decide +kernel, not_isTautology_godel (n := 2) (by decide) (by decide +kernel)⟩

/-- Weak excluded middle: Gödel, not Łukasiewicz. -/
example : validGodel 4 ((neg p).max (neg (neg p))) ∧
    ¬ IsTautology lukasiewicz ((neg p).max (neg (neg p))) :=
  ⟨by decide +kernel, not_isTautology_lukasiewicz (n := 2) (by decide) (by decide +kernel)⟩

/-- Peirce's law and excluded middle: neither. -/
example : ∀ φ ∈ [((p ⟶ q) ⟶ p) ⟶ p, (p).max (neg p)],
    ¬ IsTautology lukasiewicz φ ∧ ¬ IsTautology godel φ := by
  have h : ∀ φ ∈ [((p ⟶ q) ⟶ p) ⟶ p, (p).max (neg p)], ¬ validLuk 2 φ ∧ ¬ validGodel 2 φ := by
    decide +kernel
  exact fun φ hφ => ⟨not_isTautology_lukasiewicz (by decide) (h φ hφ).1,
    not_isTautology_godel (by decide) (h φ hφ).2⟩

/-- Prelinearity: both. -/
example : validLuk 4 ((p ⟶ q).max (q ⟶ p)) ∧ validGodel 4 ((p ⟶ q).max (q ⟶ p)) := by
  decide +kernel

/-- In Łukasiewicz logic two uses of a premise can be contracted to one with two truth values, but
not with three. With three values, three uses can be contracted to two. -/
example : validLuk 1 ((p ⟶ p ⟶ q) ⟶ p ⟶ q) ∧ ¬ validLuk 2 ((p ⟶ p ⟶ q) ⟶ p ⟶ q) ∧
    validLuk 2 ((p ⟶ p ⟶ p ⟶ q) ⟶ p ⟶ p ⟶ q) := by
  decide +kernel

/-- With two truth values both chains are the classical truth table. -/
example : ∀ φ ∈ axioms ++
      [p ⟶ p ＆ p, neg (neg p) ⟶ p, (p).max (neg p), ((p ⟶ q) ⟶ p) ⟶ p, p, p ⟶ q],
    validLuk 1 φ ↔ validGodel 1 φ := by
  decide +kernel

end FuzzyLogicTest
