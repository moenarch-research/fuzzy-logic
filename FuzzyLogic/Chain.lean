/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FuzzyLogic.BasicLogic

/-!
# Finitely many truth values

The degrees `0, 1/n, …, 1` are closed under the Łukasiewicz and the Gödel operations. On them the
value of a formula can be computed. A formula that fails there is not a tautology.

* `evalFin`: evaluation with truth values in `Fin (n + 1)`, for given tables of the conjunction and
  the implication.
* `eval_lukasiewicz_degree`, `eval_godel_degree`: the computed value is the value on the unit
  interval.
* `IsTautology.evalFin_lukasiewicz`, `IsTautology.evalFin_godel`: how to refute a tautology by
  computation.
-/

@[expose] public section

namespace FuzzyLogic

open unitInterval Formula

universe u

variable {α : Type u} {n : ℕ}

/-- The degree `k / n`. For `n = 0` this is `0`. -/
noncomputable def degree (n : ℕ) (k : Fin (n + 1)) : I :=
  ⟨k / n, div_mem k.val.cast_nonneg n.cast_nonneg (by exact_mod_cast Nat.lt_succ_iff.mp k.2)⟩

/-- Evaluation of a formula with truth values `0, …, n`, for given tables of the connectives. -/
def evalFin (conj imp : Fin (n + 1) → Fin (n + 1) → Fin (n + 1)) (v : α → Fin (n + 1)) :
    Formula α → Fin (n + 1)
  | atom p => v p
  | bot => 0
  | .conj φ ψ => conj (evalFin conj imp v φ) (evalFin conj imp v ψ)
  | .imp φ ψ => imp (evalFin conj imp v φ) (evalFin conj imp v ψ)

/-- The Łukasiewicz conjunction on `0, …, n`: `i + j - n`, cut off at `0`. -/
def lukConj (i j : Fin (n + 1)) : Fin (n + 1) := ⟨i + j - n, by omega⟩

/-- The Łukasiewicz implication on `0, …, n`: `n - i + j`, cut off at `n`. -/
def lukImp (i j : Fin (n + 1)) : Fin (n + 1) := ⟨Min.min n (n - i + j), by omega⟩

/-- The Gödel implication on `0, …, n`. -/
def godelImp (i j : Fin (n + 1)) : Fin (n + 1) := if i ≤ j then Fin.last n else j

theorem degree_zero : degree n 0 = 0 := Subtype.ext (by simp [degree])

theorem degree_last (hn : n ≠ 0) : degree n (Fin.last n) = 1 :=
  Subtype.ext (by simp [degree, hn])

/-- The degrees are in the same order as the numbers. -/
theorem degree_le_degree (hn : n ≠ 0) {i j : Fin (n + 1)} : degree n i ≤ degree n j ↔ i ≤ j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  change (i / n : ℝ) ≤ j / n ↔ _
  rw [div_le_div_iff_of_pos_right hn', Nat.cast_le, Fin.le_def]

/-- Different numbers have different degrees. -/
theorem degree_injective (hn : n ≠ 0) : Function.Injective (degree n) := fun _ _ h =>
  le_antisymm ((degree_le_degree hn).mp h.le) ((degree_le_degree hn).mp h.ge)

/-- Only the last number has the degree `1`. -/
theorem degree_eq_one_iff (hn : n ≠ 0) {i : Fin (n + 1)} : degree n i = 1 ↔ i = Fin.last n := by
  rw [← degree_last hn, (degree_injective hn).eq_iff]

/-- If the tables describe a t-norm and its residuum on the degrees, then the computed value of a
formula is its value on the unit interval. -/
theorem eval_degree {T : TNorm} {conj imp : Fin (n + 1) → Fin (n + 1) → Fin (n + 1)}
    (hconj : ∀ i j, T (degree n i) (degree n j) = degree n (conj i j))
    (himp : ∀ i j, T.residuum (degree n i) (degree n j) = degree n (imp i j))
    (v : α → Fin (n + 1)) (φ : Formula α) :
    φ.eval T (fun p => degree n (v p)) = degree n (evalFin conj imp v φ) := by
  induction φ with
  | atom => rfl
  | bot => exact degree_zero.symm
  | conj φ ψ ihφ ihψ => rw [eval, ihφ, ihψ, hconj, evalFin]
  | imp φ ψ ihφ ihψ => rw [eval, ihφ, ihψ, himp, evalFin]

/-- The computation with `lukConj` and `lukImp` is correct. -/
theorem eval_lukasiewicz_degree (hn : n ≠ 0) (v : α → Fin (n + 1)) (φ : Formula α) :
    φ.eval .lukasiewicz (fun p => degree n (v p)) = degree n (evalFin lukConj lukImp v φ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine eval_degree (fun i j => Subtype.ext ?_) (fun i j => Subtype.ext ?_) v φ
  · change Max.max 0 (i / n + j / n - 1 : ℝ) = ((i + j - n : ℕ) : ℝ) / n
    have e : (i / n + j / n - 1 : ℝ) = (i + j - n) / n := by field_simp
    rw [e]
    rcases le_total n (i + j : ℕ) with h | h
    · have h' : (n : ℝ) ≤ i + j := by exact_mod_cast h
      rw [max_eq_right (div_nonneg (by linarith) hn'.le)]
      push_cast [Nat.cast_sub h]
      rfl
    · have h' : (i + j : ℝ) ≤ n := by exact_mod_cast h
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hn'.le),
        Nat.sub_eq_zero_of_le h]
      simp
  · rw [TNorm.coe_residuum_lukasiewicz]
    change Min.min 1 (1 - i / n + j / n : ℝ) = ((Min.min n (n - i + j) : ℕ) : ℝ) / n
    have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.2
    have e : (1 - i / n + j / n : ℝ) = (n - i + j) / n := by field_simp
    rw [e, Nat.cast_min, ← min_div_div_right hn'.le, div_self hn'.ne']
    push_cast [Nat.cast_sub hi]
    rfl

/-- The computation with the minimum and `godelImp` is correct. -/
theorem eval_godel_degree (hn : n ≠ 0) (v : α → Fin (n + 1)) (φ : Formula α) :
    φ.eval .godel (fun p => degree n (v p)) = degree n (evalFin Min.min godelImp v φ) := by
  refine eval_degree (fun i j => ?_) (fun i j => ?_) v φ
  · exact ((show Monotone (degree n) from fun _ _ => (degree_le_degree hn).mpr).map_min).symm
  · rw [TNorm.residuum_godel_apply, godelImp]
    simp only [degree_le_degree hn]
    split_ifs
    · exact (degree_last hn).symm
    · rfl

/-- A tautology of the Łukasiewicz t-norm has the greatest value in every finite computation. -/
theorem IsTautology.evalFin_lukasiewicz {φ : Formula α} (h : IsTautology .lukasiewicz φ)
    (hn : n ≠ 0) (v : α → Fin (n + 1)) : evalFin lukConj lukImp v φ = Fin.last n :=
  (degree_eq_one_iff hn).mp ((eval_lukasiewicz_degree hn v φ).symm.trans (h _))

/-- A tautology of the Gödel t-norm has the greatest value in every finite computation. -/
theorem IsTautology.evalFin_godel {φ : Formula α} (h : IsTautology .godel φ)
    (hn : n ≠ 0) (v : α → Fin (n + 1)) : evalFin Min.min godelImp v φ = Fin.last n :=
  (degree_eq_one_iff hn).mp ((eval_godel_degree hn v φ).symm.trans (h _))

end FuzzyLogic
