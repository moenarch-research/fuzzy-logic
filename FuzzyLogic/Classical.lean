/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import FuzzyLogic.BasicLogic
public import Mathlib.Order.Zorn

/-!
# Classical logic inside fuzzy logic

* `eval_ofProp`: on the truth values `0` and `1` every t-norm gives the classical truth tables.
* `IsTautology.holds`: so a tautology of any t-norm is a classical tautology.
* `provable_excludedMiddle_iff`: BL with excluded middle as an additional axiom scheme is sound and
  complete for classical two-valued semantics, also for consequence from a set of premises.

## References

* P. Hájek, *Metamathematics of Fuzzy Logic* (1998)
-/

@[expose] public section

namespace FuzzyLogic

open unitInterval Formula

universe u

variable {α : Type u} {Γ : Set (Formula α)} {φ ψ χ : Formula α}

/-- Classical truth of a formula, where both conjunctions are "and". -/
def Formula.Holds (v : α → Prop) : Formula α → Prop
  | atom p => v p
  | bot => False
  | conj φ ψ => φ.Holds v ∧ ψ.Holds v
  | imp φ ψ => φ.Holds v → ψ.Holds v

theorem holds_neg {v : α → Prop} : (neg φ).Holds v ↔ ¬ φ.Holds v := Iff.rfl

/-- For classical truth the weak conjunction is "and". -/
theorem holds_min {v : α → Prop} : (φ.min ψ).Holds v ↔ φ.Holds v ∧ ψ.Holds v := by
  simp only [Formula.min, Holds]; tauto

/-- For classical truth the disjunction is "or". -/
theorem holds_max {v : α → Prop} : (φ.max ψ).Holds v ↔ φ.Holds v ∨ ψ.Holds v := by
  simp only [Formula.max, holds_min, Holds]; tauto

open Classical in
/-- The degree of a classical truth value: `1` for true and `0` for false. -/
noncomputable def ofProp (p : Prop) : I :=
  if p then 1 else 0

theorem ofProp_eq_one_iff {p : Prop} : ofProp p = 1 ↔ p := by
  unfold ofProp; split_ifs with h <;> simp [h]

/-- On the truth values `0` and `1` every t-norm and its residuum are the classical connectives. -/
theorem eval_ofProp (T : TNorm) (v : α → Prop) (φ : Formula α) :
    φ.eval T (fun p => ofProp (v p)) = ofProp (φ.Holds v) := by
  have hres : ∀ y, T.residuum 0 y = 1 := fun y =>
    le_antisymm unitInterval.le_one' (le_sSup (by simp))
  have hres' : T.residuum 1 1 = 1 := le_antisymm unitInterval.le_one' (le_sSup (by simp))
  have hres₀ : T.residuum 1 0 = 0 :=
    le_antisymm (sSup_le fun z hz => by simpa using hz) unitInterval.nonneg'
  induction φ with
  | atom p => rfl
  | bot => simp [eval, Holds, ofProp]
  | conj φ ψ ihφ ihψ =>
    rw [eval, ihφ, ihψ]
    by_cases h : φ.Holds v <;> by_cases h' : ψ.Holds v <;> simp [ofProp, Holds, h, h']
  | imp φ ψ ihφ ihψ =>
    rw [eval, ihφ, ihψ]
    by_cases h : φ.Holds v <;> by_cases h' : ψ.Holds v <;>
      simp [ofProp, Holds, h, h', hres, hres', hres₀]

/-- A 1-tautology of any t-norm is a classical tautology. -/
theorem IsTautology.holds {T : TNorm} (h : IsTautology T φ) (v : α → Prop) : φ.Holds v :=
  ofProp_eq_one_iff.mp (eval_ofProp T v φ ▸ h _)

/-! ### BL with excluded middle -/

/-- All instances of excluded middle `φ ∨ ¬φ`. -/
def excludedMiddle (α : Type u) : Set (Formula α) :=
  Set.range fun φ : Formula α => φ.max (neg φ)

namespace Provable

/-- Proof by cases. -/
theorem max_elim (h : Provable Γ (φ ⟶ χ)) (h' : Provable Γ (ψ ⟶ χ)) :
    Provable Γ (φ.max ψ ⟶ χ) := by
  have h₁ : Provable Γ (φ.max ψ ⟶ (φ ⟶ ψ) ⟶ ψ) := a2 _ _
  have h₂ : Provable Γ (φ.max ψ ⟶ (ψ ⟶ φ) ⟶ φ) := (a4 _ _).trans (a2 _ _)
  have post {A B : Formula α} (hA : Provable Γ (φ.max ψ ⟶ A ⟶ B)) (hB : Provable Γ (B ⟶ χ)) :
      Provable Γ (A ⟶ φ.max ψ ⟶ χ) := (hA.uncurry.trans hB).curry.swap
  exact ((a6 φ ψ _).mp (post h₁ h')).mp (post h₂ h)

/-- From a formula and its negation anything follows. -/
theorem exfalso (φ ψ : Formula α) : Provable Γ (neg φ ⟶ φ ⟶ ψ) :=
  ((mp_imp φ bot).trans (a7 ψ)).curry

variable (hΓ : excludedMiddle α ⊆ Γ)
include hΓ

/-- With excluded middle, what follows from `φ` and from `¬φ` is provable. -/
theorem by_cases (h : Provable Γ (φ ⟶ χ)) (h' : Provable Γ (neg φ ⟶ χ)) : Provable Γ χ :=
  (max_elim h h').mp (hyp (hΓ (Set.mem_range_self φ)))

/-- Excluded middle gives contraction. -/
theorem contraction (φ : Formula α) : Provable Γ (φ ⟶ φ ＆ φ) :=
  by_cases hΓ (conj_intro φ φ) (exfalso φ _)

/-- With excluded middle the deduction theorem has its classical form. -/
theorem deduction (h : Provable (insert φ Γ) ψ) : Provable Γ (φ ⟶ ψ) := by
  obtain ⟨n, hn⟩ := provable_insert_iff.mp h
  refine Provable.trans ?_ hn
  clear hn
  induction n with
  | zero => exact (weaken top φ).mp top_intro
  | succ n ih => exact (contraction hΓ φ).trans (conj_mono (refl φ) ih)

end Provable

/-- Provability from the union of a nonempty chain is provability from a member. -/
theorem Provable.exists_mem_of_isChain {c : Set (Set (Formula α))} (hc : IsChain (· ⊆ ·) c)
    (hne : c.Nonempty) (h : Provable (⋃₀ c) φ) : ∃ Δ ∈ c, Provable Δ φ := by
  have axm {χ : Formula α} (h : ∀ Δ, Provable Δ χ) : ∃ Δ ∈ c, Provable Δ χ :=
    let ⟨Δ, hΔ⟩ := hne; ⟨Δ, hΔ, h Δ⟩
  induction h with
  | hyp h => exact let ⟨Δ, hΔ, h⟩ := h; ⟨Δ, hΔ, .hyp h⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, p₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, p₂⟩ := ih₂
    rcases hc.total h₁ h₂ with h | h
    · exact ⟨Δ₂, h₂, (p₁.mono h).mp p₂⟩
    · exact ⟨Δ₁, h₁, p₁.mp (p₂.mono h)⟩
  | a1 => exact axm fun _ => .a1 _ _ _
  | a2 => exact axm fun _ => .a2 _ _
  | a3 => exact axm fun _ => .a3 _ _
  | a4 => exact axm fun _ => .a4 _ _
  | a5a => exact axm fun _ => .a5a _ _ _
  | a5b => exact axm fun _ => .a5b _ _ _
  | a6 => exact axm fun _ => .a6 _ _ _
  | a7 => exact axm fun _ => .a7 _

/-- If `φ` is not provable from `Γ`, and `Γ` has excluded middle, then a classical valuation makes
`Γ` true and `φ` false. -/
theorem exists_valuation (hΓ : excludedMiddle α ⊆ Γ) (h : ¬ Provable Γ φ) :
    ∃ v : α → Prop, (∀ ψ ∈ Γ, ψ.Holds v) ∧ ¬ φ.Holds v := by
  obtain ⟨M, hΓM, hM⟩ := zorn_subset_nonempty {Δ | ¬ Provable Δ φ}
    (fun c hc hchain hne => ⟨⋃₀ c, fun hp =>
      let ⟨_, hΔ, hp⟩ := hp.exists_mem_of_isChain hchain hne; hc hΔ hp,
      fun _ => Set.subset_sUnion_of_mem⟩) Γ h
  have hMφ : ¬ Provable M φ := hM.prop
  have hem : excludedMiddle α ⊆ M := hΓ.trans hΓM
  have out {ψ : Formula α} (hψ : ψ ∉ M) : Provable M (ψ ⟶ φ) := by
    refine Provable.deduction hem (by_contra fun hn => hψ ?_)
    exact hM.le_of_ge hn (Set.subset_insert ψ M) (Set.mem_insert ψ M)
  have closed {ψ : Formula α} (hψ : Provable M ψ) : ψ ∈ M :=
    by_contra fun hn => hMφ ((out hn).mp hψ)
  have hneg {ψ : Formula α} (hψ : ψ ∉ M) : neg ψ ∈ M :=
    by_contra fun hn => hMφ (.by_cases hem (out hψ) (out hn))
  have truth (ψ : Formula α) : ψ.Holds (fun p => atom p ∈ M) ↔ ψ ∈ M := by
    induction ψ with
    | atom p => exact Iff.rfl
    | bot => exact iff_of_false id fun hb => hMφ ((Provable.a7 φ).mp (.hyp hb))
    | conj ψ χ ihψ ihχ =>
      rw [Holds, ihψ, ihχ]
      exact ⟨fun ⟨h₁, h₂⟩ => closed (((Provable.conj_intro ψ χ).mp (.hyp h₁)).mp (.hyp h₂)),
        fun h => ⟨closed ((Provable.a2 ψ χ).mp (.hyp h)),
          closed ((Provable.conj_right ψ χ).mp (.hyp h))⟩⟩
    | imp ψ χ ihψ ihχ =>
      rw [Holds, ihψ, ihχ]
      refine ⟨fun h => ?_, fun h h' => closed (.mp (.hyp h) (.hyp h'))⟩
      by_cases hψ : ψ ∈ M
      · exact closed ((Provable.weaken χ ψ).mp (.hyp (h hψ)))
      · exact closed ((Provable.exfalso ψ χ).mp (.hyp (hneg hψ)))
  exact ⟨_, fun ψ hψ => (truth ψ).mpr (hΓM hψ), fun hφ => hMφ (.hyp ((truth φ).mp hφ))⟩

/-- **BL with excluded middle is classical logic.** `φ` is provable in BL from `Γ` and the instances
of excluded middle iff every classical valuation that makes `Γ` true makes `φ` true. -/
theorem provable_excludedMiddle_iff : Provable (Γ ∪ excludedMiddle α) φ ↔
    ∀ v : α → Prop, (∀ ψ ∈ Γ, ψ.Holds v) → φ.Holds v := by
  constructor
  · intro h v hv
    refine ofProp_eq_one_iff.mp ((eval_ofProp TNorm.godel v φ).symm.trans
      (h.sound TNorm.isContinuous_godel _ fun ψ hψ => ?_))
    rw [eval_ofProp, ofProp_eq_one_iff]
    rcases hψ with hψ | hψ
    · exact hv ψ hψ
    obtain ⟨ψ, rfl⟩ := Set.mem_range.mp hψ
    exact holds_max.mpr (Classical.em _)
  · intro h
    by_contra hn
    obtain ⟨v, hv, hφ⟩ := exists_valuation Set.subset_union_right hn
    exact hφ (h v fun ψ hψ => hv ψ (.inl hψ))

end FuzzyLogic
