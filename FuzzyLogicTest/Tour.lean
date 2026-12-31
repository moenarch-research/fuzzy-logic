/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import FuzzyLogic

/-!
# One grain less is still a heap

A hundred grains of sand are a heap. If a heap loses one grain, it is still a heap. So ninety-nine
grains are a heap, and ninety-eight, and so on. After a hundred steps: no grain at all is a heap.

Each step looks right and the end is absurd. The argument is more than two thousand years old. One
answer is that “is a heap” is not simply true or false. It can be true to a **degree**, a number
between 0 and 1. Then “one grain less is still a heap” is *nearly* true. And a hundred nearly true
steps can lead to something false.

**Fuzzy logic** calculates with such degrees. For that one has to say what “and” and “if … then”
mean for sentences that are half true.
-/

namespace FuzzyLogicTest.Tour

open FuzzyLogic TNorm unitInterval

/-!
# There is more than one “and”

Suppose that `p` is true to the degree 0.8 and `q` to the degree 0.6. How true is “`p` and `q`”?
There are several sensible answers. The library calls them `godel`, `product` and `lukasiewicz`:

| “And” | Rule | 0.8 and 0.6 |
| --- | --- | --- |
| minimum (Gödel) | the smaller of the two | 0.6 |
| product | multiply | 0.48 |
| Łukasiewicz | add and subtract 1, but not below 0 | 0.4 |

![Three readings of “x and 0.6”](docs/and.svg)

What they have in common is the definition of a **t-norm**: the order of the two sentences does not
matter, three sentences can be grouped in any way, a truer sentence never makes the result less
true, and “`x` and 1” is `x`. `I` is the interval from 0 to 1.
-/

/-- The degree 0.8. -/
noncomputable def p : I := ⟨0.8, by norm_num, by norm_num⟩

/-- The degree 0.6. -/
noncomputable def q : I := ⟨0.6, by norm_num, by norm_num⟩

example : (product p q : ℝ) = 0.48 := by
  change (0.8 * 0.6 : ℝ) = 0.48
  norm_num

example : (lukasiewicz p q : ℝ) = 0.4 := by
  rw [coe_lukasiewicz]
  norm_num [p, q]

/-- No t-norm gives more than the minimum. -/
example (T : TNorm) (x y : I) : T x y ≤ min x y := T.le_godel x y

/-!
# “And” determines “if … then”

What is the degree of “if `x` then `y`”? It should be as high as possible. But “`x` and the
implication” must not be truer than `y`, or else one could conclude too much. So take the largest
`z` for which “`x` and `z`” is at most `y`. This is the **residuum** of the t-norm. For 0.8 and 0.6:

| “And” | If 0.8 then 0.6 |
| --- | --- |
| minimum | 0.6 |
| product | 0.6 / 0.8 = 0.75 |
| Łukasiewicz | 1 - 0.8 + 0.6 = 0.8 |

If `x` is at most as true as `y`, the implication has the degree 1. Does the largest `z` always
exist? Not for every t-norm. It exists exactly for those that are continuous from the left. In Lean
the condition `GaloisConnection (T x) (r x)` says: `T x z ≤ y` if and only if `z ≤ r x y`.
-/

example (T : TNorm) :
    T.LeftContinuous ↔ ∃ r : I → I → I, ∀ x, GaloisConnection (T x) (r x) :=
  T.leftContinuous_iff_exists_residuum

example : (lukasiewicz.residuum p q : ℝ) = 0.8 := by
  rw [coe_residuum_lukasiewicz]
  norm_num [p, q]

/-!
# A hundred small doubts make one certainty

Back to the sand. Let every grain count the same: 100 grains are a heap to the degree 1, 50 grains
to the degree 0.5, and no grain to the degree 0. With the “if … then” of Łukasiewicz, each step of
the argument is true to the degree 0.99.
-/

example : heap 100 100 = 1 ∧ heap 100 0 = 0 ∧
    ∀ i < 100, (lukasiewicz.residuum (heap 100 (i + 1)) (heap 100 i) : ℝ) = 0.99 := by
  obtain ⟨full, empty, step⟩ := lukasiewicz_sorites (n := 100) (by norm_num)
  exact ⟨full, empty, fun i hi => (step i hi).trans (by norm_num)⟩

/-!
So the premises are nearly true and the conclusion is false. The argument is not to blame: the
conclusion is always at least as true as *all premises together* (`sorites_bound`). But all of them
together are not nearly true. The doubts add up, and after a hundred steps nothing is left.

![Degree that is left after up to a hundred steps](docs/steps.svg)

The picture shows how true `k` steps of degree 0.99 are together. This depends on the “and”.
-/

example (c : I) (hc : (c : ℝ) = 1 - 1 / (100 : ℕ)) {k : ℕ} (hk : k ≤ 100) :
    (lukasiewicz.iterate (fun _ => c) k : ℝ) = 1 - k / (100 : ℕ) :=
  iterate_lukasiewicz c hc hk

example (c : I) (k : ℕ) : product.iterate (fun _ => c) k = c ^ k :=
  iterate_product c k

/-- With the minimum, a premise can be repeated without loss. -/
example (c : I) {k : ℕ} (hk : k ≠ 0) : godel.iterate (fun _ => c) k = c :=
  iterate_godel c hk

/-!
With the minimum or the product this way out is closed. If the first premise is fully true and the
conclusion fully false, then one of the steps must be fully false, whatever degrees one chooses. In
other words, there would be a grain that makes the difference between a heap and no heap.
-/

example {degree : ℕ → I} (full : degree 100 = 1) (empty : degree 0 = 0) :
    ∃ i < 100, godel.residuum (degree (i + 1)) (degree i) = 0 :=
  exists_residuum_eq_zero isContinuous_godel.leftContinuous godel_eq_zero full empty

/-!
# Saying it twice makes it less true

“It is a heap or it is not a heap” is fully true only if “it is a heap” is fully true or fully
false. This holds for each t-norm that is continuous from the left. “Not `x`” means “if `x` then 0”.
-/

example {T : TNorm} (hT : T.LeftContinuous) (x : I) :
    max x (T.neg x) = 1 ↔ x = 0 ∨ x = 1 :=
  hT.sup_neg_eq_one_iff

/-!
Another law seems too obvious to be mentioned: `x` is as good as “`x` and `x`”. It fails too. With
the product, 0.8 becomes 0.64. Of all t-norms, the minimum is the only one for which it holds.
-/

example (T : TNorm) : (∀ x, x ≤ T x x) ↔ T = godel := TNorm.forall_le_mul_self_iff

/-!
# What holds for every “and”

Must one choose a t-norm before one can prove anything? No. Petr Hájek's **basic logic** BL has a
short list of axioms and one rule. Everything that it proves is fully true for every continuous
t-norm. `＆` is “and”, `⟶` is “if … then”.
-/

example {α : Type} {φ : Formula α} (h : Provable ∅ φ)
    {T : TNorm} (hT : T.IsContinuous) : IsTautology T φ :=
  h.isTautology hT

/-!
In BL one has to count how often a premise is used. If `ψ` can be proved with the help of `φ`, then
one can prove “if `φ` and `φ` and … and `φ`, then `ψ`”, for some number of repetitions.
-/

open Formula in
example {α : Type} {Γ : Set (Formula α)} {φ ψ : Formula α} :
    Provable (insert φ Γ) ψ ↔ ∃ n, Provable Γ (φ.pow n ⟶ ψ) :=
  provable_insert_iff

/-- If one adds “`φ` or not `φ`” to BL for all `φ`, one gets ordinary logic, with the truth values
true and false. This is proved in both directions. -/
example {α : Type} {Γ : Set (Formula α)} {φ : Formula α} :
    Provable (Γ ∪ excludedMiddle α) φ ↔
      ∀ v : α → Prop, (∀ ψ ∈ Γ, ψ.Holds v) → φ.Holds v :=
  provable_excludedMiddle_iff

/-!
Is everything provable in BL that is fully true for every continuous t-norm? The answer is known to
be yes, but that is not proved here.
-/

end FuzzyLogicTest.Tour
