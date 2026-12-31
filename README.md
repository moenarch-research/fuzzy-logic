# fuzzy-logic

[![CI](https://github.com/moenarch-research/fuzzy-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/fuzzy-logic/actions/workflows/ci.yml)

Triangular norms on the unit interval and Hájek’s basic fuzzy logic, in Lean 4 on top of Mathlib.

## Contents

| Module | What it covers |
| --- | --- |
| [`FuzzyLogic.TNorm`](FuzzyLogic/TNorm.lean) | t-norms and their order; minimum, product, Łukasiewicz, nilpotent minimum and drastic product; left-continuity and continuity |
| [`FuzzyLogic.Residuum`](FuzzyLogic/Residuum.lean) | residua; a residuum exists iff the t-norm is left-continuous; explicit residua; prelinearity, divisibility, negation, excluded middle and contraction |
| [`FuzzyLogic.BasicLogic`](FuzzyLogic/BasicLogic.lean) | Hájek’s logic BL as a Hilbert system; soundness for continuous t-norms; the local deduction theorem; what BL does not prove |
| [`FuzzyLogic.Classical`](FuzzyLogic/Classical.lean) | truth values `0` and `1`; BL with excluded middle is sound and complete for classical logic |
| [`FuzzyLogic.Chain`](FuzzyLogic/Chain.lean) | evaluation with the finitely many degrees `0, 1/n, …, 1`, for counterexamples by `decide` |
| [`FuzzyLogic.Sorites`](FuzzyLogic/Sorites.lean) | the sorites paradox with degrees of truth |

For example:

```lean
theorem TNorm.leftContinuous_iff_exists_residuum :
    T.LeftContinuous ↔ ∃ r : I → I → I, ∀ x, GaloisConnection (T x) (r x)

theorem TNorm.LeftContinuous.isContinuous_iff_divisible (h : T.LeftContinuous) :
    T.IsContinuous ↔ ∀ x y, T x (T.residuum x y) = min x y

theorem Provable.isTautology (h : Provable ∅ φ) {T : TNorm} (hT : T.IsContinuous) :
    IsTautology T φ
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "FuzzyLogic"
git = "https://github.com/moenarch-research/fuzzy-logic"
rev = "v0.1.0"
```

Then `import FuzzyLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The logic is propositional. BL is proved sound for continuous t-norms. Its completeness (Hájek for BL-algebras, Cignoli, Esteva, Godo and Torrens for continuous t-norms) is not formalised, and there is no class of BL-algebras. The only completeness theorem here is the one for BL with excluded middle and classical valuations.

Contraction is shown to single out the minimum among all t-norms. For double negation the library proves only that it is a tautology iff the negation of the t-norm is an involution. The representation of continuous t-norms as ordinal sums (Mostert and Shields), and that a continuous t-norm with involutive negation is isomorphic to the one of Łukasiewicz, are not formalised.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests also evaluate the axioms of BL, and laws that separate Łukasiewicz, Gödel and classical logic, for all valuations in finite chains.

## References

* P. Hájek, *Metamathematics of Fuzzy Logic* (1998)
* E. P. Klement, R. Mesiar and E. Pap, *Triangular Norms* (2000)
* R. Cignoli, F. Esteva, L. Godo and A. Torrens, *Basic Fuzzy Logic is the logic of continuous t-norms and their residua*, Soft Computing 4 (2000)
* J. Fodor, *Contrapositive symmetry of fuzzy implications*, Fuzzy Sets and Systems 69 (1995)
* J. A. Goguen, *The logic of inexact concepts*, Synthese 19 (1969)

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
