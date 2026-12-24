# The failure of the Ultimate-L conjecture, in Lean

[![Lean Action CI](https://github.com/vltanh/lean4-ultimate-l/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-ultimate-l/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of A. Poveda, *The failure of the Ultimate-L conjecture*, [arXiv:2612.36019v1](https://arxiv.org/abs/2612.36019v1) (21 December 2026), a preprint that has not been refereed.

Woodin's axiom `V = Ultimate-L` is a candidate for an axiom that settles the questions left open by ZFC, and his Ultimate-L Conjecture says that every universe with an extendible cardinal has an inner model of the axiom that is
close to it. The paper claims that the axiom is incompatible with a supercompact cardinal, and so that the conjecture fails. It deduces this from *Tower Sealing*: the elementary embedding given by a stationary tower at a supercompact
cardinal `δ` sends the set `Γ^∞` of the universally Baire sets of reals to the set of the universally Baire sets of the generic extension.

**What is proved, and what is conditional.** The new theorem of the paper, a principle for `Π₂` statements in extensions by the stationary tower (Theorem 2.1), is proved in Lean, from the large cardinals that the paper assumes and with no unproved result of the literature as a hypothesis. In the same sense Tower Sealing (Theorem 3.4) is proved for both stationary towers, and the equality `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)` (Theorem 3.7) from a supercompact cardinal and a proper class of Woodin cardinals, with Woodin's Weak Sealing Theorem, which the paper cites for it.
**The failure of the conjecture is conditional** on one result of Woodin that his notes state without proof, and that is not proved here: the remark that under `V = Ultimate-L` some set of reals of `L(ℝ, Γ^∞)` is not universally Baire.
So the formalization does not establish that the conjecture fails. The last corollary also needs the consistency of ZFC with an extendible cardinal.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 2: Theorem 2.1 and its lemmas, for both towers | proved; several steps in corrected form |
| Section 3: Theorem 3.2, trees for universally Baire sets | proved, in corrected form |
| Section 3: Lemma 3.3 and the inclusion `j(Γ^∞) ⊆ Γ^∞` of `V[J]` | proved |
| Theorem 3.4, Tower Sealing, for the full tower `ℙ_{<δ}` | proved, from a supercompact cardinal alone |
| Theorem 3.4, Tower Sealing, for the countable tower `ℚ_{<δ}` | proved, with a proper class of Woodin cardinals, as in the paper |
| The filter `H` in the proof of Theorem 3.7, which the paper asserts | proved |
| Woodin's Weak Sealing Theorem, which the paper cites | proved, by an argument of the formalization's own |
| Theorem 3.7, `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)` | proved, from a supercompact cardinal and a proper class of Woodin cardinals, as in the paper |
| Corollary 3.8, no supercompact cardinal under `V = Ultimate-L` | conditional on Woodin's Remark 4.4 |
| Corollary 3.9, the Ultimate-L Conjecture fails | conditional on the same remark, with a consistency hypothesis that the paper omits |
| Consequences for conjectures of Magidor and Moore (line 242) | not formalized: the paper gives no argument |

## Main results

`V` is any countable model of ZFC. The theorems marked ★ are in the Challenge, [`palomar/UltimateL/Challenge.lean`](palomar/UltimateL/Challenge.lean), which states them with every definition written out.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 2.1 ★ | [`UltimateLChallenge.theorem2_1`](palomar/UltimateL/Challenge.lean#L817) | Let `δ` be supercompact and `J` generic on one of the stationary towers at `δ`, with generic ultrapower `M`. If a `Π₂` formula holds of `a ∈ M` in every extension of `M` by an `ω₁`-directed-closed poset, it holds of `a` in `V[J]`. For the full tower, `δ`-directed-closed posets are enough |
| Equality (Υ) | [`UltimateL.Frame.equality`](UltimateL/Section2/Equality.lean#L401) | The extension of the self-generic model by its tower and the extension of `V` by a directed-closed poset have the same sets of small rank |
| Theorem 3.2 | [`SetModel.isUB_iff_isCompl`](UltimateL/Basic/UniversallyBaire/OfTrees.lean#L440) | A set of reals is universally Baire if and only if for every poset it has a pair of complementing trees |
| Theorem 3.4 ★ | [`UltimateLChallenge.towerSealing_full`](palomar/UltimateL/Challenge.lean#L827) | Tower Sealing for the full tower |
| Theorem 3.4 ★ | [`UltimateLChallenge.theorem3_4`](palomar/UltimateL/Challenge.lean#L834) | Tower Sealing for both towers |
| Theorem 3.7 ★ | [`UltimateLChallenge.theorem3_7`](palomar/UltimateL/Challenge.lean#L842) | With a supercompact cardinal and a proper class of Woodin cardinals, the universally Baire sets are the sets of reals of `L(ℝ, Γ^∞)` |
| The filter `H` | [`UltimateL.Larson.agreement`](UltimateL/External/Larson/Agreement.lean#L29) | If `δ` is a Woodin limit of Woodin cardinals and there is a proper class of Woodin cardinals, the extension by the countable tower at `δ` has the same reals and the same universally Baire sets as some extension by `Col(ω, <δ)` |
| Weak Sealing | [`UltimateL.weakSealing`](UltimateL/Section3/Sealing2.lean#L56) | The equality of Theorem 3.7 also holds in the extensions of `V` by `Col(ω, <δ)`, for a supercompact cardinal `δ` and a proper class of Woodin cardinals |
| Corollary 3.8 ★ | [`UltimateLChallenge.corollary3_8`](palomar/UltimateL/Challenge.lean#L846) | If `V = Ultimate-L`, there is no supercompact cardinal (conditional) |
| Corollary 3.9, main step ★ | [`UltimateLChallenge.not_isUltimateL_of_weakExtender`](palomar/UltimateL/Challenge.lean#L852) | No weak extender model for the supercompactness of a cardinal satisfies `V = Ultimate-L` (conditional) |
| Corollary 3.9 ★ | [`UltimateLChallenge.corollary3_9`](palomar/UltimateL/Challenge.lean#L859) | If ZFC with an extendible cardinal is consistent, the Ultimate-L Conjecture fails (conditional) |

The Challenge also states that generic extensions exist and are unique (★ [`UltimateLChallenge.exists_genExt`](palomar/UltimateL/Challenge.lean#L804), [`UltimateLChallenge.genExt_unique`](palomar/UltimateL/Challenge.lean#L809)), which ties its definition of `V[J]` to the usual one.

## The assumed result

It is a hypothesis in the statement of every theorem that uses it, never an axiom.

| Hypothesis | Source | Used by |
| --- | --- | --- |
| [`UltimateL.Woodin.NotSealed`](palomar/UltimateL/Challenge.lean#L791) | [Woodin, notes of 2019, Remark 4.4](UltimateL/External/Woodin/README.md), stated there without proof | 3.8, 3.9 |

The known proof uses determinacy in models `L(A, ℝ)`, and a reflection theorem about them whose proof is written only in lecture notes ([details](UltimateL/External/Woodin/README.md)). The other results that the proofs cite are proved: the characterization of universally Baire sets by trees (Theorem 3.2), the good models of Lemma 2.8, [Steel's Corollary 4.6](UltimateL/External/Steel/README.md) in the form that the paper uses, the [agreement of `V[J]` with an extension by a Levy collapse](UltimateL/External/Larson/README.md), which the paper asserts, and the [Weak Sealing Theorem](UltimateL/External/Woodin/README.md).

## What the audit found

The main theorem survives, and every gap in its proof is filled. The findings that matter most:

| Finding | Report |
| --- | --- |
| The choice of the height `Θ` makes the inclusion `V_Θ ⊆ 𝒳̄[G]` false; another choice repairs it | E4 |
| "The good models form a club" is false; it holds for models of size less than `δ` | E6 |
| The formula that defines the filter `H` lacks a condition, without which it is false | E9 |
| The second clause of Theorem 3.2 does not assert that the trees exist | E11 |
| The theory said to prove Tower Sealing omits the supercompact cardinal | E12 |
| Steel's corollary covers only one of the two towers; the other has a proof of its own | E14 |
| The filter `H` in the proof of Theorem 3.7 is asserted without an argument; a construction of Larson's and an argument with measures give it | E16 |
| "The conjecture fails" cannot be a theorem of ZFC; it needs the consistency of an extendible cardinal | E17 |

The full list is in the [report](docs/UltimateL/REPORT.md), Section 3. The proofs follow the paper's. Its Section 7 lists the departures: most repair a step of the paper, and the others are choices of representation.

## Trust

- `lake build` succeeds. The only `sorry`s are the proofs of the Challenge, by design, and there is no project `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library uses only Lean's standard axioms, and lists the cited results that each theorem uses.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof cites, except for the differences recorded with their reasons.
- Comparator accepts the Solution, with Lean's kernel and with NanoDa.
- AI agents wrote the proofs, and other AI agents compared the statements, the proofs and the report with the paper. No person has reviewed them.

## Building

The project uses the Lean release in [`lean-toolchain`](lean-toolchain) and Mathlib, and no other library.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/UltimateL/comparator.json
```

The files for the [Palomar](https://palomar-registry.org) registry are in [`palomar/UltimateL/`](palomar/UltimateL). The definitions of the Challenge are copied from the library by [`scripts/make_challenge.py`](scripts/make_challenge.py).

| Directory | Contents |
| --- | --- |
| [`UltimateL/Basic/`](UltimateL/Basic) | set theory in a model of ZF, and of ZFC where choice is used: definability, ordinals and cardinals, large cardinals, forcing, stationary towers, universally Baire sets |
| [`UltimateL/External/`](UltimateL/External) | the cited results, by source |
| [`UltimateL/Section2/`](UltimateL/Section2), [`UltimateL/Section3/`](UltimateL/Section3) | the paper |
| [`palomar/UltimateL/`](palomar/UltimateL) | the Challenge, the Solution and their configuration |
| [`docs/UltimateL/`](docs/UltimateL) | the report, the credits and the routes of the proofs |
| [`scripts/`](scripts) | the audit, the route check and the tools for the documents |

## Related work and credits

- The [report](docs/UltimateL/REPORT.md), Section 10, places the paper in the literature on sealing, and lists other formalizations of forcing. None of their code is used.
- The formalization was made by Claude Code at the request of The-Anh Vu-Le, with the procedure of [formalize-math-paper](https://github.com/vltanh/formalize-math-paper). [CREDITS](docs/UltimateL/CREDITS.md) has the details.

Released under the Apache License 2.0.
