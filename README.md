# The failure of the Ultimate-L conjecture, in Lean

[![Lean Action CI](https://github.com/formal-set-theory/lean4-ultimate-l/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-set-theory/lean4-ultimate-l/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of A. Poveda, *The failure of the Ultimate-L conjecture*, [arXiv:2612.36019v1](https://arxiv.org/abs/2612.36019v1) (21 December 2026), a preprint that has not been refereed.

Woodin's axiom `V = Ultimate-L` is a candidate for an axiom that settles the questions left open by ZFC, and his Ultimate-L Conjecture says that every universe with an extendible cardinal has an inner model of the axiom that is
close to it. The paper claims that the axiom is incompatible with a supercompact cardinal, and so that the conjecture fails. It deduces this from *Tower Sealing*: the elementary embedding given by a stationary tower at a supercompact
cardinal `δ` sends the set `Γ^∞` of the universally Baire sets of reals to the set of the universally Baire sets of the generic extension.

**What is proved.** The theorems, lemmas and corollaries of the paper are proved in Lean, some in corrected form, and no result of the literature is a hypothesis: the new theorem of the paper, a principle for `Π₂` statements in extensions by the stationary tower (Theorem 2.1); Tower Sealing for both stationary towers (Theorem 3.4); the equality `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)` (Theorem 3.7), from a supercompact cardinal and a proper class of Woodin cardinals; and the corollaries on `V = Ultimate-L`.
The cited results that the proofs use are proved too, most of them in the formalizations of their sources. Two of them are stated without proof in Woodin's notes: the Weak Sealing Theorem, and the part of Remark 4.4 that says that under `V = Ultimate-L` some set of reals of `L(ℝ, Γ^∞)` is not universally Baire.

**What the last corollary says.** If ZFC with an extendible cardinal is consistent, the Ultimate-L Conjecture, as defined here, fails. The consistency hypothesis is needed and the paper omits it ([why, and what Lean can prove](#can-lean-verify-this-result)). Lean checks the proofs, not that the definitions express the notions of Woodin's notes. The [report](docs/UltimateL/REPORT.md), Section 6, compares the two, and no person has reviewed them.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 2: Theorem 2.1 and its lemmas, for both towers | proved; several steps in corrected form |
| Section 3: Theorem 3.2, trees for universally Baire sets | proved, in corrected form |
| Section 3: Lemma 3.3 and the inclusion `j(Γ^∞) ⊆ Γ^∞` of `V[J]` | proved |
| Theorem 3.4, Tower Sealing, for the full tower `ℙ_{<δ}` | proved, from a supercompact cardinal alone |
| Theorem 3.4, Tower Sealing, for the countable tower `ℚ_{<δ}` | proved, with a proper class of Woodin cardinals, as in the paper |
| The filter `H` in the proof of Theorem 3.7, which the paper asserts | proved |
| Woodin's Weak Sealing Theorem, which the paper cites | proved in [lean4-woodin2019](https://github.com/formal-set-theory/lean4-woodin2019) |
| Theorem 3.7, `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)` | proved, from a supercompact cardinal and a proper class of Woodin cardinals, as in the paper |
| The consequence of Woodin's Remark 4.4 that the paper uses: `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)` under `V = Ultimate-L` | proved in lean4-woodin2019 |
| Corollary 3.8, no supercompact cardinal under `V = Ultimate-L` | proved |
| Corollary 3.9, the Ultimate-L Conjecture fails | proved, with a consistency hypothesis that the paper omits |
| Consequences for conjectures of Magidor and Moore (line 242) | not formalized: the paper gives no argument |

## Main results

`V` is any countable model of ZFC. The theorems marked ★ are in the Challenge, [`palomar/UltimateL/Challenge.lean`](palomar/UltimateL/Challenge.lean), which states them with every definition written out.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 2.1 ★ | [`UltimateLChallenge.theorem2_1`](palomar/UltimateL/Challenge.lean#L823) | Let `δ` be supercompact and `J` generic on one of the stationary towers at `δ`, with generic ultrapower `M`. If a `Π₂` formula holds of `a ∈ M` in every extension of `M` by an `ω₁`-directed-closed poset, it holds of `a` in `V[J]`. For the full tower, `δ`-directed-closed posets are enough |
| Equality (Υ) | [`UltimateL.Frame.equality`](UltimateL/Section2/Equality.lean#L401) | The extension of the self-generic model by its tower and the extension of `V` by a directed-closed poset have the same sets of small rank |
| Theorem 3.2 | [`SetModel.isUB_iff_isCompl`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/UniversallyBaire/OfTrees.lean#L491) | A set of reals is universally Baire if and only if for every poset it has a pair of complementing trees |
| Theorem 3.4 ★ | [`UltimateLChallenge.towerSealing_full`](palomar/UltimateL/Challenge.lean#L833) | Tower Sealing for the full tower |
| Theorem 3.4 ★ | [`UltimateLChallenge.theorem3_4`](palomar/UltimateL/Challenge.lean#L840) | Tower Sealing for both towers |
| Theorem 3.7 ★ | [`UltimateLChallenge.theorem3_7`](palomar/UltimateL/Challenge.lean#L848) | With a supercompact cardinal and a proper class of Woodin cardinals, the universally Baire sets are the sets of reals of `L(ℝ, Γ^∞)` |
| The filter `H` | [`UltimateL.Larson.agreement`](UltimateL/External/Larson/Agreement.lean#L29) | If `δ` is a Woodin limit of Woodin cardinals and there is a proper class of Woodin cardinals, the extension by the countable tower at `δ` has the same reals and the same universally Baire sets as some extension by `Col(ω, <δ)` |
| Weak Sealing | [`Woodin2019.theorem4_9_2`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/Sealing.lean#L217) | The equality of Theorem 3.7 also holds in the extensions of `V` by `Col(ω, <δ)`, for a supercompact cardinal `δ` and a proper class of Woodin cardinals |
| Woodin, Remark 4.4 | [`Woodin2019.Seal.notSealed`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/NotSealed.lean#L85) | If `V = Ultimate-L`, some set of reals of `L(ℝ, Γ^∞)` is not universally Baire |
| Corollary 3.8 ★ | [`UltimateLChallenge.corollary3_8`](palomar/UltimateL/Challenge.lean#L852) | If `V = Ultimate-L`, there is no supercompact cardinal |
| Corollary 3.9, main step ★ | [`UltimateLChallenge.not_isUltimateL_of_weakExtender`](palomar/UltimateL/Challenge.lean#L857) | No weak extender model for the supercompactness of a cardinal satisfies `V = Ultimate-L` |
| Corollary 3.9 ★ | [`UltimateLChallenge.corollary3_9`](palomar/UltimateL/Challenge.lean#L863) | If ZFC with an extendible cardinal is consistent, the Ultimate-L Conjecture fails |

The Challenge also states that generic extensions exist and are unique (★ [`UltimateLChallenge.exists_genExt`](palomar/UltimateL/Challenge.lean#L810), [`UltimateLChallenge.genExt_unique`](palomar/UltimateL/Challenge.lean#L815)), which ties its definition of `V[J]` to the usual one.

## The cited results

| Result | Source | Lean |
| --- | --- | --- |
| Universally Baire sets and trees | Feng, Magidor and Woodin | [`SetModel.isUB_iff_isCompl`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/UniversallyBaire/OfTrees.lean#L491) |
| Corollary 5.6(2) of *The derived model theorem*, which the paper cites as Corollary 4.6 | [Steel](UltimateL/External/Steel/README.md) | [`UltimateL.Steel.corollary5_6_2`](UltimateL/External/Steel/GenericEmbedding.lean#L56), from [`DerivedModel.corollary5_6_2`](https://github.com/formal-set-theory/lean4-steel2009/blob/4b837ba55efed7baf71b91a954a2db45138e0bbd/DerivedModel/Section5/Corollary5_6.lean#L146) |
| `V[J]` agrees with an extension by a Levy collapse | [Larson](UltimateL/External/Larson/README.md), for the reals | [`UltimateL.Larson.agreement`](UltimateL/External/Larson/Agreement.lean#L29) |
| Weak Sealing | [Woodin](UltimateL/External/Woodin/README.md), stated without proof | [`Woodin2019.theorem4_9_2`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/Sealing.lean#L217) |
| Remark 4.4 | [Woodin](UltimateL/External/Woodin/README.md), stated without proof | [`Woodin2019.Seal.notSealed`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/NotSealed.lean#L85) |

The names that begin with `DerivedModel.` and `Woodin2019.` are in the packages [lean4-steel2009](https://github.com/formal-set-theory/lean4-steel2009) and [lean4-woodin2019](https://github.com/formal-set-theory/lean4-woodin2019), the formalizations of Steel's paper and of Woodin's notes. The proof for Remark 4.4 is long. From arbitrarily large Woodin cardinals and the equality of Theorem 3.7 it proves determinacy in the models `L(A, ℝ)` for universally Baire `A`, develops Suslin sets under determinacy, and shows a reflection theorem for which the only written proof found is in lecture notes.

## What the paper gives for Woodin's notes

lean4-woodin2019 proves several theorems of the notes from the hypothesis that Tower Sealing holds at supercompact cardinals, which is Theorem 3.4 of the paper. The module [`UltimateL/WoodinNotes.lean`](UltimateL/WoodinNotes.lean) states them without the hypothesis: among them the Sealing Theorem ([`UltimateL.WoodinNotes.theorem4_3_1`](UltimateL/WoodinNotes.lean#L39)), `AD_ℝ` in `L(Γ^∞, ℝ)` after sealing ([`UltimateL.WoodinNotes.theorem4_5_adR`](UltimateL/WoodinNotes.lean#L55)), and the failure of the version of the Ultimate-L Conjecture without a weak extender model ([`UltimateL.WoodinNotes.not_conjecture6_47`](UltimateL/WoodinNotes.lean#L105)). The [list](UltimateL/External/Woodin/README.md) has the others.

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

## Can Lean verify this result?

Yes, with the consistency of an extendible cardinal as a hypothesis of the last corollary, which a proof in ZFC needs too. Lean cannot prove that the large cardinals of the paper exist, or that they are consistent with ZFC. The theorems do not say that they are: they are implications, and a proof of an implication can be checked without proving its hypothesis.

| Statement | Lean |
| --- | --- |
| Corollary 3.8: if `V = Ultimate-L`, there is no supercompact cardinal | proved |
| Corollary 3.9, main step: no weak extender model for the supercompactness of a cardinal satisfies `V = Ultimate-L` | proved |
| Corollary 3.9: if ZFC with an extendible cardinal is consistent, the Ultimate-L Conjecture fails | proved |
| The Ultimate-L Conjecture fails, with no hypothesis | out of reach of Lean, of ZFC, and of ZFC with an extendible cardinal |
| ZFC is consistent with a supercompact cardinal, with an extendible cardinal, or with `V = Ultimate-L` | out of reach of Lean and of ZFC, and not claimed here |

"Out of reach" means not provable unless the theory in question is inconsistent.

**The strength of Lean.** Carneiro, [*The Type Theory of Lean*](https://github.com/digama0/lean-type-theory/releases/download/v1.0/main.pdf), shows that the logic of Lean 3 is equiconsistent with ZFC extended by the axioms "there are `n` inaccessible cardinals", one for each natural number `n`. The kernel of Lean 4 has features that [his proof does not directly cover](https://arxiv.org/abs/2403.14064); this section assumes that its strength is the same. Supercompact and extendible cardinals are limits of inaccessible cardinals, and `V = Ultimate-L` includes a proper class of Woodin cardinals, which are inaccessible. So the consistency of ZFC with any of these implies the consistency of Lean, and by Gödel's second incompleteness theorem Lean does not prove it, if Lean is consistent.

**Why the theorems are within reach.** `V = Ultimate-L` is an axiom, and the paper does not prove it: it derives a contradiction from the axiom together with a supercompact cardinal. That a theory proves something is a statement about finite derivations, however strong the theory is, and a derivation can be checked in a system far weaker than the theory. The formalization states each result about all countable models `V` of ZFC, with the large cardinals of `V` as hypotheses. By the completeness theorem, a sentence that holds in all countable models of a first-order theory is provable in the theory.

**Where the strength matters.** The paper states Corollary 3.9 without a hypothesis: the conjecture fails. The conjecture says that ZFC with an extendible cardinal proves something, and an inconsistent theory proves everything, so the failure of the conjecture implies that ZFC with an extendible cardinal is consistent. This is not particular to Lean: by Gödel's theorem, not even ZFC with an extendible cardinal proves its own consistency, so a proof on paper also needs this hypothesis or a stronger theory. The consistency is therefore the hypothesis `hcon` of [`UltimateLChallenge.corollary3_9`](palomar/UltimateL/Challenge.lean#L863), visible in the statement, and not an `axiom`. The converse is Corollary 3.9 itself, so the hypothesis cannot be weakened.

**What this leaves open.** Lean proves that ZFC has a countable model ([`SetModel.exists_countable_isZFC`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/SetTheory/ModelsOfZFC.lean#L112)), but not that any model has a supercompact, extendible or Woodin cardinal. If these cardinals were inconsistent, the theorems about them would be true and say nothing. The same holds for the paper, and for every theorem of set theory that assumes a large cardinal.

## Trust

- `lake build` succeeds. The only `sorry`s are the proofs of the Challenge, by design, and there is no project `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library and of the package `SetModel` uses only Lean's standard axioms, and lists the cited results that each theorem uses.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof cites, except for the differences recorded with their reasons.
- Comparator accepts the Solution, with Lean's kernel and with NanoDa.
- AI agents wrote the proofs, and other AI agents compared the statements, the proofs of the paper's results and the report with the paper. The Lean proof for Remark 4.4 in lean4-woodin2019 has had no independent review. No person has reviewed any of them.

## Building

The project uses the Lean release in [`lean-toolchain`](lean-toolchain), Mathlib, and these packages, at the commits that [`lake-manifest.json`](lake-manifest.json) pins. The links of the names in them lead to these commits.

| Package | Root | What it supplies |
| --- | --- | --- |
| [lean4-set-model](https://github.com/formal-set-theory/lean4-set-model) | `SetModel` | set theory in models of ZF and ZFC: definability, large cardinals, forcing, stationary towers, universally Baire sets, determinacy and Suslin sets of reals |
| [lean4-steel2009](https://github.com/formal-set-theory/lean4-steel2009) | `DerivedModel` | Steel's Corollary 5.6(2), for Theorem 3.4 |
| [lean4-woodin2019](https://github.com/formal-set-theory/lean4-woodin2019) | `Woodin2019` | the axiom `V = Ultimate-L`, the Ultimate-L Conjecture, the Weak Sealing Theorem and Remark 4.4, for Theorem 3.7 and its corollaries |
| [lean4-larson2012](https://github.com/formal-set-theory/lean4-larson2012) | `Larson2012` | a dependency of lean4-woodin2019 |

```sh
lake exe cache get
lake build
lake build SetModel DerivedModel Larson2012 Woodin2019
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/UltimateL/comparator.json
```

`lake build` compiles the modules of the packages that the project imports. The links of the documents need all modules, which the third command compiles.

The files for the [Palomar](https://palomar-registry.org) registry are in [`palomar/UltimateL/`](palomar/UltimateL). The definitions of the Challenge are copied from the packages by [`scripts/make_challenge.py`](scripts/make_challenge.py).

| Directory | Contents |
| --- | --- |
| [`UltimateL/External/`](UltimateL/External) | the cited results, by source |
| [`UltimateL/Section2/`](UltimateL/Section2), [`UltimateL/Section3/`](UltimateL/Section3) | the paper |
| [`UltimateL/WoodinNotes.lean`](UltimateL/WoodinNotes.lean) | the consequences for Woodin's notes |
| [`palomar/UltimateL/`](palomar/UltimateL) | the Challenge, the Solution and their configuration |
| [`docs/UltimateL/`](docs/UltimateL) | the report, the credits and the routes of the proofs |
| [`scripts/`](scripts) | the audit, the route check and the tools for the documents |

## Related work and credits

- The [report](docs/UltimateL/REPORT.md), Section 10, places the paper in the literature on sealing, and lists related formalizations. Only the packages above are used.
- The formalization was made by Claude Code at the request of The-Anh Vu-Le, with the procedure of [formalize-math-paper](https://github.com/vltanh/formalize-math-paper). [CREDITS](docs/UltimateL/CREDITS.md) has the details.

Released under the Apache License 2.0.
