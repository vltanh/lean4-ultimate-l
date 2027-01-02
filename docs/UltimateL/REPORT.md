# Audit of the paper and the formalization

Paper: Alejandro Poveda, *The failure of the Ultimate-L conjecture*, [arXiv:2612.36019v1](https://arxiv.org/abs/2612.36019v1), 21 December 2026, a preprint. The audit was
made against the arXiv LaTeX source of that version. Section, result and equation numbers are the paper's; line numbers are those of the TeX source.

Status of the formalization:

- **Proved:** Theorem 2.1, the main technical theorem, for both stationary towers, with all the lemmas of Section 2; Theorem 3.2 (Feng, Magidor and
  Woodin); Lemma 3.3; the inclusion `j(Γ^∞) ⊆ Γ^∞` of `V[J]`; Theorem 3.4, Tower Sealing, for both towers (for the full tower from a supercompact cardinal alone); Theorem 3.7, with
  the existence of the filter `H` of its proof, which the paper asserts; and Corollaries 3.8 and 3.9, the second with a consistency hypothesis. No result of the literature is a hypothesis. The proofs of the cited results are in the library and in its packages: [lean4-set-model](https://github.com/formal-set-theory/lean4-set-model), and the formalizations of the sources, [lean4-steel2009](https://github.com/formal-set-theory/lean4-steel2009) and [lean4-woodin2019](https://github.com/formal-set-theory/lean4-woodin2019).
  The last one proves the Weak Sealing Theorem and the part of Remark 4.4 that the paper uses, which Woodin's notes state without proof (Section 2).
- **Statements.** Three statements of the paper are corrected: Theorem 3.2, whose second clause is garbled, the theory in the sentence before Theorem 3.4, and Corollary 3.9, which needs a
  consistency hypothesis (Sections 3 and 4).
- **Checks.** The build has no `sorry` outside the Challenge, and there is no project `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library and of lean4-set-model depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). Comparator accepts the Solution for every theorem of the Challenge, with the Lean kernel and with NanoDa.
- **Proofs.** The proofs follow the paper's, except where Section 7 says otherwise.
- **Review.** AI agents that did not write the proofs reviewed the statements, the proofs of the paper's results and this report. The Lean proof for Remark 4.4 in lean4-woodin2019 has had no independent review. No person has reviewed any of them.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Statements false as printed, repaired | the ground model at height `Θ` (E4); the good models (E6); the formula for `H` (E9); the first claim of the second inclusion (E10) |
| Steps false as printed, repaired | the name of `π([f])` (E2); the transitive set of the ultrapower (E5) |
| Garbled statement | Theorem 3.2 (E11) |
| Gaps, filled | `j(δ) = δ` (E3); the order type of `𝒳 ∩ δ` (E7); `G` is a filter (E8); the step from `V` to `M` (E13); the full tower in the second inclusion (E14); the filter `H` of Theorem 3.7 (E16); `N` satisfies that `δ` is supercompact (E18) |
| Claims without an argument | the consequences for conjectures of Magidor and Moore (E1) |
| Attribution and scope | Woodin's question and the Sealing Problem (E15) |
| Missing hypotheses | the supercompact cardinal (E12); the consistency of an extendible cardinal (E17) |
| Redundant hypotheses | the proper class of Woodin cardinals in Theorem 3.4, for the full tower; the genericity property in Corollary 3.9 |
| Use of cited results | Steel's corollary covers one of the two towers (E14); the other uses are correct |

None of the errors affects Theorem 2.1, Theorem 3.4 or Theorem 3.7, or the corollaries as corrected.

## 2. Results from prior work and how the paper uses them

### Proved

| Result | Where the paper uses it | Source | In Lean | Argument |
| --- | --- | --- | --- | --- |
| Theorem 3.2, universally Baire sets and trees | Lemma 3.3 | Feng, Magidor and Woodin, *Universally Baire sets of reals*, 1992 | [`SetModel.isUB_iff_isCompl`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/UniversallyBaire/OfTrees.lean#L491) | The formalization's own: trees that search for a real, a name for it and a descending sequence of conditions that decides it; for the converse, the forcing with the open sets of the space |
| The closure points of size less than `κ` of some function are good models | Lemma 2.8 | Larson, *The stationary tower*, Theorem 2.5.17 | [`UltimateL.Frame.exists_good`](../../UltimateL/Section2/Capturing.lean#L104) | Woodin's, as the paper gives it, with Magidor's reflection in place of the embedding of the universe (Section 7) |
| Universally Baire sets of `V[J]` belong to `j(Γ^∞)`, for the countable tower | Theorem 3.4 | [Steel, Corollary 5.6(2)](../../UltimateL/External/Steel/README.md), which the paper cites as Corollary 4.6 | [`UltimateL.Steel.corollary5_6_2`](../../UltimateL/External/Steel/GenericEmbedding.lean#L56) | Steel's corollary for the pointclasses `Hom_{<l}`, from the package [lean4-steel2009](https://github.com/formal-set-theory/lean4-steel2009), for a limit `l > δ` of Woodin cardinals |
| `V[J]` and `V[H]` have the same reals and universally Baire sets, for some `H` on `Col(ω, <δ)` | Theorem 3.7 | [Larson, Theorem 6.2](../../UltimateL/External/Larson/README.md), for the reals; none for the universally Baire sets | [`UltimateL.Larson.agreement`](../../UltimateL/External/Larson/Agreement.lean#L29) | For the reals, Larson's construction, with other arguments for the restriction of the tower and for the absorption of small extensions. For the universally Baire sets, the formalization's own, with countably many measures of `V` and a form of the Martin–Solovay tree |
| The Weak Sealing Theorem | Theorem 3.7 | [Woodin, Theorem 4.9(2)](../../UltimateL/External/Woodin/README.md), stated without proof | [`Woodin2019.theorem4_9_2`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/Sealing.lean#L217) | The proof of the package [lean4-woodin2019](https://github.com/formal-set-theory/lean4-woodin2019): `L(Γ^∞, ℝ)` of `V[H]` is the derived model at `δ`, and its sets of reals are universally Baire by Theorem 9.3 of Steel, *The derived model theorem* |
| Under `V = Ultimate-L`, `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)` | Corollary 3.8 | [Woodin, Remark 4.4](../../UltimateL/External/Woodin/README.md), stated without proof | [`Woodin2019.Seal.notSealed`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/NotSealed.lean#L85) | The proof of the package lean4-woodin2019, with the outline of Goldberg and Hathaway: a real that no universally Baire set codes reflects to a model `HOD^{L(A, ℝ)}`, against a basis theorem in `L(A, ℝ)` |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The forcing theorem, ZFC in generic extensions | throughout | [`SetModel.Generic.realize_iff`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/Forcing/Extension.lean#L137), [`SetModel.Forcing.ExtensionZFC`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/Forcing/ExtensionZFC.lean) |
| Łoś's theorem for generic ultrapowers | line 254 | [`SetModel.TowerUF.los`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/Ultrapower/Los.lean#L263) |
| Well-foundedness of the generic ultrapower | the statement of Theorem 2.1 | [`UltimateL.existsUnique_isCollapse`](../../UltimateL/Section2/Theorem2_1.lean#L134) |
| Splitting a stationary subset of `μ ∩ cof(ω)` | Lemma 2.17 | [`SetModel.SetTheory.Stationary`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/SetTheory/Stationary.lean) |
| Magidor's characterization of supercompact cardinals | Lemma 2.8, in place of an ultrapower | [`SetModel.SetTheory.Magidor`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/SetTheory/Magidor.lean) |
| `κ`-directed-closed forcing adds no sequences of length less than `κ` | Lemma 2.14, Theorem 3.4 | [`SetModel.Forcing.Distributive`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/Forcing/Distributive.lean) |
| `Σ₂` formulas go up from `V_λ` to `V`, for a beth fixed point `λ` | lines 315 to 318 | [`SetModel.IsBeth.realize_of_pi2`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/SetTheory/BethFixed.lean#L267) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Larson, Theorem 2.5.17 | Lemma 2.8 | Correct after the repair in E6; the number of the theorem was not checked, since the book was not available |
| Feng, Magidor and Woodin | Definition 3.1, Theorem 3.2 | Misprinted (E11); used correctly |
| Steel, Corollary 5.6(2), cited as Corollary 4.6 | Theorem 3.4 | Stated for the countable tower and for the pointclasses `Hom_{<λ}` only (E14) |
| Woodin, Theorem 4.9 | Theorem 3.7 | Correct |
| Woodin, Remark 4.4 | before Theorem 3.7, Corollary 3.8 | The consequence of `V = Ultimate-L` is quoted correctly, the question is not (E15) |

The citations of Goldberg, of Moore, of Müller and Sargsyan, of Sargsyan and Trang, and of De Bondt and Veličković give context and are not used in proofs.

## 3. Errors and gaps in the paper

Counterexamples and repairs in this section are arguments on paper, except where a Lean name is given.

### E1. Line 242, consequences of Theorem 2.1

The paper says that the theorem "settles in the negative the failure of Magidor's longstanding conjecture on changing cofinalities above a supercompact cardinal or Moore's conjecture on models of MRP". The
sentence is garbled. It cites a statement of Moore's conjecture, but gives none of Magidor's and no argument for either, and nothing later uses them. They are not formalized (Section 9).

### E2. Lines 252 and 292, the name of the point `a`

"`1 ⊩ π([f]) = τ_a`" is false: `[f]` is defined only when `dom(f)` belongs to the generic filter. The condition `dom(f)` forces the equation. The argument needs `p ≤ dom(f)`, which can be arranged since
`J` is a filter, and then `p̄ ∈ G` gives the conclusion at line 293. In Lean: [`UltimateL.realize_of_box_ult`](../../UltimateL/Section2/Transfer.lean#L63).

### E3. Lines 254, 290 and 319, the value of `j(δ)`

The hypothesis of the second part of Theorem 2.1 is `□^δ φ(a)` in `M`. Łoś's theorem turns `□^{j(δ)}` in `M` into `□^δ` in `V`, so the displayed formula needs `j(δ) = δ`, which holds for the full tower and is not
mentioned (Woodin's notes, Theorem 4.10). For the countable tower `j(δ) > δ`, and the set at line 254 must be taken with `□^{ω₁}`, by `j(ω₁) = ω₁^M`. The theorem is not affected. [`UltimateL.realize_of_box_ult`](../../UltimateL/Section2/Transfer.lean#L63) represents the cardinal of the
box modality by a function `h`, whose class is `ω₁^M` or, for the full tower, the point whose image is `δ`, so it does not use `j(δ) = δ`.

### E4. Lines 266, 493, 657 and 832, the choice of `Θ`

The paper takes `Θ` a "big enough regular cardinal" and claims that `V_Θ ⊆ 𝒳̄[G]`. This fails for arbitrarily large regular `Θ`. The step that breaks is line 662: `𝒳̄[G]` need not contain the transitive collapse of
the ultrapower, because `V_Θ` does not satisfy replacement when `Θ` is a successor cardinal.

*Counterexample.* Let `ν > λ⁺⁺ + ω` be a strong limit cardinal of cofinality `ω₁`, and `Θ = ν⁺`. For the countable tower `ε = 𝒳 ∩ ω₁` is a countable ordinal, and the collapse `ν̄` of `ν` has a cofinal function `c̄ : ε → ν̄` in `𝒳̄`. Since `𝕏^*` adds no
countable sequences, `ν` keeps uncountable cofinality, so `ν̄ < ν`. In `𝒳̄[G]`, `ν̄` is a cardinal and every ordinal has size at most `ν̄`. If `V_Θ ⊆ 𝒳̄[G]`, then `𝒳̄[G]` enumerates in length `ν̄` the functions of `V` from `ε` to `ν̄`, of which there are
fewer than `ν`. The function that diagonalizes this enumeration along `c̄` is in `V`: a contradiction.

*Repair.* Take `Θ` such that `V_Θ` satisfies enough replacement and contains its subsets of size less than `δ`: for example a beth fixed point of cofinality at least `δ`. The formalization passes to an elementary extension of `V`
in which some `V_Θ` reflects every formula (Section 7).

### E5. Lines 293 to 309, the transitive set

`trcl({τ̄_a})` need not contain the values of `f̄`, so `[f̄]` need not be an element of the ultrapower of the set that the paper names. A transitive set that contains the range of `f̄` works. In Lean:
[`UltimateL.false_of_forced`](../../UltimateL/Section2/MainTheorem.lean#L262).

### E6. Lines 429 to 451, good models

- In the definition of a good model `N ∩ V_{δ(N)}` should be `N ∩ V_{δ(M)}`.
- The claim that the set of the good models is a club in `P(V_{δ+1})` is false. Every club contains `V_{δ+1}` itself. It is good only if `⋃b ∈ b` for some `b ∈ A`, and there are maximal antichains of conditions `b` with `⋃b ∉ b`. The claim holds for models of
  size less than `δ`, and for countable models in the case of the countable tower. The restriction is also needed for the set of bad models to be a condition of `k(ℙ_{<δ})`, and for `k(M) = k``M`.
- At line 449 `k ↾ V_{δ+1} ∈ N'` should be `∈ N`.

Lemma 2.8 holds. In Lean: [`UltimateL.Frame.exists_good`](../../UltimateL/Section2/Capturing.lean#L104), [`UltimateL.Frame.capturing`](../../UltimateL/Section2/Capturing.lean#L268).

### E7. Line 541, the order type of `𝒳 ∩ δ`

"`δ̄ = δ` because `𝒳 ∩ δ` is unbounded in `δ`" is not a sufficient reason. For the countable tower the same set is unbounded, and its order type is `ω₁`. The missing point is that `δ` is regular in `V[K]`, because `𝕏^*` is
`δ`-directed-closed. In Lean: [`UltimateL.Frame.exists_otp`](../../UltimateL/Section2/Collapse.lean#L210), [`UltimateL.Frame.e_δ`](../../UltimateL/Section2/Collapse.lean#L280).

### E8. Lines 574 to 583, `G` is a filter

The proof shows that `a, b ∈ G` are compatible. A filter needs a lower bound in `G`. The set `c` of the proof has one: it belongs to `𝒳`, it is stationary, and `𝒳 ∩ Z ∈ c`, so its collapse is in `G`. In Lean: [`UltimateL.Frame.G`](../../UltimateL/Section2/SelfGeneric.lean#L226).

### E9. Line 840, the formula for `H`

The formula `H = {Y ∈ 𝕏_* | Y ∩ V_{δ(Y)} = 𝒳_* ∩ V_{δ(Y)}}` omits the condition `Y ⊆ 𝒳_*`. Without it the right side is larger than `H` for every generic `H`: there are conditions `Y` with an element outside `𝒳_*` and the correct trace. With
the condition, the inclusion from right to left needs an argument, which uses the closure of `𝕏^*`. In Lean: [`UltimateL.Frame.mem_H_iff`](../../UltimateL/Section2/Equality.lean#L166).

### E10. Line 848, the second inclusion

The displayed inclusion `𝒳̄_{λ̄⁺⁺}[G] ⊆ V_{λ̄⁺⁺}[H]` is false. Each condition of `𝕏_*` has `λ⁺⁺` as an element, so the names in `V_{λ̄⁺⁺}` mention no nontrivial condition, and `V_{λ̄⁺⁺}[H] ⊆ V`. The left side has subsets of `δ` that are not in
`V`. What the proof shows, and what is needed, is the inclusion in `V[H]`. In Lean: [`UltimateL.Frame.exists_ηΘ_eq_ε`](../../UltimateL/Section2/Equality.lean#L320), [`UltimateL.Frame.equality`](../../UltimateL/Section2/Equality.lean#L401).

### E11. Lines 882 to 894, Theorem 3.2

Clause (2) defines when a pair of trees `ℚ`-complements `A` and does not assert that such a pair exists. It also introduces `A` a second time and has `ℙ` for `ℚ`. The intended clause is: for every poset `ℚ` there is a pair of trees that
`ℚ`-complements `A`. In Lean: [`SetModel.isUB_iff_isCompl`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/UniversallyBaire/OfTrees.lean#L491).

### E12. Lines 933 to 935, the theory

The sentence says that ZFC with a proper class of Woodin cardinals proves Tower Sealing. The supercompact cardinal of Theorem 3.4 is missing. The printed claim is not expected to be true: Sargsyan and Trang
([arXiv:2512.06323](https://arxiv.org/abs/2512.06323), a preprint) claim that Tower Sealing fails at every Woodin cardinal in a generic extension of some hod mice with a proper class of Woodin cardinals.

### E13. Lines 952 to 956, from `V` to `M`

Theorem 2.1 applies to a formula that holds in `M`, and the paper verifies `□^{ω₁} φ` in `V`. The elementarity of `j` fills the step. The paper also uses `ℝ^M = ℝ^{V[J]}` without an argument or a reference. This is a theorem about the
towers (Woodin's notes, Theorems 4.10 and 4.11). The first inclusion does not need it if the formula `φ` does not have `ℝ` as a parameter, but the proof of Theorem 3.7 does. In Lean: [`UltimateL.image_uBs_subset`](../../UltimateL/Section3/Inclusion.lean#L52), [`UltimateL.image_Rl`](../../UltimateL/Section3/Sealing2.lean#L30).

### E14. Line 960, the second inclusion

The paper cites Steel's Corollary 5.6(2), under its number 4.6 in the author's version, for both towers. That corollary is stated for the countable tower only, and for the pointclasses `Hom_{<λ}`, with `λ` a limit of Woodin cardinals. The passage to `Γ^∞` uses the
proper class of Woodin cardinals and further theorems of Steel's paper. For the full tower the inclusion has a proof that uses neither Steel's result nor Woodin cardinals. In Lean: [`UltimateL.towerSealing_full`](../../UltimateL/Section3/Sealing.lean#L129). For the countable tower: [`UltimateL.Steel.corollary5_6_2`](../../UltimateL/External/Steel/GenericEmbedding.lean#L56), from Steel's corollary and the equality of the universally Baire sets with `Hom_{<λ}` below a limit `λ` of Woodin cardinals.

### E15. Lines 868, 984 and 989, what is solved

- Woodin's Remark 4.4 asks whether the conclusion of the Sealing Theorem is provable, without passing to a generic extension, from some large cardinal hypothesis. The remark gives a proper class of Vopěnka cardinals and a
  proper class of cardinals with the axiom `I₀` as examples. The paper says that he asks this for a supercompact cardinal and a proper class of Woodin cardinals.
- Sealing asks that `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)` in all generic extensions, with elementary embeddings between the models `L(ℝ, Γ^∞)`. Theorem 3.7 gives the equality in `V`, and the Weak Sealing Theorem gives it in the extensions by `Col(ω, <δ)`.
  Other generic extensions that destroy the supercompact cardinal are not covered, and neither are the embeddings between the models, so "solving the primary question in the field" says more than the section proves. The corollaries are not affected.
- Line 989 announces that Tower Sealing is provable. The theorem that follows is its consequence `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)`, which Woodin's notes state as Lemma 4.13.

### E16. Lines 991 and 994, Theorem 3.7

- The statement introduces a generic filter `J` that has no role in the conclusion, and does not say in which model `Γ^∞` is computed. By the last line of the proof, it is `V`.
- The proof takes a `V`-generic filter `H` on `Col(ω, <δ)` such that `V[J]` and `V[H]` have the same reals and the same universally Baire sets. The existence of `H` is asserted without an argument or a reference. The known construction gives `H` in a
  further generic extension of `V[J]`. The part on the reals is in Larson's lecture notes (the proof of Theorem 6.2). The part on the universally Baire sets is not there.

The formalization proves that `H` exists: [`UltimateL.Larson.agreement`](../../UltimateL/External/Larson/Agreement.lean#L29). The filter is Larson's, with other arguments for two steps of his proof. For the universally Baire sets, a set in one of the models is given by a sequence of measures of `V`, which
the other model contains, and a form of the Martin–Solovay tree shows that the set is universally Baire there. The [README of the Larson directory](../../UltimateL/External/Larson/README.md) has the steps.

### E17. Lines 1013 to 1020, Corollary 3.9

"The Ultimate-L Conjecture fails" cannot be a theorem of ZFC. The conjecture says that a theory proves something. If ZFC with an extendible cardinal is inconsistent, it proves everything, and the conjecture is true. So a proof of its failure
in ZFC would prove the consistency of ZFC, against Gödel's second theorem. What the argument gives:

- no weak extender model for the supercompactness of a cardinal satisfies `V = Ultimate-L`, without a consistency hypothesis: [`UltimateL.not_isUltimateL_of_weakExtender`](../../UltimateL/Section3/Conjecture.lean#L29);
- if ZFC with an extendible cardinal is consistent, the conjecture fails: [`UltimateL.corollary3_9`](../../UltimateL/Section3/Conjecture.lean#L42).

### E18. Line 1019, supercompactness in `N`

The paper uses without argument that a weak extender model `N` for the supercompactness of `δ` satisfies that `δ` is supercompact. This is true: the restrictions to `N` of the measures belong to `N` and are normal and fine there. In Lean:
[`Woodin2019.IsWeakExtenderModel.isSupercompact`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Basic/WeakExtenderModels.lean#L26).

### E19. Typos

- Lines 319 and 952: `□_{ω₁}` for `□^{ω₁}`. Line 240: the quotation marks. Line 328: `π([f])_J` for `π([f]_J)`, and `φ(a)` for `φ(τ_a)`.
- Lines 333, 334 and 486: `κ` is not defined.
- Line 414: the inclusion used is `x ∈ W ∩ V_{δ(X)}`, not `x ∈ Z ∩ V_{δ(X)}`.
- Lines 420 and 445: `𝕏` for `𝕏^*`, and `M` for `M̂`.
- Lines 544 and 548: `X` for `𝒳`. Line 609: `V_{λ⁺⁺}` for `V_{λ⁺⁺+ω}`.
- Lines 690, 731, 732 and 766: `η` for `ζ`. Line 732: `Y` for `Y'`.
- Line 646: `ι = k_G ∘ σ` for `ι = k_G ∘ π⁻¹`.
- Line 660: `σ ↾ M ∈ 𝒳̄` is false in general; the reason is the preceding sentence of the paper.
- Line 683, footnote: `P^𝒳(σ(ξ))` for `P(σ(ξ))`.
- Line 835: `σ(𝒳̄_*) = 𝒳_*` should say that `𝒳_*` is the range of `σ ↾ 𝒳̄_*`. Line 839: "definable from `𝒳̄_*`" for "from `𝒳_*`".
- Lines 907, 908 and 916: `T` for `T₀`, and a spurious "`= ℝ`".

## 4. Missing hypotheses

| Where | Missing hypothesis | Without it | In the formalization |
| --- | --- | --- | --- |
| Lines 933 to 935 | a supercompact cardinal | E12 | [`UltimateL.theorem3_4`](../../UltimateL/Section3/Sealing2.lean#L47) has it, as Theorem 3.4 does |
| Corollary 3.9 | ZFC with an extendible cardinal is consistent | the conjecture is true | the hypothesis `hcon` of [`UltimateL.corollary3_9`](../../UltimateL/Section3/Conjecture.lean#L42) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Theorem 3.4, full tower | the proper class of Woodin cardinals | [`UltimateL.towerSealing_full`](../../UltimateL/Section3/Sealing.lean#L129) omits it; [`UltimateL.theorem3_4`](../../UltimateL/Section3/Sealing2.lean#L47), for both towers, keeps it |
| Theorem 3.4, the inclusion `j(Γ^∞) ⊆ Γ^∞` | the proper class of Woodin cardinals (the paper says so, Remark 3.5) | [`UltimateL.image_uBs_subset`](../../UltimateL/Section3/Inclusion.lean#L52) omits it |
| Corollary 3.9 | the `δ`-genericity property of `N` | [`Woodin2019.UltimateLConjecture`](../../palomar/UltimateL/Challenge.lean#L795) contains it, as Woodin's definition does; [`UltimateL.not_isUltimateL_of_weakExtender`](../../UltimateL/Section3/Conjecture.lean#L29) omits it |
| Lemma 2.8 | `A` is an antichain; predense is enough | [`UltimateL.Frame.capturing`](../../UltimateL/Section2/Capturing.lean#L268) is stated for predense sets |
| Lemma 2.12 | the ultrafilter on `P_δ(V_Θ)` is normal; fine and `δ`-complete is enough, so this step needs only a strongly compact `δ` | not stated in Lean: [`UltimateL.Frame.ae_endExt`](../../UltimateL/Section2/Covering.lean#L32) takes the normal measure of the supercompact cardinal |

## 6. How the formalization reads the paper

**The setting.**

- *Models.* Every theorem is about an arbitrary model `V` of first-order ZFC ([`SetModel.IsZFC`](../../palomar/UltimateL/Challenge.lean#L107)), well-founded or not. All notions of set theory are defined inside `V`. Theorems that mention generic filters take `V` countable, so that generic
  filters exist, and so do Theorem 3.7, Corollary 3.8 and the main step of Corollary 3.9, whose proofs use them. By an elementary submodel these hold for every `V`. The corollaries are about provability, so a theorem about one model, such as Lean's type of sets, would not be enough. A sentence that is true in all countable models of ZFC is a consequence of the theory ([`SetModel.models_of_countable`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/SetTheory/ModelsOfZFC.lean#L120)), so it is a theorem of ZFC, by the completeness theorem.
- *Generic extensions.* `V[J]` is any model `W` with an embedding of `V` that is the least transitive model of ZFC containing `V` and `J` ([`SetModel.IsGenExt`](../../palomar/UltimateL/Challenge.lean#L506)). [`SetModel.exists_isGenExt`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/Forcing/GenericExtension.lean#L221) and [`SetModel.IsGenExt.exists_equiv_of`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/Forcing/GenericExtension.lean#L229) give existence and
  uniqueness.
- *The generic ultrapower.* `M` is the range of a map `π` that sends each function of `V` with domain in `J` to the point that represents it in `V[J]` ([`SetModel.IsUltMap`](../../palomar/UltimateL/Challenge.lean#L627)). Theorem 2.1 includes the existence and the uniqueness of `π`.

**Formulas and the box.**

- `Π₂` formulas are a block of universal quantifiers before a block of existential quantifiers before a formula with bounded quantifiers ([`SetModel.IsPi2`](../../palomar/UltimateL/Challenge.lean#L408)). [`UltimateL.theorem2_1_of_iff`](../../UltimateL/Section2/Theorem2_1.lean#L65) gives the theorem for formulas that are equivalent to such a formula in all
  models of ZFC.
- `□^κ φ(a)` is truth in all extensions by `κ`-directed-closed posets ([`SetModel.BoxExt`](../../palomar/UltimateL/Challenge.lean#L561)), where directed sets have size less than `κ`. The definable version, by forcing, is [`SetModel.Box`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/Forcing/Closed.lean#L43), and [`SetModel.boxExt_iff`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/Forcing/BoxExtension.lean#L39) proves that they agree over a countable model.
- In the first part of Theorem 2.1 `ω₁` is `ω₁` of `M`. In the second part `δ` is the element of `M` whose image in `V[J]` is `δ`.

**The large cardinals and the inner models.**

- `δ` is supercompact when for every ordinal `l ≥ δ` there is a normal fine `δ`-complete ultrafilter on `P_δ(l)` ([`SetModel.IsSupercompact`](../../palomar/UltimateL/Challenge.lean#L384)).
- Woodin cardinals are defined by elementary embeddings `V_θ → N` between sets ([`SetModel.IsWoodin`](../../palomar/UltimateL/Challenge.lean#L536)). The docstring explains why this is equivalent to the definition by embeddings of the universe.
- `ℝ` is `ω^ω`. Universally Baire sets are those of Definition 3.1, with all topological spaces of `V`.
- `L(ℝ, Γ^∞)` and `HOD^{L(A, ℝ)}` are defined inside `V`, by satisfaction in sets.
- In `V = Ultimate-L` the clause on `Σ₂` sentences is a schema over the sentences of the language. The [README of the Woodin directory](../../UltimateL/External/Woodin/README.md) says what this means for Remark 4.4.
- An inner model is a class that is definable with parameters. In the Ultimate-L Conjecture, "ZFC with an extendible cardinal proves" is truth in all countable models of the theory ([`Woodin2019.UltimateLConjecture`](../../palomar/UltimateL/Challenge.lean#L795)). The formula that defines the inner model may depend on the model, and the clause of `V = Ultimate-L` on `Σ₂` sentences is a schema.
  Both make the formal conjecture weaker than Definition 5.2 of Woodin's notes, so its failure implies the failure of that conjecture. The weaker version in Remark 6.47 of the notes, without a weak extender model, fails too if ZFC with a proper class of extendible cardinals is consistent: [`UltimateL.WoodinNotes.not_conjecture6_47`](../../UltimateL/WoodinNotes.lean#L105).

**Statements that differ from the printed ones.**

- Theorem 3.2: the second clause as in E11.
- Theorem 3.4: `j(Γ^∞)` is the value of `π` at a constant function.
- Theorem 3.7: `Γ^∞` is computed in `V`, and the filter `J` is not mentioned (E16).
- Corollary 3.9 has the consistency hypothesis (E17).

**Models.** ZFC as defined here has a countable model ([`SetModel.exists_countable_isZFC`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/SetTheory/ModelsOfZFC.lean#L112)), obtained from Mathlib's type of sets.

**Hypotheses without an instance.** The project does not contain a model of ZFC with a supercompact, extendible or Woodin cardinal. Lean's logic has the strength of ZFC with inaccessible cardinals, so it does not prove that there is such a model, unless it is inconsistent.
The theorems about these cardinals therefore say something only if such models exist, as in the paper.

## 7. Departures from the paper's proofs

Reason **R**: the step of the paper is wrong or has a gap, and the formalization repairs it (the E-item says how). Reason **C**: a choice of representation. The step of the paper is sound, and the formalization makes the same argument with other objects;
nothing in the mathematics forces the choice. The docstring of the declaration, or of the theorem that uses it, says what differs.

| Result | The paper's argument | The formalization's | Reason | E-item |
| --- | --- | --- | --- | --- |
| Theorem 2.1, the height `Θ` | `Θ` is a large regular cardinal of `V` | `V_Θ` reflects every formula and contains its subsets of size less than `δ`. Such a `Θ` exists in an elementary extension of `V`, to which a counterexample is transferred: [`UltimateL.Frame`](../../UltimateL/Section2/Frame.lean#L57), [`SetModel.exists_reflecting_extension`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/SetTheory/ReflectingExtension.lean#L174) | R: a regular `Θ` does not work. C for the reflection of every formula, where a beth fixed point of cofinality at least `δ` is enough: the library's lemmas about embeddings of extensions are stated for models of ZFC | E4 |
| Theorem 2.1, the name of `π([f])` | `1` forces `τ_a = π([f])`, and the transitive set is `trcl({τ̄_a})` | A condition `p ≤ dom(f)` forces the equation, and the transitive set contains the values of `f`: [`UltimateL.Frame.ε_collapse_eq`](../../UltimateL/Section2/MainTheorem.lean#L107) | R | E2, E5 |
| Theorem 2.1, the cardinal of the box | `□^δ φ` passes from `M` to `V`, which uses `j(δ) = δ` | The cardinal is the value of a function `h`, and is computed in the self-generic model: [`UltimateL.realize_of_box_ult`](../../UltimateL/Section2/Transfer.lean#L63) | R | E3 |
| Lemma 2.8, good models | The good `M ≺ V_{δ+1}` contain a club in `P(V_{δ+1})` | The closure points of size less than `κ` of a function are good, where `κ` is `δ` or `ω₁`: [`UltimateL.Frame.exists_good`](../../UltimateL/Section2/Capturing.lean#L104) | R | E6 |
| Lemma 2.8, the embedding | An embedding `k : V → M̂` that witnesses the `2^δ`-supercompactness of `δ` | Magidor's reflection: an embedding `V_θ → V_Θ` between sets that sends its critical point to `δ`. The bad set, the common extension of the two conditions and the model `N` are the paper's: [`SetModel.IsSupercompact.exists_reflection`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/SetTheory/Magidor.lean#L150) | C: `k` is a proper class. The reflection is the same argument seen from below | |
| Lemma 2.12 | The ultrapower `i : V → M_𝒰` by a normal measure, and the set `i[V_Θ]` | The same argument for almost all `y ∈ P_δ(V_Θ)`: [`UltimateL.Frame.ae_endExt`](../../UltimateL/Section2/Covering.lean#L32) | C: `i` is a proper class. By Łoś's theorem the two say the same | |
| Lemma 2.14, full tower | `δ̄ = δ` because `𝒳 ∩ δ` is unbounded in `δ` | The paper's argument for the countable tower, for both towers: `𝕏^*` adds no short cofinal sequence in `δ`: [`UltimateL.Frame.exists_otp`](../../UltimateL/Section2/Collapse.lean#L210) | R | E7 |
| Lemma 2.15 | `a, b ∈ G` are compatible | The lower bound of the paper's proof is in `G`: [`UltimateL.Frame.G`](../../UltimateL/Section2/SelfGeneric.lean#L226) | R | E8 |
| Lemmas 2.15 and 2.17, the ground model | The transitive collapse `𝒳̄`, with the inverse `σ` of the collapse | `𝒳` itself, a countable model of ZFC. The collapse is an embedding of `𝒳` in `V[K]`, which extends to `𝒳[G]`: [`UltimateL.Frame.ε`](../../UltimateL/Section2/Collapse.lean#L100), [`UltimateL.Frame.key_ultrapower`](../../UltimateL/Section2/KeyUltrapower.lean#L188) | C: generic extensions are taken over models, transitive or not | |
| Equality (Υ), first inclusion | `H` is defined from `𝒳_*` by `Y ∩ V_{δ(Y)} = 𝒳_* ∩ V_{δ(Y)}` | The formula has the clause `Y ⊆ 𝒳_*`, and the closure of `𝕏^*` proves that it defines `H`: [`UltimateL.Frame.mem_H_iff`](../../UltimateL/Section2/Equality.lean#L166) | R | E9 |
| Equality (Υ), second inclusion | `𝒳̄_{λ̄⁺⁺}[G] ⊆ V_{λ̄⁺⁺}[H]` | The values of the names of `𝒳` in `V_l` are in `V_Θ[H]`: [`UltimateL.Frame.exists_ηΘ_eq_ε`](../../UltimateL/Section2/Equality.lean#L320) | R | E10 |
| Lemma 2.17, `E_x` is dense | A `μ`-complete ultrafilter on `μ`; there are measurable cardinals between `δ(Y)` and `δ`, without proof | A normal fine measure on `P_μ(μ)`, and Magidor's reflection for the limit: [`UltimateL.Frame.dense_E`](../../UltimateL/Section2/Cofinality.lean#L278) | C for the measure: large cardinals are given by the measures on `P_δ(l)`. R for the limit | |
| Lemma 3.3 | `1` forces the second forcing notion to be a poset | The iteration below a condition that forces it. `V[G][H]` is embedded in the extension by the iteration: [`SetModel.Generic.exists_iteration`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/Forcing/Iteration.lean#L281) | C | |
| Theorem 3.4, first inclusion | The `Π₂` formula has `ℝ` as a parameter, and `ℝ^M = ℝ^{V[J]}` | The formula has no such parameter: [`SetModel.exists_pi2_isUB`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/UniversallyBaire/Pi2.lean#L157) | C: the paper's step is sound once `ℝ^M = ℝ^{V[J]}` is proved | E13 |
| Theorem 3.4, second inclusion for the full tower | Steel's Corollary 5.6(2) | `M` contains every set of reals of `V[J]`, and Theorem 2.1 for a second `Π₂` formula shows that such a set is universally Baire in `M`: [`UltimateL.towerSealing_full`](../../UltimateL/Section3/Sealing.lean#L129) | R: Steel states and proves the corollary for the countable tower only | E14 |
| Theorem 3.7, the filter `H` | Asserted, without an argument | Larson's construction of `H`, and for the universally Baire sets the measures of `V` that define them: [`UltimateL.Larson.agreement`](../../UltimateL/External/Larson/Agreement.lean#L29) | R | E16 |
| Theorem 3.7 | `ℝ^M = ℝ^{V[J]}`, without an argument | Proved by the argument of Theorem 2.1, with a self-generic model: [`UltimateL.exists_π_eq_of_subset`](../../UltimateL/Section3/Closure.lean#L119), [`UltimateL.image_Rl`](../../UltimateL/Section3/Sealing2.lean#L30) | R | E13 |

Some choices of form do not change an argument:

- the paper takes `λ` with `V_λ ≺_{Σ₂} V` to reflect one statement, `p ⊩ ¬ φ(τ_a)`. The formalization takes a beth fixed point `λ` that reflects this statement: `V_λ` contains names for the witnesses of the `Σ₂` formula `¬ φ`, and bounding sets of names, from which [`SetModel.Generic.isBeth_chk`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/Forcing/BethFixed.lean#L74) proves that `λ̄` stays a beth fixed point (the paper asserts it, line 316);
- a regular `μ` with `λ, δ < μ < l` takes the place of `λ⁺⁺`, and limit ordinals `l` and `Λ > Θ` that of the heights `λ⁺⁺ + ω` and `Θ + ω`;
- for `V_Θ ⊆ 𝒳̄[G]` (line 662) the transitive set is a `V_l` that contains a function with value `x`, not `trcl({ȳ})`;
- one cardinal `κ`, equal to `δ` or `ω₁`, covers the two towers, and the proofs split into cases only where the paper's do so for a mathematical reason;
- a choice function takes the place of the well-order of `𝒜^*` and `𝒜_*` in Skolem hulls;
- a good model is closed under pairs and under application, the part of `N ≺ V_{δ+1}` that the proof of Lemma 2.8 uses.

## 8. What each result depends on

Generated by [`scripts/Audit.lean`](../../scripts/Audit.lean). Results that are not in the table of Section 2 are the paper's.

| Result | Lean | Cited results used |
| --- | --- | --- |
| Theorem 2.1 | [`UltimateL.theorem2_1`](../../UltimateL/Section2/Theorem2_1.lean#L43) | none |
| Lemma 2.6 | [`UltimateL.Frame.projection`](../../UltimateL/Section2/Frame.lean#L233) | none |
| Lemma 2.7 | [`UltimateL.dirClosed_xR`](../../UltimateL/Section2/Poset.lean#L26) | none |
| Lemma 2.8 | [`UltimateL.Frame.capturing`](../../UltimateL/Section2/Capturing.lean#L268) | none |
| Corollary 2.9 | [`UltimateL.Frame.selfGeneric`](../../UltimateL/Section2/SelfGeneric.lean#L215) | none |
| Lemma 2.12 | [`UltimateL.Frame.covering`](../../UltimateL/Section2/Covering.lean#L78) | none |
| Corollary 2.13 | [`UltimateL.Frame.unbounded`](../../UltimateL/Section2/Collapse.lean#L192) | none |
| Lemma 2.14 | [`UltimateL.Frame.computation_collapse`](../../UltimateL/Section2/Equality.lean#L357) | none |
| Lemma 2.15 | [`UltimateL.Frame.G`](../../UltimateL/Section2/SelfGeneric.lean#L226) | none |
| Lemma 2.17 | [`UltimateL.Frame.key_ultrapower`](../../UltimateL/Section2/KeyUltrapower.lean#L188) | none |
| Equality (Υ) | [`UltimateL.Frame.equality`](../../UltimateL/Section2/Equality.lean#L401) | none |
| Theorem 3.2 | [`SetModel.isUB_iff_isCompl`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/UniversallyBaire/OfTrees.lean#L491) | none |
| Lemma 3.3 | [`SetModel.IsUB.chkEmb`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/UniversallyBaire/Preservation.lean#L53) | Theorem 3.2 |
| Theorem 3.4, first inclusion | [`UltimateL.image_uBs_subset`](../../UltimateL/Section3/Inclusion.lean#L52) | Theorem 3.2 |
| Theorem 3.4, full tower | [`UltimateL.towerSealing_full`](../../UltimateL/Section3/Sealing.lean#L129) | Theorem 3.2 |
| Theorem 3.4 | [`UltimateL.theorem3_4`](../../UltimateL/Section3/Sealing2.lean#L47) | Theorem 3.2, Steel's Corollary 5.6(2) |
| The Weak Sealing Theorem | [`Woodin2019.theorem4_9_2`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/Sealing.lean#L217) | Theorem 3.2, Steel's Corollary 5.6(2) |
| Theorem 3.7 | [`UltimateL.theorem3_7`](../../UltimateL/Section3/Sealing2.lean#L90) | Theorem 3.2, Steel's Corollary 5.6(2), the filter `H`, Weak Sealing |
| Corollary 3.8 | [`UltimateL.corollary3_8`](../../UltimateL/Section3/Sealing2.lean#L117) | Theorem 3.2, Steel's Corollary 5.6(2), the filter `H`, Weak Sealing, Remark 4.4 |
| Corollary 3.9, the main step: no weak extender model satisfies `V = Ultimate-L` | [`UltimateL.not_isUltimateL_of_weakExtender`](../../UltimateL/Section3/Conjecture.lean#L29) | Theorem 3.2, Steel's Corollary 5.6(2), the filter `H`, Weak Sealing, Remark 4.4 |
| Corollary 3.9 | [`UltimateL.corollary3_9`](../../UltimateL/Section3/Conjecture.lean#L42) | Theorem 3.2, Steel's Corollary 5.6(2), the filter `H`, Weak Sealing, Remark 4.4 |

[`scripts/route_check.py`](../../scripts/route_check.py) checks that every proof uses the results that the paper's proof cites, except for the differences recorded with their reasons in [`docs/UltimateL/route_differences.tsv`](route_differences.tsv).

## 9. Not formalized

- **The consequences at line 242.** The paper cites Moore's Conjecture 5.1, and gives no statement of Magidor's conjecture and no argument for either (E1).
- **The statement of lines 984 and 985** that `L(ℝ, Γ^∞)` satisfies the axiom of choice under `V = Ultimate-L`, and the well-order in the footnote. The paper quotes them from Woodin's notes, and the package lean4-woodin2019 proves the first ([`Woodin2019.remark4_4_ac`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/Sealing.lean#L126)). The proof of the paper uses the
  consequence `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)`, for which [`Woodin2019.Seal.notSealed`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/NotSealed.lean#L85) does not need the axiom of choice in `L(ℝ, Γ^∞)`.
- **The sentence of lines 933 to 935**, that ZFC with a proper class of Woodin cardinals proves Tower Sealing. The supercompact cardinal is missing (E12), and Theorem 3.4 is the statement with it.
- **The consequences of `V = Ultimate-L` at line 980**: the continuum hypothesis, `V = HOD`, and the Ultrapower Axiom. They give context and are not used.
- **Claims about novelty and about the inner model program** in the introduction and in the text around the main results.

## 10. The paper in the literature

Searched on 23 December 2026 on arXiv, on the web and on MathOverflow, two days after the paper appeared, and for formalizations on 26 December 2026. Works were kept when their abstract or main statements concern sealing, `V = Ultimate-L`, or
universally Baire sets in the extension by a stationary tower.

### Before the paper

- **Sealing.** Woodin's [notes of 2019](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf) state the Sealing Theorem: if `δ` is supercompact and there is a proper class of Woodin cardinals, Sealing holds after `V_{δ+1}` is made countable. They define
  Tower Sealing and state, without proof, that it gives `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)`. Remark 4.4 asks for a large cardinal that gives the conclusion in `V`, and says that this would be "a very strong anti inner model theorem". The paper claims that a supercompact cardinal with a
  proper class of Woodin cardinals is enough. Theorem 4.14 of the notes gives Tower Sealing after `V_{δ+1}` is made countable, for an extendible cardinal `δ`; the paper has it in `V`. Müller and Sargsyan,
  [*Gödel's program in set theory*](https://arxiv.org/abs/2412.07325), ask in Question 6.1 whether a large cardinal implies Sealing.
- **Other proofs of Sealing.** Müller and Sargsyan, [*Towards a generic absoluteness theorem for Chang models*](https://arxiv.org/abs/2304.07623) (Advances in Mathematics, 2025), prove Sealing in an extension by a collapse without the stationary tower. Sargsyan and Trang, [*Sealing from iterability*](https://arxiv.org/abs/2110.06312)
  (Transactions of the American Mathematical Society, Series B, 2021), prove it in such an extension from a strong cardinal and a proper class of Woodin cardinals, if `V` has a generically universally Baire iteration strategy.
- **Stationary towers and universally Baire sets.** Tanno, [*Stationary tower forcings and universally Baire sets*](https://arxiv.org/abs/2312.10736) (preprint), gives conditions on stationary towers that make the sets of reals of `L(ℝ)` universally Baire.
- **Consistency strength.** Sargsyan and Trang, [*The exact consistency strength of the generic absoluteness for the universally Baire sets*](https://arxiv.org/abs/2110.02725) (Forum of Mathematics, Sigma, 2024), show that Sealing is weaker than a Woodin limit of Woodin cardinals. They also claim that
  Tower Sealing is equiconsistent with it; their later preprint, *Partial Tower Sealing*, says that the claim used for this, Tower Sealing in an excellent hybrid premouse, is not true. It credits Woodin with the consistency of Tower Sealing from a supercompact
  cardinal and a proper class of Woodin cardinals (Larson, *The stationary tower*, Theorem 3.4.17).
- **Failure of Tower Sealing.** Sargsyan and Trang, [*Partial Tower Sealing*](https://arxiv.org/abs/2512.06323) (preprint, December 2025), show that Tower Sealing fails in generic extensions of some hod mice with a strong cardinal and a proper class of Woodin cardinals. So a proper
  class of Woodin cardinals alone does not suffice, if such hod mice exist.
- **The axiom and the conjecture.** Woodin, *In search of Ultimate-L* (Bulletin of Symbolic Logic, 2017), and the notes of 2019. Goldberg and Hathaway, [*On `(Σ²₁)^{uB}` absoluteness between V and HOD*](https://arxiv.org/abs/2505.01393) (Journal of Symbolic Logic, 2026), prove
  consequences of the axiom for `L(A, ℝ)`.
- **Claims in the other direction.** *In search of Ultimate-L* describes a manuscript in preparation, whose goal is that if `κ` is huge, the core of the conjecture holds in `V_{κ+1}`: there is a model of `V = Ultimate-L` that is a weak extender model for the
  supercompactness of some cardinal. Woodin calls it a work in progress; no published proof was found. McCallum, [arXiv:1812.03837](https://arxiv.org/abs/1812.03837) (preprint), Theorem 5.4, claims such a model for every supercompact cardinal, from large cardinals
  that are not known to be consistent, and with a definition of Ultimate-L of its own. Both conflict with the main step of Corollary 3.9 unless their large cardinals are inconsistent or, in the second case, the two definitions of Ultimate-L differ.
- **Large cardinals against the conjecture.** Aguilera, Bagaria and Lücke, [*Large cardinals, structural reflection, and the HOD Conjecture*](https://arxiv.org/abs/2411.11568) (preprint), show that if ZFC with an exacting cardinal above an
  extendible cardinal is consistent, then Woodin's HOD Conjecture and the Ultimate-L Conjecture are false. The paper claims the second conclusion from the consistency of an extendible cardinal, a weaker assumption.
  Aguilera, Bagaria, Goldberg and Lücke, [*Large cardinals beyond HOD*](https://arxiv.org/abs/2509.10254) (preprint), bound the strength of exacting cardinals.
- **The key lemma.** The paper says that De Bondt and Veličković, [arXiv:2212.13797](https://arxiv.org/abs/2212.13797) (Proceedings of the American Mathematical Society, 2026), use a similar argument for side condition forcing.

### Concurrent work

None was found.

### Since the paper

No later version, erratum, refutation or detailed public assessment was found. An [answer on MathOverflow](https://mathoverflow.net/a/519914) of 22 December 2026 reports the paper as a refutation of the conjecture and does not discuss the proof.

### Formalizations

The descriptions of the projects of others follow their documentation of 26 December 2026; none of them was built for this report or is used here.

By the maintainer of this project, over the package [lean4-set-model](https://github.com/formal-set-theory/lean4-set-model):

- [lean4-steel2009](https://github.com/formal-set-theory/lean4-steel2009), Steel's *The derived model theorem*, which supplies Corollary 5.6(2) for Theorem 3.4;
- [lean4-woodin2019](https://github.com/formal-set-theory/lean4-woodin2019), Woodin's notes of 2019, which supplies the axiom, the conjecture, the Weak Sealing Theorem and Remark 4.4;
- [lean4-larson2012](https://github.com/formal-set-theory/lean4-larson2012), Larson's *Six lectures on the stationary tower*, on which lean4-woodin2019 depends.

On the paper:

- [Infinilux/ultimate-l-lean](https://github.com/Infinilux/ultimate-l-lean), in Lean 4 over [YesMetaZFC](https://github.com/lanxinge/YesMetaZFC), is another formalization of it. Its release of 26 December 2026 claims Corollaries 3.8 and 3.9, the second from the consistency of its hypothesis;
- [ap-in-indy/lean-ultimate-l-measures](https://github.com/ap-in-indy/lean-ultimate-l-measures), in Lean 4, builds on this project and gives another route to Theorems 3.4 and 3.7. Its documentation lists the inputs that remain hypotheses.

On forcing and models of set theory:

- Han and van Doorn, [the independence of the continuum hypothesis](https://arxiv.org/abs/2102.02901) (CPP 2020), in Lean 3, with Boolean-valued models;
- Gunther, Pagano, Sánchez Terraf and Steinberg, [forcing over countable transitive models](https://arxiv.org/abs/2210.15609) (Annals of Pure and Applied Logic, 2024), in Isabelle/ZF;
- [xccElephant/zfc-forcing-lean](https://github.com/xccElephant/zfc-forcing-lean), in Lean 4: first-order ZFC, constructibility, and forcing over countable models of ZFC. It was considered as a dependency, and its documentation and parts of its code were read. No code was taken from it;
- [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation), in Lean 4: models of set theory, without forcing.

## 11. What's next

### Open directions

- **Sealing in all generic extensions.** Theorem 3.7 gives `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)` in `V`, the Weak Sealing Theorem gives it in the extensions by `Col(ω, <δ)`, and the paper does not compare `L(ℝ, Γ^∞)` in two extensions. Sargsyan and Trang, *Partial Tower Sealing*, Theorem 1.6 and Remark 1.7, do: for a Woodin cardinal `δ` that is a
  limit of Woodin cardinals and of strong cardinals, Tower Sealing at `δ` in every extension by a poset smaller than `δ` implies Sealing for these posets. A supercompact cardinal is such a limit, and small forcing preserves it, so with Theorems 3.4 and 3.7 their result should
  give Sealing for posets smaller than a supercompact cardinal, and Sealing for all posets from a proper class of supercompact cardinals. Woodin observed, by *The exact consistency strength …*, Remark 1.8,
  that Tower Sealing implies Sealing under a proper class of Woodin limits of strong cardinals. To do: write out the deduction, formalize their theorem, and decide whether one supercompact cardinal is enough for all posets.
- **The hypothesis of Theorem 2.1.** The proof uses supercompactness twice: for the reflection in Lemma 2.8, and in the covering lemma, where a strongly compact cardinal is enough (Section 5). Under `V = Ultimate-L` Tower Sealing fails at every Woodin limit of Woodin cardinals (Woodin, Remark 4.4 and Lemma 4.13). So, if that axiom is consistent with such a cardinal, a Woodin limit of Woodin cardinals does not prove Tower Sealing.
  The exact hypothesis is not known. Sargsyan and Trang ask whether Tower Sealing is consistent relative to a Woodin limit of Woodin cardinals (*Partial Tower Sealing*, Question 7.1).
- **The consequences at line 242.** Derive the failure of [Moore's Conjecture 5.1](https://arxiv.org/abs/math/0501527) from Theorem 2.1, and find a precise statement of Magidor's conjecture.
- **Other `Π₂` statements.** Theorem 2.1 says that `V[J]` satisfies the `Π₂` statements about `M` that hold after all `ω₁`-directed-closed forcing over `M`. Tower Sealing is the case of universally Baire sets.

### Simpler proofs

Found while reading and proving, and checked on paper only, except where a Lean name is given.

- **Theorem 2.1 without a self-generic model.** For a beth fixed point `λ > δ` of countable cofinality and a structure `𝒜` on `V_λ`, let `H_λ` be the set of the small elementary submodels `Y ∈ j(𝕏)` of `j(𝒜)` with `Y ⊆ j``V_λ` that `j``V_λ` end-extends. Then `H_λ` is a filter on `j(𝕏)`, generic over `M`, and `M[H_λ]` and
  `V[J]` have the same sets of rank less than `λ`. The theorem follows at once. Countable cofinality is used for genericity, which can fail when `λ` is measurable. The argument avoids `𝒳̄[G]`, the choice of `Θ` and the sets `E_x`, and uses embeddings `V_β → V_λ` from supercompactness.
- **The last step of Theorem 2.1 without equality (Υ).** The paper takes the failure of `φ` down to `𝒳̄[G]_λ̄`, across to `V[H]_λ̄` and up to `V[H]`. It is enough to go in the other direction: `φ(b)` holds in `V_Θ[H]`, which is contained in `𝒳̄[G]`, so the
  `Σ₁` formula that it gives for the names of a counterexample goes up to `𝒳̄[G]`. This needs a bound for the ranks of the names, but not that `λ` is a beth fixed point, nor the equality of rank-initial segments, only the two inclusions behind it. In Lean:
  [`UltimateL.Frame.false_of_counterexample_direct`](../../UltimateL/Section2/DirectArgument.lean#L53).
- **The second inclusion of Theorem 3.4 without the Martin–Steel theorem.** If a set of `V` is not universally Baire, it is not so after `σ`-closed forcing. So by Theorem 2.1 every universally Baire set of `V[J]` that is in `M` belongs to `j(Γ^∞)`. This part is
  [`UltimateL.mem_image_uBs_iff`](../../UltimateL/Section3/Sealing.lean#L87) in Lean. It remains that the universally Baire sets of `V[J]` are in `M`: for the full tower by the closure of `M` ([`UltimateL.towerSealing_full`](../../UltimateL/Section3/Sealing.lean#L129)), and for the countable tower by [`UltimateL.Steel.corollary5_6_2`](../../UltimateL/External/Steel/GenericEmbedding.lean#L56).
- **Corollary 3.8 from the first inclusion of Theorem 3.4 only.** This proof uses neither Steel's Corollary 5.6(2), nor Theorem 3.7 and the Weak Sealing Theorem, nor the claim that `V[J]` and `V[H]` have the same universally Baire sets. Suppose that `V = Ultimate-L` and that `δ` is
  supercompact. Let `J` be generic on `ℚ_{<δ}`, with `j : V → M`, and let `H` be the filter on `Col(ω, <δ)` of Larson's Theorem 6.2 ([`SetModel.Generic.exists_levyCol`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/StationaryTower/SymmetricExtension.lean#L44)), so that `V[J]` and `V[H]` have the same reals `ℝ*` and the same countable sequences of ordinals.
  1. By the first inclusion ([`UltimateL.image_uBs_subset`](../../UltimateL/Section3/Inclusion.lean#L52)), `j(Γ^∞) ⊆ Γ^∞` of `V[J]`.
  2. Every `B ∈ j(Γ^∞)` belongs to `Hom*_H`, the pointclass of the derived model at `δ`. There is a Woodin cardinal above `δ`, so in `V[J]` both `B` and its complement are given by countable systems of `δ⁺`-complete measures (Steel, Theorem 4.1). These measures are
     generated by measures of `V` (Steel, Proposition 5.4), so the two systems belong to `V[H ∩ Col(ω, <α)]` for some `α < δ`. Their Martin–Solovay trees there show that `B ∈ Hom*_H`.
  3. By the derived model theorem (Steel, Theorem 7.1), `L(ℝ*, Hom*_H)` satisfies AD. The set `j(Γ^∞)` is closed under continuous preimages by reals of `ℝ*`, so it is an initial segment of `Hom*_H` in the Wadge order, and it belongs to `L(ℝ*, Hom*_H)`.
  4. Under `V = Ultimate-L`, `L(ℝ, Γ^∞)` satisfies the axiom of choice (Woodin's notes, Remark 4.4; [`Woodin2019.remark4_4_ac`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/Sealing.lean#L126)). By elementarity `L(ℝ*, j(Γ^∞))` has a well-order of `ℝ*`. This contradicts AD in the larger model `L(ℝ*, Hom*_H)`.
- **Theorem 3.7 without the Weak Sealing Theorem.** Tower Sealing for the countable tower gives the equality in `V` directly: [`Woodin2019.Seal.sealed_of_towerSealing`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/SealingFromTowers.lean#L399), in the package lean4-woodin2019. So for Theorem 3.7 the passage through `V[H]` is a detour. The argument uses no derived models and no determinacy. It is a proof of Lemma 4.13 of
  Woodin's notes, which states the equality for a Woodin limit of Woodin cardinals `δ` with Tower Sealing at `δ`, for the case that `δ` is supercompact. Woodin's definition of Tower Sealing includes a proper class of Woodin cardinals and both towers; the proof uses the countable tower only.

### The formalization

- **Woodin's notes.** Theorem 3.4 is the hypothesis from which the package lean4-woodin2019 proves several theorems of the notes, among them the Sealing Theorem. The module [`WoodinNotes.lean`](../../UltimateL/WoodinNotes.lean) states them without it ([list](../../UltimateL/External/Woodin/README.md)).
- **For other projects.** The package [lean4-set-model](https://github.com/formal-set-theory/lean4-set-model) is a library for models of ZF and ZFC that does not depend on the paper:
  - definability of predicates and terms, with tactics that prove it;
  - ordinals, cardinals, recursion, reflection, normal measures, and supercompact, Woodin and extendible cardinals;
  - forcing over models of Zermelo set theory, generic extensions, iterations and closed forcing;
  - generic ultrapowers and stationary towers;
  - the constructible hierarchy over a set, ordinal definability, and symmetric extensions by the Levy collapse;
  - universally Baire sets: the equivalence of the topological and the tree definitions, homogeneous trees, semiscales, and the Martin–Steel theorem below a Woodin cardinal;
  - determinacy: Martin's theorem, the Wadge order, the cone measure, the coding lemma, Kunen's theorem on measures, and inner models with Woodin cardinals of models of determinacy;
  - Suslin sets under determinacy: scales, infinitary codes, and the largest Suslin cardinal of `L(A, ℝ)`.

  A part that is of general use for Mathlib is the calculus of definable sets.
