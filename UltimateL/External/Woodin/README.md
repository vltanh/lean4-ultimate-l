# W. H. Woodin, notes for the IMS Summer School

**Source.** W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic*, Institute for Mathematical Sciences, Singapore, 2019:
<https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf>. The definitions and results come from the formalization of the notes,
the package [lean4-woodin2019](https://github.com/formal-set-theory/lean4-woodin2019).

**What the paper uses.**

| Result | Where | In Lean | Status |
| --- | --- | --- | --- |
| Definition 2.5, the axiom `V = Ultimate-L` | Definition 3.6 | [`Woodin2019.IsUltimateL`](../../../palomar/UltimateL/Challenge.lean#L738) | definition |
| Definition 5.2, the Ultimate-L Conjecture | before Corollary 3.9 | [`Woodin2019.UltimateLConjecture`](../../../palomar/UltimateL/Challenge.lean#L795) | definition |
| Theorem 4.9(2), Weak Sealing | Theorem 3.7 | [`Woodin2019.theorem4_9_2`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/Sealing.lean#L217) | proved |
| Remark 4.4 | Corollary 3.8 | [`Woodin2019.Seal.notSealed`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/NotSealed.lean#L85) | the second statement of the remark, which the paper uses, is proved |

The notes state both results without proof.

## The Lean statements and the source

- **Weak Sealing.** [`Woodin2019.theorem4_9_2`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/Sealing.lean#L217) is clause (2) of Theorem 4.9 for the extension by `Col(ω, <δ)`, with the hypotheses of the notes: `δ` is supercompact and there
  is a proper class of Woodin cardinals. Clauses (1) and (3) are not used.
- **Remark 4.4.** The remark says that `V = Ultimate-L` implies that `L(Γ^∞, ℝ)` satisfies the axiom of choice, "and so" `P(ℝ) ∩ L(Γ^∞, ℝ) ≠ Γ^∞`. [`Woodin2019.Seal.notSealed`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/NotSealed.lean#L85) is
  this second statement. The first is [`Woodin2019.remark4_4_ac`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/Sealing.lean#L126), which the paper quotes and does not use.
- **The schema.** The second clause of `V = Ultimate-L` ranges over the `Σ₂` sentences. In [`Woodin2019.IsUltimateL`](../../../palomar/UltimateL/Challenge.lean#L738) it ranges over the sentences of the
  language. In a model with nonstandard natural numbers the formulation inside the theory also covers nonstandard sentences, so it implies the clause of
  [`Woodin2019.IsUltimateL`](../../../palomar/UltimateL/Challenge.lean#L738). Therefore [`Woodin2019.Seal.notSealed`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/NotSealed.lean#L85) is at least as strong as the remark for that formulation. Its proof applies the clause to one sentence.

## The proofs

Both proofs are in lean4-woodin2019, and neither uses a result of the paper.

- **Weak Sealing.** `L(Γ^∞, ℝ)` of `V[H]` is the derived model at `δ`, and its sets of reals are universally Baire by Theorem 9.3 of Steel, *The derived model theorem* ([`Woodin2019.ws_sealed`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/WeakSealingCollapse.lean#L179)).
- **Remark 4.4.** The outline is that of Goldberg and Hathaway ([arXiv:2505.01393](https://arxiv.org/abs/2505.01393), Section 9): a real that no universally Baire set codes reflects to a model `HOD^{L(A, ℝ)}`, which contradicts a basis theorem in `L(A, ℝ)`.

## What the paper gives for the notes

The package proves several theorems of the notes from the hypothesis that Tower Sealing holds at every supercompact cardinal ([`Woodin2019.TowerSealingAtSupercompacts`](https://github.com/formal-set-theory/lean4-woodin2019/blob/2a0e9aee74ff28c964edc79d2e3c88ae63893bd5/Woodin2019/Section4/TowerSealing.lean#L46)), because the notes state them without proof
and no source older than the notes was available for this hypothesis. It is Theorem 3.4 of the paper: [`UltimateL.WoodinNotes.towerSealingAtSupercompacts`](../../WoodinNotes.lean). The module [`WoodinNotes.lean`](../../WoodinNotes.lean) states these theorems without the hypothesis.

| Notes | Statement | In Lean |
| --- | --- | --- |
| Theorem 4.3(1), (3) and (4) | the Sealing Theorem: `Γ^∞ = P(ℝ) ∩ L(Γ^∞, ℝ)` in the extensions of `V` in which `V_{δ+1}` is countable, and an elementary embedding between their models `L(Γ^∞, ℝ)` | [`UltimateL.WoodinNotes.theorem4_3_1`](../../WoodinNotes.lean#L39), [`UltimateL.WoodinNotes.theorem4_3_3`](../../WoodinNotes.lean#L43), [`UltimateL.WoodinNotes.theorem4_3_4`](../../WoodinNotes.lean#L49) |
| Theorem 4.5, in part | these models satisfy ZF and `AD_ℝ`; the regularity of `Θ` is not proved | [`UltimateL.WoodinNotes.theorem4_5_adR`](../../WoodinNotes.lean#L55) |
| Theorem 4.9(1) and (3) | the extension by `Col(ω, <δ)` weakly seals `Γ^∞`, and its model `L(Γ^∞, ℝ)` has the theory of the later ones | [`UltimateL.WoodinNotes.theorem4_9_1`](../../WoodinNotes.lean#L60), [`UltimateL.WoodinNotes.theorem4_9_3`](../../WoodinNotes.lean#L65) |
| Theorem 4.14 | Tower Sealing at arbitrarily large cardinals in small extensions, from an extendible cardinal | [`UltimateL.WoodinNotes.theorem4_14`](../../WoodinNotes.lean#L72) |
| Theorem 5.3 | the Ultimate-L Conjecture implies the HOD Hypothesis in models with an extendible cardinal; by Corollary 3.9 its premise fails if there is such a model | [`UltimateL.WoodinNotes.theorem5_3`](../../WoodinNotes.lean#L83) |
| Remark 6.47 | the version of the conjecture without a weak extender model; it fails if ZFC with a proper class of extendible cardinals is consistent | [`UltimateL.WoodinNotes.remark6_47`](../../WoodinNotes.lean#L99), [`UltimateL.WoodinNotes.not_conjecture6_47`](../../WoodinNotes.lean#L105) |
| before Theorem 6.67 | `Ω`-provability in `V` and in a weak extender model with the `δ`-genericity property | [`UltimateL.WoodinNotes.text6_67_omega_logic`](../../WoodinNotes.lean#L112) |
| Remark 6.68 | the theory of `L(Γ^∞, ℝ)` in extensions of `V` and of such a model | [`UltimateL.WoodinNotes.remark6_68_sealed`](../../WoodinNotes.lean#L119) |
