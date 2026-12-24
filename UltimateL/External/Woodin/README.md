# W. H. Woodin, notes for the IMS Summer School

**Source.** W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic*, Institute for Mathematical Sciences, Singapore, 2019:
<https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf>.

**What the paper uses.**

| Result | Where | In Lean | Status |
| --- | --- | --- | --- |
| Definition 2.5, the axiom `V = Ultimate-L` | Definition 3.6 | [`UltimateL.IsUltimateL`](../../../palomar/UltimateL/Challenge.lean#L708) | definition |
| Definition 5.2, the Ultimate-L Conjecture | before Corollary 3.9 | [`UltimateL.UltimateLConjecture`](../../../palomar/UltimateL/Challenge.lean#L760) | definition |
| Theorem 4.9(2), Weak Sealing | Theorem 3.7 | [`UltimateL.Woodin.WeakSealing`](../../../palomar/UltimateL/Challenge.lean#L777) | assumed |
| Remark 4.4, with Theorem 2.7 | Corollary 3.8 | [`UltimateL.Woodin.NotSealed`](../../../palomar/UltimateL/Challenge.lean#L786) | assumed |

The notes state both results without proof. Each is a proposition and a hypothesis of every theorem that uses it.

## The Lean statements and the source

- **Weak Sealing.** `WeakSealing` is clause (2) of Theorem 4.9 for the extension by `Col(ω, <δ)`, with the hypotheses of the notes: `δ` is supercompact and there
  is a proper class of Woodin cardinals. Clauses (1) and (3) are not used.
- **Remark 4.4.** The remark says that `V = Ultimate-L` implies that `L(Γ^∞, ℝ)` satisfies the axiom of choice, "and so" `P(ℝ) ∩ L(Γ^∞, ℝ) ≠ Γ^∞`. `NotSealed` is
  this second statement.
- **The schema.** The second clause of `V = Ultimate-L` ranges over the `Σ₂` sentences. In [`IsUltimateL`](../../../palomar/UltimateL/Challenge.lean#L708) it ranges over the sentences of the
  language. In a model with nonstandard natural numbers the formulation inside the theory also covers nonstandard sentences, so it implies the clause of
  [`IsUltimateL`](../../../palomar/UltimateL/Challenge.lean#L708). Therefore `NotSealed` is at least as strong as the remark for that formulation. The proof of the remark applies the clause to one sentence.

## What a proof needs

- **Weak Sealing.** The equality of the universally Baire sets of `V[H]` with the sets of reals of the derived model at `δ`, and the theorem that
  `P(ℝ*) ∩ L(ℝ*, Hom*) = Hom*` when `δ` is a limit of Woodin cardinals and of `<δ`-strong cardinals (Steel, *The derived model theorem*, Theorem 8.3). The
  report describes an argument for Theorem 3.7 that does not use Weak Sealing.
- **Remark 4.4.** Theorem 2.7(1) of the notes: under `V = Ultimate-L` each real is ordinal definable in `L(A, ℝ)` for some universally Baire set `A`. Goldberg and
  Hathaway give a proof ([arXiv:2505.01393](https://arxiv.org/abs/2505.01393), Section 9). It uses determinacy in `L(A, ℝ)`, scales and the `Σ²₁` basis theorem. The rest is an
  argument with the property of Baire: no well-order of the reals is universally Baire.
