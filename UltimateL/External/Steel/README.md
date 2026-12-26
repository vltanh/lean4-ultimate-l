# J. R. Steel, *The derived model theorem*

**Source.** J. R. Steel, *The derived model theorem*, in *Logic Colloquium 2006*, Cambridge University Press, 2009, pages 280 to
327, [doi:10.1017/cbo9780511605321.014](https://doi.org/10.1017/cbo9780511605321.014). The text consulted is the author's version of 29 May 2008.

**What the paper uses.** Corollary 4.6, at the end of the proof of Tower Sealing (Theorem 3.4): every universally Baire set of
`V[J]` belongs to `j(Γ^∞)`.

**Status: proved.** [`UltimateL.Steel.corollary4_6`](GenericEmbedding.lean#L30).

## The Lean statement and the source

| | Steel, Corollary 4.6(2) | The Lean statement |
| --- | --- | --- |
| Tower | the countable tower at a Woodin cardinal `δ` | the same |
| Pointclass | `Hom_{<l}`, for a limit `l > δ` of Woodin cardinals | the universally Baire sets |
| Large cardinals | the Woodin cardinals below `l` | a proper class of Woodin cardinals |
| Conclusion | `Hom_{<l}` of `V[J]` is an initial segment of `j(Hom_{<l})` in the Wadge order | every universally Baire set of `V[J]` belongs to the generic ultrapower `M` |

The two pointclasses agree for all large `l` when there is a proper class of Woodin cardinals. By [`UltimateL.towerSealing_iff`](../../Section3/Sealing.lean#L99), the
Lean conclusion is equivalent to `Γ^∞ ⊆ j(Γ^∞)` in `V[J]` when `δ` is supercompact. The full tower does not need this result: see
[`UltimateL.towerSealing_full`](../../Section3/Sealing.lean#L129).

The collapse `π` of the generic ultrapower onto `M` is given in the statement. For a supercompact `δ` it exists and is unique: [`UltimateL.existsUnique_isCollapse`](../../Section2/Theorem2_1.lean#L134).
Of the proper class of Woodin cardinals the proof uses one above `δ`.

## The proof

The argument compares measures of `V` with their images under `j`, as Steel's does, with countable completeness of sequences of measures in place of homogeneity systems and their trees. Let `A` be a universally Baire set of `V[J]` and `δ₁ > δ` a Woodin cardinal.

1. In a model with a Woodin cardinal, countably many values are enough for a universally Baire set: [`SetModel.exists_countable_system`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/UniversallyBaire/CountableSystem.lean#L222).
   This takes the place of Woodin's theorem that universally Baire sets have weakly homogeneous trees (Steel, Theorem 3.1).
2. Hence `A` is given in `V[J]` by countably many `κ`-complete measures of `V`, for some `κ > δ`. A real `x` is in `A` if and only if one of certain sequences of
   these measures is countably complete: [`SetModel.Generic.exists_measures`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/UniversallyBaire/MeasureSystem.lean#L288).
3. A sequence of these measures is countably complete if and only if the sequence of their images under `j` is, both in `V[J]` (compare Steel, Lemma 4.5):
   [`SetModel.Generic.IsCollapse.cc_jmap`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/StationaryTower/MeasureTransfer.lean#L47), [`SetModel.Generic.IsCollapse.cc_of_jmap`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/StationaryTower/MeasureTransfer.lean#L123).
4. `M` is closed under countable sequences in `V[J]` ([`SetModel.Generic.IsCollapse.exists_eq_of_isFn`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/StationaryTower/OmegaClosed.lean#L154)), so it contains the sequence of the images,
   countable completeness is absolute between `M` and `V[J]` ([`SetModel.EndEmb.cc_iff`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/UniversallyBaire/Threads.lean#L154)), and `M` contains `A`:
   [`SetModel.Generic.IsCollapse.exists_eq_of_isUB`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/StationaryTower/MeasureTransfer.lean#L300).

It does not use the Martin–Steel theorem.
