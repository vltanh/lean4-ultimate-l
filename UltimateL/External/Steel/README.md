# J. R. Steel, *The derived model theorem*

**Source.** J. R. Steel, *The derived model theorem*, in *Logic Colloquium 2006*, Cambridge University Press, 2009, pages 280 to
327, [doi:10.1017/cbo9780511605321.014](https://doi.org/10.1017/cbo9780511605321.014). The text consulted is the author's version of 29 May 2008.

**What the paper uses.** Corollary 5.6(2), at the end of the proof of Tower Sealing (Theorem 3.4): every universally Baire set of
`V[J]` belongs to `j(Γ^∞)`. The paper cites it as Corollary 4.6, its number in the [author's version](https://math.berkeley.edu/~steel/papers/dm.pdf) of 29 May 2008, whose sections are numbered from 0. The numbers
below are those of the published paper.

**Status: proved.** [`UltimateL.Steel.corollary5_6_2`](GenericEmbedding.lean#L56), from the formalization of Steel's paper, the package [lean4-steel2009](https://github.com/formal-set-theory/lean4-steel2009).

## The Lean statement and the source

| | Steel, Corollary 5.6(2) | The Lean statement |
| --- | --- | --- |
| Tower | the countable tower at a Woodin cardinal `δ` | the same |
| Pointclass | `Hom_{<l}`, for a limit `l > δ` of Woodin cardinals | the universally Baire sets |
| Large cardinals | the Woodin cardinals below `l` | a proper class of Woodin cardinals |
| Conclusion | `Hom_{<l}` of `V[J]` is an initial segment of `j(Hom_{<l})` in the Wadge order | every universally Baire set of `V[J]` belongs to the generic ultrapower `M` |

By [`UltimateL.towerSealing_iff`](../../Section3/Sealing.lean#L99), the Lean conclusion is equivalent to `Γ^∞ ⊆ j(Γ^∞)` in `V[J]` when `δ` is supercompact. The full tower does not need this result: see
[`UltimateL.towerSealing_full`](../../Section3/Sealing.lean#L129).

The collapse `π` of the generic ultrapower onto `M` is given in the statement. For a supercompact `δ` it exists and is unique: [`UltimateL.existsUnique_isCollapse`](../../Section2/Theorem2_1.lean#L134).

## The proof

1. Since there is a proper class of Woodin cardinals, there is a limit `l > δ` of Woodin cardinals: [`UltimateL.Steel.exists_isLimWoodin`](GenericEmbedding.lean#L39).
2. There is also a proper class of Woodin cardinals in `V[J]`, and `l` is a limit of them there. So every universally Baire set of `V[J]` belongs to `Hom_{<l}` of `V[J]`: [`UltimateL.Steel.mem_homLt_of_isUB`](GenericEmbedding.lean#L29). The trees that a
   universally Baire set has for the collapse `Col(ω, <l)` complement each other in every extension by a smaller forcing notion, and `Hom_{<l}` is the class of the sets with such trees (Steel, Theorems 3.1 and 4.1).
3. By Steel's corollary ([`DerivedModel.corollary5_6_2`](https://github.com/formal-set-theory/lean4-steel2009/blob/4b837ba55efed7baf71b91a954a2db45138e0bbd/DerivedModel/Section5/Corollary5_6.lean#L146)) `Hom_{<l}` of `V[J]` is contained in `j(Hom_{<l})`, which is an element of the transitive class `M`.
