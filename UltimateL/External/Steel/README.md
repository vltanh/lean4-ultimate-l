# J. R. Steel, *The derived model theorem*

**Source.** J. R. Steel, *The derived model theorem*, in *Logic Colloquium 2006*, Cambridge University Press, 2009, pages 280 to
327, [doi:10.1017/cbo9780511605321.014](https://doi.org/10.1017/cbo9780511605321.014). The text consulted is the author's version of 29 May 2008.

**What the paper uses.** Corollary 4.6, at the end of the proof of Tower Sealing (Theorem 3.4): every universally Baire set of
`V[J]` belongs to `j(Γ^∞)`.

**Status: assumed.** [`UltimateL.Steel.Corollary4_6`](../../../palomar/UltimateL/Challenge.lean#L718) is a proposition and a hypothesis of every theorem that uses it.

## The Lean statement and the source

| | Steel, Corollary 4.6(2) | `Corollary4_6` |
| --- | --- | --- |
| Tower | the countable tower at a Woodin cardinal `δ` | the same |
| Pointclass | `Hom_{<l}`, for a limit `l > δ` of Woodin cardinals | the universally Baire sets |
| Large cardinals | the Woodin cardinals below `l` | a proper class of Woodin cardinals |
| Conclusion | `Hom_{<l}` of `V[J]` is an initial segment of `j(Hom_{<l})` in the Wadge order | `Γ^∞` of `V[J]` is contained in `j(Γ^∞)` |

The two pointclasses agree for all large `l` when there is a proper class of Woodin cardinals. That equality uses Woodin's theorem that
universally Baire sets are weakly homogeneously Suslin (Steel, Theorem 3.1), the Martin–Solovay tree (Theorem 1.20) and the
Martin–Steel theorem (Theorem 2.1, whose proof Steel omits).

The full tower does not need this result: see [`UltimateL.towerSealing_full`](../../Section3/Sealing.lean#L129).

## What a proof needs

By [`UltimateL.towerSealing_iff`](../../Section3/Sealing.lean#L99) it is enough to show that every universally Baire set of `V[J]` belongs to the generic ultrapower `M`. This needs:

- homogeneity systems of measures and weakly homogeneous trees;
- Woodin's theorem that universally Baire sets have weakly homogeneous trees, by the stationary tower at a Woodin cardinal above `δ`;
- the lift of `δ⁺`-complete measures of `V` to `V[J]`, and Steel's Lemma 4.5, which compares the ultrapowers.

It does not need the Martin–Steel theorem.
