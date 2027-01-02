# P. B. Larson, *Six lectures on the stationary tower*

**Source.** P. B. Larson, *Six lectures on the stationary tower*, lecture notes, 19 November 2012, Theorem 6.2:
<https://paulblarson.github.io/toronto_tower.pdf>. The paper cites no source for the statement below.

**What the paper uses.** The proof of Theorem 3.7 takes a `V`-generic filter `H` on `Col(ω, <δ)` such that `V[J]` and `V[H]` have the same reals and
the same universally Baire sets, for a generic filter `J` on the countable tower at `δ`.

**Status: proved.** [`UltimateL.Larson.agreement`](Agreement.lean#L29).

## The Lean statement and the source

| | Larson, proof of Theorem 6.2 | The Lean statement |
| --- | --- | --- |
| Large cardinals | `δ` is a Woodin limit of Woodin cardinals | the same, and a proper class of Woodin cardinals for the universally Baire sets |
| The filter `H` | generic on `Col(ω, <δ)`, in a forcing extension of `V[J]` | the same; the two models are compared in the extension `V[J][K]` to which `H` belongs |
| Conclusion | `V[J]` and `V[H]` have the same countable sets of ordinals | they have the same reals and the same universally Baire sets |

A supercompact cardinal is a Woodin limit of Woodin cardinals ([`SetModel.IsSupercompact.exists_isWoodin`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/SetTheory/WoodinLimit.lean#L70)). The clause on the universally Baire sets is not in the notes.

## The proof

The construction of `H` is Larson's. Steps 1 and 3 have arguments of their own.

1. Every sequence `ω → V` of `V[J]` belongs to `V[J ∩ V_η]` for some `η < δ` such that `J ∩ V_η` is generic for the countable tower at `η`:
   [`SetModel.Generic.exists_mem_restrict`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/StationaryTower/SmallTowers.lean#L424). Larson's Lemma 5.1 shows that the sets that capture the predense sets are stationary with a chain of countable models. Here the
   generic embedding of the tower at `η` shows it.
2. In `V[J]`, `δ` is `ω₁`. Force there with the `V`-generic filters on the collapses `Col(ω, <α)`, `α < δ`, ordered by extension. The union `H` of the generic filter
   is `V`-generic on `Col(ω, <δ)`: [`SetModel.EndEmb.Caught.exists_symmetric`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/Forcing/SymmetricCollapse.lean#L422).
3. A sequence `ω → V` of `V[J]` belongs to `V[H]`. Given a generic filter `h` on `Col(ω, <α)` in `V[J]`, a small extension `V[g]` contains the sequence and `h`. It is an extension of `V[h]` by a
   quotient ([`SetModel.Generic.exists_quotient`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/Forcing/Quotient.lean#L178)), and a larger collapse absorbs it
   ([`SetModel.Generic.exists_absorb`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/Forcing/Absorption.lean#L173)). Larson uses that a poset that a collapse makes countable is absorbed by the collapse, up to equivalence of forcing notions. Here an
   explicit map from the collapse to the quotient, along one new coordinate, gives the larger filter.
4. Conversely, a sequence `ω → V` of `V[H]` belongs to `V[H ∩ Col(ω, <α)]` for some `α < δ`, and so to `V[J]`.

The clause on the universally Baire sets follows, for two extensions of `V` with the same `ω`-sequences of elements of `V`
([`SetModel.Generic.map_uBs_eq`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/UniversallyBaire/Agreement.lean#L251)).

1. For arbitrarily large `κ`, a universally Baire set `A` of the first extension is given by a sequence `σ` of measures of `V`, complete for families indexed by elements of `V_κ`, and a set `E`: a real `x` is in `A` if and
   only if one of certain sequences of the measures is countably complete ([`SetModel.Generic.exists_measures`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/UniversallyBaire/MeasureSystem.lean#L288)).
2. The second extension contains `σ` and `E`, and the same sequences are countably complete there. So `A` belongs to it.
3. A set of reals that is given in this way for arbitrarily large `κ` is universally Baire: the measures define trees for `A` and for its complement, the second one a form of the Martin–Solovay tree, and the two
   trees complement each other in every extension by a poset of size less than `κ` ([`SetModel.Generic.isUB_of_measures`](https://github.com/formal-set-theory/lean4-set-model/blob/f46f814c3b65accba58410957fda9ee517261196/SetModel/UniversallyBaire/MartinSolovay.lean#L311)).
