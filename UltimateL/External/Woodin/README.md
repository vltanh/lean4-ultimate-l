# W. H. Woodin, notes for the IMS Summer School

**Source.** W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic*, Institute for Mathematical Sciences, Singapore, 2019:
<https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf>.

**What the paper uses.**

| Result | Where | In Lean | Status |
| --- | --- | --- | --- |
| Definition 2.5, the axiom `V = Ultimate-L` | Definition 3.6 | [`UltimateL.IsUltimateL`](../../../palomar/UltimateL/Challenge.lean#L737) | definition |
| Definition 5.2, the Ultimate-L Conjecture | before Corollary 3.9 | [`UltimateL.UltimateLConjecture`](../../../palomar/UltimateL/Challenge.lean#L790) | definition |
| Theorem 4.9(2), Weak Sealing | Theorem 3.7 | [`UltimateL.Woodin.WeakSealing`](Sealing.lean#L24), proved in [`UltimateL.weakSealing`](../../Section3/Sealing2.lean#L57) | proved |
| Remark 4.4, with Theorem 2.7 | Corollary 3.8 | [`UltimateL.Woodin.NotSealed`](Sealing.lean), proved in [`UltimateL.Woodin.notSealed`](ReflectionTheoremProof.lean#L78) | the second statement of the remark is proved |

The notes state both results without proof.

## The Lean statements and the source

- **Weak Sealing.** `WeakSealing` is clause (2) of Theorem 4.9 for the extension by `Col(ω, <δ)`, with the hypotheses of the notes: `δ` is supercompact and there
  is a proper class of Woodin cardinals. Clauses (1) and (3) are not used.
- **Remark 4.4.** The remark says that `V = Ultimate-L` implies that `L(Γ^∞, ℝ)` satisfies the axiom of choice, "and so" `P(ℝ) ∩ L(Γ^∞, ℝ) ≠ Γ^∞`. `NotSealed` is
  this second statement.
- **The schema.** The second clause of `V = Ultimate-L` ranges over the `Σ₂` sentences. In [`IsUltimateL`](../../../palomar/UltimateL/Challenge.lean#L737) it ranges over the sentences of the
  language. In a model with nonstandard natural numbers the formulation inside the theory also covers nonstandard sentences, so it implies the clause of
  [`IsUltimateL`](../../../palomar/UltimateL/Challenge.lean#L737). Therefore `NotSealed` is at least as strong as the remark for that formulation. The proof of the remark applies the clause to one sentence.

## The proof of Weak Sealing

The argument is the formalization's own, in [`WeakSealing.lean`](WeakSealing.lean). It takes Tower Sealing for the countable tower as a hypothesis, which is Theorem 3.4 of the paper, and it does not use derived models or
determinacy. The proof of Theorem 3.4 does not use Weak Sealing.

**The equality in `V`** ([`UltimateL.Woodin.sealed_of_towerSealing`](WeakSealing.lean#L386)). Let `δ` be supercompact, and suppose that a set of reals of `L(ℝ, Γ^∞)` is not universally Baire.

1. The sets of `L(ℝ, Γ^∞)` have codes: a finite sequence `A` of universally Baire sets, a finite sequence of ordinals and an element of `V_ω`. With the least ordinals, there is a counterexample `B₁` that is defined from `ℝ`, `Γ^∞`,
   `A` and elements of `V_ω` ([`SetModel.exists_inBad`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/SetTheory/ConstructibleCodes.lean#L386)).
2. Since `δ` is supercompact, a failure of the property of Baire reflects below `δ`: there are an inaccessible `κ < δ` and a name `τ` of a real for `Col(ω, <κ)` such that the preimage of `B₁` in the space of the filters does not have the property of Baire
   ([`SetModel.IsSupercompact.exists_failBP`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/UniversallyBaire/CollapseReduction.lean#L295)).
3. Take trees for the sets in `A` whose projections complement each other in the extensions by `Col(ω, <δ)`. Let `Φ` say, about an extension by `Col(ω, <δ)`, that the real of `τ` belongs to the set defined as `B₁` from the projections of the trees. The conditions of `Col(ω, <κ)` that force `Φ`,
   together with the restrictions `q ↾ κ` of the conditions `q` of `Col(ω, <δ)` that force `¬Φ`, are dense. A condition of the first kind is incompatible with one of the second kind: if `r` extended both, `r ∪ q` would force `Φ` and `¬Φ`.
   The conditions of the first kind give an open set `O` of filters. By the choice of `κ` and `τ`, the filters `g` for which `τ_g ∈ B₁` and `g ∈ O` are not equivalent are not covered by countably many nowhere dense sets.
4. So the countable subsets of `V_κ` over which one of these filters is generic form a stationary set ([`SetModel.isStat_genSet`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/UniversallyBaire/GenericPoints.lean#L354)), a condition of the countable tower at `δ`.
5. Let `J` contain this condition. In the generic ultrapower `M` there is a filter `g` on `j(Col(ω, <κ))` with the two statements of 3 for `j(B₁)` and `j(O)` not equivalent, and such that `H₀ = {s : j(s) ∈ g}` is `V`-generic on `Col(ω, <κ)`.
   The real of `j(τ)` and `g` is `τ_{H₀}` ([`UltimateL.Woodin.exists_filter`](WeakSealing.lean#L327)).
6. For each condition `q` of `Col(ω, <δ)` with `q ↾ κ ∈ H₀` there is a generic filter `H ∋ q` that extends `H₀` such that `V[H]` has the reals and the universally Baire sets of `V[J]`. So the image
   under `j` of a set in `A` is the projection of its tree in `V[J]`. The models `M` and `V[J]` have the same ordinals and the same reals, and by Tower Sealing `j(Γ^∞)` is `Γ^∞` of `V[J]`. Hence `j(B₁)` is defined in `V[J]` as in 1 from
   these projections, and `Φ` holds in `V[H]` if and only if `τ_{H₀} ∈ j(B₁)` ([`UltimateL.Woodin.exists_levyCol_phi_iff`](WeakSealing.lean#L368)).
7. Some condition of `H₀` is of one of the two kinds of 3. If it forces `Φ`, then `τ_{H₀} ∈ j(B₁)` and `g ∈ j(O)`. If it is `q ↾ κ` for a `q` that forces `¬Φ`, then `τ_{H₀} ∉ j(B₁)`, and `g ∉ j(O)`, because `j(q ↾ κ) ∈ g` is incompatible
   with the conditions that give `j(O)`. Both cases contradict the choice of `g`.

Apart from Theorem 3.4, the argument uses more than a Woodin limit of Woodin cardinals only in step 2. The proper class of Woodin cardinals is used in step 2, for inaccessible cardinals above every forcing notion and for the absorption of forcing notions by collapses,
and in step 6, for the universally Baire sets of `V[J]` and `V[H]`.

**The equality in `V[H]`** ([`UltimateL.Woodin.weakSealing_of_towerSealing`](WeakSealing.lean#L516)). By elementarity the equality holds in `M`, and by Tower Sealing in `V[J]`, since the two have the same ordinals and the same reals. Every condition of `Col(ω, <δ)` belongs to
a generic filter `H` such that `V[H]` has the reals and the universally Baire sets of some `V[J]`. So no condition forces that the equality fails.

## The proof of Remark 4.4

The proof is in [`NotSealedProof.lean`](NotSealedProof.lean), [`ReflectionTheoremProof.lean`](ReflectionTheoremProof.lean) and the modules below. Its outline is that of Goldberg and Hathaway ([arXiv:2505.01393](https://arxiv.org/abs/2505.01393), Section 9), who derive the
main point from the `Σ²₁` basis theorem in `L(A, ℝ)`, for a universally Baire set `A`. The basis theorem needs a reflection of `Σ₁` statements to Suslin co-Suslin sets, for which the only written proof found is in lecture notes, with several steps left as exercises (see the end of this section).
The formalization proves this reflection for the models `L(A, ℝ)`, from arbitrarily large Woodin cardinals and the equality of Theorem 3.7, which give determinacy there. Its argument is its own at several places.

Let `V = Ultimate-L`, and suppose that every set of reals of `L(ℝ, Γ^∞)` is universally Baire.

1. **A real that no universally Baire set codes.** Otherwise `L(ℝ, Γ^∞)` would have a definable choice function for nonempty sets of reals, and so a set without the property of Baire ([`UltimateL.Woodin.exists_uncoded`](UncodedReal.lean#L141)). One `Σ₂` sentence says that there is such a real in some `V_γ`, `γ` a limit of ordinals with measures
   ([`SetModel.exists_reflected`](ReflectedSentence.lean#L146)).
2. **Reflection.** By the axiom this sentence is true in the model `HOD` of `L(A, ℝ)` for some universally Baire `A`. Let `x` be the real that it gives. All sets of reals of `L(A, ℝ)` are universally Baire, so the axiom of determinacy holds there ([`UltimateL.Woodin.ad_of_sealed`](NotSealedProof.lean#L330)). `HOD` has no measures above `Θ`
   ([`SetModel.InL.isModMeas_subset_theta`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/OrdinalDefinability/MeasuresAboveTheta.lean#L438)), so `γ ≤ Θ`.
3. **The basis theorem** ([`SetModel.basisUB`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/OrdinalDefinability/BasisUB.lean#L313)). Since `x` is ordinal definable in `L(A, ℝ)`, it is coded by some set of reals of `L(A, ℝ)`. By 4 it is coded by a set that is Suslin and co-Suslin. Under determinacy such a set is the projection of a homogeneous tree, whose measures are ordinal definable by a theorem of Kunen
   ([`SetModel.AD.kunen`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Determinacy/KunenMeasures.lean#L367)). So the set may be taken ordinal definable and universally Baire in `HOD` for the spaces in `V_Θ`, and in `HOD` it still codes `x`. This contradicts the choice of `x` in 2.
4. **The reflection theorem** ([`UltimateL.Woodin.ReflectionTheorem`](NotSealedProof.lean#L318)): a real formula that holds in `L(A, ℝ)` for some set of reals holds for a set that is Suslin and co-Suslin there.

The proof of 4 has three parts.

- **The largest Suslin cardinal** ([`SetModel.AD.nonempty_suslinTop`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Suslin/LargestSuslin.lean#L1198)). Every universally Baire set carries a semiscale with universally Baire relations ([`SetModel.IsUB.exists_semiscale`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/UniversallyBaire/Semiscales.lean#L486)), so `L(A, ℝ)` is a submodel of a model `L(B, ℝ)` of determinacy in which all its sets of reals are Suslin ([`SetModel.IsUB.exists_larger`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Suslin/LargerModel.lean#L236)). In `L(A, ℝ)` some set of
  reals is not Suslin. Every set of reals of `L(A, ℝ)` has an infinitary code in the larger model ([`SetModel.IsSuslin.exists_code`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Suslin/InfinitaryCodes.lean#L607)), and from a set outside of the largest good class of Suslin sets one obtains a code in `L(A, ℝ)` with a critical node ([`SetModel.EndEmb.IsLarger.exists_isCritNode`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Suslin/CriticalCodes.lean#L359)). The first true successor of this node gives a Suslin set with a norm of regular length `κ`, whose complement is not Suslin: `κ` is the largest Suslin cardinal of `L(A, ℝ)`.
- **A good tree** ([`SetModel.SuslinTop.exists_isGT`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Suslin/GoodTree.lean#L396)): a scale on the complete set whose relations are coded in the set itself, with a list of the traces of the types over `T` on the countable sets of reals.
- **The hull argument** ([`SetModel.reflectsGood_SCS`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Reflection/Setting.lean#L562)). Suppose that a real formula holds in `L(A, ℝ)` for some set of reals, but for no set that is Suslin and co-Suslin.
  1. This is visible in a level of the hierarchy over the good tree `T`, its ultrapower by the cone measure, and the reals ([`SetModel.exists_symCtr`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Reflection/Setting.lean#L195)).
  2. By determinacy there is, in an extension of `L(A, ℝ)` by a Prikry forcing, a model `N` of ZFC that contains these trees and has infinitely many Woodin cardinals, whose supremum `l` is `ω₁` of `L(A, ℝ)` ([`SetModel.AD.exists_woodinModel`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/HODWoodin/WoodinModel.lean#L434)). The reals of `L(A, ℝ)` are those of a symmetric extension of `N` by `Col(ω, <l)`
     ([`SetModel.WoodinModel.exists_symmetric`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Reflection/SymmetricExtension.lean#L259)), so the level is in such an extension.
  3. The complement of the projection of `T` is not Suslin in `L(A, ℝ)`. Hence for some `ρ < l` the countable sets that `T` misses form a stationary set in `N` ([`SetModel.WoodinModel.exists_isStat_missP`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Reflection/StationaryMissedSets.lean#L162)).
  4. This set gives two elementary submodels `X ⊆ Y` of a rank-initial segment of `N`. The level over the collapse of `X` is a transitive model `Q` with the reals of the collapse `Ȳ` of `Y`. Some section of the projection of the image of `T` in `Ȳ` codes a scale on the complement of the
     projection in `Q` ([`SetModel.HullPair.exists_scaleOn`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Reflection/Main.lean#L312)), so it is not in `Q`.
  5. Let two models of determinacy with the same reals and the tree `T` lie in a model of dependent choice for reals that also has these reals. If the complement of the projection of `T` is not Suslin in one of them, they cannot both have sets of reals that the other lacks ([`SetModel.no_divergence`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Suslin/NoDivergence.lean#L352)). So every set of reals of `Q` is a continuous preimage of this section, also the set for which the formula holds. By elementarity the formula holds for a continuous
     preimage of a section in `Q`, which is Suslin and co-Suslin there. This contradicts the choice of the level ([`SetModel.hullStatement`](https://github.com/vltanh/lean4-set-model/blob/97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296/SetModel/Reflection/Main.lean#L457)).

The axiom of choice is not used in the proofs inside `L(A, ℝ)`, only dependent choice, which `L(A, ℝ)` inherits from `V`.

**The literature on the reflection theorem.**

- Steel proves the `Σ²₁` basis theorem for derived models ([*The derived model theorem*](https://math.berkeley.edu/~steel/papers/dm.pdf), Section 7). Steel and Trang (Remark 4 of the paper below) say that a model of AD⁺ with a largest Suslin cardinal is one, and cite unpublished notes of Steel for the proof.
- In general the basis theorem follows from `Σ₁`-reflection to Suslin co-Suslin sets under AD⁺ ([Steel and Trang](https://math.berkeley.edu/~steel/papers/AD+reflection.pdf), Theorem 1). AD_ℝ fails in `L(A, ℝ)`. For this case Steel and Trang cite notes of Steel (*An optimal consistency strength
  lower bound for AD_ℝ*, 2008) and of Zhu (*The Derived Model Theorem II*, 2010) that are not published.
- [M. Zeman's handwritten notes](https://web.archive.org/web/2015/http://wwwmath.uni-muenster.de/logik/Personen/rds/notes_by_zeman_1.pdf) of Steel's lectures in Münster in July 2010 contain a proof (pages A6 to A8, A15 to A21 and A29 to A32), with several steps left as exercises.
