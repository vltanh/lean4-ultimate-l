# W. H. Woodin, notes for the IMS Summer School

**Source.** W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic*, Institute for Mathematical Sciences, Singapore, 2019:
<https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf>.

**What the paper uses.**

| Result | Where | In Lean | Status |
| --- | --- | --- | --- |
| Definition 2.5, the axiom `V = Ultimate-L` | Definition 3.6 | [`UltimateL.IsUltimateL`](../../../palomar/UltimateL/Challenge.lean#L720) | definition |
| Definition 5.2, the Ultimate-L Conjecture | before Corollary 3.9 | [`UltimateL.UltimateLConjecture`](../../../palomar/UltimateL/Challenge.lean#L772) | definition |
| Theorem 4.9(2), Weak Sealing | Theorem 3.7 | [`UltimateL.Woodin.WeakSealing`](Sealing.lean#L24), proved in [`UltimateL.weakSealing`](../../Section3/Sealing2.lean#L57) | proved |
| Remark 4.4, with Theorem 2.7 | Corollary 3.8 | [`UltimateL.Woodin.NotSealed`](Sealing.lean), proved in [[`UltimateL.Woodin.notSealed`](ReflectionTheoremProof.lean#L78)] | proved |

The notes state both results without proof.

## The Lean statements and the source

- **Weak Sealing.** `WeakSealing` is clause (2) of Theorem 4.9 for the extension by `Col(ω, <δ)`, with the hypotheses of the notes: `δ` is supercompact and there
  is a proper class of Woodin cardinals. Clauses (1) and (3) are not used.
- **Remark 4.4.** The remark says that `V = Ultimate-L` implies that `L(Γ^∞, ℝ)` satisfies the axiom of choice, "and so" `P(ℝ) ∩ L(Γ^∞, ℝ) ≠ Γ^∞`. `NotSealed` is
  this second statement.
- **The schema.** The second clause of `V = Ultimate-L` ranges over the `Σ₂` sentences. In [`IsUltimateL`](../../../palomar/UltimateL/Challenge.lean#L720) it ranges over the sentences of the
  language. In a model with nonstandard natural numbers the formulation inside the theory also covers nonstandard sentences, so it implies the clause of
  [`IsUltimateL`](../../../palomar/UltimateL/Challenge.lean#L720). Therefore `NotSealed` is at least as strong as the remark for that formulation. The proof of the remark applies the clause to one sentence.

## The proof of Weak Sealing

The argument is the formalization's own, in [`WeakSealing.lean`](WeakSealing.lean). It takes Tower Sealing for the countable tower as a hypothesis, which is Theorem 3.4 of the paper, and it does not use derived models or
determinacy. The proof of Theorem 3.4 does not use Weak Sealing.

**The equality in `V`** ([`UltimateL.Woodin.sealed_of_towerSealing`](WeakSealing.lean#L386)). Let `δ` be supercompact, and suppose that a set of reals of `L(ℝ, Γ^∞)` is not universally Baire.

1. The sets of `L(ℝ, Γ^∞)` have codes: a finite sequence `A` of universally Baire sets, a finite sequence of ordinals and an element of `V_ω`. With the least ordinals, there is a counterexample `B₁` that is defined from `ℝ`, `Γ^∞`,
   `A` and elements of `V_ω` ([`SetModel.exists_inBad`](../../Basic/SetTheory/ConstructibleCodes.lean#L292)).
2. Since `δ` is supercompact, a failure of the property of Baire reflects below `δ`: there are an inaccessible `κ < δ` and a name `τ` of a real for `Col(ω, <κ)` such that the preimage of `B₁` in the space of the filters does not have the property of Baire
   ([`SetModel.IsSupercompact.exists_failBP`](../../Basic/UniversallyBaire/CollapseReduction.lean#L243)).
3. Take trees for the sets in `A` whose projections complement each other in the extensions by `Col(ω, <δ)`. Let `Φ` say, about an extension by `Col(ω, <δ)`, that the real of `τ` belongs to the set defined as `B₁` from the projections of the trees. The conditions of `Col(ω, <κ)` that force `Φ`,
   together with the restrictions `q ↾ κ` of the conditions `q` of `Col(ω, <δ)` that force `¬Φ`, are dense. A condition of the first kind is incompatible with one of the second kind: if `r` extended both, `r ∪ q` would force `Φ` and `¬Φ`.
   The conditions of the first kind give an open set `O` of filters. By the choice of `κ` and `τ`, the filters `g` for which `τ_g ∈ B₁` and `g ∈ O` are not equivalent are not covered by countably many nowhere dense sets.
4. So the countable subsets of `V_κ` over which one of these filters is generic form a stationary set ([`SetModel.isStat_genSet`](../../Basic/UniversallyBaire/GenericPoints.lean#L281)), a condition of the countable tower at `δ`.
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
main point from the `Σ²₁` basis theorem in `L(A, ℝ)`, for a universally Baire set `A`. The basis theorem needs a reflection of `Σ₁` statements to Suslin co-Suslin sets, for which the literature gives only lecture notes with several steps left as exercises (references below).
The formalization proves this reflection for the models `L(A, ℝ)`, from determinacy, with an argument of its own at several places.

Let `V = Ultimate-L`, and suppose that every set of reals of `L(ℝ, Γ^∞)` is universally Baire.

1. **A real that no universally Baire set codes.** Otherwise `L(ℝ, Γ^∞)` would have a definable choice function for nonempty sets of reals, and so a set without the property of Baire ([[`UltimateL.Woodin.exists_uncoded`](UncodedReal.lean#L141)]). One `Σ₂` sentence says that there is such a real in some `V_γ`, `γ` a limit of ordinals with measures
   ([`UltimateL.Woodin.exists_reflected`]).
2. **Reflection.** By the axiom this sentence is true in the model `HOD` of `L(A, ℝ)` for some universally Baire `A`. Let `x` be the real that it gives. All sets of reals of `L(A, ℝ)` are universally Baire, so the axiom of determinacy holds there ([[`UltimateL.Woodin.ad_of_sealed`](NotSealedProof.lean#L330)]). `HOD` has no measures above `Θ`
   ([[`SetModel.InL.isModMeas_subset_theta`](../../Basic/OrdinalDefinability/MeasuresAboveTheta.lean#L344)]), so `γ ≤ Θ`.
3. **The basis theorem** ([[`SetModel.basisUB`](../../Basic/OrdinalDefinability/BasisUB.lean#L242)]). Since `x` is ordinal definable in `L(A, ℝ)`, it is coded by some set of reals of `L(A, ℝ)`. By 4 it is coded by a set that is Suslin and co-Suslin. Under determinacy such a set is the projection of a homogeneous tree, whose measures are ordinal definable by a theorem of Kunen
   ([[`SetModel.AD.kunen`](../../Basic/Determinacy/KunenMeasures.lean#L282)]). So the set may be taken ordinal definable and universally Baire in `HOD` for the spaces in `V_Θ`, and in `HOD` it still codes `x`. This contradicts 1.
4. **The reflection theorem** ([[`UltimateL.Woodin.ReflectionTheorem`](NotSealedProof.lean#L318)]): a real formula that holds in `L(A, ℝ)` for some set of reals holds for a set that is Suslin and co-Suslin there.

The proof of 4 has three parts.

- **The largest Suslin cardinal** ([[`SetModel.AD.nonempty_suslinTop`](../../Basic/Suslin/LargestSuslin.lean#L922)]). Every universally Baire set carries a semiscale with universally Baire relations ([[`SetModel.IsUB.exists_semiscale`](../../Basic/UniversallyBaire/Semiscales.lean#L374)]), so `L(A, ℝ)` is a submodel of a model `L(B, ℝ)` of determinacy in which all its sets of reals are Suslin ([[`SetModel.IsUB.exists_larger`](../../Basic/Suslin/LargerModel.lean#L187)]). In `L(A, ℝ)` some set of
  reals is not Suslin. The comparison of the two models, with codes for sets of reals by well-founded trees of ordinals, shows that `L(A, ℝ)` has a largest Suslin cardinal `κ`, which is regular, and a tree `T` on `ω × κ` whose projection is a complete Suslin set.
- **A good tree** ([[`SetModel.SuslinTop.exists_isGT`](../../Basic/Suslin/GoodTree.lean#L310)]): a scale on the complete set whose relations are coded in the set itself, with a list of the traces of the types over `T` on the countable sets of reals.
- **The hull argument** ([[`SetModel.reflectsGood_SCS`](../../Basic/Reflection/Setting.lean#L458)]). By determinacy some Prikry extension of `L(A, ℝ)` has an inner model `N` of ZFC that contains the good tree and its ultrapower by the cone measure, with infinitely many Woodin cardinals whose supremum is `ω₁` of `L(A, ℝ)`, and whose symmetric collapse has the reals of `L(A, ℝ)`
  ([[`SetModel.AD.exists_woodinModel`](../../Basic/HODWoodin/WoodinModel.lean#L354)], [[`SetModel.WoodinModel.exists_symmetric`](../../Basic/Reflection/SymmetricExtension.lean#L203)]). If the reflection fails, some condition forces this over `N`. The projection of `T` misses reals of small generic extensions of `N`, because its complement is not Suslin in `L(A, ℝ)`; so the countable sets that show this form a stationary set
  ([[`SetModel.WoodinModel.exists_isStat_missP`](../../Basic/Reflection/StationaryMissedSets.lean#L134)]). A hull `M̄` of such a set, for which the stationary tower captures the reals, contains a real of the image of `T` that is not in the projection of the collapsed tree `T̄`. In `M̄` the initial segment of the scale at this real is a set `C` that is not in the collapsed model `L(Ā, ℝ̄)`, and all sets of reals of
  the collapsed model are continuous preimages of `C`, because two models of determinacy with the tree `T̄` and the same reals cannot both have sets that the other lacks ([[`SetModel.no_divergence`](../../Basic/Suslin/NoDivergence.lean#L274)]). So the counterexample reflects to a section of the projection of `T`, which is Suslin and co-Suslin.

The axiom of choice is not used in the proofs inside `L(A, ℝ)`, only dependent choice, which `L(A, ℝ)` inherits from `V`.
