# W. H. Woodin, notes for the IMS Summer School

**Source.** W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic*, Institute for Mathematical Sciences, Singapore, 2019:
<https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf>.

**What the paper uses.**

| Result | Where | In Lean | Status |
| --- | --- | --- | --- |
| Definition 2.5, the axiom `V = Ultimate-L` | Definition 3.6 | [`UltimateL.IsUltimateL`](../../../palomar/UltimateL/Challenge.lean#L720) | definition |
| Definition 5.2, the Ultimate-L Conjecture | before Corollary 3.9 | [`UltimateL.UltimateLConjecture`](../../../palomar/UltimateL/Challenge.lean#L772) | definition |
| Theorem 4.9(2), Weak Sealing | Theorem 3.7 | [`UltimateL.Woodin.WeakSealing`](Sealing.lean#L24), proved in [`UltimateL.weakSealing`](../../Section3/Sealing2.lean#L56) | proved |
| Remark 4.4, with Theorem 2.7 | Corollary 3.8 | [`UltimateL.Woodin.NotSealed`](../../../palomar/UltimateL/Challenge.lean#L791) | assumed |

The notes state both results without proof. Remark 4.4 is a proposition and a hypothesis of every theorem that uses it.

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

## What a proof of Remark 4.4 needs

Theorem 2.7(1) of the notes: under `V = Ultimate-L` each real is ordinal definable in `L(A, ℝ)` for some universally Baire set `A`. Goldberg and Hathaway give a proof ([arXiv:2505.01393](https://arxiv.org/abs/2505.01393), Section 9). For the
set `A` that the axiom gives, it uses the following facts about `L(A, ℝ)`.

- Determinacy, which follows from a proper class of Woodin cardinals by theorems of Martin, Steel and Woodin.
- Homogeneous trees whose measures are ordinal definable. They come from the coding lemma and strong partition cardinals.
- The `Σ²₁` basis theorem. Steel proves it for derived models ([*The derived model theorem*](https://math.berkeley.edu/~steel/papers/dm.pdf), Section 7), and nothing says that `L(A, ℝ)` is one. In general it follows from `Σ₁`-reflection to Suslin co-Suslin sets under AD⁺
  ([Steel and Trang](https://math.berkeley.edu/~steel/papers/AD+reflection.pdf), Theorem 1). AD_ℝ fails in `L(A, ℝ)`, so there is a largest Suslin cardinal. For
  this case Steel and Trang cite notes of Steel (*An optimal consistency strength lower bound for AD_ℝ*, 2008) and of Zhu (*The Derived Model Theorem II*, 2010) that are not published. A proof is in
  [M. Zeman's handwritten notes](https://web.archive.org/web/2015/http://wwwmath.uni-muenster.de/logik/Personen/rds/notes_by_zeman_1.pdf) of Steel's lectures in Münster in July 2010 (pages A6 to A8, A15 to A21 and A29 to A32), with several steps left as exercises.

The rest is an argument with the property of Baire: no well-order of the reals is universally Baire.
