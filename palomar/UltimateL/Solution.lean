module

public import UltimateL.MainResults

/-!
# The failure of the Ultimate-L Conjecture: proofs

The theorems of the Challenge, proved from the library.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace UltimateLChallenge

open SetModel UltimateL

/-- Over a countable model every condition `p` of a poset belongs to a generic filter `G`, and the extension `V[G]` exists. -/
theorem exists_genExt {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R p : V} (hP : IsPoset P R) (hp : p ∈ P) :
    ∃ G : Set V, IsGen P R G ∧ p ∈ G ∧ ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (i : V → W), IsGenExt G W i :=
  exists_isGenExt hP hp

/-- Two generic extensions by the same filter are isomorphic over the ground model. -/
theorem genExt_unique {V : Type u} [L.Structure V] [IsZFC V] {P R : V} {G : Set V} (hP : IsPoset P R) (hG : IsGen P R G)
    {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] {i : V → W} {k : V → U} (hi : IsGenExt G W i) (hk : IsGenExt G U k) :
    ∃ e : W ≃[L] U, ∀ x, e (i x) = k x :=
  hi.exists_equiv_of hP hG hk

/-- **Theorem 2.1.** Let `δ` be supercompact, let `P` be the set of conditions of one of the two stationary towers at `δ`, let `J` be a `V`-generic filter,
and `W = V[J]`. The generic ultrapower has a collapse `π`, unique on the functions with domain in `J`. Its range `M` is a model of ZFC. Let `φ` be a `Π₂`
formula and `a ∈ M`. If `M ⊨ □^{ω₁} φ(a)`, then `V[J] ⊨ φ(a)`. For the full tower, `M ⊨ □^δ φ(a)` implies `V[J] ⊨ φ(a)`. -/
theorem theorem2_1 {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ P : V} {J : Set V} {W : Type u} [L.Structure W] [IsZFC W]
    {i : V → W} (hδ : IsSupercompact δ) (hP : P = condP δ ∨ P = condQ δ) (hJ : IsGen P (towerRel P) J) (hW : IsGenExt J W i) :
    (∃ π, IsUltMap J i π ∧ ∀ π', IsUltMap J i π' → ∀ f, IsFnOn J f → π' f = π f) ∧
      ∀ π, IsUltMap J i π → ∃ _ : IsZFC (ultM J π), ∀ φ : L.BoundedFormula Empty 1, IsPi2 φ → ∀ a : ultM J π,
        (∀ κ, IsOmega1 κ → BoxExt κ φ ![a] → φ.Realize Empty.elim ![(a : W)]) ∧
          (P = condP δ → ∀ d : ultM J π, (d : W) = i δ → BoxExt d φ ![a] → φ.Realize Empty.elim ![(a : W)]) :=
  main_theorem2_1 hδ hP hJ hW

/-- **Tower Sealing for the full tower.** If `δ` is supercompact and `J` is a generic filter on the full stationary tower at `δ`, then `j(Γ^∞)` is the set of
the universally Baire sets of `V[J]`. -/
theorem towerSealing_full {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V} {J : Set V} {W : Type u} [L.Structure W] [IsZFC W]
    {i : V → W} (hδ : IsSupercompact δ) (hJ : IsGen (condP δ) (towerRel (condP δ)) J) (hW : IsGenExt J W i)
    {π : V → W} (hπ : IsUltMap J i π) {a : V} (ha : a ∈ J) : π (lam a fun _ => uBs V) = uBs W :=
  main_towerSealing_full hδ hJ hW hπ ha

/-- **Theorem 3.4** (Tower Sealing), conditional on Steel's Corollary 4.6. If `δ` is supercompact, there is a proper class of Woodin cardinals and `J` is a
generic filter on one of the stationary towers at `δ`, then `j(Γ^∞)` is the set of the universally Baire sets of `V[J]`. -/
theorem theorem3_4 (h46 : Steel.Corollary4_6.{u}) {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ P : V} {J : Set V} {W : Type u}
    [L.Structure W] [IsZFC W] {i : V → W} (hδ : IsSupercompact δ) (hC : ManyWoodin V) (hP : P = condP δ ∨ P = condQ δ)
    (hJ : IsGen P (towerRel P) J) (hW : IsGenExt J W i) {π : V → W} (hπ : IsUltMap J i π) {a : V} (ha : a ∈ J) :
    π (lam a fun _ => uBs V) = uBs W :=
  main_theorem3_4 h46 hδ hC hP hJ hW hπ ha

/-- **Theorem 3.7**, conditional on three assumed results. If there are a supercompact cardinal and a proper class of Woodin cardinals, then
`Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)`. -/
theorem theorem3_7 (h46 : Steel.Corollary4_6.{u}) (hH : Larson.Agreement.{u}) (hWS : Woodin.WeakSealing.{u})
    {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ : V} (hδ : IsSupercompact δ) (hW : ManyWoodin V) : Sealed V :=
  UltimateL.theorem3_7 h46 hH hWS hδ hW

/-- **Corollary 3.8**, conditional on four assumed results. If `V = Ultimate-L`, there is no supercompact cardinal. -/
theorem corollary3_8 (h46 : Steel.Corollary4_6.{u}) (hH : Larson.Agreement.{u}) (hWS : Woodin.WeakSealing.{u}) (hNS : Woodin.NotSealed.{u})
    {V : Type u} [L.Structure V] [Countable V] [IsZFC V] (hU : IsUltimateL V) : ¬ ∃ δ : V, IsSupercompact δ :=
  UltimateL.corollary3_8 h46 hH hWS hNS hU

/-- The main step of Corollary 3.9, conditional on four assumed results. A weak extender model `N` for the supercompactness of `δ` does not satisfy
`V = Ultimate-L`. -/
theorem not_isUltimateL_of_weakExtender (h46 : Steel.Corollary4_6.{u}) (hH : Larson.Agreement.{u}) (hWS : Woodin.WeakSealing.{u})
    (hNS : Woodin.NotSealed.{u}) {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {N : V → Prop} {δ : V} (h : IsWeakExtenderModel N δ) :
    haveI := h.zfc
    ¬ IsUltimateL (classSub N) :=
  UltimateL.not_isUltimateL_of_weakExtender h46 hH hWS hNS h

/-- **Corollary 3.9**, conditional on four assumed results. If ZFC with an extendible cardinal is consistent, the Ultimate-L Conjecture fails. -/
theorem corollary3_9 (h46 : Steel.Corollary4_6.{u}) (hH : Larson.Agreement.{u}) (hWS : Woodin.WeakSealing.{u}) (hNS : Woodin.NotSealed.{u})
    (hcon : ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W), ∃ κ : W, IsExtendible κ) :
    ¬ UltimateLConjecture.{u} :=
  UltimateL.corollary3_9 h46 hH hWS hNS hcon

end UltimateLChallenge
