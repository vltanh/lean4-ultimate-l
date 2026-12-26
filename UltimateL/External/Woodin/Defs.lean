module

public import UltimateL.Basic.SetTheory.ClassStructure
public import UltimateL.Basic.SetTheory.Constructible
public import UltimateL.Basic.SetTheory.LargeCardinals
public import UltimateL.Basic.Forcing.Evaluate
public import UltimateL.Basic.UniversallyBaire.Defs

/-!
# `V = Ultimate-L` and the Ultimate-L Conjecture

* `Sealed V`: every set of reals of `L(ℝ, Γ^∞)` is universally Baire, that is `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)`.
* `IsUltimateL V`: the axiom `V = Ultimate-L`.
* `IsWeakExtenderModel N δ`: the class `N` is a weak extender model for the supercompactness of `δ`.
* `HasGenericity N δ`: the class `N` has the `δ`-genericity property.
* `UltimateLConjecture`: Woodin's conjecture.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

section Defs

variable (V : Type u) [L.Structure V] [IsZF V]

/-- `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)`: the universally Baire sets are the sets of reals of `L(ℝ, Γ^∞)`. -/
def Sealed : Prop := ∀ A : V, IsUB A ↔ InL (opair (Rl V) (uBs V)) A ∧ A ⊆ Rl V

variable {V}

/-- The class `HOD^{L(A, ℝ)}`, as a structure. -/
def HODL (A : V) : L.Substructure V := classSub (IsHODL (opair A (Rl V)))

variable (V)

/-- The axiom **`V = Ultimate-L`** (Definition 3.6): there is a proper class of Woodin cardinals, and every true `Σ₂` sentence holds in
`HOD^{L(A, ℝ)}` for some universally Baire set `A`. The second clause is a schema: it ranges over the `Σ₂` sentences of the language. -/
structure IsUltimateL : Prop where
  manyWoodin : ManyWoodin V
  reflects : ∀ φ : L.Sentence, IsSigma2 φ → V ⊨ φ → ∃ A : V, IsUB A ∧ HODL A ⊨ φ

variable {V}

/-- The class `N` is an inner model of ZFC: it is definable with parameters, transitive, contains the ordinals and satisfies ZFC. -/
structure IsInnerModel (N : V → Prop) : Prop where
  definable : DP fun c : Fin 1 → V => N (c 0)
  trans : ∀ x y, N x → y ∈ x → N y
  ord : ∀ α, IsOrd α → N α
  zfc : IsZFC (classSub N)

/-- The inner model `N` is a **weak extender model for the supercompactness of `δ`**: `δ` is supercompact and for every ordinal
`l > δ` there is a `δ`-complete normal fine ultrafilter `U` on `P_δ(l)` with `P_δ(l) ∩ N ∈ U` and `U ∩ N ∈ N`. -/
structure IsWeakExtenderModel (N : V → Prop) (δ : V) : Prop extends IsInnerModel N where
  supercompact : IsSupercompact δ
  exists_measure : ∀ l, IsOrd l → δ ∈ l → ∃ U, IsNormalMeasure U δ l ∧ sep (Pk δ l) N ∈ U ∧ N (sep U N)

/-- `g` is a filter on the forcing notion with conditions `P` and order `R` that meets every dense set in the class `N`. -/
structure IsGenericOver (N : V → Prop) (P R g : V) : Prop where
  subset : g ⊆ P
  up : ∀ p q, p ∈ g → Le P R p q → q ∈ g
  dir : ∀ p q, p ∈ g → q ∈ g → ∃ r, r ∈ g ∧ Le P R r p ∧ Le P R r q
  meets : ∀ D, N D → D ⊆ P → (∀ p, p ∈ P → ∃ q, q ∈ D ∧ Le P R q p) → ∃ p, p ∈ g ∧ p ∈ D

/-- The inner model `N` has the **`δ`-genericity property**: every `σ ⊆ δ` of size less than `δ` belongs to `N[g]` for some
`N`-generic filter `g` on a forcing notion of `N` of size less than `δ`. The elements of `N[g]` are the values `ev g τ` of the names
`τ` in `N`. -/
def HasGenericity (N : V → Prop) (δ : V) : Prop := ∀ σ, σ ⊆ δ → SizeLt σ δ →
  ∃ P R g : V, N P ∧ N R ∧ IsPoset P R ∧ SizeLt P δ ∧ IsGenericOver N P R g ∧ ∃ τ, N τ ∧ σ = ev g τ

end Defs

/-- **Woodin's Ultimate-L Conjecture**: the theory ZFC with an extendible cardinal proves that there are a cardinal `δ` and an inner
model `N` that is a weak extender model for the supercompactness of `δ`, satisfies `V = Ultimate-L` and has the `δ`-genericity
property. Provability is expressed by truth in all countable models of the theory. The formula that defines `N` may depend on the model, and the
clause of `IsUltimateL` on `Σ₂` sentences ranges over the sentences of the language only, not over the nonstandard sentences of a model. Both
make the conjecture weaker, and its failure stronger, than the formulation in Woodin's notes. -/
def UltimateLConjecture : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V], (∃ κ : V, IsExtendible κ) →
    ∃ (N : V → Prop) (δ : V) (h : IsWeakExtenderModel N δ),
      (haveI := h.zfc; IsUltimateL (classSub N)) ∧ HasGenericity N δ

end UltimateL
