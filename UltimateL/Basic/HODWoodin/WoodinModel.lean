module

public import UltimateL.Basic.HODWoodin.BoundedWoodin
public import UltimateL.Basic.HODWoodin.DegreePrikry
public import UltimateL.Basic.Forcing.Quotient
public import UltimateL.Basic.SetTheory.ConstructibleChoice

/-!
# A model with infinitely many Woodin cardinals below the first uncountable ordinal

`V` is a model of ZF and AD, `Y` is a relation on an ordinal, and `l` is the first uncountable ordinal of `V`. A `WoodinModel h Y l` is an inner model `N = classSub (InL X)` of ZFC in an extension
`G.Ext` of `V` by the Prikry forcing for the `Y`-degrees, with the following properties.

* `Y` belongs to `N` (`Y_mem`).
* `N` has a sequence `d` of length `ω` that is increasing and cofinal in `l`, and its entries are Woodin cardinals of `N` (`d_mem`, `woodin`, `mono`, `cofinal`). So `l` has cofinality `ω` in `N`.
* The levels of the cumulative hierarchy of `N` below `l` are countable sets of `V` (`level`).
* Each real of `V` is computed from a filter in `V` that is generic over `N`, for a forcing notion of `N` on an ordinal below `l` (`generic`).

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Sections 6 and 7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-- A model `classSub (InL X)` of ZFC in an extension of `V` by the Prikry forcing for the `Y`-degrees, with Woodin cardinals that are cofinal in the ordinal `l` of `V`. -/
structure WoodinModel {V : Type u} [L.Structure V] [IsZF V] (h : AD V) (Y l : V) where
  /-- The forcing notion. -/
  ℙ : ForcingNotion V
  prikry : ℙ = prikP h Y
  /-- The generic filter. -/
  G : Generic ℙ
  /-- The set from which the model is constructed. -/
  X : G.Ext
  /-- The sequence of the Woodin cardinals. -/
  d : G.Ext
  zfc : IsZFC (classSub (InL X))
  Y_mem : InL X (G.chkEmb Y)
  d_mem : InL X d
  woodin : ∀ n, n ∈ (omega : V) → ∃ η, η ∈ l ∧ app d (G.chkEmb n) = G.chkEmb η ∧
    ∃ h : InL X (G.chkEmb η), IsWoodinB (⟨G.chkEmb η, h⟩ : classSub (InL X))
  mono : ∀ n, n ∈ (omega : G.Ext) → app d n ∈ app d (succ n)
  cofinal : ∀ β, β ∈ l → ∃ n, n ∈ (omega : G.Ext) ∧ G.chkEmb β ∈ app d n
  level : ∀ ξ, ξ ∈ l → ∃ η, η ∈ l ∧ ξ ∈ η ∧ ∃ R : V, R ≼ᶜ omega ∧ ∀ u : G.Ext, u ∈ G.chkEmb R ↔ InL X u ∧ rk u ∈ G.chkEmb η
  generic : ∀ z, z ∈ Rl V → ∃ ν ro en h : V, ν ∈ l ∧ IsPoset ν ro ∧ InL X (G.chkEmb ro) ∧ InL X (G.chkEmb en) ∧ h ⊆ ν ∧
    GenIn (G.chkEmb ν) (G.chkEmb ro) (sep (power (G.chkEmb ν)) (InL X)) (G.chkEmb h) ∧
    ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) → (app z n = m ↔ ∃ ξ, ξ ∈ h ∧ opair (opair n m) ξ ∈ en)

end SetModel
