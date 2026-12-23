module

public import UltimateL.Basic.SetTheory.LargeCardinals
public import UltimateL.Basic.StationaryTower.Ordinals
public import UltimateL.Basic.UniversallyBaire.Defs

/-!
# Universally Baire sets of the extension by the countable tower

J. R. Steel, *The derived model theorem*, Corollary 4.6, in the form in which the paper uses it.
-/

@[expose] public section

namespace UltimateL.Steel

open SetModel

universe u

/-- **Steel, Corollary 4.6**, as used in the proof of Tower Sealing: if `δ` is a Woodin cardinal, there is a proper class of Woodin
cardinals, and `J` is a generic filter on the countable tower `ℚ_{<δ}` with embedding `j : V → M ⊆ V[J]`, then every universally Baire
set of `V[J]` belongs to `j(Γ^∞)`.

Steel states the result for the pointclasses `Hom_{<l}`, where `l > δ` is a limit of Woodin cardinals; with a proper class of Woodin
cardinals `Γ^∞` is the intersection of the pointclasses of homogeneously Suslin sets. This is a hypothesis of the theorems that
use it. -/
def Corollary4_6 : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (δ : V), IsWoodin δ → ManyWoodin V →
    ∀ (hδ : IsLim δ) (J : Generic (towerQ δ hδ)) (π : (J.uf (.countable hδ)).Ult → J.Ext),
      J.IsCollapse (.countable hδ) π → uBs J.Ext ⊆ π ((J.uf (.countable hδ)).j (uBs V))

end UltimateL.Steel
