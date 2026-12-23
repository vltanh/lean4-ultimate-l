module

public import UltimateL.Basic.SetTheory.LargeCardinals
public import UltimateL.Basic.StationaryTower.GenericUltrapower
public import UltimateL.Basic.UniversallyBaire.Defs

/-!
# Universally Baire sets of the extension by the countable tower

J. R. Steel, *The derived model theorem*, Corollary 4.6, in the form in which the paper uses it.
-/

@[expose] public section

namespace UltimateL.Steel

open SetModel FirstOrder.Language

universe u

/-- **Steel, Corollary 4.6** (`steel:cor4.6`), as used in the proof of Tower Sealing: if `δ` is a Woodin cardinal, there is a proper class of Woodin
cardinals, and `J` is a generic filter on the countable tower `ℚ_{<δ}` with embedding `j : V → M ⊆ V[J]`, then every universally Baire
set of `V[J]` belongs to `j(Γ^∞)`. The value `j(Γ^∞)` is `π` at the constant function on any `a ∈ J`.

Steel states the result for the pointclasses `Hom_{<l}`, where `l > δ` is a limit of Woodin cardinals. With a proper class of Woodin
cardinals `Γ^∞ = Hom_{<l}` for all large `l`, which gives this form. This is a hypothesis of the theorems that use it. -/
def Corollary4_6 : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (δ : V), IsWoodin δ → ManyWoodin V →
    ∀ J : Set V, IsGen (condQ δ) (towerRel (condQ δ)) J →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt J W i →
        ∀ π : V → W, IsUltMap J i π → ∀ a, a ∈ J → uBs W ⊆ π (lam a fun _ => uBs V)

/-- Corollary 4.6 for the constructed extension and ultrapower. -/
theorem Corollary4_6.of_isCollapse (h : Corollary4_6.{u}) {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ : V}
    (hδ : IsWoodin δ) (hW : ManyWoodin V) (hl : IsLim δ) (J : Generic (towerQ δ hl))
    {ρ : (J.uf (.countable hl)).Ult → J.Ext} (hρ : J.IsCollapse (.countable hl) ρ) :
    uBs J.Ext ⊆ ρ ((J.uf (.countable hl)).j (uBs V)) := by
  classical
  let π : V → J.Ext := fun f => if h : IsFnOn J.carrier f then ρ (ucls J (.countable hl) h) else ∅
  have hπ : ∀ f (h : IsFnOn J.carrier f), π f = ρ (ucls J (.countable hl) h) := fun f h => dite_eq_left h
  have h1 : IsUltMap J.carrier J.chkEmb π := hρ.isUltMap (FirstOrder.Language.Equiv.refl L J.Ext) (fun _ => rfl) hπ
  obtain ⟨a, ha⟩ := J.exists_mem
  obtain ⟨h2, h3⟩ := ucls_const (J := J) (hℙ := .countable hl) (x := uBs V) ha
  have h4 := h V δ hδ hW J.carrier J.isGen J.Ext J.chkEmb J.isGenExt π h1 a ha
  rwa [hπ _ h2, h3] at h4

end UltimateL.Steel
