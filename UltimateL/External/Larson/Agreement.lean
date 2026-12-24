module

public import UltimateL.Basic.StationaryTower.SymmetricExtension
public import UltimateL.Basic.UniversallyBaire.Agreement

/-!
# The countable tower and the Levy collapse

P. B. Larson, *Six lectures on the stationary tower*, Theorem 6.2, with the addition on universally Baire sets that the paper uses.
-/

@[expose] public section

namespace UltimateL.Larson

open SetModel

universe u

/-- **The filter `H`** (`agreement:H`) of the proof of Theorem 3.7: if `δ` is a Woodin limit of Woodin cardinals, there is a proper class of Woodin cardinals,
and `J` is a generic filter on the countable tower `ℚ_{<δ}`, then there is a `V`-generic filter `H` on `Col(ω, <δ)` such that `V[J]` and `V[H]` have the same reals and the same
universally Baire sets. The filter `H` belongs to a generic extension `V[J][K]` of `V[J]`. The models are compared there: `K.chkEmb` is the inclusion of `V[J]` and
`E` is the inclusion of `V[H]`.

The paper asserts that `H` exists. The filter is that of Larson's proof of his Theorem 6.2: in `V[J]`, force with the generic filters on the collapses `Col(ω, <α)`, `α < δ`. Two steps of his proof have
other arguments here: that the filter `J` restricts to generic filters on smaller towers (`Generic.exists_restrict`), and that a larger collapse absorbs a small extension (`Generic.exists_absorb`).
Larson compares the countable sets of ordinals of the two models. The clause on the universally Baire sets is not in his notes. A universally Baire set of either model is given by a sequence of measures of
`V` (`Generic.exists_measures`). The sequence is in the other model too, and defines a universally Baire set there, by a form of the Martin–Solovay tree (`Generic.isUB_of_measures`). -/
theorem agreement {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ : V} (hδ : IsWoodin δ) (hlim : ∀ ρ, ρ ∈ δ → ∃ η, η ∈ δ ∧ ρ ∈ η ∧ IsWoodin η)
    (hW : ManyWoodin V) (hl : IsLim δ) (J : Generic (towerQ δ hl)) :
    ∃ (H : Generic (levyCol δ)) (ℍ : ForcingNotion J.Ext) (K : Generic ℍ) (E : EndEmb H.Ext K.Ext), (∀ x, E (H.chkEmb x) = K.chkEmb (J.chkEmb x)) ∧
      E (Rl H.Ext) = K.chkEmb (Rl J.Ext) ∧ E (uBs H.Ext) = K.chkEmb (uBs J.Ext) := by
  obtain ⟨ℍ, K, H, E, -, hE, h1, h2⟩ := J.exists_levyCol hδ.hasStrongEmb (fun ρ hρ => let ⟨η, h3, h4, h5⟩ := hlim ρ hρ; ⟨η, h3, h4, h5.hasStrongEmb⟩) (empty_mem_colP δ)
  exact ⟨H, ℍ, K, E, hE, SetModel.ext fun z => ⟨EndEmb.map_Rl_subset h2 z, EndEmb.map_Rl_subset h1 z⟩, H.map_uBs_eq J hW hE h2 h1⟩

end UltimateL.Larson
