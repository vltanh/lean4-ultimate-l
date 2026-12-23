module

public import UltimateL.Basic.Forcing.Evaluate
public import UltimateL.Basic.Forcing.LevyCollapse
public import UltimateL.Basic.SetTheory.LargeCardinals
public import UltimateL.Basic.StationaryTower.Defs
public import UltimateL.Basic.UniversallyBaire.Defs

/-!
# The countable tower and the Levy collapse

P. B. Larson, *Six lectures on the stationary tower*, Theorem 6.2, with the addition on universally Baire sets that the paper uses.
-/

@[expose] public section

namespace UltimateL.Larson

open SetModel

universe u

/-- The filter `H` of the proof of `thm:sealing2`: if `δ` is supercompact, there is a proper class of Woodin cardinals, and `J` is a
generic filter on the countable tower `ℚ_{<δ}`, then there is a `V`-generic filter `H` on `Col(ω, <δ)` such that `V[J]` and `V[H]` have the
same reals and the same universally Baire sets. The filter `H` belongs to a generic extension `V[J][K]` of `V[J]`, and the models are
compared there.

The paper asserts that `H` exists. For the reals this is Larson's Theorem 6.2; for the universally Baire sets it follows from Woodin's
theorem that, below Woodin cardinals, universally Baire sets are weakly homogeneously Suslin, and from the Martin-Solovay construction.
This is a hypothesis of the theorems that use it. -/
def Agreement : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (δ : V), IsSupercompact δ → ManyWoodin V →
    ∀ (hδ : IsLim δ) (J : Generic (towerQ δ hδ)),
      ∃ (H : Generic (levyCol δ)) (𝕊 : ForcingNotion J.Ext) (K : Generic 𝕊) (E : EndEmb H.Ext K.Ext),
        (∀ x, E (H.chkEmb x) = K.chkEmb (J.chkEmb x)) ∧ E (Rl H.Ext) = K.chkEmb (Rl J.Ext) ∧
          E (uBs H.Ext) = K.chkEmb (uBs J.Ext)

end UltimateL.Larson
