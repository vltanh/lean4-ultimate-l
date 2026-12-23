module

public import UltimateL.Basic.Forcing.GenericExtension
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

/-- **The filter `H`** (`agreement:H`) of the proof of Theorem 3.7: if `δ` is supercompact, there is a proper class of Woodin cardinals, and `J` is a
generic filter on the countable tower `ℚ_{<δ}`, then there is a `V`-generic filter `H` on `Col(ω, <δ)` such that `V[J]` and `V[H]` have the
same reals and the same universally Baire sets. The filter `H` belongs to a generic extension `V[J][K]` of `V[J]`. The models are compared
there: `k` is the inclusion of `V[J]` and `E` is the inclusion of `V[H]`.

The paper asserts that `H` exists. For the reals this is what the proof of Larson's Theorem 6.2 gives: the two models have the same countable
sets of ordinals. The clause on the universally Baire sets is not in Larson's notes, and the paper gives no argument for it. It follows from the
agreement of the reals, because the homogeneity measures of completeness above `δ` that witness it come from `V` (Steel, *The derived model
theorem*, Proposition 4.4). This is a hypothesis of the theorems that use it. -/
def Agreement : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (δ : V), IsSupercompact δ → ManyWoodin V →
    ∀ J : Set V, IsGen (condQ δ) (towerRel (condQ δ)) J →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt J W i →
        ∃ (H : Set V) (W₁ : Type u) (_ : L.Structure W₁) (_ : IsZFC W₁) (i₁ : V → W₁)
          (P R : W) (K : Set W) (W₂ : Type u) (_ : L.Structure W₂) (_ : IsZFC W₂) (k : W → W₂) (E : W₁ → W₂),
          IsGen (colP δ) (colR δ) H ∧ IsGenExt H W₁ i₁ ∧ IsPoset P R ∧ IsGen P R K ∧ IsGenExt K W₂ k ∧
            (∀ x y, E x ∈ E y ↔ x ∈ y) ∧ (∀ x w, w ∈ E x → ∃ y, w = E y) ∧ (∀ x, E (i₁ x) = k (i x)) ∧
              E (Rl W₁) = k (Rl W) ∧ E (uBs W₁) = k (uBs W)

end UltimateL.Larson
