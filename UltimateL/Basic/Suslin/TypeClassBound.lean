module

public import UltimateL.Basic.Suslin.ClassRelations
public import UltimateL.Basic.Suslin.SuslinTypes
public import UltimateL.Basic.Suslin.TypeCodeLength

/-!
# The bound for the codes of types

Let `T` be a tree on `ω × κ`. The code `tcS T κ` codes the types of all finite sequences over `T`, and the relation `clQ (tcS T κ) (tcL T κ)` consists of the pairs of a real `x` and a code `u` of
the number of the classes of its nodes at `x`.

* `AD.clQ_tcS_mem`, `AD.exists_clQ_tcS`: this relation is total, and it is in every pointclass that is closed under complements and contains a prewellorder of length `κ`.
* `AD.hasNm_gmN_tcS`: a uniformization of the relation in the pointclass `Γ` gives a prewellorder in `Γ` whose length is the ordinal of the number of the classes, modulo the cone filter.
  `EndEmb.exists_hasNm_types` is the version for a pointclass of a submodel with the same reals, where the ordinal is computed in the larger model.
* `EndEmb.IsLarger.exists_isSus_types`: hence there is an ordinal `ν < supNm Γ` such that all types over `T` in the submodel and their complements are `ν`-Suslin there.

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 11.
-/

@[expose] public section

namespace SetModel

universe u v

section Relation

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Γ T κ κ₁ c f x : V}

/-- **The relation of the classes for the types over a tree** is in every pointclass that is closed under complements and contains a prewellorder of length `κ`. -/
theorem AD.clQ_tcS_mem (h : AD V) (hΓ : IsSdPtCl Γ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hκΓ : κ ∈ supNm Γ) : clQ (tcS T κ) (tcL T κ) ∈ Γ := by
  obtain ⟨π, hπ⟩ := h.exists_isNmIn_tcL hΓ hω hT hκΓ
  exact h.clQ_mem hΓ hπ (isCode_tcS ((isOrd_supNm Γ).mem hκΓ) hT)

/-- The relation of the classes is total. -/
theorem AD.exists_clQ_tcS (h : AD V) (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hx : x ∈ Rl V) : ∃ u, u ∈ Rl V ∧ jn x u ∈ clQ (tcS T κ) (tcL T κ) := h.exists_jn_mem_clQ (isCode_tcS hκ hT) hx

/-- **The bound**: a uniformization of the relation in the pointclass gives a prewellorder in the pointclass whose length is the ordinal of the function that sends a real to the number of the classes. -/
theorem AD.hasNm_gmN_tcS (h : AD V) (hΓ : IsSdPtCl Γ) (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hκ₁ : IsOmega1 κ₁) (hc : IsUltRk κ₁ c) (hf : IsFunc f (Rl V) (Rl V))
    (hfΓ : sep (Rl V) (fun w => odd w = app f (evn w)) ∈ Γ) (hQ : ∀ x, x ∈ Rl V → jn x (app f x) ∈ clQ (tcS T κ) (tcL T κ)) : HasNm Γ (app c (gmN (tcS T κ) (tcL T κ))) :=
  h.hasNm_of_unif hΓ (isCode_tcS hκ hT) hκ₁ hc hf hfΓ hQ

end Relation

section Submodel

variable {W : Type u} {W' : Type v} [L.Structure W] [L.Structure W'] [IsZF W] [IsZF W'] {e : EndEmb W W'}

/-- **The bound in a submodel.** The ordinal is computed in the larger model, and the pointclass and the uniformization are in the submodel. -/
theorem EndEmb.exists_hasNm_types (hL : e.IsLarger) {Γ T κ f : W} {κ₁ c : W'} (hΓ : IsSdPtCl Γ) (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hκ₁ : IsOmega1 κ₁) (hc : IsUltRk κ₁ c)
    (hf : IsFunc f (Rl W) (Rl W)) (hfΓ : sep (Rl W) (fun w => odd w = app f (evn w)) ∈ Γ) (hQ : ∀ x, x ∈ Rl W → jn x (app f x) ∈ clQ (tcS T κ) (tcL T κ)) :
    ∃ ν, HasNm Γ ν ∧ e ν = app c (gmN (tcS (e T) (e κ)) (tcL (e T) (e κ))) := by
  obtain ⟨ν, h1, h2⟩ := e.exists_hasNm_of_unif hL.rl hL.ad hΓ (isCode_tcS hκ hT) hκ₁ hc hf hfΓ hQ
  exact ⟨ν, h1, by rw [h2, e.map_tcS hL.rl hκ hT, e.map_tcL hL.rl hκ hT]⟩

/-- **Types are Suslin below the supremum of the lengths.** Let `Γ` be a pointclass in the submodel that is closed under complements, and suppose that it contains a uniformization `F` of the relation of
the classes. Then there is an ordinal `ν < supNm Γ` such that all types over `T` in the submodel, and their complements, are `ν`-Suslin there. -/
theorem EndEmb.IsLarger.exists_isSus_types (hL : e.IsLarger) (hAD : AD W) {Γ T κ F : W} (hΓ : IsSdPtCl Γ) (hκ : IsOrd κ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hF : F ∈ Γ)
    (hFQ : F ⊆ clQ (tcS T κ) (tcL T κ)) (hu : ∀ x, x ∈ Rl W → (∃ u, u ∈ Rl W ∧ jn x u ∈ clQ (tcS T κ) (tcL T κ)) → ∃! u, u ∈ Rl W ∧ jn x u ∈ F) :
    ∃ ν, ν ∈ supNm Γ ∧ ∀ C, IsType T κ C → IsSus ν C ∧ IsSus ν (Rl W \ C) := by
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := W)
  obtain ⟨κ₁, hκ₁⟩ := exists_omega1 (V := W')
  obtain ⟨c, hc⟩ := exists_isUltRk (l := κ₁) hL.ad (hL.dc _)
  obtain ⟨ν, h4, h5⟩ := e.exists_hasNm_of_unifSet hL.rl hL.ad hΓ (isCode_tcS hκ hT) hκ₁ hc hF hFQ fun x hx => hu x hx (hAD.exists_clQ_tcS hκ hT hx)
  rw [e.map_tcS hL.rl hκ hT, e.map_tcL hL.rl hκ hT] at h5
  exact ⟨ν, h4.mem_supNm hΓ.toIsPtCl, fun C hC => hL.isSus_type hκ hω hT hκ₁ hc hθ ((hθ.2 ν).2 ⟨h4.isOrd, .inr h4.isImR⟩) (h5 ▸ Subset.refl _) hC⟩

/-- The same statement with the Suslin representation of coded sets as a hypothesis. -/
theorem EndEmb.exists_isSus_types (hL : e.IsLarger) (_H : e.SusOfCodes) (hAD : AD W) {Γ T κ F : W} (hΓ : IsSdPtCl Γ) (hκ : IsOrd κ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hF : F ∈ Γ)
    (hFQ : F ⊆ clQ (tcS T κ) (tcL T κ)) (hu : ∀ x, x ∈ Rl W → (∃ u, u ∈ Rl W ∧ jn x u ∈ clQ (tcS T κ) (tcL T κ)) → ∃! u, u ∈ Rl W ∧ jn x u ∈ F) :
    ∃ ν, ν ∈ supNm Γ ∧ ∀ C, IsType T κ C → IsSus ν C ∧ IsSus ν (Rl W \ C) :=
  hL.exists_isSus_types hAD hΓ hκ hω hT hF hFQ hu

end Submodel

end SetModel
