module

public import UltimateL.Basic.Suslin.CodesOfTypes
public import UltimateL.Basic.Suslin.LargerModel

/-!
# Types over a tree are Suslin

Let `W` be a transitive class of a larger model `W'` (`EndEmb.IsLarger`), and let `T ∈ W` be a tree on `ω × κ`. In `W'` let `S_T` be the code `tcS T κ`, whose nodes code the types of the finite
sequences of elements of `κ`, let `γ_x` be the number of the classes of its nodes at the real `x`, and let `δ` be the ordinal of the function `x ↦ γ_x` in the ultrapower of `ω₁` by the cone measure.

* `EndEmb.isSus_type`: if `δ ≤ λ` and `λ` is an image of the reals in `W`, then every type over `T` that is in `W`, and its complement, are `λ`-Suslin in `W`. The ordinal `δ` depends on the tree `T`,
  but not on the type.

The proof uses one code for all types over `T` (`AD.exists_code_type`) and the Suslin representation of a set of reals of `W` with a code in `W'`, which is a hypothesis (`EndEmb.SusOfCode`).

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 11.
-/

@[expose] public section

namespace SetModel

universe u v

variable {W : Type u} {W' : Type v} [L.Structure W] [L.Structure W'] [IsZF W] [IsZF W'] {e : EndEmb W W'}

/-- A set of reals `D` of `W` that is coded in `W'` by the node `i` of the code `S` is `λ`-Suslin in `W` if `λ` is an image of the reals in `W` and bounds the ordinal of the function `g` for an
indexing of `S` with the bound `g`. -/
def EndEmb.SusOfCode (e : EndEmb W W') : Prop := ∀ {κ₁ c₁ S l g I i : W'} {lam D : W}, IsOmega1 κ₁ → IsUltRk κ₁ c₁ → IsCode S l → IsIndexing κ₁ S l g I → i ∈ l →
  IsOrd lam → IsImR lam → app c₁ g ⊆ e lam → e D = cdA S i → IsSus lam D

/-- **Types are Suslin.** -/
theorem EndEmb.isSus_type (hL : e.IsLarger) (H : e.SusOfCode) {T κ lam C : W} {κ₁ c₁ : W'} (hκ : IsOrd κ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hκ₁ : IsOmega1 κ₁) (hc₁ : IsUltRk κ₁ c₁)
    (hl : IsOrd lam) (hlR : IsImR lam) (hle : app c₁ (gmN (tcS (e T) (e κ)) (tcL (e T) (e κ))) ⊆ e lam) (hC : IsType T κ C) : IsSus lam C ∧ IsSus lam (Rl W \ C) := by
  obtain ⟨S, l, I, hS, hI, h1⟩ := hL.ad.exists_code_type (e.isOrd_iff.2 hκ) (by rw [← e.map_omega, e.subset_iff]; exact hω) (e.isTreeOn_iff.2 hT) hκ₁ (hL.dc _)
  obtain ⟨⟨i, hi, h2⟩, j, hj, h3⟩ := h1 (e C) ((e.isType_iff hL.rl hκ hT).2 hC)
  exact ⟨H hκ₁ hc₁ hS hI hi hl hlR hle h2.symm, H hκ₁ hc₁ hS hI hj hl hlR hle (by rw [h3, e.map_sdiff, hL.rl])⟩

/-- **The ordinal of the codes of types.** There is one ordinal `lam` of `W`, which depends on the tree only, such that all types over `T` in `W` and their complements are `lam`-Suslin in `W`,
provided that `lam` is an image of the reals in `W`. -/
theorem EndEmb.exists_isSus_type (hL : e.IsLarger) (H : e.SusOfCode) {T κ : W} {κ₁ c₁ : W'} (hκ : IsOrd κ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hκ₁ : IsOmega1 κ₁) (hc₁ : IsUltRk κ₁ c₁) :
    ∃ lam, IsOrd lam ∧ e lam = app c₁ (gmN (tcS (e T) (e κ)) (tcL (e T) (e κ))) ∧ (IsImR lam → ∀ C, IsType T κ C → IsSus lam C ∧ IsSus lam (Rl W \ C)) := by
  have hI := hL.ad.isIndexing_std hκ₁ (isCode_tcS (e.isOrd_iff.2 hκ) (e.isTreeOn_iff.2 hT))
  obtain ⟨lam, h1⟩ := hL.ord _ (hc₁.isOrd_app hκ₁.1 hI.bd)
  have h2 : IsOrd lam := e.isOrd_iff.1 (h1 ▸ hc₁.isOrd_app hκ₁.1 hI.bd)
  exact ⟨lam, h2, h1, fun h3 C hC => EndEmb.isSus_type hL H hκ hω hT hκ₁ hc₁ h2 h3 (h1 ▸ Subset.refl _) hC⟩

end SetModel
