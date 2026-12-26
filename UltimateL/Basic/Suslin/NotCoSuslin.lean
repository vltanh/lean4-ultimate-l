module

public import UltimateL.Basic.Suslin.CodesOfTypes
public import UltimateL.Basic.Suslin.GoodClasses

/-!
# A Suslin set whose complement is not Suslin

`AD.subset_gdM`: if the sets of a family and their complements are projections of trees on ordinals below the supremum of the lengths of the prewellorders in the least pointclass that contains the
family and the largest good class, then the family is contained in the largest good class.

## References

* Y. N. Moschovakis, *Descriptive set theory*, Sections 4B and 7D.
-/

@[expose] public section

namespace SetModel

universe u v

section Good

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **The largest good class contains each family of sets that are Suslin and co-Suslin with lengths of the pointclass that the family generates over the largest good class.** -/
theorem AD.subset_gdM (h : AD V) (hD : DCon (power (Rl V))) {𝒜 : V} (hA : 𝒜 ⊆ power (Rl V))
    (hs : ∀ A, A ∈ 𝒜 → (∃ l, l ∈ supNm (sdCl (gdM V ∪ 𝒜)) ∧ IsSus l A) ∧ ∃ l, l ∈ supNm (sdCl (gdM V ∪ 𝒜)) ∧ IsSus l (Rl V \ A)) : 𝒜 ⊆ gdM V := by
  have hg := h.isGoodCl_gdM hD
  have h1 : gdM V ∪ 𝒜 ⊆ power (Rl V) := fun A h1 => (mem_union.1 h1).elim (hg.subset_power A) (hA A)
  have h2 := subset_sdCl h1
  have h3 : supNm (gdM V) ⊆ supNm (sdCl (gdM V ∪ 𝒜)) := supNm_mono fun A h3 => h2 A (mem_union.2 (.inl h3))
  have h4 : IsGoodCl (sdCl (gdM V ∪ 𝒜)) := h.isGoodCl_sdCl hD fun A h4 => mem_susCl.2 ⟨h2 A h4, (mem_union.1 h4).elim (fun h5 => by
    obtain ⟨l, hl, h6⟩ := hg.2 A h5
    obtain ⟨l', hl', h7⟩ := hg.2 _ (hg.1.compl A h5)
    exact ⟨⟨l, h3 l hl, h6⟩, l', h3 l' hl', h7⟩) (hs A)⟩
  exact fun A h5 => h4.subset_gdM A (h2 A (mem_union.2 (.inr h5)))

end Good

end SetModel
