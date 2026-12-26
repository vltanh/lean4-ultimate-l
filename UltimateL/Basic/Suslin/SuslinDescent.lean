module

public import UltimateL.Basic.Suslin.GoodTreeDefs
public import UltimateL.Basic.Suslin.LargerModel

/-!
# Trees of a larger model on small ordinals

Let `W` be a transitive class of a model `M` of ZF and AD with the same reals, and let `κ` be an infinite ordinal that is an image of the reals in `W`.

* `EndEmb.exists_eq_of_isTreeOn`: every tree of `M` on `ω × κ` belongs to `W`. The tree is a subset of a set that injects into `κ` in `W`, and the subsets of `κ` in `M` belong to `W` by the coding
  lemma (`EndEmb.exists_eq_of_subset_of_AD'`).
* `EndEmb.isSus_iff_of_AD`: a set of reals of `W` is the projection of a tree on `ω × κ` in `M` if and only if it is one in `W`.
* `EndEmb.IsLarger.isSus`: this holds for a larger model of `W` and every infinite ordinal `κ` below the `Θ` of `W`.

## References

* Y. N. Moschovakis, *Descriptive set theory*, Section 7D.
-/

@[expose] public section

namespace SetModel

universe u v

variable {W : Type u} [L.Structure W] [IsZF W] {M : Type v} [L.Structure M] [IsZF M] {e : EndEmb W M}

namespace EndEmb

/-- **The trees on `ω × κ` of a larger model of AD with the same reals** belong to the smaller model, if `κ` is an infinite ordinal and an image of the reals in the smaller model. -/
theorem exists_eq_of_isTreeOn (hR : e (Rl W) = Rl M) (hAD : AD M) {κ : W} (hκ : IsOrd κ) (hI : IsImR κ) (hω : omega ⊆ κ) {T : M} (hT : IsTreeOn T (e κ)) :
    ∃ T', IsTreeOn T' κ ∧ T = e T' := by
  obtain ⟨g, hg⟩ := (isImR_iff_exists_isNm hκ).1 hI
  have h0 : FinSeq (omega : W) ⊆ FinSeq κ := fun s hs => by
    obtain ⟨m, hm, hs⟩ := mem_FinSeq.1 hs
    exact mem_FinSeq.2 ⟨m, hm, hs.isFn.isFunc fun i hi => hω _ (hs.app_mem hi)⟩
  have h1 : prod (FinSeq omega) (FinSeq κ) ≼ᶜ κ :=
    (prod_leC ((leC_of_subset h0).trans (FinSeq_leC_ord hκ hω)) (FinSeq_leC_ord hκ hω)).trans (square_leC_ord hκ hω)
  obtain ⟨T', -, rfl⟩ := e.exists_eq_of_subset_of_AD' hR hAD (Subset.refl _) hg h1 (S := T) fun z hz => by
    obtain ⟨m, hm, s, t, hs, ht, rfl⟩ := hT.1 z hz
    rw [e.map_prod, e.map_FinSeq, e.map_FinSeq, e.map_omega]
    exact opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨m, hm, hs⟩, mem_FinSeq.2 ⟨m, hm, ht⟩⟩
  exact ⟨T', e.isTreeOn_iff.1 hT, rfl⟩

/-- **Projections of trees on `ω × κ`** are the same in a model and in a larger model of AD with the same reals, if `κ` is an infinite ordinal and an image of the reals in the smaller model. -/
theorem isSus_iff_of_AD (hR : e (Rl W) = Rl M) (hAD : AD M) {κ D : W} (hκ : IsOrd κ) (hI : IsImR κ) (hω : omega ⊆ κ) : IsSus (e κ) (e D) ↔ IsSus κ D := by
  constructor
  · rintro ⟨T, hT, h⟩
    obtain ⟨T, hT', rfl⟩ := exists_eq_of_isTreeOn hR hAD hκ hI hω hT
    exact ⟨T, hT', e.inj (h.trans (e.map_proj hR hT' hκ).symm)⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨e T, e.isTreeOn hT, e.map_proj hR hT hκ⟩

/-- **A set of reals that is the projection of a tree on `ω × κ` in a larger model** is one in the smaller model, if `κ` is an infinite ordinal below the `Θ` of the smaller model. -/
theorem IsLarger.isSus {θ κ D : W} (he : e.IsLarger) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hω : omega ⊆ κ) (h : IsSus (e κ) (e D)) : IsSus κ D :=
  (isSus_iff_of_AD he.rl he.ad (hθ.1.mem hκ) (hθ.isImR hκ fun h0 => notMem_empty ∅ (h0 ▸ hω _ empty_mem_omega)) hω).1 h

end EndEmb

end SetModel
