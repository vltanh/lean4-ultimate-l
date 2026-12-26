module

public import UltimateL.Basic.Determinacy.AxiomOfDeterminacy

/-!
# Ultrafilters under the axiom of determinacy

* `IsUltOn X U`: `U` is an ultrafilter on the set `X`.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Theorem 2.8.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Ultrafilters -/

/-- `U` is an ultrafilter on the set `X`. -/
structure IsUltOn (X U : V) : Prop where
  sub : ∀ Z, Z ∈ U → Z ⊆ X
  up : ∀ Z Z', Z ∈ U → Z ⊆ Z' → Z' ⊆ X → Z' ∈ U
  inter : ∀ Z Z', Z ∈ U → Z' ∈ U → Z ∩ Z' ∈ U
  dich : ∀ Z, Z ⊆ X → Z ∈ U ∨ X \ Z ∈ U
  ne : ∅ ∉ U

theorem isUltOn_iff {X U : V} : IsUltOn X U ↔ (∀ Z, Z ∈ U → Z ⊆ X) ∧ (∀ Z Z', Z ∈ U → Z ⊆ Z' → Z' ⊆ X → Z' ∈ U) ∧ (∀ Z Z', Z ∈ U → Z' ∈ U → Z ∩ Z' ∈ U) ∧
    (∀ Z, Z ⊆ X → Z ∈ U ∨ X \ Z ∈ U) ∧ ∅ ∉ U :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

@[defn] protected theorem DP.isUltOn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsUltOn (f c) (g c) := by
  simp only [isUltOn_iff]; prove_def

@[defnu] protected theorem UP.isUltOn {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UP fun A c => IsUltOn (f A c) (g A c) := by
  simp only [isUltOn_iff]; prove_up

namespace IsUltOn

variable {X U Z Z' : V} (h : IsUltOn X U)

include h

theorem top_mem : X ∈ U := (h.dich X (Subset.refl X)).elim id fun h1 => (h.ne (by
  rwa [show X \ X = (∅ : V) from eq_empty_iff.2 fun z hz => (mem_sdiff.1 hz).2 (mem_sdiff.1 hz).1] at h1)).elim

theorem disjoint (hZ : Z ∈ U) (hZ' : Z' ∈ U) (hd : ∀ z, z ∈ Z → z ∉ Z') : False :=
  h.ne (by have h1 := h.inter _ _ hZ hZ'; rwa [show Z ∩ Z' = ∅ from eq_empty_iff.2 fun z hz => hd z (mem_inter.1 hz).1 (mem_inter.1 hz).2] at h1)

theorem sdiff_mem_iff (hZ : Z ⊆ X) : X \ Z ∈ U ↔ Z ∉ U :=
  ⟨fun h1 h2 => h.disjoint h2 h1 fun _ hz hz' => (mem_sdiff.1 hz').2 hz, fun h1 => (h.dich Z hZ).resolve_left h1⟩

theorem nonempty (hZ : Z ∈ U) : ∃ z, z ∈ Z := nonempty_iff.1 fun h1 => h.ne (h1 ▸ hZ)

/-- If a set of the ultrafilter is covered by two sets, one of them is in the ultrafilter. -/
theorem of_cover {Y : V} (hY : Y ∈ U) (hZ : Z ⊆ X) (hZ' : Z' ⊆ X) (hc : ∀ y, y ∈ Y → y ∈ Z ∨ y ∈ Z') : Z ∈ U ∨ Z' ∈ U := by
  refine (h.dich Z hZ).imp_right fun h1 => h.up _ _ (h.inter _ _ hY h1) (fun z hz => ?_) hZ'
  obtain ⟨h2, h3⟩ := mem_inter.1 hz
  exact (hc z h2).resolve_left (mem_sdiff.1 h3).2

end IsUltOn

end SetModel
