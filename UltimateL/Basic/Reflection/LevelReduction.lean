module

public import UltimateL.Basic.Determinacy.DependentChoice
public import UltimateL.Basic.Determinacy.ScaleUniformization
public import UltimateL.Basic.Reflection.SectionTrees
public import UltimateL.Basic.Suslin.NoDivergence

/-!
# Reduction to a set that codes a scale on the complement of a good tree

Let `Q` be a model of AD with a good tree `T` on `ω × κ`, and suppose that the complement of `p[T]` is not Suslin in `Q`. Let `M` be a model of ZF and DC that contains `Q` and has the same reals, and
let `C` be a set of reals of `M` that codes a scale on the complement of `p[T]`. Suppose that `C` does not belong to `Q`, and that the least level of `L(C, ℝ)` that satisfies ZF exists and satisfies
AD (`LevelAD`). Then every set of reals of `Q` is Wadge reducible to `C`, by a code in the common reals (`exists_rd_of_levelAD`).

The level `Q₂` of `L(C, ℝ)` is a model of AD with the same reals. The set `p[T]` is defined from `C`, so it belongs to `Q₂`, and hence `T` belongs to `Q₂` (`EndEmb.exists_eq_of_isGT`). So the models
`Q` and `Q₂` do not diverge (`exists_rd_of_notMem`).

## References

* J. R. Steel, *The derived model theorem*, Section 7.
* T. M. Wilson, *Contributions to descriptive inner model theory*, PhD thesis, University of California, Berkeley, 2012.
-/

@[expose] public section

namespace SetModel

universe u

/-- The least level of `L(C, ℝ)` that satisfies ZF, as a transitive model of ZF and AD with the same reals that contains `C`. -/
theorem LevelAD.exists_model {M : Type u} [L.Structure M] [IsZF M] {C : M} (h : LevelAD C) :
    ∃ (Q : Type u) (_ : L.Structure Q) (_ : IsZF Q) (q : EndEmb Q M) (C' : Q), AD Q ∧ q (Rl Q) = Rl M ∧ q C' = C := by
  obtain ⟨γ, hγ, h1⟩ := h
  have := hγ.2.1.isZF
  have hT := isTrans_Lv (opair C (Rl M)) γ
  exact ⟨setSub (Lv (opair C (Rl M)) γ), inferInstance, inferInstance, setEmb hT, ⟨C, (hT.of_opair_mem (self_mem_Lv _ γ)).1⟩, ad_level_iff.2 h1,
    (setEmb hT).map_Rl_eq fun x hx => ⟨⟨x, Rl_subset_Lv x hx⟩, rfl⟩, rfl⟩

/-- **Reduction to a set that codes a scale.** Let `C` be a set of reals of `M` that codes a scale on the complement of the projection of a good tree `T` of `Q`, such that `C` is not in `Q`. If the
complement is not Suslin in `Q`, and the level of `L(C, ℝ)` satisfies AD, then every set of reals of `Q` has the form `rd C r`. -/
theorem exists_rd_of_levelAD {Q M : Type u} [L.Structure Q] [L.Structure M] [IsZF Q] [IsZF M] (d : EndEmb Q M) (hR : d (Rl Q) = Rl M) (hAD : AD Q) (hDC : DC M) {e : Fin 5 → ℕ} {κ T Ξ : Q}
    (hG : IsGT e κ T Ξ) (hL : Last κ T) {C : M} (hS : ScaleOn C (Rl M \ d (proj T κ))) (hlev : LevelAD C) (hn : ∀ C' : Q, d C' ≠ C) {E : Q} (hE : E ⊆ Rl Q) :
    ∃ r, r ∈ Rl M ∧ IsCts (lam (Rl M) (cf (odd r))) ∧ d E = rd C r := by
  obtain ⟨Q₂, _, _, q, C₂, h₂, hR₂, rfl⟩ := hlev.exists_model
  have h0 := empty_mem_omega (V := M)
  have hU : ∀ z, z ∈ d (proj T κ) ↔ z ∈ Rl M ∧ ¬ ScLe (q C₂) ∅ z z := fun z => by
    have h1 : z ∈ d (proj T κ) → z ∈ Rl M := fun h => by
      rw [← hR]; exact d.subset_iff.2 (fun x hx => mem_Rl.2 (mem_proj.1 hx).1) z h
    refine ⟨fun h => ⟨h1 h, fun h2 => (mem_sdiff.1 ((hS.mem_iff h0 (h1 h)).1 h2)).2 h⟩, fun ⟨h, h2⟩ => ?_⟩
    by_contra h3
    exact h2 ((hS.mem_iff h0 h).2 (mem_sdiff.2 ⟨h, h3⟩))
  have hU₂ : q (sep (Rl Q₂) fun z => ¬ ScLe C₂ ∅ z z) = d (proj T κ) := by
    rw [q.map_sep (P' := fun z => ¬ ScLe (q C₂) ∅ z z) fun z hz => ?_, hR₂]
    · exact ext fun z => by rw [hU, mem_sep]
    · unfold ScLe
      rw [← q.map_jn hz hz, ← q.map_empty, ← q.map_mk empty_mem_omega (jn_mem hz hz), q.mem_iff]
  obtain ⟨κ₂, T₂, hκ, hT⟩ := EndEmb.exists_eq_of_isGT d q hR hR₂ hAD hG hU₂
  exact exists_rd_of_notMem d q hR hR₂ hAD h₂ (hDC _) hT hκ hG.ord hG.tree hL.2 (q.subset_iff.1 (by rw [hR₂]; exact hS.sub_code)) hn hE

end SetModel
