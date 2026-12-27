module

public import DerivedModel.Section4.Statements
public import DerivedModel.Section5.Corollary5_6
public import SetModel.SetTheory.LargeCardinals
public import SetModel.StationaryTower.MeasureTransfer
public import SetModel.UniversallyBaire.CollapseReduction
public import Woodin2019.Section4.WoodinGeneric

/-!
# Universally Baire sets of the extension by the countable tower

J. R. Steel, *The derived model theorem*, Corollary 5.6(2), in the form in which the paper uses it. The paper cites it as Corollary 4.6, its number in the
author's version.
-/

@[expose] public section

namespace UltimateL.Steel

open SetModel DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V]

/-- If there is a proper class of Woodin cardinals, then every universally Baire set of reals is in `Hom_{<l}` for every limit `l` of Woodin
cardinals. The trees for the collapse `Col(ω, <l)` are `l`-absolute complements, and `Hom_{<l}` is the class of the `l`-universally Baire sets. -/
theorem mem_homLt_of_isUB (hW : ManyWoodin V) {l : V} (hl : IsLimWoodin l) {A : V} (hA : IsUB A) : A ∈ HomLt l omega := by
  obtain ⟨T, U, α, h⟩ := hA.exists_isCompl (levyCol l)
  rw [homLt_eq_uBk hl, UBk, mem_sep]
  refine ⟨mem_power.2 hA.1, α, T, ⟨α, U, h.tree₀, h.tree₁, fun ℙ hℙ G => ?_⟩, ?_⟩
  · rw [G.chkEmb.map_omega]
    exact (h.of_levyCol hW hl.1.1 hℙ).generic G
  · exact h.proj₀.symm

omit [Countable V] in
/-- If there is a proper class of Woodin cardinals, then there are limits of Woodin cardinals above every ordinal. -/
theorem exists_isLimWoodin (hW : ManyWoodin V) {α : V} (hα : IsOrd α) : ∃ l : V, α ∈ l ∧ IsLimWoodin l := by
  let W : V → V := fun β => SetModel.lst fun δ : V => β ∈ δ ∧ IsWoodin δ
  have key : ∀ β, IsOrd β → IsOrd (W β) ∧ β ∈ W β ∧ IsWoodin (W β) := fun β hβ => by
    obtain ⟨δ, h1, h2⟩ := hW β hβ
    obtain ⟨γ, h3, h4, h5⟩ := h2.1.isLim.1.exists_least (P := fun δ : V => β ∈ δ ∧ IsWoodin δ) ⟨h1, h2⟩
    have h6 : γ = W β := lst_eq_iff.2 (.inl ⟨h3, h4, h5⟩)
    exact h6 ▸ ⟨h3, h4⟩
  obtain ⟨l, h1, h2, h3, -⟩ := exists_closed_stage isReg_omega hα (G := W) (by prove_def) fun β hβ => (key β hβ).1
  exact ⟨l, h2, h1, fun β hβ => ⟨_, h3 β hβ, (key β (h1.1.mem hβ)).2⟩⟩

/-- **Steel, Corollary 5.6(2)** (`steel:cor4.6`), as used in the proof of Tower Sealing: if `δ` is a Woodin cardinal, there is a proper class of Woodin
cardinals, and `J` is a generic filter on the countable tower `ℚ_{<δ}` with embedding `j : V → M ⊆ V[J]`, then every universally Baire set of `V[J]`
belongs to `M`.

Steel states the result for the pointclasses `Hom_{<l}`, where `l > δ` is a limit of Woodin cardinals: `Hom_{<l}` of `V[J]` is an initial segment of
`j(Hom_{<l})` (`DerivedModel.corollary5_6_2`). Every universally Baire set of `V[J]` is in `Hom_{<l}` of `V[J]` (`mem_homLt_of_isUB`), and `M` is
transitive. -/
theorem corollary5_6_2 {δ : V} (hδ : IsWoodin δ) (hW : ManyWoodin V) (hl : IsLim δ) (J : Generic (towerQ δ hl))
    {π : (J.uf (.countable hl)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hl) π) {A : J.Ext} (hA : IsUB A) : ∃ a, π a = A := by
  obtain ⟨l, hδl, hlim⟩ := exists_isLimWoodin hW hl.1
  have hP : SizeLt (towerQ δ hl).P l := ⟨δ, hδl, (leC_of_subset fun _ ha => (mem_condQ.1 ha).1).trans hδ.1.Vs_leC⟩
  have h1 := (DerivedModel.corollary5_6_2 hδ hπ hlim hδl).1 _
    (mem_homLt_of_isUB (Woodin2019.ld_manyWoodin_ext hW J) (IsLimWoodin.chkEmb hlim hP J) hA)
  obtain ⟨a, -, ha⟩ := hπ.emb.mem_map.1 (show A ∈ hπ.emb _ from h1)
  exact ⟨a, ha.symm⟩

end UltimateL.Steel
