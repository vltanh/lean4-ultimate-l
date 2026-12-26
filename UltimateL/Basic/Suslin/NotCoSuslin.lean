module

public import UltimateL.Basic.Suslin.SuslinOfCodes
public import UltimateL.Basic.Suslin.SuslinStructure
public import UltimateL.Basic.Suslin.TraceRelations
public import UltimateL.Basic.Suslin.TypeClassBound
public import UltimateL.Basic.Suslin.TypeSemiscale

/-!
# A Suslin set whose complement is not Suslin

Let `Λ = gdM W` be the largest good class of a model `W` of AD, let `δ = supNm Λ`, and let `T` be a tree on `ω × δ` whose projection `Y` is not in `Λ`.

* `AD.subset_gdM`: if the sets of a family and their complements are Suslin with lengths of the pointclass that the family generates over `Λ`, then the family is contained in `Λ`.
* `AD.QT_mem`: the relation `QT T κ`, whose uniformizations give a map of the reals onto the types over `T`, is in every pointclass that is closed under complements and contains a prewellorder of
  length `κ`.
* `IsTSq.exists_isSus`: a sequence of types that gives a semiscale on the complement of the projection shows that the complement is Suslin with a length of each pointclass that contains the types
  of the sequence and the projection.
* `EndEmb.IsLarger.not_isSuslin_compl`: if every pointclass that contains `Λ` and `Y` and is closed under complements has a prewellorder of length `δ`, then the complement of `Y` is not Suslin.
  Otherwise `Y`, together with the types of a sequence that gives a semiscale on the complement, would generate a good class.

The last theorem is for a model `W` that is a transitive class of a larger model (`EndEmb.IsLarger`). It uses the Suslin representation of a set of reals of `W` with a code in the larger model
(`EndEmb.IsLarger.susOfCodes`).

## References

* Y. N. Moschovakis, *Descriptive set theory*, Sections 4B and 7D.
* T. M. Wilson, *Contributions to descriptive inner model theory*, PhD thesis, University of California, Berkeley, 2012, Section 3.6.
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

section Compl

variable {V : Type u} [L.Structure V] [IsZF V] {Γ T κ F : V}

/-- The set `QT T κ` is in each pointclass that is closed under complements and contains a prewellorder of length `κ`. -/
theorem AD.QT_mem (h : AD V) (hΓ : IsSdPtCl Γ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hκΓ : κ ∈ supNm Γ) : QT T κ ∈ Γ := by
  have hκ : IsOrd κ := (isOrd_supNm Γ).mem hκΓ
  obtain ⟨g, hg, hR⟩ := (hasNm_iff hΓ fun h1 => notMem_empty ∅ (h1 ▸ hω _ empty_mem_omega)).2 hκΓ
  have hC : IsCdn Γ g κ := ⟨h, hΓ, hg, hR, hω⟩
  have hP := hΓ.toIsPtCl
  refine InP.sep_mem hP ?_
  unfold BdT
  refine hC.allW (hC.leC_finSeq (.refl κ)) fun k hk => hP.exN ?_
  have h2 : ∀ {v}, v ∈ Rl V → app k (app g v) ∈ FinSeq κ := fun hv => hk.1 _ (hC.app_mem hv)
  exact hP.allN (hΓ.iff (by prove_inp) (hC.mem_typ hκ (.refl κ) hT (by prove_inp) (by prove_inp) fun v hv => h2 (odd_mem (evn_mem (evn_mem hv)))))

/-- If the types of a sequence `F` with `IsTSq T κ F` and the projection of `T` belong to a pointclass that is closed under complements, then the complement of the projection is Suslin with a
length of the pointclass. -/
theorem IsTSq.exists_isSus (h : IsTSq T κ F) (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hD : DCon (power (Rl V))) (hΓ : IsSdPtCl Γ) (hY : proj T κ ∈ Γ) (hF : ∀ i, i ∈ (omega : V) → app F i ∈ Γ) :
    ∃ l, l ∈ supNm Γ ∧ IsSus l (Rl V \ proj T κ) := by
  have hD' := hD.real
  refine ((isTSq_iff hκ hT hD' h.1).1 h).exists_isSus hD'.ccRl hD hΓ fun m hm => ?_
  have hP := hΓ.toIsPtCl
  rw [app_lam (F := fun i => phT T κ (app F i)) hm]
  have h1 := h.1 m hm
  have hL : lenT (app F m) ∈ (omega : V) := by
    obtain ⟨n, hn, h2⟩ := h1; rw [h2.lenT_eq hn]; exact hn
  have h2 : InN Γ fun _ => lenT (app F m) := hP.inN_const hL
  have h3 := hF m hm
  refine InP.sep_mem hP (InP.congr (P := fun w => (evn w ∉ proj T κ ∧ odd w ∉ proj T κ) ∧ cmT (mk (lenT (app F m)) (evn w)) (mk (lenT (app F m)) (odd w)) ∈ app F m)
    (by unfold cmT; prove_inp) fun w hw => ?_)
  have h4 := evn_mem hw
  have h5 := odd_mem hw
  rw [mem_sdiff, mem_sdiff, and_iff_right h4, and_iff_right h5, and_assoc]
  refine and_congr_right fun h6 => and_congr_right fun h7 => ?_
  obtain ⟨n, hn, h1⟩ := h1
  rw [app_phT h4 h6, app_phT h5 h7, h1.lenT_eq hn]
  exact h1.rnT_subset_iff hκ hT hD' (h1.mk_mem_dmT hn (Subset.refl _) h4 h6) (h1.mk_mem_dmT hn (Subset.refl _) h5 h7)

end Compl

section Submodel

variable {W : Type u} {W' : Type v} [L.Structure W] [L.Structure W'] [IsZF W] [IsZF W'] {e : EndEmb W W'}

/-- **A Suslin set whose complement is not Suslin.** Let `δ` be the supremum of the lengths of the prewellorders in the largest good class of `W`, and let `T` be a tree on `ω × δ` whose projection
is not in this class. Suppose that every pointclass that is closed under complements and contains the largest good class and the projection has a prewellorder of length `δ`. Then the complement of
the projection is not Suslin in `W`. -/
theorem EndEmb.IsLarger.not_isSuslin_compl (he : e.IsLarger) (h : AD W) (hD : DCon (power (Rl W))) {T : W} (hT : IsTreeOn T (supNm (gdM W)))
    (hY : proj T (supNm (gdM W)) ∉ gdM W) (hL : ∀ Γ : W, IsSdPtCl Γ → gdM W ⊆ Γ → proj T (supNm (gdM W)) ∈ Γ → supNm (gdM W) ∈ supNm Γ) :
    ¬ IsSuslin (Rl W \ proj T (supNm (gdM W))) := by
  intro hs
  have hg := h.isGoodCl_gdM hD
  have hκ : IsOrd (supNm (gdM W)) := isOrd_supNm _
  have hω : omega ⊆ supNm (gdM W) := hκ.1 _ (omega_mem_supNm hg.1.toIsPtCl)
  generalize hκe : supNm (gdM W) = κ at *
  obtain ⟨Y, hYe⟩ : ∃ Y, Y = proj T κ := ⟨_, rfl⟩
  rw [← hYe] at hY hL hs
  have hYR : Y ⊆ Rl W := hYe ▸ fun x hx => mem_Rl.2 (mem_proj.1 hx).1
  have hYp : ∀ {A}, A ∈ upair Y Y → A = Y := fun hA => or_self_iff.1 (mem_upair.1 hA)
  -- the class that is generated by `Y` consists of sets that are Suslin and co-Suslin
  have h1 : gdM W ∪ upair Y Y ⊆ power (Rl W) := fun A hA => (mem_union.1 hA).elim (hg.subset_power A) fun hA => hYp hA ▸ mem_power.2 hYR
  have h2 := subset_sdCl h1
  have hΓ₀ := isSdPtCl_sdCl (gdM W ∪ upair Y Y)
  have hκ₀ := hL _ hΓ₀ (fun A hA => h2 A (mem_union.2 (.inl hA))) (h2 Y (mem_union.2 (.inr (mem_upair.2 (.inl rfl)))))
  have h3 : sdCl (gdM W ∪ upair Y Y) ⊆ scsC W := sdCl_subset (h.isSdPtCl_scsC hD) fun A hA => mem_scsC.2 ((mem_union.1 hA).elim hg.scs fun hA => by
    have h4 := hYp hA
    subst h4
    exact ⟨⟨T, κ, hκ, hT, hYe⟩, hs⟩)
  -- a sequence of types that gives a semiscale on the complement
  obtain ⟨E, hE, hEu⟩ := (mem_scsC.1 (h3 _ (h.QT_mem hΓ₀ hω hT hκ₀))).1.exists_unif
  obtain ⟨F, hF⟩ := h.exists_isTSq hD.real hκ hT (h.isImR_TyS_of_unif hκ hE hEu)
  -- the class that is generated by `Y` and the types of the sequence
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜, 𝒜 = upair Y Y ∪ repl omega (app F) := ⟨_, rfl⟩
  have h4 : ∀ {A}, A ∈ 𝒜 ↔ A = Y ∨ ∃ i, i ∈ (omega : W) ∧ A = app F i := fun {A} => by
    rw [h𝒜, mem_union, mem_upair, or_self, mem_repl]
  have h5 : 𝒜 ⊆ power (Rl W) := fun A hA => by
    rcases h4.1 hA with rfl | ⟨i, hi, rfl⟩
    · exact mem_power.2 hYR
    · obtain ⟨_, _, h6⟩ := hF.1 i hi; exact mem_power.2 h6.1
  have h6 : gdM W ∪ 𝒜 ⊆ power (Rl W) := fun A hA => (mem_union.1 hA).elim (hg.subset_power A) (h5 A)
  have h7 := subset_sdCl h6
  have hΓ := isSdPtCl_sdCl (gdM W ∪ 𝒜)
  have h8 : ∀ {A}, A ∈ 𝒜 → A ∈ sdCl (gdM W ∪ 𝒜) := fun hA => h7 _ (mem_union.2 (.inr hA))
  have hYΓ := h8 (h4.2 (.inl rfl))
  have hκΓ := hL _ hΓ (fun A hA => h7 A (mem_union.2 (.inl hA))) hYΓ
  have h9 : supNm (gdM W) ⊆ supNm (sdCl (gdM W ∪ 𝒜)) := supNm_mono fun A hA => h7 A (mem_union.2 (.inl hA))
  have hY1 : ∃ l, l ∈ supNm (sdCl (gdM W ∪ 𝒜)) ∧ IsSus l Y := ⟨κ, hκΓ, T, hT, hYe⟩
  have hY2 : ∃ l, l ∈ supNm (sdCl (gdM W ∪ 𝒜)) ∧ IsSus l (Rl W \ Y) := by
    rw [hYe] at hYΓ ⊢
    exact hF.exists_isSus hκ hT hD hΓ hYΓ fun i hi => h8 (h4.2 (.inr ⟨i, hi, rfl⟩))
  -- the relation of the classes is Suslin with a length of this class, so the types are Suslin with a length of this class
  have h10 : sdCl (gdM W ∪ upair Y Y) ⊆ susCl (sdCl (gdM W ∪ 𝒜)) := sdCl_subset (h.isSdPtCl_susCl hD hΓ) fun A hA => mem_susCl.2 ((mem_union.1 hA).elim (fun hA => by
      obtain ⟨l, hl, h11⟩ := hg.2 A hA
      obtain ⟨l', hl', h12⟩ := hg.2 _ (hg.1.compl A hA)
      exact ⟨h7 A (mem_union.2 (.inl hA)), ⟨l, h9 l hl, h11⟩, l', h9 l' hl', h12⟩) fun hA => by
    have h11 := hYp hA
    subst h11
    exact ⟨hYΓ, hY1, hY2⟩)
  obtain ⟨-, ⟨l, hl, h11⟩, -⟩ := mem_susCl.1 (h10 _ (h.clQ_tcS_mem hΓ₀ hω hT hκ₀))
  obtain ⟨G, hG, hGQ, hGu⟩ := h.exists_unif_of_isSus hΓ hl h11
  obtain ⟨ν, hν, h12⟩ := EndEmb.exists_isSus_types he he.susOfCodes h hΓ hκ hω hT hG hGQ hGu
  exact hY (h.subset_gdM hD h5 (fun A hA => (h4.1 hA).elim (fun hA => by subst hA; exact ⟨hY1, hY2⟩) fun ⟨i, hi, hA⟩ => by
    subst hA; exact ⟨⟨ν, hν, (h12 _ (hF.1 i hi)).1⟩, ν, hν, (h12 _ (hF.1 i hi)).2⟩) Y (h4.2 (.inl rfl)))

end Submodel

end SetModel
