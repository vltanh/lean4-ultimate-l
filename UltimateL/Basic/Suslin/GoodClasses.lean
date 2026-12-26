module

public import UltimateL.Basic.Determinacy.CodingComplexity
public import UltimateL.Basic.Determinacy.KunenMeasures
public import UltimateL.Basic.Suslin.LargerModel
public import UltimateL.Basic.Suslin.SecondPeriodicity

/-!
# Good classes of sets of reals

A pointclass is a set of sets of reals that contains the clopen sets and is closed under continuous preimages, countable unions and intersections, and existential quantifiers over the reals
(`IsPtCl`; `IsSdPtCl` if it is also closed under complements).

* `HasNm Γ α`: the class `Γ` contains a prewellorder of the reals of length `α`. `supNm Γ`: the supremum of these lengths. If `Γ` is closed under complements, then `supNm Γ` is the set of the lengths,
  with `0` (`hasNm_iff`), and a limit ordinal above `ω` (`isLim_supNm`). It is a cardinal (`AD.isCard_supNm`), has uncountable cofinality (`supNm_cof`), and is below `Θ` if some set of reals is not in
  `Γ` (`AD.supNm_mem_theta`). A set that is the projection of a tree on an ordinal below `supNm Γ` is in `Γ` and has a uniformization in `Γ` (`AD.mem_of_isSus`, `AD.exists_unif_of_isSus`).
* `IsSemiscale.exists_isSus`: a set with a semiscale whose relations are in `Γ` is the projection of a tree on an ordinal below `supNm Γ`.
* `AD.pwR_pnm_mem`, `AD.pnm_tsc_mem`: the complexity clause of second periodicity. The relations of the semiscale of `Suslin/SecondPeriodicity` are in each class, closed under complements, that contains the
  relations of the given semiscale.
* `susCl Γ`: the sets `A ∈ Γ` such that `A` and its complement are projections of trees on ordinals below `supNm Γ`. **The closure lemma** `AD.isSdPtCl_susCl`: `susCl Γ` is a pointclass that is closed
  under complements.
* `sdCl 𝒜`: the least pointclass that contains `𝒜` and is closed under complements.
* `IsGoodCl Λ`: the class `Λ` is closed under complements, and each of its sets is the projection of a tree on an ordinal below `supNm Λ`. If `𝒜 ⊆ susCl (sdCl 𝒜)`, then `sdCl 𝒜` is good
  (`AD.isGoodCl_sdCl`). The union `gdM V` of the good classes is the largest good class (`AD.isGoodCl_gdM`). Relations in a good class have uniformizations in the class (`IsGoodCl.exists_unif`).
* The Wadge order: two pointclasses that are closed under complements are comparable (`AD.isSdPtCl_total`), and every set of such a class is below every set outside of it (`AD.wLe_of_notMem`).

## References

* Y. N. Moschovakis, *Descriptive set theory*, Sections 4B, 4E, 6C and 7D.
* P. B. Larson, *Extensions of the axiom of determinacy*, 2023.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Prewellorders in a pointclass -/

/-- The set of the reals that code a pair of elements `x`, `y` of `X` with `g(x) ⊆ g(y)`. -/
noncomputable def pwR (X g : V) : V := sep (Rl V) fun w => evn w ∈ X ∧ odd w ∈ X ∧ app g (evn w) ⊆ app g (odd w)

@[defn] protected theorem DT.pwR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => pwR (f c) (g c) := by unfold SetModel.pwR; prove_def

/-- The class `Γ` contains a prewellorder of the reals of length `α`. -/
def HasNm (Γ α : V) : Prop := ∃ g, IsNm (Rl V) g α ∧ nmR g ∈ Γ

@[defn] protected theorem DP.hasNm {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => HasNm (f c) (g c) := by unfold SetModel.HasNm; prove_def

/-- The supremum of the lengths of the prewellorders in the class `Γ`. -/
noncomputable def supNm (Γ : V) : V := sUnion (repl Γ fun R => lst fun α => ∃ g, IsNm (Rl V) g α ∧ nmR g = R)

@[defn] protected theorem DT.supNm {f : (Fin n → V) → V} (hf : DT f) : DT fun c => supNm (f c) := by unfold SetModel.supNm; prove_def

section Uniform

variable {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.pwR (hf : UT f) (hg : UT g) : UT fun A c => pwR (f A c) (g A c) := by unfold SetModel.pwR; prove_up

@[defnu] protected theorem UP.hasNm (hf : UT f) (hg : UT g) : UP fun A c => HasNm (f A c) (g A c) := by unfold SetModel.HasNm; prove_up

@[defnu] protected theorem UT.supNm (hf : UT f) : UT fun A c => supNm (f A c) := by unfold SetModel.supNm; prove_up

end Uniform

section Lengths

variable {Γ Γ' X g α β μ : V}

theorem mem_supNm : β ∈ supNm Γ ↔ ∃ α, HasNm Γ α ∧ β ∈ α := by
  rw [supNm, mem_sUnion]
  constructor
  · rintro ⟨a, ha, hβ⟩
    obtain ⟨R, hR, rfl⟩ := (mem_repl).1 ha
    rcases lst_eq_iff.1 (rfl : lst (fun α => ∃ g, IsNm (Rl V) g α ∧ nmR g = R) = _) with ⟨-, ⟨g, hg, rfl⟩, -⟩ | ⟨-, h⟩
    · exact ⟨_, ⟨g, hg, hR⟩, hβ⟩
    · exact (notMem_empty β (h ▸ hβ)).elim
  · rintro ⟨α, ⟨g, hg, hR⟩, hβ⟩
    refine ⟨_, mem_repl_of_mem hR, ?_⟩
    obtain ⟨-, ⟨g', hg', h⟩, -⟩ := lst_spec (P := fun α => ∃ g', IsNm (Rl V) g' α ∧ nmR g' = nmR g) hg.1 ⟨g, hg, rfl⟩
    rwa [(hg'.unique_of_nmR hg h).2]

theorem HasNm.isOrd (h : HasNm Γ α) : IsOrd α := let ⟨_, hg, _⟩ := h; hg.1

theorem HasNm.empty_mem (h : HasNm Γ α) : ∅ ∈ α := by
  obtain ⟨g, hg, -⟩ := h
  exact (isOrd_empty.mem_or_subset hg.1).resolve_right fun h1 => notMem_empty _ (h1 _ (hg.2.1.app_mem (cstR_mem empty_mem_omega)))

theorem HasNm.isImR (h : HasNm Γ α) : IsImR α := let ⟨_, hg, _⟩ := h; hg.isImR

theorem HasNm.mono (h : HasNm Γ α) (hΓ : Γ ⊆ Γ') : HasNm Γ' α := let ⟨g, hg, h1⟩ := h; ⟨g, hg, hΓ _ h1⟩

theorem supNm_mono (hΓ : Γ ⊆ Γ') : supNm Γ ⊆ supNm Γ' := fun _ hβ => let ⟨α, h, h1⟩ := mem_supNm.1 hβ; mem_supNm.2 ⟨α, h.mono hΓ, h1⟩

theorem isOrd_supNm (Γ : V) : IsOrd (supNm Γ) := by
  refine isOrd_sUnion fun α hα => ?_
  obtain ⟨R, -, rfl⟩ := (mem_repl).1 hα
  exact isOrd_lst _

/-- The relation between the values of a norm is given by a set in `Γ`. -/
theorem IsPtCl.nmR_mem (hΓ : IsPtCl Γ) (hg : nmR g ∈ Γ) {x y : V → V} (hx : InR Γ x) (hy : InR Γ y) : InP Γ fun v => app g (x v) ⊆ app g (y v) :=
  (hΓ.mem hg (hΓ.inR_jn hx hy)).congr fun _ hv => (jn_mem_nmR (hx.mem hv) (hy.mem hv)).symm

theorem IsPtCl.pwR_mem (hΓ : IsPtCl Γ) (hg : pwR X g ∈ Γ) {x y : V → V} (hx : InR Γ x) (hy : InR Γ y) :
    InP Γ fun v => x v ∈ X ∧ y v ∈ X ∧ app g (x v) ⊆ app g (y v) :=
  (hΓ.mem hg (hΓ.inR_jn hx hy)).congr fun _ hv => by rw [pwR, mem_sep, and_iff_right (jn_mem (hx.mem hv) (hy.mem hv)), evn_jn (hx.mem hv) (hy.mem hv), odd_jn (hx.mem hv) (hy.mem hv)]

/-- The field of a prewellorder in `Γ` is in `Γ`. -/
theorem IsPtCl.field_mem (hΓ : IsPtCl Γ) (hX : X ⊆ Rl V) (hg : pwR X g ∈ Γ) : X ∈ Γ :=
  ((hΓ.pwR_mem hg hΓ.inR_id hΓ.inR_id).congr fun _ _ => ⟨fun h => ⟨h, h, Subset.refl _⟩, fun h => h.1⟩).mem hΓ hX

/-- A prewellorder that is given by a term. -/
theorem HasNm.of_term (hΓ : IsPtCl Γ) (hα : IsOrd α) {G : V → V} (h1 : ∀ x, x ∈ Rl V → G x ∈ α) (h2 : ∀ β, β ∈ α → ∃ x, x ∈ Rl V ∧ G x = β)
    (h3 : InP Γ fun w => G (evn w) ⊆ G (odd w)) (hG : DT fun c : Fin 1 → V => G (c 0) := by prove_def) : HasNm Γ α := by
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf => hG.subst (t := fun _ => _) fun _ => hf
  have h4 : ∀ {x}, x ∈ Rl V → app (lam (Rl V) G) x = G x := fun hx => app_lam hx
  refine ⟨lam (Rl V) G, ⟨hα, (isFn_lam _).isFunc fun x hx => by rw [h4 hx]; exact h1 x hx, fun β hβ => ?_⟩, ?_⟩
  · obtain ⟨x, hx, h5⟩ := h2 β hβ
    exact ⟨x, hx, by rw [h4 hx, h5]⟩
  · exact (h3.congr fun w hw => by rw [h4 (evn_mem hw), h4 (odd_mem hw)]).sep_mem hΓ

/-- One more element at the top of a prewellorder. -/
theorem HasNm.succ (hΓ : IsPtCl Γ) (h : HasNm Γ α) : HasNm Γ (SetModel.succ α) := by
  obtain ⟨g, hg, hR⟩ := h
  have h1 : ∀ {x ξ}, ξ ∈ sep α (fun ξ => tg x = ∅ → ξ ∈ app g (odd x)) ↔ ξ ∈ α ∧ (tg x = ∅ → ξ ∈ app g (odd x)) := mem_sep
  have h2 : ∀ {x}, x ∈ Rl V → tg x = ∅ → sep α (fun ξ => tg x = ∅ → ξ ∈ app g (odd x)) = app g (odd x) := fun hx h0 => SetModel.ext fun ξ => by
    rw [h1]; exact ⟨fun h => h.2 h0, fun h => ⟨hg.1.trans h (hg.2.1.app_mem (odd_mem hx)), fun _ => h⟩⟩
  have h3 : ∀ {x}, tg x ≠ ∅ → sep α (fun ξ => tg x = ∅ → ξ ∈ app g (odd x)) = α := fun h0 => SetModel.ext fun ξ => by
    rw [h1]; exact ⟨fun h => h.1, fun h => ⟨h, fun h4 => (h0 h4).elim⟩⟩
  refine .of_term hΓ hg.1.succ (G := fun x => sep α fun ξ => tg x = ∅ → ξ ∈ app g (odd x)) (fun x hx => ?_) (fun β hβ => ?_) ?_
  · by_cases h0 : tg x = ∅
    · rw [h2 hx h0]; exact mem_succ.2 (.inl (hg.2.1.app_mem (odd_mem hx)))
    · rw [h3 h0]; exact mem_succ.2 (.inr rfl)
  · rcases mem_succ.1 hβ with hβ | rfl
    · obtain ⟨x, hx, rfl⟩ := hg.2.2 β hβ
      refine ⟨SetModel.mk ∅ x, mk_mem empty_mem_omega hx, ?_⟩
      rw [h2 (mk_mem empty_mem_omega hx) (tg_mk empty_mem_omega hx), odd_mk empty_mem_omega hx]
    · have h4 := succ_mem_omega (empty_mem_omega (V := V))
      exact ⟨cstR (SetModel.succ ∅), cstR_mem h4, h3 (by rw [tg, app_cstR empty_mem_omega]; exact succ_ne_empty _)⟩
  · have h4 : ∀ {x y : V → V}, InR Γ x → InR Γ y → InP Γ fun v => app g (x v) ⊆ app g (y v) := fun hx hy => hΓ.nmR_mem hR hx hy
    refine InP.congr (P := fun w => tg (odd w) ≠ ∅ ∨ (tg (evn w) = ∅ ∧ app g (odd (evn w)) ⊆ app g (odd (odd w)))) (by prove_inp) fun w hw => ?_
    have hx := evn_mem hw
    have hy := odd_mem hw
    by_cases hy0 : tg (odd w) = ∅
    · rw [h2 hy hy0]
      by_cases hx0 : tg (evn w) = ∅
      · rw [h2 hx hx0]; tauto
      · rw [h3 hx0]
        exact ⟨fun h => (mem_irrefl _ (h _ (hg.2.1.app_mem (odd_mem hy)))).elim, fun h => h.elim (fun h => (h hy0).elim) fun h => (hx0 h.1).elim⟩
    · rw [h3 hy0]
      exact iff_of_true (fun ξ hξ => (h1.1 hξ).1) (.inl hy0)

/-- A prewellorder of a set of reals gives a prewellorder of all reals of the same length: the other reals are put at the bottom. -/
theorem HasNm.of_isNm (hΓ : IsSdPtCl Γ) (hX : X ⊆ Rl V) (hg : IsNm X g α) (h0 : α ≠ ∅) (hR : pwR X g ∈ Γ) : HasNm Γ α := by
  obtain ⟨x₀, hx₀, hx₀'⟩ := hg.2.2 ∅ ((isOrd_empty.mem_or_subset hg.1).resolve_right fun h1 => h0 (SetModel.ext fun ξ => ⟨fun h => h1 ξ h, fun h => (notMem_empty _ h).elim⟩))
  have h1 : ∀ {x ξ}, ξ ∈ sep (app g x) (fun _ => x ∈ X) ↔ ξ ∈ app g x ∧ x ∈ X := mem_sep
  have h2 : ∀ {x}, x ∈ X → sep (app g x) (fun _ => x ∈ X) = app g x := fun hx => SetModel.ext fun ξ => by rw [h1, and_iff_left hx]
  have h3 : ∀ {x}, x ∉ X → sep (app g x) (fun _ => x ∈ X) = ∅ := fun hx => SetModel.ext fun ξ => by rw [h1]; exact ⟨fun h => (hx h.2).elim, fun h => (notMem_empty _ h).elim⟩
  refine .of_term hΓ.toIsPtCl hg.1 (G := fun x => sep (app g x) fun _ => x ∈ X) (fun x _ => ?_) (fun β hβ => ?_) ?_
  · by_cases hx : x ∈ X
    · rw [h2 hx]; exact hg.2.1.app_mem hx
    · rw [h3 hx, ← hx₀']; exact hg.2.1.app_mem hx₀
  · obtain ⟨x, hx, rfl⟩ := hg.2.2 β hβ
    exact ⟨x, hX x hx, h2 hx⟩
  · have h4 := hΓ.field_mem hX hR
    have h5 := hX _ hx₀
    have h6 : ∀ {x y : V → V}, InR Γ x → InR Γ y → InP Γ fun v => x v ∈ X ∧ y v ∈ X ∧ app g (x v) ⊆ app g (y v) := fun hx hy => hΓ.pwR_mem hR hx hy
    refine InP.congr (hΓ.or (hΓ.not (hΓ.mem h4 (hΓ.inR_evn hΓ.inR_id))) (hΓ.or (h6 (hΓ.inR_evn hΓ.inR_id) (hΓ.inR_const h5)) (h6 (hΓ.inR_evn hΓ.inR_id) (hΓ.inR_odd hΓ.inR_id)))) fun w hw => ?_
    by_cases hx : evn w ∈ X
    · rw [h2 hx, hx₀']
      by_cases hy : odd w ∈ X
      · rw [h2 hy]
        exact ⟨fun h => .inr (.inr ⟨hx, hy, h⟩), fun h => h.elim (fun h => (h hx).elim) fun h => h.elim (fun h => fun ξ hξ => (notMem_empty _ (h.2.2 ξ hξ)).elim) fun h => h.2.2⟩
      · rw [h3 hy]
        exact ⟨fun h => .inr (.inl ⟨hx, hx₀, h⟩), fun h => h.elim (fun h => (h hx).elim) fun h => h.elim (fun h => h.2.2) fun h => (hy h.2.1).elim⟩
    · rw [h3 hx]
      exact iff_of_true (fun ξ hξ => (notMem_empty _ hξ).elim) (.inl hx)

theorem HasNm.of_isNmIn (hΓ : IsSdPtCl Γ) (hg : IsNmIn Γ X g α) (h0 : α ≠ ∅) : HasNm Γ α := by
  have hX := hg.dom
  refine .of_isNm hΓ (hΓ.sub X hX) hg.nm h0 (InP.sep_mem hΓ.toIsPtCl ?_)
  have h1 : InP Γ fun w => jn (odd w) (evn w) ∉ pwL X g := by have h2 := hg.lt; prove_inp
  refine (hΓ.and (P := fun w => evn w ∈ X) (by prove_inp) (hΓ.and (P := fun w => odd w ∈ X) (by prove_inp) h1)).congr fun w hw => and_congr_right fun hx => and_congr_right fun hy => ?_
  rw [pwL, mem_sep, and_iff_right (jn_mem (odd_mem hw) (evn_mem hw)), evn_jn (odd_mem hw) (evn_mem hw), odd_jn (odd_mem hw) (evn_mem hw), and_iff_right hy, or_iff_right (not_not.2 hx),
    hg.nm.mem_iff hy hx, not_not]

theorem HasNm.exists_isNmIn (hΓ : IsSdPtCl Γ) (h : HasNm Γ α) : ∃ g, IsNmIn Γ (Rl V) g α := let ⟨g, hg, h1⟩ := h; ⟨g, hΓ.isNmIn hg h1⟩

/-- An initial part of a prewellorder. -/
theorem HasNm.trunc (hΓ : IsSdPtCl Γ) (h : HasNm Γ α) (hβ : β ∈ α) (h0 : β ≠ ∅) : HasNm Γ β := by
  obtain ⟨g, hg, hR⟩ := h
  obtain ⟨x₀, hx₀, hx₀'⟩ := hg.2.2 β hβ
  have hm : ∀ {x}, x ∈ sep (Rl V) (fun x => app g x ∈ β) ↔ x ∈ Rl V ∧ app g x ∈ β := mem_sep
  have hs : sep (Rl V) (fun x => app g x ∈ β) ⊆ Rl V := fun x hx => (hm.1 hx).1
  refine .of_isNm hΓ hs (g := rst g (sep (Rl V) fun x => app g x ∈ β)) ⟨hg.1.mem hβ, (hg.2.1.rst hs).isFn.isFunc fun x hx => ?_, fun ξ hξ => ?_⟩ h0 ?_
  · rw [hg.2.1.app_rst hs hx]; exact (hm.1 hx).2
  · obtain ⟨x, hx, h1⟩ := hg.2.2 ξ (hg.1.trans hξ hβ)
    have h2 := hm.2 ⟨hx, h1 ▸ hξ⟩
    exact ⟨x, h2, by rw [hg.2.1.app_rst hs h2, h1]⟩
  · have h4 : ∀ {x y : V → V}, InR Γ x → InR Γ y → InP Γ fun v => app g (x v) ⊆ app g (y v) := fun hx hy => hΓ.nmR_mem hR hx hy
    refine InP.sep_mem hΓ.toIsPtCl (InP.congr (P := fun w => ¬ app g x₀ ⊆ app g (evn w) ∧ ¬ app g x₀ ⊆ app g (odd w) ∧ app g (evn w) ⊆ app g (odd w)) (by prove_inp) fun w hw => ?_)
    have hx := evn_mem hw
    have hy := odd_mem hw
    have h5 : ∀ {x}, x ∈ Rl V → (x ∈ sep (Rl V) (fun x => app g x ∈ β) ↔ ¬ app g x₀ ⊆ app g x) := fun hx => by rw [hm, and_iff_right hx, ← hx₀', hg.mem_iff hx hx₀]
    by_cases h6 : evn w ∈ sep (Rl V) (fun x => app g x ∈ β) ∧ odd w ∈ sep (Rl V) (fun x => app g x ∈ β)
    · rw [hg.2.1.app_rst hs h6.1, hg.2.1.app_rst hs h6.2, h5 hx, h5 hy]
    · rw [h5 hx, h5 hy] at h6 ⊢
      exact ⟨fun h => (h6 ⟨h.1, h.2.1⟩).elim, fun h => (h6 ⟨h.1, h.2.1⟩).elim⟩

theorem hasNm_omega (hΓ : IsPtCl Γ) : HasNm Γ omega :=
  .of_term hΓ isOrd_omega (G := tg) (fun _ hx => tg_mem hx) (fun k hk => ⟨cstR k, cstR_mem hk, app_cstR empty_mem_omega⟩) (by prove_inp)

theorem HasNm.mem_supNm (hΓ : IsPtCl Γ) (h : HasNm Γ α) : α ∈ supNm Γ := SetModel.mem_supNm.2 ⟨_, h.succ hΓ, mem_succ.2 (.inr rfl)⟩

theorem omega_mem_supNm (hΓ : IsPtCl Γ) : omega ∈ supNm Γ := (hasNm_omega hΓ).mem_supNm hΓ

/-- **The ordinals below the supremum are the lengths of the prewellorders** in a class that is closed under complements. -/
theorem hasNm_iff (hΓ : IsSdPtCl Γ) (h0 : α ≠ ∅) : HasNm Γ α ↔ α ∈ supNm Γ :=
  ⟨fun h => h.mem_supNm hΓ.toIsPtCl, fun h => let ⟨_, h1, h2⟩ := SetModel.mem_supNm.1 h; h1.trunc hΓ h2 h0⟩

/-- No prewellorder in the class has the length `supNm Γ`. -/
theorem not_hasNm_supNm (hΓ : IsPtCl Γ) : ¬ HasNm Γ (supNm Γ) := fun h => mem_irrefl _ (h.mem_supNm hΓ)

theorem isLim_supNm (hΓ : IsSdPtCl Γ) : IsLim (supNm Γ) := by
  have h1 := omega_mem_supNm hΓ.toIsPtCl
  refine ⟨isOrd_supNm Γ, ⟨_, h1⟩, fun β hβ => ?_⟩
  by_cases h0 : β = ∅
  · rw [h0]; exact (isOrd_supNm Γ).trans (succ_mem_omega empty_mem_omega) h1
  · exact (((hasNm_iff hΓ h0).2 hβ).succ hΓ.toIsPtCl).mem_supNm hΓ.toIsPtCl

/-- The elements of `supNm Γ` are contained in infinite elements that have codes. -/
theorem exists_hasNm_above (hΓ : IsSdPtCl Γ) (hα : α ∈ supNm Γ) : ∃ l, HasNm Γ l ∧ l ∈ supNm Γ ∧ omega ⊆ l ∧ α ⊆ l := by
  have h1 := (isOrd_supNm Γ).union_mem hα (omega_mem_supNm hΓ.toIsPtCl)
  have h2 : (omega : V) ⊆ α ∪ omega := fun z hz => mem_union.2 (.inr hz)
  exact ⟨_, (hasNm_iff hΓ fun h => notMem_empty _ (h ▸ h2 _ empty_mem_omega)).2 h1, h1, h2, fun z hz => mem_union.2 (.inl hz)⟩

/-- A countable union of properties. -/
theorem IsPtCl.exω (hΓ : IsPtCl Γ) {P : V → V → Prop} (h : ∀ k, k ∈ (omega : V) → InP Γ (P k)) (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    InP Γ fun v => ∃ k, k ∈ (omega : V) ∧ P k v := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hP hf hg
  have h1 : ∀ k, k ∈ (omega : V) → app (lam omega fun k => sep (Rl V) (P k)) k = sep (Rl V) (P k) := fun k hk => app_lam hk
  refine ⟨_, hΓ.union (lam omega fun k => sep (Rl V) (P k)) fun k hk => by rw [h1 k hk]; exact (h k hk).sep_mem hΓ (by prove_def), fun v hv => ?_⟩
  rw [mem_bigU]
  refine exists_congr fun k => and_congr_right fun hk => ?_
  rw [h1 k hk, mem_sep (by prove_def), and_iff_right hv]

/-- **The supremum of the lengths has uncountable cofinality**, under dependent choice for sets of reals. A sequence of prewellorders is added up. -/
theorem supNm_cof (hD : DCon (power (Rl V))) (hΓ : IsPtCl Γ) {h : V} (hh : ∀ k, k ∈ (omega : V) → app h k ∈ supNm Γ) :
    ∃ β, β ∈ supNm Γ ∧ ∀ k, k ∈ (omega : V) → app h k ∈ β := by
  obtain ⟨A, -, hA⟩ := hD.prod_omega.exists_omega (P := fun k A => A ∈ Γ ∧ ∃ g α, IsNm (Rl V) g α ∧ nmR g = A ∧ app h k ∈ α) fun k hk => by
    obtain ⟨α, ⟨g, hg, h1⟩, h2⟩ := mem_supNm.1 (hh k hk)
    exact ⟨_, mem_power.2 (nmR_subset g), h1, g, α, hg, rfl, h2⟩
  let R : V → V → Prop := fun x y => tg x ∈ tg y ∨ (tg x = tg y ∧ jn (odd x) (odd y) ∈ app A (tg x))
  have hR : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) := fun hf hg => by prove_def
  have htg : ∀ {x}, x ∈ Rl V → IsOrd (tg x) := fun hx => isOrd_of_mem_omega (tg_mem hx)
  have ht : ∀ x y, x ∈ Rl V → y ∈ Rl V → R x y ∨ R y x := fun x y hx hy => by
    rcases (htg hx).trichotomy (htg hy) with h1 | h1 | h1
    · exact .inl (.inl h1)
    · obtain ⟨-, g, α, hg, h3, -⟩ := hA _ (tg_mem hx)
      have h4 := odd_mem hx
      have h5 := odd_mem hy
      rcases (hg.isOrd_app h4).trichotomy (hg.isOrd_app h5) with h2 | h2 | h2
      · exact .inl (.inr ⟨h1, by rw [← h3, jn_mem_nmR h4 h5]; exact (hg.isOrd_app h5).1 _ h2⟩)
      · exact .inl (.inr ⟨h1, by rw [← h3, jn_mem_nmR h4 h5, h2]; exact Subset.refl _⟩)
      · exact .inr (.inr ⟨h1.symm, by rw [← h1, ← h3, jn_mem_nmR h5 h4]; exact (hg.isOrd_app h4).1 _ h2⟩)
    · exact .inr (.inl h1)
  have htr : ∀ x y z, x ∈ Rl V → y ∈ Rl V → z ∈ Rl V → R x y → R y z → R x z := fun x y z hx hy hz h1 h2 => by
    rcases h1 with h1 | ⟨h1, h3⟩ <;> rcases h2 with h2 | ⟨h2, h4⟩
    · exact .inl ((htg hz).trans h1 h2)
    · exact .inl (h2 ▸ h1)
    · exact .inl (h1 ▸ h2)
    · obtain ⟨-, g, α, hg, h5, -⟩ := hA _ (tg_mem hx)
      rw [← h1, ← h5, jn_mem_nmR (odd_mem hy) (odd_mem hz)] at h4
      rw [← h5, jn_mem_nmR (odd_mem hx) (odd_mem hy)] at h3
      exact .inr ⟨h1.trans h2, by rw [← h5, jn_mem_nmR (odd_mem hx) (odd_mem hz)]; exact Subset.trans h3 h4⟩
  have hwf : ∀ B, B ⊆ Rl V → (∃ x, x ∈ B) → ∃ x, x ∈ B ∧ ∀ y, y ∈ B → R x y := fun B hB h0 => by
    obtain ⟨x₀, hx₀⟩ := h0
    obtain ⟨k, -, ⟨x₁, hx₁, rfl⟩, h1⟩ := (htg (hB _ hx₀)).exists_least (P := fun k => ∃ x, x ∈ B ∧ tg x = k) ⟨x₀, hx₀, rfl⟩
    obtain ⟨-, g, α, hg, h3, -⟩ := hA _ (tg_mem (hB _ hx₁))
    obtain ⟨ξ, -, ⟨x, hx, hxk, rfl⟩, h2⟩ := (hg.isOrd_app (odd_mem (hB _ hx₁))).exists_least (P := fun ξ => ∃ x, x ∈ B ∧ tg x = tg x₁ ∧ app g (odd x) = ξ) ⟨x₁, hx₁, rfl, rfl⟩
    refine ⟨x, hx, fun y hy => ?_⟩
    have hx' := hB _ hx
    have hy' := hB _ hy
    rcases (htg hx').trichotomy (htg hy') with h4 | h4 | h4
    · exact .inl h4
    · refine .inr ⟨h4, ?_⟩
      rw [hxk, ← h3, jn_mem_nmR (odd_mem hx') (odd_mem hy')]
      exact ((hg.isOrd_app (odd_mem hy')).not_mem_iff (hg.isOrd_app (odd_mem hx'))).1 fun h5 => h2 _ h5 ⟨y, hy, by rw [← h4, hxk], rfl⟩
    · exact (h1 _ (hxk ▸ h4) ⟨y, hy, rfl⟩).elim
  obtain ⟨G, γ, hG, h1⟩ := exists_norm ht htr hwf (hR (by prove_def) (by prove_def))
  have h2 : HasNm Γ γ := ⟨G, hG, (InP.congr (P := fun w => R (evn w) (odd w)) (by
    have h2 : InP Γ fun w => ∃ k, k ∈ (omega : V) ∧ tg (evn w) = k ∧ jn (odd (evn w)) (odd (odd w)) ∈ app A k := hΓ.exω fun k hk => by
      have h3 := (hA k hk).1
      prove_inp
    exact (hΓ.or (by prove_inp) (hΓ.and (P := fun w => tg (evn w) = tg (odd w)) (by prove_inp) h2)).congr fun w hw =>
      or_congr_right (and_congr_right fun _ => ⟨fun h => ⟨_, tg_mem (evn_mem hw), rfl, h⟩, fun ⟨_, _, h3, h4⟩ => h3 ▸ h4⟩))
    fun w hw => (h1 _ _ (evn_mem hw) (odd_mem hw)).symm).sep_mem hΓ⟩
  refine ⟨γ, h2.mem_supNm hΓ, fun k hk => ?_⟩
  obtain ⟨-, g, α, hg, h3, h4⟩ := hA k hk
  have hF : ∀ ξ, ξ ∈ α → ∀ x, x ∈ Rl V → app g x = ξ → ξ ⊆ app G (SetModel.mk k x) := fun ξ hξ => by
    refine IsOrd.induction (P := fun ξ => ξ ∈ α → ∀ x, x ∈ Rl V → app g x = ξ → ξ ⊆ app G (SetModel.mk k x)) (fun ξ _ ih hξ x hx hxξ η hη => ?_) (hg.1.mem hξ) (by prove_def) hξ
    obtain ⟨y, hy, hyη⟩ := hg.2.2 η (hg.1.trans hη hξ)
    have h5 := ih η hη (hg.1.trans hη hξ) y hy hyη
    have hx' := mk_mem hk hx
    have hy' := mk_mem hk hy
    refine (hg.1.mem (hg.1.trans hη hξ)).mem_of_subset_of_mem (hG.isOrd_app hx') h5 ((hG.mem_iff hy' hx').2 fun h6 => ?_)
    have h7 := (h1 _ _ hx' hy').2 h6
    simp only [R] at h7
    rw [tg_mk hk hx, tg_mk hk hy, odd_mk hk hx, odd_mk hk hy] at h7
    rcases h7 with h7 | ⟨-, h7⟩
    · exact mem_irrefl _ h7
    · rw [← h3, jn_mem_nmR hx hy, hxξ, hyη] at h7
      exact mem_irrefl _ (h7 _ hη)
  obtain ⟨x, hx, hxk⟩ := hg.2.2 _ h4
  exact (hg.1.mem h4).mem_of_subset_of_mem hG.1 (hF _ h4 x hx hxk) (hG.2.1.app_mem (mk_mem hk hx))

end Lengths

/-! ### Trees on the lengths of prewellorders -/

/-- The sets that are given by a tree `T` on the length `l` of a prewellorder in `Γ`, or by a relation on `l`, are in `Γ`: the projection of `T`, the relations of its semiscale, the uniformizing set
`unfT T l`, and the relation between reals that comes from a subset of `l × l`. The theorems that use this property of the classes under AD have it as the hypothesis `hC`. -/
def TreeCl (Γ : V) : Prop := ∀ g l, IsNm (Rl V) g l → nmR g ∈ Γ → omega ⊆ l →
  (∀ T, IsTreeOn T l → proj T l ∈ Γ ∧ (∀ m, m ∈ (omega : V) → pwR (proj T l) (app (tsc T l) m) ∈ Γ) ∧ unfT T l ∈ Γ) ∧
    ∀ S, S ⊆ prod l l → sep (Rl V) (fun w => opair (app g (evn w)) (app g (odd w)) ∈ S) ∈ Γ

section Trees

variable {Γ A E T Q φ ψ l l' m : V}

/-- **The supremum of the lengths is a cardinal.** -/
theorem AD.isCard_supNm (h : AD V) (hC : AD V → ∀ Γ : V, IsSdPtCl Γ → TreeCl Γ) (hΓ : IsSdPtCl Γ) : IsCard (supNm Γ) := by
  refine ⟨isOrd_supNm Γ, fun μ hμ hi => ?_⟩
  obtain ⟨l, ⟨g, hg, hR⟩, -, hω, hμl⟩ := exists_hasNm_above hΓ hμ
  obtain ⟨i, hi⟩ := hi.trans (leC_of_subset hμl)
  have hm : ∀ a ξ, ξ ∈ sep (supNm Γ) (fun ξ => app i ξ = a) ↔ ξ ∈ supNm Γ ∧ app i ξ = a := fun a ξ => mem_sep
  have h1 : ∀ {ξ}, ξ ∈ supNm Γ → sUnion (sep (supNm Γ) fun η => app i η = app i ξ) = ξ := fun {ξ} hξ => SetModel.ext fun z => mem_sUnion.trans
    ⟨fun ⟨η, hη, hz⟩ => by rwa [hi.2 η ξ ((hm _ _).1 hη).1 hξ ((hm _ _).1 hη).2] at hz, fun hz => ⟨ξ, (hm _ _).2 ⟨hξ, rfl⟩, hz⟩⟩
  have h0 : ∅ ∈ supNm Γ := (isOrd_supNm Γ).trans (empty_mem_omega) (omega_mem_supNm hΓ.toIsPtCl)
  have h2 : ∀ a, sUnion (sep (supNm Γ) fun η => app i η = a) ∈ supNm Γ := fun a => by
    by_cases h3 : ∃ ξ, ξ ∈ supNm Γ ∧ app i ξ = a
    · obtain ⟨ξ, hξ, rfl⟩ := h3
      rwa [h1 hξ]
    · rwa [show sUnion (sep (supNm Γ) fun η => app i η = a) = ∅ from SetModel.ext fun z => mem_sUnion.trans
        ⟨fun ⟨η, hη, _⟩ => (h3 ⟨η, (hm _ _).1 hη⟩).elim, fun hz => (notMem_empty _ hz).elim⟩]
  refine not_hasNm_supNm hΓ.toIsPtCl (.of_term hΓ.toIsPtCl (isOrd_supNm Γ) (G := fun x => sUnion (sep (supNm Γ) fun η => app i η = app g x)) (fun x _ => h2 _) (fun β hβ => ?_) ?_)
  · obtain ⟨x, hx, h3⟩ := hg.2.2 _ (hi.1.app_mem hβ)
    exact ⟨x, hx, by rw [h3, h1 hβ]⟩
  · have h3 := (hC h Γ hΓ g l hg hR hω).2 (sep (prod l l) fun p => sUnion (sep (supNm Γ) fun η => app i η = pfst p) ⊆ sUnion (sep (supNm Γ) fun η => app i η = psnd p)) fun p hp => ((mem_sep).1 hp).1
    refine (inP_sep h3).congr fun w hw => ?_
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair, and_iff_right ⟨hg.2.1.app_mem (evn_mem hw), hg.2.1.app_mem (odd_mem hw)⟩]

/-- **A set of reals that is the projection of a tree on an ordinal below the supremum of the lengths is in the class.** -/
theorem AD.mem_of_isSus (h : AD V) (hC : AD V → ∀ Γ : V, IsSdPtCl Γ → TreeCl Γ) (hΓ : IsSdPtCl Γ) (hl : l ∈ supNm Γ) (hA : IsSus l A) : A ∈ Γ := by
  obtain ⟨l', ⟨g, hg, hR⟩, -, hω, hll⟩ := exists_hasNm_above hΓ hl
  obtain ⟨T, hT, rfl⟩ := hA.mono (leC_of_subset hll)
  exact ((hC h Γ hΓ g l' hg hR hω).1 T hT).1

/-- **Uniformization inside the class**, for a relation that is the projection of a tree on an ordinal below the supremum of the lengths. -/
theorem AD.exists_unif_of_isSus (h : AD V) (hC : AD V → ∀ Γ : V, IsSdPtCl Γ → TreeCl Γ) (hΓ : IsSdPtCl Γ) (hl : l ∈ supNm Γ) (hE : IsSus l E) :
    ∃ F, F ∈ Γ ∧ F ⊆ E ∧ ∀ y, y ∈ Rl V → (∃ z, z ∈ Rl V ∧ jn y z ∈ E) → ∃! z, z ∈ Rl V ∧ jn y z ∈ F := by
  obtain ⟨l', ⟨g, hg, hR⟩, -, hω, hll⟩ := exists_hasNm_above hΓ hl
  obtain ⟨T, hT, rfl⟩ := hE.mono (leC_of_subset hll)
  exact ⟨_, ((hC h Γ hΓ g l' hg hR hω).1 T hT).2.2, unfT_unif hT hg.1⟩

/-- A sequence of sets that are projections of trees on an image of the reals has a sequence of trees. -/
theorem AD.exists_trees (h : AD V) (hl : IsOrd l) (hω : omega ⊆ l) (hI : IsImR l) {F : V} (hF : ∀ i, i ∈ (omega : V) → IsSus l (app F i)) :
    ∃ 𝒯 : V, ∀ i, i ∈ (omega : V) → IsTreeOn (app 𝒯 i) l ∧ app F i = proj (app 𝒯 i) l := by
  have h1 : prod (FinSeq omega) (FinSeq l) ≼ᶜ l :=
    (prod_leC ((FinSeq_leC_ord isOrd_omega (Subset.refl _)).trans (leC_of_subset hω)) (FinSeq_leC_ord hl hω)).trans (square_leC_ord hl hω)
  obtain ⟨g, hg, hs⟩ := (h.isImR_power hl hI).power_of_leC h1
  obtain ⟨f, hf, h2⟩ := h.exists_seq (P := fun i x => IsTreeOn (app g x) l ∧ app F i = proj (app g x) l) fun i hi => by
    obtain ⟨T, hT, h2⟩ := hF i hi
    obtain ⟨x, hx, rfl⟩ := hs T (mem_power.2 fun z hz => by
      obtain ⟨k, hk, s, t, hs, ht, rfl⟩ := hT.1 z hz
      exact opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨k, hk, hs⟩, mem_FinSeq.2 ⟨k, hk, ht⟩⟩)
    exact ⟨x, hx, hT, h2⟩
  exact ⟨lam omega fun i => app g (app f i), fun i hi => by rw [app_lam hi]; exact h2 i hi⟩

/-! ### Semiscales with relations in a pointclass -/

/-- The semiscale that consists of the norms of the prewellorders of the functions of a semiscale. -/
noncomputable def clS (ψ A : V) : V := lam omega fun m => lam A fun x => lst fun ξ => ∃ g α, IsNm A g α ∧
  (∀ y z, y ∈ A → z ∈ A → (app (app ψ m) y ⊆ app (app ψ m) z ↔ app g y ⊆ app g z)) ∧ ξ = app g x

@[defn] protected theorem DT.clS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => clS (f c) (g c) := by unfold SetModel.clS; prove_def

theorem IsSemiscale.exists_isNm_clS (hψ : IsSemiscale ψ A) (hm : m ∈ (omega : V)) :
    ∃ α, IsNm A (app (clS ψ A) m) α ∧ ∀ x y, x ∈ A → y ∈ A → (app (app ψ m) x ⊆ app (app ψ m) y ↔ app (app (clS ψ A) m) x ⊆ app (app (clS ψ A) m) y) := by
  obtain ⟨g, α, hg, h1⟩ := exists_norm (X := A) (R := fun x y => app (app ψ m) x ⊆ app (app ψ m) y)
    (fun x y hx hy => ((hψ.isOrd m x hm hx).mem_or_subset (hψ.isOrd m y hm hy)).imp (fun h => (hψ.isOrd m y hm hy).1 _ h) id) (fun _ _ _ _ _ _ h1 h2 => Subset.trans h1 h2)
    fun B hB ⟨x₀, hx₀⟩ => by
      obtain ⟨-, -, ⟨x, hx, rfl⟩, h1⟩ := (hψ.isOrd m x₀ hm (hB _ hx₀)).exists_least (P := fun ξ => ∃ x, x ∈ B ∧ app (app ψ m) x = ξ) ⟨x₀, hx₀, rfl⟩
      exact ⟨x, hx, fun y hy => ((hψ.isOrd m y hm (hB _ hy)).not_mem_iff (hψ.isOrd m x hm (hB _ hx))).1 fun h2 => h1 _ h2 ⟨y, hy, rfl⟩⟩
  suffices h2 : app (clS ψ A) m = g by rw [h2]; exact ⟨α, hg, h1⟩
  rw [clS, app_lam hm]
  refine (isFn_lam _).ext hg.2.1.isFn fun x hx => ?_
  rw [app_lam hx]
  obtain ⟨-, ⟨g', α', hg', h2, h3⟩, -⟩ := lst_spec (P := fun ξ => ∃ g α, IsNm A g α ∧ (∀ y z, y ∈ A → z ∈ A → (app (app ψ m) y ⊆ app (app ψ m) z ↔ app g y ⊆ app g z)) ∧ ξ = app g x)
    (hg.isOrd_app hx) ⟨g, α, hg, h1, rfl⟩
  rw [h3, (hg'.unique hg fun y z hy hz => (h2 y z hy hz).symm.trans (h1 y z hy hz)).1]

theorem IsSemiscale.clS (hψ : IsSemiscale ψ A) : IsSemiscale (SetModel.clS ψ A) A where
  sub := hψ.sub
  isFn m hm := let ⟨_, h1, _⟩ := hψ.exists_isNm_clS hm; h1.2.1.isFn
  isOrd m x hm hx := let ⟨_, h1, _⟩ := hψ.exists_isNm_clS hm; h1.isOrd_app hx
  lim s x hs hx hsx hc := hψ.lim s x hs hx hsx fun m hm => by
    obtain ⟨α, -, h1⟩ := hψ.exists_isNm_clS hm
    obtain ⟨N, hN, h2⟩ := hc m hm
    refine ⟨N, hN, fun i hi hNi => ?_⟩
    have h3 := hs.app_mem hi
    have h4 := hs.app_mem hN
    have h5 := h2 i hi hNi
    exact SetModel.ext fun z => ⟨fun hz => (h1 _ _ h3 h4).2 (h5 ▸ Subset.refl _) z hz, fun hz => (h1 _ _ h4 h3).2 (h5 ▸ Subset.refl _) z hz⟩

/-- **A set with a semiscale whose relations are in `Γ` is the projection of a tree on an ordinal below the supremum of the lengths.** -/
theorem IsSemiscale.exists_isSus (hψ : IsSemiscale ψ A) (hc : CCRl V) (hD : DCon (power (Rl V))) (hΓ : IsSdPtCl Γ)
    (hR : ∀ m, m ∈ (omega : V) → pwR A (app ψ m) ∈ Γ) : ∃ l, l ∈ supNm Γ ∧ IsSus l A := by
  have h1 : ∀ m, m ∈ (omega : V) → app (lam omega fun m => ran (app (SetModel.clS ψ A) m)) m = ran (app (SetModel.clS ψ A) m) := fun m hm => app_lam hm
  have h2 : ∀ {m x}, m ∈ (omega : V) → x ∈ A → app (app (SetModel.clS ψ A) m) x ∈ ran (app (SetModel.clS ψ A) m) := fun hm hx =>
    let ⟨_, h3, _⟩ := hψ.exists_isNm_clS hm; mem_ran.2 ⟨_, h3.2.1.opair_app_mem hx⟩
  obtain ⟨β, hβ, h3⟩ := supNm_cof hD hΓ.toIsPtCl (h := lam omega fun m => ran (app (SetModel.clS ψ A) m)) fun m hm => by
    obtain ⟨α, hα, h3⟩ := hψ.exists_isNm_clS hm
    have h4 : ran (app (SetModel.clS ψ A) m) = α := SetModel.ext fun ξ => by
      rw [mem_ran]
      constructor
      · rintro ⟨x, hx⟩; exact (opair_mem_prod.1 (hα.2.1.1 _ hx)).2
      · intro hξ; obtain ⟨x, hx, rfl⟩ := hα.2.2 ξ hξ; exact ⟨x, hα.2.1.opair_app_mem hx⟩
    rw [h1 m hm, h4]
    by_cases h0 : α = ∅
    · rw [h0]; exact (isOrd_supNm Γ).trans empty_mem_omega (omega_mem_supNm hΓ.toIsPtCl)
    · refine (HasNm.of_isNm hΓ hψ.sub hα h0 ?_).mem_supNm hΓ.toIsPtCl
      rw [show pwR A (app (SetModel.clS ψ A) m) = pwR A (app ψ m) from SetModel.ext fun w => by
        rw [pwR, pwR, mem_sep, mem_sep]
        exact and_congr_right fun _ => and_congr_right fun hx => and_congr_right fun hy => (h3 _ _ hx hy).symm]
      exact hR m hm
  exact ⟨β, hβ, _, isTreeOn_smT _ _ _, hψ.clS.eq_proj hc fun m x hm hx => ((isOrd_supNm Γ).mem hβ).trans (h2 hm hx) (h1 m hm ▸ h3 m hm)⟩

end Trees

/-! ### The complexity of the norms of second periodicity -/

section Complexity

variable {Γ Q T φ l m : V} {x y : V → V}

theorem IsPtCl.inR_lip (hΓ : IsPtCl Γ) (hx : InR Γ x) (hy : InR Γ y) : InR Γ fun v => lip (sgc V) (x v) (y v) := by
  refine hΓ.inT_map₂ (F := lip (sgc V)) (c₁ := fun b => b) (c₂ := fun b => b) (hΓ.inR_of_app (fun _ hv => isSegC_sgc.lip_mem (evn_mem hv) (odd_mem hv)) ?_) hx hy
  refine InT.congr (x := fun w => app (evn (evn w)) (encn (odd (evn w)) (succ (tg (odd w))))) (by prove_inp) fun w hw => ?_
  have hk := tg_mem (odd_mem hw)
  rw [app_lip hk, app_sgc (odd_mem (evn_mem hw)) hk]

/-- To put a fixed finite sequence in front of a real is continuous. -/
theorem ctT_ctn (hm : m ∈ (omega : V)) : CtT (ctn m) := by
  refine ⟨_, isCts_of_digits (F := ctn m) (fun x hx => ctn_mem hm hx) fun x hx j hj => ?_, fun v hv => app_lam hv⟩
  obtain ⟨a, k, ha, hk, rfl⟩ := exists_encn hm
  rcases adn_cases hk hj with h | ⟨i, hi, rfl⟩
  · refine ⟨∅, empty_mem_omega, fun y hy _ => ?_⟩
    have h1 := mem_omega_subset hk
    obtain ⟨h2, h3, -⟩ := ctn_spec ha hk hx
    obtain ⟨h4, h5, -⟩ := ctn_spec ha hk hy
    rw [← (mem_Rl.1 h4).app_rst h1 h, h5, ← h3, (mem_Rl.1 h2).app_rst h1 h]
  · refine ⟨SetModel.succ i, succ_mem_omega hi, fun y hy h => ?_⟩
    rw [(ctn_spec ha hk hx).2.2 i hi, (ctn_spec ha hk hy).2.2 i hi, app_eq_of_rst hx hy hi h]

theorem IsPtCl.inR_ctn (hΓ : IsPtCl Γ) (hm : m ∈ (omega : V)) (hx : InR Γ x) : InR Γ fun v => ctn m (x v) := hΓ.inT_comp (hΓ.inR_ct (ctT_ctn hm)) hx

/-- **The relations of the semiscale of second periodicity are in the class** if the relations of the given semiscale are. -/
theorem AD.pwR_pnm_mem (h : AD V) (hd : DCon (Rl V)) (hΓ : IsSdPtCl Γ) (hφ : IsSemiscale φ Q) (hm : m ∈ (omega : V)) (hR : pwR Q (app φ m) ∈ Γ) :
    pwR (allR Q) (app (pnm φ Q) m) ∈ Γ := by
  have hQ := hΓ.field_mem hφ.sub hR
  have h1 : allR Q ∈ Γ := InP.sep_mem hΓ.toIsPtCl (P := fun x => ∀ a, a ∈ Rl V → jn x a ∈ Q) (by prove_inp)
  have h2 : InP Γ fun w => ∃ d, d ∈ Rl V ∧ ∀ α, α ∈ Rl V → jn (evn w) (ctn m α) ∈ Q ∧ jn (odd w) (ctn m (lip (sgc V) d α)) ∈ Q ∧
      app (app φ m) (jn (evn w) (ctn m α)) ⊆ app (app φ m) (jn (odd w) (ctn m (lip (sgc V) d α))) := by
    have hc : ∀ {x : V → V}, InR Γ x → InR Γ fun v => ctn m (x v) := fun hx => hΓ.inR_ctn hm hx
    have hl : ∀ {x y : V → V}, InR Γ x → InR Γ y → InR Γ fun v => lip (sgc V) (x v) (y v) := fun hx hy => hΓ.inR_lip hx hy
    refine hΓ.ex' (hΓ.all' (hΓ.pwR_mem hR (hΓ.inR_jn (by prove_inp) (hc (by prove_inp))) (hΓ.inR_jn (by prove_inp) (hc (hl (by prove_inp) (by prove_inp))))))
  refine ((hΓ.and (P := fun w => evn w ∈ allR Q) (by prove_inp) (hΓ.and (P := fun w => odd w ∈ allR Q) (by prove_inp) h2)).congr fun w hw => ?_).sep_mem hΓ.toIsPtCl
  refine and_congr_right fun hx => and_congr_right fun hy => ?_
  rw [h.pnm_subset_iff hd hφ hm hx hy]
  refine exists_congr fun d => and_congr_right fun hd => forall₂_congr fun α hα => ?_
  exact ⟨fun h3 => ⟨(mem_allR.1 hx).2 _ (ctn_mem hm hα), (mem_allR.1 hy).2 _ (ctn_mem hm (isSegC_sgc.lip_mem hd hα)), h3⟩, fun h3 => h3.2.2⟩

/-- The members of a sequence of sets in `Γ`, with their numbers. -/
theorem IsPtCl.sep_tg_mem (hΓ : IsPtCl Γ) {F : V → V} (hF : ∀ m, m ∈ (omega : V) → F m ∈ Γ) (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    sep (Rl V) (fun v => odd v ∈ F (tg v)) ∈ Γ := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  have h1 : InP Γ fun v => ∃ k, k ∈ (omega : V) ∧ tg v = k ∧ odd v ∈ F k := hΓ.exω fun k hk => by
    have h3 := hF k hk
    prove_inp
  exact (h1.congr fun v hv => ⟨fun h => ⟨_, tg_mem hv, rfl, h⟩, fun ⟨_, _, h3, h4⟩ => h3 ▸ h4⟩).sep_mem hΓ

/-- **The complexity clause of second periodicity.** Let `T` be a tree on `ω × l`, where `l` is the length of a prewellorder in `Γ`. The semiscale `pnm (tsc T l) (proj T l)` on the set of the reals `x`
with `jn x a ∈ proj T l` for all `a` has its relations in `Γ`, uniformly in the number of the norm. -/
theorem AD.pnm_tsc_mem (h : AD V) (hC : AD V → ∀ Γ : V, IsSdPtCl Γ → TreeCl Γ) (hd : DCon (Rl V)) (hΓ : IsSdPtCl Γ) (hl : HasNm Γ l) (hω : omega ⊆ l) (hT : IsTreeOn T l) :
    (∀ m, m ∈ (omega : V) → pwR (allR (proj T l)) (app (pnm (tsc T l) (proj T l)) m) ∈ Γ) ∧
      sep (Rl V) (fun v => odd v ∈ pwR (allR (proj T l)) (app (pnm (tsc T l) (proj T l)) (tg v))) ∈ Γ := by
  obtain ⟨g, hg, hR⟩ := hl
  have h1 : ∀ m, m ∈ (omega : V) → pwR (allR (proj T l)) (app (pnm (tsc T l) (proj T l)) m) ∈ Γ := fun m hm =>
    h.pwR_pnm_mem hd hΓ (isSemiscale_tsc hg.1) hm (((hC h Γ hΓ g l hg hR hω).1 T hT).2.1 m hm)
  exact ⟨h1, hΓ.sep_tg_mem (F := fun m => pwR (allR (proj T l)) (app (pnm (tsc T l) (proj T l)) m)) h1⟩

end Complexity

/-! ### The closure lemma -/

/-- The class of the sets `A ∈ Γ` such that `A` and its complement are projections of trees on ordinals below `supNm Γ`. -/
noncomputable def susCl (Γ : V) : V := sep Γ fun A => (∃ l, l ∈ supNm Γ ∧ IsSus l A) ∧ ∃ l, l ∈ supNm Γ ∧ IsSus l (Rl V \ A)

@[defn] protected theorem DT.susCl {f : (Fin n → V) → V} (hf : DT f) : DT fun c => susCl (f c) := by unfold SetModel.susCl; prove_def

section Closure

variable {Γ A l O X : V}

theorem mem_susCl : A ∈ susCl Γ ↔ A ∈ Γ ∧ (∃ l, l ∈ supNm Γ ∧ IsSus l A) ∧ ∃ l, l ∈ supNm Γ ∧ IsSus l (Rl V \ A) := mem_sep

theorem susCl_subset (Γ : V) : susCl Γ ⊆ Γ := fun _ h => (mem_susCl.1 h).1

/-- One infinite ordinal is enough for a set and its complement. -/
theorem mem_susCl_iff (hΓ : IsSdPtCl Γ) : A ∈ susCl Γ ↔ A ∈ Γ ∧ ∃ l, l ∈ supNm Γ ∧ omega ⊆ l ∧ IsSus l A ∧ IsSus l (Rl V \ A) := by
  rw [mem_susCl]
  refine and_congr_right fun _ => ⟨fun ⟨⟨l, hl, h1⟩, l', hl', h2⟩ => ?_, fun ⟨l, hl, _, h1, h2⟩ => ⟨⟨l, hl, h1⟩, l, hl, h2⟩⟩
  obtain ⟨m, -, hm, hω, h3⟩ := exists_hasNm_above hΓ ((isOrd_supNm Γ).union_mem hl hl')
  exact ⟨m, hm, hω, h1.mono (leC_of_subset fun z hz => h3 z (mem_union.2 (.inl hz))), h2.mono (leC_of_subset fun z hz => h3 z (mem_union.2 (.inr hz)))⟩

/-- A closed set of reals is the projection of a tree on `ω × ω`. -/
theorem isSus_omega_of_isOpenR (hO : IsOpenR (Rl V \ O)) (hs : O ⊆ Rl V) : IsSus omega O := by
  let C : V → V → V → Prop := fun k s _ => ∃ x', x' ∈ Rl V ∧ x' ∈ O ∧ rst x' (succ k) = s
  have hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2) := by prove_def
  refine ⟨iniTree omega C, isTreeOn_iniTree hC, SetModel.ext fun x => ?_⟩
  rw [mem_proj_iniTree_iff hC]
  refine ⟨fun h => ⟨mem_Rl.1 (hs x h), x, mem_Rl.1 (hs x h), fun k _ => ⟨x, hs x h, h, rfl⟩⟩, fun ⟨hx, _, _, h⟩ => by_contra fun hxO => ?_⟩
  obtain ⟨m, hm, h1⟩ := hO.2 x (mem_sdiff.2 ⟨mem_Rl.2 hx, hxO⟩)
  obtain ⟨x', h2, h3, h4⟩ := h m hm
  exact (mem_sdiff.1 (h1 x' h2 (rst_eq_of_subset (fun z hz => mem_succ.2 (.inl hz)) h4))).2 h3

theorem DCon.real (hD : DCon (power (Rl V))) : DCon (Rl V) := hD.of_cover (F := fun A => sUnion A) fun x hx =>
  ⟨upair x x, mem_power.2 fun z hz => by rcases mem_upair.1 hz with rfl | rfl <;> exact hx, SetModel.ext fun z => mem_sUnion.trans
    ⟨fun ⟨w, hw, hz⟩ => by rcases mem_upair.1 hw with rfl | rfl <;> exact hz, fun hz => ⟨x, mem_upair.2 (.inl rfl), hz⟩⟩⟩

theorem compl_mem_susCl (hΓ : IsSdPtCl Γ) (hA : A ∈ susCl Γ) : Rl V \ A ∈ susCl Γ := by
  obtain ⟨h1, h2, h3⟩ := mem_susCl.1 hA
  exact mem_susCl.2 ⟨hΓ.compl A h1, h3, by rwa [compl_compl_Rl (hΓ.sub A h1)]⟩

theorem AD.iUnion_mem_susCl (h : AD V) (hD : DCon (power (Rl V))) (hΓ : IsSdPtCl Γ) (hX : ∀ i, i ∈ (omega : V) → app X i ∈ susCl Γ) : bigU omega (app X) ∈ susCl Γ := by
  have hX' := fun i hi => (mem_susCl_iff hΓ).1 (hX i hi)
  let P : V → V → Prop := fun i l => l ∈ supNm Γ ∧ omega ⊆ l ∧ IsSus l (app X i) ∧ IsSus l (Rl V \ app X i)
  have hP : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => by prove_def
  have h1 : ∀ i, i ∈ (omega : V) → app (lam omega fun i => lst (P i)) i = lst (P i) := fun i hi => app_lam (F := fun i => lst (P i)) hi
  have h2 : ∀ i, i ∈ (omega : V) → P i (lst (P i)) := fun i hi => by
    obtain ⟨-, l, hl, h2⟩ := hX' i hi
    exact (lst_spec (P := P i) ((isOrd_supNm Γ).mem hl) ⟨hl, h2⟩ (hP (by prove_def) (by prove_def))).2.1
  obtain ⟨β, hβ, h3⟩ := supNm_cof hD hΓ.toIsPtCl (h := lam omega fun i => lst (P i)) fun i hi => by rw [h1 i hi]; exact (h2 i hi).1
  obtain ⟨l, hln, hl, hω, hβl⟩ := exists_hasNm_above hΓ hβ
  have h4 : ∀ i, i ∈ (omega : V) → IsSus l (app X i) ∧ IsSus l (Rl V \ app X i) := fun i hi => by
    obtain ⟨-, -, h5, h6⟩ := h2 i hi
    have h7 : lst (P i) ≼ᶜ l := leC_of_subset (Subset.trans (((isOrd_supNm Γ).mem hβ).1 _ (h1 i hi ▸ h3 i hi)) hβl)
    exact ⟨h5.mono h7, h6.mono h7⟩
  have h5 : ∀ i, i ∈ (omega : V) → app (lam omega fun i => Rl V \ app X i) i = Rl V \ app X i := fun i hi => app_lam hi
  obtain ⟨𝒯, h6⟩ := h.exists_trees hln.isOrd hω hln.isImR (F := X) fun i hi => (h4 i hi).1
  obtain ⟨𝒯', h7⟩ := h.exists_trees hln.isOrd hω hln.isImR (F := lam omega fun i => Rl V \ app X i) fun i hi => by rw [h5 i hi]; exact (h4 i hi).2
  refine mem_susCl.2 ⟨hΓ.union X fun i hi => (hX' i hi).1, ⟨l, hl, ?_⟩, l, hl, ?_⟩
  · rw [show bigU omega (app X) = bigU omega fun i => proj (app 𝒯 i) l from SetModel.ext fun x => by
      rw [mem_bigU, mem_bigU]; exact exists_congr fun i => and_congr_right fun hi => by rw [(h6 i hi).2]]
    exact isSus_iUnion hln.isOrd hω fun i hi => (h6 i hi).1
  · rw [show Rl V \ bigU omega (app X) = sep (Rl V) fun x => ∀ i, i ∈ (omega : V) → x ∈ proj (app 𝒯' i) l from SetModel.ext fun x => by
      rw [mem_sdiff, mem_bigU, mem_sep]
      refine and_congr_right fun hx => ⟨fun h8 i hi => ?_, fun h8 ⟨i, hi, h9⟩ => ?_⟩
      · rw [← (h7 i hi).2, h5 i hi]; exact mem_sdiff.2 ⟨hx, fun h9 => h8 ⟨i, hi, h9⟩⟩
      · have h10 := h8 i hi
        rw [← (h7 i hi).2, h5 i hi] at h10
        exact (mem_sdiff.1 h10).2 h9]
    exact isSus_iInter hln.isOrd

/-- **The closure lemma.** The sets of `Γ` that are, with their complements, projections of trees on ordinals below the supremum of the lengths of the prewellorders in `Γ` form a pointclass that is
closed under complements. -/
theorem AD.isSdPtCl_susCl (h : AD V) (hC : AD V → ∀ Γ : V, IsSdPtCl Γ → TreeCl Γ) (hD : DCon (power (Rl V))) (hΓ : IsSdPtCl Γ) : IsSdPtCl (susCl Γ) where
  sub A hA := hΓ.sub A (susCl_subset Γ A hA)
  compl _ hA := compl_mem_susCl hΓ hA
  pre f A hf hA := by
    obtain ⟨h1, ⟨l, hl, h2⟩, l', hl', h3⟩ := mem_susCl.1 hA
    exact mem_susCl.2 ⟨hΓ.pre f A hf h1, ⟨l, hl, h2.pre hf⟩, l', hl', by rw [compl_pre hf.1]; exact h3.pre hf⟩
  clopen O hO hO' := by
    have h1 := omega_mem_supNm hΓ.toIsPtCl
    exact mem_susCl.2 ⟨hΓ.clopen O hO hO', ⟨_, h1, isSus_omega_of_isOpenR hO' hO.1⟩, _, h1, isSus_omega_of_isOpenR (by rwa [compl_compl_Rl hO.1]) hO'.1⟩
  union X hX := h.iUnion_mem_susCl hD hΓ hX
  inter X hX := by
    have h1 : ∀ i, i ∈ (omega : V) → app (lam omega fun i => Rl V \ app X i) i = Rl V \ app X i := fun i hi => app_lam hi
    have h2 := compl_mem_susCl hΓ (h.iUnion_mem_susCl hD hΓ (X := lam omega fun i => Rl V \ app X i) fun i hi => by rw [h1 i hi]; exact compl_mem_susCl hΓ (hX i hi))
    rwa [show Rl V \ bigU omega (app (lam omega fun i => Rl V \ app X i)) = sep (Rl V) fun x => ∀ i, i ∈ (omega : V) → x ∈ app X i from SetModel.ext fun x => by
      rw [mem_sdiff, mem_bigU, mem_sep]
      refine and_congr_right fun hx => ⟨fun h3 i hi => by_contra fun h4 => h3 ⟨i, hi, by rw [h1 i hi]; exact mem_sdiff.2 ⟨hx, h4⟩⟩, fun h3 ⟨i, hi, h4⟩ => ?_⟩
      rw [h1 i hi] at h4
      exact (mem_sdiff.1 h4).2 (h3 i hi)] at h2
  ex A hA := by
    obtain ⟨h1, l₀, hl₀, -, h2, h3⟩ := (mem_susCl_iff hΓ).1 hA
    obtain ⟨l, hln, hl, hω, h4⟩ := exists_hasNm_above hΓ hl₀
    obtain ⟨T, hT, h5⟩ := h3.mono (leC_of_subset h4)
    refine mem_susCl.2 ⟨hΓ.ex A h1, ⟨l, hl, (h2.mono (leC_of_subset h4)).ex hln.isOrd hω⟩, ?_⟩
    rw [show Rl V \ sep (Rl V) (fun x => ∃ y, y ∈ Rl V ∧ jn x y ∈ A) = allR (proj T l) from SetModel.ext fun x => by
      rw [mem_sdiff, mem_sep, mem_allR, ← h5]
      exact and_congr_right fun hx => ⟨fun h6 a ha => mem_sdiff.2 ⟨jn_mem hx ha, fun h7 => h6 ⟨hx, a, ha, h7⟩⟩, fun h6 ⟨_, a, ha, h7⟩ => (mem_sdiff.1 (h6 a ha)).2 h7⟩]
    exact (h.isSemiscale_pnm hD.real (isSemiscale_tsc hln.isOrd) fun m k u v hm hk hmk hu hv h6 => tsc_mono hln.isOrd hm hk hmk hu hv h6).exists_isSus h.ccRl hD hΓ
      (h.pnm_tsc_mem hC hD.real hΓ hln hω hT).1

end Closure

/-! ### Good classes -/

/-- The least pointclass that contains the sets in `𝒜` and is closed under complements. -/
noncomputable def sdCl (𝒜 : V) : V := sep (power (Rl V)) fun A => ∀ Γ, IsSdPtCl Γ → 𝒜 ⊆ Γ → A ∈ Γ

@[defn] protected theorem DT.sdCl {f : (Fin n → V) → V} (hf : DT f) : DT fun c => sdCl (f c) := by unfold SetModel.sdCl; prove_def

/-- A pointclass is good if it is closed under complements and each of its sets is the projection of a tree on an ordinal that is smaller than the length of some prewellorder in the class. -/
def IsGoodCl (Λ : V) : Prop := IsSdPtCl Λ ∧ ∀ A, A ∈ Λ → ∃ l, l ∈ supNm Λ ∧ IsSus l A

@[defn] protected theorem DP.isGoodCl {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsGoodCl (f c) := by unfold SetModel.IsGoodCl; prove_def

variable (V) in
/-- The union of the good classes. -/
noncomputable def gdM : V := sUnion (sep (power (power (Rl V))) IsGoodCl)

@[defn] protected theorem DT.gdM : DT fun _ : Fin n → V => gdM V := by unfold SetModel.gdM; prove_def

section Good

variable {Γ Λ Λ₁ Λ₂ 𝒜 A B E θ : V}

theorem mem_sdCl : A ∈ sdCl 𝒜 ↔ A ⊆ Rl V ∧ ∀ Γ, IsSdPtCl Γ → 𝒜 ⊆ Γ → A ∈ Γ := by rw [sdCl, mem_sep, mem_power]

theorem sdCl_subset (hΓ : IsSdPtCl Γ) (h : 𝒜 ⊆ Γ) : sdCl 𝒜 ⊆ Γ := fun _ hA => (mem_sdCl.1 hA).2 Γ hΓ h

theorem subset_sdCl (h : 𝒜 ⊆ power (Rl V)) : 𝒜 ⊆ sdCl 𝒜 := fun A hA => mem_sdCl.2 ⟨mem_power.1 (h A hA), fun _ _ h1 => h1 A hA⟩

theorem isSdPtCl_sdCl (𝒜 : V) : IsSdPtCl (sdCl 𝒜) where
  sub A hA := (mem_sdCl.1 hA).1
  compl A hA := mem_sdCl.2 ⟨fun _ hx => (mem_sdiff.1 hx).1, fun Γ hΓ h => hΓ.compl A (sdCl_subset hΓ h A hA)⟩
  pre f A hf hA := mem_sdCl.2 ⟨pre_subset _ _ _, fun Γ hΓ h => hΓ.pre f A hf (sdCl_subset hΓ h A hA)⟩
  clopen O hO hO' := mem_sdCl.2 ⟨hO.1, fun Γ hΓ _ => hΓ.clopen O hO hO'⟩
  union X hX := mem_sdCl.2 ⟨fun x hx => let ⟨i, hi, h⟩ := (mem_bigU).1 hx; (mem_sdCl.1 (hX i hi)).1 x h, fun Γ hΓ h => hΓ.union X fun i hi => sdCl_subset hΓ h _ (hX i hi)⟩
  inter X hX := mem_sdCl.2 ⟨fun x hx => ((mem_sep).1 hx).1, fun Γ hΓ h => hΓ.inter X fun i hi => sdCl_subset hΓ h _ (hX i hi)⟩
  ex A hA := mem_sdCl.2 ⟨fun x hx => ((mem_sep).1 hx).1, fun Γ hΓ h => hΓ.ex A (sdCl_subset hΓ h A hA)⟩

theorem IsGoodCl.subset_power (hΛ : IsGoodCl Λ) : Λ ⊆ power (Rl V) := fun A hA => mem_power.2 (hΛ.1.sub A hA)

/-- The sets in a good class are Suslin and co-Suslin. -/
theorem IsGoodCl.scs (hΛ : IsGoodCl Λ) (hA : A ∈ Λ) : SCS A := by
  obtain ⟨l, hl, h1⟩ := hΛ.2 A hA
  obtain ⟨l', hl', h2⟩ := hΛ.2 _ (hΛ.1.compl A hA)
  exact ⟨h1.isSuslin ((isOrd_supNm Λ).mem hl), h2.isSuslin ((isOrd_supNm Λ).mem hl')⟩

/-- **A pointclass that is generated by sets of its class `susCl` is good.** -/
theorem AD.isGoodCl_sdCl (h : AD V) (hC : AD V → ∀ Γ : V, IsSdPtCl Γ → TreeCl Γ) (hD : DCon (power (Rl V))) (hA : 𝒜 ⊆ susCl (sdCl 𝒜)) : IsGoodCl (sdCl 𝒜) :=
  ⟨isSdPtCl_sdCl 𝒜, fun A h1 => (mem_susCl.1 (sdCl_subset (h.isSdPtCl_susCl hC hD (isSdPtCl_sdCl 𝒜)) hA A h1)).2.1⟩

theorem IsGoodCl.subset_gdM (hΛ : IsGoodCl Λ) : Λ ⊆ gdM V := fun _ hA => mem_sUnion.2 ⟨Λ, (mem_sep).2 ⟨mem_power.2 hΛ.subset_power, hΛ⟩, hA⟩

/-- **There is a largest good class.** -/
theorem AD.isGoodCl_gdM (h : AD V) (hC : AD V → ∀ Γ : V, IsSdPtCl Γ → TreeCl Γ) (hD : DCon (power (Rl V))) : IsGoodCl (gdM V) := by
  have h1 : ∀ A, A ∈ gdM V → ∃ Λ, IsGoodCl Λ ∧ A ∈ Λ := fun A hA => let ⟨Λ, h1, h2⟩ := mem_sUnion.1 hA; ⟨Λ, ((mem_sep).1 h1).2, h2⟩
  have h2 : gdM V ⊆ sdCl (gdM V) := subset_sdCl fun A hA => let ⟨_, h2, h3⟩ := h1 A hA; h2.subset_power A h3
  have h3 : IsGoodCl (sdCl (gdM V)) := h.isGoodCl_sdCl hC hD fun A hA => by
    obtain ⟨Λ, hΛ, h3⟩ := h1 A hA
    have h4 := supNm_mono (Subset.trans hΛ.subset_gdM h2)
    obtain ⟨l, hl, h5⟩ := hΛ.2 A h3
    obtain ⟨l', hl', h6⟩ := hΛ.2 _ (hΛ.1.compl A h3)
    exact mem_susCl.2 ⟨h2 A hA, ⟨l, h4 l hl, h5⟩, l', h4 l' hl', h6⟩
  rwa [show sdCl (gdM V) = gdM V from SetModel.ext fun A => ⟨h3.subset_gdM A, h2 A⟩] at h3

/-- **Uniformization inside a good class.** -/
theorem IsGoodCl.exists_unif (hΛ : IsGoodCl Λ) (h : AD V) (hC : AD V → ∀ Γ : V, IsSdPtCl Γ → TreeCl Γ) (hE : E ∈ Λ) :
    ∃ F, F ∈ Λ ∧ F ⊆ E ∧ ∀ y, y ∈ Rl V → (∃ z, z ∈ Rl V ∧ jn y z ∈ E) → ∃! z, z ∈ Rl V ∧ jn y z ∈ F :=
  let ⟨_, hl, h1⟩ := hΛ.2 E hE; h.exists_unif_of_isSus hC hΛ.1 hl h1

/-! ### Good classes and the Wadge order -/

theorem IsSdPtCl.mem_of_wLe (hΓ : IsSdPtCl Γ) (hA : A ∈ Γ) (hBA : WLe B A) : B ∈ Γ := by
  obtain ⟨f, hf, rfl | rfl⟩ := hBA
  · exact hΓ.pre f A hf hA
  · exact hΓ.pre f _ hf (hΓ.compl A hA)

/-- Every set of the class is below every set outside the class in the Wadge order. -/
theorem AD.wLe_of_notMem (h : AD V) (hΓ : IsSdPtCl Γ) (hB : B ⊆ Rl V) (hn : B ∉ Γ) (hA : A ∈ Γ) : WLe A B :=
  (h.wLe_total (hΓ.sub A hA) hB).resolve_right fun h1 => hn (hΓ.mem_of_wLe hA h1)

/-- **Two pointclasses that are closed under complements are comparable.** -/
theorem AD.isSdPtCl_total (h : AD V) (h₁ : IsSdPtCl Λ₁) (h₂ : IsSdPtCl Λ₂) : Λ₁ ⊆ Λ₂ ∨ Λ₂ ⊆ Λ₁ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  refine h2 fun B hB => by_contra fun hB' => h1 fun A hA => ?_
  exact h₂.mem_of_wLe hB (h.wLe_of_notMem h₁ (h₂.sub B hB) hB' hA)

/-- **The supremum of the lengths is below `Θ`** if the class does not contain all sets of reals. -/
theorem AD.supNm_mem_theta (h : AD V) (hΓ : IsSdPtCl Γ) (hθ : IsTheta θ) (hB : B ⊆ Rl V) (hn : B ∉ Γ) : supNm Γ ∈ θ := by
  refine hθ.mem_of_isImR (isOrd_supNm Γ) (isImR_Rl.of_cover ⟨_, omega_mem_supNm hΓ.toIsPtCl⟩
    (F := fun w => lst fun ξ => ∃ g α, IsNm (Rl V) g α ∧ nmR g = rd B (evn w) ∧ ξ = app g (odd w)) fun ξ hξ => ?_)
  obtain ⟨α, ⟨g, hg, h1⟩, h2⟩ := mem_supNm.1 hξ
  obtain ⟨c, hc, -, h3⟩ := (h.wLe_of_notMem hΓ hB hn h1).exists_rd
  obtain ⟨x, hx, rfl⟩ := hg.2.2 ξ h2
  refine ⟨jn c x, jn_mem hc hx, ?_⟩
  rw [evn_jn hc hx, odd_jn hc hx]
  obtain ⟨-, ⟨g', α', hg', h4, h5⟩, -⟩ := lst_spec (P := fun ξ => ∃ g α, IsNm (Rl V) g α ∧ nmR g = rd B c ∧ ξ = app g x) (hg.isOrd_app hx) ⟨g, α, hg, h3, rfl⟩
  rw [h5, (hg'.unique_of_nmR hg (h4.trans h3.symm)).1]

/-- **A good class does not contain all sets of reals** if every set of reals is ordinal definable from one set and a real. -/
theorem IsGoodCl.exists_notMem (hΛ : IsGoodCl Λ) (h : AD V) (hA : ∀ E, E ⊆ Rl V → IsODR A E) : ∃ B, B ⊆ Rl V ∧ B ∉ Λ :=
  let ⟨B, hB, h1⟩ := h.exists_not_isSuslin hA; ⟨B, hB, fun h2 => h1 (hΛ.scs h2).1⟩

end Good

end SetModel
