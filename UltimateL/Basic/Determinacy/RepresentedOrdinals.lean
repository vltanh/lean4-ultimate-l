module

public import UltimateL.Basic.Determinacy.ConeMeasure
public import UltimateL.Basic.Determinacy.Systems
public import UltimateL.Basic.Determinacy.Theta
public import UltimateL.Basic.SetTheory.BrouwerKleene

/-!
# Ordinals represented by functions modulo an ultrafilter

Let `U` be an ultrafilter on a set `Z` and `l` an ordinal. The functions from `Z` to `l` are compared at almost all points of `Z`. If this is a prewellorder (`IsUlp Z l U`), `ur Z l U f` is the rank
of the function `f`, the ordinal that it represents in the ultrapower by `U`. No ultrapower is formed, so the definitions are uniform in all models of ZF.

* `IsUlp.ur_mem_iff`, `IsUlp.ur_eq_iff`: the represented ordinals are ordered, and equal, as the functions are at almost all points. `jO Z l U`: the ordinal of all of them (`IsUlp.mem_jO`).
* `AD.isUlp`: under AD, dependent choice for the functions from `Z` to `l` gives `IsUlp Z l U` for every ultrafilter `U` on `Z`.
* `jj Z l U U' k`: the map from `jO Z l U` to `jO Z l U'` that is given by the restriction `u ↦ u ↾ k` (`IsUlp.jj_ur`, `IsUlp.mem_jj`, `IsUlp.jj_mem_jj`).
* `jS Z l Y`: the ordinals that are represented modulo the ultrafilters in `Y`. It is below `Θ` if `Y` and the set of the functions are images of the reals (`jS_mem_theta`). The second condition
  holds under AD for `Z = FinSeq κ` with `κ`, `l` below `Θ` (`AD.isImR_funcs_FinSeq`).
* `IsCohSeq.not_descending`, `IsCohSeq.exists_descending`: a coherent sequence of ultrafilters on `FinSeq κ` is countably complete if and only if there is no sequence `α_m` with `α_{m+1}` below
  the image of `α_m` for all `m`.
* `AD.exists_isWit`: suppose that no tower along an infinite branch of a tree `S` of nodes of a system is countably complete. Then one choice of sets `A_u ∈ ν_u`, `u ∈ S`, shows this for all
  branches (`IsWit`). The proof takes for `A_u` the intersection of the sets in `ν_u` that have a code `x` with `Dg x d`, for a real `d`; if this fails for all `d`, the leftmost
  counterexamples have the same first component on a cone of `d`.
* `wT κ S A`: the well-founded tree of the witness, with its Brouwer–Kleene order (`IsWit.isWellOn_wT`, `IsWit.wT_section_mem`). `AD.exists_ranks`: ordinals represented modulo `ν_u`, `u ∈ S`, that
  descend along proper extensions.

## References

* J. R. Steel, *The derived model theorem*, Logic Colloquium 2006, Section 7.
* P. B. Larson, *Extensions of the axiom of determinacy*, Chapter 13.
-/

@[expose] public section

namespace SetModel

universe u

/-! ### The ordinal of a function modulo an ultrafilter -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `g` is the norm onto the ordinal `α` of the prewellorder `f ≤ f'` of the functions from `Z` to `l`, where `f ≤ f'` says that `{u ∈ Z : f(u) ≤ f'(u)}` is in `U`. -/
def IsUr (Z l U g α : V) : Prop := IsNm (funcs Z l) g α ∧
  ∀ f f', f ∈ funcs Z l → f' ∈ funcs Z l → (sep Z (fun u => app f u ⊆ app f' u) ∈ U ↔ app g f ⊆ app g f')

@[defn] protected theorem DP.isUr {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => IsUr (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.IsUr; prove_def

/-- The ordinal that the function `f : Z → l` represents modulo the ultrafilter `U` on `Z`. -/
noncomputable def ur (Z l U f : V) : V := lst fun β => ∃ g α, IsUr Z l U g α ∧ β = app g f

@[defn] protected theorem DT.ur {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => ur (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.ur; prove_def

/-- The set of the ordinals that are represented by functions from `Z` to `l` modulo `U`, the image of `l` under the ultrapower map of `U`. -/
noncomputable def jO (Z l U : V) : V := lst fun α => ∃ g, IsUr Z l U g α

@[defn] protected theorem DT.jO {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => jO (f₁ c) (f₂ c) (f₃ c) := by
  unfold SetModel.jO; prove_def

/-- The map from the ordinals represented modulo `U` to the ordinals represented modulo `U'` that is given by the restriction `u ↦ u ↾ k`: the ordinal of `f` goes to the ordinal of
`u ↦ f(u ↾ k)`. The value is `∅` at the other sets. -/
noncomputable def jj (Z l U U' k α : V) : V := bigU (sep (funcs Z l) fun f => ur Z l U f = α) fun f => ur Z l U' (lam Z fun u => app f (rst u k))

@[defn] protected theorem DT.jj {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => jj (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.jj; prove_def

/-- `U` is an ultrafilter on `Z`, and the functions from `Z` to the ordinal `l` are prewellordered modulo `U`. -/
structure IsUlp (Z l U : V) : Prop where
  ult : IsUltOn Z U
  ord : IsOrd l
  ex : ∃ g α, IsUr Z l U g α

end Defs

section Uniform

variable {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isUr (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => IsUr (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.IsUr; prove_up

@[defnu] protected theorem UT.ur (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => ur (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold SetModel.ur; prove_up

@[defnu] protected theorem UT.jO (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UT fun A c => jO (f₁ A c) (f₂ A c) (f₃ A c) := by unfold SetModel.jO; prove_up

@[defnu] protected theorem UT.jj (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UT fun A c => jj (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by unfold SetModel.jj; prove_up

end Uniform

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Z l U U' f f' g α β κ ν θ k Y : V}

/-- If a set of an ultrafilter has only points with the property `P`, the points with `P` form a set of the ultrafilter. -/
theorem IsUltOn.sep_of (h : IsUltOn Z U) {X : V} (hX : X ∈ U) {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0)) (h1 : ∀ u, u ∈ X → P u) : sep Z P ∈ U :=
  h.up _ _ hX (fun u hu => (mem_sep hP).2 ⟨h.sub X hX u hu, h1 u hu⟩) fun _ hu => ((mem_sep hP).1 hu).1

/-- **The representation of ordinals.** Under AD and dependent choice for the functions from `Z` to `l`, these functions are prewellordered modulo every ultrafilter on `Z`. -/
theorem AD.isUlp (h : AD V) (hU : IsUltOn Z U) (hl : IsOrd l) (hD : DCon (funcs Z l)) : IsUlp Z l U := by
  have hO : ∀ {f u}, f ∈ funcs Z l → u ∈ Z → IsOrd (app f u) := fun hf hu => hl.mem ((mem_funcs.1 hf).app_mem hu)
  have hm : ∀ {f g u}, u ∈ sep Z (fun u => app f u ⊆ app g u) ↔ u ∈ Z ∧ app f u ⊆ app g u := mem_sep
  refine ⟨hU, hl, exists_norm (X := funcs Z l) (R := fun f g => sep Z (fun u => app f u ⊆ app g u) ∈ U) (fun f g hf hg => ?_) (fun f g k _ _ _ h1 h2 => ?_) fun B hB ⟨x₀, hx₀⟩ => ?_⟩
  · refine hU.of_cover hU.top_mem (fun u hu => (hm.1 hu).1) (fun u hu => (hm.1 hu).1) fun u hu => ?_
    rcases (hO hf hu).trichotomy (hO hg hu) with h1 | h1 | h1
    · exact .inl (hm.2 ⟨hu, (hO hg hu).1 _ h1⟩)
    · exact .inl (hm.2 ⟨hu, h1 ▸ Subset.refl _⟩)
    · exact .inr (hm.2 ⟨hu, (hO hf hu).1 _ h1⟩)
  · refine hU.up _ _ (hU.inter _ _ h1 h2) (fun u hu => ?_) fun u hu => (hm.1 hu).1
    obtain ⟨h3, h4⟩ := mem_inter.1 hu
    exact hm.2 ⟨(hm.1 h3).1, fun z hz => (hm.1 h4).2 z ((hm.1 h3).2 z hz)⟩
  · by_contra hcon
    push Not at hcon
    have hDB : ∀ x, x ∈ B → ∃ y, y ∈ B ∧ sep Z (fun u => app y u ∈ app x u) ∈ U := fun x hx => by
      obtain ⟨y, hy, h1⟩ := hcon x hx
      refine ⟨y, hy, hU.up _ _ ((hU.sdiff_mem_iff fun u hu => (hm.1 hu).1).2 h1) (fun u hu => ?_) fun u hu => ((mem_sep).1 hu).1⟩
      obtain ⟨h2, h3⟩ := mem_sdiff.1 hu
      refine (mem_sep).2 ⟨h2, ?_⟩
      by_contra h4
      exact h3 (hm.2 ⟨h2, ((hO (hB y hy) h2).not_mem_iff (hO (hB x hx) h2)).1 h4⟩)
    obtain ⟨F, hF, hF0, hF1⟩ := hD.exists_seq (x₀ := x₀) (R := fun x y => x ∈ B → y ∈ B ∧ sep Z (fun u => app y u ∈ app x u) ∈ U) (hB _ hx₀) fun x hx => by
      by_cases h1 : x ∈ B
      · obtain ⟨y, hy, h2⟩ := hDB x h1
        exact ⟨y, hB y hy, fun _ => ⟨hy, h2⟩⟩
      · exact ⟨x, hx, fun h2 => (h1 h2).elim⟩
    have hFm : ∀ m, m ∈ (omega : V) → app F m ∈ B := fun m hm => omega_induction (P := fun m => app F m ∈ B) (by prove_def) (by rwa [hF0])
      (fun m hm ih => (hF1 m hm ih).1) hm
    have hB1 : ∀ m, m ∈ (omega : V) → app (lam omega fun m => sep Z fun u => app (app F (succ m)) u ∈ app (app F m) u) m = sep Z fun u => app (app F (succ m)) u ∈ app (app F m) u :=
      fun m hm => app_lam hm
    obtain ⟨u, hu⟩ := hU.nonempty (h.ult_countable hU fun m hm => (hB1 m hm).symm ▸ (hF1 m hm (hFm m hm)).2)
    obtain ⟨hu, h1⟩ := (mem_sep).1 hu
    refine not_descending_from (F := fun m => app (app F m) u) (by prove_def) empty_mem_omega fun m hm _ => ?_
    have h2 := h1 m hm
    rw [hB1 m hm] at h2
    exact ((mem_sep).1 h2).2

theorem IsUr.unique (h1 : IsUr Z l U g α) {g' α' : V} (h2 : IsUr Z l U g' α') : g = g' ∧ α = α' :=
  h1.1.unique h2.1 fun f f' hf hf' => (h1.2 f f' hf hf').symm.trans (h2.2 f f' hf hf')

theorem IsUr.ur_eq (h1 : IsUr Z l U g α) (hf : f ∈ funcs Z l) : ur Z l U f = app g f := by
  obtain ⟨-, ⟨g', α', h2, h3⟩, -⟩ := lst_spec (P := fun β => ∃ g α, IsUr Z l U g α ∧ β = app g f) (h1.1.isOrd_app hf) ⟨g, α, h1, rfl⟩
  rw [ur, h3, (h1.unique h2).1]

theorem IsUr.jO_eq (h1 : IsUr Z l U g α) : jO Z l U = α := by
  obtain ⟨-, ⟨g', h2⟩, -⟩ := lst_spec (P := fun α => ∃ g, IsUr Z l U g α) h1.1.1 ⟨g, h1⟩
  exact ((h1.unique h2).2).symm

namespace IsUlp

variable (h : IsUlp Z l U)

include h

theorem isOrd_app (hf : f ∈ funcs Z l) {u : V} (hu : u ∈ Z) : IsOrd (app f u) := h.ord.mem ((mem_funcs.1 hf).app_mem hu)

theorem isOrd_jO : IsOrd (jO Z l U) := by
  obtain ⟨g, α, h1⟩ := h.ex
  rw [h1.jO_eq]; exact h1.1.1

/-- The ordinals below `jO Z l U` are the ordinals that are represented by functions from `Z` to `l`. -/
theorem mem_jO : α ∈ jO Z l U ↔ ∃ f, f ∈ funcs Z l ∧ ur Z l U f = α := by
  obtain ⟨g, γ, h1⟩ := h.ex
  rw [h1.jO_eq]
  constructor
  · intro h2
    obtain ⟨f, hf, rfl⟩ := h1.1.2.2 α h2
    exact ⟨f, hf, h1.ur_eq hf⟩
  · rintro ⟨f, hf, rfl⟩
    rw [h1.ur_eq hf]; exact h1.1.2.1.app_mem hf

theorem ur_mem_jO (hf : f ∈ funcs Z l) : ur Z l U f ∈ jO Z l U := h.mem_jO.2 ⟨f, hf, rfl⟩

theorem isOrd_ur (hf : f ∈ funcs Z l) : IsOrd (ur Z l U f) := h.isOrd_jO.mem (h.ur_mem_jO hf)

theorem ur_subset_iff (hf : f ∈ funcs Z l) (hf' : f' ∈ funcs Z l) : ur Z l U f ⊆ ur Z l U f' ↔ sep Z (fun u => app f u ⊆ app f' u) ∈ U := by
  obtain ⟨g, γ, h1⟩ := h.ex
  rw [h1.ur_eq hf, h1.ur_eq hf']; exact (h1.2 f f' hf hf').symm

/-- The order of the represented ordinals is the order of the functions at almost all points. -/
theorem ur_mem_iff (hf : f ∈ funcs Z l) (hf' : f' ∈ funcs Z l) : ur Z l U f ∈ ur Z l U f' ↔ sep Z (fun u => app f u ∈ app f' u) ∈ U := by
  rw [← not_iff_not, (h.isOrd_ur hf).not_mem_iff (h.isOrd_ur hf'), h.ur_subset_iff hf' hf, ← h.ult.sdiff_mem_iff fun u hu => ((mem_sep).1 hu).1]
  refine iff_of_eq (congrArg (· ∈ U) (SetModel.ext fun u => ?_))
  rw [mem_sdiff, mem_sep, mem_sep]
  refine and_congr_right fun hu => ?_
  rw [and_iff_right hu, (h.isOrd_app hf hu).not_mem_iff (h.isOrd_app hf' hu)]

/-- Two functions represent the same ordinal if and only if they agree at almost all points. -/
theorem ur_eq_iff (hf : f ∈ funcs Z l) (hf' : f' ∈ funcs Z l) : ur Z l U f = ur Z l U f' ↔ sep Z (fun u => app f u = app f' u) ∈ U := by
  constructor
  · intro h1
    have h2 := (h.ur_subset_iff hf hf').1 (h1 ▸ Subset.refl _)
    have h3 := (h.ur_subset_iff hf' hf).1 (h1 ▸ Subset.refl _)
    refine h.ult.sep_of (h.ult.inter _ _ h2 h3) (by prove_def) fun u hu => ?_
    obtain ⟨h4, h5⟩ := mem_inter.1 hu
    exact SetModel.ext fun z => ⟨((mem_sep).1 h4).2 z, ((mem_sep).1 h5).2 z⟩
  · intro h1
    refine SetModel.ext fun z => ⟨(h.ur_subset_iff hf hf').2 ?_ z, (h.ur_subset_iff hf' hf).2 ?_ z⟩ <;>
      refine h.ult.sep_of h1 (by prove_def) fun u hu => ?_
    · rw [((mem_sep).1 hu).2]; exact Subset.refl _
    · rw [((mem_sep).1 hu).2]; exact Subset.refl _

end IsUlp

/-! ### Restriction -/

/-- The value at a set that is not in the domain is `∅`. -/
theorem app_eq_empty_of_notMem {F x : V} (h : x ∉ dom F) : app F x = ∅ := eq_empty_iff.2 fun z hz => by
  obtain ⟨y, hy, -⟩ := mem_app.1 hz
  exact h (mem_dom.2 ⟨y, hy⟩)

/-- The rank function of a well-order of a set of size less than the cardinal `l`, with the value `0` outside this set, composed with any operation, is a function to `l`. -/
theorem lam_wrk_mem_funcs {R W : V} (hR : IsWellOn R W) (hl : IsCard l) (h0 : ∅ ∈ l) (hs : SizeLt W l) (Z : V) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : lam Z (fun u => app (wrk R W) (F u)) ∈ funcs Z l := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  refine mem_funcs.2 ((isFn_lam _).isFunc fun u hu => ?_)
  rw [app_lam hu]
  by_cases hw : F u ∈ W
  · obtain ⟨β, hβ, h1⟩ := hs
    exact hR.wrk_mem hl hw ⟨β, hβ, (leC_of_subset fun z hz => ((mem_sep).1 hz).1).trans h1⟩
  · rwa [app_eq_empty_of_notMem (by rwa [hR.isFunc_wrk.dom_eq])]

/-- The restriction of a finite sequence to a set that contains its domain is the sequence itself. -/
theorem rst_eq_self_of_subset {D s : V} (hs : s ∈ FinSeq D) (h : dom s ⊆ k) : rst s k = s := SetModel.ext fun p => by
  rw [mem_rst_iff]
  refine ⟨fun h1 => h1.1, fun hp => ⟨hp, ?_⟩⟩
  obtain ⟨i, y, hi, -, rfl⟩ := mem_prod.1 ((mem_FinSeq_dom hs).2.1 p hp)
  exact ⟨i, h i hi, y, rfl⟩

/-- The restriction of a finite sequence to a number is a finite sequence. -/
theorem rst_mem_FinSeq_of_mem_omega {D s : V} (hs : s ∈ FinSeq D) (hk : k ∈ (omega : V)) : rst s k ∈ FinSeq D := by
  rcases (isOrd_of_mem_omega (mem_FinSeq_dom hs).1).mem_or_subset (isOrd_of_mem_omega hk) with h | h
  · rwa [rst_eq_self_of_subset hs ((isOrd_of_mem_omega hk).1 _ h)]
  · exact mem_FinSeq.2 ⟨k, hk, (mem_FinSeq_dom hs).2.rst h⟩

section Restriction

variable (h : IsUlp Z l U) (h' : IsUlp Z l U') (hr : ∀ u, u ∈ Z → rst u k ∈ Z) (hc : ∀ X, X ∈ U → sep Z (fun u => rst u k ∈ X) ∈ U')

include hr in
theorem pull_mem (hf : f ∈ funcs Z l) : lam Z (fun u => app f (rst u k)) ∈ funcs Z l := mem_funcs.2 ((isFn_lam _).isFunc fun u hu => by
  rw [app_lam hu]; exact (mem_funcs.1 hf).app_mem (hr u hu))

include h h' hr hc

/-- The map `jj` sends the ordinal of `f` to the ordinal of `u ↦ f(u ↾ k)`. -/
theorem IsUlp.jj_ur (hf : f ∈ funcs Z l) : jj Z l U U' k (ur Z l U f) = ur Z l U' (lam Z fun u => app f (rst u k)) := by
  refine SetModel.ext fun z => ?_
  rw [jj, mem_bigU]
  refine ⟨fun ⟨g, hg, hz⟩ => ?_, fun hz => ⟨f, (mem_sep).2 ⟨hf, rfl⟩, hz⟩⟩
  obtain ⟨hg, h1⟩ := (mem_sep).1 hg
  rwa [← (h'.ur_eq_iff (pull_mem hr hg) (pull_mem hr hf)).2]
  refine h'.ult.sep_of (hc _ ((h.ur_eq_iff hg hf).1 h1)) (by prove_def) fun u hu => ?_
  obtain ⟨hu, h2⟩ := (mem_sep).1 hu
  rw [app_lam hu, app_lam hu]; exact ((mem_sep).1 h2).2

theorem IsUlp.ur_mem_jj_iff (hf : f ∈ funcs Z l) (hg : g ∈ funcs Z l) :
    ur Z l U' g ∈ jj Z l U U' k (ur Z l U f) ↔ sep Z (fun u => app g u ∈ app f (rst u k)) ∈ U' := by
  rw [h.jj_ur h' hr hc hf, h'.ur_mem_iff hg (pull_mem hr hf)]
  refine iff_of_eq (congrArg (· ∈ U') (SetModel.ext fun u => ?_))
  rw [mem_sep, mem_sep]
  exact and_congr_right fun hu => by rw [app_lam hu]

/-- `β` is below the image of `α` if and only if there are functions `f`, `g` for `α`, `β` with `g(u) < f(u ↾ k)` for almost all `u`. -/
theorem IsUlp.mem_jj : β ∈ jj Z l U U' k α ↔
    ∃ f g, (f ∈ funcs Z l ∧ g ∈ funcs Z l) ∧ (ur Z l U f = α ∧ ur Z l U' g = β) ∧ sep Z (fun u => app g u ∈ app f (rst u k)) ∈ U' := by
  constructor
  · intro h1
    obtain ⟨f, hf0, h2⟩ := (mem_bigU).1 h1
    obtain ⟨hf, rfl⟩ := (mem_sep).1 hf0
    obtain ⟨g, hg, rfl⟩ := h'.mem_jO.1 (h'.isOrd_jO.trans h2 (h'.ur_mem_jO (pull_mem hr hf)))
    exact ⟨f, g, ⟨hf, hg⟩, ⟨rfl, rfl⟩, (h.ur_mem_jj_iff h' hr hc hf hg).1 h1⟩
  · rintro ⟨f, g, ⟨hf, hg⟩, ⟨rfl, rfl⟩, h1⟩
    exact (h.ur_mem_jj_iff h' hr hc hf hg).2 h1

theorem IsUlp.jj_mem_jO (hα : α ∈ jO Z l U) : jj Z l U U' k α ∈ jO Z l U' := by
  obtain ⟨f, hf, rfl⟩ := h.mem_jO.1 hα
  rw [h.jj_ur h' hr hc hf]; exact h'.ur_mem_jO (pull_mem hr hf)

/-- The map `jj` is strictly increasing. -/
theorem IsUlp.jj_mem_jj (hβ : β ∈ jO Z l U) (hα : α ∈ β) : jj Z l U U' k α ∈ jj Z l U U' k β := by
  obtain ⟨f, hf, rfl⟩ := h.mem_jO.1 (h.isOrd_jO.trans hα hβ)
  obtain ⟨g, hg, rfl⟩ := h.mem_jO.1 hβ
  rw [h.jj_ur h' hr hc hf, h.ur_mem_jj_iff h' hr hc hg (pull_mem hr hf)]
  refine h'.ult.sep_of (hc _ ((h.ur_mem_iff hf hg).1 hα)) (by prove_def) fun u hu => ?_
  obtain ⟨hu, h2⟩ := (mem_sep).1 hu
  rw [app_lam hu]; exact ((mem_sep).1 h2).2

end Restriction

/-! ### Bounds below `Θ` -/

/-- The set of the ordinals that are represented modulo the ultrafilters in `Y`. -/
noncomputable def jS (Z l Y : V) : V := bigU Y (jO Z l)

@[defn] protected theorem DT.jS {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => jS (f₁ c) (f₂ c) (f₃ c) := by
  unfold SetModel.jS; prove_def

@[defnu] protected theorem UT.jS {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UT fun A c => jS (f₁ A c) (f₂ A c) (f₃ A c) := by
  unfold SetModel.jS; prove_up

theorem mem_jS : α ∈ jS Z l Y ↔ ∃ U, U ∈ Y ∧ α ∈ jO Z l U := mem_bigU

theorem isOrd_jS (hY : ∀ U, U ∈ Y → IsUlp Z l U) : IsOrd (jS Z l Y) := isOrd_sUnion fun α hα => by
  obtain ⟨U, hU, rfl⟩ := (mem_repl).1 hα
  exact (hY U hU).isOrd_jO

/-- **A bound for the represented ordinals.** If the set `Y` of ultrafilters and the set of the functions from `Z` to `l` are images of the reals, the ordinals that are represented modulo the
ultrafilters in `Y` form an ordinal below `Θ`. -/
theorem jS_mem_theta (hθ : IsTheta θ) (hY : IsImR Y) (hF : IsImR (funcs Z l)) (h : ∀ U, U ∈ Y → IsUlp Z l U) : jS Z l Y ∈ θ := by
  refine hθ.mem_of_isImR (isOrd_jS h) ((hY.prod hF).image (F := fun p => ur Z l (pfst p) (psnd p)) (fun p hp => ?_) fun α hα => ?_)
  · obtain ⟨U, f, hU, hf, rfl⟩ := mem_prod.1 hp
    rw [pfst_opair, psnd_opair]; exact mem_jS.2 ⟨U, hU, (h U hU).ur_mem_jO hf⟩
  · obtain ⟨U, hU, h1⟩ := mem_jS.1 hα
    obtain ⟨f, hf, rfl⟩ := (h U hU).mem_jO.1 h1
    exact ⟨opair U f, opair_mem_prod.2 ⟨hU, hf⟩, by rw [pfst_opair, psnd_opair]⟩

theorem prod_mono {A A' B B' : V} (h : A ⊆ A') (h' : B ⊆ B') : prod A B ⊆ prod A' B' := fun p hp => by
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hp
  exact opair_mem_prod.2 ⟨h a ha, h' b hb⟩

/-- Under AD the power set of `FinSeq κ × l` is an image of the reals, for `κ` and `l` below `Θ`. -/
theorem AD.isImR_power_FinSeq_prod (h : AD V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hl : l ∈ θ) : IsImR (power (prod (FinSeq κ) l)) := by
  have hμ : κ ∪ l ∪ omega ∈ θ := hθ.isOrd.union_mem (hθ.isOrd.union_mem hκ hl) hθ.omega_mem
  have hO := hθ.isOrd.mem hμ
  have h1 : (omega : V) ⊆ κ ∪ l ∪ omega := fun z hz => mem_union.2 (.inr hz)
  refine (h.isImR_power hO (hθ.isImR hμ fun h2 => notMem_empty _ (h2 ▸ h1 _ empty_mem_omega))).power_of_leC ?_
  refine (leC_of_subset (prod_mono (A' := FinSeq (κ ∪ l ∪ omega)) (B' := κ ∪ l ∪ omega) (FinSeq_mono fun z hz => ?_) fun z hz => ?_)).trans
    ((prod_leC (FinSeq_leC_ord hO h1) (.refl _)).trans (square_leC_ord hO h1))
  · exact mem_union.2 (.inl (mem_union.2 (.inl hz)))
  · exact mem_union.2 (.inl (mem_union.2 (.inr hz)))

theorem AD.isImR_power_FinSeq (h : AD V) (hθ : IsTheta θ) (hκ : κ ∈ θ) : IsImR (power (FinSeq κ)) := by
  have h1 : (succ ∅ : V) ∈ θ := hθ.isOrd.trans (succ_mem_omega empty_mem_omega) hθ.omega_mem
  exact (h.isImR_power_FinSeq_prod hθ hκ h1).power_of_leC (leC_of (F := fun s => opair s ∅) (fun s hs => opair_mem_prod.2 ⟨hs, mem_succ.2 (.inr rfl)⟩)
    fun s t _ _ he => (opair_inj.1 he).1)

/-- Under AD the set of the functions from `FinSeq κ` to `l` is an image of the reals, for `κ` and `l ≠ 0` below `Θ`. -/
theorem AD.isImR_funcs_FinSeq (h : AD V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hl : l ∈ θ) (hl0 : ∃ a, a ∈ l) : IsImR (funcs (FinSeq κ) l) := by
  obtain ⟨a, ha⟩ := hl0
  exact (h.isImR_power_FinSeq_prod hθ hκ hl).of_subset (fun f hf => mem_power.2 (mem_funcs.1 hf).1)
    ⟨lam (FinSeq κ) fun _ => a, mem_funcs.2 ((isFn_lam _).isFunc fun s hs => by rwa [app_lam hs])⟩

/-! ### Towers of ultrafilters -/

section Towers

variable (h : IsCohSeq κ U) (hU : ∀ m, m ∈ (omega : V) → IsUlp (FinSeq κ) l (app U m))

include h hU

theorem IsCohSeq.ur_mem_jj_iff {m : V} (hm : m ∈ (omega : V)) (hf : f ∈ funcs (FinSeq κ) l) (hg : g ∈ funcs (FinSeq κ) l) :
    ur (FinSeq κ) l (app U (succ m)) g ∈ jj (FinSeq κ) l (app U m) (app U (succ m)) m (ur (FinSeq κ) l (app U m) f) ↔
      sep (FinSeq κ) (fun u => app g u ∈ app f (rst u m)) ∈ app U (succ m) :=
  (hU m hm).ur_mem_jj_iff (hU _ (succ_mem_omega hm)) (fun _ hu => rst_mem_FinSeq_of_mem_omega hu hm) (h.coh _ (succ_mem_omega hm) m (mem_succ.2 (.inr rfl))) hf hg

/-- **A countably complete tower has no descending sequence of represented ordinals**: there are no `α_m` with `α_{m+1}` below the image of `α_m` for all `m`. -/
theorem IsCohSeq.not_descending (hD : DCon (prod omega (funcs (FinSeq κ) l))) (hc : CC U) {a : V}
    (ha : ∀ m, m ∈ (omega : V) → app a (succ m) ∈ jj (FinSeq κ) l (app U m) (app U (succ m)) m (app a m)) : False := by
  obtain ⟨F, hF, hF1⟩ := hD.exists_omega (P := fun m f => ur (FinSeq κ) l (app U m) f = app a m) fun m hm => by
    obtain ⟨f, hf, -⟩ := (mem_bigU).1 (ha m hm)
    exact ⟨f, (mem_sep).1 hf⟩
  have hB : ∀ m, m ∈ (omega : V) → app (lam omega fun m => sep (FinSeq κ) fun u => ∀ k, m = succ k → app (app F m) u ∈ app (app F k) (rst u k)) m =
      sep (FinSeq κ) fun u => ∀ k, m = succ k → app (app F m) u ∈ app (app F k) (rst u k) := fun m hm => app_lam hm
  obtain ⟨t, -, h1⟩ := h.cc_iff.1 hc _ fun m hm => by
    rw [hB m hm]
    rcases omega_cases hm with rfl | ⟨k, hk, rfl⟩
    · exact (h.ult _ hm).1.sep_of (h.ult _ hm).1.top_mem (by prove_def) fun u _ k hk => (succ_ne_empty k hk.symm).elim
    · have h2 := ha k hk
      rw [← hF1 k hk, ← hF1 _ hm, h.ur_mem_jj_iff hU hk (hF.app_mem hk) (hF.app_mem hm)] at h2
      refine (h.ult _ hm).1.sep_of h2 (by prove_def) fun u hu k' hk' => ?_
      rw [← succ_inj hk']; exact ((mem_sep).1 hu).2
  refine not_descending_from (F := fun m => app (app F m) (rst t m)) (by prove_def) empty_mem_omega fun m hm _ => ?_
  have h2 := h1 _ (succ_mem_omega hm)
  rw [hB _ (succ_mem_omega hm)] at h2
  have h3 := ((mem_sep).1 h2).2 m rfl
  rwa [rst_rst fun z hz => mem_succ.2 (.inl hz)] at h3

/-- **A tower that is not countably complete has a descending sequence of represented ordinals.** The functions send a sequence to its rank in the tree of the sequences whose initial segments are in
sets of the ultrafilters without a common thread. -/
theorem IsCohSeq.exists_descending (hκ : IsOrd κ) (hω : omega ⊆ κ) (hl : IsCard l) (hκl : κ ∈ l) (hc : ¬ CC U) :
    ∃ a, IsFn a omega ∧ ∀ m, m ∈ (omega : V) → app a m ∈ jO (FinSeq κ) l (app U m) ∧
      app a (succ m) ∈ jj (FinSeq κ) l (app U m) (app U (succ m)) m (app a m) := by
  rw [h.cc_iff] at hc
  push Not at hc
  obtain ⟨B, hB, hc⟩ := hc
  have hW : ∀ {u}, u ∈ sep (FinSeq κ) (fun u => ∀ k, k ∈ succ (dom u) → rst u k ∈ app B k) ↔ u ∈ FinSeq κ ∧ ∀ k, k ∈ succ (dom u) → rst u k ∈ app B k := mem_sep
  generalize sep (FinSeq κ) (fun u => ∀ k, k ∈ succ (dom u) → rst u k ∈ app B k) = W at hW
  have hWF : W ⊆ FinSeq κ := fun u hu => (hW.1 hu).1
  have hwo : IsWellOn (kbR (memR κ) κ) W := isWellOn_kbR (isWellOn_memR hκ) hWF fun ⟨y, hy, h1⟩ => by
    obtain ⟨m, hm, h2⟩ := hc y hy
    obtain ⟨s, hs, hms, h3⟩ := h1 m hm
    exact h2 (h3 ▸ (hW.1 hs).2 m (((isOrd_of_mem_omega hm).mem_succ_iff (isOrd_of_mem_omega (mem_FinSeq_dom (hWF s hs)).1)).2 hms))
  have h0 : (∅ : V) ∈ l := hl.1.trans (hω _ empty_mem_omega) hκl
  have hf := lam_wrk_mem_funcs hwo hl h0 ⟨κ, hκl, (leC_of_subset hWF).trans (FinSeq_leC_ord hκ hω)⟩ (FinSeq κ) (F := fun u => u)
  have ha : ∀ {m}, m ∈ (omega : V) → app (lam omega fun m => ur (FinSeq κ) l (app U m) (lam (FinSeq κ) fun u => app (wrk (kbR (memR κ) κ) W) u)) m =
      ur (FinSeq κ) l (app U m) (lam (FinSeq κ) fun u => app (wrk (kbR (memR κ) κ) W) u) := fun hm => app_lam hm
  refine ⟨lam omega fun m => ur (FinSeq κ) l (app U m) (lam (FinSeq κ) fun u => app (wrk (kbR (memR κ) κ) W) u), isFn_lam _, fun m hm => ?_⟩
  have hsm := succ_mem_omega hm
  rw [ha hm, ha hsm, h.ur_mem_jj_iff hU hm hf hf]
  refine ⟨(hU m hm).ur_mem_jO hf, (h.ult _ hsm).1.sep_of (h.sep_mem hB hsm) (by prove_def) fun u hu => ?_⟩
  obtain ⟨hu, hd, h1⟩ := (mem_sep).1 hu
  have hmu : m ⊆ succ m := fun z hz => mem_succ.2 (.inl hz)
  have hru := rst_mem_FinSeq_of_mem_omega hu hm
  have hrd : dom (rst u m) = m := ((mem_FinSeq_dom hu).2.rst (hd ▸ hmu)).dom_eq
  have hW1 : u ∈ W := hW.2 ⟨hu, by rwa [hd]⟩
  have hW2 : rst u m ∈ W := hW.2 ⟨hru, fun k hk => by
    rw [hrd] at hk
    rw [rst_rst (((isOrd_of_mem_omega (mem_omega_subset hsm k hk)).mem_succ_iff (isOrd_of_mem_omega hm)).1 hk)]
    exact h1 k (mem_succ.2 (.inl hk))⟩
  rw [app_lam hu, app_lam hru, hwo.wrk_mem_iff hW1 hW2, opair_mem_kbR]
  exact ⟨hu, hru, m, hd ▸ mem_succ.2 (.inr rfl), (rst_rst (Subset.refl m)).symm, .inl hrd.symm⟩

end Towers

/-! ### Uniform witnesses -/

section Witnesses

variable {S A : V}

/-- `S` is a subtree of the domain of the system `ν`, and `A` assigns to each `u` in `S` a set in `ν_u` of sequences of the same length, such that no infinite branch `y` of `S` has a thread
through the sets `A_{y ↾ m}`. -/
structure IsWit (κ ν S A : V) : Prop where
  sub : S ⊆ dom ν
  restr : ∀ s, s ∈ S → ∀ k, k ∈ dom s → rst s k ∈ S
  mem : ∀ s, s ∈ S → app A s ∈ app ν s
  len : ∀ s, s ∈ S → ∀ t, t ∈ app A s → dom t = dom s
  wf : ¬ ∃ y t, IsFunc y omega omega ∧ IsFunc t omega κ ∧ ∀ m, m ∈ (omega : V) → rst y m ∈ S ∧ rst t m ∈ app A (rst y m)

/-- **Uniform witnesses.** Let `S` be a subtree of the domain of a system `ν` with support `κ ∈ Θ`, such that the tower of `ν` along each infinite branch of `S` is not countably complete. Under AD
there are sets `A_u ∈ ν_u` for `u ∈ S`, such that no branch of `S` has a thread through these sets. -/
theorem AD.exists_isWit (h : AD V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hν : IsSys κ ν) (hS : S ⊆ dom ν) (hSr : ∀ s, s ∈ S → ∀ k, k ∈ dom s → rst s k ∈ S)
    (hc : ∀ y, y ∈ Rl V → (∀ m, m ∈ (omega : V) → rst y m ∈ S) → ¬ CC (lam omega fun m => app ν (rst y m))) : ∃ A, IsWit κ ν S A := by
  obtain ⟨g, hg, hg1⟩ := h.isImR_power_FinSeq hθ hκ
  have hκO := hθ.isOrd.mem hκ
  let Ad : V → V → V := fun d u => sep (FinSeq κ) fun t => dom t = dom u ∧ ∀ x, x ∈ Rl V → Dg x d → app g x ∈ app ν u → t ∈ app g x
  have hAd : DT fun c : Fin 2 → V => Ad (c 0) (c 1) := by prove_def
  have hAd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => Ad (f c) (g c) := fun {_ f g} hf hg => hAd.subst (t := ![f, g]) fun i => by fin_cases i <;> assumption
  have hAm : ∀ {d u t}, t ∈ Ad d u ↔ t ∈ FinSeq κ ∧ dom t = dom u ∧ ∀ x, x ∈ Rl V → Dg x d → app g x ∈ app ν u → t ∈ app g x := mem_sep
  have hAU : ∀ d, d ∈ Rl V → ∀ u, u ∈ S → Ad d u ∈ app ν u := fun d hd u hu => by
    obtain ⟨h1, h2⟩ := hν.ult u (hS u hu)
    have hI : ∀ x, x ∈ sep (Rl V) (fun x => Dg x d ∧ app g x ∈ app ν u) ↔ x ∈ Rl V ∧ Dg x d ∧ app g x ∈ app ν u := fun x => mem_sep
    refine h1.sep_of (h1.inter _ _ h2 (h.ult_inter (F := g) h1 (I := sep (Rl V) fun x => Dg x d ∧ app g x ∈ app ν u)
      ((leC_of_subset fun x hx => (mem_sep).2 ⟨((hI x).1 hx).1, ((hI x).1 hx).2.1⟩).trans (Dg.countable d)) fun x hx => ((hI x).1 hx).2.2)) (by prove_def) fun t ht => ?_
    obtain ⟨h3, h4⟩ := mem_inter.1 ht
    exact ⟨((mem_sep).1 h3).2, fun x hx h5 h6 => ((mem_sep).1 h4).2 x ((hI x).2 ⟨hx, h5, h6⟩)⟩
  have hinv : ∀ {d d'}, Dg d d' → Dg d' d → Ad d = Ad d' := fun h1 h2 => funext fun u => SetModel.ext fun t => by
    rw [hAm, hAm]
    exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => imp_congr_left ⟨fun h3 => h3.trans h1, fun h3 => h3.trans h2⟩
  by_contra hcon
  have hbad : ∀ d, d ∈ Rl V → ∃ y t, IsFunc y omega omega ∧ IsFunc t omega κ ∧ ∀ m, m ∈ (omega : V) → rst y m ∈ S ∧ rst t m ∈ Ad d (rst y m) := fun d hd => by
    by_contra h1
    have h2 : ∀ {u}, u ∈ S → app (lam S (Ad d)) u = Ad d u := fun hu => app_lam hu (by prove_def)
    refine hcon ⟨lam S (Ad d), hS, hSr, fun u hu => by rw [h2 hu]; exact hAU d hd u hu, fun u hu t ht => ?_, fun ⟨y, t, hy, ht, h3⟩ => h1 ⟨y, t, hy, ht, fun m hm => ?_⟩⟩
    · rw [h2 hu] at ht; exact (hAm.1 ht).2.1
    · obtain ⟨h4, h5⟩ := h3 m hm
      rw [h2 h4] at h5; exact ⟨h4, h5⟩
  -- the leftmost branch of the tree of the pairs
  let T : V → V := fun d => sep (FinSeq (prod omega κ)) fun s => lam (dom s) (fun i => pfst (app s i)) ∈ S ∧ lam (dom s) (fun i => psnd (app s i)) ∈ Ad d (lam (dom s) fun i => pfst (app s i))
  have hTd : DT fun c : Fin 1 → V => T (c 0) := by prove_def
  have hTd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => T (f c) := fun hf => hTd.subst (t := fun _ => _) fun _ => hf
  have hTm : ∀ {d s}, s ∈ T d ↔ s ∈ FinSeq (prod omega κ) ∧ lam (dom s) (fun i => pfst (app s i)) ∈ S ∧ lam (dom s) (fun i => psnd (app s i)) ∈ Ad d (lam (dom s) fun i => pfst (app s i)) :=
    mem_sep
  have hpr : ∀ {z m}, IsFunc z omega (prod omega κ) → m ∈ (omega : V) →
      lam (dom (rst z m)) (fun i => pfst (app (rst z m) i)) = rst (lam omega fun i => pfst (app z i)) m ∧
        lam (dom (rst z m)) (fun i => psnd (app (rst z m) i)) = rst (lam omega fun i => psnd (app z i)) m := fun {z m} hz hm => by
    have hmω := mem_omega_subset hm
    rw [(hz.rst hmω).dom_eq]
    refine ⟨(isFn_lam _).ext ((isFn_lam _).rst hmω) fun i hi => ?_, (isFn_lam _).ext ((isFn_lam _).rst hmω) fun i hi => ?_⟩ <;>
      rw [app_lam hi, (isFn_lam (omega : V)).app_rst hmω hi, app_lam (hmω i hi), hz.app_rst hmω hi]
  have hR := isWellOn_lexR (isWellOn_memR (isOrd_omega (V := V))) (isWellOn_memR hκO)
  let L : V → V := fun d => leftmost (lexR (memR omega) omega (memR κ) κ) (prod omega κ) (T d)
  have hLd : DT fun c : Fin 1 → V => L (c 0) := .leftmost (by prove_def) (by prove_def) (hTd' (.var 0))
  have hLd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => L (f c) := fun hf => hLd.subst (t := fun _ => _) fun _ => hf
  have hL : ∀ d, d ∈ Rl V → IsFunc (L d) omega (prod omega κ) ∧ ∀ m, m ∈ (omega : V) →
      rst (lam omega fun i => pfst (app (L d) i)) m ∈ S ∧ rst (lam omega fun i => psnd (app (L d) i)) m ∈ Ad d (rst (lam omega fun i => pfst (app (L d) i)) m) := fun d hd => by
    obtain ⟨y, t, hy, ht, h1⟩ := hbad d hd
    have hz : IsFunc (lam omega fun i => opair (app y i) (app t i)) omega (prod omega κ) := (isFn_lam _).isFunc fun i hi => by
      rw [app_lam hi]; exact opair_mem_prod.2 ⟨hy.app_mem hi, ht.app_mem hi⟩
    have h2 := (exists_leftmost hR (T := T d) ⟨_, hz, fun m hm => ?_⟩).1
    · refine ⟨h2.1, fun m hm => ?_⟩
      have h3 := (hTm.1 (h2.2 m hm)).2
      rwa [(hpr h2.1 hm).1, (hpr h2.1 hm).2] at h3
    · refine hTm.2 ⟨hz.rst_mem_FinSeq hm, ?_⟩
      rw [(hpr hz hm).1, (hpr hz hm).2, show lam omega (fun i => pfst (app (lam omega fun i => opair (app y i) (app t i)) i)) = y from
        (isFn_lam _).ext hy.isFn fun i hi => by rw [app_lam hi, app_lam hi, pfst_opair],
        show lam omega (fun i => psnd (app (lam omega fun i => opair (app y i) (app t i)) i)) = t from
        (isFn_lam _).ext ht.isFn fun i hi => by rw [app_lam hi, app_lam hi, psnd_opair] ]
      exact h1 m hm
  -- its first component is constant on a cone
  have hy1 : ∀ d, d ∈ Rl V → lam omega (fun i => pfst (app (L d) i)) ∈ Rl V := fun d hd => mem_Rl.2 ((isFn_lam _).isFunc fun i hi => by
    obtain ⟨a, b, ha, -, h1⟩ := mem_prod.1 ((hL d hd).1.app_mem hi)
    rw [app_lam hi, h1, pfst_opair]; exact ha)
  have ht1 : ∀ d, d ∈ Rl V → IsFunc (lam omega fun i => psnd (app (L d) i)) omega κ := fun d hd => (isFn_lam _).isFunc fun i hi => by
    obtain ⟨a, b, -, hb, h1⟩ := mem_prod.1 ((hL d hd).1.app_mem hi)
    rw [app_lam hi, h1, psnd_opair]; exact hb
  obtain ⟨y, hy, h1⟩ := h.cn_const_Rl isDegree_Dg (F := fun d => lam omega fun i => pfst (app (L d) i)) (.of_forall hy1) fun d d' _ _ h1 h2 => by
    have h3 : T d = T d' := by simp only [T, hinv h1 h2]
    simp only [L, h3]
  obtain ⟨d₀, hd₀, h2⟩ := Cn.exists isDegree_Dg h1
  have hyS : ∀ m, m ∈ (omega : V) → rst y m ∈ S := fun m hm => h2 ▸ ((hL d₀ hd₀).2 m hm).1
  have h3 := hc y hy hyS
  rw [(hν.isCohSeq (mem_Rl.1 hy) fun m hm => hS _ (hyS m hm)).cc_iff] at h3
  push Not at h3
  obtain ⟨B, hB, h3⟩ := h3
  obtain ⟨b, hb, h4⟩ := h.exists_seq (P := fun m x => app g x = app B m) fun m hm => by
    have h4 := hB m hm
    rw [app_lam hm] at h4
    exact hg1 _ (mem_power.2 ((hν.ult _ (hS _ (hyS m hm))).1.sub _ h4))
  obtain ⟨r, hr, h5⟩ := isDegree_Dg.exists_bound hb
  obtain ⟨d, hd, h6, h7⟩ := Cn.exists isDegree_Dg (Cn.and isDegree_Dg h1 (cn_cone hr))
  obtain ⟨m, hm, h8⟩ := h3 _ (ht1 d hd)
  have h9 := ((hL d hd).2 m hm).2
  rw [h6] at h9
  refine h8 ?_
  rw [← h4 m hm]
  refine (hAm.1 h9).2.2 _ (hb.app_mem hm) ((h5 m hm).trans h7) ?_
  have h10 := hB m hm
  rwa [app_lam hm, ← h4 m hm] at h10

/-- A finite intersection of sets of an ultrafilter is in the ultrafilter. -/
theorem IsUltOn.sep_forall_mem {N : V} (h : IsUltOn Z U) (hN : N ∈ (omega : V)) {P : V → V → Prop} (hP : DP fun c : Fin 2 → V => P (c 0) (c 1))
    (h1 : ∀ m, m ∈ N → sep Z (P m) ∈ U) : sep Z (fun u => ∀ m, m ∈ N → P m u) ∈ U := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hP hf hg
  refine omega_induction (P := fun N => (∀ m, m ∈ N → sep Z (P m) ∈ U) → sep Z (fun u => ∀ m, m ∈ N → P m u) ∈ U) (by prove_def)
    (fun _ => h.sep_of h.top_mem (by prove_def) fun u _ m hm => (notMem_empty m hm).elim) (fun N hN ih h1 => ?_) hN h1
  refine h.sep_of (h.inter _ _ (ih fun m hm => h1 m (mem_succ.2 (.inl hm))) (h1 N (mem_succ.2 (.inr rfl)))) (by prove_def) fun u hu m hm => ?_
  obtain ⟨h2, h3⟩ := mem_inter.1 hu
  rcases mem_succ.1 hm with hm | rfl
  · exact ((mem_sep).1 h2).2 m hm
  · exact ((mem_sep).1 h3).2

theorem rst_dom_self {D s : V} (hs : s ∈ FinSeq D) : rst s (dom s) = s := (mem_FinSeq_dom hs).2.rst_self

/-- For a node `s` of a system and `k ≤ |s|`, the ultrafilter at `s` projects to the ultrafilter at `s ↾ k`. -/
theorem IsSys.coh_le (hν : IsSys κ ν) {s X : V} (hs : s ∈ dom ν) (hk : k ∈ succ (dom s)) (hX : X ∈ app ν (rst s k)) :
    sep (FinSeq κ) (fun u => rst u k ∈ X) ∈ app ν s := by
  rcases mem_succ.1 hk with hk | rfl
  · exact hν.coh s hs k hk X hX
  · rw [rst_dom_self (hν.mem_FinSeq hs)] at hX
    obtain ⟨h1, h2⟩ := hν.ult s hs
    refine h1.sep_of (h1.inter _ _ h2 hX) (by prove_def) fun u hu => ?_
    obtain ⟨h3, h4⟩ := mem_inter.1 hu
    obtain ⟨h3, h5⟩ := (mem_sep).1 h3
    rwa [← h5, rst_dom_self h3]

/-- The tree of the pairs `(u, t)` with `u ∈ S` and `t ↾ m ∈ A_{u ↾ m}` for all `m ≤ |u| = |t|`. -/
noncomputable def wT (κ S A : V) : V := sep (seqP κ) fun p => pfst p ∈ S ∧ ∀ m, m ∈ succ (dom (pfst p)) → rst (psnd p) m ∈ app A (rst (pfst p) m)

@[defn] protected theorem DT.wT {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => wT (f c) (g c) (h c) := by
  unfold SetModel.wT; prove_def

variable {u t : V}

theorem opair_mem_wT : opair u t ∈ wT κ S A ↔ opair u t ∈ seqP κ ∧ u ∈ S ∧ ∀ m, m ∈ succ (dom u) → rst t m ∈ app A (rst u m) := by
  rw [wT, mem_sep, pfst_opair, psnd_opair]

theorem wT_subset : wT κ S A ⊆ seqP κ := fun _ hp => ((mem_sep).1 hp).1

theorem seqP_leC (hκ : IsOrd κ) (hω : omega ⊆ κ) : seqP κ ≼ᶜ κ :=
  (leC_of_subset fun p hp => by
    obtain ⟨u, t, hu, ht, -, rfl⟩ := mem_seqP.1 hp
    exact opair_mem_prod.2 ⟨FinSeq_mono hω u hu, ht⟩).trans ((prod_leC (FinSeq_leC_ord hκ hω) (FinSeq_leC_ord hκ hω)).trans (square_leC_ord hκ hω))

/-- A proper extension is before the pair that it extends. -/
theorem rst_mem_bkR (h : opair u t ∈ seqP κ) (hk : k ∈ dom u) :
    opair (rst u k) (rst t k) ∈ seqP κ ∧ dom (rst u k) = k ∧ opair (opair u t) (opair (rst u k) (rst t k)) ∈ bkR κ := by
  obtain ⟨hu, ht, h1⟩ := opair_mem_seqP.1 h
  have hdo := (mem_FinSeq_dom hu).1
  have hkω := isOrd_omega.trans hk hdo
  have hks := (isOrd_of_mem_omega hdo).1 k hk
  have h2 : dom (rst u k) = k := ((mem_FinSeq_dom hu).2.rst hks).dom_eq
  have h3 : opair (rst u k) (rst t k) ∈ seqP κ := opair_mem_seqP.2 ⟨rst_mem_FinSeq_of_mem_omega hu hkω, rst_mem_FinSeq_of_mem_omega ht hkω, by
    rw [h2, ((mem_FinSeq_dom ht).2.rst (h1 ▸ hks)).dom_eq]⟩
  exact ⟨h3, h2, opair_mem_bkR.2 ⟨h, h3, .inl (by rw [h2]; exact ⟨hk, rfl, rfl⟩)⟩⟩

namespace IsWit

variable (hA : IsWit κ ν S A)

include hA

theorem rst_mem (hν : IsSys κ ν) (hu : u ∈ S) (hk : k ∈ succ (dom u)) : rst u k ∈ S := by
  rcases mem_succ.1 hk with hk | rfl
  · exact hA.restr u hu k hk
  · rwa [rst_dom_self (hν.mem_FinSeq (hA.sub u hu))]

/-- The tree of a witness has no infinite branch, so the Brouwer–Kleene order well-orders it. -/
theorem isWellOn_wT (hν : IsSys κ ν) (hκ : IsOrd κ) : IsWellOn (bkR κ) (wT κ S A) := isWellOn_bkR hκ wT_subset fun ⟨y, z, hy, hz, h1⟩ => by
  refine hA.wf ⟨y, z, hy, hz, fun m hm => ?_⟩
  obtain ⟨u, t, hut, hmu, h2, h3⟩ := h1 m hm
  obtain ⟨h4, hu, h5⟩ := opair_mem_wT.1 hut
  have hms : m ∈ succ (dom u) := ((isOrd_of_mem_omega hm).mem_succ_iff (isOrd_of_mem_omega (mem_FinSeq_dom (opair_mem_seqP.1 h4).1).1)).2 hmu
  rw [← h2, ← h3]
  exact ⟨hA.rst_mem hν hu hms, h5 m hms⟩

/-- The sections of the tree of a witness are in the ultrafilters. -/
theorem wT_section_mem (hν : IsSys κ ν) (hu : u ∈ S) : sep (FinSeq κ) (fun t => opair u t ∈ wT κ S A) ∈ app ν u := by
  have hud := hA.sub u hu
  obtain ⟨h1, h2⟩ := hν.ult u hud
  have huF := hν.mem_FinSeq hud
  refine h1.sep_of (h1.inter _ _ h2 (h1.sep_forall_mem (succ_mem_omega (mem_FinSeq_dom huF).1) (P := fun m t => rst t m ∈ app A (rst u m)) (by prove_def) fun m hm =>
    hν.coh_le hud hm (hA.mem _ (hA.rst_mem hν hu hm)))) (by prove_def) fun t ht => ?_
  obtain ⟨h3, h4⟩ := mem_inter.1 ht
  obtain ⟨h3, h5⟩ := (mem_sep).1 h3
  exact opair_mem_wT.2 ⟨opair_mem_seqP.2 ⟨huF, h3, h5.symm⟩, hu, ((mem_sep).1 h4).2⟩

/-- The tree of a witness is closed under restrictions. -/
theorem rst_mem_wT (h : opair u t ∈ wT κ S A) (hk : k ∈ dom u) : opair (rst u k) (rst t k) ∈ wT κ S A := by
  obtain ⟨h1, hu, h2⟩ := opair_mem_wT.1 h
  obtain ⟨h3, h4, -⟩ := rst_mem_bkR h1 hk
  have hdo := (mem_FinSeq_dom (opair_mem_seqP.1 h1).1).1
  have hkO := isOrd_of_mem_omega (isOrd_omega.trans hk hdo)
  refine opair_mem_wT.2 ⟨h3, hA.restr u hu k hk, fun m hm => ?_⟩
  rw [h4] at hm
  have hmk := (hkO.succ.mem hm |>.mem_succ_iff hkO).1 hm
  rw [rst_rst hmk, rst_rst hmk]
  exact h2 m (mem_succ.2 (.inl ((hkO.succ.mem hm).mem_of_subset_of_mem (isOrd_of_mem_omega hdo) hmk hk)))

/-- **Ranks.** For a witness there are represented ordinals `π(u)`, `u ∈ S`, that descend along proper extensions: `π(u)` is below the image of `π(u ↾ k)` for `k < |u|`. -/
theorem exists_ranks (hν : IsSys κ ν) (hκ : IsOrd κ) (hω : omega ⊆ κ) (hl : IsCard l) (hκl : κ ∈ l) (hU : ∀ u, u ∈ S → IsUlp (FinSeq κ) l (app ν u)) :
    ∃ π, IsFn π S ∧ ∀ u, u ∈ S → app π u ∈ jO (FinSeq κ) l (app ν u) ∧
      ∀ k, k ∈ dom u → app π u ∈ jj (FinSeq κ) l (app ν (rst u k)) (app ν u) k (app π (rst u k)) := by
  have hwo := hA.isWellOn_wT hν hκ
  have hf : ∀ u, lam (FinSeq κ) (fun t => app (wrk (bkR κ) (wT κ S A)) (opair u t)) ∈ funcs (FinSeq κ) l := fun u =>
    lam_wrk_mem_funcs hwo hl (hl.1.trans (hω _ empty_mem_omega) hκl) ⟨κ, hκl, (leC_of_subset wT_subset).trans (seqP_leC hκ hω)⟩ (FinSeq κ)
  have h1 : ∀ {u}, u ∈ S → app (lam S fun u => ur (FinSeq κ) l (app ν u) (lam (FinSeq κ) fun t => app (wrk (bkR κ) (wT κ S A)) (opair u t))) u =
      ur (FinSeq κ) l (app ν u) (lam (FinSeq κ) fun t => app (wrk (bkR κ) (wT κ S A)) (opair u t)) := fun hu => app_lam hu
  refine ⟨lam S fun u => ur (FinSeq κ) l (app ν u) (lam (FinSeq κ) fun t => app (wrk (bkR κ) (wT κ S A)) (opair u t)), isFn_lam _, fun u hu => ?_⟩
  refine ⟨by rw [h1 hu]; exact (hU u hu).ur_mem_jO (hf u), fun k hk => ?_⟩
  have hr := hA.restr u hu k hk
  have hkω := isOrd_omega.trans hk (mem_FinSeq_dom (hν.mem_FinSeq (hA.sub u hu))).1
  rw [h1 hu, h1 hr, (hU _ hr).ur_mem_jj_iff (hU u hu) (fun _ ht => rst_mem_FinSeq_of_mem_omega ht hkω) (hν.coh u (hA.sub u hu) k hk) (hf _) (hf _)]
  refine (hU u hu).ult.sep_of (hA.wT_section_mem hν hu) (by prove_def) fun t ht => ?_
  obtain ⟨ht, h2⟩ := (mem_sep).1 ht
  rw [app_lam ht, app_lam (rst_mem_FinSeq_of_mem_omega ht hkω), hwo.wrk_mem_iff h2 (hA.rst_mem_wT h2 hk)]
  exact (rst_mem_bkR (wT_subset _ h2) hk).2.2

end IsWit

/-- **Descending ordinals for the branches of a tree.** Let `S` be a subtree of the domain of a system with support `κ`, such that the tower along each infinite branch of `S` is not countably
complete. For a cardinal `l` above `κ` there are represented ordinals `π(u)`, `u ∈ S`, such that `π(u)` is below the image of `π(u ↾ k)` for `k < |u|`. -/
theorem AD.exists_ranks (h : AD V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hω : omega ⊆ κ) (hν : IsSys κ ν) (hl : IsCard l) (hκl : κ ∈ l) (hD : DCon (funcs (FinSeq κ) l))
    (hS : S ⊆ dom ν) (hSr : ∀ s, s ∈ S → ∀ k, k ∈ dom s → rst s k ∈ S)
    (hc : ∀ y, y ∈ Rl V → (∀ m, m ∈ (omega : V) → rst y m ∈ S) → ¬ CC (lam omega fun m => app ν (rst y m))) :
    ∃ π, IsFn π S ∧ ∀ u, u ∈ S → app π u ∈ jO (FinSeq κ) l (app ν u) ∧
      ∀ k, k ∈ dom u → app π u ∈ jj (FinSeq κ) l (app ν (rst u k)) (app ν u) k (app π (rst u k)) := by
  obtain ⟨A, hA⟩ := h.exists_isWit hθ hκ hν hS hSr hc
  exact hA.exists_ranks hν (hθ.isOrd.mem hκ) hω hl hκl fun u hu => h.isUlp (hν.ult u (hS u hu)).1 hl.1 hD

end Witnesses

end SetModel
