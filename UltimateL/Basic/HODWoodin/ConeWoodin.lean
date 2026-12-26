module

public import UltimateL.Basic.HODWoodin.ConeExtender

/-!
# The cardinal successor of the reals of a degree is a Woodin cardinal

`V` is a model of ZF and AD, `q` is a finite sequence of `Y`-degrees, `Θ_d` is the cardinal successor of the reals of the model `H_d` of the degree `d`, and `K_p` is
the model of the sets that are hereditarily ordinal definable from `Y` and `p = q ⌢ d`.

## The proof

Suppose that `Θ_d` is not a Woodin cardinal of `K_p`, for a cone. The first counterexamples form a family of sets `A_d ∈ K_p`, `A_d ⊆ V_Θ`. Let `κ_d` be the ordinal
of the reflection function for the structure with the predicate `A_d`. Some ordinal below `Θ_d` has no witness for `A_d` and `κ_d`. By `exists_cof_clT` there is a
first element `λ_d` of the closed unbounded set `clT Θ_d t_d` that is above such an ordinal, above `κ_d`, and of uncountable cofinality in `K_p`. The extender of the
reflection function with the support `V_λ` belongs to `K_p`, and it agrees with `A_d` on `V_λ` (`AD.cn_isExtender`). By `isWoodinB_witness` it gives a witness for
each ordinal below `λ_d`, a contradiction.

## Main results

* `CnWoodin Y`: for each `q` and for a cone of degrees `d`, `Θ_d` is a Woodin cardinal of `K_p` with bounded witnesses.
* `AD.cone_woodin`: `CnWoodin Y` holds under AD.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 5.
-/

@[expose] public section

namespace SetModel

universe u

/-! ### Limit points of uncountable cofinality -/

section Club

variable {V : Type u} [L.Structure V]

/-- A closed unbounded set `C` of ordinals below an inaccessible cardinal has a limit point of uncountable cofinality above each ordinal. -/
theorem exists_cof_closed [IsZFC V] {Θ C β : V} (hΘ : IsInacc Θ) (hu : ∀ β, β ∈ Θ → ∃ γ, γ ∈ C ∧ β ∈ γ) (hC : C ⊆ Θ)
    (hc : ∀ γ, γ ∈ Θ → (∃ β, β ∈ γ) → (∀ β, β ∈ γ → ∃ δ, δ ∈ C ∧ β ∈ δ ∧ δ ∈ γ) → γ ∈ C) (hβ : β ∈ Θ) :
    ∃ l, l ∈ C ∧ β ∈ l ∧ ∀ f, IsFunc f omega l → ∃ ξ, ξ ∈ l ∧ ∀ i, i ∈ (omega : V) → app f i ∈ ξ := by
  have hO : IsOrd Θ := hΘ.1.1.1
  have hs := hΘ.smallCard
  obtain ⟨μ, hμ, hμ'⟩ := exists_succCard (V := V) (.refl omega)
  have hμΘ : μ ∈ Θ := (hμ.isOrd.mem_or_subset hO).resolve_right fun h => by
    obtain ⟨c, hc, h1⟩ := hΘ.2.2 _ hΘ.2.1
    exact not_power_leC omega (h1.trans ((hμ' c).1 (h _ hc)).2)
  let D : V → V := fun ξ => sep C fun γ => β ∈ γ ∧ γ ∈ ξ
  have hD : ∀ {ξ γ}, γ ∈ D ξ ↔ γ ∈ C ∧ β ∈ γ ∧ γ ∈ ξ := mem_sep
  have hsz : ∀ x : V, ¬ μ ≼ᶜ x → SizeLt x μ := fun x hx => by
    obtain ⟨c, hc, h1, h2⟩ := exists_card x
    rcases hc.1.mem_or_subset hμ.isOrd with h3 | h3
    · exact ⟨c, h3, h1⟩
    · exact (hx ((leC_of_subset h3).trans h2)).elim
  have hsz' : ∀ x : V, SizeLt x μ → ¬ μ ≼ᶜ x := fun x ⟨c, hc, h1⟩ h2 => mem_irrefl μ ((hμ' μ).2 ⟨hμ.isOrd, h2.trans (h1.trans ((hμ' c).1 hc).2)⟩)
  -- some ordinal below `Θ` has uncountably many elements of `C` below it
  have h1 : μ ≼ᶜ D Θ := by
    by_contra h2
    have h3 : SizeLt (D Θ) Θ := ⟨μ, hμΘ, (leC_total _ _).resolve_right h2⟩
    obtain ⟨ξ, hξ, h4⟩ := hs.bounded h3 (F := fun x => x) (.var 0) fun x hx => (hD.1 hx).2.2
    obtain ⟨γ, hγ, h5⟩ := hu _ (hO.union_mem hξ hβ)
    have h6 := hO.mem (hC _ hγ)
    have h7 : ∀ x, x ∈ Θ → x ⊆ ξ ∪ β → x ∈ γ := fun x hx hx' => (hO.mem hx).mem_of_subset_of_mem h6 hx' h5
    exact mem_irrefl γ (h6.trans (h4 γ (hD.2 ⟨hγ, h7 β hβ fun z hz => mem_union.2 (.inr hz), hC _ hγ⟩)) (h7 ξ hξ fun z hz => mem_union.2 (.inl hz)))
  obtain ⟨ξ, hξ, h2⟩ : ∃ ξ, ξ ∈ Θ ∧ μ ≼ᶜ D ξ := by
    obtain ⟨i, hi, hinj⟩ := h1
    obtain ⟨ξ, hξ, h2⟩ := hs.bounded (a := μ) ⟨μ, hμΘ, .refl _⟩ (F := app i) (by prove_def) fun x hx => (hD.1 (hi.app_mem hx)).2.2
    exact ⟨ξ, hξ, leC_of (F := app i) (fun x hx => let h3 := hD.1 (hi.app_mem hx); hD.2 ⟨h3.1, h3.2.1, h2 x hx⟩) hinj⟩
  obtain ⟨l, hlO, hlξ, h3, h4⟩ : ∃ l, IsOrd l ∧ l ⊆ ξ ∧ μ ≼ᶜ D l ∧ ∀ η, η ∈ l → ¬ μ ≼ᶜ D η := by
    obtain ⟨h3, h4, h5⟩ := lst_spec (P := fun ξ => μ ≼ᶜ D ξ) (hO.mem hξ) h2
    exact ⟨_, h3, lst_subset (P := fun ξ => μ ≼ᶜ D ξ) (hO.mem hξ) h2, h4, h5⟩
  have hlΘ : l ∈ Θ := hlO.mem_of_subset_of_mem hO hlξ hξ
  -- `l` is a limit of elements of `C`
  have h5 : ∀ η, η ∈ l → ∃ δ, δ ∈ D l ∧ η ∈ δ := fun η hη => by
    by_contra hno
    refine hsz' _ (SmallCard.subset (y := D η ∪ upair η η) (fun δ hδ => ?_) (hμ.union (hsz _ (h4 η hη)) (hμ.singleton η))) h3
    obtain ⟨h6, h7, h8⟩ := hD.1 hδ
    have h9 : δ ⊆ η := ((hlO.mem h8).mem_or_subset (hlO.mem hη)).elim (fun h => (hlO.mem hη).1 _ h) fun h =>
      (((hlO.mem hη).subset_iff (hlO.mem h8)).1 h).elim (fun h => (hno ⟨δ, hδ, h⟩).elim) fun h => h ▸ Subset.refl _
    rcases ((hlO.mem h8).subset_iff (hlO.mem hη)).1 h9 with h10 | rfl
    · exact mem_union.2 (.inl (hD.2 ⟨h6, h7, h10⟩))
    · exact mem_union.2 (.inr (mem_upair.2 (.inl rfl)))
  have h6 : β ∈ l := by
    obtain ⟨i, hi, -⟩ := h3
    obtain ⟨-, h6, h7⟩ := hD.1 (hi.app_mem hμ.2.1)
    exact hlO.trans h6 h7
  refine ⟨l, hc l hlΘ ⟨β, h6⟩ fun η hη => let ⟨δ, h7, h8⟩ := h5 η hη; ⟨δ, (hD.1 h7).1, h8, (hD.1 h7).2.2⟩, h6, fun f hf => ?_⟩
  by_contra hno
  refine hsz' _ (SmallCard.subset (y := bigU omega fun i => D (succ (app f i))) (fun δ hδ => ?_) (hμ.bigU hμ.omega_lt (by prove_def) fun i hi => ?_)) h3
  · obtain ⟨h7, h8, h9⟩ := hD.1 hδ
    obtain ⟨i, hi, h10⟩ : ∃ i, i ∈ (omega : V) ∧ app f i ∉ δ := by
      by_contra h10
      exact hno ⟨δ, h9, fun i hi => by_contra fun h11 => h10 ⟨i, hi, h11⟩⟩
    refine (mem_bigU).2 ⟨i, hi, hD.2 ⟨h7, h8, ((hlO.mem h9).mem_succ_iff (hlO.mem (hf.app_mem hi))).2 ?_⟩⟩
    exact ((hlO.mem (hf.app_mem hi)).mem_or_subset (hlO.mem h9)).resolve_left h10
  · refine hsz _ (h4 _ ?_)
    obtain ⟨δ, h7, h8⟩ := h5 _ (hf.app_mem hi)
    have h9 := (hD.1 h7).2.2
    exact (hlO.mem (hf.app_mem hi)).succ.mem_of_subset_of_mem hlO (fun z hz => (mem_succ.1 hz).elim (fun h => (hlO.mem h9).trans h h8) fun h => h ▸ h8) h9

/-- Above each ordinal below `Θ` there is an ordinal `γ` of uncountable cofinality such that `t` maps `γ` onto `V_γ`. -/
theorem exists_cof_clT [IsZFC V] {Θ t β : V} (hΘ : IsInacc Θ) (ht : IsOnto t Θ (Vs Θ)) (hβ : β ∈ Θ) :
    ∃ l, l ∈ clT Θ t ∧ β ∈ l ∧ ∀ f, IsFunc f omega l → ∃ ξ, ξ ∈ l ∧ ∀ i, i ∈ (omega : V) → app f i ∈ ξ :=
  exists_cof_closed hΘ (fun _ h => exists_clT hΘ ht h) (fun _ h => (mem_clT.1 h).1) (fun _ hγ h0 h => clT_closed hΘ.1.1.1 hγ h0 fun β hβ =>
    let ⟨δ, h1, h2, h3⟩ := h β hβ; ⟨δ, h1, h2, (hΘ.1.1.1.mem hγ).1 _ h3⟩) hβ

end Club

variable {V : Type u} [L.Structure V] [IsZF V] {Y : V}

/-- **`Θ_d` is a Woodin cardinal of `K_p`**, for `p = q ⌢ d` and a cone. -/
def CnWoodin (Y : V) : Prop := ∀ q, q ∈ FinSeq (𝔻 Y) →
  Cn (DY Y) fun x => relP (HD (opair Y (snoc q (dgr Y x)))) (fun _ (c : Fin 1 → _) => IsWoodinB (c 0)) ![ThD Y (dgr Y x)]

/-- The set `c 1` is a counterexample to the Woodin property of `Θ = c 0`: a subset of `V_Θ` such that each `κ ∈ Θ` has an ordinal below `Θ` without a witness. -/
def NoWit (A : ZModel.{u}) (c : Fin 2 → A) : Prop := c 1 ⊆ Vs (c 0) ∧ ¬ ∃ κ, κ ∈ c 0 ∧ ∀ l, l ∈ c 0 → HasWitB (c 0) (c 1) κ l

theorem UP.noWit : UP NoWit.{u} := by unfold NoWit HasWitB; prove_up

/-- The ordinal `c 4` is an element of `c 3` of uncountable cofinality, above `κ = c 2` and above an ordinal without a witness for `Θ = c 0`, `A = c 1` and `κ`. -/
def SuppW (A : ZModel.{u}) (c : Fin 5 → A) : Prop := c 4 ∈ c 3 ∧ c 2 ∈ c 4 ∧ (∀ f, IsFunc f omega (c 4) → ∃ ξ, ξ ∈ c 4 ∧ ∀ i, i ∈ (omega : A) → app f i ∈ ξ) ∧
  ∃ l, l ∈ c 4 ∧ ¬ HasWitB (c 0) (c 1) (c 2) l

theorem UP.suppW : UP SuppW.{u} := by unfold SuppW HasWitB; prove_up

/-- The support of the extender: the first ordinal with the property `SuppW`. -/
noncomputable def suD (Y p d a : V) : V := lst fun l => relP (HD (opair Y p)) SuppW ![ThD Y d, a, kpD Y p d a, clD Y p d, l]

@[defn] protected theorem DT.suD {n : ℕ} {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => suD (f₁ c) (f₂ c) (f₃ c) (f₄ c) := .lst (.relP_HD UP.suppW (by prove_def) (by prove_def))

/-- The support of the extender exists. -/
theorem GdDeg.suppW_suD {p d a : V} (g : GdDeg Y p d a) (h : relP (HD (opair Y p)) NoWit ![ThD Y d, a]) :
    relP (HD (opair Y p)) SuppW ![ThD Y d, a, kpD Y p d a, clD Y p d, suD Y p d a] := by
  have h1 : NoWit ⟨HM (opair Y p)⟩ ![g.eΘ, g.eA] := (relP_iff _ fun i => by fin_cases i <;> rfl).1 h
  obtain ⟨-, -, hκ⟩ := g.lim_eκ
  obtain ⟨l, hl, h2⟩ : ∃ l, l ∈ g.eΘ ∧ ¬ HasWitB g.eΘ g.eA g.eκ l := by
    by_contra h3
    exact h1.2 ⟨g.eκ, hκ, fun l hl => by_contra fun h4 => h3 ⟨l, hl, h4⟩⟩
  have hO := g.inacc'.1.1.1
  obtain ⟨γ, h3, h4, h5⟩ := exists_cof_clT g.inacc' g.onto (hO.union_mem hκ hl)
  have hγ := (mem_clT.1 h3).2.1.1
  have h6 : ∀ {β}, β ∈ g.eΘ → β ⊆ g.eκ ∪ l → β ∈ γ := fun hβ h => (hO.mem hβ).mem_of_subset_of_mem hγ h h4
  have h7 : relP (HD (opair Y p)) SuppW ![ThD Y d, a, kpD Y p d a, clD Y p d, γ] := (relP_iff ![g.eΘ, g.eA, g.eκ, clT g.eΘ g.et, γ] fun i => by
      fin_cases i; exacts [rfl, rfl, rfl, g.clD_eq, rfl]).2
    ⟨h3, h6 hκ fun z hz => mem_union.2 (.inl hz), h5, l, h6 hl fun z hz => mem_union.2 (.inr hz), h2⟩
  exact (lst_spec (P := fun l => relP (HD (opair Y p)) SuppW ![ThD Y d, a, kpD Y p d a, clD Y p d, l]) ((HM.emb (opair Y p)).isOrd_iff.2 hγ) h7
    (.relP_HD UP.suppW (by prove_def) (by prove_def))).2.1

/-- **`Θ_d` is a Woodin cardinal of `K_p`** for a cone, under AD (Koellner and Woodin). -/
theorem AD.cone_woodin (h : AD V) : CnWoodin Y := by
  intro q hq
  have hD := isDegree_DY Y
  have hQ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => relP (HD (opair Y (snoc q (f c)))) NoWit ![ThD Y (f c), g c] := fun hf hg =>
    .relP_HD UP.noWit (by prove_def) (by prove_def)
  rcases h.least_family (Y := Y) q (Q := fun d z => relP (HD (opair Y (snoc q d))) NoWit ![ThD Y d, z]) (hQ (.var 0) (.var 1)) with h1 | h1
  · refine (h1.and hD (h.cn_isInacc_ThD hq)).mono fun x _ ⟨h2, h3, h4⟩ => ⟨h3, h4, fun A hA => ?_⟩
    by_contra h5
    exact h2 A A.2 ((relP_iff ![⟨_, h3 0⟩, A] fun i => by fin_cases i <;> rfl).2 ⟨hA, h5⟩)
  · exfalso
    obtain ⟨A, hA, h1⟩ : ∃ A : V → V, DT (fun c : Fin 1 → V => A (c 0)) ∧ Cn (DY Y) fun x => HD (opair Y (snoc q (dgr Y x))) (A (dgr Y x)) ∧
        relP (HD (opair Y (snoc q (dgr Y x)))) NoWit ![ThD Y (dgr Y x), A (dgr Y x)] := ⟨_, .leastK (.const Y) (.const q) (.var 0) (hQ (.var _) (.var _)), h1⟩
    have hA' : Cn (DY Y) fun x => HD (opair Y (snoc q (dgr Y x))) (A (dgr Y x)) := h1.mono fun _ _ h => h.1
    have h2 : Cn (DY Y) fun x => GdDeg Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x)) ∧
        relP (HD (opair Y (snoc q (dgr Y x)))) SuppW ![ThD Y (dgr Y x), A (dgr Y x), kpD Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x)), clD Y (snoc q (dgr Y x)) (dgr Y x),
          suD Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x))] := ((h.cn_gdDeg hq hA').and hD h1).mono fun x _ ⟨g, _, h3⟩ => ⟨g, g.suppW_suD h3⟩
    have h3 := h.cn_isExtender hq hA (L := fun d => suD Y (snoc q d) d (A d)) (by prove_def) hA'
      (h2.mono fun x _ ⟨g, h3, h4, h5, _⟩ => ⟨SetModel.coe_mem_coe.2 h4, SetModel.coe_mem_coe.2 h5⟩)
    obtain ⟨x, hx, ⟨-, h4⟩, g, hl, hk, hE, hAE⟩ := Cn.exists hD (h2.and hD h3)
    obtain ⟨-, -, h5, l, h6, h7⟩ : SuppW ⟨HM (opair Y (snoc q (dgr Y x)))⟩ ![g.eΘ, g.eA, g.eκ, clT g.eΘ g.et, g.eΛ hl] := (relP_iff _ fun i => by
      fin_cases i; exacts [rfl, rfl, rfl, g.clD_eq, rfl]).1 h4
    obtain ⟨h8, h9, -⟩ := g.lim_eκ
    have h10 : g.eΛ hl ∈ clT g.eΘ g.et := SetModel.coe_mem_coe.1 (g.clD_eq ▸ hl)
    exact h7 (isWoodinB_witness g.inacc' h8 h9 (fun f hf => g.cof_eκ hf) (mem_clT.1 h10).2.1 hk (mem_clT.1 h10).1 h5 hE hAE h6)

end SetModel
