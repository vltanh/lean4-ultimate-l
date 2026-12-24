module

public import UltimateL.Basic.Determinacy.HullsInV
public import UltimateL.Basic.Determinacy.Ladders
public import UltimateL.Basic.Determinacy.Construction
public import UltimateL.Basic.Determinacy.SeedMeasures

/-!
# Ladders of levels of the universe

* `IsTl δ η`: `η` is tall, larger than `δ`, and `V_η` contains its subsets of size less than `δ`. If `δ` is inaccessible, there are arbitrarily large ones.
* `tlt δ β x`: the function on sets with values of this kind that is given by recursion: `tlt δ β x` is larger than `β` and than `tlt δ β y` for all `y ∈ x`.
* `lad_Vs`: the levels `V_{tlt δ β α}`, for `α ∈ I`, form a ladder.
* `MC.mono`: a pair of heights with equal types for a level `V_θ` is such a pair for larger levels.
* `exists_mC`: if `δ` is a Woodin cardinal, there are heights with equal types, by the pigeonhole principle.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### Tall ordinals above a cardinal -/

/-- `η` is tall and larger than `δ`, and `V_η` contains its subsets of size less than `δ`. -/
def IsTl (δ η : V) : Prop := IsTall η ∧ δ ∈ η ∧ ∀ s, s ⊆ Vs η → SizeLt s δ → s ∈ Vs η

@[defn] protected theorem DP.isTl {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsTl (f c) (g c) := by unfold SetModel.IsTl; prove_def

namespace IsTl

variable {δ η : V} (h : IsTl δ η)

include h

theorem isLim : IsLim η := h.1.isLim

end IsTl

/-! ### The recursion -/

/-- The condition on the values of the recursion. -/
def TltP (δ β x u η : V) : Prop := IsTl δ η ∧ β ∈ η ∧ ∀ y, y ∈ x → app u y ∈ η

@[defn] protected theorem DP.tltP {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => TltP (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.TltP; prove_def

/-- One step of the recursion: the least tall ordinal above `β` and the values of `u` on `x`. -/
noncomputable def tltS (δ β x u : V) : V := lst fun η => TltP δ β x u η

@[defn] protected theorem DT.tltS {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => tltS (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.tltS; prove_def

/-- An ordinal `η` with `IsTl δ η` that is larger than `β` and than `tlt δ β y` for all `y ∈ x`. -/
noncomputable def tlt (δ β x : V) : V := recT (tltS δ β) x

@[defn] protected theorem DT.tlt {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => tlt (f₁ c) (f₂ c) (f₃ c) := by unfold SetModel.tlt; prove_def

theorem isOrd_tlt (δ β x : V) : IsOrd (tlt δ β x) := by rw [tlt, recT_eq, tltS]; exact isOrd_lst _

/-! ### Two heights with equal types -/

/-- The next level is the same for a level of a model that is itself a model. -/
theorem nx_eq_of_isLvl {M A Q : V} (hA : IsMdl A) (hM : IsMdl M) (hMA : IsLvl A M) (hQ : Q ∈ M) : nx M Q = nx A Q :=
  (nxW_iff hA (hA.trans _ hMA.mem _ hQ)).1 ((nxW_iff_of_mem hA.trans hMA (hM.nx_mem hQ)).1 (nxW_nx hM hQ))

theorem MC.mono {M A D Γ Z R c c' : V} (h : MC M D Γ Z R c c') (hA : IsMdl A) (hMA : IsLvl A M) (hwd : WD A D) : MC A D Γ Z R c c' := by
  have h1 : ∀ {Q}, IsLvl M Q → IsLvl A Q := fun hQ => (IsLvl.iff_of_mem hA.trans hMA hQ.mem).2 hQ
  have h2 : ∀ {Q}, Q ∈ M → nx M Q = nx A Q := fun hQ => nx_eq_of_isLvl hA h.mdl hMA hQ
  have hc := h.lvlc.mem
  have h3 : nx₃ M c = nx₃ A c := by
    rw [nx₃, nx₂, h2 (h.mdl.nx_mem (h.mdl.nx_mem hc)), h2 (h.mdl.nx_mem hc), h2 hc]; rfl
  exact ⟨hA, hwd, h1 h.lvlR, h.D_mem, h.Γ_mem, h.Z_mem, h1 h.lvlc, h.R_mem, h1 h.lvlc', h3 ▸ h.mem', by rw [← h2 hc, ← h2 h.lvlc'.mem]; exact h.ind⟩

end ZF

section ZFC

variable [IsZFC V]

theorem exists_isTl {δ α₀ : V} (hδ : SmallCard δ) (hα₀ : IsOrd α₀) : ∃ η : V, IsTl δ η ∧ α₀ ∈ η := by
  let H : V → V := fun a => lst fun κ : V => ¬ κ ≼ᶜ Vs a
  have hH : ∀ a, IsOrd (H a) ∧ ¬ H a ≼ᶜ Vs a := fun a => by
    obtain ⟨κ, hκ, h⟩ := exists_hartogs (Vs a)
    exact ⟨isOrd_lst _, (lst_spec (V := V) hκ.1 (P := fun κ => ¬ κ ≼ᶜ Vs a) (fun h1 => mem_irrefl κ ((h κ).2 ⟨hκ.1, h1⟩))
      (by prove_def)).2.1⟩
  have hδO := hδ.isOrd
  obtain ⟨l, hl, h1, h2, h3⟩ := exists_closed_stage hδ.1 (hα₀.union hδO) (G := H) (by prove_def) fun α _ => (hH α).1
  have hα : α₀ ∈ l := hα₀.mem_of_subset_of_mem hl.1 (fun z hz => mem_union.2 (.inl hz)) h1
  have hδl : δ ∈ l := hδO.mem_of_subset_of_mem hl.1 (fun z hz => mem_union.2 (.inr hz)) h1
  have hω : omega ∈ l := hl.1.trans hδ.2.1 hδl
  refine ⟨l, ⟨⟨⟨hl, hω, fun a ha h => ?_⟩, fun s hs => h3 s (fun p hp => ?_) (hδ.of_countable ?_)⟩, hδl, h3⟩, hα⟩
  · obtain ⟨β, hβ, haβ⟩ := mem_Vs'.1 ha
    exact (hH β).2 ((leC_of_subset (hl.1.1 _ (h2 β hβ))).trans (h.trans (leC_of_subset haβ)))
  · obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 (hs.1 p hp)
    exact opair_mem_Vs hl (ord_mem_Vs hl (hl.1.trans hi hω)) hx
  · refine leC_of_surj (F := fun i => opair i (app s i)) (fun p hp => ?_) (by prove_def)
    obtain ⟨i, hi, e⟩ := hs.isFn.mem_iff.1 hp
    exact ⟨i, hi, e.symm⟩

namespace IsTl

variable {δ η : V} (h : IsTl δ η)

include h

theorem fnCl (hδ : IsInacc δ) {M K : V} (hK : K ∈ Vs δ) : FnCl M K (Vs η) := fun f _ hf => by
  refine h.2.2 f (fun p hp => ?_) (SmallCard.mono ?_ (hδ.sizeLt_of_mem hK))
  · obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 (hf.1 p hp)
    exact opair_mem_Vs h.isLim (isTrans_Vs h.isLim.1 _ (Vs_mem_Vs h.isLim h.2.1) _ (isTrans_Vs hδ.1.1.1 _ hK _ hi)) hx
  · refine leC_of_surj (F := fun i => opair i (app f i)) (fun p hp => ?_) (by prove_def)
    obtain ⟨i, hi, e⟩ := hf.isFn.mem_iff.1 hp
    exact ⟨i, hi, e.symm⟩

theorem tl (hδ : IsInacc δ) {θ : V} (hθ : IsLim θ) (hη : η ∈ θ) : TL (Vs θ) (Vs δ) (Vs η) :=
  ⟨isLvl_Vs hθ h.isLim h.1.omega_mem hη, Vs_mem_Vs h.isLim h.2.1, h.1.isMdl, h.1.collW, fun _ hK => h.fnCl hδ hK⟩

theorem hl (hδ : IsInacc δ) {Θ : V} (hΘ : IsTl δ Θ) (hη : η ∈ Θ) : HL (Vs δ) (Vs η) (Vs Θ) := by
  have hηΘ := Vs_mem_Vs hΘ.isLim hη
  obtain ⟨L, hL, h1⟩ := hΘ.1.isMdl.lvl _ hηΘ
  obtain ⟨h2, h3, h4, h5⟩ := hL.eq_Vs hΘ.isLim
  have hηL : η ∈ rk L := by
    have h6 := (SetModel.mem_Vs h2.1).1 (h5 ▸ h1)
    refine h.isLim.1.mem_of_subset_of_mem h2.1 (fun z hz => ?_) h6
    have := rk_mem (ord_mem_Vs h.isLim hz)
    rwa [rk_ord (h.isLim.1.mem hz)] at this
  refine ⟨isLvl_Vs hΘ.isLim h.isLim h.1.omega_mem hη, L, hL.mem, fun D' hD' => ?_⟩
  obtain ⟨h6, h7, h8, h9⟩ := hD'.1.eq_Vs hδ.1.1
  have h10 := h.isLim.1.trans h8 h.2.1
  rw [h5, h9]
  exact hullP_Vs hΘ.isLim h2 h4 h.isLim hηL h.1.2 h6 h7 (h.isLim.1.1 _ h10) (h2.1.trans h10 hηL) (h9 ▸ hD'.2)

end IsTl

theorem exists_tltP {δ β x u : V} (hδ : SmallCard δ) (hβ : IsOrd β) (hu : ∀ y, y ∈ x → IsOrd (app u y)) : ∃ η, IsOrd η ∧ TltP δ β x u η := by
  have hσ : IsOrd (bigU x fun y => succ (app u y)) := isOrd_sUnion fun α hα => by
    obtain ⟨y, hy, e⟩ := (mem_repl).1 hα
    rw [e]; exact (hu y hy).succ
  have h1 : ∀ y, y ∈ x → app u y ∈ bigU x fun y => succ (app u y) := fun y hy => (mem_bigU).2 ⟨y, hy, mem_succ.2 (.inr rfl)⟩
  generalize bigU x (fun y => succ (app u y)) = σ at hσ h1
  obtain ⟨η, h2, h3⟩ := exists_isTl hδ (hβ.union hσ)
  have hη := h2.isLim.1
  exact ⟨η, hη, h2, hβ.mem_of_subset_of_mem hη (fun z hz => mem_union.2 (.inl hz)) h3, fun y hy => hη.trans (mem_union.2 (.inr (h1 y hy))) h3⟩

theorem tltS_spec {δ β x u : V} (hδ : SmallCard δ) (hβ : IsOrd β) (hu : ∀ y, y ∈ x → IsOrd (app u y)) : TltP δ β x u (tltS δ β x u) := by
  obtain ⟨η, hη, h4⟩ := exists_tltP hδ hβ hu
  have h5 := (lst_spec (P := TltP δ β x u) hη h4 (by prove_def)).2.1
  rw [tltS]; exact h5

theorem tlt_spec {δ β : V} (hδ : SmallCard δ) (hβ : IsOrd β) (x : V) : IsTl δ (tlt δ β x) ∧ β ∈ tlt δ β x ∧ ∀ y, y ∈ x → tlt δ β y ∈ tlt δ β x := by
  have h1 : ∀ y, y ∈ x → app (lam (tc x) (recT (tltS δ β))) y = tlt δ β y := fun y hy => app_lam (subset_tc x _ hy)
  have h2 : tlt δ β x = tltS δ β x (lam (tc x) (recT (tltS δ β))) := recT_eq x
  obtain ⟨h3, h4, h5⟩ := tltS_spec (x := x) hδ hβ fun y hy => (h1 y hy).symm ▸ isOrd_tlt δ β y
  rw [h2]
  exact ⟨h3, h4, fun y hy => h1 y hy ▸ h5 y hy⟩

/-- **The levels given by the recursion form a ladder.** -/
theorem lad_Vs {δ β I θ : V} (hδ : IsInacc δ) (hβ : IsOrd β) (hI : IsTrans I) (hθ : IsLim θ) (hIθ : I ∈ Vs θ) (h : tlt δ β I ∈ θ) :
    Lad (Vs θ) (Vs δ) I (lam I fun α => Vs (tlt δ β α)) := by
  have hs := fun x => tlt_spec hδ.smallCard hβ x
  have h1 : ∀ α, α ∈ I → tlt δ β α ∈ θ := fun α hα => hθ.1.trans ((hs I).2.2 α hα) h
  refine ⟨hI, ⟨hIθ, isTrans_mem_Vs hθ ?_ (prod_mem_Vs hθ hIθ (Vs_mem_Vs hθ h))⟩, fun α hα => ?_, fun b hb α hα => ?_⟩
  · exact ((isFn_lam I).isFunc fun α hα => by rw [app_lam hα]; exact Vs_mem_Vs (hs I).1.isLim ((hs I).2.2 α hα)).1
  · rw [app_lam hα]; exact (hs α).1.tl hδ hθ (h1 α hα)
  · rw [app_lam hb, app_lam (hI _ hb _ hα)]; exact (hs α).1.hl hδ (hs b).1 ((hs b).2.2 α hα)

theorem exists_mC {δ Γ Z : V} (hδ : HasStrongEmb δ) : ∃ θ R c c', IsTl δ θ ∧ MC (Vs θ) (Vs δ) Γ Z R c c' := by
  have hδs := hδ.1.smallCard
  -- a level that contains the parameters
  obtain ⟨ρ, hρ, h1⟩ := exists_isTl hδs ((isOrd_rk Γ).union (isOrd_rk Z))
  have hρO := hρ.isLim.1
  have hΓ : Γ ∈ Vs ρ := (SetModel.mem_Vs hρO).2 ((isOrd_rk Γ).mem_of_subset_of_mem hρO (fun z hz => mem_union.2 (.inl hz)) h1)
  have hZ : Z ∈ Vs ρ := (SetModel.mem_Vs hρO).2 ((isOrd_rk Z).mem_of_subset_of_mem hρO (fun z hz => mem_union.2 (.inr hz)) h1)
  have hs := fun x => tlt_spec (β := ρ) hδs hρO x
  obtain ⟨κ, hκ, h2⟩ := exists_hartogs (power (Vs ρ))
  obtain ⟨θ, hθ, h3⟩ := exists_isTl hδs (isOrd_tlt δ ρ κ)
  have h4 : ∀ α, α ∈ κ → tlt δ ρ α ∈ θ := fun α hα => hθ.isLim.1.trans ((hs κ).2.2 α hα) h3
  have hA := hθ.1.isMdl
  have hlvl : ∀ α, α ∈ κ → IsLvl (Vs θ) (Vs (tlt δ ρ α)) := fun α hα => isLvl_Vs hθ.isLim (hs α).1.isLim (hs α).1.1.omega_mem (h4 α hα)
  -- the types are subsets of `V_ρ`, so two of them are equal
  have h5 : ∃ α β, α ∈ κ ∧ β ∈ κ ∧ α ∈ β ∧ Tp (Vs ρ) (nx (Vs θ) (Vs (tlt δ ρ α))) (opair (Vs (tlt δ ρ α)) ∅) =
      Tp (Vs ρ) (nx (Vs θ) (Vs (tlt δ ρ β))) (opair (Vs (tlt δ ρ β)) ∅) := by
    by_contra h5
    refine mem_irrefl κ ((h2 κ).2 ⟨hκ.1, leC_of (F := fun α => Tp (Vs ρ) (nx (Vs θ) (Vs (tlt δ ρ α))) (opair (Vs (tlt δ ρ α)) ∅))
      (fun α _ => mem_power.2 (Tp_subset _ _ _)) (fun α β hα hβ e => ?_) (by prove_def)⟩)
    rcases (hκ.1.mem hα).trichotomy (hκ.1.mem hβ) with h6 | h6 | h6
    · exact (h5 ⟨α, β, hα, hβ, h6, e⟩).elim
    · exact h6
    · exact (h5 ⟨β, α, hβ, hα, h6, e.symm⟩).elim
  obtain ⟨α, β, hα, hβ, hαβ, h5⟩ := h5
  have hωθ := hθ.1.omega_mem
  have hc := Vs_mem_Vs (hs β).1.isLim ((hs β).2.2 α hαβ)
  have hM := (hs β).1.1.isMdl
  refine ⟨θ, Vs ρ, Vs (tlt δ ρ α), Vs (tlt δ ρ β), hθ, hA, hδ.wd hθ.isLim hθ.2.1, isLvl_Vs hθ.isLim hρ.isLim hρ.1.omega_mem (hθ.isLim.1.trans (hs α).2.1 (h4 α hα)),
    Vs_mem_Vs hρ.isLim hρ.2.1, hΓ, hZ, hlvl α hα, Vs_mem_Vs (hs α).1.isLim (hs α).2.1, hlvl β hβ, ?_, h5⟩
  have h6 : ∀ {Q}, Q ∈ Vs (tlt δ ρ β) → nx (Vs (tlt δ ρ β)) Q = nx (Vs θ) Q := fun hQ => nx_eq_of_isLvl hA hM (hlvl β hβ) hQ
  rw [nx₃, nx₂, ← h6 hc, ← h6 (hM.nx_mem hc), ← h6 (hM.nx_mem (hM.nx_mem hc))]
  exact hM.nx_mem (hM.nx_mem (hM.nx_mem hc))

end ZFC

end SetModel
