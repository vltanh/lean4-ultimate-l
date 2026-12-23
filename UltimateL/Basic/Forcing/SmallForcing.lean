module

public import UltimateL.Basic.Forcing.SetExtension
public import UltimateL.Basic.Forcing.NameRank
public import UltimateL.Basic.SetTheory.WoodinEmbeddings

/-!
# Small forcing and large cardinals

Let `ℙ` be a forcing notion of size less than `μ`. If `μ` is an uncountable regular cardinal, or an inaccessible cardinal, then it is so in `V[G]`
(`Generic.smallCard_chk`, `Generic.isInacc_chk`). The strong embeddings of a cardinal `δ` with `ℙ ∈ V_δ` lift to `V[G]` (`Generic.exists_strongEmb`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- An uncountable regular cardinal has the closure properties of `SmallCard`. -/
theorem IsReg.smallCard {κ : V} (h : IsReg κ) (hω : omega ∈ κ) : SmallCard κ := by
  refine ⟨h, hω, fun x y ⟨α, hα, hx⟩ ⟨β, hβ, hy⟩ => ?_⟩
  have hO := h.1.1
  have h1 : α ∪ β ∪ omega ∈ κ := hO.union_mem (hO.union_mem hα hβ) hω
  have h2 : ∀ {z γ : V}, z ≼ᶜ γ → γ ⊆ α ∪ β ∪ omega → z ≼ᶜ α ∪ β ∪ omega := fun h h' => h.trans (leC_of_subset h')
  exact ⟨_, h1, (prod_leC (h2 hx fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz))))
    (h2 hy fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz))))).trans (square_leC (leC_of_subset fun z hz => mem_union.2 (.inr hz)))⟩

namespace Generic

variable {ℙ : ForcingNotion V} (G : Generic ℙ)

theorem isReg_chk {μ : V} (hμ : SmallCard μ) (hP : SizeLt ℙ.P μ) : IsReg (G.chkEmb μ) := by
  let i := G.chkEmb
  refine ⟨i.isLim_iff.2 hμ.1.1, fun α' hα' f hf => ?_⟩
  obtain ⟨α, hα, rfl⟩ := i.mem_map.1 hα'
  obtain ⟨fn, rfl⟩ := G.val_surjective f
  obtain ⟨χ, hχ⟩ : UP.{u} fun A (c : Fin 3 → A) => app (c 0) (c 1) = c 2 := by prove_up
  let Q : V → V → Prop := fun z β => Forces ℙ.P ℙ.R χ (psnd z) ![fn, chk (pfst z), chk β]
  have hQ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg =>
    DP.forces χ (.const _) (.const _) hf.psnd fun j => by
      fin_cases j
      · exact .const _
      · exact DT.chk hf.pfst
      · exact DT.chk hg
  have hG : ∀ ξ β, (∃ p, p ∈ G ∧ Q (opair ξ p) β) ↔ app (G.val fn) (i ξ) = i β := fun ξ β => by
    simp only [Q, psnd_opair, pfst_opair]
    rw [← G.realize_iff]
    refine (hχ ⟨G.Ext⟩ _).symm
  let F : V → V := fun z => sUnion (sep μ fun β => Q z β ∧ ∀ β', β' ∈ μ → Q z β' → β' = β)
  have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have hFv : ∀ z β, β ∈ μ → Q z β → (∀ β', β' ∈ μ → Q z β' → β' = β) → F z = β := fun z β hβ h1 h2 => ext fun w => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨β', h3, hw⟩
      obtain ⟨h4, h5, -⟩ := (mem_sep (by prove_def)).1 h3
      exact h2 β' h4 h5 ▸ hw
    · exact fun hw => ⟨β, (mem_sep (by prove_def)).2 ⟨hβ, h1, h2⟩, hw⟩
  have hFμ : ∀ z, F z ∈ μ := fun z => by
    by_cases h : ∃ β, β ∈ μ ∧ Q z β ∧ ∀ β', β' ∈ μ → Q z β' → β' = β
    · obtain ⟨β, hβ, h1, h2⟩ := h
      rwa [hFv z β hβ h1 h2]
    · rw [show F z = ∅ from eq_empty_iff.2 fun w hw => by
        obtain ⟨β, h1, -⟩ := mem_sUnion.1 hw
        obtain ⟨h2, h3⟩ := (mem_sep (by prove_def)).1 h1
        exact h ⟨β, h2, h3⟩]
      exact empty_mem_lim hμ.1.1
  obtain ⟨γ, hγ, h1⟩ := hμ.bounded (hμ.2.2 α ℙ.P ⟨α, hα, .refl _⟩ hP) hF fun z _ => hFμ z
  refine ⟨i (succ γ), i.mem_iff.2 (hμ.1.1.2.2 _ hγ), fun ξ' hξ' => ?_⟩
  obtain ⟨ξ, hξ, rfl⟩ := i.mem_map.1 hξ'
  obtain ⟨β, hβ, h2⟩ := i.mem_map.1 (hf.app_mem hξ')
  obtain ⟨p, hp, h3⟩ := (hG ξ β).2 h2
  have h4 := h1 (opair ξ p) (opair_mem_prod.2 ⟨hξ, G.mem_P hp⟩)
  rw [hFv _ β hβ h3 fun β' _ h5 => i.inj (((hG ξ β').1 ⟨p, hp, h5⟩).symm.trans h2)] at h4
  rw [h2]
  exact i.mem_iff.2 (mem_succ.2 (.inl h4))

theorem smallCard_chk {μ : V} (hμ : SmallCard μ) (hP : SizeLt ℙ.P μ) : SmallCard (G.chkEmb μ) :=
  (G.isReg_chk hμ hP).smallCard (by rw [← G.chkEmb.map_omega]; exact G.chkEmb.mem_iff.2 hμ.2.1)

theorem isInacc_chk {δ : V} (hδ : IsInacc δ) (hP : ℙ.P ∈ Vs δ) : IsInacc (G.chkEmb δ) := by
  let i := G.chkEmb
  have hs := G.smallCard_chk hδ.smallCard (hδ.sizeLt_of_mem hP)
  refine ⟨hs.1, hs.2.1, fun α' hα' => ?_⟩
  obtain ⟨α, hα, rfl⟩ := i.mem_map.1 hα'
  have hl := hδ.1.1
  let Q : V := power (prod α ℙ.P)
  have hQ : Q ∈ Vs δ := power_mem_Vs hl (prod_mem_Vs hl (ord_mem_Vs hl hα) hP)
  obtain ⟨γ, hγ, f, hf⟩ := hδ.sizeLt_of_mem hQ
  refine ⟨i γ, i.mem_iff.2 hγ, LeC.trans (leC_of_surj (x := i Q) (F := fun s => sep (i α) fun ξ => ∃ p, p ∈ G.gen ∧ opair ξ p ∈ s) fun b hb => ?_)
    ⟨i f, i.isInj_iff.2 hf⟩⟩
  obtain ⟨bn, rfl⟩ := G.val_surjective b
  let s : V := sep (prod α ℙ.P) fun z => FMem ℙ.P ℙ.R (psnd z) (chk (pfst z)) bn
  have hs : ∀ ξ p, opair ξ p ∈ s ↔ (ξ ∈ α ∧ p ∈ ℙ.P) ∧ FMem ℙ.P ℙ.R p (chk ξ) bn := fun ξ p => by
    rw [mem_sep, opair_mem_prod, psnd_opair, pfst_opair]
  refine ⟨i s, i.mem_iff.2 (mem_power.2 fun z hz => ((mem_sep).1 hz).1), SetModel.ext fun z => ?_⟩
  rw [mem_sep]
  constructor
  · rintro ⟨hz, p', hp', h⟩
    obtain ⟨ξ, hξ, rfl⟩ := i.mem_map.1 hz
    obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hp'
    change opair (i ξ) (i p) ∈ i s at h
    rw [← i.map_opair, i.mem_iff, hs] at h
    exact G.val_mem_val.2 ⟨p, hp, h.2⟩
  · intro hz
    have h1 := mem_power.1 hb z hz
    obtain ⟨ξ, hξ, rfl⟩ := i.mem_map.1 h1
    obtain ⟨p, hp, h⟩ := G.val_mem_val.1 hz
    refine ⟨h1, i p, G.chk_mem_gen.2 hp, ?_⟩
    rw [← i.map_opair, i.mem_iff, hs]
    exact ⟨⟨hξ, G.mem_P hp⟩, h⟩

/-- `V[G]_μ` is the set of the values of the names in `V_μ`. -/
theorem Vs_chk {μ : V} (hμ : IsReg μ) (hP : ℙ.P ∈ Vs μ) : Vs (G.chkEmb μ) = G.sExt (Vs μ) := SetModel.ext fun x => by
  rw [G.mem_sExt]
  exact ⟨fun h => G.exists_name_of_isReg hμ hP h, fun ⟨a, ha, h⟩ => h ▸ G.val_mem_Vs hμ.1.1 ha⟩

end Generic

/-! ### The strong embeddings of a cardinal -/

/-- The critical point of a strong embedding is a regular cardinal. -/
theorem StrongEmb.isReg {A κ l μ N j : V} (h : StrongEmb A κ l μ N j) : IsReg κ := by
  have := h.isZT
  have := h.isZT'
  have hκO := h.lim.1
  have hM := h.isTrans_Vs
  have hκM : κ ∈ Vs μ := ord_mem_Vs h.card.1.1 h.κ_mem
  refine ⟨h.lim, fun α hα f hf => ?_⟩
  have hfM : f ∈ Vs μ := h.mem_of_subset fun p hp => by
    obtain ⟨ξ, β, hξ, hβ, rfl⟩ := mem_prod.1 (hf.1 p hp)
    exact opair_mem_Vs h.lim (ord_mem_Vs h.lim (hκO.trans hξ hα)) (ord_mem_Vs h.lim hβ)
  have key : ∀ {M : V} (hM : IsTrans M) [IsZT (setSub M)] (c : Fin 3 → setSub M),
      (∃ β, β ∈ c 0 ∧ ∀ ξ, ξ ∈ c 1 → app (c 2) ξ ∈ β) ↔ ∃ β, β ∈ (c 0 : V) ∧ ∀ ξ, ξ ∈ (c 1 : V) → app (c 2 : V) ξ ∈ β := fun {M} hM _ c => by
    refine Iff.trans ?_ ((setEmb hM).exists_mem (x := c 0) (P := fun β => ∀ ξ, ξ ∈ (c 1 : V) → app (c 2 : V) ξ ∈ β)).symm
    refine exists_congr fun β => and_congr_right fun _ => ?_
    refine Iff.trans ?_ ((setEmb hM).forall_mem (x := c 1) (P := fun ξ => app (c 2 : V) ξ ∈ setEmb hM β)).symm
    refine forall_congr' fun ξ => imp_congr_right fun _ => ?_
    rw [← (setEmb hM).mem_iff, (setEmb hM).map_app]; rfl
  refine (h.emb.iff_of (P := fun c : Fin 3 → V => ∃ β, β ∈ c 0 ∧ ∀ ξ, ξ ∈ c 1 → app (c 2) ξ ∈ β)
    (PM := fun c => ∃ β, β ∈ c 0 ∧ ∀ ξ, ξ ∈ c 1 → app (c 2) ξ ∈ β) (PN := fun c => ∃ β, β ∈ c 0 ∧ ∀ ξ, ξ ∈ c 1 → app (c 2) ξ ∈ β)
    (by unfold app ran; prove_same) (key hM) (key h.trans) ![κ, α, f]
    (by simp [Fin.forall_fin_succ, hκM, hfM, hM κ hκM α hα])).1 ⟨κ, h.crit.2, fun ξ hξ => ?_⟩
  change ξ ∈ app j α at hξ
  change app (app j f) ξ ∈ κ
  rw [h.crit.1 α hα] at hξ
  have h1 := hf.app_mem hξ
  have h2 := (h.emb.map_app hM h.trans hfM (h.isTrans_Vs _ (hM κ hκM α hα) ξ hξ)).2
  rw [h.crit.1 _ h1, h.crit.1 ξ (hκO.trans hξ hα)] at h2
  rwa [← h2]

theorem StrongEmb.mono {A κ l l' μ N j : V} (h : StrongEmb A κ l μ N j) (hl : IsOrd l) (hl' : l' ∈ l) : StrongEmb A κ l' μ N j where
  card := h.card
  κ_mem := h.κ_mem
  lim := h.lim
  omega_sub := h.omega_sub
  trans := h.trans
  emb := h.emb
  crit := h.crit
  l_mem := by
    have := h.isZT
    have h1 := h.emb.isTrans_app h.isTrans_Vs h.trans (ord_mem_Vs h.card.1.1 h.κ_mem) h.lim.1.1
    exact h1 l h.l_mem l' hl'
  Vs_sub := fun x hx => h.Vs_sub x (Vs_mono (hl.mem hl') hl (hl.1 _ hl') x hx)
  agree := by
    have h1 := Vs_mono (hl.mem hl') hl (hl.1 _ hl')
    refine SetModel.ext fun x => ?_
    rw [mem_inter, mem_inter]
    refine and_congr_left fun hx => ?_
    have := congrArg (x ∈ ·) h.agree
    simpa only [mem_inter, h1 x hx, and_true, eq_iff_iff] using this

/-- An inaccessible cardinal with the strong embeddings of a Woodin cardinal. -/
def HasStrongEmb (δ : V) : Prop := IsInacc δ ∧ ∀ A α, α ∈ δ → ∃ κ, κ ∈ δ ∧ α ∈ κ ∧ ∀ l, l ∈ δ → ∃ μ N j, StrongEmb A κ l μ N j

theorem IsWoodin.hasStrongEmb {δ : V} (hδ : IsWoodin δ) : HasStrongEmb δ := ⟨hδ.1, fun _ _ hα => hδ.exists_strongEmb hα⟩

end SetModel
