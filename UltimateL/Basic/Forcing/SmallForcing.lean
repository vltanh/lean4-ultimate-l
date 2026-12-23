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

theorem HasStrongEmb.exists_isReg {δ α : V} (hδ : HasStrongEmb δ) (hα : α ∈ δ) : ∃ κ, κ ∈ δ ∧ α ∈ κ ∧ IsReg κ := by
  obtain ⟨κ, hκ, hακ, h⟩ := hδ.2 ∅ α hα
  obtain ⟨μ, N, j, hj⟩ := h ∅ (empty_mem_lim hδ.1.1.1)
  exact ⟨κ, hκ, hακ, hj.isReg⟩

section Lift

variable {ℙ : ForcingNotion V} (G : Generic ℙ)

/-- The code of the set of the values of the names in `V_δ` that are in the value of `d`. -/
noncomputable def capN (ℙ : ForcingNotion V) (δ d : V) : V := sep (prod (Vs δ) ℙ.P) fun z => FMem ℙ.P ℙ.R (psnd z) (pfst z) d

theorem mem_capN {δ d c p : V} : opair c p ∈ capN ℙ δ d ↔ (c ∈ Vs δ ∧ p ∈ ℙ.P) ∧ FMem ℙ.P ℙ.R p c d := by
  rw [capN, mem_sep, opair_mem_prod, psnd_opair, pfst_opair]

variable {κ l μ N j : V}

/-- **The lift of a strong embedding to a small generic extension.** -/
theorem StrongEmb.lift {δ d : V} (hδ : IsOrd δ) (hκδ : κ ∈ δ) (hlδ : l ∈ δ) (h : StrongEmb (capN ℙ δ d) κ l μ N j) (hP : ℙ.P ∈ Vs κ) (hR : ℙ.R ∈ Vs κ)
    (hPκ : SizeLt ℙ.P κ) (hl : IsReg l) (hPl : ℙ.P ∈ Vs l) :
    StrongEmb (G.val d) (G.chkEmb κ) (G.chkEmb l) (G.chkEmb μ) (G.sExt N) (G.liftS j (Vs μ)) ∧
      ∀ a, a ∈ Vs μ → app (G.liftS j (Vs μ)) (G.val a) = G.val (app j a) := by
  let i := G.chkEmb
  have := h.isZT
  have := h.isZT'
  have hμ := h.card
  have hμO := hμ.1.1.1
  have hκO := h.lim.1
  have hM := h.isTrans_Vs
  have hκr := h.isReg
  have hPM := h.mem_of_mem hP
  have hRM := h.mem_of_mem hR
  have hjP : app j ℙ.P = ℙ.P := h.app_eq_self hP
  have hjR : app j ℙ.R = ℙ.R := h.app_eq_self hR
  have hid : ∀ p, p ∈ ℙ.P → app j p = p := fun p hp => h.app_eq_self (SetModel.isTrans_Vs hκO _ hP p hp)
  obtain ⟨hPN, hRN⟩ := h.emb.poset_mem hjP hjR hPM hRM
  obtain ⟨hL, happ⟩ := h.emb.lift G hM h.trans hPM hRM hjP hjR hid
  have hVμ : Vs (i μ) = G.sExt (Vs μ) := G.Vs_chk hμ.1 hPM
  have hVl : Vs (i l) = G.sExt (Vs l) := G.Vs_chk hl hPl
  have hPμ : SizeLt ℙ.P μ := by
    obtain ⟨γ, hγ, h1⟩ := hPκ
    exact ⟨γ, hμO.trans hγ h.κ_mem, h1⟩
  -- the lift on the sets of the ground model
  have hchk : ∀ x, x ∈ Vs μ → app (G.liftS j (Vs μ)) (i x) = i (app j x) := fun x hx => by
    have h0 : (∅ : V) ∈ Vs μ := ord_mem_Vs hμ.1.1 (empty_mem_lim hμ.1.1)
    have h1 := h.emb.map_opair hM h.trans h0 hx
    rw [h.emb.map_empty hM h.trans] at h1
    change app _ (G.val (chk x)) = G.val (chk (app j x))
    exact (happ _ h1.1).trans (congrArg G.val h1.2)
  have hκM : κ ∈ Vs μ := ord_mem_Vs hμ.1.1 h.κ_mem
  have hnm : ∀ {τ : V}, τ ∈ Vs μ → nm τ ∈ Vs μ ∧ app j (nm τ) = nm (app j τ) := fun {τ} hτ => by
    have h0 : succ (∅ : V) ∈ κ := h.lim.2.2 _ (empty_mem_lim h.lim)
    have h1 := h.emb.map_opair hM h.trans (h.mem_of_mem (ord_mem_Vs h.lim h0)) hτ
    rw [h.crit.1 _ h0] at h1
    exact h1
  have hprod : app j (prod (Vs κ) ℙ.P) = prod (app j (Vs κ)) ℙ.P := by
    have h1 := (h.emb.map_of (F := fun c : Fin 2 → V => prod (c 0) (c 1)) (FM := fun c => prod (c 0) (c 1)) (FN := fun c => prod (c 0) (c 1))
      (by unfold prod opair; prove_same) (fun c => (setEmb hM).map_prod _ _) (fun c => (setEmb h.trans).map_prod _ _) ![Vs κ, ℙ.P]
      (by simp [Fin.forall_fin_two, h.Vsκ_mem, hPM])).2
    simpa [hjP] using h1
  -- the image of `V[G]_κ`
  have hVκ : ∀ y, y ∈ app (G.liftS j (Vs μ)) (Vs (i κ)) ↔ ∃ c, c ∈ app j (Vs κ) ∧ y = G.val c := fun y => by
    have h1 : Vs (i κ) = G.val (nm (prod (Vs κ) ℙ.P)) := SetModel.ext fun y => by
      rw [G.Vs_chk hκr hP, G.mem_sExt, G.mem_val_full]
    have h2 := hnm (h.mem_of_subset (x := prod (Vs κ) ℙ.P) fun z hz => by
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
      exact opair_mem_Vs h.lim ha (SetModel.isTrans_Vs hκO _ hP b hb))
    rw [h1, happ _ h2.1, h2.2, hprod, G.mem_val_full]
  refine ⟨⟨G.smallCard_chk hμ hPμ, i.mem_iff.2 h.κ_mem, i.isLim_iff.2 h.lim, ?_, G.isTrans_sExt h.trans hPN hRN, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, happ⟩
  · rw [← i.map_omega, i.subset_iff]; exact h.omega_sub
  · rw [hVμ]; exact hL
  · intro α' hα'
    obtain ⟨α, hα, rfl⟩ := i.mem_map.1 hα'
    rw [hchk α (hM _ hκM _ hα), h.crit.1 α hα]
  · rw [hchk κ hκM]; exact i.mem_iff.2 h.crit.2
  · rw [hchk κ hκM]; exact i.mem_iff.2 h.l_mem
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := G.mem_sExt.1 (hVl ▸ hy)
    exact (hVκ _).2 ⟨c, h.Vs_sub c hc, rfl⟩
  · let X : V := capN ℙ δ d ∩ Vs κ
    have hX : X ∈ Vs μ := h.mem_of_subset fun z hz => (mem_inter.1 hz).2
    have hXm : ∀ c p, opair c p ∈ X ↔ (c ∈ Vs κ ∧ p ∈ ℙ.P) ∧ FMem ℙ.P ℙ.R p c d := fun c p => by
      rw [mem_inter, mem_capN]
      constructor
      · rintro ⟨⟨⟨-, hp⟩, h1⟩, h2⟩; exact ⟨⟨((SetModel.isTrans_Vs hκO).of_opair_mem h2).1, hp⟩, h1⟩
      · rintro ⟨⟨hc, hp⟩, h1⟩
        exact ⟨⟨⟨Vs_mono hκO hδ (hδ.1 _ hκδ) c hc, hp⟩, h1⟩, opair_mem_Vs h.lim hc (SetModel.isTrans_Vs hκO _ hP p hp)⟩
    have h1 : G.val d ∩ Vs (i κ) = G.val (nm X) := SetModel.ext fun y => by
      rw [mem_inter, G.Vs_chk hκr hP, G.mem_sExt, G.mem_val_nm]
      constructor
      · rintro ⟨h2, c, hc, rfl⟩
        obtain ⟨p, hp, h3⟩ := G.val_mem_val.1 h2
        exact ⟨c, p, hp, (hXm c p).2 ⟨⟨hc, G.mem_P hp⟩, h3⟩, rfl⟩
      · rintro ⟨c, p, hp, h2, rfl⟩
        obtain ⟨⟨hc, -⟩, h3⟩ := (hXm c p).1 h2
        exact ⟨G.val_mem_val.2 ⟨p, hp, h3⟩, c, hc, rfl⟩
    -- `X` is closed under forced equality, in `V_μ` and so in `N`
    have hsat : ∀ c c₂ p p₃ : setSub (Vs μ), opair c p ∈ (⟨X, hX⟩ : setSub (Vs μ)) → c₂ ∈ (⟨Vs κ, h.Vsκ_mem⟩ : setSub (Vs μ)) →
        Le (⟨ℙ.P, hPM⟩ : setSub (Vs μ)) ⟨ℙ.R, hRM⟩ p₃ p → FEq (⟨ℙ.P, hPM⟩ : setSub (Vs μ)) ⟨ℙ.R, hRM⟩ p₃ c c₂ →
        opair c₂ p₃ ∈ (⟨X, hX⟩ : setSub (Vs μ)) := fun c c₂ p p₃ h2 h3 h4 h5 => by
      have h2' := (setEmb hM).mem_iff.2 h2
      rw [(setEmb hM).map_opair] at h2'
      have h4' := (setEmb hM).le_iff.2 h4
      have h5' := (setEmb hM).fEq h5
      refine (setEmb hM).mem_iff.1 ?_
      rw [(setEmb hM).map_opair]
      have h6 := (hXm c p).1 h2'
      exact (hXm c₂ p₃).2 ⟨⟨SetModel.coe_mem_coe.2 h3, h4'.1⟩, (h6.2.mono ℙ.isPoset h4').congr_left ℙ.isPoset h5'⟩
    have hsat' := (DP2.map (P := fun c : Fin 4 → setSub (Vs μ) => ∀ x x₂ p p₃, opair x p ∈ c 0 → x₂ ∈ c 1 → Le (c 2) (c 3) p₃ p → FEq (c 2) (c 3) p₃ x x₂ →
        opair x₂ p₃ ∈ c 0)
      (P' := fun c : Fin 4 → setSub N => ∀ x x₂ p p₃, opair x p ∈ c 0 → x₂ ∈ c 1 → Le (c 2) (c 3) p₃ p → FEq (c 2) (c 3) p₃ x x₂ →
        opair x₂ p₃ ∈ c 0) (by unfold opair; prove_same) h.emb.emb ![⟨X, hX⟩, ⟨Vs κ, h.Vsκ_mem⟩, ⟨ℙ.P, hPM⟩, ⟨ℙ.R, hRM⟩]).2 hsat
    rw [h1, happ _ (hnm hX).1, (hnm hX).2]
    refine SetModel.ext fun y => ?_
    rw [mem_inter, mem_inter]
    refine and_congr_left fun hy => ?_
    obtain ⟨c₂, hc₂, rfl⟩ := G.mem_sExt.1 (hVl ▸ hy)
    have hagr : ∀ p, p ∈ ℙ.P → (opair c₂ p ∈ app j X ↔ FMem ℙ.P ℙ.R p c₂ d) := fun p hp => by
      have h2 := congrArg (opair c₂ p ∈ ·) h.agree
      simp only [mem_inter, mem_capN, opair_mem_Vs hl.1 hc₂ (SetModel.isTrans_Vs hl.1.1 _ hPl p hp), and_true, eq_iff_iff] at h2
      rw [h2]
      exact and_iff_right ⟨Vs_mono hl.1.1 hδ (hδ.1 _ hlδ) _ hc₂, hp⟩
    rw [G.mem_val_nm]
    constructor
    · rintro ⟨c, p, hp, h2, h3⟩
      have hXN : app j X ∈ N := h.emb.func.app_mem hX
      obtain ⟨hcN, hpN⟩ := h.trans.of_opair_mem (h.trans _ hXN _ h2)
      have hc₂N : c₂ ∈ N := h.trans _ (h.emb.func.app_mem h.Vsκ_mem) _ (h.Vs_sub c₂ hc₂)
      have h4 : (G.setGen h.trans hPN hRN).val ⟨c, hcN⟩ = (G.setGen h.trans hPN hRN).val ⟨c₂, hc₂N⟩ :=
        (G.setExt h.trans hPN hRN).inj (by simpa using h3.symm)
      obtain ⟨p₄, hp₄, h5⟩ := (Generic.val_eq _).1 h4
      obtain ⟨p₃, hp₃, h6, h7⟩ := G.dir hp hp₄
      have hp₃N : p₃ ∈ N := h.trans _ hPN _ h6.1
      have h8 : Le (⟨ℙ.P, hPN⟩ : setSub N) ⟨ℙ.R, hRN⟩ ⟨p₃, hp₃N⟩ ⟨p, hpN⟩ := (setEmb h.trans).le_iff.1 h6
      have h9 : Le (⟨ℙ.P, hPN⟩ : setSub N) ⟨ℙ.R, hRN⟩ ⟨p₃, hp₃N⟩ p₄ := (setEmb h.trans).le_iff.1 h7
      have h10 : FEq (⟨ℙ.P, hPN⟩ : setSub N) ⟨ℙ.R, hRN⟩ ⟨p₃, hp₃N⟩ ⟨c, hcN⟩ ⟨c₂, hc₂N⟩ := h5.mono (ℙ.inSet h.trans hPN hRN).isPoset h9
      have e1 : h.emb.emb (⟨ℙ.P, hPM⟩ : setSub (Vs μ)) = (⟨ℙ.P, hPN⟩ : setSub N) := Subtype.ext hjP
      have e2 : h.emb.emb (⟨ℙ.R, hRM⟩ : setSub (Vs μ)) = (⟨ℙ.R, hRN⟩ : setSub N) := Subtype.ext hjR
      have h11 := hsat' ⟨c, hcN⟩ ⟨c₂, hc₂N⟩ ⟨p, hpN⟩ ⟨p₃, hp₃N⟩ ((setEmb h.trans).mem_iff.1 (by rw [(setEmb h.trans).map_opair]; exact h2))
        (SetModel.coe_mem_coe.1 (h.Vs_sub c₂ hc₂)) (by
          change Le (h.emb.emb ⟨ℙ.P, hPM⟩) (h.emb.emb ⟨ℙ.R, hRM⟩) _ _; rw [e1, e2]; exact h8) (by
          change FEq (h.emb.emb ⟨ℙ.P, hPM⟩) (h.emb.emb ⟨ℙ.R, hRM⟩) _ _ _; rw [e1, e2]; exact h10)
      have h12 := (setEmb h.trans).mem_iff.2 h11
      rw [(setEmb h.trans).map_opair] at h12
      exact G.val_mem_val.2 ⟨p₃, hp₃, (hagr p₃ h6.1).1 h12⟩
    · intro h2
      obtain ⟨p, hp, h3⟩ := G.val_mem_val.1 h2
      exact ⟨c₂, p, hp, (hagr p (G.mem_P hp)).2 h3, rfl⟩

/-- The strong embeddings of a cardinal `δ` with `ℙ ∈ V_δ` and their lifts to `V[G]`. -/
theorem Generic.exists_strongEmb {δ α : V} (hδ : HasStrongEmb δ) (hP : ℙ.P ∈ Vs δ) (hR : ℙ.R ∈ Vs δ) (D : G.Ext) (hα : α ∈ δ) :
    ∃ κ, κ ∈ δ ∧ α ∈ κ ∧ ℙ.P ∈ Vs κ ∧ ℙ.R ∈ Vs κ ∧ SizeLt ℙ.P κ ∧ ∀ l, l ∈ δ → ∃ μ N j A, StrongEmb A κ l μ N j ∧
      StrongEmb D (G.chkEmb κ) (G.chkEmb l) (G.chkEmb μ) (G.sExt N) (G.liftS j (Vs μ)) ∧
        ∀ a, a ∈ Vs μ → app (G.liftS j (Vs μ)) (G.val a) = G.val (app j a) := by
  obtain ⟨d, rfl⟩ := G.val_surjective D
  have hδO := hδ.1.1.1.1
  obtain ⟨γ, hγ, hPγ⟩ := hδ.1.sizeLt_of_mem hP
  have hPr := (mem_Vs hδO).1 hP
  have hRr := (mem_Vs hδO).1 hR
  have hβ : α ∪ γ ∪ rk ℙ.P ∪ rk ℙ.R ∈ δ := hδO.union_mem (hδO.union_mem (hδO.union_mem hα hγ) hPr) hRr
  obtain ⟨κ, hκ, hβκ, h⟩ := hδ.2 (capN ℙ δ d) _ hβ
  have hκO := hδO.mem hκ
  have hsub : ∀ {x : V}, x ∈ δ → x ⊆ α ∪ γ ∪ rk ℙ.P ∪ rk ℙ.R → x ∈ κ := fun hx h => (hδO.mem hx).mem_of_subset_of_mem hκO h hβκ
  have hP' : ℙ.P ∈ Vs κ := (mem_Vs hκO).2 (hsub hPr fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz))))
  have hR' : ℙ.R ∈ Vs κ := (mem_Vs hκO).2 (hsub hRr fun z hz => mem_union.2 (.inr hz))
  have hPκ : SizeLt ℙ.P κ := ⟨γ, hsub hγ fun z hz => mem_union.2 (.inl (mem_union.2 (.inl (mem_union.2 (.inr hz))))), hPγ⟩
  refine ⟨κ, hκ, hsub hα fun z hz => mem_union.2 (.inl (mem_union.2 (.inl (mem_union.2 (.inl hz))))), hP', hR', hPκ, fun l hl => ?_⟩
  obtain ⟨l', hl', hll', hl'r⟩ := hδ.exists_isReg (hδO.union_mem hl hκ)
  have hl'O := hδO.mem hl'
  have h1 : l ∈ l' := (hδO.mem hl).mem_of_subset_of_mem hl'O (fun z hz => mem_union.2 (.inl hz)) hll'
  have h2 : κ ∈ l' := hκO.mem_of_subset_of_mem hl'O (fun z hz => mem_union.2 (.inr hz)) hll'
  obtain ⟨μ, N, j, hj⟩ := h l' hl'
  obtain ⟨h3, h4⟩ := hj.lift G hδO hκ hl' hP' hR' hPκ hl'r (Vs_mono hκO hl'O (hl'O.1 _ h2) _ hP')
  exact ⟨μ, N, j, _, hj.mono hl'O h1, h3.mono (G.chkEmb.isOrd_iff.2 hl'O) (G.chkEmb.mem_iff.2 h1), h4⟩

theorem Generic.hasStrongEmb_chk {δ : V} (hδ : HasStrongEmb δ) (hP : ℙ.P ∈ Vs δ) (hR : ℙ.R ∈ Vs δ) : HasStrongEmb (G.chkEmb δ) := by
  refine ⟨G.isInacc_chk hδ.1 hP, fun D α' hα' => ?_⟩
  obtain ⟨α, hα, rfl⟩ := G.chkEmb.mem_map.1 hα'
  obtain ⟨κ, hκ, hακ, -, -, -, h⟩ := G.exists_strongEmb hδ hP hR D hα
  refine ⟨_, G.chkEmb.mem_iff.2 hκ, G.chkEmb.mem_iff.2 hακ, fun l' hl' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := G.chkEmb.mem_map.1 hl'
  obtain ⟨μ, N, j, A, -, hj, -⟩ := h l hl
  exact ⟨_, _, _, hj⟩

end Lift

end SetModel
