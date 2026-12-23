module

public import UltimateL.Section2.SelfGeneric
public import UltimateL.Section2.Cofinality
public import UltimateL.Basic.SetTheory.OrderType
public import UltimateL.Basic.Forcing.Filter
public import UltimateL.Basic.Forcing.Distributive
public import UltimateL.Basic.StationaryTower.InternalCollapse

/-!
# The collapse of the self-generic model

Let `U = V[K]`. The set `m` of the elements of `𝒳` belongs to `U`, and `e : 𝒳 → U` is the Mostowski collapse of `𝒳`
(`Frame.e`). It extends to an embedding `ε : 𝒳[G] → U` (`Frame.ε`).

The factor map `k` sends a function `f ∈ 𝒳` with domain in `G` to its value `f(𝒳 ∩ ⋃ dom f)`. It is onto `V_Θ`
(`Frame.exists_kk_eq`): for the full tower because the order type of `𝒳 ∩ δ` is `δ`, and for the countable tower by the
density of the sets `E_x`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

namespace Frame

variable {F : Frame V} (K : Generic F.Xs)

/-- The set of the elements of `𝒳`, in the generic extension. -/
noncomputable def m : K.Ext := K.sel (sep (prod (Vs F.Θ) F.Xs.P) fun z => pfst z ∈ psnd z)

variable {K}

theorem mem_m {u : K.Ext} : u ∈ m K ↔ ∃ x, x ∈ 𝒳 K ∧ u = K.chkEmb x := by
  rw [m, Generic.mem_sel]
  constructor
  · rintro ⟨x, X, h, hX, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_sep).1 h
    simp only [pfst_opair, psnd_opair] at h2
    exact ⟨x, mem_𝒳_of hX h2 (opair_mem_prod.1 h1).1, rfl⟩
  · rintro ⟨x, ⟨⟨X, hX, hx⟩, hxΘ⟩, rfl⟩
    exact ⟨x, X, (mem_sep).2 ⟨opair_mem_prod.2 ⟨hxΘ, K.mem_P hX⟩, by simpa using hx⟩, hX, rfl⟩

theorem chk_mem_m {x : V} : K.chkEmb x ∈ m K ↔ x ∈ 𝒳 K := by
  rw [mem_m]
  exact ⟨fun ⟨y, hy, h⟩ => K.chkEmb.eq_iff.1 h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem isExt_m : IsExt (m K) := fun u v hu hv h => by
  obtain ⟨x, hx, rfl⟩ := mem_m.1 hu
  obtain ⟨y, hy, rfl⟩ := mem_m.1 hv
  rw [K.chkEmb.eq_iff]
  exact Sub.ext hx hy fun z hz => by simpa using h (K.chkEmb z) (chk_mem_m.2 hz)

variable (K) in
/-- The Mostowski collapse of `𝒳`, as an embedding in the generic extension. -/
noncomputable def e : EndEmb (𝒳 K) K.Ext :=
  K.chkEmb.colEmb (𝒳 K).toSubstructure (m K) (fun _ => chk_mem_m) (fun _ hu =>
    let ⟨x, _, h⟩ := mem_m.1 hu; ⟨x, h⟩) isExt_m

theorem e_apply (x : 𝒳 K) : e K x = col (m K) (K.chkEmb x) := rfl

variable (K) in
/-- The set of the conditions that `𝒳` captures, in the generic extension. -/
noncomputable def capt : K.Ext := K.sel (sep (prod F.P F.Xs.P) fun z => Captures (psnd z) (pfst z))

theorem mem_capt {u : K.Ext} : u ∈ capt K ↔ ∃ a, a ∈ F.P ∧ Capt K a ∧ u = K.chkEmb a := by
  have hD : DP fun c : Fin 1 → V => Captures (psnd (c 0)) (pfst (c 0)) := by unfold Captures; prove_def
  rw [capt, Generic.mem_sel]
  constructor
  · rintro ⟨a, X, h, hX, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_sep hD).1 h
    simp only [pfst_opair, psnd_opair] at h2
    exact ⟨a, (opair_mem_prod.1 h1).1, ⟨X, hX, h2⟩, rfl⟩
  · rintro ⟨a, ha, ⟨X, hX, h⟩, rfl⟩
    exact ⟨a, X, (mem_sep hD).2 ⟨opair_mem_prod.2 ⟨ha, K.mem_P hX⟩, by simpa using h⟩, hX, rfl⟩

theorem Capt.mem_𝒳 {a : V} (h : Capt K a) (ha : a ∈ F.P) : a ∈ 𝒳 K :=
  let ⟨_, hX, h⟩ := h; mem_𝒳_of hX h.1 (P_mem_VΘ ha)

theorem e_mem_iff (q : 𝒳 K) : e K q ∈ repl (capt K) (col (m K)) ↔ q ∈ G K := by
  rw [mem_repl, mem_G]
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨a, ha, h1, rfl⟩ := mem_capt.1 hu
    have h2 : q = ⟨a, h1.mem_𝒳 ha⟩ := (e K).inj h
    rw [h2]; exact ⟨ha, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, mem_capt.2 ⟨q, h1, h2, rfl⟩, rfl⟩

variable (K) in
/-- The embedding of `𝒳[G]` in `V[K]` that extends the collapse of `𝒳`. -/
noncomputable def ε : EndEmb (G K).Ext K.Ext := Generic.evEmb (e K) e_mem_iff

@[simp] theorem ε_val (a : 𝒳 K) : ε K ((G K).val a) = ev (repl (capt K) (col (m K))) (e K a) := rfl

theorem ε_chk (a : 𝒳 K) : ε K ((G K).val (chk a)) = e K a := Generic.evEmb_chk _ _ a

/-! ### The factor map -/

theorem m_inter {X D : V} (hX : X ∈ K) (hD : D ∈ F.P) (hDX : D ∈ X) :
    m K ∩ K.chkEmb (sUnion D) = K.chkEmb (X ∩ sUnion D) := ext fun u => by
  have hDδ := (mem_condK.1 hD).1
  rw [mem_inter, mem_m]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    rw [K.chkEmb.mem_iff] at h
    refine K.chkEmb.mem_map.2 ?_
    exact ⟨x, mem_inter.2 ⟨(inX_iff_of_mem hX hDX hDδ h).1 hx.1, h⟩, rfl⟩
  · intro h
    obtain ⟨x, hx, rfl⟩ := K.chkEmb.mem_map.1 h
    obtain ⟨h1, h2⟩ := mem_inter.1 hx
    exact ⟨⟨x, mem_𝒳_of hX h1 (F.Vsl_subset _ (F.Vsδ_subset _ (F.sUnion_subset hDδ x h2))), rfl⟩, by simpa using h2⟩

theorem kk_eq {X f : V} (hX : X ∈ K) (hD : dom f ∈ F.P) (hDX : dom f ∈ X) :
    kk (m K) (K.chkEmb f) = K.chkEmb (app f (X ∩ sUnion (dom f))) := by
  rw [kk, ← K.chkEmb.map_dom, ← K.chkEmb.map_sUnion, m_inter hX hD hDX, K.chkEmb.map_app]

theorem coe_dom (f : 𝒳 K) : ((dom f : 𝒳 K) : V) = dom (f : V) :=
  Sub.eq₁ (M := 𝒳 K) (F := dom) (F' := dom) (by unfold dom opair; prove_same) f

/-- Łoś's theorem for the factor map, for the membership relation. -/
theorem kk_mem_iff {f f' : 𝒳 K} (hf : dom f ∈ G K) (hf' : dom f' ∈ G K) :
    (∃ c, c ∈ G K ∧ Pr c (dom f) ∧ Pr c (dom f') ∧
      ∀ x, x ∈ c → app f (x ∩ sUnion (dom f)) ∈ app f' (x ∩ sUnion (dom f'))) ↔
        kk (m K) (K.chkEmb f) ∈ kk (m K) (K.chkEmb f') := by
  obtain ⟨hD, hDc⟩ := mem_G.1 hf
  obtain ⟨hD', hDc'⟩ := mem_G.1 hf'
  have hpr : ∀ {c g : 𝒳 K}, Pr c (dom g) ↔ Pr (c : V) (dom (g : V)) := fun {c g} => by rw [pr_iff, coe_dom]
  rw [coe_dom] at hD hDc hD' hDc'
  have hR := fun c => Sub.iff₃ (M := 𝒳 K) (P := fun c f f' => ∀ x, x ∈ c → app f (x ∩ sUnion (dom f)) ∈
    app f' (x ∩ sUnion (dom f'))) (P' := fun c f f' => ∀ x, x ∈ c → app f (x ∩ sUnion (dom f)) ∈
    app f' (x ∩ sUnion (dom f'))) (by unfold app dom ran opair; prove_same) c f f'
  constructor
  · rintro ⟨c, hc, h1, h2, h3⟩
    obtain ⟨hcP, X₀, hX₀, hcX₀⟩ := mem_G.1 hc
    obtain ⟨X₁, hX₁, h4, h5⟩ := hDc.exists_ge hD hX₀
    obtain ⟨X, hX, h6, h7⟩ := hDc'.exists_ge hD' hX₁
    have hcX : Captures X c := F.captures_mono (isElem hX₁) h6 (mem_condK.1 hcP).1
      (F.captures_mono (isElem hX₀) h4 (mem_condK.1 hcP).1 hcX₀)
    rw [kk_eq hX hD (h6.1 _ h5.1), kk_eq hX hD' h7.1, K.chkEmb.mem_iff]
    have := (hR c).1 h3 _ hcX.2
    rwa [inter_inter_of (hpr.1 h1).1, inter_inter_of (hpr.1 h2).1] at this
  · intro h
    obtain ⟨X₀, hX₀, h1, h2⟩ := exists_mem_of₂ f.2.1 f'.2.1
    obtain ⟨X₁, hX₁, h4, h5⟩ := hDc.exists_ge hD hX₀
    obtain ⟨X, hX, h6, h7⟩ := hDc'.exists_ge hD' hX₁
    have hDX := hDc.captures hD hX (h6.1 _ h5.1)
    rw [kk_eq hX hD hDX.1, kk_eq hX hD' h7.1, K.chkEmb.mem_iff] at h
    have hE := isElem hX
    have hfM : (f : V) ∈ F.sb hE := ⟨h6.1 _ (h4.1 _ h1), f.2.2⟩
    have hfM' : (f' : V) ∈ F.sb hE := ⟨h6.1 _ (h4.1 _ h2), f'.2.2⟩
    have hZ1 : sUnion (dom (f : V)) ⊆ sUnion (dom (f : V)) ∪ sUnion (dom (f' : V)) := fun z hz => mem_union.2 (.inl hz)
    have hZ2 : sUnion (dom (f' : V)) ⊆ sUnion (dom (f : V)) ∪ sUnion (dom (f' : V)) := fun z hz => mem_union.2 (.inr hz)
    let c : V := sep (Pk F.κ (sUnion (dom (f : V)) ∪ sUnion (dom (f' : V)))) fun z => z ∩ sUnion (dom (f : V)) ∈ dom (f : V) ∧
      z ∩ sUnion (dom (f' : V)) ∈ dom (f' : V) ∧
        app (f : V) (z ∩ sUnion (dom (f : V))) ∈ app (f' : V) (z ∩ sUnion (dom (f' : V)))
    have hmem : ∀ z, z ∈ c ↔ z ∈ Pk F.κ (sUnion (dom (f : V)) ∪ sUnion (dom (f' : V))) ∧
        z ∩ sUnion (dom (f : V)) ∈ dom (f : V) ∧ z ∩ sUnion (dom (f' : V)) ∈ dom (f' : V) ∧
        app (f : V) (z ∩ sUnion (dom (f : V))) ∈ app (f' : V) (z ∩ sUnion (dom (f' : V))) := fun z => mem_sep
    have hcM : c ∈ F.sb hE := Sub.mem_of₃ (M := F.sb hE) (F := fun f f' k => sep (Pk k (sUnion (dom f) ∪ sUnion (dom f')))
      fun z => z ∩ sUnion (dom f) ∈ dom f ∧ z ∩ sUnion (dom f') ∈ dom f' ∧
        app f (z ∩ sUnion (dom f)) ∈ app f' (z ∩ sUnion (dom f')))
      (F' := fun f f' k => sep (Pk k (sUnion (dom f) ∪ sUnion (dom f')))
      fun z => z ∩ sUnion (dom f) ∈ dom f ∧ z ∩ sUnion (dom f') ∈ dom f' ∧
        app f (z ∩ sUnion (dom f)) ∈ app f' (z ∩ sUnion (dom f'))) (by
        unfold Pk SizeLt LeC IsInj IsFunc app dom ran prod opair; prove_same) hfM hfM' (F.κ_sub _)
    have hDM : dom (f : V) ∈ F.sb hE := ⟨hDX.1, P_mem_VΘ hD⟩
    have hDM' : dom (f' : V) ∈ F.sb hE := ⟨h7.1, P_mem_VΘ hD'⟩
    have hZM := Sub.union_mem (Sub.sUnion_mem hDM) (Sub.sUnion_mem hDM')
    obtain ⟨hU, hcP, hcX⟩ := captures_of_inter (F := F) hE hcM.1 hZM.1
      (union_mem_Vs F.sc.isLim (sUnion_mem_Vs F.sc.isLim (mem_condK.1 hD).1) (sUnion_mem_Vs F.sc.isLim (mem_condK.1 hD').1))
      (fun x hx => mem_Pk.1 ((hmem x).1 hx).1) ((hmem _).2 ⟨mem_Pk.2 ⟨fun z hz => (mem_inter.1 hz).2,
        SmallCard.subset (fun z hz => (mem_inter.1 hz).1) (mem_xP.1 (mem_xP_of hX)).2⟩, by
          rw [inter_inter_of hZ1, inter_inter_of hZ2]; exact ⟨hDX.2, h7.2, h⟩⟩)
    let c' : 𝒳 K := ⟨c, mem_𝒳_of hX hcM.1 hcM.2⟩
    refine ⟨c', ⟨hcP, X, hX, hcX⟩, hpr.2 ⟨?_, fun x hx => ((hmem x).1 hx).2.1⟩,
      hpr.2 ⟨?_, fun x hx => ((hmem x).1 hx).2.2.1⟩, (hR c').2 fun x hx => ((hmem x).1 hx).2.2.2⟩
    · change sUnion (dom (f : V)) ⊆ sUnion c; rw [hU]; exact hZ1
    · change sUnion (dom (f' : V)) ⊆ sUnion c; rw [hU]; exact hZ2

/-! ### The order type of `𝒳 ∩ δ` -/

/-- **Corollary 2.13** (`cor: X*unbounded`). `𝒳 ∩ δ` is unbounded in `δ`. -/
theorem unbounded {β : V} (hβ : β ∈ F.δ) : ∃ α, α ∈ 𝒳 K ∧ α ∈ F.δ ∧ β ∈ α := by
  obtain ⟨X₀, hX₀⟩ := K.exists_mem
  obtain ⟨X, hX, -, y, hy, hyP, hβy⟩ := meets (K := K) (D := fun Y => ∃ y, y ∈ Y ∧ y ∈ Pk F.δ (Vs F.Θ) ∧ β ∈ y)
    (by prove_def) hX₀ fun Y hY _ => F.covering hY (F.ord_memΘ (F.limΘ.1.trans hβ F.δ_memΘ))
  have hyM : y ∈ 𝒳 K := mem_𝒳_of hX hy (F.closedΘ y (mem_Pk.1 hyP).1 (mem_Pk.1 hyP).2)
  have h1 : dl F.δ y ∈ F.δ := dl_mem F.smallδ (mem_Pk.1 hyP).2
  have h2 : β ⊆ dl F.δ y := fun z hz => mem_sUnion.2 ⟨β, mem_inter.2 ⟨hβy, hβ⟩, hz⟩
  exact ⟨succ (dl F.δ y), Sub.succ_mem (Sub.sUnion_mem (Sub.inter_mem hyM (δ' K).2)), F.sc.isLim.2.2 _ h1,
    ((F.ordδ.mem hβ).mem_succ_iff (F.ordδ.mem h1)).2 h2⟩

variable (K) in
theorem dirClosed_Xs : DirClosed F.κ F.Xs.P F.Xs.R := dirClosed_xR F.smallκ

/-- **Lemma 2.14** (`lemma:computation transitive collapse`), the order type of `𝒳 ∩ δ`: it is not less than `κ`, because `𝕏^*` does not add
short cofinal sequences in `δ`. Every `ξ ∈ κ` is the order type of `X ∩ ρ` for some `X ∈ K` and `ρ ∈ X ∩ δ`.

Departure from the paper: for the full tower, the paper infers that the order type is `δ` from the unboundedness of `𝒳 ∩ δ` in `δ`. This also needs that
`𝕏^*` adds no cofinal sequence in `δ` of length less than `δ`. The proof here is the paper's argument for the countable tower, applied to both towers. -/
theorem exists_otp {ξ : V} (hξκ : ξ ∈ F.κ) :
    ∃ X ρ, X ∈ K ∧ ρ ∈ X ∧ ρ ∈ F.δ ∧ col (X ∩ ρ) (X ∩ ρ) = ξ := by
  have hξ : ξ ∈ F.δ := F.κ_subset ξ hξκ
  let i := K.chkEmb
  have hδO : IsOrd (i F.δ) := i.isOrd_iff.2 F.ordδ
  let A : K.Ext := m K ∩ i F.δ
  have hAm : ∀ {α : V}, i α ∈ A ↔ α ∈ 𝒳 K ∧ α ∈ F.δ := by
    intro α; rw [mem_inter, chk_mem_m, i.mem_iff]
  have hAi : ∀ a, a ∈ A → ∃ α, α ∈ 𝒳 K ∧ α ∈ F.δ ∧ a = i α := fun a ha => by
    obtain ⟨α, hα, rfl⟩ := mem_m.1 (mem_inter.1 ha).1
    exact ⟨α, hα, i.mem_iff.1 (mem_inter.1 ha).2, rfl⟩
  have hAO : ∀ a, a ∈ A → IsOrd a := fun a ha => hδO.mem (mem_inter.1 ha).2
  have hξO : IsOrd (i ξ) := i.isOrd_iff.2 (F.ordδ.mem hξ)
  have hξA : i ξ ∈ col A A := by
    by_contra hcon
    -- otherwise a cofinal function from an ordinal below `δ` is in the ground model
    have h1 : col A A ⊆ i ξ := (hξO.not_mem_iff (isOrd_otp hAO)).1 hcon
    obtain ⟨θ, hθκ, hθe⟩ : ∃ θ, θ ∈ F.κ ∧ col A A = i θ := by
      have h2 : col A A ∈ i (succ ξ) := by
        rw [i.map_succ]; exact ((isOrd_otp hAO).mem_succ_iff hξO).2 h1
      obtain ⟨θ, hθ, h3⟩ := i.mem_map.1 h2
      exact ⟨θ, F.ordκ.trans hθ (F.limκ.2.2 ξ hξκ), h3⟩
    have hθ : θ ∈ F.δ := F.κ_subset θ hθκ
    have hf : IsFunc (repl A fun a => opair (col A a) a) (i θ) (i F.δ) := by
      refine ⟨fun p hp => ?_, fun t ht => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hp
        exact opair_mem_prod.2 ⟨hθe ▸ mem_col.2 ⟨a, ha, ha, rfl⟩, (mem_inter.1 ha).2⟩
      · rw [← hθe] at ht
        obtain ⟨a, ha, -, rfl⟩ := mem_col.1 ht
        refine ⟨a, (mem_repl).2 ⟨a, ha, rfl⟩, fun b hb => ?_⟩
        obtain ⟨c, hc, h2⟩ := (mem_repl).1 hb
        obtain ⟨h3, rfl⟩ := opair_inj.1 h2
        exact ((isExt_of_isOrd hAO).col_inj ha hc h3).symm
    obtain ⟨f₀, hf₀, h2⟩ := K.exists_eq_chk F.smallκ (dirClosed_Xs) ⟨θ, hθκ, .refl _⟩ hf
    obtain ⟨β, hβ, h3⟩ := F.smallδ.bounded (F := app f₀) ⟨θ, hθ, .refl _⟩ (by prove_def) fun t ht => hf₀.app_mem ht
    obtain ⟨α, hα, hαδ, hβα⟩ := unbounded (K := K) hβ
    have h4 : i α ∈ A := hAm.2 ⟨hα, hαδ⟩
    have h5 : col A (i α) ∈ i θ := hθe ▸ mem_col.2 ⟨_, h4, h4, rfl⟩
    obtain ⟨t, ht, h6⟩ := i.mem_map.1 h5
    have h7 : opair (i t) (i α) ∈ i f₀ := by
      change _ ∈ K.val (chk f₀)
      rw [← h2, ← h6]; exact (mem_repl).2 ⟨_, h4, rfl⟩
    rw [← i.map_opair, i.mem_iff, hf₀.opair_mem_iff ht] at h7
    exact mem_irrefl β ((F.ordδ.mem hβ).trans hβα (h7 ▸ h3 t ht))
  obtain ⟨a, ha, -, h1⟩ := mem_col.1 hξA
  obtain ⟨ρ, ⟨⟨X, hX, hρX⟩, -⟩, hρ, rfl⟩ := hAi a ha
  refine ⟨X, ρ, hX, hρX, hρ, i.inj ?_⟩
  rw [i.map_col]
  refine Eq.trans ?_ h1.symm
  rw [(hAO _ ha).col_eq_otp]
  have h2 : A ∩ i ρ = i (X ∩ ρ) := ext fun u => by
    rw [mem_inter]
    constructor
    · rintro ⟨h3, h4⟩
      obtain ⟨α, hα, -, rfl⟩ := hAi u h3
      rw [i.mem_iff] at h4 ⊢
      have h5 : α ∈ Vs (dl F.δ X) := by
        have h6 := F.mem_dl (isElem hX) hρX hρ
        have h7 := isOrd_dl F.ordδ X
        exact (mem_Vs h7).2 (by rw [rk_ord ((F.ordδ.mem hρ).mem h4)]; exact h7.trans h4 h6)
      exact mem_inter.2 ⟨(inX_iff hX h5).1 hα.1, h4⟩
    · intro h3
      obtain ⟨α, hα, rfl⟩ := i.mem_map.1 h3
      obtain ⟨h4, h5⟩ := mem_inter.1 hα
      have h6 := F.ordδ.trans h5 hρ
      exact ⟨hAm.2 ⟨mem_𝒳_of hX h4 (F.ord_memΘ (F.limΘ.1.trans h6 F.δ_memΘ)), h6⟩, i.mem_iff.2 h5⟩
  rw [h2]

/-- **Lemma 2.14** (`lemma:computation transitive collapse`), the collapse of `δ`: it is `κ`, which is `δ` for the full tower and `ω₁` for the
countable tower. -/
theorem e_δ : e K (δ' K) = K.chkEmb F.κ := by
  let i := K.chkEmb
  change col (m K) (i F.δ) = i F.κ
  have hotp : ∀ {X ρ : V}, X ∈ K → ρ ∈ X → ρ ∈ F.δ → col (m K) (i ρ) = i (col (X ∩ ρ) (X ∩ ρ)) := fun {X ρ} hX hρX hρ => by
    rw [(i.isOrd_iff.2 (F.ordδ.mem hρ)).col_eq_otp, i.map_col]
    have h2 : m K ∩ i ρ = i (X ∩ ρ) := ext fun u => by
      rw [mem_inter]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨α, hα, rfl⟩ := mem_m.1 h3
        have h4 : α ∈ ρ := i.mem_iff.1 h4
        refine i.mem_iff.2 (mem_inter.2 ⟨(inX_iff hX ?_).1 hα.1, h4⟩)
        have h7 := isOrd_dl F.ordδ X
        exact (mem_Vs h7).2 (by
          rw [rk_ord ((F.ordδ.mem hρ).mem h4)]; exact h7.trans h4 (F.mem_dl (isElem hX) hρX hρ))
      · intro h3
        obtain ⟨α, hα, rfl⟩ := i.mem_map.1 h3
        obtain ⟨h4, h5⟩ := mem_inter.1 hα
        exact ⟨chk_mem_m.2 (mem_𝒳_of hX h4 (F.ord_memΘ (F.limΘ.1.trans (F.ordδ.trans h5 hρ) F.δ_memΘ))), i.mem_iff.2 h5⟩
    rw [h2]
  refine ext fun u => ?_
  rw [mem_col]
  constructor
  · -- a proper initial segment of `𝒳 ∩ δ` is contained in a condition
    rintro ⟨ρ', hρ', hρm, rfl⟩
    obtain ⟨ρ, hρ, rfl⟩ := i.mem_map.1 hρ'
    obtain ⟨⟨X, hX, hρX⟩, -⟩ := chk_mem_m.1 hρm
    rw [hotp hX hρX hρ, i.mem_iff]
    have hO : ∀ a, a ∈ X ∩ ρ → IsOrd a := fun a ha => (F.ordδ.mem hρ).mem (mem_inter.1 ha).2
    have h1 : col (X ∩ ρ) (X ∩ ρ) ≼ᶜ X := by
      refine (leC_of_surj (x := X ∩ ρ) (F := col (X ∩ ρ)) fun b hb => ?_).trans (leC_of_subset fun z hz => (mem_inter.1 hz).1)
      obtain ⟨a, ha, -, rfl⟩ := mem_col.1 hb
      exact ⟨a, ha, rfl⟩
    by_contra hcon
    exact F.cardκ.sizeLt_iff.1 (mem_xP.1 (K.mem_P hX)).2
      ((leC_of_subset (((isOrd_otp hO).not_mem_iff F.ordκ).1 hcon)).trans h1)
  · intro hu
    obtain ⟨ξ, hξ, rfl⟩ := i.mem_map.1 hu
    obtain ⟨X, ρ, hX, hρX, hρ, h⟩ := exists_otp (K := K) hξ
    have hρM : ρ ∈ 𝒳 K := mem_𝒳_of hX hρX (F.ord_memΘ (F.limΘ.1.trans hρ F.δ_memΘ))
    exact ⟨i ρ, i.mem_iff.2 hρ, chk_mem_m.2 hρM, by rw [hotp hX hρX hρ, h]⟩

/-! ### Surjectivity of the factor map -/

@[defn] protected theorem DP.memE {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => F.MemE (f c) (g c) := by unfold Frame.MemE; prove_def

theorem isFn_iff' {f : 𝒳 K} : IsFn f (dom f) ↔ IsFn (f : V) (dom (f : V)) :=
  Sub.iff₁ (M := 𝒳 K) (P := fun f => IsFn f (dom f)) (P' := fun f => IsFn f (dom f))
    (by unfold IsFn IsFunc dom ran prod opair; prove_same) f

/-- A function of a condition of `K` with a captured domain gives a value of the factor map. -/
theorem kk_eq_of {X D h x : V} (hX : X ∈ K) (hh : h ∈ F.sb (isElem hX)) (hD : D ∈ F.P) (hDX : Captures X D)
    (hhD : IsFn h D) (hx : app h (X ∩ sUnion D) = x) :
    ∃ f : 𝒳 K, dom f ∈ G K ∧ IsFn f (dom f) ∧ kk (m K) (K.chkEmb f) = K.chkEmb x := by
  have hdom : dom h = D := hhD.dom_eq
  let f : 𝒳 K := ⟨h, mem_𝒳_of hX hh.1 hh.2⟩
  have h1 : ((dom f : 𝒳 K) : V) = D := (coe_dom f).trans hdom
  refine ⟨f, mem_G.2 ⟨h1 ▸ hD, h1 ▸ ⟨X, hX, hDX⟩⟩, isFn_iff'.2 ?_, ?_⟩
  · change IsFn h (dom h); rwa [hdom]
  · change kk (m K) (K.chkEmb h) = _
    rw [kk_eq hX (by rwa [hdom]) (by rw [hdom]; exact hDX.1), hdom, hx]

/-- The factor map is onto `V_Θ`. -/
theorem exists_kk_eq {x : V} (hx : x ∈ Vs F.Θ) :
    ∃ f : 𝒳 K, dom f ∈ G K ∧ IsFn f (dom f) ∧ kk (m K) (K.chkEmb f) = K.chkEmb x := by
  obtain ⟨X₀, hX₀⟩ := K.exists_mem
  rcases F.κ_eq with hκ | hκ
  · -- the full tower: `x` is the value of an enumeration at the order type of `𝒳 ∩ ρ`
    obtain ⟨X₁, hX₁, -, y, hy, hyP, hxy⟩ := meets (K := K) (D := fun Y => ∃ y, y ∈ Y ∧ y ∈ Pk F.δ (Vs F.Θ) ∧ x ∈ y)
      (by prove_def) hX₀ fun Y hY _ => F.covering hY hx
    have hyΘ : y ∈ Vs F.Θ := F.closedΘ y (mem_Pk.1 hyP).1 (mem_Pk.1 hyP).2
    obtain ⟨g, ⟨hg, hgΘ⟩, ξ, hξ, hgξ⟩ : ∃ g, g ∈ F.sb (isElem hX₁) ∧ ∃ ξ, ξ ∈ F.δ ∧ app g ξ = x := by
      obtain ⟨ζ, g, h1, h2⟩ := (Sub.iff₂ (M := F.sb (isElem hX₁)) (P := fun δ y => ∃ ζ g, ζ ∈ δ ∧ IsBij g ζ y)
        (P' := fun δ y => ∃ ζ g, ζ ∈ δ ∧ IsBij g ζ y) (by unfold IsBij IsFunc app ran prod opair; prove_same)
          ⟨F.δ, F.δ_sub _⟩ ⟨y, hy, hyΘ⟩).2 (by
            obtain ⟨ζ, hζ, g, hg⟩ := exists_isBij F.sc.isCard (mem_Pk.1 hyP).2; exact ⟨ζ, g, hζ, hg⟩)
      have h3 := (Sub.iff₃ (M := F.sb (isElem hX₁)) (P := IsBij) (P' := IsBij)
        (by unfold IsBij IsFunc app ran prod opair; prove_same) g ζ ⟨y, hy, hyΘ⟩).1 h2
      obtain ⟨ξ, hξ, h4⟩ := h3.2.2 x hxy
      exact ⟨g, g.2, ξ, F.ordδ.trans hξ (Sub.coe_mem.2 h1), h4⟩
    obtain ⟨X₂, ρ, hX₂, hρX₂, hρ, hotp⟩ := exists_otp (K := K) (hκ ▸ hξ)
    obtain ⟨X, hX, h1, h2⟩ := exists_common hX₁ hX₂
    have hρΘ : ρ ∈ Vs F.Θ := F.ord_memΘ (F.limΘ.1.trans hρ F.δ_memΘ)
    have hE := isElem hX
    have hρM : ρ ∈ F.sb hE := ⟨h2.1 ρ hρX₂, hρΘ⟩
    have hXρ : X ∩ ρ = X₂ ∩ ρ := ext fun z => by
      simp only [mem_inter]
      refine and_congr_left fun hz => (h2.mem_iff ?_).symm
      have h7 := isOrd_dl F.ordδ X₂
      exact (mem_Vs h7).2 (by
        rw [rk_ord ((F.ordδ.mem hρ).mem hz)]; exact h7.trans hz (F.mem_dl (isElem hX₂) hρX₂ hρ))
    obtain ⟨hU, hP, hc⟩ := captures_of_inter (F := F) hE (c := power ρ) (Z := ρ) (Sub.power_mem hρM).1 hρM.1
      (ord_mem_Vs F.sc.isLim hρ) (fun z hz => ⟨mem_power.1 hz, hκ ▸ ⟨ρ, hρ, leC_of_subset (mem_power.1 hz)⟩⟩)
      (mem_power.2 fun z hz => (mem_inter.1 hz).2)
    refine kk_eq_of hX (h := lam (power ρ) fun z => app g (col z z)) ?_ hP hc (isFn_lam _) ?_
    · exact Sub.mem_of₂ (M := F.sb hE) (F := fun ρ g => lam (power ρ) fun z => app g (col z z))
        (F' := fun ρ g => lam (power ρ) fun z => app g (col z z))
        (by unfold lam col app ran opair; prove_same) hρM ⟨h1.1 g hg, hgΘ⟩
    · rw [hU, app_lam (mem_power.2 fun z hz => (mem_inter.1 hz).2), hXρ, hotp, hgξ]
  · -- the countable tower: `x` is coded by the supremum of `𝒳 ∩ μ`
    obtain ⟨X, hX, -, hE'⟩ := meets (K := K) (D := F.MemE x) (by prove_def) hX₀ fun Y hY _ => F.dense_E hκ hY hx
    obtain ⟨z, g, ζ, μ, S, ⟨hz, hg, hζ, hμ, hS⟩, ⟨hxz, hzP, hζδ, hgb⟩, ⟨hζμ, hμδ, hμm, hsp⟩, i, hi, hgi, hiS⟩ := hE'
    have hE := isElem hX
    have hs := (mem_xP.1 (mem_xP_of hX)).2
    have hzΘ : z ∈ Vs F.Θ := F.closedΘ z (mem_Pk.1 hzP).1 (mem_Pk.1 hzP).2
    have hordΘ : ∀ {α : V}, α ∈ F.δ → α ∈ Vs F.Θ := fun h => F.ord_memΘ (F.limΘ.1.trans h F.δ_memΘ)
    have hprodΘ : ∀ {f a b : V}, f ⊆ prod a b → a ∈ Vs F.Θ → b ∈ Vs F.Θ → f ∈ Vs F.Θ := fun h ha hb =>
      isTrans_mem_Vs F.limΘ h (prod_mem_Vs F.limΘ ha hb)
    have hgΘ : g ∈ Vs F.Θ := hprodΘ hgb.1.1 (hordΘ hζδ) hzΘ
    have hμM : μ ∈ F.sb hE := ⟨hμ, hordΘ hμδ⟩
    obtain ⟨hU, hP, hc⟩ := captures_of_inter (F := F) hE (c := Pk F.κ μ) (Z := μ)
      (Sub.mem_of₂ (M := F.sb hE) (F := Pk) (F' := Pk) (by
        unfold Pk SizeLt LeC IsInj IsFunc app ran prod opair; prove_same) (F.κ_sub _) hμM).1 hμ
      (ord_mem_Vs F.sc.isLim hμδ) (fun z hz => mem_Pk.1 hz)
      (mem_Pk.2 ⟨fun z hz => (mem_inter.1 hz).2, SmallCard.subset (fun z hz => (mem_inter.1 hz).1) hs⟩)
    obtain ⟨hS, hSΘ⟩ := mem_inter.1 hS
    refine kk_eq_of hX (h := lam (Pk F.κ μ) fun w => app g (sUnion (sep ζ fun j => sUnion w ∈ app S j))) ?_ hP hc
      (isFn_lam _) ?_
    · exact Sub.mem_of_fin (M := F.sb hE) (F := fun c : Fin 5 → F.sb hE => lam (Pk (c 0) (c 1)) fun w =>
          app (c 2) (sUnion (sep (c 3) fun j => sUnion w ∈ app (c 4) j)))
        (F' := fun c : Fin 5 → V => lam (Pk (c 0) (c 1)) fun w =>
          app (c 2) (sUnion (sep (c 3) fun j => sUnion w ∈ app (c 4) j)))
        (by unfold lam Pk SizeLt LeC IsInj IsFunc app ran prod opair; prove_same)
        ![⟨F.κ, F.κ_sub _⟩, ⟨μ, hμM⟩, ⟨g, hg, hgΘ⟩, ⟨ζ, hζ, hordΘ hζδ⟩, ⟨S, hS, hSΘ⟩]
    · rw [hU, app_lam (mem_Pk.2 ⟨fun z hz => (mem_inter.1 hz).2, SmallCard.subset (fun z hz => (mem_inter.1 hz).1) hs⟩)]
      rw [show sep ζ (fun j => sUnion (X ∩ μ) ∈ app S j) = upair i i from ext fun j => by
        rw [mem_sep, mem_upair, or_self]
        exact ⟨fun h => hsp.2 j h.1 i hi _ h.2 hiS, fun h => h ▸ ⟨hi, hiS⟩⟩]
      rw [show sUnion (upair i i) = i from ext fun z => by simp, hgi]

end Frame

end UltimateL
