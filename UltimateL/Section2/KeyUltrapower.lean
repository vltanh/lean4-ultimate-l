module

public import UltimateL.Section2.Collapse

/-!
# The key ultrapower lemma

Let `N ∈ 𝒳` be a transitive set. In `𝒳[G]`, the ultrapower of `N` by `G` is well founded (`Frame.exists_isColl`), and
the factor map `k` is its Mostowski collapse, onto `N` (`Frame.isColl_value`, `Frame.exists_fnS`). So the elements of
`V_Θ` are in `𝒳[G]` (`Frame.exists_ε_eq`), and so is the trace of `𝒳` on `N` (`Frame.exists_ε_trace`).

"In `𝒳[G]`" means in the range of the embedding `ε : 𝒳[G] → V[K]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

namespace Frame

variable {F : Frame V} {K : Generic F.Xs}

omit [IsZFC V] in
theorem _root_.SetModel.sUnion_upair_inter [IsZ V] {v N : V} (h : v ∈ N) : sUnion (upair v v ∩ N) = v := ext fun w => by
  rw [mem_sUnion]
  constructor
  · rintro ⟨y, hy, hw⟩
    rw [mem_inter, mem_upair, or_self] at hy
    exact hy.1 ▸ hw
  · exact fun hw => ⟨v, mem_inter.2 ⟨by simp, h⟩, hw⟩

omit [IsZFC V] in
theorem _root_.SetModel.sUnion_upair_inter_of_notMem [IsZ V] {v N : V} (h : v ∉ N) : sUnion (upair v v ∩ N) = ∅ :=
  eq_empty_iff.2 fun w hw => by
    obtain ⟨y, hy, -⟩ := mem_sUnion.1 hw
    rw [mem_inter, mem_upair, or_self] at hy
    exact h (hy.1 ▸ hy.2)

/-- The relation `f ∈ f'` modulo `G`, in terms of the factor map. -/
theorem er_iff {f f' : 𝒳 K} (hf : dom f ∈ G K) (hf' : dom f' ∈ G K) :
    Er (G K).gen ((G K).chkEmb f) ((G K).chkEmb f') ↔ kk (m K) (K.chkEmb f) ∈ kk (m K) (K.chkEmb f') :=
  ((G K).er_gen).trans (kk_mem_iff hf hf')

theorem isTrans_coe {N : 𝒳 K} : IsTrans N ↔ IsTrans (N : V) :=
  Sub.iff₁ (M := 𝒳 K) (P := IsTrans) (P' := IsTrans) (by unfold SetModel.IsTrans; prove_same) N

/-- A function of `𝒳` with domain in `G` that represents an element of the transitive set `N` can be chosen with values
in `N`. -/
theorem exists_fnS {N : 𝒳 K} (hN : IsTrans N) {x : V} (hx : x ∈ (N : V)) :
    ∃ f : 𝒳 K, f ∈ fnS (P𝒳 K).P N ∧ dom f ∈ G K ∧ kk (m K) (K.chkEmb f) = K.chkEmb x := by
  have hNV := isTrans_coe.1 hN
  have h0 : (∅ : 𝒳 K) ∈ N := hN.empty_mem (by
    have := (Sub.iff₁ (M := 𝒳 K) (P := fun N => ∃ x, x ∈ N) (P' := fun N => ∃ x, x ∈ N) (by prove_same) N).2 ⟨x, hx⟩
    exact this)
  obtain ⟨f₁, h2, h1, h3⟩ := exists_kk_eq (K := K) (isTrans_Vs F.limΘ.1 _ N.2.2 x hx)
  let f : 𝒳 K := lam (dom f₁) fun z => sUnion (upair (app f₁ z) (app f₁ z) ∩ N)
  have hfn : IsFn f (dom f₁) := isFn_lam _
  have hdom : dom f = dom f₁ := hfn.dom_eq
  have hval : ∀ z, z ∈ dom f₁ → app f z = sUnion (upair (app f₁ z) (app f₁ z) ∩ N) := fun z hz => app_lam hz
  refine ⟨f, mem_fnS.2 ⟨hdom ▸ (G K).mem_P h2, hdom ▸ hfn, fun z hz => ?_⟩, hdom ▸ h2, ?_⟩
  · rw [hdom] at hz
    rw [hval z hz]
    by_cases h : app f₁ z ∈ N
    · rwa [sUnion_upair_inter h]
    · rwa [sUnion_upair_inter_of_notMem h]
  · have hcf : (f : V) = lam (dom (f₁ : V)) fun z => sUnion (upair (app (f₁ : V) z) (app (f₁ : V) z) ∩ (N : V)) :=
      Sub.eq₂ (M := 𝒳 K) (F := fun f₁ N => lam (dom f₁) fun z => sUnion (upair (app f₁ z) (app f₁ z) ∩ N))
        (F' := fun f₁ N => lam (dom f₁) fun z => sUnion (upair (app f₁ z) (app f₁ z) ∩ N))
        (by unfold lam app ran dom opair; prove_same) f₁ N
    have hdomV : dom (f : V) = dom (f₁ : V) := by rw [← coe_dom, ← coe_dom, hdom]
    obtain ⟨hP, hc⟩ := mem_G.1 h2
    rw [coe_dom] at hP hc
    obtain ⟨X, hX, hXc⟩ := hc
    rw [kk_eq hX hP hXc.1, K.chkEmb.eq_iff] at h3
    rw [kk_eq hX (by rwa [hdomV]) (by rw [hdomV]; exact hXc.1), K.chkEmb.eq_iff, hdomV, hcf, app_lam hXc.2, h3]
    exact sUnion_upair_inter hx

/-- **Lemma** (`lemma: key ultrapower`), the values of the collapse. The factor map is the Mostowski collapse of the
ultrapower of the transitive set `N` by `G`. -/
theorem isColl_value {N : 𝒳 K} (hN : IsTrans N) {c : (G K).Ext}
    (hc : IsColl (G K).gen ((G K).chkEmb (fnS (P𝒳 K).P N)) c) {f : 𝒳 K} (hf : f ∈ fnS (P𝒳 K).P N) (hfG : dom f ∈ G K) :
    ε K (app c ((G K).chkEmb f)) = kk (m K) (K.chkEmb f) := by
  rw [(G K).isColl_iff] at hc
  let S : 𝒳 K := fnS (P𝒳 K).P N
  -- the statement inside `V[K]`
  let Q : K.Ext → Prop := fun v => ∀ h, h ∈ m K → h ∈ K.chkEmb S → dom h ∈ capt K → kk (m K) h = v →
    app (ε K c) (col (m K) h) = v
  have hcapt : ∀ h : 𝒳 K, dom (K.chkEmb h) ∈ capt K ↔ dom h ∈ G K := fun h => by
    rw [← K.chkEmb.map_dom, mem_capt, mem_G, coe_dom]
    constructor
    · rintro ⟨a, h1, h2, h3⟩; rw [K.chkEmb.eq_iff] at h3; exact h3 ▸ ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨_, h1, h2, rfl⟩
  have hε : ∀ h : 𝒳 K, app (ε K c) (col (m K) (K.chkEmb h)) = ε K (app c ((G K).chkEmb h)) := fun h => by
    rw [(ε K).map_app, (G K).chkEmb_apply, ε_chk, e_apply]
  have key : ∀ v, Q v := fun v => by
    refine mem_induction (P := Q) (by prove_def) (fun v ih h hm hS hd hv => ?_) v
    obtain ⟨h, hhM, rfl⟩ := mem_m.1 hm
    lift h to 𝒳 K using hhM
    have hdG := (hcapt h).1 hd
    have hhS : h ∈ S := Sub.coe_mem.1 (K.chkEmb.mem_iff.1 hS)
    rw [hε]
    refine ext fun z => ?_
    rw [(ε K).mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨f', h1, h2, h3, rfl⟩ := (hc h hhS hdG w).1 hw
      rw [er_iff h2 hdG, hv] at h3
      rw [← hε, ih _ h3 _ (chk_mem_m.2 f'.2) (K.chkEmb.mem_iff.2 (Sub.coe_mem.2 h1)) ((hcapt f').2 h2) rfl]
      exact h3
    · intro hz
      -- the elements of the value are elements of `N`
      obtain ⟨hP, X, hX, hXc⟩ := mem_G.1 hdG
      rw [coe_dom] at hP hXc
      rw [← hv, kk_eq hX hP hXc.1] at hz
      obtain ⟨z, hz', rfl⟩ := K.chkEmb.mem_map.1 hz
      have hN1 : app (h : V) (X ∩ sUnion (dom (h : V))) ∈ (N : V) := by
        have h1 := (Sub.iff₃ (M := 𝒳 K) (P := fun h D N => ∀ x, x ∈ D → app h x ∈ N)
          (P' := fun h D N => ∀ x, x ∈ D → app h x ∈ N) (by unfold app ran opair; prove_same) h (dom h) N).1 (mem_fnS.1 hhS).2.2
        exact h1 _ (by rw [coe_dom]; exact hXc.2)
      obtain ⟨f', h1, h2, h3⟩ := exists_fnS hN (isTrans_coe.1 hN _ hN1 z hz')
      have h4 : kk (m K) (K.chkEmb f') ∈ kk (m K) (K.chkEmb h) := by
        rw [h3, kk_eq hX hP hXc.1, K.chkEmb.mem_iff]; exact hz'
      refine ⟨_, (hc h hhS hdG _).2 ⟨f', h1, h2, (er_iff h2 hdG).2 h4, rfl⟩, ?_⟩
      rw [← hε, ih _ (hv ▸ h4) _ (chk_mem_m.2 f'.2) (K.chkEmb.mem_iff.2 (Sub.coe_mem.2 h1)) ((hcapt f').2 h2) rfl, h3]
  rw [← hε]
  exact key _ _ (chk_mem_m.2 f.2) (K.chkEmb.mem_iff.2 (Sub.coe_mem.2 hf)) ((hcapt f).2 hfG) rfl

/-- **Lemma** (`lemma: key ultrapower`), well-foundedness. The ultrapower by `G` of a transitive set of `𝒳` has a Mostowski
collapse in `𝒳[G]`. -/
theorem exists_isColl (N : 𝒳 K) : ∃ c, IsColl (G K).gen ((G K).chkEmb (fnS (P𝒳 K).P N)) c := by
  let S : 𝒳 K := fnS (P𝒳 K).P N
  let S₀ : (G K).Ext := sep ((G K).chkEmb S) fun f => dom f ∈ (G K).gen
  have hS₀ : ∀ f, f ∈ S₀ ↔ f ∈ (G K).chkEmb S ∧ dom f ∈ (G K).gen := fun f => mem_sep
  have hS₁ : ∀ u, u ∈ S₀ → ∃ f : 𝒳 K, f ∈ S ∧ dom f ∈ G K ∧ u = (G K).chkEmb f := fun u hu => by
    obtain ⟨h1, h2⟩ := (hS₀ u).1 hu
    obtain ⟨f, hf, rfl⟩ := (G K).chkEmb.mem_map.1 h1
    rw [← (G K).chkEmb.map_dom] at h2
    exact ⟨f, hf, (G K).chk_mem_gen.1 h2, rfl⟩
  obtain ⟨c, hc⟩ := exists_collapse (S := S₀) (R := fun a b => Er (G K).gen a b) (by prove_def) fun B hB h0 => by
    -- a minimal value of the factor map
    let Z : K.Ext := repl (sep (m K) fun h => col (m K) h ∈ ε K B) (kk (m K))
    have hZ : ∀ v, v ∈ Z ↔ ∃ h, (h ∈ m K ∧ col (m K) h ∈ ε K B) ∧ v = kk (m K) h := fun v => by
      rw [mem_repl]; exact exists_congr fun h => and_congr_left' (mem_sep)
    have hmem : ∀ f : 𝒳 K, (G K).chkEmb f ∈ B → kk (m K) (K.chkEmb f) ∈ Z := fun f hf =>
      (hZ _).2 ⟨_, ⟨chk_mem_m.2 f.2, by
        rw [← e_apply, ← ε_chk, ← Generic.chkEmb_apply]; exact (ε K).mem_iff.2 hf⟩, rfl⟩
    obtain ⟨x, hx⟩ := h0
    obtain ⟨f, -, -, rfl⟩ := hS₁ x (hB x hx)
    obtain ⟨v, hv, hmin⟩ := exists_disjoint (nonempty_iff.2 ⟨_, hmem f hx⟩)
    obtain ⟨h, ⟨h1, h2⟩, rfl⟩ := (hZ v).1 hv
    obtain ⟨h, hhM, rfl⟩ := mem_m.1 h1
    lift h to 𝒳 K using hhM
    rw [← e_apply, ← ε_chk, ← Generic.chkEmb_apply, (ε K).mem_iff] at h2
    refine ⟨_, h2, fun y hy hyh => ?_⟩
    obtain ⟨f₁, -, hf₁, h3⟩ := hS₁ _ (hB _ h2)
    obtain rfl := (G K).chkEmb.inj h3
    obtain ⟨f₂, -, hf₂, rfl⟩ := hS₁ y (hB y hy)
    exact hmin _ ((er_iff hf₂ hf₁).1 hyh) (hmem f₂ hy)
  refine ⟨c, fun f hf hfg z => ?_⟩
  rw [hc f ((hS₀ f).2 ⟨hf, hfg⟩) z]
  exact exists_congr fun f' => by rw [hS₀, and_assoc]

/-- The elements of `V_Θ` are in `𝒳[G]`. -/
theorem exists_ε_eq {x : V} (hx : x ∈ Vs F.Θ) : ∃ w, ε K w = K.chkEmb x := by
  obtain ⟨f, h2, h1, h3⟩ := exists_kk_eq (K := K) hx
  obtain ⟨l, -, hl, hfl, -⟩ := exists_isAlg_mem f
  have hf : f ∈ fnS (P𝒳 K).P (Vs l) :=
    mem_fnS.2 ⟨(G K).mem_P h2, h1, fun z _ => app_mem_Vs hl hfl⟩
  obtain ⟨c, hc⟩ := exists_isColl (K := K) (Vs l)
  exact ⟨_, (isColl_value (isTrans_Vs hl.1) hc hf h2).trans h3⟩

theorem capt_one : Capt K (upair ∅ ∅) := by
  obtain ⟨X, hX⟩ := K.exists_mem
  have h0 := (Sub.empty_mem (M := F.sb (isElem hX)))
  refine ⟨X, hX, (Sub.singleton_mem h0).1, ?_⟩
  rw [show X ∩ sUnion (upair ∅ ∅) = ∅ from ext fun z => by simp]
  simp

theorem one_mem_G : (upair ∅ ∅ : 𝒳 K) ∈ G K := by
  have h : ((upair ∅ ∅ : 𝒳 K) : V) = upair ∅ ∅ :=
    Sub.eq₁ (M := 𝒳 K) (F := fun _ => upair ∅ ∅) (F' := fun _ => upair ∅ ∅) (by prove_same) (δ' K)
  exact mem_G.2 (h ▸ ⟨one_mem, capt_one⟩)

/-- The factor map at a constant function. -/
theorem kk_cstF (x : 𝒳 K) : kk (m K) (K.chkEmb (cstF x : 𝒳 K)) = K.chkEmb x := by
  rw [show ((cstF x : 𝒳 K) : V) = cstF (x : V) from
    Sub.eq₁ (M := 𝒳 K) (F := cstF) (F' := cstF) (by unfold cstF opair; prove_same) x, K.chkEmb.map_cstF, kk, dom_cstF,
    show m K ∩ sUnion (upair ∅ ∅) = ∅ from ext fun z => by simp, app_cstF]

/-- The trace of `𝒳` on a transitive set `N ∈ 𝒳` is in `𝒳[G]`: it is the set of the values of the collapse of the
ultrapower of `N` at the constant functions. -/
theorem exists_ε_trace {N : 𝒳 K} (hN : IsTrans N) : ∃ w, ε K w = m K ∩ K.chkEmb N := by
  obtain ⟨c, hc⟩ := exists_isColl N
  have h1 : ∀ x : 𝒳 K, x ∈ N → ε K (app c ((G K).chkEmb (cstF x))) = K.chkEmb x := fun x hx =>
    (isColl_value hN hc (cstF_mem_fnS ((G K).mem_P one_mem_G) hx) (by rw [dom_cstF]; exact one_mem_G)).trans (kk_cstF x)
  refine ⟨repl ((G K).chkEmb N) fun x => app c (cstF x), ext fun u => ?_⟩
  rw [(ε K).mem_map, mem_inter, mem_m]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (mem_repl).1 hw
    obtain ⟨x, hx, rfl⟩ := (G K).chkEmb.mem_map.1 hy
    rw [← (G K).chkEmb.map_cstF, h1 x hx]
    exact ⟨⟨x, x.2, rfl⟩, K.chkEmb.mem_iff.2 (Sub.coe_mem.2 hx)⟩
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    lift x to 𝒳 K using hx
    have hxN : x ∈ N := Sub.coe_mem.1 (K.chkEmb.mem_iff.1 h)
    exact ⟨_, (mem_repl).2 ⟨_, (G K).chkEmb.mem_iff.2 hxN, rfl⟩, by rw [← (G K).chkEmb.map_cstF, h1 x hxN]⟩

end Frame

end UltimateL
