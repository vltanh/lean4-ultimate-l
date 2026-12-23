module

public import UltimateL.Basic.StationaryTower.OmegaClosed
public import UltimateL.Basic.UniversallyBaire.MeasureSystem

/-!
# Universally Baire sets of `V[J]` in the generic ultrapower

Let `J` be generic for a stationary tower at `δ`, let `M` be the transitive collapse of the generic ultrapower, and let `κ` be such that the tower belongs to
`V_κ`.

* `Generic.IsCollapse.cc_jmap`, `Generic.IsCollapse.cc_of_jmap`: a sequence `h ∈ V[J]` of `κ`-complete ultrafilters of `V` is countably complete if and
  only if the sequence of their images under `j` is, both in the sense of `V[J]`.
* `Generic.IsCollapse.exists_eq_of_isUB`: if `δ < δ₁` are Woodin cardinals and `J` is generic for the countable tower, then every universally Baire set of `V[J]` belongs to `M`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem fins_sizeLt {κ X : V} (hκ : SmallCard κ) (hX : SizeLt X κ) : SizeLt (fins X) κ := by
  have hF : DT fun c : Fin 2 → V => upair (c 0 ∪ upair (c 1) (c 1)) (c 0 ∪ upair (c 1) (c 1)) := by prove_def
  refine SmallCard.subset (y := clo (fun x y => upair (x ∪ upair y y) (x ∪ upair y y)) (upair ∅ ∅ ∪ X)) (fun s hs => ?_)
    (sizeLt_clo hF hκ (hκ.union (hκ.singleton _) hX) fun _ _ _ _ => hκ.singleton _)
  exact (mem_fins.1 hs).2 _ (subset_clo hF _ (by simp)) fun t ht x hx => clo_closed hF ht (subset_clo hF x (mem_union.2 (.inr hx))) _ (by simp)

namespace Generic

variable {δ : V} {ℙ : ForcingNotion V} {hℙ : IsTower δ ℙ} {J : Generic ℙ} {π : (J.uf hℙ).Ult → J.Ext}

/-- Bounded formulas are preserved by the embedding into the transitive collapse of the generic ultrapower. -/
theorem IsCollapse.d0_iff (hπ : J.IsCollapse hℙ π) {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D0 P) (c : Fin n → V) :
    P ⟨J.Ext⟩ (fun i => π ((J.uf hℙ).j (c i))) ↔ P ⟨V⟩ c :=
  (hP.endEmb hπ.emb _).trans (up_j_iff hP.up (J.uf hℙ) c)

theorem IsCollapse.mem_j (hπ : J.IsCollapse hℙ π) {x y : V} : π ((J.uf hℙ).j x) ∈ π ((J.uf hℙ).j y) ↔ x ∈ y :=
  hπ.d0_iff (P := fun _ c => c 0 ∈ c 1) (by prove_d0) ![x, y]

variable {κ Y : V} {h c : J.Ext}

/-- If a sequence of complete ultrafilters of `V` is countably complete, then so is the sequence of the images. -/
theorem IsCollapse.cc_jmap (hπ : J.IsCollapse hℙ π) (hP : ℙ.P ∈ Vs κ) (hκ : IsOrd κ) (hh : ∀ n, n ∈ (omega : J.Ext) → app h n ∈ J.chkEmb (cms κ Y))
    (hc : ∀ U, U ∈ cms κ Y → app c (J.chkEmb U) = π ((J.uf hℙ).j U)) (hCC : CC h) : CC (lam omega fun n => app c (app h n)) := by
  intro B hB
  let i := J.chkEmb
  let e := hπ.emb
  let K := J.uf hℙ
  let S : V := power Y ∪ tc Y
  obtain ⟨d, -, hd⟩ := hπ.exists_jmap S
  have hK : ∀ n, n ∈ (omega : J.Ext) → ∃ Z, Z ∈ app h n ∧ app d Z ⊆ app B n := fun n hn => by
    obtain ⟨U, hU, hUn⟩ := i.mem_map.1 (hh n hn)
    have hUm := mem_cms.1 hU
    have h1 := hB n hn
    rw [app_lam hn, hUn, hc U hU] at h1
    obtain ⟨a, ha⟩ := hπ.trans _ _ h1
    rw [ha, hπ.mem_iff] at h1
    obtain ⟨f, rfl⟩ := K.cls_surjective a
    obtain ⟨q, hq, hqf, hqU, h2⟩ := TowerUF.cls_mem.1 h1
    have h3 : ∀ x, x ∈ q → f.ev x ∈ U := fun x hx => by have := h2 x hx; rwa [K.cst_ev U hqU hx] at this
    have hev : DT fun c : Fin 1 → V => f.ev (c 0) := f.ev_def (.var 0)
    let Z : V := sep Y fun y => ∀ x, x ∈ q → y ∈ app (lam q f.ev) x
    have hZ : Z ∈ U := hUm.inter q (lam q f.ev) (isTrans_Vs hκ _ hP _ (J.mem_P hq)) fun x hx => by rw [app_lam hx hev]; exact h3 x hx
    refine ⟨i Z, hUn ▸ i.mem_iff.2 hZ, ?_⟩
    rw [hd Z (mem_union.2 (.inl (mem_power.2 (hUm.sub Z hZ)))), ha]
    refine e.subset_iff.2 ?_
    obtain ⟨q', hq', hq'q, hq'Z⟩ := K.dir _ _ hq (K.cst Z).dm_mem
    refine (up_cls_iff (P := fun _ c => ∀ y, y ∈ c 0 → y ∈ c 1) (by prove_up) K ![K.cst Z, f]).2 ⟨q', hq', fun j => ?_, fun x hx => ?_⟩
    · fin_cases j
      · exact hq'Z
      · exact hq'q.trans hqf
    · intro y hy
      change y ∈ (K.cst Z).ev x at hy
      change y ∈ f.ev x
      rw [K.cst_ev Z hq'Z hx] at hy
      have h4 := ((mem_sep).1 hy).2 _ (hq'q.2 x hx)
      rwa [app_lam (hq'q.2 x hx) hev, f.ev_inter hqf] at h4
  obtain ⟨𝒦, -, h𝒦⟩ := exists_fn (R := fun n Z => Z ∈ app h n ∧ app d Z ⊆ app B n) omega hK
  obtain ⟨t, ht, m, hm, htm⟩ := hCC 𝒦 fun n hn => (h𝒦 n hn).1
  have hv : ∀ k, k ∈ (omega : J.Ext) → app (lam omega fun k => app d (app t k)) k = app d (app t k) := fun k hk => app_lam hk
  refine ⟨lam omega fun k => app d (app t k), isFn_lam _, m, hm, fun n hn hmn => (h𝒦 n hn).2 _ ?_⟩
  obtain ⟨U, hU, hUn⟩ := i.mem_map.1 (hh n hn)
  have h1 := (h𝒦 n hn).1
  rw [hUn] at h1
  obtain ⟨Z, hZ, hZn⟩ := i.mem_map.1 h1
  have hZY := (mem_cms.1 hU).sub Z hZ
  have h2 := htm n hn hmn
  rw [hZn] at h2 ⊢
  obtain ⟨s, hs, hsn⟩ := i.mem_map.1 h2
  obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
  have hsf : IsFn s n := by rw [← i.isFn_iff, ← hsn]; exact ht.rst (mem_omega_subset hn)
  have hsf' : IsFn (π (K.j s)) (i n) := by
    have := (hπ.d0_iff (P := fun _ c => IsFn (c 0) (c 1)) (by prove_d0) ![s, n]).2 hsf
    rw [← hπ.j_omega hn']; exact this
  rw [hd Z (mem_union.2 (.inl (mem_power.2 hZY)))]
  have h3 : rst (lam omega fun k => app d (app t k)) (i n) = π (K.j s) := by
    refine ((isFn_lam _).rst (mem_omega_subset hn)).ext hsf' fun k hk => ?_
    obtain ⟨k, hk', rfl⟩ := i.mem_map.1 hk
    have hkω := isOrd_omega.trans hk' hn'
    rw [(isFn_lam _).app_rst (mem_omega_subset hn) hk, hv _ (i.mem_omega_iff.2 hkω), ← ht.app_rst (mem_omega_subset hn) hk, hsn, ← i.map_app]
    have h4 : app s k ∈ S := mem_union.2 (.inr (by
      have h5 : opair k (app s k) ∈ tc Y := isTrans_tc Y _ (subset_tc Y _ (hZY s hs)) _ (hsf.opair_app_mem hk')
      exact ((isTrans_tc Y).of_opair_mem h5).2))
    rw [hd _ h4, ← hπ.j_omega hkω]
    exact (hπ.d0_iff (P := fun _ c => c 2 = app (c 0) (c 1)) (by prove_d0) ![s, k, app s k]).2 rfl
  rw [h3]
  exact hπ.mem_j.2 hs

/-- If the sequence of the images is countably complete, then so is the sequence of complete ultrafilters of `V`. -/
theorem IsCollapse.cc_of_jmap (hπ : J.IsCollapse hℙ π) (hP : ℙ.P ∈ Vs κ) (hκ : IsLim κ) (hh : ∀ n, n ∈ (omega : J.Ext) → app h n ∈ J.chkEmb (cms κ Y))
    (hc : ∀ U, U ∈ cms κ Y → app c (J.chkEmb U) = π ((J.uf hℙ).j U)) (hCC : CC (lam omega fun n => app c (app h n))) : CC h := by
  intro B hB
  by_contra hcon
  let i := J.chkEmb
  let e := hπ.emb
  let K := J.uf hℙ
  obtain ⟨r, -, -, hr⟩ := exists_ranks (Y := i Y) hcon
  let F : J.Ext := lam (prod omega (i Y)) fun z => rk (app (app r (pfst z)) (psnd z))
  have hF : ∀ {n s}, n ∈ (omega : J.Ext) → s ∈ i Y → app F (opair n s) = rk (app (app r n) s) := fun {n s} hn hs => by
    rw [show app F (opair n s) = _ from app_lam (opair_mem_prod.2 ⟨hn, hs⟩)]; simp only [pfst_opair, psnd_opair]
  -- the values are ordinals of `V` below some `θ`
  obtain ⟨θ, hθ⟩ : ∃ θ : V, ∀ z, z ∈ prod omega (i Y) → app F z ∈ i θ := by
    obtain ⟨θ, h1⟩ := J.exists_eq_chk_of_isOrd (α := rk (repl (prod omega (i Y)) (app F))) (isOrd_rk _)
    refine ⟨θ, fun z hz => ?_⟩
    rw [show i θ = _ from h1]
    have h2 := rk_mem (mem_repl_of_mem (F := app F) hz)
    obtain ⟨n, s, hn, hs, rfl⟩ := mem_prod.1 hz
    rw [hF hn hs, rk_ord (isOrd_rk _), ← hF hn hs] at h2
    exact h2
  obtain ⟨Q, hQ', hQ, -⟩ := J.exists_decides F
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hQ' hf hg hh
  let S : V := power (prod Y θ) ∪ power Y ∪ cms κ Y
  obtain ⟨d, -, hd⟩ := hπ.exists_jmap S
  have hR : ∀ n, n ∈ (omega : J.Ext) → ∃ R, R ∈ i (power (prod Y θ)) ∧ dom R ∈ app h n ∧ dom R ⊆ app B n ∧
      ∀ y β, opair y β ∈ R → app F (opair n y) = β := fun n hn => by
    obtain ⟨U, hU, hUn⟩ := i.mem_map.1 (hh n hn)
    have hUm := mem_cms.1 hU
    have h1 := hB n hn
    rw [hUn] at h1
    obtain ⟨Z, hZ, hZn⟩ := i.mem_map.1 h1
    have hZY := hUm.sub Z hZ
    obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
    let R : V → V := fun p => sep (prod Z θ) fun w => Q p (opair n (pfst w)) (psnd w)
    have hRm : ∀ {p y β}, opair y β ∈ R p ↔ (y ∈ Z ∧ β ∈ θ) ∧ Q p (opair n y) β := fun {p y β} => by
      change opair y β ∈ sep _ _ ↔ _
      rw [mem_sep, opair_mem_prod]; simp only [pfst_opair, psnd_opair]
    have hRd : DT fun c : Fin 1 → V => R (c 0) := by prove_def
    have hdZ : ∀ p, dom (R p) ⊆ Z := fun p y hy => by
      obtain ⟨β, h2⟩ := mem_dom.1 hy; exact (hRm.1 h2).1.1
    obtain ⟨p, hp, hpU⟩ : ∃ p, p ∈ J ∧ dom (R p) ∈ U := by
      by_contra hno
      push Not at hno
      let I : V := sep ℙ.P fun p => dom (R p) ∉ U
      have hI : I ∈ Vs κ := isTrans_mem_Vs hκ (fun p hp => ((mem_sep).1 hp).1) hP
      have hIv : ∀ p, p ∈ I → app (lam I fun p => dom (R p)) p = dom (R p) := fun p hp => app_lam hp
      obtain ⟨p, hp, h2⟩ := hUm.union I (lam I fun p => dom (R p)) hI (fun p hp => by rw [hIv p hp]; exact Subset.trans (hdZ p) hZY)
        (hUm.up Z _ hZ (fun y hy => (mem_sep).2 ⟨hZY y hy, by
          have h2 := hθ (opair (i n) (i y)) (opair_mem_prod.2 ⟨hn, i.mem_iff.2 (hZY y hy)⟩)
          obtain ⟨β, hβ, h3⟩ := i.mem_map.1 h2
          rw [← i.map_opair] at h3
          obtain ⟨p, hp, h4⟩ := (hQ _ _).2 h3
          have hpI : p ∈ I := (mem_sep).2 ⟨J.mem_P hp, hno p hp⟩
          exact ⟨p, hpI, by rw [hIv p hpI]; exact mem_dom.2 ⟨β, hRm.2 ⟨⟨hy, hβ⟩, h4⟩⟩⟩⟩) fun y hy => ((mem_sep).1 hy).1)
      rw [hIv p hp] at h2
      exact ((mem_sep).1 hp).2 h2
    refine ⟨i (R p), i.mem_iff.2 (mem_power.2 fun w hw => ?_), ?_, ?_, fun y' β' h2 => ?_⟩
    · obtain ⟨y, β, hy, hβ, rfl⟩ := mem_prod.1 ((mem_sep).1 hw).1
      exact opair_mem_prod.2 ⟨hZY y hy, hβ⟩
    · rw [← i.map_dom, hUn]; exact i.mem_iff.2 hpU
    · rw [← i.map_dom, hZn]; exact i.subset_iff.2 (hdZ p)
    · obtain ⟨y, β, h3, rfl, rfl⟩ := i.opair_mem.1 h2
      rw [← i.map_opair]
      exact (hQ _ _).1 ⟨p, hp, (hRm.1 h3).2⟩
  obtain ⟨R, -, hR⟩ := exists_fn (R := fun n R => R ∈ i (power (prod Y θ)) ∧ dom R ∈ app h n ∧ dom R ⊆ app B n ∧
    ∀ y β, opair y β ∈ R → app F (opair n y) = β) omega hR
  -- the elements of `V` that code the values of the sequence
  have hRn : ∀ n, n ∈ (omega : J.Ext) → ∃ R₀, R₀ ∈ power (prod Y θ) ∧ app R n = i R₀ ∧ dom R₀ ⊆ Y ∧ IsFn R₀ (dom R₀) ∧
      (∀ s, s ∈ dom R₀ → i (app R₀ s) = rk (app (app r n) (i s))) := fun n hn => by
    obtain ⟨h1, -, -, h2⟩ := hR n hn
    obtain ⟨R₀, hR₀, h3⟩ := i.mem_map.1 h1
    rw [h3] at h2
    have h4 : ∀ {s β}, opair s β ∈ R₀ → s ∈ Y ∧ i β = app F (opair n (i s)) := fun {s β} h => by
      refine ⟨(opair_mem_prod.1 (mem_power.1 hR₀ _ h)).1, (h2 (i s) (i β) ?_).symm⟩
      rw [← i.map_opair]; exact i.mem_iff.2 h
    have h5 : IsFn R₀ (dom R₀) := isFn_of (fun p hp => by
        obtain ⟨s, β, -, -, rfl⟩ := mem_prod.1 (mem_power.1 hR₀ _ hp)
        exact ⟨s, β, mem_dom.2 ⟨β, hp⟩, rfl⟩) fun s hs => by
        obtain ⟨β, hβ⟩ := mem_dom.1 hs
        exact ⟨β, hβ, fun β' hβ' => i.inj ((h4 hβ').2.trans (h4 hβ).2.symm)⟩
    refine ⟨R₀, hR₀, h3, fun s hs => (h4 (mem_dom.1 hs).choose_spec).1, h5, fun s hs => ?_⟩
    obtain ⟨h6, h7⟩ := h4 (h5.opair_app_mem hs)
    rw [h7, hF hn (i.mem_iff.2 h6)]
  have hSR : ∀ {R₀}, R₀ ∈ power (prod Y θ) → R₀ ∈ S := fun h => mem_union.2 (.inl (mem_union.2 (.inl h)))
  have hSY : ∀ {Z}, Z ⊆ Y → Z ∈ S := fun h => mem_union.2 (.inl (mem_union.2 (.inr (mem_power.2 h))))
  obtain ⟨t, ht, m, hm, htm⟩ := hCC (lam omega fun n => app d (dom (app R n))) fun n hn => by
    rw [app_lam hn, app_lam hn]
    obtain ⟨U, hU, hUn⟩ := i.mem_map.1 (hh n hn)
    obtain ⟨R₀, -, h1, h2, -⟩ := hRn n hn
    have h3 := (hR n hn).2.1
    rw [h1, ← i.map_dom, hUn, i.mem_iff] at h3
    rw [h1, ← i.map_dom, hUn, hc U hU, hd _ (hSY h2)]
    exact hπ.mem_j.2 h3
  refine not_descending_from (F := fun n => app (app d (app R n)) (rst t n)) (by prove_def) hm fun n hn hmn => ?_
  have hn1 := succ_mem_omega hn
  have hs1 := htm n hn hmn
  have hs2 := htm _ hn1 fun z hz => mem_succ.2 (.inl (hmn z hz))
  rw [app_lam hn] at hs1
  rw [app_lam hn1] at hs2
  obtain ⟨R₁, hR₁, e1, hY1, hf1, hv1⟩ := hRn n hn
  obtain ⟨R₂, hR₂, e2, hY2, hf2, hv2⟩ := hRn _ hn1
  have hb1 := (hR n hn).2.2.1
  have hb2 := (hR _ hn1).2.2.1
  rw [e1, ← i.map_dom] at hs1 hb1
  rw [e2, ← i.map_dom] at hs2 hb2
  rw [hd _ (hSY hY1)] at hs1
  rw [hd _ (hSY hY2)] at hs2
  change app (app d (app R (succ n))) (rst t (succ n)) ∈ app (app d (app R n)) (rst t n)
  rw [e1, e2, hd _ (hSR hR₁), hd _ (hSR hR₂)]
  have hfn : ∀ {k}, k ∈ (omega : J.Ext) → IsFn (rst t k) k := fun hk => ht.rst (mem_omega_subset hk)
  have hss : rst t n ⊆ rst t (succ n) := rst_mono fun z hz => mem_succ.2 (.inl hz)
  obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
  rw [← i.map_succ] at hs2 hss hv2 hb2 ⊢
  have h1 := (hπ.d0_iff (P := fun _ c => ∀ s, s ∈ c 0 → ∀ s', s' ∈ c 1 → IsFn s (c 2) → IsFn s' (c 3) →
      (∀ x, x ∈ s → x ∈ s') → app (c 4) s' ∈ app (c 5) s) (by prove_d0) ![dom R₁, dom R₂, n, succ n, R₂, R₁]).2
      (fun s hs s' hs' h1 h2 h3 => by
        change s ∈ dom R₁ at hs
        change s' ∈ dom R₂ at hs'
        change app R₂ s' ∈ app R₁ s
        rw [← i.mem_iff, hv1 s hs, hv2 s' hs', i.map_succ]
        refine rk_mem (hr _ hn _ _ (hb1 _ (i.mem_iff.2 hs)) (by rw [← i.map_succ]; exact hb2 _ (i.mem_iff.2 hs')) (i.mem_iff.2 (hY1 s hs))
          (i.mem_iff.2 (hY2 s' hs')) (i.isFn_iff.2 h1) (by rw [← i.map_succ]; exact i.isFn_iff.2 h2) (i.subset_iff.2 h3))) (rst t (i n)) hs1
      (rst t (i (succ n))) hs2 (by change IsFn _ (π (K.j n)); rw [hπ.j_omega hn']; exact hfn hn)
      (by change IsFn _ (π (K.j (succ n))); rw [hπ.j_omega (succ_mem_omega hn')]; exact hfn (i.mem_omega_iff.2 (succ_mem_omega hn'))) hss
  exact h1

/-- A countable subset of `M` in `V[J]` belongs to `M`. -/
theorem IsCollapse.exists_eq_of_countable (hl : IsLim δ) (hδ : HasStrongEmb δ) {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext}
    (hπ : J.IsCollapse (.countable hl) π) {x : J.Ext} (hx : x ≼ᶜ omega) (h : ∀ z, z ∈ x → ∃ a, π a = z) : ∃ a, π a = x := by
  let e := hπ.emb
  by_cases h0 : ∃ z, z ∈ x
  · obtain ⟨z₀, hz₀⟩ := h0
    obtain ⟨g, hg, hg1, hg2⟩ := exists_enum_omega z₀ hx
    have hgx : ∀ k, k ∈ (omega : J.Ext) → app g k ∈ x := fun k hk => (hg1 k hk).elim id fun h => h ▸ hz₀
    obtain ⟨a, ha⟩ := hπ.exists_eq_of_isFn hl hδ hg fun k hk => h _ (hgx k hk)
    refine ⟨ran a, ?_⟩
    rw [← hπ.emb_apply, e.map_ran, hπ.emb_apply, ha]
    refine SetModel.ext fun z => ?_
    rw [mem_ran]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨k', hk', h1⟩ := hg.mem_iff.1 hk
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
      exact hgx _ hk'
    · intro hz
      obtain ⟨k, hk, rfl⟩ := hg2 z hz
      exact ⟨k, hg.opair_app_mem hk⟩
  · refine ⟨∅, ?_⟩
    rw [← hπ.emb_apply, e.map_empty]
    exact (eq_empty_iff.2 fun z hz => h0 ⟨z, hz⟩).symm

/-- **Every universally Baire set of `V[J]` belongs to the generic ultrapower** by the countable tower at `δ`, if `δ` and some `δ₁ > δ` have the strong
embeddings of a Woodin cardinal. -/
theorem IsCollapse.exists_eq_of_isUB (hl : IsLim δ) (hδ : HasStrongEmb δ) {δ₁ : V} (hδ₁ : HasStrongEmb δ₁) (hδδ : δ ∈ δ₁)
    {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hl) π) {A : J.Ext} (hA : IsUB A) :
    ∃ a, π a = A := by
  let i := J.chkEmb
  let e := hπ.emb
  have hl₁ : IsLim δ₁ := hδ₁.1.1.1
  have hP : (towerQ δ hl).P ∈ Vs δ₁ := isTrans_mem_Vs hl₁ (fun a ha => (mem_condQ.1 ha).1) (Vs_mem_Vs hl₁ hδδ)
  have hR : (towerQ δ hl).R ∈ Vs δ₁ := isTrans_mem_Vs hl₁ (fun z hz => by
    change z ∈ towerRel (condQ δ) at hz
    rw [towerRel] at hz
    exact ((mem_sep).1 hz).1) (prod_mem_Vs hl₁ hP hP)
  obtain ⟨κ, hδκ, hPκ, hκ, h | ⟨σ, E, hσ, hE, hAx⟩⟩ := J.exists_measures hδ₁ hP hR hA hδδ
  · refine ⟨∅, ?_⟩
    rw [← hπ.emb_apply, e.map_empty]
    exact (eq_empty_iff.2 h).symm
  -- the sequence of the images of the measures and the relation belong to `M`
  obtain ⟨c, -, hc⟩ := hπ.exists_jmap (cms κ (Vs κ))
  let σ' : J.Ext := lam omega fun n => app c (app σ n)
  have hσ' : ∀ n, n ∈ (omega : J.Ext) → app σ' n = app c (app σ n) := fun n hn => app_lam hn
  obtain ⟨a₁, ha₁⟩ := hπ.exists_eq_of_isFn hl hδ (g := σ') (isFn_lam _) fun n hn => by
    obtain ⟨U, hU, h1⟩ := i.mem_map.1 (hσ.app_mem hn)
    exact ⟨_, by rw [hσ' n hn, h1, hc U hU]⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, π a = E := by
    obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := J.Ext)
    refine hπ.exists_eq_of_countable hl hδ (hω₁.sizeLt_iff.1 (SmallCard.subset hE (hω₁.smallCard.prod hω₁.smallCard.omega_lt
      (fins_sizeLt hω₁.smallCard (hω₁.smallCard.prod hω₁.smallCard.omega_lt hω₁.smallCard.omega_lt))))) fun z hz => ?_
    have h1 := hE z hz
    rw [← e.map_omega, ← e.map_prod, ← e.map_fins, ← e.map_prod] at h1
    obtain ⟨w, -, hw⟩ := e.mem_map.1 h1
    exact ⟨w, hw.symm⟩
  have hreal : ∀ x, IsFunc x omega omega → ∃ a, π a = x := fun x hx => hπ.exists_eq_of_isFn hl hδ hx.isFn fun n hn => by
    obtain ⟨k, hk, h1⟩ := i.exists_omega (hx.app_mem hn)
    exact ⟨_, by rw [h1, hπ.j_omega hk]⟩
  -- countable completeness in `M`
  have hCC : ∀ e₀ : (J.uf (.countable hl)).Ult, IsFunc (π e₀) omega omega → (CC (lam omega fun n => app a₁ (app e₀ n)) ↔
      CC (lam omega fun n => app σ (app (π e₀) n))) := fun e₀ he₀ => by
    have h1 : ∀ n, n ∈ (omega : J.Ext) → app (lam omega fun n => app σ (app (π e₀) n)) n = app σ (app (π e₀) n) := fun n hn => app_lam hn
    have h2 : ∀ n, n ∈ (omega : J.Ext) → app (lam omega fun n => app σ (app (π e₀) n)) n ∈ i (cms κ (Vs κ)) := fun n hn => by
      rw [h1 n hn]; exact hσ.app_mem (he₀.app_mem hn)
    have h3 : e (lam omega fun n => app a₁ (app e₀ n)) = lam omega fun n => app c (app (lam omega fun n => app σ (app (π e₀) n)) n) := by
      rw [← e.map_omega]
      refine e.map_lam (fun n hn => ?_)
      have hn' : e n ∈ (omega : J.Ext) := e.mem_omega_iff.2 hn
      rw [e.map_app, e.map_app, hπ.emb_apply, ha₁, e.map_omega, h1 _ hn', hπ.emb_apply e₀]
      exact hσ' _ (he₀.app_mem hn')
    refine (e.cc_iff fun g hg h => hπ.exists_eq_of_isFn hl hδ hg h).symm.trans ?_
    rw [h3]
    exact ⟨hπ.cc_of_jmap hPκ hκ h2 hc, hπ.cc_jmap hPκ hκ.1 h2 hc⟩
  refine ⟨sep (Rl (J.uf (.countable hl)).Ult) fun x => ∃ e₀, IsFunc e₀ omega omega ∧ CC (lam omega fun n => app a₁ (app e₀ n)) ∧
    ∀ n, n ∈ (omega : (J.uf (.countable hl)).Ult) → opair (app e₀ n) (rst x n) ∈ a₂, SetModel.ext fun x => ?_⟩
  have key : ∀ x₀ : (J.uf (.countable hl)).Ult, IsFunc x₀ omega omega → ((∃ e₀, IsFunc e₀ omega omega ∧
      CC (lam omega fun n => app a₁ (app e₀ n)) ∧ ∀ n, n ∈ (omega : (J.uf (.countable hl)).Ult) → opair (app e₀ n) (rst x₀ n) ∈ a₂) ↔ π x₀ ∈ A) := fun x₀ hx₀ => by
    rw [hAx (π x₀) (e.isReal_iff.2 hx₀)]
    have hEq : ∀ e₀ : (J.uf (.countable hl)).Ult, (∀ n, n ∈ (omega : (J.uf (.countable hl)).Ult) → opair (app e₀ n) (rst x₀ n) ∈ a₂) ↔
        ∀ n, n ∈ (omega : J.Ext) → opair (app (π e₀) n) (rst (π x₀) n) ∈ E := fun e₀ => by
      rw [← e.map_omega, e.forall_mem]
      refine forall_congr' fun n => imp_congr_right fun _ => ?_
      rw [← ha₂, ← hπ.emb_apply, ← hπ.emb_apply, ← hπ.emb_apply, ← e.map_app, ← e.map_rst, ← e.map_opair, e.mem_iff]
    constructor
    · rintro ⟨e₀, h1, h2, h3⟩
      have h1' : IsFunc (π e₀) omega omega := e.isReal_iff.2 h1
      exact ⟨π e₀, h1', (hCC e₀ h1').1 h2, (hEq e₀).1 h3⟩
    · rintro ⟨e', h1, h2, h3⟩
      obtain ⟨e₀, rfl⟩ := hreal e' h1
      exact ⟨e₀, e.isReal_iff.1 h1, (hCC e₀ h1).2 h2, (hEq e₀).2 h3⟩
  constructor
  · intro hx
    obtain ⟨x₀, rfl⟩ := hπ.trans _ _ hx
    rw [hπ.mem_iff] at hx
    obtain ⟨h1, h2⟩ := (mem_sep).1 hx
    exact (key x₀ (mem_Rl.1 h1)).1 h2
  · intro hx
    have h1 := mem_Rl.1 (hA.1 x hx)
    obtain ⟨x₀, rfl⟩ := hreal x h1
    rw [hπ.mem_iff]
    have h2 : IsFunc x₀ omega omega := e.isReal_iff.1 h1
    exact (mem_sep).2 ⟨mem_Rl.2 h2, (key x₀ h2).2 hx⟩

end Generic

end SetModel
