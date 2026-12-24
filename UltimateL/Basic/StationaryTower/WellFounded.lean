module

public import UltimateL.Basic.SetTheory.InnerMeasures
public import UltimateL.Basic.StationaryTower.OmegaClosed
public import UltimateL.Basic.StationaryTower.Ordinals
public import UltimateL.Basic.UniversallyBaire.CountableSystem

/-!
# The countable tower at a Woodin cardinal

Let `δ` be a Woodin cardinal and `J` a generic filter on the countable tower `ℚ_{<δ}`.

* `Generic.mem_of_pr`, `Generic.exists_mem_and`, `Generic.countable_mem`: conditions that belong to `J`.
* `Generic.exists_isCollapse`: the generic ultrapower is well founded.
* `Generic.IsCollapse.exists_image`: for `b ∈ J`, the set `j''⋃b` belongs to `j(b)`.
* `Generic.isOmega1_chk`: `δ` is the first uncountable cardinal of `V[J]`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {δ : V}

section ZF

variable [IsZF V]

/-- The projection of a stationary set is stationary. -/
theorem IsStat.of_pr {r c : V} (hr : IsStat r) (h : Pr r c) : IsStat c := fun F hF => by
  obtain ⟨x, hx, hcl⟩ := hr (lam (fins (sUnion r)) (app F)) ((isFn_lam _).isFunc fun s hs => by
    rw [app_lam hs]
    by_cases h1 : s ∈ fins (sUnion c)
    · exact fins_mono h.1 _ (hF.app_mem h1)
    · rw [show app F s = ∅ from eq_empty_iff.2 fun z hz => by
        obtain ⟨y, hy, -⟩ := mem_app.1 hz
        exact h1 (opair_mem_prod.1 (hF.1 _ hy)).1]
      exact empty_mem_fins _)
  refine ⟨x ∩ sUnion c, h.2 x hx, fun s hs z hz => ?_⟩
  have h1 : s ∈ fins x := fins_mono (fun w hw => (mem_inter.1 hw).1) s hs
  have h2 : s ∈ fins (sUnion c) := fins_mono (fun w hw => (mem_inter.1 hw).2) s hs
  refine mem_inter.2 ⟨hcl s h1 z ?_, fins_subset (hF.app_mem h2) z hz⟩
  rwa [app_lam (fins_mono (subset_sUnion hx) s h1)]

namespace Generic

section Conditions

variable {hl : IsLim δ} (J : Generic (towerQ δ hl))

/-- The projections of the elements of `J` belong to `J`. -/
theorem mem_of_pr {r c : V} (hr : r ∈ J) (hc : c ∈ Vs δ) (hω : ∀ x, x ∈ c → x ≼ᶜ omega) (h : Pr r c) : c ∈ J :=
  J.up hr (le_towerRel.2 ⟨J.mem_P hr, mem_condQ.2 ⟨hc, (mem_condQ.1 (J.mem_P hr)).2.1.of_pr h, hω⟩, h⟩)

end Conditions

end Generic

end ZF

section ZFC

variable [IsZFC V]

/-- A condition of the countable tower lifts to a larger set, with a given element in all its members. -/
theorem exists_lift (hl : IsLim δ) {p S z : V} (hp : p ∈ condQ δ) (hS : S ∈ Vs δ) (hz : z ∈ S) :
    ∃ c, c ∈ condQ δ ∧ Pr c p ∧ sUnion c = sUnion p ∪ S ∧ ∀ x, x ∈ c → z ∈ x := by
  obtain ⟨hpV, hpS, hpω⟩ := mem_condQ.1 hp
  let U : V := sUnion p ∪ S
  let c : V := sep (power U) fun x => x ≼ᶜ omega ∧ x ∩ sUnion p ∈ p ∧ z ∈ x
  have hm : ∀ x, x ∈ c ↔ x ⊆ U ∧ x ≼ᶜ omega ∧ x ∩ sUnion p ∈ p ∧ z ∈ x := fun x => by rw [mem_sep, mem_power]
  have hUV : U ∈ Vs δ := union_mem_Vs hl (sUnion_mem_Vs hl hpV) hS
  -- closure points
  have key : ∀ (h w : V), w ∈ U → ∃ x, x ∈ c ∧ w ∈ x ∧ ∀ s, s ∈ fins x → ∀ k, k ∈ (omega : V) → app (app h s) k ∈ U → app (app h s) k ∈ x := fun h w hw => by
    obtain ⟨Y, hYω, hYp, hωY, hhY, happ, -, hpr, hfin⟩ := hpS.exists_closed hpω (rk U) (opair h (opair z w))
    have h1 := hpr _ hhY
    simp only [pfst_opair, psnd_opair] at h1
    have h2 := hpr _ h1.2
    simp only [pfst_opair, psnd_opair] at h2
    have hYU : Y ∩ U ⊆ Y := fun z hz => (mem_inter.1 hz).1
    refine ⟨Y ∩ U, (hm _).2 ⟨fun z hz => (mem_inter.1 hz).2, (leC_of_subset hYU).trans hYω, ?_, mem_inter.2 ⟨h2.1, mem_union.2 (.inr hz)⟩⟩,
      mem_inter.2 ⟨h2.2, hw⟩, fun s hs k hk hkU => mem_inter.2 ⟨happ _ _ (happ _ _ h1.1 (hfin s (fins_mono hYU s hs) fun y hy => ?_)) (hωY k hk), hkU⟩⟩
    · rwa [inter_inter_of fun y hy => mem_union.2 (.inl hy)]
    · exact (mem_Vs (isOrd_rk _).succ).2 (mem_succ.2 (.inl (rk_mem (mem_inter.1 (fins_subset hs y hy)).2)))
  have hU : sUnion c = U := ext fun w => ⟨fun hw => by
    obtain ⟨x, hx, hw⟩ := mem_sUnion.1 hw; exact ((hm x).1 hx).1 w hw, fun hw => by
    obtain ⟨x, hx, hw, -⟩ := key ∅ w hw; exact mem_sUnion.2 ⟨x, hx, hw⟩⟩
  refine ⟨c, mem_condQ.2 ⟨isTrans_mem_Vs hl (fun x hx => mem_power.2 ((hm x).1 hx).1) (power_mem_Vs hl hUV), fun F hF => ?_, fun x hx => ((hm x).1 hx).2.1⟩,
    ⟨by rw [hU]; exact fun w hw => mem_union.2 (.inl hw), fun x hx => ((hm x).1 hx).2.2.1⟩, hU, fun x hx => ((hm x).1 hx).2.2.2⟩
  rw [hU] at hF
  obtain ⟨h, hh⟩ := exists_fins_enum hF
  obtain ⟨x, hx, -, hcl⟩ := key h z (mem_union.2 (.inr hz))
  refine ⟨x, hx, fun s hs y hy => ?_⟩
  have hs' := fins_mono ((hm x).1 hx).1 s hs
  obtain ⟨k, hk, rfl⟩ := (hh s hs').2 y hy
  exact hcl s hs k hk (fins_subset (hF.app_mem hs') _ hy)

namespace Generic

section Conditions

variable {hl : IsLim δ} (J : Generic (towerQ δ hl))

/-- Below every condition in `J` there is one whose members contain a given set of `V_δ`. -/
theorem exists_mem_and {q z : V} (hq : q ∈ J) (hz : z ∈ Vs δ) : ∃ r, r ∈ J ∧ Pr r q ∧ ∀ x, x ∈ r → z ∈ x := by
  obtain ⟨r, hr, hrq, h⟩ := J.meets_below (D := fun r => ∀ x, x ∈ r → z ∈ x) (by prove_def) hq fun p hp => by
    obtain ⟨c, h1, h2, -, h3⟩ := exists_lift hl hp.1 (S := upair z z) (z := z) (upair_mem_Vs hl hz hz) (by simp)
    exact ⟨c, le_towerRel.2 ⟨h1, hp.1, h2⟩, h3⟩
  exact ⟨r, hr, (le_towerRel.1 hrq).2.2, h⟩

/-- The set of the countable subsets of a set of `V_δ` belongs to `J`. -/
theorem countable_mem {S : V} (hS : S ∈ Vs δ) : sep (power S) (fun x => x ≼ᶜ omega) ∈ J := by
  have hm : ∀ x, x ∈ sep (power S) (fun x => x ≼ᶜ omega) ↔ x ⊆ S ∧ x ≼ᶜ omega := fun x => by rw [mem_sep, mem_power]
  obtain ⟨h1, h2⟩ := countable_subsets_mem_condQ hl hS
  have h0 : ∅ ∈ Vs δ := (mem_Vs hl.1).2 (by rw [rk_ord isOrd_empty]; exact empty_mem_lim hl)
  obtain ⟨r, hr, h3⟩ := J.meets' (D := fun r => S ⊆ sUnion r) (by prove_def) fun p hp => by
    by_cases h : ∃ z, z ∈ S
    · obtain ⟨z, hz⟩ := h
      obtain ⟨c, h1, h2, h3, -⟩ := exists_lift hl hp hS hz
      exact ⟨c, le_towerRel.2 ⟨h1, hp, h2⟩, by rw [h3]; exact fun w hw => mem_union.2 (.inr hw)⟩
    · exact ⟨p, (towerQ δ hl).isPoset.refl hp, fun z hz => (h ⟨z, hz⟩).elim⟩
  refine J.mem_of_pr hr (mem_condQ.1 h1).1 (fun x hx => ((hm x).1 hx).2) ⟨by rw [h2]; exact h3, fun x hx => ?_⟩
  rw [h2]
  exact (hm _).2 ⟨fun z hz => (mem_inter.1 hz).2, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans ((mem_condQ.1 (J.mem_P hr)).2.2 x hx)⟩

end Conditions

end Generic

namespace Generic

/-- **The generic ultrapower by the countable tower at a Woodin cardinal is well founded.** A descending sequence in `V[J]` would be captured by a condition
`q ∈ J`, and would give a descending sequence in `V` for some element of `q`. -/
theorem exists_isCollapse (hl : IsLim δ) (hδ : HasStrongEmb δ) (J : Generic (towerQ δ hl)) : ∃ π, J.IsCollapse (.countable hl) π := by
  refine (existsUnique_isCollapse (.countable hl) fun l hlim => ?_).exists
  let i := J.chkEmb
  let S : V := fnS (towerQ δ hl).P (Vs l)
  let R : J.Ext → J.Ext → Prop := fun f f' => dom f ∈ J.gen ∧ dom f' ∈ J.gen ∧ Er J.gen f f'
  suffices hwf : ¬ ∃ F, IsFunc F omega (i S) ∧ ∀ n, n ∈ (omega : J.Ext) → R (app F (succ n)) (app F n) by
    obtain ⟨c, hc⟩ := exists_collapse (S := i S) (R := R) (by prove_def) fun B hB ⟨x₀, hx₀⟩ => by
      by_contra hcon
      push Not at hcon
      obtain ⟨F, hF, -, h1⟩ := exists_dc (S := B) (R := fun _ x y => R y x) (by prove_def) hx₀ fun _ _ x hx => hcon x hx
      exact hwf ⟨F, hF.isFn.isFunc fun n hn => hB _ (hF.app_mem hn), h1⟩
    refine ⟨c, fun f hf hfJ z => (hc f hf z).trans ⟨?_, ?_⟩⟩
    · rintro ⟨y, hy, h1, rfl⟩; exact ⟨y, hy, h1.1, h1.2.2, rfl⟩
    · rintro ⟨y, hy, h1, h2, rfl⟩; exact ⟨y, hy, ⟨h1, hfJ, h2⟩, rfl⟩
  rintro ⟨F, hF, hR⟩
  obtain ⟨q, B, E, hq, hcap⟩ := exists_captured hl hδ J hF fun n hn f hf => by
    have := (hR (i n) (i.mem_omega_iff.2 hn)).2.1
    rw [hf] at this; exact dom_mem_gen.1 this
  let G : V → V → V := fun x n => kk x (app E (opair n (app B (opair n (x ∩ sUnion q)))))
  -- an element of `q` with a failure
  obtain ⟨r, hr, hrq, m, hm, hbad⟩ := J.meets_below (D := fun r => ∃ m, m ∈ (omega : V) ∧ ∀ x, x ∈ r → ¬ G x (succ m) ∈ G x m) (by prove_def) hq fun p hp => by
    obtain ⟨m, d, hd, hda, hdU, h1⟩ := exists_condQ_const hl hp.1 (R := fun m x => m ∈ (omega : V) ∧ ¬ G x (succ m) ∈ G x m) (by prove_def) fun x _ => by
      by_contra hcon
      push Not at hcon
      refine not_descending (V := V) (c := lam (tc (ran (lam omega (G x))) ∪ ran (lam omega (G x))) fun y => y) (f := lam omega (G x)) fun n hn => ?_
      have h2 : ∀ n, n ∈ (omega : V) → app (lam (tc (ran (lam omega (G x))) ∪ ran (lam omega (G x))) fun y => y) (app (lam omega (G x)) n) = G x n := fun n hn => by
        rw [app_lam (mem_union.2 (.inr (mem_ran.2 ⟨n, (isFn_lam _).opair_app_mem hn⟩))), app_lam hn]
      rw [h2 _ (succ_mem_omega hn), h2 n hn]
      exact hcon n (.inr (.inl hn)) hn
    obtain ⟨x, hx⟩ := (mem_condQ.1 hd).2.1.nonempty
    exact ⟨d, le_towerRel.2 ⟨hd, hp.1, .of_subset hda hdU⟩, m, (h1 x hx).1, fun x hx => (h1 x hx).2⟩
  obtain ⟨r₀, b₀, hr₀, hr₀q, hb₀, hF₀, hU₀⟩ := hcap m hm
  obtain ⟨r₁, b₁, hr₁, hr₁q, hb₁, hF₁, hU₁⟩ := hcap (succ m) (succ_mem_omega hm)
  have h1 := (hR (i m) (i.mem_omega_iff.2 hm)).2.2
  rw [← i.map_succ, hF₀, hF₁, er_gen] at h1
  obtain ⟨c, hc, hc₁, hc₀, h1⟩ := h1
  obtain ⟨t, ht, htr, htc⟩ := J.dir hr hc
  obtain ⟨t₀, ht₀, h2, h3⟩ := J.dir ht hr₀
  obtain ⟨t₁, ht₁, h4, h5⟩ := J.dir ht₀ hr₁
  obtain ⟨x, hx⟩ := (mem_condQ.1 (J.mem_P ht₁)).2.1.nonempty
  have hrq' := (le_towerRel.1 hrq).2.2
  have ht₁t := (le_towerRel.1 h4).2.2.trans (le_towerRel.1 h2).2.2
  have hxr := (ht₁t.trans (le_towerRel.1 htr).2.2).2 x hx
  have hxc := (ht₁t.trans (le_towerRel.1 htc).2.2).2 x hx
  have hx₀ := hb₀ _ (((le_towerRel.1 h4).2.2.trans (le_towerRel.1 h3).2.2).2 x hx)
  have hx₁ := hb₁ _ ((le_towerRel.1 h5).2.2.2 x hx)
  rw [inter_inter_of hr₀q.1] at hx₀
  rw [inter_inter_of hr₁q.1] at hx₁
  refine hbad _ hxr ?_
  have h6 := h1 _ hxc
  simp only [kk] at h6
  rw [inter_inter_of hc₀.1, inter_inter_of hc₁.1] at h6
  change kk _ _ ∈ kk _ _
  rw [inter_inter_of hrq'.1, hx₀, hx₁]
  simp only [kk]
  rwa [inter_inter_of (Subset.trans hU₀ hrq'.1), inter_inter_of (Subset.trans hU₁ hrq'.1)]

end Generic

namespace Generic

variable {hl : IsLim δ} {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext}

/-- For `b ∈ J`, the set `j''⋃b` belongs to `j(b)`. -/
theorem IsCollapse.exists_image (hπ : J.IsCollapse (.countable hl) π) {b : V} (hb : b ∈ J) :
    ∃ a, a ∈ (J.uf (.countable hl)).j b ∧ ∀ z, z ∈ π a ↔ ∃ y, y ∈ sUnion b ∧ z = π ((J.uf (.countable hl)).j y) := by
  let K := J.uf (.countable hl)
  have hbV := (mem_condQ.1 (J.mem_P hb)).1
  let f : K.Fnc := K.fnOf b hb (fun x => x)
  have hfd : f.dm = b := K.fnOf_dm hb (by prove_def)
  have hfe : ∀ {c x}, Pr c b → x ∈ c → f.ev x = x ∩ sUnion b := fun hc hx => K.fnOf_ev hb (by prove_def) hc hx
  refine ⟨K.cls f, ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨c, hc, hcb, hcd⟩ := K.dir _ _ hb (K.cst b).dm_mem
    exact TowerUF.cls_mem.2 ⟨c, hc, hfd.symm ▸ hcb, hcd, fun x hx => by rw [hfe hcb hx, K.cst_ev b hcd hx]; exact hcb.2 x hx⟩
  · obtain ⟨a, rfl⟩ := hπ.trans _ _ hz
    obtain ⟨g, rfl⟩ := K.cls_surjective a
    obtain ⟨c, hc, hcg, hcf, h1⟩ := TowerUF.cls_mem.1 ((hπ.mem_iff _ _).1 hz)
    rw [hfd] at hcf
    have hev : ∀ {n : ℕ} {h : (Fin n → V) → V}, DT h → DT fun c => g.ev (h c) := fun hh => g.ev_def hh
    obtain ⟨r, hr, hrc, y, hy, h2⟩ := J.meets_below (D := fun r => ∃ y, y ∈ sUnion b ∧ ∀ x, x ∈ r → g.ev x = y) (by prove_def) hc fun p hp => by
      obtain ⟨-, -, hpc⟩ := le_towerRel.1 hp
      have h3 : ∀ x, x ∈ p → g.ev x ∈ x ∩ sUnion b := fun x hx => by
        have := h1 _ (hpc.2 x hx)
        rwa [g.ev_inter hcg, f.ev_inter (hfd.symm ▸ hcf), hfe (hpc.trans hcf) hx] at this
      obtain ⟨y, d, hd, hda, hdU, h4⟩ := exists_condQ_const hl hp.1 (R := fun y x => y ∈ sUnion b ∧ g.ev x = y) (by prove_def) fun x hx =>
        ⟨_, .inl (mem_inter.1 (h3 x hx)).1, (mem_inter.1 (h3 x hx)).2, rfl⟩
      obtain ⟨x, hx⟩ := (mem_condQ.1 hd).2.1.nonempty
      exact ⟨d, le_towerRel.2 ⟨hd, hp.1, .of_subset hda hdU⟩, y, (h4 x hx).1, fun x hx => (h4 x hx).2⟩
    refine ⟨y, hy, congrArg π (TowerUF.cls_eq.2 ?_)⟩
    obtain ⟨t, ht, h3, h4⟩ := K.dir _ _ hr (K.cst y).dm_mem
    have h5 := h3.trans ((le_towerRel.1 hrc).2.2)
    refine ⟨t, ht, h5.trans hcg, h4, fun x hx => ?_⟩
    rw [K.cst_ev y h4 hx, ← g.ev_inter ((le_towerRel.1 hrc).2.2.trans hcg)]
    exact h2 _ (h3.2 x hx)
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, hr, hrb, h1⟩ := J.exists_mem_and hb (isTrans_Vs hl.1 _ (sUnion_mem_Vs hl hbV) y hy)
    obtain ⟨t, ht, h3, h4⟩ := K.dir _ _ hr (K.cst y).dm_mem
    refine (hπ.mem_iff _ _).2 (TowerUF.cls_mem.2 ⟨t, ht, h4, hfd.symm ▸ h3.trans hrb, fun x hx => ?_⟩)
    rw [K.cst_ev y h4 hx, hfe (h3.trans hrb) hx]
    exact mem_inter.2 ⟨(mem_inter.1 (h1 _ (h3.2 x hx))).1, hy⟩

/-- The sets of `V_δ` are countable in `V[J]`. -/
theorem chk_leC_omega (hδ : HasStrongEmb δ) (J : Generic (towerQ δ hl)) {S : V} (hS : S ∈ Vs δ) : J.chkEmb S ≼ᶜ omega := by
  obtain ⟨π, hπ⟩ := J.exists_isCollapse hl hδ
  let K := J.uf (.countable hl)
  obtain ⟨a, ha, h1⟩ := hπ.exists_image (J.countable_mem hS)
  rw [(countable_subsets_mem_condQ hl hS).2] at h1
  have hm : ∀ x, x ∈ sep (power S) (fun x => x ≼ᶜ omega) → x ≼ᶜ omega := fun x hx => ((mem_sep).1 hx).2
  have h2 : a ≼ᶜ omega := (up_j_iff (P := fun _ c => ∀ x, x ∈ c 0 → x ≼ᶜ omega) (by prove_up) K ![sep (power S) fun x => x ≼ᶜ omega]).2
    hm a ha
  have h3 := hπ.emb.leC h2
  rw [hπ.emb.map_omega, hπ.emb_apply] at h3
  obtain ⟨c, -, hc⟩ := hπ.exists_jmap S
  refine (leC_of (F := app c) (fun x hx => ?_) (fun x y hx hy hxy => ?_)).trans h3
  · obtain ⟨x, hx', rfl⟩ := J.chkEmb.mem_map.1 hx
    exact (h1 _).2 ⟨x, hx', hc x hx'⟩
  · obtain ⟨x, hx', rfl⟩ := J.chkEmb.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := J.chkEmb.mem_map.1 hy
    rw [hc x hx', hc y hy'] at hxy
    have h4 : K.j x = K.j y := hπ.emb.eq_iff.1 hxy
    exact congrArg J.chkEmb ((up_j_iff (P := fun _ c => c 0 = c 1) (by prove_up) K ![x, y]).1 h4)

/-- A countable sequence of ordinals below `δ` in `V[J]` is bounded. -/
theorem exists_bound (hδ : HasStrongEmb δ) (J : Generic (towerQ δ hl)) {f : J.Ext} (hf : IsFunc f omega (J.chkEmb δ)) :
    ∃ β, β ∈ δ ∧ ∀ n, n ∈ (omega : J.Ext) → app f n ∈ J.chkEmb β := by
  let i := J.chkEmb
  let A : V → V := fun α => sep (power α) fun x => x ≼ᶜ omega
  let Φ : V := lam δ fun α => lam (A α) fun _ => ∅
  have hΦ : ∀ α, α ∈ δ → app Φ α = lam (A α) fun _ => ∅ := fun α hα => app_lam hα
  have hdom : ∀ α, α ∈ δ → dom (app Φ α) = A α := fun α hα => by rw [hΦ α hα]; exact (isFn_lam _).dom_eq
  have hαV : ∀ α, α ∈ δ → α ∈ Vs δ := fun α hα => (mem_Vs hl.1).2 (by rwa [rk_ord (hl.1.mem hα)])
  let F : J.Ext := lam omega fun n => app (i Φ) (app f n)
  have hF : ∀ n, n ∈ (omega : J.Ext) → ∃ α, α ∈ δ ∧ app f n = i α ∧ app F n = i (app Φ α) := fun n hn => by
    obtain ⟨α, hα, h1⟩ := i.mem_map.1 (hf.app_mem hn)
    exact ⟨α, hα, h1, by rw [show app F n = app (i Φ) (app f n) from app_lam hn, h1, i.map_app]⟩
  obtain ⟨q, B, E, hq, hcap⟩ := exists_captured hl hδ J (S := repl δ (app Φ)) (F := F) ((isFn_lam _).isFunc fun n hn => by
    obtain ⟨α, hα, -, h1⟩ := hF n hn
    rw [h1]; exact i.mem_iff.2 (mem_repl_of_mem hα)) fun n hn g hg => by
      obtain ⟨α, hα, -, h1⟩ := hF (i n) (i.mem_omega_iff.2 hn)
      rw [h1, i.eq_iff] at hg
      rw [← hg, hdom α hα]; exact J.countable_mem (hαV α hα)
  have hqδ := (mem_Vs hl.1).1 (sUnion_mem_Vs hl (mem_condQ.1 (J.mem_P hq)).1)
  refine ⟨_, hl.2.2 _ hqδ, fun n' hn' => ?_⟩
  obtain ⟨n, hn, rfl⟩ := i.exists_omega hn'
  obtain ⟨r, b, -, -, -, h1, h2⟩ := hcap n hn
  obtain ⟨α, hα, h3, h4⟩ := hF (i n) hn'
  rw [h4, i.eq_iff] at h1
  rw [← h1, hdom α hα, (countable_subsets_mem_condQ hl (hαV α hα)).2] at h2
  rw [h3, i.mem_iff, ← rk_ord (hl.1.mem hα)]
  exact ((isOrd_rk _).mem_succ_iff (isOrd_rk _)).2 (rk_mono h2)

/-- **The cardinal `δ` is the first uncountable cardinal of `V[J]`.** -/
theorem isOmega1_chk (hδ : HasStrongEmb δ) (J : Generic (towerQ δ hl)) : IsOmega1 (J.chkEmb δ) := by
  have hδO : IsOrd (J.chkEmb δ) := J.chkEmb.isOrd_iff.2 hl.1
  refine ⟨hδO, fun α => ⟨fun hα => ?_, fun ⟨hα, hαω⟩ => ?_⟩⟩
  · obtain ⟨α, hα', rfl⟩ := J.chkEmb.mem_map.1 hα
    exact ⟨J.chkEmb.isOrd_iff.2 (hl.1.mem hα'), J.chk_leC_omega hδ ((mem_Vs hl.1).2 (by rwa [rk_ord (hl.1.mem hα')]))⟩
  · refine (hα.mem_or_subset hδO).resolve_right fun h => ?_
    have h0 := J.chkEmb.mem_iff.2 (empty_mem_lim hl)
    obtain ⟨f, hf, h1, h2⟩ := exists_enum_omega (J.chkEmb ∅) ((leC_of_subset h).trans hαω)
    obtain ⟨β, hβ, h3⟩ := J.exists_bound hδ (f := f) (hf.isFunc fun n hn => (h1 n hn).elim id fun h => h ▸ h0)
    obtain ⟨n, hn, h4⟩ := h2 _ (J.chkEmb.mem_iff.2 hβ)
    exact mem_irrefl β (J.chkEmb.mem_iff.1 (h4 ▸ h3 n hn))

end Generic

end ZFC

end SetModel
