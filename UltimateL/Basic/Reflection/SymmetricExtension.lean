module

public import UltimateL.Basic.HODWoodin.SymmetricReals

/-!
# The reals of a model of AD are the reals of a symmetric collapse

Let `N` and `W` be submodels of `U` with the property `RealLevels e i l`, so that the reals of `W` are the reals in the extensions of `N` by the filters in `W` that are generic for forcing notions in
`V_l` of `N`. There are a forcing extension `U[K]` and an `N`-generic filter `H ∈ U[K]` for `Col(ω, <l)` such that the reals of `W` are the reals of `U[K]` in the models `N[H ↾ α]`, `α < l`
(`RealLevels.exists_symmetric`). The filter `H` can be chosen to contain a given condition.

The conditions of the forcing notion are the pairs `(α, h)` for which `h ∈ W` is `N`-generic for `Col(ω, <α)`, with `α < l`, and `H` is the union of the filters `h` in `K`. The construction is the one
of `EndEmb.Caught.exists_symmetric_of`, with `RealLevels.exists_step` for the density. It does not need that `l` is regular in `N`.

`WoodinModel.exists_symmetric` is this statement for the model with Woodin cardinals below the first uncountable ordinal `l` of a model `V` of AD: `U` is the extension of `V` in which the model is
constructed, and the reals of `V` are the reals of the symmetric collapse.

## References

* J. R. Steel, *The derived model theorem*, Section 6.
* P. B. Larson, *Six lectures on the stationary tower*, Theorem 6.2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

open SymmetricCollapse

section Forcing

variable {N W U : Type u} [L.Structure N] [L.Structure W] [L.Structure U] [IsZF N] [IsZF W] [IsZF U] {e : EndEmb N U} {i : EndEmb W U} {l : N} {l' : W}

/-- The pairs `(α, h)` for which `h ∈ W` is `N`-generic for `Col(ω, <α)`, with `α < l`. -/
noncomputable def HW (e : EndEmb N U) (i : EndEmb W U) (l : N) (l' : W) : U := sep (HP e l) fun z => psnd z ∈ i (power (colP l'))

theorem mem_HW (hl : IsOrd l) (hl' : i l' = e l) {z : U} :
    z ∈ HW e i l l' ↔ ∃ α, α ∈ l ∧ ∃ (k : Generic (levyCol α)) (s : W), z = opair (e α) (i s) ∧ IsImg e k (i s) := by
  have h1 : i (colP l') = e (colP l) := by rw [i.map_colP, e.map_colP, hl']
  rw [HW, mem_sep, mem_HP hl]
  constructor
  · rintro ⟨⟨α, hα, k, s, rfl, hs⟩, h2⟩
    rw [psnd_opair] at h2
    obtain ⟨s, -, rfl⟩ := i.mem_map.1 h2
    exact ⟨α, hα, k, s, rfl, hs⟩
  · rintro ⟨α, hα, k, s, rfl, hs⟩
    refine ⟨⟨α, hα, k, _, rfl, hs⟩, ?_⟩
    rw [psnd_opair, i.mem_iff, mem_power, ← i.subset_iff, h1]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := (hs x).1 hx
    exact e.mem_iff.2 (colP_mono (hl.1 α hα) _ (k.mem_P hq))

theorem le_HW {z z' : U} : Le (HW e i l l') (HR e l) z' z ↔ z' ∈ HW e i l l' ∧ z ∈ HW e i l l' ∧ pfst z ⊆ pfst z' ∧ psnd z ⊆ psnd z' := by
  have h1 : ∀ {z}, z ∈ HW e i l l' → z ∈ HP e l := fun h => ((mem_sep).1 h).1
  have h2 : Le (HW e i l l') (HR e l) z' z ↔ z' ∈ HW e i l l' ∧ z ∈ HW e i l l' ∧ Le (HP e l) (HR e l) z' z :=
    ⟨fun h => ⟨h.1, h.2.1, h1 h.1, h1 h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2.2⟩⟩
  rw [h2, le_HR]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2.2⟩, fun h => ⟨h.1, h.2.1, h1 h.1, h1 h.2.1, h.2.2⟩⟩

end Forcing

variable {N W U : Type u} [L.Structure N] [L.Structure W] [L.Structure U] [IsZFC N] [IsZF W] [IsZF U] {e : EndEmb N U} {i : EndEmb W U} {l p : N} {l' : W}

/-- **The symmetric collapse.** There are a forcing extension `U[K]` and an `N`-generic filter `H ∈ U[K]` for `Col(ω, <l)` that contains a given condition, such that the reals of `W` are the reals of
`U[K]` that belong to `N[H ↾ α]` for some `α < l`. -/
theorem RealLevels.exists_symmetric [Countable N] [Countable U] (h : RealLevels e i l) (hl' : i l' = e l) (hp : p ∈ colP l) :
    ∃ (ℍ : ForcingNotion U) (K : Generic ℍ) (H : Generic (levyCol l)) (f : EndEmb H.Ext K.Ext), p ∈ H ∧ (∀ a, f (H.chkEmb a) = K.chkEmb (e a)) ∧
      ∀ y : K.Ext, (∃ z, z ∈ Rl W ∧ y = K.chkEmb (i z)) ↔
        y ∈ Rl K.Ext ∧ ∃ α, α ∈ l ∧ ∃ a, y = ev (f H.gen ∩ K.chkEmb (e (colP α))) (K.chkEmb (e a)) := by
  have hlim := h.isLim
  have hlO := hlim.1
  have h0 : ∅ ∈ l := empty_mem_lim hlim
  have hmP : ∀ {z}, z ∈ HW e i l l' ↔ ∃ α, α ∈ l ∧ ∃ (k : Generic (levyCol α)) (s : W), z = opair (e α) (i s) ∧ IsImg e k (i s) := mem_HW hlO hl'
  -- extension of conditions
  have hext : ∀ {α : N}, α ∈ l → ∀ (k : Generic (levyCol α)) (s : W), IsImg e k (i s) → ∀ {q}, q ∈ colP l → q ∩ colS α ∈ k → ∀ {β}, β ∈ l →
      ∀ {z : W}, z ∈ Rl W → ∃ α', α' ∈ l ∧ β ∈ α' ∧ ∃ (k' : Generic (levyCol α')) (s' : W), IsImg e k' (i s') ∧ q ∈ k' ∧ InExt e (i s') (i z) ∧
        Le (HW e i l l') (HR e l) (opair (e α') (i s')) (opair (e α) (i s)) := fun hα k s hs q hq hqα β hβ z hz => by
    obtain ⟨α', h1, h2, h3, k', s', h4, h5, h6, h7⟩ := h.exists_step_real hα hs hq hqα hβ hz
    refine ⟨α', h1, h3, k', s', h4, h6, h7, le_HW.2 ⟨hmP.2 ⟨α', h1, k', s', rfl, h4⟩, hmP.2 ⟨_, hα, k, s, rfl, hs⟩, ?_, ?_⟩⟩
    · rw [pfst_opair, pfst_opair]; exact e.subset_iff.2 h2
    · rw [psnd_opair, psnd_opair]; exact i.subset_iff.2 h5
  obtain ⟨z₁, hz₁⟩ : ∃ z : W, z ∈ Rl W := ⟨_, cstR_mem empty_mem_omega⟩
  have hemp : ∀ {α : N} (k : Generic (levyCol α)), ∅ ∈ k := fun {α} k => by
    obtain ⟨a, ha⟩ := k.exists_mem
    exact k.up ha (le_colR.2 ⟨k.mem_P ha, empty_mem_colP α, fun z hz => (notMem_empty z hz).elim⟩)
  have hinter : ∀ α : N, (∅ : N) ∩ colS α = ∅ := fun α => SetModel.ext fun z => ⟨fun hz => (mem_inter.1 hz).1, fun hz => (notMem_empty z hz).elim⟩
  -- a condition whose filter contains `p`
  obtain ⟨z₀, hz₀, hpz⟩ : ∃ z, z ∈ HW e i l l' ∧ e p ∈ psnd z := by
    obtain ⟨k₀, s₀, h1, h2⟩ := h.exists_generic (ℚ := levyCol ∅) (colP_mem_Vs hlim h.omega_mem h0) (empty_mem_colP ∅)
    obtain ⟨α', -, -, k', s', h3, h4, -, h5⟩ := hext h0 k₀ s₀ h2 hp (by rw [eq_empty_of_mem_colP (inter_colS_mem hp ∅)]; exact h1) h0 hz₁
    exact ⟨_, h5.1, by rw [psnd_opair]; exact (h3 _).2 ⟨p, h4, rfl⟩⟩
  let ℍ : ForcingNotion U := ⟨HW e i l l', HR e l, ⟨z₀, hz₀⟩, fun z hz => le_HW.2 ⟨hz, hz, Subset.refl _, Subset.refl _⟩, fun a b c h1 h2 => by
    obtain ⟨h3, h4, h5, h6⟩ := le_HW.1 h1
    obtain ⟨h7, h8, h9, h10⟩ := le_HW.1 h2
    exact le_HW.2 ⟨h3, h8, fun z hz => h5 z (h9 z hz), fun z hz => h6 z (h10 z hz)⟩⟩
  obtain ⟨K, hK⟩ := exists_generic ℍ hz₀
  have hKm : ∀ {z}, z ∈ K → ∃ α, α ∈ l ∧ ∃ (k : Generic (levyCol α)) (s : W), z = opair (e α) (i s) ∧ IsImg e k (i s) := fun hz => hmP.1 (K.mem_P hz)
  -- the union of the filters
  let H : Generic (levyCol l) := {
    carrier := {q | ∃ z, z ∈ K ∧ e q ∈ psnd z}
    mem_P := by
      rintro q ⟨z, hz, hq⟩
      obtain ⟨α, hα, k, s, rfl, hs⟩ := hKm hz
      rw [psnd_opair] at hq
      exact colP_mono (hlO.1 α hα) _ (k.mem_P (hs.mem_iff.1 hq))
    up := by
      rintro q r ⟨z, hz, hq⟩ hqr
      obtain ⟨α, hα, k, s, rfl, hs⟩ := hKm hz
      rw [psnd_opair] at hq
      have hq' := hs.mem_iff.1 hq
      obtain ⟨-, hr, h2⟩ := le_colR.1 hqr
      have hr' : r ∈ colP α := by
        have := inter_colS_mem hr α
        rwa [show r ∩ colS α = r from SetModel.ext fun z => ⟨fun hz => (mem_inter.1 hz).1, fun hz => mem_inter.2 ⟨hz, colP_subset (k.mem_P hq') (h2 z hz)⟩⟩] at this
      exact ⟨_, hz, by rw [psnd_opair]; exact hs.mem_iff.2 (k.up hq' (le_colR.2 ⟨k.mem_P hq', hr', h2⟩))⟩
    dir := by
      rintro q r ⟨z, hz, hq⟩ ⟨z', hz', hr⟩
      obtain ⟨w, hw, h1, h2⟩ := K.dir hz hz'
      have h3 := (le_HW.1 h1).2.2.2 _ hq
      have h4 := (le_HW.1 h2).2.2.2 _ hr
      obtain ⟨α, hα, k, s, rfl, hs⟩ := hKm hw
      rw [psnd_opair] at h3 h4
      have hq' := hs.mem_iff.1 h3
      have hr' := hs.mem_iff.1 h4
      obtain ⟨t, ht, h7, h8⟩ := k.dir hq' hr'
      have hm := colP_mono (hlO.1 α hα)
      exact ⟨t, ⟨_, hw, by rw [psnd_opair]; exact hs.mem_iff.2 ht⟩, le_colR.2 ⟨hm _ (k.mem_P ht), hm _ (k.mem_P hq'), (le_colR.1 h7).2.2⟩,
        le_colR.2 ⟨hm _ (k.mem_P ht), hm _ (k.mem_P hr'), (le_colR.1 h8).2.2⟩⟩
    meets := fun D hD => by
      obtain ⟨z, hz, x, hx, hxz⟩ := K.meets' (D := fun z => ∃ x, x ∈ e D ∧ x ∈ psnd z) (by prove_def) fun z hz => by
        obtain ⟨α, hα, k, s, rfl, hs⟩ := hmP.1 hz
        obtain ⟨b, hb, hbl, -, hbk⟩ := k.exists_colP_ext hlO hα (empty_mem_colP l) (by rw [hinter]; exact hemp k) (Q := D) fun a ha => by
          obtain ⟨b, hb, h1⟩ := hD a ha
          exact ⟨b, hb, (le_colR.1 h1).1, (le_colR.1 h1).2.2⟩
        obtain ⟨α', -, -, k', s', h3, h4, -, h5⟩ := hext hα k s hs hbl hbk h0 hz₁
        exact ⟨_, h5, e b, e.mem_iff.2 hb, by rw [psnd_opair]; exact h3.mem_iff.2 h4⟩
      obtain ⟨d, hd, rfl⟩ := e.mem_map.1 hx
      exact ⟨d, hd, z, hz, hxz⟩ }
  let j := K.chkEmb.comp e
  let g : K.Ext := bigU K.gen psnd
  have hg : IsImg j H g := fun x => by
    rw [show x ∈ g ↔ _ from mem_bigU]
    constructor
    · rintro ⟨w, hw, hx⟩
      obtain ⟨z, hz, rfl⟩ := K.mem_gen.1 hw
      change x ∈ psnd (K.chkEmb z) at hx
      rw [← K.chkEmb.map_psnd] at hx
      obtain ⟨u, hu, rfl⟩ := K.chkEmb.mem_map.1 hx
      obtain ⟨α, hα, k, s, rfl, hs⟩ := hKm hz
      rw [psnd_opair] at hu
      obtain ⟨q, hq, rfl⟩ := (hs u).1 hu
      exact ⟨q, ⟨_, hz, by rw [psnd_opair]; exact hs.mem_iff.2 hq⟩, rfl⟩
    · rintro ⟨q, ⟨z, hz, hq⟩, rfl⟩
      exact ⟨K.chkEmb z, K.chk_mem_gen.2 hz, by rw [← K.chkEmb.map_psnd]; exact K.chkEmb.mem_iff.2 hq⟩
  -- the restrictions of the union
  have hres : ∀ {α β : N} {k : Generic (levyCol α)} {s : W}, opair (e α) (i s) ∈ K → IsImg e k (i s) → β ⊆ α → g ∩ K.chkEmb (e (colP β)) = K.chkEmb (i s ∩ e (colP β)) :=
    fun {α β k s} hz hs hβ => SetModel.ext fun x => by
      rw [K.chkEmb.map_inter, mem_inter, mem_inter]
      refine and_congr_left fun hx => ⟨fun h1 => ?_, fun h1 => ?_⟩
      · obtain ⟨q, hq, rfl⟩ := (hg x).1 h1
        refine K.chkEmb.mem_iff.2 (hs.mem_iff.2 (k.mem_of_subset H (fun a ha => ⟨_, hz, by rw [psnd_opair]; exact hs.mem_iff.2 ha⟩) (colP_mono hβ _ (e.mem_iff.1 (K.chkEmb.mem_iff.1 hx))) hq))
      · obtain ⟨u, hu, rfl⟩ := K.chkEmb.mem_map.1 h1
        obtain ⟨q, hq, rfl⟩ := (hs u).1 hu
        exact (hg _).2 ⟨q, ⟨_, hz, by rw [psnd_opair]; exact hu⟩, rfl⟩
  refine ⟨ℍ, K, H, hg.emb, ⟨z₀, hK, hpz⟩, fun a => hg.emb_chk a, fun y => ?_⟩
  rw [hg.emb_gen]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨K.chkEmb.mem_Rl_iff.2 (i.mem_Rl_iff.2 hz), ?_⟩
    have hzω : i z ⊆ e (prod omega omega) := by rw [e.map_prod, e.map_omega, ← i.map_omega, ← i.map_prod, i.subset_iff]; exact (mem_Rl.1 hz).1
    obtain ⟨w, hw, t, ht, h1⟩ := K.meets' (D := fun w => ∃ t, t ∈ e (power (prod (prod omega omega) (colP l))) ∧ i z = ev (psnd w) (selN t)) (by prove_def) fun w hw => by
      obtain ⟨α, hα, k, s, rfl, hs⟩ := hmP.1 hw
      obtain ⟨α', h1, -, k', s', h3, -, h4, h5⟩ := hext hα k s hs (empty_mem_colP l) (by rw [hinter]; exact hemp k) h0 hz
      obtain ⟨t, ht, h6⟩ := h3.exists_selN h4 hzω
      refine ⟨_, h5, e t, e.mem_iff.2 (mem_power.2 fun v hv => ?_), by rw [psnd_opair]; exact h6⟩
      obtain ⟨a, q, ha, hq, rfl⟩ := mem_prod.1 (mem_power.1 ht v hv)
      exact opair_mem_prod.2 ⟨ha, colP_mono (hlO.1 _ h1) _ hq⟩
    obtain ⟨t, -, rfl⟩ := e.mem_map.1 ht
    obtain ⟨α, hα, k, s, rfl, hs⟩ := hKm hw
    have h2 : i s ∩ e (colP α) = i s := SetModel.ext fun x => by
      rw [mem_inter, and_iff_left_iff_imp]
      intro hx
      obtain ⟨q, hq, rfl⟩ := (hs x).1 hx
      exact e.mem_iff.2 (k.mem_P hq)
    exact ⟨α, hα, selN t, by rw [hres hw hs (Subset.refl _), h2, ← K.chkEmb.map_ev, e.map_selN, h1, psnd_opair]⟩
  · rintro ⟨hy, α, hα, a, rfl⟩
    obtain ⟨w, hw, h1⟩ := K.meets' (D := fun w => e α ⊆ pfst w) (by prove_def) fun w hw => by
      obtain ⟨α', hα', k, s, rfl, hs⟩ := hmP.1 hw
      obtain ⟨β, h1, h2, k', s', h3, -, -, h5⟩ := hext hα' k s hs (empty_mem_colP l) (by rw [hinter]; exact hemp k) hα hz₁
      exact ⟨_, h5, by rw [pfst_opair]; exact e.subset_iff.2 ((hlO.mem h1).1 α h2)⟩
    obtain ⟨β, hβ, k, s, rfl, hs⟩ := hKm hw
    rw [pfst_opair, e.subset_iff] at h1
    rw [hres hw hs h1, ← K.chkEmb.map_ev] at hy ⊢
    obtain ⟨z, hz, h2⟩ := h.exists_real_of_inExt (ℚ := levyCol β) (colP_mem_Vs hlim h.omega_mem hβ) hs (K.chkEmb.mem_Rl_iff.1 hy) (hs.trans (hs.inExt_inter _) ⟨a, rfl⟩)
    exact ⟨z, hz, by rw [h2]⟩

/-- **The reals of a model of AD are the reals of a symmetric collapse of the model with Woodin cardinals.** There is an outer model `U` of the extension `M.G.Ext` with a
filter `H` that is generic over the model for `Col(ω, <l)`, such that the reals of `V` are the reals of `U` that belong to the extensions by `H ↾ α`, `α < l`. -/
theorem WoodinModel.exists_symmetric {V : Type u} [L.Structure V] [IsZF V] [Countable V] {h : AD V} {Y l : V} (M : WoodinModel h Y l) (hl : IsOmega1 l)
    (lN : classSub (InL M.X)) (hlN : (lN : M.G.Ext) = M.G.chkEmb l) :
    letI := M.zfc
    ∃ (U : Type u) (_ : L.Structure U) (_ : IsZF U) (e : EndEmb M.G.Ext U) (H : Generic (levyCol lN)) (f : EndEmb H.Ext U),
      (∀ a : classSub (InL M.X), f (H.chkEmb a) = e (a : M.G.Ext)) ∧
      ∀ y : U, (∃ z, z ∈ Rl V ∧ y = e (M.G.chkEmb z)) ↔ y ∈ Rl U ∧ ∃ α, α ∈ lN ∧ ∃ a : classSub (InL M.X), y = ev (f H.gen ∩ e (colP α : classSub (InL M.X))) (e (a : M.G.Ext)) := by
  have := M.zfc
  obtain ⟨ℍ, K, H, f, -, h2, h3⟩ := (M.realLevels (h.isReg_omega1 hl).1 ((hl.2 _).2 ⟨isOrd_omega, .refl _⟩) hlN).exists_symmetric hlN.symm (empty_mem_colP lN)
  exact ⟨K.Ext, inferInstance, inferInstance, K.chkEmb, H, f, h2, h3⟩

end SetModel
