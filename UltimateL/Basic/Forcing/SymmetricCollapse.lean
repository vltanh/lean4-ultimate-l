module

public import UltimateL.Basic.Forcing.SmallExtensions
public import UltimateL.Basic.StationaryTower.OmegaClosed
public import UltimateL.Basic.UniversallyBaire.MeasureSystem

/-!
# Matching a model with a Levy collapse

Let `δ` be inaccessible in `V`, and let `U` be a countable model of ZFC that contains `V`, has the same ordinals, in which `δ` is `ω₁`, and in which every
`ω`-sequence of elements of `V` belongs to an extension of `V` by a forcing notion of `V_δ`. Then some generic extension `U[K]` contains
an extension `V[H]` of `V`, with `H` generic for `Col(ω, <δ)`, such that `U` and `V[H]` have the same `ω`-sequences of elements of `V`
(`EndEmb.Caught.exists_symmetric_of`). The filter `H` can be chosen to contain a given condition and to extend a given filter of `U` that is `V`-generic for `Col(ω, <α)`, `α < δ`.

The conditions of the forcing notion are the pairs `(α, h)` for which `h ∈ U` is `V`-generic for `Col(ω, <α)`, with `α < δ`, and `H` is the
union of the filters `h` in `K`. This is the construction in the proof of Theorem 6.2 of P. B. Larson, *Six lectures on the stationary tower*.
-/

@[expose] public section

namespace SetModel

universe u v

namespace SymmetricCollapse

variable {V : Type u} [L.Structure V] [IsZFC V] {U : Type v} [L.Structure U] [IsZFC U] (e : EndEmb V U) (δ : V)

/-- The pairs `(α, h)` for which `h` is `V`-generic for `Col(ω, <α)`, with `α < δ`. -/
noncomputable def HP : U := sep (prod (e δ) (power (e (colP δ)))) fun z =>
  GenIn (app (e (lam δ colP)) (pfst z)) (app (e (lam δ colR)) (pfst z)) (app (e (lam δ fun α => power (colP α))) (pfst z)) (psnd z)

/-- The order of the pairs `(α, h)`: extension of the filter. -/
noncomputable def HR : U := sep (prod (HP e δ) (HP e δ)) fun w => pfst (psnd w) ⊆ pfst (pfst w) ∧ psnd (psnd w) ⊆ psnd (pfst w)

variable {e δ}

theorem mem_HP (hδ : IsOrd δ) {z : U} : z ∈ HP e δ ↔ ∃ α, α ∈ δ ∧ ∃ (h : Generic (levyCol α)) (s : U), z = opair (e α) s ∧ ∀ x, x ∈ s ↔ ∃ q, q ∈ h ∧ x = e q := by
  rw [show z ∈ HP e δ ↔ _ from mem_sep]
  have key : ∀ {α s}, α ∈ δ → (GenIn (app (e (lam δ colP)) (e α)) (app (e (lam δ colR)) (e α)) (app (e (lam δ fun α => power (colP α))) (e α)) s ↔
      ∃ h : Generic (levyCol α), ∀ x, x ∈ s ↔ ∃ q, q ∈ h ∧ x = e q) := fun {α s} hα => by
    rw [← e.map_app, ← e.map_app, ← e.map_app, app_lam hα, app_lam hα, app_lam hα]
    exact e.genIn_iff (ℚ := levyCol α)
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, s, ha, hs, rfl⟩ := mem_prod.1 h1
    obtain ⟨α, hα, rfl⟩ := e.mem_map.1 ha
    rw [pfst_opair, psnd_opair] at h2
    obtain ⟨h, h3⟩ := (key hα).1 h2
    exact ⟨α, hα, h, s, rfl, h3⟩
  · rintro ⟨α, hα, h, s, rfl, h3⟩
    rw [pfst_opair, psnd_opair]
    refine ⟨opair_mem_prod.2 ⟨e.mem_iff.2 hα, mem_power.2 fun x hx => ?_⟩, (key hα).2 ⟨h, h3⟩⟩
    obtain ⟨q, hq, rfl⟩ := (h3 x).1 hx
    exact e.mem_iff.2 (colP_mono (hδ.1 α hα) _ (h.mem_P hq))

theorem le_HR {z z' : U} : Le (HP e δ) (HR e δ) z' z ↔ z' ∈ HP e δ ∧ z ∈ HP e δ ∧ pfst z ⊆ pfst z' ∧ psnd z ⊆ psnd z' := by
  unfold Le
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [HR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact ⟨fun h => h.2, fun h => ⟨⟨h1, h2⟩, h⟩⟩

end SymmetricCollapse

open SymmetricCollapse

theorem empty_mem_colP {V : Type u} [L.Structure V] [IsZFC V] (δ : V) : ∅ ∈ colP δ :=
  mem_colP.2 ⟨empty_mem_fins _, fun _ _ _ h => (notMem_empty _ h).elim, fun _ _ _ h => (notMem_empty _ h).elim⟩

theorem eq_empty_of_mem_colP {V : Type u} [L.Structure V] [IsZFC V] {q : V} (hq : q ∈ colP (∅ : V)) : q = ∅ := SetModel.ext fun z => ⟨fun hz => by
  obtain ⟨w, v, -, hv, -⟩ := mem_prod.1 (colP_subset hq hz)
  exact (notMem_empty v hv).elim, fun hz => (notMem_empty z hz).elim⟩

/-- If `h ⊆ h'` for generic filters of `Col(ω, <α)` and `Col(ω, <δ)`, then `h` contains the conditions of `Col(ω, <α)` in `h'`. -/
theorem Generic.mem_of_subset {V : Type u} [L.Structure V] [IsZFC V] {α δ q : V} (h : Generic (levyCol α)) (h' : Generic (levyCol δ)) (hs : ∀ a, a ∈ h → a ∈ h')
    (hq : q ∈ colP α) (hq' : q ∈ h') : q ∈ h := by
  obtain ⟨a, ha, h1⟩ := h.meets' (D := fun a => q ⊆ a ∨ q ∪ a ∉ colP α) (by prove_def) fun a ha => by
    by_cases h1 : q ∪ a ∈ colP α
    · exact ⟨_, le_colR.2 ⟨h1, ha, fun z hz => mem_union.2 (.inr hz)⟩, .inl fun z hz => mem_union.2 (.inl hz)⟩
    · exact ⟨a, (levyCol α).isPoset.refl ha, .inr h1⟩
  refine h.up ha (le_colR.2 ⟨h.mem_P ha, hq, h1.resolve_right fun h2 => h2 ?_⟩)
  obtain ⟨b, hb, h3, h4⟩ := h'.dir hq' (hs a ha)
  have hb1 := mem_colP.1 (h'.mem_P hb)
  have hab : ∀ z, z ∈ q ∪ a → z ∈ b := fun z hz => (mem_union.1 hz).elim (fun hz => (le_colR.1 h3).2.2 z hz) fun hz => (le_colR.1 h4).2.2 z hz
  exact mem_colP.2 ⟨union_mem_fins (mem_colP.1 hq).1 (mem_colP.1 (h.mem_P ha)).1, fun z β β' h5 h6 => hb1.2.1 z β β' (hab _ h5) (hab _ h6),
    fun β n v h5 => hb1.2.2 β n v (hab _ h5)⟩

namespace EndEmb

variable {V : Type u} [L.Structure V] [IsZFC V] {U : Type v} [L.Structure U] [IsZFC U] {e : EndEmb V U} {δ p : V}

/-- **Matching with a Levy collapse.** The model `U` has a generic extension that contains a generic extension `V[H]` of `V` by `Col(ω, <δ)` with the same `ω`-sequences of elements of `V` as `U`.
The filter `H` extends a given `V`-generic filter `h₀ ∈ U` on `Col(ω, <α)`, `α < δ`, and contains a given condition whose restriction to `α` is in `h₀`. -/
theorem Caught.exists_symmetric_of [Countable V] [Countable U] (hc : e.Caught δ) (hδ : IsInacc δ) (hω₁ : IsOmega1 (e δ)) (hO : ∀ a : U, IsOrd a → ∃ b, a = e b)
    {α₀ : V} (hα₀ : α₀ ∈ δ) (h₀ : Generic (levyCol α₀)) {s₀ : U} (hs₀ : ∀ x, x ∈ s₀ ↔ ∃ q, q ∈ h₀ ∧ x = e q) (hp : p ∈ colP δ) (hpα : p ∩ colS α₀ ∈ h₀) :
    ∃ (ℍ : ForcingNotion U) (K : Generic ℍ) (H : Generic (levyCol δ)) (E : EndEmb H.Ext K.Ext), p ∈ H ∧ (∀ q, q ∈ h₀ → q ∈ H) ∧
      (∀ x, E (H.chkEmb x) = K.chkEmb (e x)) ∧
      (∀ y : U, IsFn y omega → (∀ n, n ∈ (omega : U) → ∃ v, app y n = e v) → ∃ y', E y' = K.chkEmb y) ∧
      ∀ y : H.Ext, IsFn y omega → (∀ n, n ∈ (omega : H.Ext) → ∃ v, app y n = H.chkEmb v) → ∃ y', E y = K.chkEmb y' := by
  have hlim : IsLim δ := hδ.1.1
  have hδO := hlim.1
  have h0 : ∅ ∈ δ := by
    obtain ⟨α, hα⟩ := hlim.2.1
    exact (isOrd_empty.mem_or_subset hδO).resolve_right fun h => notMem_empty α (h α hα)
  -- extension of conditions
  have hext : ∀ {α : V}, α ∈ δ → ∀ (h : Generic (levyCol α)) (s : U), (∀ x, x ∈ s ↔ ∃ q, q ∈ h ∧ x = e q) → ∀ {q}, q ∈ colP δ → q ∩ colS α ∈ h → ∀ {β}, β ∈ δ →
      ∀ {y : U}, IsFn y omega → (∀ n, n ∈ (omega : U) → ∃ v, app y n = e v) → ∃ α', α' ∈ δ ∧ β ∈ α' ∧ ∃ (h' : Generic (levyCol α')) (s' : U),
        (∀ x, x ∈ s' ↔ ∃ q, q ∈ h' ∧ x = e q) ∧ q ∈ h' ∧ (∃ a, y = ev s' (e a)) ∧ Le (HP e δ) (HR e δ) (opair (e α') s') (opair (e α) s) := fun hα h s hs q hq hqα β hβ y hy hy' => by
    obtain ⟨α', h1, h2, h3, h', s', h4, h5, h6, h7⟩ := hc.exists_extend hδ hω₁ hα h hs hq hqα hβ hy hy'
    refine ⟨α', h1, h2, h', s', h4, h6, h7, le_HR.2 ⟨(mem_HP hδO).2 ⟨α', h1, h', s', rfl, h4⟩, (mem_HP hδO).2 ⟨_, hα, h, s, rfl, hs⟩, ?_, ?_⟩⟩
    · rw [pfst_opair, pfst_opair]; exact e.subset_iff.2 h3
    · rw [psnd_opair, psnd_opair]; exact h5
  let y₀ : U := lam omega fun _ => ∅
  have hy₀ : IsFn y₀ omega := isFn_lam _
  have hy₀' : ∀ n, n ∈ (omega : U) → ∃ v, app y₀ n = e v := fun n hn => ⟨∅, by rw [e.map_empty]; exact app_lam hn⟩
  have hemp : ∀ {α : V} (h : Generic (levyCol α)), ∅ ∈ h := fun {α} h => by
    obtain ⟨a, ha⟩ := h.exists_mem
    exact h.up ha (le_colR.2 ⟨h.mem_P ha, empty_mem_colP α, fun z hz => (notMem_empty z hz).elim⟩)
  have hinter : ∀ α : V, (∅ : V) ∩ colS α = ∅ := fun α => SetModel.ext fun z => ⟨fun hz => (mem_inter.1 hz).1, fun hz => (notMem_empty z hz).elim⟩
  -- a condition whose filter contains `p`
  obtain ⟨z₀, hz₀, hpz, hsz⟩ : ∃ z, z ∈ HP e δ ∧ e p ∈ psnd z ∧ s₀ ⊆ psnd z := by
    obtain ⟨α', h2, -, h', s', h3, h4, -, h5⟩ := hext hα₀ h₀ s₀ hs₀ hp hpα h0 hy₀ hy₀'
    have h6 := (le_HR.1 h5).2.2.2
    rw [psnd_opair, psnd_opair] at h6
    exact ⟨_, h5.1, by rw [psnd_opair]; exact (h3 _).2 ⟨p, h4, rfl⟩, by rw [psnd_opair]; exact h6⟩
  let ℍ : ForcingNotion U := ⟨HP e δ, HR e δ, ⟨z₀, hz₀⟩, fun z hz => le_HR.2 ⟨hz, hz, Subset.refl _, Subset.refl _⟩, fun a b c h1 h2 => by
    obtain ⟨h3, h4, h5, h6⟩ := le_HR.1 h1
    obtain ⟨h7, h8, h9, h10⟩ := le_HR.1 h2
    exact le_HR.2 ⟨h3, h8, fun z hz => h5 z (h9 z hz), fun z hz => h6 z (h10 z hz)⟩⟩
  obtain ⟨K, hK⟩ := exists_generic ℍ hz₀
  have hKm : ∀ {z}, z ∈ K → ∃ α, α ∈ δ ∧ ∃ (h : Generic (levyCol α)) (s : U), z = opair (e α) s ∧ ∀ x, x ∈ s ↔ ∃ q, q ∈ h ∧ x = e q := fun hz => (mem_HP hδO).1 (K.mem_P hz)
  have hdir : ∀ {z z'}, z ∈ K → z' ∈ K → ∃ w, w ∈ K ∧ psnd z ⊆ psnd w ∧ psnd z' ⊆ psnd w := fun hz hz' => by
    obtain ⟨w, hw, h1, h2⟩ := K.dir hz hz'
    exact ⟨w, hw, (le_HR.1 h1).2.2.2, (le_HR.1 h2).2.2.2⟩
  -- the union of the filters
  let H : Generic (levyCol δ) := {
    carrier := {q | ∃ z, z ∈ K ∧ e q ∈ psnd z}
    mem_P := by
      rintro q ⟨z, hz, hq⟩
      obtain ⟨α, hα, h, s, rfl, hs⟩ := hKm hz
      rw [psnd_opair] at hq
      obtain ⟨q', hq', h1⟩ := (hs _).1 hq
      exact e.eq_iff.1 h1 ▸ colP_mono (hδO.1 α hα) _ (h.mem_P hq')
    up := by
      rintro q r ⟨z, hz, hq⟩ hqr
      obtain ⟨α, hα, h, s, rfl, hs⟩ := hKm hz
      rw [psnd_opair] at hq
      obtain ⟨q', hq', h1⟩ := (hs _).1 hq
      obtain rfl := e.eq_iff.1 h1
      obtain ⟨-, hr, h2⟩ := le_colR.1 hqr
      have hr' : r ∈ colP α := by
        have := inter_colS_mem hr α
        rwa [show r ∩ colS α = r from SetModel.ext fun z => ⟨fun hz => (mem_inter.1 hz).1, fun hz => mem_inter.2 ⟨hz, colP_subset (h.mem_P hq') (h2 z hz)⟩⟩] at this
      exact ⟨_, hz, by rw [psnd_opair]; exact (hs _).2 ⟨r, h.up hq' (le_colR.2 ⟨h.mem_P hq', hr', h2⟩), rfl⟩⟩
    dir := by
      rintro q r ⟨z, hz, hq⟩ ⟨z', hz', hr⟩
      obtain ⟨w, hw, h1, h2⟩ := hdir hz hz'
      have h3 := h1 _ hq
      have h4 := h2 _ hr
      obtain ⟨α, hα, h, s, rfl, hs⟩ := hKm hw
      rw [psnd_opair] at h3 h4
      obtain ⟨q', hq', h5⟩ := (hs _).1 h3
      obtain rfl := e.eq_iff.1 h5
      obtain ⟨r', hr', h6⟩ := (hs _).1 h4
      obtain rfl := e.eq_iff.1 h6
      obtain ⟨t, ht, h7, h8⟩ := h.dir hq' hr'
      have hm := colP_mono (hδO.1 α hα)
      exact ⟨t, ⟨_, hw, by rw [psnd_opair]; exact (hs _).2 ⟨t, ht, rfl⟩⟩, le_colR.2 ⟨hm _ (h.mem_P ht), hm _ (h.mem_P hq'), (le_colR.1 h7).2.2⟩,
        le_colR.2 ⟨hm _ (h.mem_P ht), hm _ (h.mem_P hr'), (le_colR.1 h8).2.2⟩⟩
    meets := fun D hD => by
      obtain ⟨z, hz, x, hx, hxz⟩ := K.meets' (D := fun z => ∃ x, x ∈ e D ∧ x ∈ psnd z) (by prove_def) fun z hz => by
        obtain ⟨α, hα, h, s, rfl, hs⟩ := (mem_HP hδO).1 hz
        obtain ⟨a, ha, b, hb, hbδ, rfl⟩ := h.meets' (D := fun a => ∃ b, b ∈ D ∧ b ∈ colP δ ∧ b ∩ colS α = a) (by prove_def) fun a ha => by
          obtain ⟨b, hb, h1⟩ := hD a (colP_mono (hδO.1 α hα) _ ha)
          obtain ⟨h2, -, h3⟩ := le_colR.1 h1
          exact ⟨_, le_colR.2 ⟨inter_colS_mem h2 α, ha, fun z hz => mem_inter.2 ⟨h3 z hz, colP_subset ha hz⟩⟩, b, hb, h2, rfl⟩
        obtain ⟨α', h1, -, h', s', h3, h4, -, h5⟩ := hext hα h s hs hbδ ha h0 hy₀ hy₀'
        exact ⟨_, h5, e b, e.mem_iff.2 hb, by rw [psnd_opair]; exact (h3 _).2 ⟨b, h4, rfl⟩⟩
      obtain ⟨d, hd, rfl⟩ := e.mem_map.1 hx
      exact ⟨d, hd, z, hz, hxz⟩ }
  have hHm : ∀ q, q ∈ H ↔ ∃ z, z ∈ K ∧ e q ∈ psnd z := fun q => Iff.rfl
  let i := K.chkEmb.comp e
  let g : K.Ext := bigU K.gen psnd
  have hg : ∀ x, x ∈ g ↔ ∃ q, q ∈ H ∧ x = i q := fun x => by
    rw [show x ∈ g ↔ _ from mem_bigU]
    constructor
    · rintro ⟨w, hw, hx⟩
      obtain ⟨z, hz, rfl⟩ := K.mem_gen.1 hw
      change x ∈ psnd (K.chkEmb z) at hx
      rw [← K.chkEmb.map_psnd] at hx
      obtain ⟨u, hu, rfl⟩ := K.chkEmb.mem_map.1 hx
      obtain ⟨α, hα, h, s, rfl, hs⟩ := hKm hz
      rw [psnd_opair] at hu
      obtain ⟨q, hq, rfl⟩ := (hs u).1 hu
      exact ⟨q, ⟨_, hz, by rw [psnd_opair]; exact (hs _).2 ⟨q, hq, rfl⟩⟩, rfl⟩
    · rintro ⟨q, ⟨z, hz, hq⟩, rfl⟩
      exact ⟨K.chkEmb z, K.chk_mem_gen.2 hz, by rw [← K.chkEmb.map_psnd]; exact K.chkEmb.mem_iff.2 hq⟩
  let E : EndEmb H.Ext K.Ext := Generic.evEmb i (g := g) fun q => (hg _).trans ⟨fun ⟨q', h1, h2⟩ => i.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
  have hE : ∀ x, E (H.chkEmb x) = K.chkEmb (e x) := fun x => Generic.evEmb_chk i _ x
  -- bounds for sequences
  have hbound : ∀ {y : U}, (∀ n, n ∈ (omega : U) → ∃ v, app y n = e v) → ∃ β, ∀ n, n ∈ (omega : U) → ∃ v, v ∈ Vs β ∧ app y n = e v := fun {y} hy => by
    obtain ⟨β, hβ⟩ := hO _ (isOrd_rk (repl omega (app y)))
    have hβO : IsOrd β := e.isOrd_iff.1 (hβ ▸ isOrd_rk _)
    refine ⟨β, fun n hn => ?_⟩
    obtain ⟨v, hv⟩ := hy n hn
    have h1 := rk_mem (mem_repl_of_mem (F := app y) hn)
    rw [hv, hβ, ← e.map_rk, e.mem_iff] at h1
    exact ⟨v, (mem_Vs hβO).2 h1, hv⟩
  refine ⟨ℍ, K, H, E, ⟨z₀, hK, hpz⟩, fun q hq => ⟨z₀, hK, hsz _ ((hs₀ _).2 ⟨q, hq, rfl⟩)⟩, hE, fun y hy hy' => ?_, fun y hy hy' => ?_⟩
  · -- a sequence of `U` is in `V[H]`
    obtain ⟨β, hβ⟩ := hbound hy'
    let W : V := prod omega (Vs β)
    have hyW : ∀ x, x ∈ y → ∃ w, w ∈ W ∧ x = e w := fun x hx => by
      obtain ⟨n, hn, rfl⟩ := hy.mem_iff.1 hx
      obtain ⟨m, hm, rfl⟩ := e.exists_omega hn
      obtain ⟨v, hv, h1⟩ := hβ _ hn
      exact ⟨opair m v, opair_mem_prod.2 ⟨hm, hv⟩, by rw [h1, e.map_opair]⟩
    obtain ⟨z, hz, t, ht, h1⟩ := K.meets' (D := fun z => ∃ t, t ∈ e (power (prod W (colP δ))) ∧ ∀ x, x ∈ y ↔ ∃ p, p ∈ psnd z ∧ opair x p ∈ t) (by prove_def) fun z hz => by
      obtain ⟨α, hα, h, s, rfl, hs⟩ := (mem_HP hδO).1 hz
      obtain ⟨α', h1, -, h', s', h3, -, ⟨a, ha⟩, h5⟩ := hext hα h s hs (empty_mem_colP δ) (by rw [hinter]; exact hemp h) h0 hy hy'
      have h31 : ∀ q, e q ∈ s' ↔ q ∈ h' := fun q => (h3 _).trans ⟨fun ⟨q', h1, h2⟩ => e.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
      have hv : Generic.evEmb e h31 (h'.val a) = y := by rw [ha]; exact Generic.evEmb_val e h31 a
      obtain ⟨Q, hQ, hQ'⟩ := h'.exists_decides_mem (h'.val a)
      have hQd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
      let τ : V := sep (prod W (colP δ)) fun w => Q (psnd w) (pfst w)
      have hτ : ∀ w q, opair w q ∈ τ ↔ (w ∈ W ∧ q ∈ colP δ) ∧ Q q w := fun w q => by
        rw [show opair w q ∈ τ ↔ _ from mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
      have h6 : ∀ w, h'.chkEmb w ∈ h'.val a ↔ e w ∈ y := fun w => by
        rw [← (Generic.evEmb e h31).mem_iff, hv]
        exact Iff.of_eq (congrArg (· ∈ y) (Generic.evEmb_chk e h31 w))
      refine ⟨_, h5, e τ, e.mem_iff.2 (mem_power.2 fun w hw => ((mem_sep).1 hw).1), fun x => ?_⟩
      rw [psnd_opair]
      constructor
      · intro hx
        obtain ⟨w, hw, rfl⟩ := hyW x hx
        obtain ⟨q, hq, h7⟩ := (hQ' w).2 ((h6 w).2 hx)
        exact ⟨e q, (h31 q).2 hq, by rw [← e.map_opair, e.mem_iff]; exact (hτ w q).2 ⟨⟨hw, colP_mono (hδO.1 _ h1) _ (h'.mem_P hq)⟩, h7⟩⟩
      · rintro ⟨q', hq', h7⟩
        obtain ⟨w, q, h8, rfl, rfl⟩ := e.opair_mem.1 h7
        exact (h6 w).1 ((hQ' w).1 ⟨q, (h31 q).1 hq', ((hτ w q).1 h8).2⟩)
    obtain ⟨τ, -, rfl⟩ := e.mem_map.1 ht
    -- `y` is computed from the filter of `z`
    obtain ⟨α, hα, h, s, rfl, hs⟩ := hKm hz
    rw [psnd_opair] at h1
    have hhH : ∀ a, a ∈ h → a ∈ H := fun a ha => ⟨_, hz, by rw [psnd_opair]; exact (hs _).2 ⟨a, ha, rfl⟩⟩
    refine ⟨sep (dom (H.chkEmb τ)) (fun x => ∃ p, p ∈ H.gen ∧ p ∈ H.chkEmb (colP α) ∧ opair x p ∈ H.chkEmb τ), E.eq_of fun u => ?_⟩
    constructor
    · intro hu
      obtain ⟨x, hx, rfl⟩ := K.chkEmb.mem_map.1 hu
      obtain ⟨q', hq', h2⟩ := (h1 x).1 hx
      obtain ⟨w, q, h3, rfl, rfl⟩ := e.opair_mem.1 h2
      obtain ⟨q₁, hq₁, h4⟩ := (hs _).1 hq'
      obtain rfl := e.eq_iff.1 h4
      have h5 : opair (H.chkEmb w) (H.chkEmb q) ∈ H.chkEmb τ := by rw [← H.chkEmb.map_opair]; exact H.chkEmb.mem_iff.2 h3
      exact ⟨H.chkEmb w, (mem_sep).2 ⟨mem_dom.2 ⟨_, h5⟩, H.chkEmb q, H.chk_mem_gen.2 (hhH q hq₁), H.chkEmb.mem_iff.2 (h.mem_P hq₁), h5⟩, (hE w).symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨-, p', hp', h2, h3⟩ := (mem_sep).1 hx
      obtain ⟨w, q, h4, rfl, rfl⟩ := H.chkEmb.opair_mem.1 h3
      rw [hE, K.chkEmb.mem_iff]
      exact (h1 _).2 ⟨e q, (hs _).2 ⟨q, h.mem_of_subset H hhH (H.chkEmb.mem_iff.1 h2) (H.chk_mem_gen.1 hp'), rfl⟩, by rw [← e.map_opair]; exact e.mem_iff.2 h4⟩
  · -- a sequence of `V[H]` is in `U`
    obtain ⟨β, hβ⟩ := H.exists_eq_chk_of_isOrd (isOrd_rk (repl omega (app y)))
    have hβO : IsOrd β := H.chkEmb.isOrd_iff.1 (hβ ▸ isOrd_rk _)
    have hyβ : ∀ n, n ∈ (omega : H.Ext) → ∃ v, v ∈ Vs β ∧ app y n = H.chkEmb v := fun n hn => by
      obtain ⟨v, hv⟩ := hy' n hn
      have h1 := rk_mem (mem_repl_of_mem (F := app y) hn)
      rw [hv, ← hβ, ← H.chkEmb.map_rk, H.chkEmb.mem_iff] at h1
      exact ⟨v, (mem_Vs hβO).2 h1, hv⟩
    obtain ⟨Q, hQ, hQ1, hQ2⟩ := H.exists_decides y
    have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
      fun hf hg hh => (hQ.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
    obtain ⟨γ, hγ, hγQ⟩ := hδ.exists_closure_point (Q := fun q n => ∃ v, Q q n v) (by prove_def)
    have hγδ := hδO.1 γ hγ
    -- the conditions of `Col(ω, <γ)` decide the values
    have hdec : ∀ n, n ∈ (omega : V) → ∃ q, q ∈ H ∧ q ∈ colP γ ∧ ∃ v, Q q n v := fun n hn => by
      obtain ⟨q, hq, h1⟩ := H.meets' (D := fun q => q ∈ colP δ ∧ ((∃ v, Q (q ∩ colS γ) n v) ∨ ¬ ∃ r, r ∈ colP δ ∧ q ∩ colS γ ⊆ r ∧ ∃ v, Q r n v)) (by prove_def) fun q hq => by
        by_cases h1 : ∃ r, r ∈ colP δ ∧ q ∩ colS γ ⊆ r ∧ ∃ v, Q r n v
        · obtain ⟨r, hr, h2, h3⟩ := hγQ _ (inter_colS_mem hq γ) n hn h1
          have h4 := union_mem_colP (hδO.mem hγ) hγδ hr (Subset.refl _) hq h2
          refine ⟨r ∪ q, le_colR.2 ⟨h4, hq, fun z hz => mem_union.2 (.inr hz)⟩, h4, .inl ?_⟩
          rwa [show (r ∪ q) ∩ colS γ = r from SetModel.ext fun z => ⟨fun hz => (mem_union.1 (mem_inter.1 hz).1).elim (fun h => h) fun h5 => h2 z (mem_inter.2 ⟨h5, (mem_inter.1 hz).2⟩),
            fun hz => mem_inter.2 ⟨mem_union.2 (.inl hz), colP_subset hr hz⟩⟩]
        · exact ⟨q, (levyCol δ).isPoset.refl hq, hq, .inr h1⟩
      have hqγ := inter_colS_mem h1.1 γ
      have h2 : q ∩ colS γ ∈ H := H.up hq (le_colR.2 ⟨h1.1, colP_mono hγδ _ hqγ, fun z hz => (mem_inter.1 hz).1⟩)
      rcases h1.2 with h3 | h3
      · exact ⟨_, h2, hqγ, h3⟩
      · obtain ⟨v, -, h4⟩ := hyβ _ (H.chkEmb.mem_omega_iff.2 hn)
        obtain ⟨r, hr, h5⟩ := (hQ1 n v).2 h4
        obtain ⟨t, ht, h6, h7⟩ := H.dir hr h2
        exact (h3 ⟨t, H.mem_P ht, (le_colR.1 h7).2.2, v, hQ2 _ _ _ _ h5 h6⟩).elim
    -- a condition of `K` beyond `γ`
    obtain ⟨z, hz, h1⟩ := K.meets' (D := fun z => e γ ⊆ pfst z) (by prove_def) fun z hz => by
      obtain ⟨α, hα, h, s, rfl, hs⟩ := (mem_HP hδO).1 hz
      obtain ⟨α', h1, h2, h', s', h3, -, -, h5⟩ := hext hα h s hs (empty_mem_colP δ) (by rw [hinter]; exact hemp h) hγ hy₀ hy₀'
      exact ⟨_, h5, by rw [pfst_opair]; exact e.subset_iff.2 ((hδO.mem h1).1 γ h2)⟩
    obtain ⟨α, hα, h, s, rfl, hs⟩ := hKm hz
    rw [pfst_opair, e.subset_iff] at h1
    have hhH : ∀ a, a ∈ h → a ∈ H := fun a ha => ⟨_, hz, by rw [psnd_opair]; exact (hs _).2 ⟨a, ha, rfl⟩⟩
    let T : V := sep (prod (colP γ) (prod omega (Vs β))) fun w => Q (pfst w) (pfst (psnd w)) (psnd (psnd w))
    have hT : ∀ q n v, opair q (opair n v) ∈ T ↔ (q ∈ colP γ ∧ n ∈ (omega : V) ∧ v ∈ Vs β) ∧ Q q n v := fun q n v => by
      rw [show opair q (opair n v) ∈ T ↔ _ from mem_sep, opair_mem_prod, opair_mem_prod]; simp only [pfst_opair, psnd_opair]
    let y₁ : U := sep (e (prod omega (Vs β))) fun x => ∃ q, q ∈ s ∧ opair q x ∈ e T
    have hy₁ : ∀ n v, e (opair n v) ∈ y₁ ↔ (n ∈ (omega : V) ∧ v ∈ Vs β) ∧ ∃ q, q ∈ h ∧ q ∈ colP γ ∧ Q q n v := fun n v => by
      rw [show e (opair n v) ∈ y₁ ↔ _ from mem_sep, e.mem_iff, opair_mem_prod]
      refine and_congr_right fun h2 => ⟨?_, ?_⟩
      · rintro ⟨x, hx, h3⟩
        obtain ⟨q, hq, rfl⟩ := (hs x).1 hx
        rw [← e.map_opair, e.mem_iff] at h3
        exact ⟨q, hq, ((hT _ _ _).1 h3).1.1, ((hT _ _ _).1 h3).2⟩
      · rintro ⟨q, hq, h3, h4⟩
        exact ⟨e q, (hs _).2 ⟨q, hq, rfl⟩, by rw [← e.map_opair, e.mem_iff]; exact (hT _ _ _).2 ⟨⟨h3, h2⟩, h4⟩⟩
    refine ⟨y₁, E.eq_of fun u => ⟨fun hu => ?_, ?_⟩⟩
    · obtain ⟨x, hx, rfl⟩ := K.chkEmb.mem_map.1 hu
      obtain ⟨w, hw, rfl⟩ := e.mem_map.1 (show x ∈ e (prod omega (Vs β)) from ((mem_sep).1 hx).1)
      obtain ⟨n, v, hn, hv, rfl⟩ := mem_prod.1 hw
      obtain ⟨-, q, hq, -, h3⟩ := (hy₁ n v).1 hx
      refine ⟨H.chkEmb (opair n v), ?_, (hE _).symm⟩
      rw [hy.mem_iff, H.chkEmb.map_opair]
      exact ⟨_, H.chkEmb.mem_omega_iff.2 hn, by rw [(hQ1 n v).1 ⟨q, hhH q hq, h3⟩]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n', hn', rfl⟩ := hy.mem_iff.1 hx
      obtain ⟨n, hn, rfl⟩ := H.chkEmb.exists_omega hn'
      obtain ⟨v, hv, h2⟩ := hyβ _ hn'
      obtain ⟨q, hq, hqγ, v', h3⟩ := hdec n hn
      obtain rfl : v' = v := H.chkEmb.eq_iff.1 (((hQ1 n v').1 ⟨q, hq, h3⟩).symm.trans h2)
      rw [h2, ← H.chkEmb.map_opair, hE, K.chkEmb.mem_iff]
      exact (hy₁ n v').2 ⟨⟨hn, hv⟩, q, h.mem_of_subset H hhH (colP_mono h1 _ hqγ) hq, hqγ, h3⟩

/-- **Matching with a Levy collapse**, with a given condition in `H`. -/
theorem Caught.exists_symmetric [Countable V] [Countable U] (hc : e.Caught δ) (hδ : IsInacc δ) (hω₁ : IsOmega1 (e δ)) (hO : ∀ a : U, IsOrd a → ∃ b, a = e b)
    (hp : p ∈ colP δ) : ∃ (ℍ : ForcingNotion U) (K : Generic ℍ) (H : Generic (levyCol δ)) (E : EndEmb H.Ext K.Ext), p ∈ H ∧
      (∀ x, E (H.chkEmb x) = K.chkEmb (e x)) ∧
      (∀ y : U, IsFn y omega → (∀ n, n ∈ (omega : U) → ∃ v, app y n = e v) → ∃ y', E y' = K.chkEmb y) ∧
      ∀ y : H.Ext, IsFn y omega → (∀ n, n ∈ (omega : H.Ext) → ∃ v, app y n = H.chkEmb v) → ∃ y', E y = K.chkEmb y' := by
  obtain ⟨h, hh⟩ := exists_generic (levyCol (∅ : V)) (empty_mem_colP ∅)
  have h1 : ∀ q, q ∈ colP (∅ : V) → q = ∅ := fun _ hq => eq_empty_of_mem_colP hq
  have h0 : ∅ ∈ δ := by
    obtain ⟨α, hα⟩ := hδ.1.1.2.1
    exact (isOrd_empty.mem_or_subset hδ.1.1.1).resolve_right fun h => notMem_empty α (h α hα)
  obtain ⟨ℍ, K, H, E, h2, -, h3⟩ := hc.exists_symmetric_of hδ hω₁ hO h0 h (s₀ := e (colP ∅)) (fun x => by
    rw [e.mem_map]
    exact ⟨fun ⟨q, hq, h2⟩ => ⟨q, h1 q hq ▸ hh, h2⟩, fun ⟨q, hq, h2⟩ => ⟨q, h.mem_P hq, h2⟩⟩) hp (by rw [h1 _ (inter_colS_mem hp ∅)]; exact hh)
  exact ⟨ℍ, K, H, E, h2, h3⟩

end EndEmb

end SetModel
