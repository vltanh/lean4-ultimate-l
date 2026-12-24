module

public import UltimateL.Basic.Forcing.Iteration
public import UltimateL.Basic.Forcing.SetExtension

/-!
# Quotients of forcing notions

* `GenIn P R 𝒟 s`: the set `s` is a filter on the partial order `P` that meets the dense sets in `𝒟`. For an end embedding `e : V → U` and a forcing notion `ℚ` of `V`, the sets `s ∈ U` with
  `GenIn (e ℚ.P) (e ℚ.R) (e (power ℚ.P)) s` are the `V`-generic filters on `ℚ` that belong to `U` (`EndEmb.genIn_iff`).
* `Generic.exists_quotient`: if `G` is a `V`-generic filter on `ℙ` and `h ∈ V[G]` is a `V`-generic filter on `ℚ`, then `G` is generic over `V[h]` for a forcing notion of
  `V[h]` that is a subset of `ℙ`. Its elements are the conditions `p` that have a reduction in `h`. A condition `q` of `ℚ` is a reduction of `p` when for every `q' ≤ q` some
  condition below `p` forces `q'` to be in the filter. This is the condition of Remark 4.1 of P. B. Larson, *Six lectures on the stationary tower*, for partial orders.
-/

@[expose] public section

namespace SetModel

universe u v

section GenIn

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- `s` is a filter on the partial order `P` with the relation `R`, and it meets every dense set that belongs to `𝒟`. -/
def GenIn (P R 𝒟 s : V) : Prop := (∀ p, p ∈ s → p ∈ P) ∧ (∀ p, p ∈ s → ∀ q, Le P R p q → q ∈ s) ∧
  (∀ p, p ∈ s → ∀ q, q ∈ s → ∃ r, r ∈ s ∧ Le P R r p ∧ Le P R r q) ∧
    ∀ D, D ∈ 𝒟 → (∀ p, p ∈ P → ∃ d, d ∈ D ∧ Le P R d p) → ∃ d, d ∈ D ∧ d ∈ s

@[defn] protected theorem DP.genIn {n : ℕ} {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => GenIn (f c) (g c) (h c) (k c) := by unfold GenIn; prove_def

theorem UP.genIn : UP.{u} fun _ (c : Fin 4 → _) => GenIn (c 0) (c 1) (c 2) (c 3) := by unfold GenIn; prove_up

/-- The generic filters of `V` that belong to `U`. -/
theorem EndEmb.genIn_iff {U : Type v} [L.Structure U] [IsZFC U] (e : EndEmb V U) {ℚ : ForcingNotion V} {s : U} :
    GenIn (e ℚ.P) (e ℚ.R) (e (power ℚ.P)) s ↔ ∃ k : Generic ℚ, ∀ x, x ∈ s ↔ ∃ q, q ∈ k ∧ x = e q := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨{q | e q ∈ s}, fun h => e.mem_iff.1 (h1 _ h), fun h h' => h2 _ h _ (e.le_iff.2 h'), fun {p q} hp hq => ?_, fun D hD => ?_⟩, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨r, hr, h5, h6⟩ := h3 _ hp _ hq
      obtain ⟨r, -, rfl⟩ := e.mem_map.1 (h1 _ hr)
      exact ⟨r, hr, e.le_iff.1 h5, e.le_iff.1 h6⟩
    · obtain ⟨d, hd, h5⟩ := h4 (e (sep ℚ.P fun d => d ∈ D)) (e.mem_iff.2 (mem_power.2 fun z hz => ((mem_sep).1 hz).1)) fun p hp => by
        obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
        obtain ⟨d, hd, h5⟩ := hD p hp'
        exact ⟨e d, e.mem_iff.2 ((mem_sep).2 ⟨h5.1, hd⟩), e.le_iff.2 h5⟩
      obtain ⟨d, hd', rfl⟩ := e.mem_map.1 hd
      exact ⟨d, ((mem_sep).1 hd').2, h5⟩
    · obtain ⟨q, -, rfl⟩ := e.mem_map.1 (h1 x hx)
      exact ⟨q, hx, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact hq
  · rintro ⟨k, hk⟩
    refine ⟨fun p hp => ?_, fun p hp q hq => ?_, fun p hp q hq => ?_, fun D hD hd => ?_⟩
    · obtain ⟨p, hp', rfl⟩ := (hk p).1 hp; exact e.mem_iff.2 (k.mem_P hp')
    · obtain ⟨p, hp', rfl⟩ := (hk p).1 hp
      obtain ⟨q, -, rfl⟩ := e.mem_map.1 hq.2.1
      exact (hk _).2 ⟨q, k.up hp' (e.le_iff.1 hq), rfl⟩
    · obtain ⟨p, hp', rfl⟩ := (hk p).1 hp
      obtain ⟨q, hq', rfl⟩ := (hk q).1 hq
      obtain ⟨r, hr, h5, h6⟩ := k.dir hp' hq'
      exact ⟨e r, (hk _).2 ⟨r, hr, rfl⟩, e.le_iff.2 h5, e.le_iff.2 h6⟩
    · obtain ⟨D, -, rfl⟩ := e.mem_map.1 hD
      obtain ⟨d, h5, h6⟩ := k.meets D fun p hp => by
        obtain ⟨d, h5, h6⟩ := hd (e p) (e.mem_iff.2 hp)
        obtain ⟨d, h5', rfl⟩ := e.mem_map.1 h5
        exact ⟨d, h5', e.le_iff.1 h6⟩
      exact ⟨e d, e.mem_iff.2 h5, (hk _).2 ⟨d, h6, rfl⟩⟩

end GenIn

variable {V : Type u} [L.Structure V] [IsZFC V]

namespace QuotientForcing

variable (ℙ ℚ : ForcingNotion V) (σ : V)

/-- `p` forces `q` to be in the filter with the name `σ`. -/
def In (p q : V) : Prop := p ∈ ℙ.P ∧ ∀ G : Generic ℙ, p ∈ G → G.val (chk q) ∈ G.val σ

/-- `q` is a reduction of `p`: every `q' ≤ q` is forced to be in the filter by some `p' ≤ p`. -/
def Red (p q : V) : Prop := q ∈ ℚ.P ∧ ∀ q', Le ℚ.P ℚ.R q' q → ∃ p', Le ℙ.P ℙ.R p' p ∧ In ℙ σ p' q'

variable {ℙ ℚ σ}

theorem In.mono {p p' q : V} (h : In ℙ σ p q) (hp : Le ℙ.P ℙ.R p' p) : In ℙ σ p' q := ⟨hp.1, fun G hG => h.2 G (G.up hG hp)⟩

variable [Countable V]

theorem dP_in : DP fun c : Fin 3 → V => In ℙ (c 2) (c 0) (c 1) := by
  have hU : UP.{u} fun _ (c : Fin 2 → _) => c 0 ∈ c 1 := by prove_up
  have h1 : DP fun c : Fin 3 → V => c 0 ∈ ℙ.P ∧ ∀ H : Generic ℙ, c 0 ∈ H → H.val (c 1) ∈ H.val (c 2) := UP.forced ℙ hU
  exact DP.comp₃ (P := fun a b c => a ∈ ℙ.P ∧ ∀ H : Generic ℙ, a ∈ H → H.val b ∈ H.val c) h1 (.var 0) (DT.chk (.var 1)) (.var 2)

@[defn] protected theorem DP.in_ {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => In ℙ (h c) (f c) (g c) :=
  DP.comp₃ (P := fun a b c => In ℙ c a b) dP_in hf hg hh

@[defn] protected theorem DP.red {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => Red ℙ ℚ σ (f c) (g c) := by
  unfold Red; prove_def

/-- If `q` is in the filter named by `σ`, some condition of `G` forces it. -/
theorem exists_in (G : Generic ℙ) {q : V} (h : G.val (chk q) ∈ G.val σ) : ∃ p, p ∈ G ∧ In ℙ σ p q := by
  have hU : UP.{u} fun _ (c : Fin 2 → _) => c 0 ∈ c 1 := by prove_up
  obtain ⟨p, hp, h1⟩ := hU.exists_forced G ![chk q, σ] h
  exact ⟨p, hp, G.mem_P hp, h1⟩

/-- Every condition of `G` has a reduction in the filter `h`. -/
theorem exists_red {G : Generic ℙ} {h : Generic ℚ} (hh : ∀ q, G.val (chk q) ∈ G.val σ ↔ q ∈ h) {p : V} (hp : p ∈ G) : ∃ q, q ∈ h ∧ Red ℙ ℚ σ p q := by
  obtain ⟨q, hq, h1⟩ := h.meets' (D := fun q => Red ℙ ℚ σ p q ∨ ∀ p', Le ℙ.P ℙ.R p' p → ¬ In ℙ σ p' q) (by prove_def) fun q hq => by
    by_cases h2 : Red ℙ ℚ σ p q
    · exact ⟨q, ℚ.isPoset.refl hq, .inl h2⟩
    · by_contra hcon
      refine h2 ⟨hq, fun q' hq' => ?_⟩
      by_contra h3
      exact hcon ⟨q', hq', .inr fun p' hp' h4 => h3 ⟨p', hp', h4⟩⟩
  refine h1.elim (fun h1 => ⟨q, hq, h1⟩) fun h1 => ?_
  obtain ⟨r, hr, h2⟩ := exists_in G ((hh q).2 hq)
  obtain ⟨s, -, h3, h4⟩ := G.dir hr hp
  exact (h1 s h4 (h2.mono h3)).elim

/-- Genericity of `G` over `V[h]`: a class that is dense in the quotient contains an element of `G`. -/
theorem meets {G : Generic ℙ} {h : Generic ℚ} (hh : ∀ x, x ∈ G.val σ ↔ ∃ q, q ∈ h ∧ x = G.chkEmb q) {D : V → V → Prop}
    (hD : DP fun c : Fin 2 → V => D (c 0) (c 1)) {q₀ : V} (hq₀ : q₀ ∈ h)
    (hd : ∀ k : Generic ℚ, q₀ ∈ k → ∀ p, (∃ q, q ∈ k ∧ Red ℙ ℚ σ p q) → ∃ p', Le ℙ.P ℙ.R p' p ∧ ∃ q, q ∈ k ∧ Red ℙ ℚ σ p' q ∧ D q p') :
    ∃ p q, p ∈ G ∧ q ∈ h ∧ D q p := by
  have hD' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => D (f c) (g c) := fun hf hg => DP.comp₂ hD hf hg
  -- a condition that forces `σ` to be a generic filter that contains `q₀`
  have hU : UP.{u} fun _ (c : Fin 5 → _) => GenIn (c 0) (c 1) (c 2) (c 3) ∧ c 4 ∈ c 3 := by unfold GenIn; prove_up
  obtain ⟨p₀, hp₀, h0⟩ := hU.exists_forced G ![chk ℚ.P, chk ℚ.R, chk (power ℚ.P), σ, chk q₀]
    ⟨G.chkEmb.genIn_iff.2 ⟨h, hh⟩, (hh _).2 ⟨q₀, hq₀, rfl⟩⟩
  obtain ⟨p, hp, -, q, h1, p₁, h2, h3⟩ := G.meets_below (D := fun p => ∃ q, In ℙ σ p q ∧ ∃ p₁, Le ℙ.P ℙ.R p p₁ ∧ D q p₁) (by prove_def) hp₀ fun p hp => by
    obtain ⟨H, hH⟩ := exists_generic ℙ hp.1
    obtain ⟨h1, h2⟩ := h0 H (H.up hH hp)
    obtain ⟨k, hk⟩ := H.chkEmb.genIn_iff.1 h1
    have hk' : ∀ q, H.val (chk q) ∈ H.val σ ↔ q ∈ k := fun q => (hk _).trans ⟨fun ⟨q', h3, h4⟩ => H.chkEmb.eq_iff.1 h4 ▸ h3, fun h3 => ⟨q, h3, rfl⟩⟩
    obtain ⟨p₁, h3, q, hq, h4, h5⟩ := hd k ((hk' _).1 h2) p (exists_red hk' hH)
    obtain ⟨p₂, h6, h7⟩ := h4.2 q (ℚ.isPoset.refl h4.1)
    exact ⟨p₂, ℙ.isPoset.trans h6 h3, q, h7, p₁, h6, h5⟩
  obtain ⟨q', hq', h4⟩ := (hh _).1 (h1.2 G hp)
  exact ⟨p₁, q, G.up hp h2, G.chkEmb.eq_iff.1 h4 ▸ hq', h3⟩

end QuotientForcing

open QuotientForcing in
/-- **The quotient.** If `h ∈ V[G]` is a `V`-generic filter, then `G` is generic over `V[h]` for a subset of `ℙ` in `V[h]`. -/
theorem Generic.exists_quotient [Countable V] {ℙ ℚ : ForcingNotion V} (G : Generic ℙ) (h : Generic ℚ) {s : G.Ext} (hs : ∀ x, x ∈ s ↔ ∃ q, q ∈ h ∧ x = G.chkEmb q) :
    ∃ 𝕋 : ForcingNotion h.Ext, 𝕋.P ⊆ h.chkEmb ℙ.P ∧ ∃ G' : Generic 𝕋, ∀ x, x ∈ G' ↔ ∃ p, p ∈ G ∧ x = h.chkEmb p := by
  obtain ⟨σ, rfl⟩ := G.val_surjective s
  have hs' : ∀ q, G.val (chk q) ∈ G.val σ ↔ q ∈ h := fun q => (hs _).trans ⟨fun ⟨q', h3, h4⟩ => G.chkEmb.eq_iff.1 h4 ▸ h3, fun h3 => ⟨q, h3, rfl⟩⟩
  let B : V := sep (prod ℙ.P ℚ.P) fun z => Red ℙ ℚ σ (pfst z) (psnd z)
  have hB : ∀ p q, opair p q ∈ B ↔ p ∈ ℙ.P ∧ Red ℙ ℚ σ p q := fun p q => by
    rw [mem_sep, opair_mem_prod]; simp only [pfst_opair, psnd_opair]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2⟩⟩
  have hT : ∀ (k : Generic ℚ) (x : k.Ext), (x ∈ k.chkEmb ℙ.P ∧ ∃ q, q ∈ k.gen ∧ opair x q ∈ k.chkEmb B) ↔ ∃ p, x = k.chkEmb p ∧ p ∈ ℙ.P ∧ ∃ q, q ∈ k ∧ Red ℙ ℚ σ p q := by
    intro k x
    constructor
    · rintro ⟨h1, q, h2, h3⟩
      obtain ⟨p, hp, rfl⟩ := k.chkEmb.mem_map.1 h1
      obtain ⟨q, hq, rfl⟩ := k.mem_gen.1 h2
      change opair (k.chkEmb p) (k.chkEmb q) ∈ _ at h3
      rw [← k.chkEmb.map_opair, k.chkEmb.mem_iff] at h3
      exact ⟨p, rfl, hp, q, hq, ((hB p q).1 h3).2⟩
    · rintro ⟨p, rfl, hp, q, hq, h3⟩
      refine ⟨k.chkEmb.mem_iff.2 hp, k.chkEmb q, k.chk_mem_gen.2 hq, ?_⟩
      rw [← k.chkEmb.map_opair, k.chkEmb.mem_iff]
      exact (hB p q).2 ⟨hp, h3⟩
  let T : h.Ext := sep (h.chkEmb ℙ.P) fun x => ∃ q, q ∈ h.gen ∧ opair x q ∈ h.chkEmb B
  have hTm : ∀ x, x ∈ T ↔ ∃ p, x = h.chkEmb p ∧ p ∈ ℙ.P ∧ ∃ q, q ∈ h ∧ Red ℙ ℚ σ p q := fun x => (mem_sep).trans (hT h x)
  have hTP : ∀ x, x ∈ T → x ∈ h.chkEmb ℙ.P := fun x hx => by
    obtain ⟨p, rfl, hp, -⟩ := (hTm x).1 hx; exact h.chkEmb.mem_iff.2 hp
  have hle : ∀ x y, Le T (h.chkEmb ℙ.R) x y ↔ x ∈ T ∧ y ∈ T ∧ Le (h.chkEmb ℙ.P) (h.chkEmb ℙ.R) x y := fun x y =>
    ⟨fun h1 => ⟨h1.1, h1.2.1, hTP x h1.1, hTP y h1.2.1, h1.2.2⟩, fun h1 => ⟨h1.1, h1.2.1, h1.2.2.2.2⟩⟩
  have hGT : ∀ p, p ∈ G → h.chkEmb p ∈ T := fun p hp => (hTm _).2 ⟨p, rfl, G.mem_P hp, exists_red hs' hp⟩
  have hpo : IsPoset T (h.chkEmb ℙ.R) := by
    have h1 := h.chkEmb.isPoset_iff.2 ℙ.isPoset
    obtain ⟨p, hp⟩ := G.exists_mem
    exact ⟨⟨_, hGT p hp⟩, fun x hx => (hle x x).2 ⟨hx, hx, h1.refl (hTP x hx)⟩, fun x y z h2 h3 =>
      (hle x z).2 ⟨h2.1, h3.2.1, h1.trans ((hle _ _).1 h2).2.2 ((hle _ _).1 h3).2.2⟩⟩
  refine ⟨⟨T, h.chkEmb ℙ.R, hpo⟩, hTP, ⟨{x | ∃ p, p ∈ G ∧ x = h.chkEmb p}, ?_, ?_, ?_, fun D hD => ?_⟩, fun x => Iff.rfl⟩
  · rintro x ⟨p, hp, rfl⟩; exact hGT p hp
  · rintro x y ⟨p, hp, rfl⟩ hy
    obtain ⟨p', rfl, -⟩ := (hTm y).1 hy.2.1
    exact ⟨p', G.up hp (h.chkEmb.le_iff.1 ((hle _ _).1 hy).2.2), rfl⟩
  · rintro x y ⟨p, hp, rfl⟩ ⟨p', hp', rfl⟩
    obtain ⟨r, hr, h1, h2⟩ := G.dir hp hp'
    exact ⟨_, ⟨r, hr, rfl⟩, (hle _ _).2 ⟨hGT r hr, hGT p hp, h.chkEmb.le_iff.2 h1⟩, (hle _ _).2 ⟨hGT r hr, hGT p' hp', h.chkEmb.le_iff.2 h2⟩⟩
  · obtain ⟨d, rfl⟩ := h.val_surjective D
    have hU : UP.{u} fun _ (c : Fin 5 → _) => ∀ x, x ∈ c 0 → (∃ q, q ∈ c 1 ∧ opair x q ∈ c 2) →
        ∃ y, y ∈ c 3 ∧ Le (c 0) (c 4) y x ∧ ∃ q, q ∈ c 1 ∧ opair y q ∈ c 2 := by prove_up
    obtain ⟨q₀, hq₀, h0⟩ := hU.exists_forced h ![chk ℙ.P, genN ℚ.P, chk B, d, chk ℙ.R] fun x hx hx' => by
      obtain ⟨y, hy, h1⟩ := hD x ((hTm x).2 ((hT h x).1 ⟨hx, hx'⟩))
      exact ⟨y, hy, ((hle _ _).1 h1).2.2, ((hT h y).2 ((hTm y).1 h1.1)).2⟩
    obtain ⟨p, q, hp, hq, h1⟩ := SetModel.QuotientForcing.meets hs (D := fun q p => In ℚ d q p) (by prove_def) hq₀ fun k hk p hp => by
      have hpP : p ∈ ℙ.P := by
        obtain ⟨q, -, h1⟩ := hp
        obtain ⟨p', h2, -⟩ := h1.2 q (ℚ.isPoset.refl h1.1)
        exact h2.2.1
      obtain ⟨h1, h2⟩ := (hT k (k.chkEmb p)).2 ⟨p, rfl, hpP, hp⟩
      obtain ⟨y, hy, h3, h4⟩ := h0 k hk (k.chkEmb p) h1 h2
      obtain ⟨p', rfl, hp', q, hq, h5⟩ := (hT k y).1 ⟨h3.1, h4⟩
      obtain ⟨r, hr, h6⟩ := exists_in k hy
      obtain ⟨t, ht, h7, h8⟩ := k.dir hq hr
      refine ⟨p', k.chkEmb.le_iff.1 h3, t, ht, ⟨h7.1, fun q' hq' => h5.2 q' (ℚ.isPoset.trans hq' h7)⟩, h6.mono h8⟩
    exact ⟨_, h1.2 h hq, p, hp, rfl⟩

end SetModel
