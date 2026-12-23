module

public import UltimateL.Basic.Forcing.Descent
public import UltimateL.Basic.Forcing.Iteration
public import UltimateL.Basic.SetTheory.Lift
public import UltimateL.Basic.SetTheory.Satisfaction

/-!
# Absorbing a small forcing notion in a Levy collapse

Let `h` be `V`-generic for `Col(ω, <α)`, let `k` be `V[h]`-generic for a forcing notion `𝕋` of `V[h]` with at most `γ` conditions, where
`α ⊆ γ ∈ δ`, and let `U` be a model of ZFC that contains `h` and `k`, and in which the dense sets of `V` for `Col(ω, <δ)` are countably many.
Then `U` contains a `V`-generic filter `h'` for `Col(ω, <δ)` with `h ⊆ h'` and `V[h][k] ⊆ V[h']` (`Generic.exists_absorb`). The filter `h'`
contains any given condition `q` that agrees with `h` below `α` and has no value at the coordinate `γ`.

The filter is the union of a decreasing sequence of conditions `p` with `p ↾ α ∈ h` and `D p ∈ k`, where `D` is the descent of `𝕋`
along the coordinate `γ`. Thus `k` is the set of the conditions of `𝕋` that lie above some `D p` with `p ∈ h'`.
-/

@[expose] public section

namespace SetModel

universe u v

section Conditions

variable {V : Type u} [L.Structure V] [IsZFC V] {α δ a b p : V}

/-- The set of all triples `((β, n), v)` with `β`, `v ∈ α`. The restriction of a condition `p` to the coordinates below `α` is `p ∩ colS α`. -/
noncomputable def colS (α : V) : V := prod (prod α omega) α

@[defn] protected theorem DT.colS {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => colS (f c) := by unfold SetModel.colS; prove_def

theorem colP_subset {x : V} (hp : p ∈ colP δ) (hx : x ∈ p) : x ∈ colS δ := fins_subset (mem_colP.1 hp).1 x hx

theorem colP_mono (h : α ⊆ δ) : colP α ⊆ colP δ := fun p hp => by
  obtain ⟨h1, h2, h3⟩ := mem_colP.1 hp
  refine mem_colP.2 ⟨mem_fins_of_subset h1 fun x hx => ?_, h2, h3⟩
  obtain ⟨z, v, hz, hv, rfl⟩ := mem_prod.1 (fins_subset h1 x hx)
  obtain ⟨β, n, hβ, hn, rfl⟩ := mem_prod.1 hz
  exact opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨h β hβ, hn⟩, h v hv⟩

theorem inter_colS_mem (hp : p ∈ colP δ) (α : V) : p ∩ colS α ∈ colP α := by
  obtain ⟨h1, h2, h3⟩ := mem_colP.1 hp
  exact mem_colP.2 ⟨mem_fins_of_subset (fins_of_subset h1 fun x hx => (mem_inter.1 hx).1) fun x hx => (mem_inter.1 hx).2,
    fun z β β' h h' => h2 z β β' (mem_inter.1 h).1 (mem_inter.1 h').1, fun β n v h => h3 β n v (mem_inter.1 h).1⟩

theorem union_mem_colP (hα : IsOrd α) (hαδ : α ⊆ δ) (hb : b ∈ colP α) (hab : a ⊆ b) (hp : p ∈ colP δ) (hpb : p ∩ colS α ⊆ b) : a ∪ p ∈ colP δ := by
  obtain ⟨h1, h2, h3⟩ := mem_colP.1 (colP_mono hαδ _ hb)
  obtain ⟨h4, h5, h6⟩ := mem_colP.1 hp
  have key : ∀ z β β', opair z β ∈ a → opair z β' ∈ p → β = β' := fun z β β' h h' => by
    obtain ⟨hz, -⟩ := opair_mem_prod.1 (colP_subset hb (hab _ h))
    obtain ⟨ξ, n, hξ, hn, rfl⟩ := mem_prod.1 hz
    exact h2 _ β β' (hab _ h) (hpb _ (mem_inter.2 ⟨h', opair_mem_prod.2 ⟨hz, hα.trans (h6 ξ n β' h') hξ⟩⟩))
  refine mem_colP.2 ⟨union_mem_fins (fins_of_subset h1 hab) h4, fun z β β' h h' => ?_, fun β n v h => ?_⟩
  · rcases mem_union.1 h with h | h <;> rcases mem_union.1 h' with h' | h'
    · exact h2 z β β' (hab _ h) (hab _ h')
    · exact key z β β' h h'
    · exact (key z β' β h' h).symm
    · exact h5 z β β' h h'
  · rcases mem_union.1 h with h | h
    · exact h3 β n v (hab _ h)
    · exact h6 β n v h

variable {U : Type v} [L.Structure U] [IsZFC U] (e : EndEmb V U)

@[simp] theorem EndEmb.map_colS (α : V) : e (colS α) = colS (e α) := by simp [colS]

@[simp] theorem EndEmb.map_colP (δ : V) : e (colP δ) = colP (e δ) := e.eq_of fun u => by
  constructor
  · intro hu
    obtain ⟨h1, h2, h3⟩ := mem_colP.1 hu
    rw [← e.map_omega, ← e.map_prod, ← e.map_prod, ← e.map_fins] at h1
    obtain ⟨p, hp, rfl⟩ := e.mem_map.1 h1
    refine ⟨p, mem_colP.2 ⟨hp, fun z β β' h h' => ?_, fun β n v h => ?_⟩, rfl⟩
    · exact e.eq_iff.1 (h2 (e z) (e β) (e β') (by rw [← e.map_opair]; exact e.mem_iff.2 h) (by rw [← e.map_opair]; exact e.mem_iff.2 h'))
    · exact e.mem_iff.1 (h3 (e β) (e n) (e v) (by rw [← e.map_opair, ← e.map_opair]; exact e.mem_iff.2 h))
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3⟩ := mem_colP.1 hp
    refine mem_colP.2 ⟨by rw [← e.map_omega, ← e.map_prod, ← e.map_prod, ← e.map_fins]; exact e.mem_iff.2 h1, fun z β β' h h' => ?_, fun β n v h => ?_⟩
    · obtain ⟨z, β, h5, rfl, rfl⟩ := e.opair_mem.1 h
      obtain ⟨z', β', h6, h4, rfl⟩ := e.opair_mem.1 h'
      rw [h2 z β β' h5 (e.eq_iff.1 h4 ▸ h6)]
    · obtain ⟨z, v, h5, h4, rfl⟩ := e.opair_mem.1 h
      obtain ⟨β, n, rfl, rfl, rfl⟩ := e.opair_eq h4.symm
      exact e.mem_iff.2 (h3 β n v h5)

end Conditions

namespace Generic

variable {V : Type u} [L.Structure V] [IsZFC V] {α γ δ : V}

/-- The density argument for `exists_absorb`. -/
theorem exists_absorb_step (hα : IsOrd α) (hαδ : α ⊆ δ) (hγα : γ ∉ α) (h : Generic (levyCol α)) {𝕋 : ForcingNotion h.Ext} (k : Generic 𝕋) {D : h.Ext}
    (hD : ∀ p q, p ∈ colP (h.chkEmb δ) → q ∈ colP (h.chkEmb δ) → p ⊆ q → Le 𝕋.P 𝕋.R (app D q) (app D p))
    (hD' : ∀ p, p ∈ colP (h.chkEmb δ) → ∀ s, Le 𝕋.P 𝕋.R s (app D p) → ∃ n v, p ∪ upair (opair (opair (h.chkEmb γ) n) v) (opair (opair (h.chkEmb γ) n) v) ∈ colP (h.chkEmb δ) ∧
      Le 𝕋.P 𝕋.R (app D (p ∪ upair (opair (opair (h.chkEmb γ) n) v) (opair (opair (h.chkEmb γ) n) v))) s)
    {p : V} (hp : p ∈ colP δ) (hph : p ∩ colS α ∈ h) (hpk : app D (h.chkEmb p) ∈ k) {Q : V} (hQ : ∀ a, a ∈ colP δ → ∃ b, b ∈ Q ∧ b ∈ colP δ ∧ a ⊆ b) {r : h.Ext} (hr : r ∈ k) :
    ∃ p', p' ∈ Q ∧ p' ∈ colP δ ∧ p ⊆ p' ∧ p' ∩ colS α ∈ h ∧ app D (h.chkEmb p') ∈ k ∧ Le 𝕋.P 𝕋.R (app D (h.chkEmb p')) r := by
  let i := h.chkEmb
  have hi : ∀ {q : V}, q ∈ colP δ → i q ∈ colP (i δ) := fun {q} hq => by rw [← i.map_colP]; exact i.mem_iff.2 hq
  obtain ⟨r', hr', h1, h2⟩ := k.dir hpk hr
  obtain ⟨s, hs, -, p', hp'Q, hp'δ, hpp', hp'h, h3, h4⟩ := k.meets_below (D := fun s => ∃ p', p' ∈ i Q ∧ p' ∈ i (colP δ) ∧ i p ⊆ p' ∧ p' ∩ i (colS α) ∈ h.gen ∧
      Le 𝕋.P 𝕋.R s (app D p') ∧ Le 𝕋.P 𝕋.R (app D p') r') (by prove_def) hr' fun s hs => by
    obtain ⟨n, v, h3, h4⟩ := hD' (i p) (hi hp) s (𝕋.isPoset.trans hs h1)
    obtain ⟨p₁, hp₁, h5⟩ := i.mem_map.1 (by rw [i.map_colP]; exact h3)
    rw [h5] at h4
    have h6 : p ⊆ p₁ := i.subset_iff.1 (by rw [← h5]; exact fun z hz => mem_union.2 (.inl hz))
    have h7 : p₁ ∩ colS α = p ∩ colS α := i.eq_iff.1 (by
      rw [i.map_inter, i.map_inter, ← h5]
      refine SetModel.ext fun z => ?_
      rw [mem_inter, mem_inter, mem_union]
      refine ⟨fun hz => ⟨hz.1.resolve_right fun hz' => ?_, hz.2⟩, fun hz => ⟨.inl hz.1, hz.2⟩⟩
      obtain rfl := (mem_upair.1 hz').elim id id
      have h8 := hz.2
      rw [i.map_colS] at h8
      exact hγα (i.mem_iff.1 (opair_mem_prod.1 (opair_mem_prod.1 h8).1).1))
    obtain ⟨a, ha, -, p₂, h8, h9, h10, rfl⟩ := h.meets_below (D := fun a => ∃ p₂, p₂ ∈ Q ∧ p₂ ∈ colP δ ∧ p₁ ⊆ p₂ ∧ p₂ ∩ colS α = a) (by prove_def) (h7 ▸ hph) fun a ha => by
      obtain ⟨ha1, -, ha2⟩ := le_colR.1 ha
      obtain ⟨b, hb, hb', hab⟩ := hQ _ (union_mem_colP hα hαδ ha1 (Subset.refl _) hp₁ ha2)
      exact ⟨_, le_colR.2 ⟨inter_colS_mem hb' α, ha1, fun z hz => mem_inter.2 ⟨hab z (mem_union.2 (.inl hz)), colP_subset ha1 hz⟩⟩, b, hb, hb',
        fun z hz => hab z (mem_union.2 (.inr hz)), rfl⟩
    have h11 := 𝕋.isPoset.trans (hD _ _ (hi hp₁) (hi h9) (i.subset_iff.2 h10)) h4
    refine ⟨_, h11, i p₂, i.mem_iff.2 h8, i.mem_iff.2 h9, i.subset_iff.2 fun z hz => h10 z (h6 z hz), ?_, 𝕋.isPoset.refl h11.1, 𝕋.isPoset.trans h11 hs⟩
    rw [← i.map_inter]; exact h.chk_mem_gen.2 ha
  obtain ⟨p', hp', rfl⟩ := i.mem_map.1 hp'δ
  rw [← i.map_inter] at hp'h
  exact ⟨p', i.mem_iff.1 hp'Q, hp', i.subset_iff.1 hpp', h.chk_mem_gen.1 hp'h, k.up hs h3, 𝕋.isPoset.trans h4 h2⟩

/-- **Absorption.** A small forcing extension `V[h][k]`, with `h` generic for `Col(ω, <α)`, is contained in `V[h']` for a generic filter `h'` for `Col(ω, <δ)` that extends `h`. The filter `h'` belongs to any model `U` that contains `h` and `k` and in which `V` has countably many dense sets. -/
theorem exists_absorb (hα : IsOrd α) (hαγ : α ⊆ γ) (hδ : IsOrd δ) (hγ : γ ∈ δ) (h : Generic (levyCol α)) {𝕋 : ForcingNotion h.Ext} (k : Generic 𝕋) {f : V}
    (hf : ∀ t, t ∈ 𝕋.P → ∃ v, v ∈ γ ∧ t = h.chkEmb (app f v)) {U : Type v} [L.Structure U] [IsZFC U] (e : EndEmb V U) {hs : U}
    (hhs : ∀ x, x ∈ hs ↔ ∃ q, q ∈ h ∧ x = e q) (E : EndEmb h.Ext U) (hE : ∀ a, E (h.val a) = ev hs (e a)) {ks : U}
    (hks : ∀ x, x ∈ ks ↔ ∃ t, t ∈ k ∧ x = E t) (hc : e (power (colP δ)) ≼ᶜ omega) (hcT : E 𝕋.P ≼ᶜ omega) {q : V} (hq : q ∈ colP δ)
    (hqα : q ∩ colS α ∈ h) (hqγ : ∀ n v, opair (opair γ n) v ∉ q) :
    ∃ (h' : Generic (levyCol δ)) (hs' : U), (∀ x, x ∈ hs' ↔ ∃ q, q ∈ h' ∧ x = e q) ∧ hs ⊆ hs' ∧ q ∈ h' ∧ ∀ τ : h.Ext, ∃ a : V, ev ks (E τ) = ev hs' (e a) := by
  let i := h.chkEmb
  have hαδ : α ⊆ δ := fun z hz => hδ.trans (hαγ z hz) hγ
  have hγα : γ ∉ α := fun h' => mem_irrefl _ (hαγ _ h')
  have hi : ∀ {q : V}, q ∈ colP δ → i q ∈ colP (i δ) := fun {q} hq => by rw [← i.map_colP]; exact i.mem_iff.2 hq
  have hEi : ∀ a, E (i a) = e a := fun a => by rw [show i a = h.val (chk a) from rfl, hE, e.map_chk, ev_chk]
  obtain ⟨r₀, hr₀⟩ := k.exists_mem
  obtain ⟨D, hD1, hD2, hD3, hD4⟩ := exists_descent 𝕋 (f := i f) (γ := i γ) (δ := i δ) (fun t ht => by
    obtain ⟨v, hv, h1⟩ := hf t ht
    exact ⟨i v, i.mem_iff.2 hv, by rw [← i.map_app, h1]⟩) (i.mem_iff.2 hγ) (i.subset_iff.2 fun z hz => hδ.trans hz hγ) (k.mem_P hr₀)
  -- the conditions that agree with `h` and `k`
  let S : U := sep (e (colP δ)) fun x => x ∩ e (colS α) ∈ hs ∧ app (E D) x ∈ ks
  have hhs1 : ∀ q, e q ∈ hs ↔ q ∈ h := fun q => (hhs _).trans ⟨fun ⟨q', h1, h2⟩ => e.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
  have hks1 : ∀ t, E t ∈ ks ↔ t ∈ k := fun q => (hks _).trans ⟨fun ⟨q', h1, h2⟩ => E.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
  have hSm : ∀ x, x ∈ S ↔ x ∈ e (colP δ) ∧ x ∩ e (colS α) ∈ hs ∧ app (E D) x ∈ ks := fun x => mem_sep
  have hSe : ∀ p, e p ∈ S ↔ p ∈ colP δ ∧ p ∩ colS α ∈ h ∧ app D (i p) ∈ k := fun p => by
    rw [hSm, e.mem_iff, ← e.map_inter, hhs1, ← hEi, ← E.map_app, hks1]
  have hS : ∀ x, x ∈ S → ∃ p, x = e p := fun x hx => by
    obtain ⟨p, -, h1⟩ := e.mem_map.1 ((hSm x).1 hx).1; exact ⟨p, h1⟩
  obtain ⟨d, -, hd, hd'⟩ := exists_enum_omega (e ∅) hc
  obtain ⟨t, -, ht, ht'⟩ := exists_enum_omega (E r₀) hcT
  obtain ⟨F, hF, hF0, hFs⟩ := exists_dc (S := S) (s₀ := e q) (R := fun n x y => x ⊆ y ∧ ((∀ a, a ∈ e (colP δ) → ∃ b, b ∈ app d n ∧ b ∈ e (colP δ) ∧ a ⊆ b) → y ∈ app d n) ∧
      (app t n ∈ ks → Le (E 𝕋.P) (E 𝕋.R) (app (E D) y) (app t n))) (by prove_def) ((hSe q).2 ⟨hq, hqα, by
        rw [hD2 (i q) (hi hq) fun n v h1 => ?_]; · exact hr₀
        obtain ⟨z, w, h2, h3, -⟩ := i.opair_mem.1 h1
        obtain ⟨ξ, m, rfl, h4, -⟩ := i.opair_eq h3.symm
        exact hqγ m w (i.eq_iff.1 h4 ▸ h2)⟩) fun n hn x hx => by
      obtain ⟨p, rfl⟩ := hS x hx
      obtain ⟨h1, h2, h3⟩ := (hSe p).1 hx
      obtain ⟨Q, hQ⟩ : ∃ Q, app d n = e Q := by
        rcases hd n hn with h4 | h4
        · obtain ⟨Q, -, h5⟩ := e.mem_map.1 h4; exact ⟨Q, h5⟩
        · exact ⟨_, h4⟩
      obtain ⟨r, hr, hr'⟩ : ∃ r, r ∈ k ∧ (app t n ∈ ks → app t n = E r) := by
        by_cases h4 : app t n ∈ ks
        · obtain ⟨r, hr, h5⟩ := (hks _).1 h4; exact ⟨r, hr, fun _ => h5⟩
        · exact ⟨r₀, hr₀, fun h5 => (h4 h5).elim⟩
      by_cases h4 : ∀ a, a ∈ colP δ → ∃ b, b ∈ Q ∧ b ∈ colP δ ∧ a ⊆ b
      · obtain ⟨p', h5, h6, h7, h8, h9, h10⟩ := exists_absorb_step hα hαδ hγα h k hD3 hD4 h1 h2 h3 h4 hr
        refine ⟨e p', (hSe p').2 ⟨h6, h8, h9⟩, e.subset_iff.2 h7, fun _ => by rw [hQ]; exact e.mem_iff.2 h5, fun h11 => ?_⟩
        rw [hr' h11, ← hEi, ← E.map_app]; exact E.le_iff.2 h10
      · obtain ⟨p', h5, h6, h7, h8, h9, h10⟩ := exists_absorb_step hα hαδ hγα h k hD3 hD4 h1 h2 h3 (Q := colP δ) (fun a ha => ⟨a, ha, ha, Subset.refl _⟩) hr
        refine ⟨e p', (hSe p').2 ⟨h6, h8, h9⟩, e.subset_iff.2 h7, fun h11 => (h4 fun a ha => ?_).elim, fun h11 => ?_⟩
        · obtain ⟨b, hb, hb', hab⟩ := h11 (e a) (e.mem_iff.2 ha)
          rw [hQ] at hb
          obtain ⟨b, hbQ, rfl⟩ := e.mem_map.1 hb
          exact ⟨b, hbQ, e.mem_iff.1 hb', e.subset_iff.1 hab⟩
        · rw [hr' h11, ← hEi, ← E.map_app]; exact E.le_iff.2 h10
  have hmono : ∀ n, n ∈ (omega : U) → ∀ m, m ∈ succ n → app F m ⊆ app F n := fun n hn => by
    refine omega_induction (P := fun n => ∀ m, m ∈ succ n → app F m ⊆ app F n) (by prove_def) (fun m hm => ?_) (fun n hn ih m hm => ?_) hn
    · rcases mem_succ.1 hm with hm | rfl
      · exact (notMem_empty _ hm).elim
      · exact Subset.refl _
    · rcases mem_succ.1 hm with hm | rfl
      · exact fun z hz => (hFs n hn).1 z (ih m hm z hz)
      · exact Subset.refl _
  have hFe : ∀ n, n ∈ (omega : U) → ∃ p, app F n = e p ∧ p ∈ colP δ ∧ p ∩ colS α ∈ h ∧ app D (i p) ∈ k := fun n hn => by
    have h1 := hF.app_mem hn
    obtain ⟨p, hp⟩ := hS _ h1
    exact ⟨p, hp, (hSe p).1 (hp ▸ h1)⟩
  let hs' : U := sep (e (colP δ)) fun x => ∃ n, n ∈ (omega : U) ∧ x ⊆ app F n
  have hsm : ∀ p, e p ∈ hs' ↔ p ∈ colP δ ∧ ∃ n, n ∈ (omega : U) ∧ e p ⊆ app F n := fun p => by
    rw [show e p ∈ hs' ↔ _ from mem_sep, e.mem_iff]
  let h' : Generic (levyCol δ) := {
    carrier := {p | e p ∈ hs'}
    mem_P := fun {p} hp => ((hsm p).1 hp).1
    up := fun {p q} hp hpq => by
      obtain ⟨-, hq, h1⟩ := le_colR.1 hpq
      obtain ⟨-, n, hn, h2⟩ := (hsm p).1 hp
      exact (hsm q).2 ⟨hq, n, hn, fun z hz => h2 z (e.subset_iff.2 h1 z hz)⟩
    dir := fun {p q} hp hq => by
      obtain ⟨hp, m, hm, h1⟩ := (hsm p).1 hp
      obtain ⟨hq, n, hn, h2⟩ := (hsm q).1 hq
      have hl := isOrd_omega.union_mem hm hn
      have hlO := isOrd_of_mem_omega hl
      have h3 := hmono _ hl m (((isOrd_of_mem_omega hm).mem_succ_iff hlO).2 fun z hz => mem_union.2 (.inl hz))
      have h4 := hmono _ hl n (((isOrd_of_mem_omega hn).mem_succ_iff hlO).2 fun z hz => mem_union.2 (.inr hz))
      obtain ⟨r, hr, hr', -⟩ := hFe _ hl
      rw [hr] at h3 h4
      exact ⟨r, (hsm r).2 ⟨hr', _, hl, by rw [hr]; exact Subset.refl _⟩, le_colR.2 ⟨hr', hp, e.subset_iff.1 fun z hz => h3 z (h1 z hz)⟩,
        le_colR.2 ⟨hr', hq, e.subset_iff.1 fun z hz => h4 z (h2 z hz)⟩⟩
    meets := fun Q hQ => by
      have hQm : ∀ d, d ∈ sep (colP δ) (fun d => d ∈ Q) ↔ d ∈ colP δ ∧ d ∈ Q := fun d => mem_sep
      obtain ⟨n, hn, h1⟩ := hd' (e (sep (colP δ) fun d => d ∈ Q)) (e.mem_iff.2 (mem_power.2 fun z hz => ((hQm z).1 hz).1))
      have h2 := (hFs n hn).2.1 fun a ha => by
        obtain ⟨a, haδ, rfl⟩ := e.mem_map.1 ha
        obtain ⟨b, hb, h3⟩ := hQ a haδ
        obtain ⟨hb', -, h4⟩ := le_colR.1 h3
        exact ⟨e b, by rw [h1]; exact e.mem_iff.2 ((hQm b).2 ⟨hb', hb⟩), e.mem_iff.2 hb', e.subset_iff.2 h4⟩
      obtain ⟨p, hp, hp', -⟩ := hFe _ (succ_mem_omega hn)
      rw [h1, hp, e.mem_iff] at h2
      exact ⟨p, ((hQm p).1 h2).2, (hsm p).2 ⟨hp', _, succ_mem_omega hn, by rw [hp]; exact Subset.refl _⟩⟩ }
  have hm' : ∀ p, p ∈ h' ↔ p ∈ colP δ ∧ ∃ n, n ∈ (omega : U) ∧ e p ⊆ app F n := hsm
  -- `h'` extends `h`
  have hhh' : ∀ a, a ∈ h → a ∈ h' := fun a ha => by
    obtain ⟨p, hp, h1⟩ := h'.meets' (D := fun p => a ⊆ p ∨ a ∪ p ∉ colP δ) (by prove_def) fun p hp => by
      by_cases h1 : a ∪ p ∈ colP δ
      · exact ⟨_, le_colR.2 ⟨h1, hp, fun z hz => mem_union.2 (.inr hz)⟩, .inl fun z hz => mem_union.2 (.inl hz)⟩
      · exact ⟨p, (levyCol δ).isPoset.refl hp, .inr h1⟩
    obtain ⟨hp', n, hn, h2⟩ := (hm' p).1 hp
    obtain ⟨r, hr, -, h3, -⟩ := hFe n hn
    rw [hr, e.subset_iff] at h2
    obtain ⟨b, hb, h4, h5⟩ := h.dir ha h3
    have h6 := union_mem_colP hα hαδ (h.mem_P hb) (le_colR.1 h4).2.2 hp' fun z hz => (le_colR.1 h5).2.2 z (mem_inter.2 ⟨h2 z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩)
    exact h'.up hp (le_colR.2 ⟨hp', colP_mono hαδ _ (h.mem_P ha), h1.resolve_right fun h7 => h7 h6⟩)
  have hh'h : ∀ a, a ∈ colP α → a ∈ h' → a ∈ h := fun a ha ha' => by
    obtain ⟨-, n, hn, h2⟩ := (hm' a).1 ha'
    obtain ⟨r, hr, -, h3, -⟩ := hFe n hn
    rw [hr, e.subset_iff] at h2
    exact h.up h3 (le_colR.2 ⟨h.mem_P h3, ha, fun z hz => mem_inter.2 ⟨h2 z hz, colP_subset ha hz⟩⟩)
  have hs'm : ∀ x, x ∈ hs' ↔ ∃ q, q ∈ h' ∧ x = e q := fun x => ⟨fun hx => by
    obtain ⟨q, -, rfl⟩ := e.mem_map.1 (show x ∈ e (colP δ) from ((mem_sep).1 hx).1)
    exact ⟨q, hx, rfl⟩, by rintro ⟨q, hq, rfl⟩; exact hq⟩
  refine ⟨h', hs', hs'm, fun x hx => ?_, (hm' q).2 ⟨hq, ∅, empty_mem_omega, by rw [hF0]; exact Subset.refl _⟩, fun τ => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (hhs x).1 hx
    exact hhh' a ha
  -- `V[h][k] ⊆ V[h']`
  let i' := h'.chkEmb
  let g : h'.Ext := i' (colP α) ∩ h'.gen
  have hg : ∀ q, i' q ∈ g ↔ q ∈ h := fun q => by
    rw [mem_inter, i'.mem_iff]
    exact ⟨fun h1 => hh'h q h1.1 (h'.chk_mem_gen.1 h1.2), fun h1 => ⟨h.mem_P h1, h'.chk_mem_gen.2 (hhh' q h1)⟩⟩
  let j : EndEmb h.Ext h'.Ext := evEmb i' hg
  let e₁ : EndEmb h'.Ext U := evEmb e (g := hs') fun q => Iff.rfl
  have he₁ : ∀ a, e₁ (i' a) = e a := fun a => evEmb_chk e _ a
  have hg' : e₁ g = hs := e₁.eq_of fun u => by
    rw [hhs]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨i' q, (hg q).2 hq, (he₁ q).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨q, -, rfl⟩ := i'.mem_map.1 (mem_inter.1 hw).1
      exact ⟨q, (hg q).1 hw, he₁ q⟩
  have hj : ∀ x, e₁ (j x) = E x := fun x => by
    obtain ⟨a, rfl⟩ := h.val_surjective x
    rw [show j (h.val a) = ev g (i' a) from evEmb_val _ _ a, e₁.map_ev, hg', he₁, hE]
  let K : h'.Ext := sep (j 𝕋.P) fun r => ∃ p, p ∈ h'.gen ∧ Le (j 𝕋.P) (j 𝕋.R) (app (j D) p) r
  have hKm : ∀ r, r ∈ K ↔ r ∈ j 𝕋.P ∧ ∃ p, p ∈ h'.gen ∧ Le (j 𝕋.P) (j 𝕋.R) (app (j D) p) r := fun r => mem_sep
  have hji : ∀ a, j (i a) = i' a := fun a => evEmb_chk _ _ a
  have hK : e₁ K = ks := e₁.eq_of fun u => by
    rw [hks]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨j r, (hKm _).2 ⟨j.mem_iff.2 (k.mem_P hr), ?_⟩, (hj r).symm⟩
      obtain ⟨n, hn, h1⟩ := ht' (E r) (E.mem_iff.2 (k.mem_P hr))
      have h2 := (hFs n hn).2.2 (by rw [h1]; exact (hks1 r).2 hr)
      obtain ⟨p, hp, hp', -⟩ := hFe _ (succ_mem_omega hn)
      rw [h1, hp, ← hEi, ← E.map_app, E.le_iff] at h2
      refine ⟨i' p, h'.chk_mem_gen.2 ((hm' p).2 ⟨hp', _, succ_mem_omega hn, by rw [hp]; exact Subset.refl _⟩), ?_⟩
      rw [← hji, ← j.map_app]; exact j.le_iff.2 h2
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h1, p, hp, h2⟩ := (hKm w).1 hw
      obtain ⟨r, hr, rfl⟩ := j.mem_map.1 h1
      obtain ⟨p, hph, rfl⟩ := h'.mem_gen.1 hp
      rw [show h'.val (chk p) = j (i p) from (hji p).symm, ← j.map_app, j.le_iff] at h2
      obtain ⟨hpδ, n, hn, h3⟩ := (hm' p).1 hph
      obtain ⟨p', hp', hp'δ, -, h4⟩ := hFe n hn
      rw [hp', e.subset_iff] at h3
      exact ⟨r, k.up h4 (𝕋.isPoset.trans (hD3 _ _ (hi hpδ) (hi hp'δ) (i.subset_iff.2 h3)) h2), hj r⟩
  obtain ⟨a, ha⟩ := h'.val_surjective (ev K (j τ))
  exact ⟨a, by rw [← hK, ← hj, ← e₁.map_ev, ← ha]; exact evEmb_val _ _ a⟩

end Generic

end SetModel
