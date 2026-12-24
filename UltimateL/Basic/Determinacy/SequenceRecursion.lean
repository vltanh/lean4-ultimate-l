module

public import UltimateL.Basic.Determinacy.Games
public import UltimateL.Basic.SetTheory.Reflection

/-!
# Dependent choices along the finite sequences

* `exists_seq_rec`: if every `h` with `P s h` can be extended, for every `a ∈ S`, by a value `x` with `P (s ⌢ a) (h ⌢ x)`, then the extensions can be chosen at the same time
  for all finite sequences `s` of elements of `S`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

theorem mem_FinSeq_dom {S s : V} (hs : s ∈ FinSeq S) : dom s ∈ (omega : V) ∧ IsFunc s (dom s) S := by
  obtain ⟨k, hk, h⟩ := mem_FinSeq.1 hs
  rw [h.dom_eq]; exact ⟨hk, h⟩

theorem dom_empty : dom (∅ : V) = ∅ := eq_empty_iff.2 fun z hz => by
  obtain ⟨x, hx⟩ := mem_dom.1 hz
  exact notMem_empty _ hx

theorem dom_snoc {S s a : V} (hs : s ∈ FinSeq S) (ha : a ∈ S) : dom (snoc s a) = succ (dom s) := (isFunc_snoc (mem_FinSeq_dom hs).2 ha).dom_eq

/-- The restrictions of `s ⌢ a` to the numbers up to the length of `s` are those of `s`. -/
theorem rst_snoc_of_subset {S s a k : V} (hs : s ∈ FinSeq S) (ha : a ∈ S) (hk : k ⊆ dom s) : rst (snoc s a) k = rst s k := by
  have h1 := (mem_FinSeq_dom hs).2
  have h2 := isFunc_snoc h1 ha
  have h3 : k ⊆ succ (dom s) := fun z hz => mem_succ.2 (.inl (hk z hz))
  exact (h2.rst h3).ext (h1.rst hk) fun i hi => by rw [h2.app_rst h3 hi, h1.app_rst hk hi, app_snoc_of_mem h1 ha (hk i hi)]

end ZF

section ZFC

variable [IsZFC V]

/-- **Dependent choices along the finite sequences.** -/
theorem exists_seq_rec {S h₀ : V} {P : V → V → Prop} (hP : DP fun c : Fin 2 → V => P (c 0) (c 1)) (h0 : P ∅ h₀)
    (step : ∀ s, s ∈ FinSeq S → ∀ h, P s h → ∀ a, a ∈ S → ∃ x, P (snoc s a) (snoc h x)) :
    ∃ F, IsFn F (FinSeq S) ∧ app F ∅ = h₀ ∧ ∀ s, s ∈ FinSeq S → P s (app F s) ∧ ∀ a, a ∈ S → ∃ x, app F (snoc s a) = snoc (app F s) x := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hP hf hg
  -- a set that is closed under the extensions
  let Q : V → V → Prop := fun α β => ∀ s, s ∈ FinSeq S → ∀ h, h ∈ Vs α → P s h → ∀ a, a ∈ S → ∃ x, snoc h x ∈ Vs β ∧ P (snoc s a) (snoc h x)
  have hQ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => by prove_def
  have hQe : ∀ α, ∃ β, IsOrd β ∧ Q α β := fun α => by
    obtain ⟨b, hb⟩ := exists_collection (F := fun z y => P (pfst z) (psnd (psnd z)) → (∃ x, y = snoc (psnd (psnd z)) x) ∧ P (snoc (pfst z) (pfst (psnd z))) y)
      (prod (FinSeq S) (prod S (Vs α))) fun z hz => by
        obtain ⟨s, w, hs, hw, rfl⟩ := mem_prod.1 hz
        obtain ⟨a, h, ha, hh, rfl⟩ := mem_prod.1 hw
        simp only [pfst_opair, psnd_opair]
        by_cases h1 : P s h
        · obtain ⟨x, hx⟩ := step s hs h h1 a ha
          exact ⟨_, fun _ => ⟨⟨x, rfl⟩, hx⟩⟩
        · exact ⟨∅, fun h2 => (h1 h2).elim⟩
    refine ⟨rk b, isOrd_rk b, fun s hs h hh h1 a ha => ?_⟩
    obtain ⟨y, hy, h2⟩ := hb _ (opair_mem_prod.2 ⟨hs, opair_mem_prod.2 ⟨ha, hh⟩⟩)
    simp only [pfst_opair, psnd_opair] at h2
    obtain ⟨⟨x, rfl⟩, h3⟩ := h2 h1
    exact ⟨x, (mem_Vs (isOrd_rk b)).2 (rk_mem hy), h3⟩
  let G : V → V := fun α => lst (Q α)
  have hG : DT fun c : Fin 1 → V => G (c 0) := by prove_def
  have hGs : ∀ α, IsOrd (G α) ∧ Q α (G α) := fun α => by
    obtain ⟨β, hβ, h1⟩ := hQe α
    exact ⟨isOrd_lst _, (lst_spec hβ h1 (by prove_def)).2.1⟩
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  obtain ⟨Θ, hΘ, hh₀, hΘG, -⟩ := exists_closed_stage hω₁.smallCard.1 (isOrd_rk h₀) hG fun α _ => (hGs α).1
  have hcl : ∀ s, s ∈ FinSeq S → ∀ h, h ∈ Vs Θ → P s h → ∀ a, a ∈ S → ∃ x, snoc h x ∈ Vs Θ ∧ P (snoc s a) (snoc h x) := fun s hs h hh h1 a ha => by
    have h2 := (mem_Vs hΘ.1).1 hh
    have h3 := hΘ.2.2 _ h2
    obtain ⟨x, h4, h5⟩ := (hGs (succ (rk h))).2 s hs h (mem_Vs_succ_rk h) h1 a ha
    exact ⟨x, Vs_mono (hGs _).1 hΘ.1 (hΘ.1.1 _ (hΘG _ h3)) _ h4, h5⟩
  obtain ⟨C, -, hC⟩ := exists_fn (R := fun z y => P (pfst z) (psnd (psnd z)) → (∃ x, y = snoc (psnd (psnd z)) x) ∧ y ∈ Vs Θ ∧ P (snoc (pfst z) (pfst (psnd z))) y)
    (prod (FinSeq S) (prod S (Vs Θ))) fun z hz => by
      obtain ⟨s, w, hs, hw, rfl⟩ := mem_prod.1 hz
      obtain ⟨a, h, ha, hh, rfl⟩ := mem_prod.1 hw
      simp only [pfst_opair, psnd_opair]
      by_cases h1 : P s h
      · obtain ⟨x, hx⟩ := hcl s hs h hh h1 a ha
        exact ⟨_, fun _ => ⟨⟨x, rfl⟩, hx⟩⟩
      · exact ⟨∅, fun h2 => (h1 h2).elim⟩
  have hC' : ∀ {s a h}, s ∈ FinSeq S → a ∈ S → h ∈ Vs Θ → P s h → (∃ x, app C (opair s (opair a h)) = snoc h x) ∧ app C (opair s (opair a h)) ∈ Vs Θ ∧
      P (snoc s a) (app C (opair s (opair a h))) := fun {s a h} hs ha hh h1 => by
    have h2 := hC _ (opair_mem_prod.2 ⟨hs, opair_mem_prod.2 ⟨ha, hh⟩⟩)
    simp only [pfst_opair, psnd_opair] at h2
    exact h2 h1
  -- the recursion
  let E : V → V → V := fun s k => natRec h₀ (fun k y => app C (opair (rst s k) (opair (app s k) y))) k
  have hE : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => E (f c) (g c) := fun hf hg => by prove_def
  have hE0 : ∀ s, E s ∅ = h₀ := fun s => natRec_empty (by prove_def)
  have hEs : ∀ s {k}, k ∈ (omega : V) → E s (succ k) = app C (opair (rst s k) (opair (app s k) (E s k))) := fun s k hk => natRec_succ (by prove_def) hk
  have h1 : ∀ k, k ∈ (omega : V) → ∀ s, s ∈ FinSeq S → k ⊆ dom s → E s k ∈ Vs Θ ∧ P (rst s k) (E s k) := fun k hk => by
    refine omega_induction (P := fun k => ∀ s, s ∈ FinSeq S → k ⊆ dom s → E s k ∈ Vs Θ ∧ P (rst s k) (E s k)) (by prove_def) (fun s _ _ => ?_) (fun k hk ih s hs hks => ?_) hk
    · rw [hE0, rst_empty]; exact ⟨(mem_Vs hΘ.1).2 hh₀, h0⟩
    · obtain ⟨hd, hsf⟩ := mem_FinSeq_dom hs
      have hkd : k ∈ dom s := hks _ (by simp)
      have hk' : k ⊆ dom s := fun z hz => hks _ (mem_succ.2 (.inl hz))
      obtain ⟨h2, h3⟩ := ih s hs hk'
      have h4 := hsf.rst hk'
      obtain ⟨-, h5, h6⟩ := hC' (mem_FinSeq.2 ⟨k, hk, h4⟩) (hsf.app_mem hkd) h2 h3
      rw [hEs s hk]
      refine ⟨h5, ?_⟩
      rwa [show rst s (succ k) = snoc (rst s k) (app s k) from (hsf.rst hks).ext (isFunc_snoc h4 (hsf.app_mem hkd)) fun i hi => ?_]
      rw [hsf.app_rst hks hi]
      rcases mem_succ.1 hi with hi | rfl
      · rw [app_snoc_of_mem h4 (hsf.app_mem hkd) hi, hsf.app_rst hk' hi]
      · rw [app_snoc_last h4 (hsf.app_mem hkd)]
  have h2 : ∀ s, s ∈ FinSeq S → ∀ a, a ∈ S → ∀ k, k ∈ (omega : V) → k ⊆ dom s → E (snoc s a) k = E s k := fun s hs a ha k hk => by
    refine omega_induction (P := fun k => k ⊆ dom s → E (snoc s a) k = E s k) (by prove_def) (fun _ => by rw [hE0, hE0]) (fun k hk ih hks => ?_) hk
    have hk' : k ⊆ dom s := fun z hz => hks _ (mem_succ.2 (.inl hz))
    rw [hEs _ hk, hEs _ hk, ih hk', rst_snoc_of_subset hs ha hk', app_snoc_of_mem (mem_FinSeq_dom hs).2 ha (hks _ (by simp))]
  refine ⟨lam (FinSeq S) fun s => E s (dom s), isFn_lam _, by rw [app_lam (empty_mem_FinSeq S), dom_empty, hE0], fun s hs => ?_⟩
  obtain ⟨hd, hsf⟩ := mem_FinSeq_dom hs
  obtain ⟨h3, h4⟩ := h1 _ hd s hs (Subset.refl _)
  rw [hsf.rst_self] at h4
  rw [app_lam hs]
  refine ⟨h4, fun a ha => ?_⟩
  rw [app_lam (snoc_mem_FinSeq hs ha), dom_snoc hs ha, hEs _ hd, h2 s hs a ha _ hd (Subset.refl _), rst_snoc_of_subset hs ha (Subset.refl _), hsf.rst_self, app_snoc_last hsf ha]
  exact (hC' hs ha h3 h4).1

end ZFC

end SetModel
