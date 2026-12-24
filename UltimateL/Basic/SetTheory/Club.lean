module

public import UltimateL.Basic.SetTheory.RankAlgebra
public import UltimateL.Basic.SetTheory.Lift

/-!
# Stationary subsets of a regular cardinal

Let `μ` be an uncountable regular cardinal. A set `S` is stationary in `μ` (`StatO μ S`) when every function `μ → μ` has
a nonzero closure point in `S`.

* `StatO.fodor`: a function that is regressive on a stationary set is constant on a stationary subset.
* `statO_cof`: the ordinals of countable cofinality below `μ` are stationary.
* `exists_splitting`: for every `ζ ∈ μ` there are `ζ` disjoint stationary sets of ordinals of countable cofinality
  (Solovay's splitting theorem, for this set).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

theorem IsOrd.union_mem {μ α β : V} (hμ : IsOrd μ) (hα : α ∈ μ) (hβ : β ∈ μ) : α ∪ β ∈ μ := by
  rcases (hμ.mem hα).mem_or_subset (hμ.mem hβ) with h | h
  · rwa [show α ∪ β = β from ext fun z => by
      rw [mem_union]; exact ⟨fun h' => h'.elim (fun h' => (hμ.mem hβ).trans h' h) id, .inr⟩]
  · rwa [show α ∪ β = α from ext fun z => by
      rw [mem_union]; exact ⟨fun h' => h'.elim id (h z), .inl⟩]

/-- The strict supremum of a small family of ordinals below `κ`. -/
theorem SmallCard.sup_mem {κ a : V} (hκ : SmallCard κ) (ha : SizeLt a κ) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0)) (h : ∀ x, x ∈ a → F x ∈ κ) : SetModel.bigU a (fun x => succ (F x)) ∈ κ := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨β, hβ, h1⟩ := hκ.bounded ha hF h
  have hO : IsOrd (SetModel.bigU a fun x => succ (F x)) := by
    rw [SetModel.bigU]
    refine isOrd_sUnion fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hy
    exact (hκ.isOrd.mem (h x hx)).succ
  refine hO.mem_of_subset_of_mem hκ.isOrd (fun z hz => ?_) hβ
  obtain ⟨x, hx, hz⟩ := (mem_bigU).1 hz
  rcases mem_succ.1 hz with hz | rfl
  · exact (hκ.isOrd.mem hβ).trans hz (h1 x hx)
  · exact h1 x hx

/-- Every function `μ → μ` has a nonzero closure point in `S`. -/
def StatO (μ S : V) : Prop :=
  ∀ f, IsFunc f μ μ → ∃ α, α ∈ S ∧ α ∈ μ ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → app f β ∈ α

@[defn] protected theorem DP.statO {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => StatO (f c) (g c) := by unfold StatO; prove_def

/-- The ordinals below `μ` with a countable cofinal subset. -/
noncomputable def cofw (μ : V) : V :=
  sep μ fun α => ∃ a, a ≼ᶜ omega ∧ a ⊆ α ∧ ∀ β, β ∈ α → ∃ η, η ∈ a ∧ β ∈ η

@[defn] protected theorem DT.cofw {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cofw (f c) := by
  unfold SetModel.cofw; prove_def

theorem mem_cofw {μ α : V} : α ∈ cofw μ ↔ α ∈ μ ∧ ∃ a, a ≼ᶜ omega ∧ a ⊆ α ∧ ∀ β, β ∈ α → ∃ η, η ∈ a ∧ β ∈ η := by
  rw [cofw, mem_sep]

variable {μ : V}

theorem StatO.mono {S T : V} (h : StatO μ S) (hST : S ⊆ T) : StatO μ T := fun f hf =>
  let ⟨α, h1, h2⟩ := h f hf; ⟨α, hST α h1, h2⟩

/-- The part of a stationary set above an ordinal is stationary. -/
theorem StatO.tail (hμ : SmallCard μ) {S β₀ : V} (hS : StatO μ S) (hβ₀ : β₀ ∈ μ) :
    StatO μ (sep S fun α => β₀ ∈ α) := fun f hf => by
  have hO := hμ.isOrd
  obtain ⟨α, hαS, hαμ, h0, h1⟩ := hS (lam μ fun β => app f β ∪ succ β₀) ((isFn_lam _).isFunc fun β hβ => by
    rw [app_lam hβ]; exact hO.union_mem (hf.app_mem hβ) (hμ.succ_mem hβ₀))
  have hαO := hO.mem hαμ
  have h2 : ∀ β, β ∈ α → app f β ∪ succ β₀ ∈ α := fun β hβ => by
    have := h1 β hβ
    rwa [app_lam (hO.trans hβ hαμ)] at this
  refine ⟨α, (mem_sep).2 ⟨hαS, ?_⟩, hαμ, h0, fun β hβ => ?_⟩
  · obtain ⟨β, hβ⟩ := h0
    exact hαO.trans (by simp) (h2 β hβ)
  · exact (hO.mem (hf.app_mem (hO.trans hβ hαμ))).mem_of_subset_of_mem hαO (fun z hz => mem_union.2 (.inl hz)) (h2 β hβ)

end ZF

/-! ### Models of ZFC -/

section ZFC

variable [IsZFC V]

variable {μ : V}

/-- **Fodor's lemma.** -/
theorem StatO.fodor (hμ : SmallCard μ) {S l : V} (hS : StatO μ S) (hl : l ∈ μ) {h : V → V}
    (hh : DT fun c : Fin 1 → V => h (c 0)) (hr : ∀ α, α ∈ S → h α ∈ α ∨ h α ∈ l) :
    ∃ γ, γ ∈ μ ∧ StatO μ (sep S fun α => h α = γ) := by
  have hh' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => h (f c) := fun hf =>
    hh.subst (t := fun _ => _) fun _ => hf
  have hO := hμ.isOrd
  by_contra hcon
  push Not at hcon
  -- for each `γ` a function without closure points
  obtain ⟨E, hE, hE'⟩ := exists_fn (R := fun γ f => IsFunc f μ μ ∧ ∀ α, α ∈ S → h α = γ → α ∈ μ → (∃ β, β ∈ α) →
      ¬ ∀ β, β ∈ α → app f β ∈ α) μ fun γ hγ => by
    have h1 := hcon γ hγ
    unfold StatO at h1
    push Not at h1
    obtain ⟨f, hf, h2⟩ := h1
    refine ⟨f, hf, fun α hα hαγ hαμ h0 h3 => ?_⟩
    obtain ⟨β, hβ, h4⟩ := h2 α ((mem_sep).2 ⟨hα, hαγ⟩) hαμ h0
    exact h4 (h3 β hβ)
  let F : V → V := fun β => succ l ∪ bigU (prod (succ β) (succ β)) fun p => succ (app (app E (pfst p)) (psnd p))
  have hF : ∀ β, β ∈ μ → F β ∈ μ := fun β hβ => by
    have h1 : SizeLt (succ β) μ := ⟨_, hμ.succ_mem hβ, .refl _⟩
    refine hO.union_mem (hμ.succ_mem hl) (hμ.sup_mem (hμ.prod h1 h1) (by prove_def) fun p hp => ?_)
    obtain ⟨γ, β', hγ, hβ', rfl⟩ := mem_prod.1 hp
    have h2 : ∀ {γ}, γ ∈ succ β → γ ∈ μ := fun hγ => hO.trans hγ (hμ.succ_mem hβ)
    simpa using (hE' γ (h2 hγ)).1.app_mem (h2 hβ')
  obtain ⟨α, hαS, hαμ, h0, h1⟩ := hS (lam μ F) ((isFn_lam _).isFunc fun β hβ => by
    rw [app_lam hβ]; exact hF β hβ)
  have hαO := hO.mem hαμ
  have h2 : ∀ β, β ∈ α → F β ∈ α := fun β hβ => by
    have := h1 β hβ
    rwa [app_lam (hO.trans hβ hαμ)] at this
  have hlα : ∀ z, z ∈ l → z ∈ α := fun z hz => by
    obtain ⟨β, hβ⟩ := h0
    exact hαO.trans (mem_union.2 (.inl (mem_succ.2 (.inl hz)))) (h2 β hβ)
  have hγ : h α ∈ α := (hr α hαS).elim id (hlα _)
  refine (hE' _ (hO.trans hγ hαμ)).2 α hαS rfl hαμ h0 fun β hβ => ?_
  have hm := hαO.union_mem hγ hβ
  have hO1 := hαO.mem hγ
  have hO2 := hαO.mem hβ
  refine hαO.trans (mem_union.2 (.inr ((mem_bigU).2 ⟨opair (h α) β, opair_mem_prod.2
    ⟨(hO1.mem_succ_iff (hαO.mem hm)).2 fun z hz => mem_union.2 (.inl hz),
      (hO2.mem_succ_iff (hαO.mem hm)).2 fun z hz => mem_union.2 (.inr hz)⟩, by simp⟩))) (h2 _ hm)

/-- The ordinals of countable cofinality are stationary. -/
theorem statO_cof (hμ : SmallCard μ) : StatO μ (cofw μ) := fun f hf => by
  have hO := hμ.isOrd
  let F : V := lam μ fun γ => bigU γ fun β => succ (app f β)
  have hFa : ∀ γ, γ ∈ μ → app F γ ∈ μ ∧ ∀ β, β ∈ γ → app f β ∈ app F γ := fun γ hγ => by
    rw [show app F γ = bigU γ fun β => succ (app f β) from app_lam hγ]
    exact ⟨hμ.sup_mem ⟨γ, hγ, .refl _⟩ (by prove_def) fun β hβ => hf.app_mem (hO.trans hβ hγ),
      fun β hβ => (mem_bigU).2 ⟨β, hβ, by simp⟩⟩
  -- a countable elementary submodel that contains `F`
  obtain ⟨l, g, hl, hpl, hB⟩ := exists_isAlg_mem (opair F ∅)
  have hSl : upair (opair F ∅) (opair F ∅) ⊆ Vs l := fun z hz => by
    rw [mem_upair, or_self] at hz; exact hz ▸ hpl
  have hN := isElem_Hull hB hSl ⟨opair F ∅, by simp⟩
  have hNs := sizeLt_Hull (B := Vs l) (g := g) (c := opair F ∅) hμ (hμ.singleton (opair F ∅))
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  have hNω := hω₁.sizeLt_iff.1 (sizeLt_Hull (B := Vs l) (g := g) (c := opair F ∅) hω₁.smallCard
    (hω₁.smallCard.singleton (opair F ∅)))
  have hpN : opair F ∅ ∈ Hull (Vs l) g (opair F ∅) (upair (opair F ∅) (opair F ∅)) := subset_Hull _ (by simp)
  generalize Hull (Vs l) g (opair F ∅) (upair (opair F ∅) (opair F ∅)) = N at hN hNs hNω hpN
  have hsk := isElem_iff.1 hN
  have hFN : F ∈ N := by simpa using hsk.fst hB hpN
  have h0N : (∅ : V) ∈ N := by simpa using hsk.snd hB hpN
  have hsucc : ∀ γ, γ ∈ N ∩ μ → succ γ ∈ N ∩ μ := fun γ hγ =>
    mem_inter.2 ⟨hsk.succ_mem hl hB (mem_inter.1 hγ).1, hμ.succ_mem (mem_inter.1 hγ).2⟩
  have h0μ : (∅ : V) ∈ μ := hO.trans empty_mem_omega hμ.2.1
  have hαμ : sUnion (N ∩ μ) ∈ μ := by
    obtain ⟨β, hβ, h1⟩ := hμ.bounded (F := fun x => x) (SmallCard.subset (fun z hz => (mem_inter.1 hz).1) hNs :
      SizeLt (N ∩ μ) μ) (.var 0) fun x hx => (mem_inter.1 hx).2
    refine (isOrd_sUnion fun x hx => hO.mem (mem_inter.1 hx).2).mem_of_subset_of_mem hO (fun z hz => ?_) hβ
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    exact (hO.mem hβ).trans hz (h1 y hy)
  refine ⟨sUnion (N ∩ μ), mem_cofw.2 ⟨hαμ, N ∩ μ, .trans (leC_of_subset fun z hz => (mem_inter.1 hz).1) hNω,
    fun γ hγ => mem_sUnion.2 ⟨_, hsucc γ hγ, by simp⟩, fun β hβ => mem_sUnion.1 hβ⟩, hαμ,
    ⟨∅, mem_sUnion.2 ⟨_, hsucc ∅ (mem_inter.2 ⟨h0N, h0μ⟩), by simp⟩⟩, fun β hβ => ?_⟩
  obtain ⟨γ, hγ, hβ⟩ := mem_sUnion.1 hβ
  obtain ⟨h1, h2⟩ := mem_inter.1 hγ
  exact mem_sUnion.2 ⟨app F γ, mem_inter.2 ⟨hsk.app_mem hl hB hFN h1, (hFa γ h2).1⟩, (hFa γ h2).2 β hβ⟩

/-- For every `ζ ∈ μ` there are `ζ` disjoint stationary sets of ordinals of countable cofinality. -/
theorem exists_splitting (hμ : SmallCard μ) {ζ : V} (hζ : ζ ∈ μ) :
    ∃ S, (∀ i, i ∈ ζ → app S i ⊆ cofw μ ∧ StatO μ (app S i)) ∧
      ∀ i, i ∈ ζ → ∀ j, j ∈ ζ → ∀ α, α ∈ app S i → α ∈ app S j → i = j := by
  have hO := hμ.isOrd
  -- cofinal sequences of length `ω`
  obtain ⟨C, hC, hC'⟩ := exists_fn (R := fun α f => (∀ k, k ∈ (omega : V) → app f k ∈ α) ∧
      ∀ β, β ∈ α → ∃ k, k ∈ (omega : V) ∧ β ∈ app f k) (sep (cofw μ) fun α => α ≠ ∅) fun α hα => by
    obtain ⟨hα, h0⟩ := (mem_sep).1 hα
    obtain ⟨-, a, ha, haα, h1⟩ := mem_cofw.1 hα
    obtain ⟨z₀, hz₀⟩ := nonempty_iff.1 h0
    obtain ⟨f, -, h2, h3⟩ := exists_enum_omega z₀ ha
    refine ⟨f, fun k hk => (h2 k hk).elim (haα _) fun h => h ▸ hz₀, fun β hβ => ?_⟩
    obtain ⟨η, hη, h4⟩ := h1 β hβ
    obtain ⟨k, hk, rfl⟩ := h3 η hη
    exact ⟨k, hk, h4⟩
  let T : V → V → V := fun k β => sep (cofw μ) fun α => α ≠ ∅ ∧ app (app C α) k ∉ β
  have hT : ∀ k β α, α ∈ T k β ↔ α ∈ cofw μ ∧ α ≠ ∅ ∧ app (app C α) k ∉ β := fun k β α => mem_sep
  -- some coordinate is unbounded on stationary sets
  obtain ⟨k, hk, h1⟩ : ∃ k, k ∈ (omega : V) ∧ ∀ β, β ∈ μ → StatO μ (T k β) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hb, hb'⟩ := exists_fn (R := fun k β => β ∈ μ ∧ ¬ StatO μ (T k β)) omega hcon
    obtain ⟨β₀, hβ₀, h2⟩ := hμ.bounded hμ.omega_lt (F := app b) (by prove_def) fun k hk => (hb' k hk).1
    have h3 := (statO_cof hμ).tail hμ hβ₀
    obtain ⟨K, hK, hK'⟩ := exists_fn (R := fun α k => k ∈ (omega : V) ∧ β₀ ∈ app (app C α) k)
      (sep (cofw μ) fun α => β₀ ∈ α) fun α hα => by
        obtain ⟨hα, h4⟩ := (mem_sep).1 hα
        exact (hC' α ((mem_sep).2 ⟨hα, fun h => notMem_empty _ (h ▸ h4)⟩)).2 β₀ h4
    obtain ⟨γ, -, h4⟩ := h3.fodor hμ hμ.2.1 (h := app K) (by prove_def) fun α hα => .inr (hK' α hα).1
    obtain ⟨α, hα, -⟩ := h4 (lam μ fun _ => ∅) ((isFn_lam _).isFunc fun β hβ => by
      rw [app_lam hβ]; exact hO.trans empty_mem_omega hμ.2.1)
    obtain ⟨hα, hγ⟩ := (mem_sep).1 hα
    have hγω : γ ∈ (omega : V) := hγ ▸ (hK' α hα).1
    refine (hb' γ hγω).2 (h4.mono fun α hα => ?_)
    obtain ⟨hα, hγ⟩ := (mem_sep).1 hα
    obtain ⟨h5, h6⟩ := (mem_sep).1 hα
    have h0 : α ≠ ∅ := fun h => notMem_empty _ (h ▸ h6)
    refine (hT _ _ _).2 ⟨h5, h0, fun h7 => ?_⟩
    have h8 := (hK' α hα).2
    rw [hγ] at h8
    exact mem_irrefl β₀ ((hO.mem hβ₀).trans (((hO.mem (hb' γ hγω).1).trans h8 h7)) (h2 γ hγω))
  -- the values taken on stationary sets
  let Γ : V := sep μ fun γ => StatO μ (sep (T k ∅) fun α => app (app C α) k = γ)
  have hΓ : ∀ γ, γ ∈ Γ ↔ γ ∈ μ ∧ StatO μ (sep (T k ∅) fun α => app (app C α) k = γ) := fun γ => mem_sep
  have h2 : ∀ β, β ∈ μ → ∃ γ, γ ∈ Γ ∧ γ ∉ β := fun β hβ => by
    obtain ⟨γ, hγ, h3⟩ := (h1 β hβ).fodor hμ hζ (h := fun α => app (app C α) k) (by prove_def) fun α hα => by
      obtain ⟨h4, h5, -⟩ := (hT _ _ _).1 hα
      exact .inl ((hC' α ((mem_sep).2 ⟨h4, h5⟩)).1 k hk)
    refine ⟨γ, (hΓ γ).2 ⟨hγ, h3.mono fun α hα => ?_⟩, ?_⟩
    · obtain ⟨h4, h5⟩ := (mem_sep).1 hα
      obtain ⟨h6, h7, -⟩ := (hT _ _ _).1 h4
      exact (mem_sep).2 ⟨(hT _ _ _).2 ⟨h6, h7, notMem_empty _⟩, h5⟩
    · obtain ⟨α, hα, -⟩ := h3 (lam μ fun _ => ∅) ((isFn_lam _).isFunc fun β hβ => by
        rw [app_lam hβ]; exact hO.trans empty_mem_omega hμ.2.1)
      obtain ⟨h4, h5⟩ := (mem_sep).1 hα
      exact h5 ▸ ((hT _ _ _).1 h4).2.2
  obtain ⟨i, hi, hinj⟩ : ζ ≼ᶜ Γ := (leC_total ζ Γ).resolve_right fun h => by
    obtain ⟨β, hβ, h3⟩ := hμ.bounded (F := fun x => x) ⟨ζ, hζ, h⟩ (.var 0) fun x hx => ((hΓ x).1 hx).1
    obtain ⟨γ, hγ, h4⟩ := h2 β hβ
    exact h4 (h3 γ hγ)
  refine ⟨lam ζ fun j => sep (T k ∅) fun α => app (app C α) k = app i j, fun j hj => ?_, fun j hj j' hj' α h3 h4 => ?_⟩
  · rw [app_lam hj]
    exact ⟨fun α hα => ((hT _ _ _).1 ((mem_sep).1 hα).1).1, ((hΓ _).1 (hi.app_mem hj)).2⟩
  · rw [app_lam hj] at h3
    rw [app_lam hj'] at h4
    exact hinj j j' hj hj' (((mem_sep).1 h3).2.symm.trans ((mem_sep).1 h4).2)

end ZFC

end SetModel
