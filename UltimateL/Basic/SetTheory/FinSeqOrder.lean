module

public import UltimateL.Basic.SetTheory.UniformTerms

/-!
# The well-order of the finite sequences of ordinals

Finite sequences of ordinals are ordered by length, and sequences of the same length lexicographically (`SeqLt`). Everything is proved in ZF.

* `exists_seqLeast`, `leastSeq_mem`: a nonempty set `A` of finite sequences of elements of an ordinal has a least element `leastSeq A`. It is
  definable from `A`.
* `seqR κ`, `isWellOn_seqR`: the order as a set of pairs, a well-order of `FinSeq κ`.
* `seqIso κ`, `seqOrd κ`: the isomorphism of `FinSeq κ` with an ordinal (`isOrd_seqOrd`, `isFunc_seqIso`, `seqIso_mem_iff`, `seqIso_inj`, `exists_seqIso_eq`).
* `FinSeq_leC_ord`: for an infinite ordinal `κ` there is an injection of `FinSeq κ` into `κ`. So `seqOrd κ` injects into `κ` (`seqOrd_leC`).

`leastSeq`, `seqR`, `seqIso` and `seqOrd` are defined by the same formulas in all models of ZF.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The order -/

/-- `s` is shorter than `t`, or they have the same length and `s` is smaller at the first place where they differ. -/
def SeqLt (s t : V) : Prop := dom s ∈ dom t ∨ (dom s = dom t ∧ ∃ k, k ∈ dom s ∧ rst s k = rst t k ∧ app s k ∈ app t k)

@[defn] protected theorem DP.seqLt {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => SeqLt (f c) (g c) := by
  unfold SeqLt; prove_def

variable {κ s t r A : V}

theorem seqLt_irrefl (s : V) : ¬ SeqLt s s := by
  rintro (h | ⟨-, k, hk, -, h⟩)
  · exact mem_irrefl _ h
  · exact mem_irrefl _ h

/-- Two finite sequences of the same length that differ have a first difference. -/
theorem exists_first_diff {X : V} (hs : s ∈ FinSeq X) (ht : t ∈ FinSeq X) (hd : dom s = dom t) (hne : s ≠ t) :
    ∃ k, k ∈ dom s ∧ rst s k = rst t k ∧ app s k ≠ app t k := by
  obtain ⟨hm, hsf⟩ := mem_FinSeq_dom hs
  obtain ⟨-, htf⟩ := mem_FinSeq_dom ht
  have hmo := isOrd_of_mem_omega hm
  have h1 : ∃ k, k ∈ dom s ∧ app s k ≠ app t k := by
    by_contra h; push Not at h
    exact hne (hsf.ext (hd ▸ htf) h)
  obtain ⟨k₀, hk₀, h0⟩ := h1
  obtain ⟨k, -, ⟨hk, h2⟩, h3⟩ := (hmo.mem hk₀).exists_least (P := fun k => k ∈ dom s ∧ app s k ≠ app t k) ⟨hk₀, h0⟩
  have hks : k ⊆ dom s := hmo.1 k hk
  refine ⟨k, hk, (hsf.isFn.rst hks).ext (htf.isFn.rst (hd ▸ hks)) fun i hi => ?_, h2⟩
  rw [hsf.isFn.app_rst hks hi, htf.isFn.app_rst (hd ▸ hks) hi]
  by_contra h
  exact h3 i hi ⟨hks i hi, h⟩

theorem seqLt_trichotomy (hκ : IsOrd κ) (hs : s ∈ FinSeq κ) (ht : t ∈ FinSeq κ) : SeqLt s t ∨ s = t ∨ SeqLt t s := by
  obtain ⟨hm, hsf⟩ := mem_FinSeq_dom hs
  obtain ⟨hm', htf⟩ := mem_FinSeq_dom ht
  rcases (isOrd_of_mem_omega hm).trichotomy (isOrd_of_mem_omega hm') with h | h | h
  · exact .inl (.inl h)
  · by_cases he : s = t
    · exact .inr (.inl he)
    · obtain ⟨k, hk, h1, h2⟩ := exists_first_diff hs ht h he
      rcases (hκ.mem (hsf.app_mem hk)).trichotomy (hκ.mem (htf.app_mem (h ▸ hk))) with h3 | h3 | h3
      · exact .inl (.inr ⟨h, k, hk, h1, h3⟩)
      · exact (h2 h3).elim
      · exact .inr (.inr (.inr ⟨h.symm, k, h ▸ hk, h1.symm, h3⟩))
  · exact .inr (.inr (.inl h))

theorem SeqLt.trans (hκ : IsOrd κ) (hr : r ∈ FinSeq κ) (hs : s ∈ FinSeq κ) (ht : t ∈ FinSeq κ) (h : SeqLt r s) (h' : SeqLt s t) : SeqLt r t := by
  obtain ⟨hr1, hrf⟩ := mem_FinSeq_dom hr
  obtain ⟨hs1, hsf⟩ := mem_FinSeq_dom hs
  obtain ⟨ht1, htf⟩ := mem_FinSeq_dom ht
  rcases h with h | ⟨h, k, hk, h1, h2⟩
  · rcases h' with h' | ⟨h', -⟩
    · exact .inl ((isOrd_of_mem_omega ht1).1 _ h' _ h)
    · exact .inl (h' ▸ h)
  rcases h' with h' | ⟨h', l, hl, h3, h4⟩
  · exact .inl (h ▸ h')
  have hmo := isOrd_of_mem_omega hr1
  rw [← h] at hl
  refine .inr ⟨h.trans h', ?_⟩
  have hsf' : IsFn s (dom r) := h ▸ hsf.isFn
  have htf' : IsFn t (dom r) := (h.trans h') ▸ htf.isFn
  rcases (hmo.mem hk).trichotomy (hmo.mem hl) with h5 | h5 | h5
  · obtain ⟨h6, h7⟩ := rst_eq_of_mem hsf' htf' (hmo.1 l hl) h5 ((hmo.mem hl).1 k h5) h3
    exact ⟨k, hk, h1.trans h6, h7 ▸ h2⟩
  · subst h5
    exact ⟨k, hk, h1.trans h3, (hκ.mem (htf.app_mem ((h.trans h') ▸ hk))).1 _ h4 _ h2⟩
  · obtain ⟨h6, h7⟩ := rst_eq_of_mem hrf.isFn hsf' (hmo.1 k hk) h5 ((hmo.mem hk).1 l h5) h1
    exact ⟨l, hl, h6.trans h3, h7 ▸ h4⟩

/-! ### Least elements -/

/-- **A nonempty set of finite sequences of ordinals has a least element.** -/
theorem exists_seqLeast (hκ : IsOrd κ) (hA : A ⊆ FinSeq κ) (hne : ∃ s, s ∈ A) : ∃ s, s ∈ A ∧ ∀ t, t ∈ A → t = s ∨ SeqLt s t := by
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨m, -, ⟨s₁, hs₁, rfl⟩, hmin⟩ := (isOrd_of_mem_omega (mem_FinSeq_dom (hA _ hs₀)).1).exists_least (P := fun m => ∃ s, s ∈ A ∧ dom s = m) ⟨s₀, hs₀, rfl⟩
  have hm := (mem_FinSeq_dom (hA _ hs₁)).1
  have hmo := isOrd_of_mem_omega hm
  have hf : ∀ {s}, s ∈ A → dom s = dom s₁ → IsFunc s (dom s₁) κ := fun h h1 => h1 ▸ (mem_FinSeq_dom (hA _ h)).2
  have key : ∀ i, i ∈ (omega : V) → i ⊆ dom s₁ → ∃ s, (s ∈ A ∧ dom s = dom s₁) ∧ ∀ t, t ∈ A → dom t = dom s₁ → rst t i = rst s i ∨ ∃ k, k ∈ i ∧ rst s k = rst t k ∧ app s k ∈ app t k := by
    refine fun i hi => omega_induction (P := fun i => i ⊆ dom s₁ → ∃ s, (s ∈ A ∧ dom s = dom s₁) ∧ ∀ t, t ∈ A → dom t = dom s₁ → rst t i = rst s i ∨
      ∃ k, k ∈ i ∧ rst s k = rst t k ∧ app s k ∈ app t k) (by prove_def) (fun _ => ⟨s₁, ⟨hs₁, rfl⟩, fun t _ _ => .inl (by rw [rst_empty, rst_empty])⟩) (fun i hi ih h1 => ?_) hi
    have him : i ∈ dom s₁ := h1 i (by simp)
    have hio := isOrd_of_mem_omega hi
    have him' : i ⊆ dom s₁ := fun z hz => h1 z (mem_succ.2 (.inl hz))
    obtain ⟨s₂, ⟨h2, h2'⟩, h3⟩ := ih him'
    obtain ⟨ξ, hξ, ⟨s, h4, h4', h5, rfl⟩, h6⟩ := (hκ.mem ((hf h2 h2').app_mem him)).exists_least (P := fun ξ => ∃ s, s ∈ A ∧ dom s = dom s₁ ∧ rst s i = rst s₂ i ∧ app s i = ξ) ⟨s₂, h2, h2', rfl, rfl⟩
    refine ⟨s, ⟨h4, h4'⟩, fun t ht ht' => ?_⟩
    rcases h3 t ht ht' with h7 | ⟨k, hk, h7, h8⟩
    · rcases (hκ.mem ((hf ht ht').app_mem him)).trichotomy hξ with h9 | h9 | h9
      · exact (h6 _ h9 ⟨t, ht, ht', h7, rfl⟩).elim
      · refine .inl (((hf ht ht').rst h1).ext ((hf h4 h4').rst h1) fun u hu => ?_)
        rw [(hf ht ht').app_rst h1 hu, (hf h4 h4').app_rst h1 hu]
        rcases mem_succ.1 hu with hu | rfl
        · rw [← (hf ht ht').app_rst him' hu, h7, ← h5, (hf h4 h4').app_rst him' hu]
        · exact h9
      · exact .inr ⟨i, by simp, h5.trans h7.symm, h9⟩
    · obtain ⟨h9, h10⟩ := rst_eq_of_mem (hf h4 h4').isFn (hf h2 h2').isFn him' hk (hio.1 k hk) h5
      exact .inr ⟨k, mem_succ.2 (.inl hk), h9.trans h7, h10 ▸ h8⟩
  obtain ⟨s, ⟨h1, h1'⟩, h2⟩ := key _ hm (Subset.refl _)
  refine ⟨s, h1, fun t ht => ?_⟩
  have hto := isOrd_of_mem_omega (mem_FinSeq_dom (hA _ ht)).1
  rcases hto.trichotomy hmo with h3 | h3 | h3
  · exact (hmin _ h3 ⟨t, ht, rfl⟩).elim
  · rcases h2 t ht h3 with h4 | ⟨k, hk, h4, h5⟩
    · rw [(hf ht h3).rst_self, (hf h1 h1').rst_self] at h4; exact .inl h4
    · exact .inr (.inr ⟨h1'.trans h3.symm, k, h1' ▸ hk, h4, h5⟩)
  · exact .inr (.inl (h1' ▸ h3))

/-- The least element of a nonempty set of finite sequences of ordinals. -/
noncomputable def leastSeq (A : V) : V := sUnion (sep A fun s => ∀ t, t ∈ A → t = s ∨ SeqLt s t)

@[defn] protected theorem DT.leastSeq {f : (Fin n → V) → V} (hf : DT f) : DT fun c => leastSeq (f c) := by unfold SetModel.leastSeq; prove_def

theorem leastSeq_eq (hκ : IsOrd κ) (hA : A ⊆ FinSeq κ) (hs : s ∈ A) (h : ∀ t, t ∈ A → t = s ∨ SeqLt s t) : leastSeq A = s := by
  have h1 : ∀ z, z ∈ sep A (fun s => ∀ t, t ∈ A → t = s ∨ SeqLt s t) ↔ z = s := fun z => by
    rw [mem_sep]
    refine ⟨fun ⟨hz, h2⟩ => ?_, fun hz => hz ▸ ⟨hs, h⟩⟩
    rcases h z hz with h3 | h3
    · exact h3
    · rcases h2 s hs with h4 | h4
      · exact h4.symm
      · exact (seqLt_irrefl s (h3.trans hκ (hA _ hs) (hA _ hz) (hA _ hs) h4)).elim
  refine ext fun x => ?_
  rw [leastSeq, mem_sUnion]
  exact ⟨fun ⟨z, hz, hx⟩ => (h1 z).1 hz ▸ hx, fun hx => ⟨s, (h1 s).2 rfl, hx⟩⟩

theorem leastSeq_spec (hκ : IsOrd κ) (hA : A ⊆ FinSeq κ) (hne : ∃ s, s ∈ A) : leastSeq A ∈ A ∧ ∀ t, t ∈ A → t = leastSeq A ∨ SeqLt (leastSeq A) t := by
  obtain ⟨s, hs, h⟩ := exists_seqLeast hκ hA hne
  rw [leastSeq_eq hκ hA hs h]; exact ⟨hs, h⟩

theorem leastSeq_mem (hκ : IsOrd κ) (hA : A ⊆ FinSeq κ) (hne : A ≠ ∅) : leastSeq A ∈ A := (leastSeq_spec hκ hA (nonempty_iff.1 hne)).1

/-! ### The isomorphism with an ordinal -/

/-- The order `SeqLt` on `FinSeq κ`, as a set of pairs. -/
noncomputable def seqR (κ : V) : V := sep (prod (FinSeq κ) (FinSeq κ)) fun p => SeqLt (pfst p) (psnd p)

@[defn] protected theorem DT.seqR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => seqR (f c) := by unfold SetModel.seqR; prove_def

theorem opair_mem_seqR : opair s t ∈ seqR κ ↔ s ∈ FinSeq κ ∧ t ∈ FinSeq κ ∧ SeqLt s t := by
  rw [seqR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, and_assoc]

theorem isWellOn_seqR (hκ : IsOrd κ) : IsWellOn (seqR κ) (FinSeq κ) := by
  refine ⟨fun x hx y hy z hz h1 h2 => ?_, fun x hx y hy => ?_, fun B hB hne => ?_⟩
  · exact opair_mem_seqR.2 ⟨hx, hz, (opair_mem_seqR.1 h1).2.2.trans hκ hx hy hz (opair_mem_seqR.1 h2).2.2⟩
  · exact (seqLt_trichotomy hκ hx hy).imp (fun h => opair_mem_seqR.2 ⟨hx, hy, h⟩) fun h => h.imp_right fun h => opair_mem_seqR.2 ⟨hy, hx, h⟩
  · obtain ⟨s, hs, h⟩ := exists_seqLeast hκ hB hne
    refine ⟨s, hs, fun t ht h1 => ?_⟩
    have h1 := (opair_mem_seqR.1 h1).2.2
    rcases h t ht with rfl | h2
    · exact seqLt_irrefl _ h1
    · exact seqLt_irrefl _ (h2.trans hκ (hB _ hs) (hB _ ht) (hB _ hs) h1)

/-- The isomorphism of `FinSeq κ` with an ordinal. -/
noncomputable def seqIso (κ : V) : V := wrk (seqR κ) (FinSeq κ)

@[defn] protected theorem DT.seqIso {f : (Fin n → V) → V} (hf : DT f) : DT fun c => seqIso (f c) := by unfold SetModel.seqIso; prove_def

/-- The order type of `FinSeq κ`. -/
noncomputable def seqOrd (κ : V) : V := ran (seqIso κ)

@[defn] protected theorem DT.seqOrd {f : (Fin n → V) → V} (hf : DT f) : DT fun c => seqOrd (f c) := by unfold SetModel.seqOrd; prove_def

theorem isOrd_seqOrd (hκ : IsOrd κ) : IsOrd (seqOrd κ) := (isWellOn_seqR hκ).isOrd_ran_wrk

theorem isFunc_seqIso (hκ : IsOrd κ) : IsFunc (seqIso κ) (FinSeq κ) (seqOrd κ) := (isWellOn_seqR hκ).isFunc_wrk

theorem seqIso_mem_iff (hκ : IsOrd κ) (hs : s ∈ FinSeq κ) (ht : t ∈ FinSeq κ) : app (seqIso κ) s ∈ app (seqIso κ) t ↔ SeqLt s t := by
  rw [seqIso, (isWellOn_seqR hκ).wrk_mem_iff hs ht, opair_mem_seqR]
  exact ⟨fun h => h.2.2, fun h => ⟨hs, ht, h⟩⟩

theorem seqIso_inj (hκ : IsOrd κ) (hs : s ∈ FinSeq κ) (ht : t ∈ FinSeq κ) (h : app (seqIso κ) s = app (seqIso κ) t) : s = t :=
  (isWellOn_seqR hκ).wrk_inj hs ht h

theorem exists_seqIso_eq (hκ : IsOrd κ) {ξ : V} (hξ : ξ ∈ seqOrd κ) : ∃ s, s ∈ FinSeq κ ∧ app (seqIso κ) s = ξ := by
  obtain ⟨s, hs⟩ := mem_ran.1 hξ
  have h1 := (opair_mem_prod.1 ((isFunc_seqIso hκ).1 _ hs)).1
  exact ⟨s, h1, (((isFunc_seqIso hκ).opair_mem_iff h1).1 hs).symm⟩

/-! ### The cardinality of the set of finite sequences -/

/-- **An infinite ordinal `κ` has `|κ|` finite sequences.** -/
theorem FinSeq_leC_ord (hκ : IsOrd κ) (hω : omega ⊆ κ) : FinSeq κ ≼ᶜ κ := by
  obtain ⟨p, hp, hinj⟩ := square_leC_ord hκ hω
  -- the code of the first `k` elements of `s`
  let E : V → V → V := fun s k => natRec ∅ (fun i r => app p (opair r (app s i))) k
  have hE : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => E (f c) (g c) := fun hf hg => by prove_def
  have hE0 : ∀ s, E s ∅ = ∅ := fun s => natRec_empty (by prove_def)
  have hEs : ∀ s {k}, k ∈ (omega : V) → E s (succ k) = app p (opair (E s k) (app s k)) := fun s k hk => natRec_succ (by prove_def) hk
  have hsub : ∀ {k d : V}, succ k ⊆ d → k ⊆ d ∧ k ∈ d := fun h => ⟨fun z hz => h z (mem_succ.2 (.inl hz)), h _ (by simp)⟩
  have hm : ∀ s, s ∈ FinSeq κ → ∀ k, k ∈ (omega : V) → k ⊆ dom s → E s k ∈ κ := fun s hs k hk => by
    refine omega_induction (P := fun k => k ⊆ dom s → E s k ∈ κ) (by prove_def) (fun _ => by rw [hE0]; exact hω _ empty_mem_omega) (fun k hk ih h => ?_) hk
    rw [hEs s hk]
    exact hp.app_mem (opair_mem_prod.2 ⟨ih (hsub h).1, (mem_FinSeq_dom hs).2.app_mem (hsub h).2⟩)
  have key : ∀ s, s ∈ FinSeq κ → ∀ t, t ∈ FinSeq κ → ∀ k, k ∈ (omega : V) → k ⊆ dom s → k ⊆ dom t → E s k = E t k → ∀ i, i ∈ k → app s i = app t i := fun s hs t ht k hk => by
    refine omega_induction (P := fun k => k ⊆ dom s → k ⊆ dom t → E s k = E t k → ∀ i, i ∈ k → app s i = app t i) (by prove_def)
      (fun _ _ _ i hi => (notMem_empty i hi).elim) (fun k hk ih hks hkt h => ?_) hk
    obtain ⟨hks, hks'⟩ := hsub hks
    obtain ⟨hkt, hkt'⟩ := hsub hkt
    rw [hEs s hk, hEs t hk] at h
    obtain ⟨h1, h2⟩ := opair_inj.1 (hinj _ _ (opair_mem_prod.2 ⟨hm s hs k hk hks, (mem_FinSeq_dom hs).2.app_mem hks'⟩)
      (opair_mem_prod.2 ⟨hm t ht k hk hkt, (mem_FinSeq_dom ht).2.app_mem hkt'⟩) h)
    exact fun i hi => (mem_succ.1 hi).elim (ih hks hkt h1 i) (· ▸ h2)
  refine LeC.trans (leC_of (F := fun s => opair (dom s) (E s (dom s))) (fun s hs => ?_) fun s t hs ht h => ?_) (square_leC_ord hκ hω)
  · have h1 := (mem_FinSeq_dom hs).1
    exact opair_mem_prod.2 ⟨hω _ h1, hm s hs _ h1 (Subset.refl _)⟩
  · obtain ⟨h1, h2⟩ := opair_inj.1 h
    have h3 := (mem_FinSeq_dom hs).2
    exact h3.ext (h1 ▸ (mem_FinSeq_dom ht).2) (key s hs t ht _ (mem_FinSeq_dom hs).1 (Subset.refl _) (h1 ▸ Subset.refl _) (by rw [h2, h1]))

/-- The order type of `FinSeq κ` injects into `κ`, for an infinite ordinal `κ`. -/
theorem seqOrd_leC (hκ : IsOrd κ) (hω : omega ⊆ κ) : seqOrd κ ≼ᶜ κ :=
  .trans (leC_of_bij (F := fun s => app (seqIso κ) s) (fun _ => exists_seqIso_eq hκ) fun _ _ => seqIso_inj hκ) (FinSeq_leC_ord hκ hω)

/-! ### Uniform definitions -/

section Uniform

variable {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.seqLt (hf : UT f) (hg : UT g) : UP fun A c => SeqLt (f A c) (g A c) := by unfold SeqLt; prove_up

@[defnu] protected theorem UT.leastSeq (hf : UT f) : UT fun A c => leastSeq (f A c) := by unfold SetModel.leastSeq; prove_up

@[defnu] protected theorem UT.seqR (hf : UT f) : UT fun A c => seqR (f A c) := by unfold SetModel.seqR; prove_up

@[defnu] protected theorem UT.seqIso (hf : UT f) : UT fun A c => seqIso (f A c) := by unfold SetModel.seqIso; prove_up

@[defnu] protected theorem UT.seqOrd (hf : UT f) : UT fun A c => seqOrd (f A c) := by unfold SetModel.seqOrd; prove_up

end Uniform

end SetModel
