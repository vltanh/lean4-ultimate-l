module

public import UltimateL.Basic.Determinacy.Extenders

/-!
# Bounded descriptions of satisfaction, finite sequences and ranks

The set of the finite sequences of elements of `Q`, the satisfaction relation of `Q` and the rank function on `Q` are described by bounded
formulas with these sets as parameters.

* `seqW_iff`: `SeqW ω Q F` says that `F` is the set of the finite sequences of elements of `Q`.
* `satW_iff`: `SatW` says that `S` is the satisfaction relation of `Q`, as a function on the codes of formulas.
* `rkW_iff`: `RkW Q r` says that `r` is the restriction of the rank function to the transitive set `Q`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- `t` is the finite sequence `s` followed by `x`. -/
def SnocW (o t s x : V) : Prop := ∃ k, k ∈ o ∧ IsFn s k ∧ (∀ p, p ∈ s → p ∈ t) ∧ opair k x ∈ t ∧ ∀ p, p ∈ t → p ∈ s ∨ p = opair k x

/-- `F` is the set of the finite sequences of elements of `Q`. -/
def SeqW (o Q F : V) : Prop := (∀ s, s ∈ F → ∃ k, k ∈ o ∧ IsFunc s k Q) ∧ (∃ e, e ∈ F ∧ ∀ p, p ∉ e) ∧ ∀ s, s ∈ F → ∀ x, x ∈ Q → ∃ t, t ∈ F ∧ SnocW o t s x

/-- `n₀, …, n₃` are the numbers `0, …, 3`. -/
def NumW (n₀ n₁ n₂ n₃ : V) : Prop := (∀ x, x ∉ n₀) ∧ n₁ = succ n₀ ∧ n₂ = succ n₁ ∧ n₃ = succ n₂

/-- `c` codes the pair of `i` and `j` with the tag `m`. -/
def TagW (m c i j : V) : Prop := ∃ t, t ∈ c ∧ ∃ p, p ∈ t ∧ p = opair i j ∧ c = opair m p

/-- One step of the satisfaction relation `S` of `Q`. -/
def StepW (n₀ n₁ n₂ n₃ o W Q F S c s : V) : Prop :=
  (∃ i, i ∈ W ∧ ∃ j, j ∈ W ∧ TagW n₀ c i j ∧ ∃ v, v ∈ Q ∧ v = app s i ∧ v = app s j) ∨
  (∃ i, i ∈ W ∧ ∃ j, j ∈ W ∧ TagW n₁ c i j ∧ app s i ∈ app s j) ∨
  (∃ i, i ∈ W ∧ ∃ j, j ∈ W ∧ TagW n₂ c i j ∧ (s ∈ app S i → s ∈ app S j)) ∨
  ∃ i, i ∈ W ∧ c = opair n₃ i ∧ ∀ x, x ∈ Q → ∃ t, t ∈ F ∧ SnocW o t s x ∧ t ∈ app S i

/-- `S` is the satisfaction relation of `Q`. -/
def SatW (n₀ n₁ n₂ n₃ o W Q F S : V) : Prop :=
  IsFn S W ∧ (∀ p, p ∈ S → ∀ t, t ∈ p → ∀ y, y ∈ t → ∀ c, c ∈ W → p = opair c y → ∀ s, s ∈ y → s ∈ F) ∧
    ∀ c, c ∈ W → ∀ s, s ∈ F → (s ∈ app S c ↔ StepW n₀ n₁ n₂ n₃ o W Q F S c s)

/-- `r` is the rank function on the transitive set `Q`. -/
def RkW (Q r : V) : Prop := IsFn r Q ∧ ∀ x, x ∈ Q → ∀ p, p ∈ r → ∀ t, t ∈ p → ∀ α, α ∈ t → p = opair x α →
  (∀ ζ, ζ ∈ α → ∀ ξ, ξ ∈ ζ → ξ ∈ α) ∧ (∀ y, y ∈ x → ∃ w, w ∈ α ∧ w = app r y) ∧ ∀ ξ, ξ ∈ α → ∃ y, y ∈ x ∧ (ξ ∈ app r y ∨ ξ = app r y)

variable {o t s x Q F S r : V}

theorem snocW_iff {M : V} (hs : s ∈ FinSeq M) : SnocW omega t s x ↔ t = snoc s x := by
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  have h1 : ∀ p, p ∈ snoc s x ↔ p ∈ s ∨ p = opair k x := fun p => by rw [snoc, hs.dom_eq]; simp
  constructor
  · rintro ⟨k', hk', h2, h3, h4, h5⟩
    obtain rfl : k' = k := by rw [← h2.dom_eq, hs.dom_eq]
    exact ext fun p => ⟨fun hp => (h1 p).2 (h5 p hp), fun hp => ((h1 p).1 hp).elim (h3 p) fun h => h ▸ h4⟩
  · rintro rfl
    exact ⟨k, hk, hs.isFn, fun p hp => (h1 p).2 (.inl hp), (h1 _).2 (.inr rfl), fun p hp => (h1 p).1 hp⟩

theorem seqW_iff : SeqW omega Q F ↔ F = FinSeq Q := by
  constructor
  · rintro ⟨h1, ⟨e, he, he'⟩, h3⟩
    obtain rfl := eq_empty_iff.2 he'
    refine ext fun s => ⟨fun hs => mem_FinSeq.2 (h1 s hs), fun hs => ?_⟩
    obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
    refine omega_induction (P := fun k => ∀ s, IsFunc s k Q → s ∈ F) (by prove_def) (fun s hs => ?_) (fun k hk ih s hs => ?_) hk s hs
    · rwa [show s = ∅ from eq_empty_iff.2 fun p hp => by
        obtain ⟨a, _, ha, -, -⟩ := mem_prod.1 (hs.1 p hp); exact notMem_empty a ha]
    · have h4 : IsFunc (rst s k) k Q := hs.rst fun i hi => mem_succ.2 (.inl hi)
      obtain ⟨t, ht, h5⟩ := h3 _ (ih _ h4) _ (hs.app_mem (mem_succ.2 (.inr rfl)))
      rw [snocW_iff (mem_FinSeq.2 ⟨k, hk, h4⟩)] at h5
      rwa [show s = snoc (rst s k) (app s k) from ?_, ← h5]
      refine hs.isFn.ext (isFunc_snoc h4 (hs.app_mem (mem_succ.2 (.inr rfl)))).isFn fun i hi => ?_
      rcases mem_succ.1 hi with hi | rfl
      · rw [app_snoc_of_mem h4 (hs.app_mem (mem_succ.2 (.inr rfl))) hi, hs.app_rst (fun i hi => mem_succ.2 (.inl hi)) hi]
      · rw [app_snoc_last h4 (hs.app_mem (mem_succ.2 (.inr rfl)))]
  · rintro rfl
    exact ⟨fun s hs => mem_FinSeq.1 hs, ⟨∅, empty_mem_FinSeq Q, notMem_empty⟩, fun s hs x hx => ⟨_, snoc_mem_FinSeq hs hx, (snocW_iff hs).2 rfl⟩⟩

theorem numW_iff {n₀ n₁ n₂ n₃ : V} : NumW n₀ n₁ n₂ n₃ ↔ n₀ = ∅ ∧ n₁ = succ ∅ ∧ n₂ = succ (succ ∅) ∧ n₃ = succ (succ (succ ∅)) := by
  constructor
  · rintro ⟨h1, rfl, rfl, rfl⟩
    obtain rfl := eq_empty_iff.2 h1
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨notMem_empty, rfl, rfl, rfl⟩

theorem tagW_iff {m c i j : V} : TagW m c i j ↔ c = opair m (opair i j) := by
  constructor
  · rintro ⟨_, _, _, _, rfl, h⟩; exact h
  · rintro rfl; exact ⟨upair m (opair i j), by simp [opair], _, by simp, rfl, rfl⟩

/-- The recursion for the satisfaction relation. -/
theorem mem_Sat_iff {c : V} : s ∈ Sat Q c ↔ s ∈ FinSeq Q ∧ ((∃ i j, c = opair ∅ (opair i j) ∧ app s i = app s j) ∨
    (∃ i j, c = opair (succ ∅) (opair i j) ∧ app s i ∈ app s j) ∨ (∃ a b, c = opair (succ (succ ∅)) (opair a b) ∧ (s ∈ Sat Q a → s ∈ Sat Q b)) ∨
    ∃ a, c = opair (succ (succ (succ ∅))) a ∧ ∀ x, x ∈ Q → snoc s x ∈ Sat Q a) := by
  rw [Sat, recT_eq, mem_sep, SatStep]
  refine and_congr_right fun _ => or_congr_right (or_congr_right (or_congr ?_ ?_))
  · refine exists_congr fun a => exists_congr fun b => and_congr_right ?_
    rintro rfl
    rw [app_lam mem_tc_opair_left, app_lam mem_tc_opair_right]; rfl
  · refine exists_congr fun a => and_congr_right ?_
    rintro rfl
    rw [app_lam mem_tc_opair]; rfl

theorem mem_W_of_opair {m a : V} (h : opair m a ∈ Vs (omega : V)) : a ∈ Vs (omega : V) := by
  have hT := isTrans_Vs (isOrd_omega (V := V))
  exact hT _ (hT _ h (upair m a) (by simp [opair])) _ (by simp)

theorem mem_W_of_opair_left {m a : V} (h : opair m a ∈ Vs (omega : V)) : m ∈ Vs (omega : V) := by
  have hT := isTrans_Vs (isOrd_omega (V := V))
  exact hT _ (hT _ h (upair m a) (by simp [opair])) _ (by simp)

theorem app_mem_of_trans {i : V} (hs : s ∈ FinSeq Q) (h0 : ∅ ∈ Q) : app s i ∈ Q := by
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  by_cases hi : i ∈ k
  · exact hs.app_mem hi
  · rwa [show app s i = ∅ from eq_empty_iff.2 fun z hz => by
      obtain ⟨y, hy, -⟩ := mem_app.1 hz; exact hi (opair_mem_prod.1 (hs.1 _ hy)).1]

theorem stepW_iff {c : V} (h0 : ∅ ∈ Q) (hc : c ∈ Vs (omega : V)) (hs : s ∈ FinSeq Q) (hS : ∀ a, a ∈ tc c → app S a = Sat Q a) :
    StepW ∅ (succ ∅) (succ (succ ∅)) (succ (succ (succ ∅))) omega (Vs omega) Q (FinSeq Q) S c s ↔ s ∈ Sat Q c := by
  rw [mem_Sat_iff, and_iff_right hs, StepW]
  simp only [tagW_iff]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · constructor
    · rintro ⟨i, -, j, -, h1, v, -, h2, h3⟩; exact ⟨i, j, h1, h2.symm.trans h3⟩
    · rintro ⟨i, j, rfl, h1⟩
      have h2 := mem_W_of_opair hc
      exact ⟨i, mem_W_of_opair_left h2, j, mem_W_of_opair h2, rfl, _, app_mem_of_trans hs h0, rfl, h1⟩
  · constructor
    · rintro ⟨i, -, j, -, h1, h2⟩; exact ⟨i, j, h1, h2⟩
    · rintro ⟨i, j, rfl, h1⟩
      have h2 := mem_W_of_opair hc
      exact ⟨i, mem_W_of_opair_left h2, j, mem_W_of_opair h2, rfl, h1⟩
  · constructor
    · rintro ⟨i, -, j, -, rfl, h2⟩
      rw [hS _ mem_tc_opair_left, hS _ mem_tc_opair_right] at h2
      exact ⟨i, j, rfl, h2⟩
    · rintro ⟨i, j, rfl, h1⟩
      have h2 := mem_W_of_opair hc
      refine ⟨i, mem_W_of_opair_left h2, j, mem_W_of_opair h2, rfl, ?_⟩
      rwa [hS _ mem_tc_opair_left, hS _ mem_tc_opair_right]
  · constructor
    · rintro ⟨i, -, rfl, h2⟩
      refine ⟨i, rfl, fun x hx => ?_⟩
      obtain ⟨t, -, h3, h4⟩ := h2 x hx
      rw [hS _ mem_tc_opair] at h4
      exact (snocW_iff hs).1 h3 ▸ h4
    · rintro ⟨i, rfl, h1⟩
      refine ⟨i, mem_W_of_opair hc, rfl, fun x hx => ⟨_, snoc_mem_FinSeq hs hx, (snocW_iff hs).2 rfl, ?_⟩⟩
      rw [hS _ mem_tc_opair]; exact h1 x hx

theorem satW_iff (h0 : ∅ ∈ Q) : SatW ∅ (succ ∅) (succ (succ ∅)) (succ (succ (succ ∅))) omega (Vs omega) Q (FinSeq Q) S ↔ S = lam (Vs omega) (Sat Q) := by
  have hT := isTrans_Vs (isOrd_omega (V := V))
  have hsub : ∀ {c a : V}, c ∈ Vs (omega : V) → a ∈ tc c → a ∈ Vs (omega : V) := fun hc ha => tc_subset hT (fun z hz => hT _ hc z hz) _ ha
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine h1.ext (isFn_lam _) fun c hc => ?_
    rw [app_lam hc]
    refine (mem_induction (P := fun c => c ∈ Vs (omega : V) → app S c = Sat Q c ∧ ∀ a, a ∈ tc c → app S a = Sat Q a) (by prove_def)
      (fun c ih hc => ?_) c hc).1
    have h4 : ∀ a, a ∈ tc c → app S a = Sat Q a := fun a ha => by
      rcases mem_tc.1 ha with ha | ⟨y, hy, ha⟩
      · exact (ih a ha (hT _ hc _ ha)).1
      · exact (ih y hy (hT _ hc _ hy)).2 a ha
    refine ⟨ext fun s => ⟨fun hs => ?_, fun hs => ?_⟩, h4⟩
    · have h5 := h2 _ (h1.opair_app_mem hc) (upair c (app S c)) (by simp [opair]) _ (by simp) c hc rfl s hs
      exact (stepW_iff h0 hc h5 h4).1 ((h3 c hc s h5).1 hs)
    · have h5 := Sat_subset _ _ s hs
      exact (h3 c hc s h5).2 ((stepW_iff h0 hc h5 h4).2 hs)
  · rintro rfl
    refine ⟨isFn_lam _, ?_, fun c hc s hs => ?_⟩
    · rintro p hp - - y - c hc rfl s hs
      obtain ⟨c', hc', h4⟩ := (mem_lam).1 hp
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h4
      exact Sat_subset _ _ s hs
    · rw [app_lam hc, stepW_iff h0 hc hs fun a ha => app_lam (hsub hc ha)]

theorem rkW_iff (hQ : IsTrans Q) : RkW Q r ↔ r = lam Q rk := by
  constructor
  · rintro ⟨h1, h2⟩
    refine h1.ext (isFn_lam _) fun x hx => ?_
    rw [app_lam hx]
    refine mem_induction (P := fun x => x ∈ Q → app r x = rk x) (by prove_def) (fun x ih hx => ?_) x hx
    obtain ⟨h3, h4, h5⟩ := h2 x hx _ (h1.opair_app_mem hx) (upair x (app r x)) (by simp [opair]) _ (by simp) rfl
    refine ext fun ξ => ⟨fun hξ => ?_, fun hξ => ?_⟩
    · obtain ⟨y, hy, h6⟩ := h5 ξ hξ
      rw [ih y hy (hQ x hx y hy)] at h6
      exact mem_rk.2 ⟨y, hy, mem_succ.2 h6⟩
    · obtain ⟨y, hy, h6⟩ := mem_rk.1 hξ
      obtain ⟨_, h7, rfl⟩ := h4 y hy
      rw [ih y hy (hQ x hx y hy)] at h7
      rcases mem_succ.1 h6 with h6 | rfl
      · exact h3 _ h7 _ h6
      · exact h7
  · rintro rfl
    refine ⟨isFn_lam _, ?_⟩
    rintro x hx p hp - - α - rfl
    obtain ⟨x', -, h4⟩ := (mem_lam).1 hp
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h4
    refine ⟨fun ζ hζ ξ hξ => (isOrd_rk x).1 ζ hζ ξ hξ, fun y hy => ?_, fun ξ hξ => ?_⟩
    · exact ⟨_, rk_mem hy, (app_lam (hQ x hx y hy)).symm⟩
    · obtain ⟨y, hy, h5⟩ := mem_rk.1 hξ
      exact ⟨y, hy, by rw [app_lam (hQ x hx y hy)]; exact mem_succ.1 h5⟩

end Defs

namespace D0

variable {n : ℕ} {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄)
  (h₅ : Vr f₅) (h₆ : Vr f₆) (h₇ : Vr f₇) (h₈ : Vr f₈) (h₉ : Vr f₉) (h₁₀ : Vr f₁₀)

include h₀ h₁ h₂ in
theorem snocW (h₃ : Vr f₃) : D0 fun A c => SnocW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) := by
  unfold SetModel.SnocW
  exact .bex h₀ (.and (.isFn h₂.init ⟨_, fun _ _ => rfl⟩) (.and (.subset h₂.init h₁.init) (.and (.opairMem h₁.init ⟨_, fun _ _ => rfl⟩ h₃.init)
    (.ball h₁.init (.or (.mem ⟨_, fun _ _ => rfl⟩ h₂.init.init) (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ h₃.init.init))))))

include h₀ h₁ h₂ in
theorem seqW : D0 fun A c => SeqW (f₀ A c) (f₁ A c) (f₂ A c) := by
  unfold SetModel.SeqW
  exact .and (.ball h₂ (.bex h₀.init (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ h₁.init.init)))
    (.and (.bex h₂ (.isEmpty ⟨_, fun _ _ => rfl⟩)) (.ball h₂ (.ball h₁.init (.bex h₂.init.init
      (.snocW h₀.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))

include h₀ h₁ h₂ in
theorem numW (h₃ : Vr f₃) : D0 fun A c => NumW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) := by
  unfold SetModel.NumW
  exact .and (.isEmpty h₀) (.and (.isSucc h₁ h₀) (.and (.isSucc h₂ h₁) (.isSucc h₃ h₂)))

include h₀ h₁ h₂ in
theorem tagW (h₃ : Vr f₃) : D0 fun A c => TagW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) := by
  unfold SetModel.TagW
  exact .bex h₁ (.bex ⟨_, fun _ _ => rfl⟩ (.and (.isOpair ⟨_, fun _ _ => rfl⟩ h₂.init.init h₃.init.init)
    (.isOpair h₁.init.init h₀.init.init ⟨_, fun _ _ => rfl⟩)))

include h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ in
theorem stepW : D0 fun A c => StepW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) (f₈ A c) (f₉ A c) (f₁₀ A c) := by
  unfold SetModel.StepW
  refine .or (.bex h₅ (.bex h₅.init (.and (.tagW h₀.init.init h₉.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.bex h₆.init.init
      (.and (.eqApp h₁₀.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.eqApp h₁₀.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))
    (.or (.bex h₅ (.bex h₅.init (.and (.tagW h₁.init.init h₉.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (.appMemApp h₁₀.init.init ⟨_, fun _ _ => rfl⟩ h₁₀.init.init ⟨_, fun _ _ => rfl⟩))))
    (.or (.bex h₅ (.bex h₅.init (.and (.tagW h₂.init.init h₉.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (.imp (.memApp h₈.init.init ⟨_, fun _ _ => rfl⟩ h₁₀.init.init) (.memApp h₈.init.init ⟨_, fun _ _ => rfl⟩ h₁₀.init.init)))))
    (.bex h₅ (.and (.isOpair h₉.init h₃.init ⟨_, fun _ _ => rfl⟩) (.ball h₆.init (.bex h₇.init.init
      (.and (.snocW h₄.init.init.init ⟨_, fun _ _ => rfl⟩ h₁₀.init.init.init ⟨_, fun _ _ => rfl⟩)
        (.memApp h₈.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))))

include h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ in
theorem satW : D0 fun A c => SatW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) (f₈ A c) := by
  unfold SetModel.SatW
  exact .and (.isFn h₈ h₅) (.and (.ball h₈ (.ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩ (.ball h₅.init.init.init
      (.imp (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.ball ⟨_, fun _ _ => rfl⟩ (.mem ⟨_, fun _ _ => rfl⟩ h₇.init.init.init.init.init)))))))
    (.ball h₅ (.ball h₇.init (.iff (.memApp h₈.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (.stepW h₀.init.init h₁.init.init h₂.init.init h₃.init.init h₄.init.init h₅.init.init h₆.init.init h₇.init.init h₈.init.init
        ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))

include h₀ h₁ in
theorem rkW : D0 fun A c => RkW (f₀ A c) (f₁ A c) := by
  unfold SetModel.RkW
  exact .and (.isFn h₁ h₀) (.ball h₀ (.ball h₁.init (.ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩
    (.imp (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.and
      (.ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩ (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
      (.and (.ball ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.eqApp h₁.init.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
        (.ball ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.or (.memApp h₁.init.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
          (.eqApp h₁.init.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))))))))

end D0

end SetModel
