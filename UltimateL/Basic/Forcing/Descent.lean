module

public import UltimateL.Basic.Forcing.LevyCollapse
public import UltimateL.Basic.SetTheory.Hessenberg
public import UltimateL.Basic.UniversallyBaire.Trees

/-!
# The descent of a forcing notion along a coordinate of the Levy collapse

Let `f` enumerate the conditions of `𝕋` along the ordinal `γ`. A condition `p` of `Col(ω, <δ)`, with `γ < δ`, gives the sequence
`f (p (γ, 0)), f (p (γ, 1)), …`, up to the first `n` for which `p (γ, n)` is undefined. The descent of `p` starts at a condition `r₀` and
moves to each term of this sequence that is below the condition reached so far. The condition `D p` that it ends at decreases as `p`
grows, and for every condition `s` below `D p` one can add values to `p` so that the descent ends below `s` (`exists_descent`).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

namespace Descent

/-- `F` is the descent in `(P, R)` from `r₀` along the values `f (p (γ, 0)), f (p (γ, 1)), …`. -/
def IsDesc (P R f γ r₀ p F : V) : Prop := IsFn F omega ∧ app F ∅ = r₀ ∧ ∀ n, n ∈ (omega : V) →
  (Le P R (app f (app p (opair γ n))) (app F n) ∧ app F (succ n) = app f (app p (opair γ n))) ∨
  (¬ Le P R (app f (app p (opair γ n))) (app F n) ∧ app F (succ n) = app F n)

@[defn] protected theorem DP.isDesc {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) : DP fun c => IsDesc (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by
  unfold IsDesc; prove_def

/-- `m` is the least natural number for which `p (γ, m)` is undefined. -/
def IsGap (γ p m : V) : Prop := m ∈ (omega : V) ∧ (∀ v, opair (opair γ m) v ∉ p) ∧ ∀ j, j ∈ m → ∃ v, opair (opair γ j) v ∈ p

@[defn] protected theorem DP.isGap {n : ℕ} {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DP fun c => IsGap (f₁ c) (f₂ c) (f₃ c) := by
  unfold IsGap; prove_def

variable {𝕋 : ForcingNotion V} {f γ δ r₀ p q F F' m n v : V}

open Classical in
theorem exists_isDesc (P R f γ r₀ p : V) : ∃ F, IsDesc P R f γ r₀ p F := by
  obtain ⟨F, hF, h0, hs⟩ := exists_rec_omega r₀
    (T := fun n x => if Le P R (app f (app p (opair γ n))) x then app f (app p (opair γ n)) else x) (by prove_def)
  refine ⟨F, hF, h0, fun n hn => ?_⟩
  rw [hs n hn]
  by_cases h : Le P R (app f (app p (opair γ n))) (app F n)
  · exact .inl ⟨h, ite_eq_left h⟩
  · exact .inr ⟨h, ite_eq_right h⟩

theorem IsDesc.mem (h : IsDesc 𝕋.P 𝕋.R f γ r₀ p F) (hr₀ : r₀ ∈ 𝕋.P) (hn : n ∈ (omega : V)) : app F n ∈ 𝕋.P := by
  refine omega_induction (P := fun n => app F n ∈ 𝕋.P) (by prove_def) (by rw [h.2.1]; exact hr₀) (fun n hn ih => ?_) hn
  rcases h.2.2 n hn with h1 | h1
  · rw [h1.2]; exact h1.1.1
  · rw [h1.2]; exact ih

theorem IsDesc.anti (h : IsDesc 𝕋.P 𝕋.R f γ r₀ p F) (hr₀ : r₀ ∈ 𝕋.P) (hn : n ∈ (omega : V)) :
    ∀ m, m ∈ succ n → Le 𝕋.P 𝕋.R (app F n) (app F m) := by
  refine omega_induction (P := fun n => ∀ m, m ∈ succ n → Le 𝕋.P 𝕋.R (app F n) (app F m)) (by prove_def) (fun m hm => ?_) (fun n hn ih m hm => ?_) hn
  · obtain rfl : m = ∅ := (mem_succ.1 hm).resolve_left (notMem_empty m)
    exact 𝕋.isPoset.refl (h.mem hr₀ empty_mem_omega)
  · rcases mem_succ.1 hm with hm | rfl
    · refine 𝕋.isPoset.trans ?_ (ih m hm)
      rcases h.2.2 n hn with h1 | h1
      · rw [h1.2]; exact h1.1
      · rw [h1.2]; exact 𝕋.isPoset.refl (h.mem hr₀ hn)
    · exact 𝕋.isPoset.refl (h.mem hr₀ (succ_mem_omega hn))

theorem app_eq_of_colP (hp : p ∈ colP δ) {z : V} (h : opair z v ∈ p) : app p z = v := by
  have hmem : ∀ y, y ∈ sep (ran p) (fun y => opair z y ∈ p) ↔ y = v := fun y => by
    rw [mem_sep]
    exact ⟨fun hy => (mem_colP.1 hp).2.1 z y v hy.2 h, fun hy => hy ▸ ⟨mem_ran.2 ⟨z, h⟩, h⟩⟩
  exact ext fun y => by simp [app, hmem]

theorem IsDesc.agree (h : IsDesc 𝕋.P 𝕋.R f γ r₀ p F) (h' : IsDesc 𝕋.P 𝕋.R f γ r₀ q F') (hp : p ∈ colP δ) (hq : q ∈ colP δ) (hpq : p ⊆ q)
    (hm : IsGap γ p m) (hn : n ∈ (omega : V)) : n ∈ succ m → app F n = app F' n := by
  refine omega_induction (P := fun n => n ∈ succ m → app F n = app F' n) (by prove_def) (fun _ => h.2.1.trans h'.2.1.symm) (fun n hn ih h1 => ?_) hn
  have h2 : n ∈ m := by
    rcases mem_succ.1 h1 with h1 | rfl
    · exact (isOrd_of_mem_omega hm.1).trans (mem_succ.2 (.inr rfl)) h1
    · exact mem_succ.2 (.inr rfl)
  obtain ⟨v, hv⟩ := hm.2.2 n h2
  have h3 := h.2.2 n hn
  have h4 := h'.2.2 n hn
  rw [app_eq_of_colP hp hv] at h3
  rw [app_eq_of_colP hq (hpq _ hv), ← ih (mem_succ.2 (.inl h2))] at h4
  rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
  · rw [h3.2, h4.2]
  · exact (h4.1 h3.1).elim
  · exact (h3.1 h4.1).elim
  · rw [h3.2, h4.2]

theorem exists_isGap (hp : p ∈ colP δ) (γ : V) : ∃ m, IsGap γ p m := by
  have h1 : ∃ n, n ∈ (omega : V) ∧ ∀ v, opair (opair γ n) v ∉ p := by
    by_contra hcon
    push Not at hcon
    refine not_omega_leC_of_mem_fins (mem_colP.1 hp).1 (leC_of (F := fun n => opair (opair γ n) (app p (opair γ n))) (fun n hn => ?_) fun a b _ _ h => ?_)
    · obtain ⟨v, hv⟩ := hcon n hn
      show opair (opair γ n) (app p (opair γ n)) ∈ p
      rw [app_eq_of_colP hp hv]; exact hv
    · exact (opair_inj.1 (opair_inj.1 h).1).2
  obtain ⟨m, hm, h2, h3⟩ := exists_minimal h1
  refine ⟨m, hm, h2, fun j hj => ?_⟩
  by_contra hcon
  exact h3 j hj (isOrd_omega.trans hj hm) fun v hv => hcon ⟨v, hv⟩

theorem IsGap.unique (h : IsGap γ p m) (h' : IsGap γ p n) : m = n := by
  rcases (isOrd_of_mem_omega h.1).trichotomy (isOrd_of_mem_omega h'.1) with h1 | h1 | h1
  · obtain ⟨v, hv⟩ := h'.2.2 m h1; exact (h.2.1 v hv).elim
  · exact h1
  · obtain ⟨v, hv⟩ := h.2.2 n h1; exact (h'.2.1 v hv).elim

end Descent

open Descent

theorem insert_mem_colP {δ p γ n v : V} (hp : p ∈ colP δ) (hγ : γ ∈ δ) (hn : n ∈ (omega : V)) (hv : v ∈ γ) (hvδ : v ∈ δ) (h : ∀ w, opair (opair γ n) w ∉ p) :
    p ∪ upair (opair (opair γ n) v) (opair (opair γ n) v) ∈ colP δ := by
  obtain ⟨h1, h2, h3⟩ := mem_colP.1 hp
  have hm : ∀ {z w : V}, opair z w ∈ p ∪ upair (opair (opair γ n) v) (opair (opair γ n) v) → opair z w ∈ p ∨ (z = opair γ n ∧ w = v) := fun hz => by
    rcases mem_union.1 hz with hz | hz
    · exact .inl hz
    · exact .inr (opair_inj.1 ((mem_upair.1 hz).elim id id))
  refine mem_colP.2 ⟨insert_mem_fins h1 (opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨hγ, hn⟩, hvδ⟩), fun z β β' hβ hβ' => ?_, fun α k β hβ => ?_⟩
  · rcases hm hβ with h5 | ⟨h5, h6⟩ <;> rcases hm hβ' with h7 | ⟨h7, h8⟩
    · exact h2 z β β' h5 h7
    · exact (h β (h7 ▸ h5)).elim
    · exact (h β' (h5 ▸ h7)).elim
    · rw [h6, h8]
  · rcases hm hβ with hβ | ⟨h4, rfl⟩
    · exact h3 α k β hβ
    · rw [(opair_inj.1 h4).1]; exact hv

/-- **The descent.** If `f` maps a subset of `γ` onto the conditions of `𝕋`, then there is an order preserving map `D` from `Col(ω, <δ)` to `𝕋` that takes the value `r₀` at the conditions with no value at the coordinate `γ`, and such that every condition below `D p` has some `D (p ∪ {((γ, n), v)})` below it. -/
theorem exists_descent (𝕋 : ForcingNotion V) {f γ δ r₀ : V} (hf : ∀ t, t ∈ 𝕋.P → ∃ v, v ∈ γ ∧ app f v = t) (hγ : γ ∈ δ) (hγδ : γ ⊆ δ) (hr₀ : r₀ ∈ 𝕋.P) :
    ∃ D, (∀ p, p ∈ colP δ → app D p ∈ 𝕋.P) ∧ (∀ p, p ∈ colP δ → (∀ n v, opair (opair γ n) v ∉ p) → app D p = r₀) ∧
      (∀ p q, p ∈ colP δ → q ∈ colP δ → p ⊆ q → Le 𝕋.P 𝕋.R (app D q) (app D p)) ∧
      ∀ p, p ∈ colP δ → ∀ s, Le 𝕋.P 𝕋.R s (app D p) → ∃ n v, p ∪ upair (opair (opair γ n) v) (opair (opair γ n) v) ∈ colP δ ∧
        Le 𝕋.P 𝕋.R (app D (p ∪ upair (opair (opair γ n) v) (opair (opair γ n) v))) s := by
  obtain ⟨D, -, hD⟩ := exists_fn_of_unique (R := fun p r => ∃ F m, IsDesc 𝕋.P 𝕋.R f γ r₀ p F ∧ IsGap γ p m ∧ app F m = r) (colP δ) (fun p hp => by
    obtain ⟨F, hF⟩ := exists_isDesc 𝕋.P 𝕋.R f γ r₀ p
    obtain ⟨m, hm⟩ := exists_isGap hp γ
    exact ⟨_, F, m, hF, hm, rfl⟩) (by
    rintro p hp - - ⟨F, m, h1, h2, rfl⟩ ⟨F', m', h1', h2', rfl⟩
    rw [h2'.unique h2]
    exact h1.agree h1' hp hp (Subset.refl p) h2 h2.1 (mem_succ.2 (.inr rfl)))
  refine ⟨D, fun p hp => ?_, fun p hp h => ?_, fun p q hp hq hpq => ?_, fun p hp s hs => ?_⟩
  · obtain ⟨F, m, h1, h2, h3⟩ := hD p hp
    rw [← h3]; exact h1.mem hr₀ h2.1
  · obtain ⟨F, m, h1, h2, h3⟩ := hD p hp
    have : m = ∅ := by
      by_contra hne
      obtain ⟨j, hj⟩ := nonempty_iff.1 hne
      obtain ⟨v, hv⟩ := h2.2.2 j hj
      exact h j v hv
    rw [← h3, this, h1.2.1]
  · obtain ⟨F, m, h1, h2, h3⟩ := hD p hp
    obtain ⟨F', m', h1', h2', h3'⟩ := hD q hq
    rw [← h3, ← h3', h1.agree h1' hp hq hpq h2 h2.1 (mem_succ.2 (.inr rfl))]
    refine h1'.anti hr₀ h2'.1 m ?_
    have hm := isOrd_of_mem_omega h2.1
    have hm' := isOrd_of_mem_omega h2'.1
    rcases hm.mem_or_subset hm'.succ with h | h
    · exact h
    · obtain ⟨v, hv⟩ := h2.2.2 m' (h _ (mem_succ.2 (.inr rfl)))
      exact (h2'.2.1 v (hpq _ hv)).elim
  · obtain ⟨F, m, h1, h2, h3⟩ := hD p hp
    obtain ⟨v, hv, rfl⟩ := hf s hs.1
    have hq := insert_mem_colP hp hγ h2.1 hv (hγδ v hv) h2.2.1
    refine ⟨m, v, hq, ?_⟩
    obtain ⟨F', m', h1', h2', h3'⟩ := hD _ hq
    have hvq : opair (opair γ m) v ∈ p ∪ upair (opair (opair γ m) v) (opair (opair γ m) v) := mem_union.2 (.inr (mem_upair.2 (.inl rfl)))
    have hpq : p ⊆ p ∪ upair (opair (opair γ m) v) (opair (opair γ m) v) := fun z hz => mem_union.2 (.inl hz)
    have h4 := h1'.2.2 m h2.1
    rw [app_eq_of_colP hq hvq, ← h1.agree h1' hp hq hpq h2 h2.1 (mem_succ.2 (.inr rfl)), h3] at h4
    have h5 : app F' (succ m) = app f v := by
      rcases h4 with h4 | h4
      · exact h4.2
      · exact (h4.1 hs).elim
    rw [← h3', ← h5]
    refine h1'.anti hr₀ h2'.1 _ ?_
    have hm := isOrd_of_mem_omega h2.1
    have hm' := isOrd_of_mem_omega h2'.1
    rcases hm.succ.mem_or_subset hm'.succ with h | h
    · exact h
    · rcases mem_succ.1 (h _ (mem_succ.2 (.inr rfl))) with h | h
      · obtain ⟨w, hw⟩ := h2.2.2 m' h
        exact (h2'.2.1 w (hpq _ hw)).elim
      · exact (h2'.2.1 v (h ▸ hvq)).elim

end SetModel
