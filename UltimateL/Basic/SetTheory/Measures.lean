module

public import UltimateL.Basic.SetTheory.Supercompact
public import UltimateL.Basic.SetTheory.SmallSets
public import UltimateL.Basic.SetTheory.Reflection

/-!
# Normal measures on `Pk δ X`

`AEs U δ X P` says that the property `P` holds for `U`-almost all `s ∈ Pk δ X`. For a normal measure `U`
the quantifier commutes with bounded quantifiers over sets of size less than `δ` (`ae_ball`), and with
quantifiers over the elements of `s` (`ae_diag`, `ae_normal`). A supercompact cardinal `δ` is inaccessible
(`IsSupercompact.isInacc`), and there is a normal measure on `Pk δ X` for every set `X` that is
not smaller than `δ` (`IsSupercompact.exists_measure`).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The property `P` holds for almost all `s ∈ Pk δ X`. -/
def AEs (U δ X : V) (P : V → Prop) : Prop := sep (Pk δ X) P ∈ U

@[defn] protected theorem DP.aEs {f g h : (Fin n → V) → V} {P : (Fin n → V) → V → Prop} (hf : DT f)
    (hg : DT g) (hh : DT h) (hP : DP fun c : Fin (n + 1) → V => P (Fin.init c) (c (Fin.last n))) :
    DP fun c => AEs (f c) (g c) (h c) (P c) := by
  have hP' := @DP.closed₁ _ _ _ P hP
  unfold AEs; prove_def

namespace IsNormalMeasure

variable {U δ X : V} (hU : IsNormalMeasure U δ X) {P Q : V → Prop}

include hU

theorem ae_mono (hP : DP fun c : Fin 1 → V => P (c 0)) (hQ : DP fun c : Fin 1 → V => Q (c 0))
    (h : AEs U δ X P) (h' : ∀ s, s ∈ Pk δ X → P s → Q s) : AEs U δ X Q :=
  hU.mono _ _ h (fun s hs => (mem_sep hQ).2 ⟨((mem_sep hP).1 hs).1,
    h' s ((mem_sep hP).1 hs).1 ((mem_sep hP).1 hs).2⟩) fun _ hs => ((mem_sep hQ).1 hs).1

theorem ae_of_forall (hP : DP fun c : Fin 1 → V => P (c 0)) (h : ∀ s, s ∈ Pk δ X → P s) :
    AEs U δ X P := by
  rcases hU.ultra (sep (Pk δ X) P) fun s hs => ((mem_sep hP).1 hs).1 with h1 | h1
  · exact h1
  · refine (hU.empty_notMem ?_).elim
    rwa [show Pk δ X \ sep (Pk δ X) P = ∅ from ext fun s => by
      rw [mem_sdiff, mem_sep hP]
      exact iff_of_false (fun h2 => h2.2 ⟨h2.1, h s h2.1⟩) (notMem_empty s)] at h1

theorem ae_exists (hP : DP fun c : Fin 1 → V => P (c 0)) (h : AEs U δ X P) : ∃ s, s ∈ Pk δ X ∧ P s := by
  by_contra hcon
  refine hU.empty_notMem ?_
  rwa [AEs, show sep (Pk δ X) P = ∅ from ext fun s => by
    rw [mem_sep hP]; exact iff_of_false (fun h2 => hcon ⟨s, h2⟩) (notMem_empty s)] at h

/-- Almost all `s` satisfy each of a small family of properties, when each property holds almost
everywhere. -/
theorem ae_ball {I : V} (hI : SizeLt I δ) {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (h : ∀ i, i ∈ I → AEs U δ X (R i)) : AEs U δ X fun s => ∀ i, i ∈ I → R i s := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  obtain ⟨α, hα, i, hi, hinj⟩ := hI
  let S : V → V → Prop := fun ξ s => ∀ x, x ∈ I → app i x = ξ → R x s
  have hS : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => S (f c) (g c) :=
    fun hf hg => by prove_def
  have hS1 : ∀ ξ, AEs U δ X (S ξ) := fun ξ => by
    by_cases hx : ∃ x, x ∈ I ∧ app i x = ξ
    · obtain ⟨x, hx, rfl⟩ := hx
      exact hU.ae_mono (by prove_def) (by prove_def) (h x hx) fun s _ hs y hy hyx =>
        hinj y x hy hx hyx ▸ hs
    · exact hU.ae_of_forall (by prove_def) fun s _ x hx' h' => (hx ⟨x, hx', h'⟩).elim
  have key := hU.complete α (lam α fun ξ => sep (Pk δ X) (S ξ)) hα
    ((isFn_lam _).isFunc fun ξ hξ => by rw [app_lam hξ]; exact hS1 ξ)
  refine hU.mono _ _ key (fun s hs => ?_) fun s hs => ((mem_sep).1 hs).1
  obtain ⟨h1, h2⟩ := (mem_sep).1 hs
  refine (mem_sep).2 ⟨h1, fun x hx => ?_⟩
  have h3 := h2 _ (hi.app_mem hx)
  rw [app_lam (hi.app_mem hx)] at h3
  exact ((mem_sep).1 h3).2 x hx rfl

theorem ae_not (hP : DP fun c : Fin 1 → V => P (c 0)) (h : ¬ AEs U δ X P) :
    AEs U δ X fun s => ¬ P s := by
  have h1 := (hU.ultra (sep (Pk δ X) P) fun s hs => ((mem_sep hP).1 hs).1).resolve_left h
  rwa [show Pk δ X \ sep (Pk δ X) P = sep (Pk δ X) fun s => ¬ P s from ext fun s => by
    rw [mem_sdiff, mem_sep hP, mem_sep hP.not]; tauto] at h1

theorem ae_and (hω : omega ∈ δ) (hP : DP fun c : Fin 1 → V => P (c 0))
    (hQ : DP fun c : Fin 1 → V => Q (c 0)) (h : AEs U δ X P) (h' : AEs U δ X Q) :
    AEs U δ X fun s => P s ∧ Q s := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  have hQ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => Q (f c) := fun hf => DP.comp₁ hQ hf
  have h2 : succ (succ ∅) ⊆ (omega : V) :=
    isOrd_omega.1 _ (succ_mem_omega (succ_mem_omega empty_mem_omega))
  have := hU.ae_ball (I := succ (succ ∅)) ⟨omega, hω, leC_of_subset h2⟩
    (R := fun i s => (i = ∅ → P s) ∧ (i ≠ ∅ → Q s)) (by prove_def) fun i _ => by
      by_cases hi : i = ∅
      · exact hU.ae_mono (by prove_def) (by prove_def) h fun s _ hs => ⟨fun _ => hs, fun h => (h hi).elim⟩
      · exact hU.ae_mono (by prove_def) (by prove_def) h' fun s _ hs => ⟨fun h => (hi h).elim, fun _ => hs⟩
  exact hU.ae_mono (by prove_def) (by prove_def) this fun s _ hs =>
    ⟨(hs ∅ (by simp)).1 rfl, (hs (succ ∅) (by simp)).2 (succ_ne_empty _)⟩

theorem ae_fine {x : V} (hx : x ∈ X) : AEs U δ X fun s => x ∈ s := hU.fine x hx

/-- Normality, for a definable operation: an operation whose value at `s` is almost everywhere an element of `s` is constant almost
everywhere. -/
theorem ae_eq_of_mem (hω : omega ∈ δ) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (h : AEs U δ X fun s => F s ∈ s) :
    ∃ x, x ∈ X ∧ AEs U δ X fun s => F s = x := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨s₀, hs₀, hx₀⟩ := hU.ae_exists (by prove_def) h
  have hx₀X := (mem_Pk.1 hs₀).1 _ hx₀
  classical
  let G : V → V := fun s => if F s ∈ s then F s else F s₀
  have hG : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf => by prove_def
  have hGs : ∀ s, F s ∈ s → G s = F s := fun s hs => ite_eq_left hs
  have hf : IsFunc (lam (Pk δ X) G) (Pk δ X) X := (isFn_lam _).isFunc fun s hs => by
    rw [app_lam hs]
    by_cases h1 : F s ∈ s
    · rw [hGs s h1]; exact (mem_Pk.1 hs).1 _ h1
    · rw [show G s = F s₀ from ite_eq_right h1]; exact hx₀X
  obtain ⟨x, hx⟩ := hU.normal _ hf (hU.ae_mono (by prove_def) (by prove_def) h fun s hs h1 => by
    rw [app_lam hs, hGs s h1]; exact h1)
  have h2 : AEs U δ X fun s => app (lam (Pk δ X) G) s = x := hx
  obtain ⟨s, hs, hsx⟩ := hU.ae_exists (by prove_def) h2
  refine ⟨x, hsx ▸ hf.app_mem hs, hU.ae_mono (by prove_def) (by prove_def)
    (hU.ae_and hω (by prove_def) (by prove_def) h h2) fun s hs ⟨h3, h4⟩ => ?_⟩
  rwa [app_lam hs, hGs s h3] at h4

/-- Normality, for properties of ordinals: a property of some ordinal in `s` that holds almost everywhere holds almost everywhere of
one ordinal. -/
theorem ae_normal_ord (hω : omega ∈ δ) {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (h : AEs U δ X fun s => ∃ x, x ∈ s ∧ IsOrd x ∧ R x s) : ∃ x, x ∈ X ∧ AEs U δ X (R x) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  have h1 : ∀ s, (∃ x, x ∈ s ∧ IsOrd x ∧ R x s) → lst (fun x => x ∈ s ∧ R x s) ∈ s ∧ R (lst fun x => x ∈ s ∧ R x s) s :=
    fun s ⟨x, h2, h3, h4⟩ => (lst_spec (P := fun x => x ∈ s ∧ R x s) h3 ⟨h2, h4⟩).2.1
  obtain ⟨x, hx, h2⟩ := hU.ae_eq_of_mem hω (F := fun s => lst fun x => x ∈ s ∧ R x s) (by prove_def)
    (hU.ae_mono (by prove_def) (by prove_def) h fun s _ hs => (h1 s hs).1)
  exact ⟨x, hx, hU.ae_mono (by prove_def) (by prove_def) (hU.ae_and hω (by prove_def) (by prove_def) h h2)
    fun s _ ⟨h3, h4⟩ => h4 ▸ (h1 s h3).2⟩

/-- Almost all `s` satisfy, for all ordinals `x` in `s`, properties `R x` that hold almost everywhere. -/
theorem ae_diag_ord (hω : omega ∈ δ) {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (h : ∀ x, x ∈ X → IsOrd x → AEs U δ X (R x)) : AEs U δ X fun s => ∀ x, x ∈ s → IsOrd x → R x s := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  by_contra hcon
  obtain ⟨x, hx, h1⟩ := hU.ae_normal_ord hω (R := fun x s => IsOrd x ∧ ¬ R x s) (by prove_def)
    (hU.ae_mono (by prove_def) (by prove_def) (hU.ae_not (by prove_def) hcon) fun s _ hs => by
      push Not at hs
      obtain ⟨x, h1, h2, h3⟩ := hs
      exact ⟨x, h1, h2, h2, h3⟩)
  obtain ⟨-, -, hxO, -⟩ := hU.ae_exists (by prove_def) h1
  obtain ⟨s, -, h2, -, h3⟩ := hU.ae_exists (by prove_def)
    (hU.ae_and hω (by prove_def) (by prove_def) (h x hx hxO) h1)
  exact h3 h2

/-- An operation with values almost everywhere in a small set is constant almost everywhere. -/
theorem ae_const (hω : omega ∈ δ) {Y : V} (hY : SizeLt Y δ) {F : V → V}
    (hF : DT fun c : Fin 1 → V => F (c 0)) (h : AEs U δ X fun s => F s ∈ Y) :
    ∃ y, y ∈ Y ∧ AEs U δ X fun s => F s = y := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  by_contra hcon
  push Not at hcon
  have h1 := hU.ae_ball hY (R := fun y s => ¬ F s = y) (by prove_def) fun y hy =>
    hU.ae_not (by prove_def) (hcon y hy)
  obtain ⟨s, -, h2, h3⟩ := hU.ae_exists (by prove_def) (hU.ae_and hω (by prove_def) (by prove_def) h h1)
  exact h3 _ h2 rfl

/-- The trace on an ordinal whose elements are small is almost everywhere an ordinal. -/
theorem ae_isOrd_inter (hω : omega ∈ δ) {H : V} (hH : IsOrd H) (hHX : H ⊆ X)
    (hs : ∀ β, β ∈ H → SizeLt β δ) : AEs U δ X fun s => IsOrd (s ∩ H) := by
  have h1 := hU.ae_diag_ord hω (R := fun x s => x ∈ H → ∀ y, y ∈ x → y ∈ s) (by prove_def) fun x hx _ => by
    by_cases hxH : x ∈ H
    · exact hU.ae_mono (by prove_def) (by prove_def) (hU.ae_ball (hs x hxH) (R := fun y s => y ∈ s)
        (by prove_def) fun y hy => hU.ae_fine (hHX y (hH.1 x hxH y hy))) fun s _ h _ => h
    · exact hU.ae_of_forall (by prove_def) fun s _ h => (hxH h).elim
  refine hU.ae_mono (by prove_def) (by prove_def) h1 fun s _ h => ⟨fun y hy z hz => ?_, fun y hy =>
    (hH.mem (mem_inter.1 hy).2).1⟩
  obtain ⟨h2, h3⟩ := mem_inter.1 hy
  exact mem_inter.2 ⟨h y h2 (hH.mem h3) h3 z hz, hH.1 y h3 z hz⟩

end IsNormalMeasure

namespace IsSupercompact

variable {δ : V} (hδ : IsSupercompact δ)

include hδ

/-- Measures on arbitrarily long ordinals. -/
theorem exists_measure_ord {β : V} (hβ : IsOrd β) : ∃ l U, IsOrd l ∧ δ ⊆ l ∧ β ⊆ l ∧ IsNormalMeasure U δ l := by
  obtain ⟨U, hU⟩ := hδ.2.2 (δ ∪ β) (hδ.1.union hβ) fun z hz => mem_union.2 (.inl hz)
  exact ⟨_, U, hδ.1.union hβ, fun z hz => mem_union.2 (.inl hz), fun z hz => mem_union.2 (.inr hz), hU⟩

end IsSupercompact

end ZF

/-! ### Models of ZFC -/

section ZFC

variable [IsZFC V]

namespace IsNormalMeasure

variable {U δ X : V} (hU : IsNormalMeasure U δ X)

include hU

/-- Normality: a property of some element of `s` that holds almost everywhere holds almost everywhere of
one element. -/
theorem ae_normal (hω : omega ∈ δ) {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (h : AEs U δ X fun s => ∃ x, x ∈ s ∧ R x s) : ∃ x, x ∈ X ∧ AEs U δ X (R x) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  obtain ⟨s₀, hs₀, x₀, -, -⟩ := hU.ae_exists (by prove_def) h
  let S : V → V → Prop := fun s x => (x ∈ s ∧ R x s) ∨ (¬ (∃ x, x ∈ s ∧ R x s) ∧ x = x₀)
  have hS : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => S (f c) (g c) :=
    fun hf hg => by prove_def
  obtain ⟨f, hf, hf'⟩ := exists_fn (R := S) (Pk δ X) fun s _ => by
    by_cases hx : ∃ x, x ∈ s ∧ R x s
    · obtain ⟨x, hx⟩ := hx; exact ⟨x, .inl hx⟩
    · exact ⟨x₀, .inr ⟨hx, rfl⟩⟩
  have h1 : AEs U δ X fun s => app f s ∈ s ∧ R (app f s) s :=
    hU.ae_mono (by prove_def) (by prove_def) h fun s hs hx => by
      rcases hf' s hs with h1 | ⟨h1, -⟩
      · exact h1
      · exact (h1 hx).elim
  obtain ⟨x, hx, h2⟩ := hU.ae_eq_of_mem hω (F := app f) (by prove_def)
    (hU.ae_mono (by prove_def) (by prove_def) h1 fun s _ hs => hs.1)
  exact ⟨x, hx, hU.ae_mono (by prove_def) (by prove_def)
    (hU.ae_and hω (by prove_def) (by prove_def) h1 h2) fun s _ h => h.2 ▸ h.1.2⟩

/-- Almost all `s` satisfy, for all their elements `x`, properties `R x` that hold almost everywhere. -/
theorem ae_diag (hω : omega ∈ δ) {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (h : ∀ x, x ∈ X → AEs U δ X (R x)) : AEs U δ X fun s => ∀ x, x ∈ s → R x s := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  by_contra hcon
  obtain ⟨x, hx, h1⟩ := hU.ae_normal hω (R := fun x s => ¬ R x s) (by prove_def)
    (hU.ae_mono (by prove_def) (by prove_def) (hU.ae_not (by prove_def) hcon) fun s _ hs => by
      push Not at hs; exact hs)
  obtain ⟨s, -, h2, h3⟩ := hU.ae_exists (by prove_def)
    (hU.ae_and hω (by prove_def) (by prove_def) (h x hx) h1)
  exact h3 h2

/-- If the trace on the ordinal `H` is almost everywhere an element of `H`, and the elements of `H` inject
into a small ordinal, then so does `H`. -/
theorem leC_of_ae_inter_mem (hω : omega ∈ δ) {H α : V} (hHX : H ⊆ X) (hα : α ∈ δ)
    (hs : ∀ β, β ∈ H → β ≼ᶜ α) (h : AEs U δ X fun s => s ∩ H ∈ H) : H ≼ᶜ α := by
  obtain ⟨I, hI, hI'⟩ := exists_fn (R := fun β f => IsInj f β α) H hs
  have h1 : ∀ γ, γ ∈ H → ∃ ν, ν ∈ α ∧ AEs U δ X fun s => app (app I (s ∩ H)) γ = ν := fun γ hγ =>
    hU.ae_const hω ⟨α, hα, .refl _⟩ (by prove_def) (hU.ae_mono (by prove_def) (by prove_def)
      (hU.ae_and hω (by prove_def) (by prove_def) h (hU.ae_fine (hHX γ hγ))) fun s _ ⟨h2, h3⟩ =>
        (hI' _ h2).1.app_mem (mem_inter.2 ⟨h3, hγ⟩))
  obtain ⟨v, hv, hv'⟩ := exists_fn (R := fun γ ν => ν ∈ α ∧ AEs U δ X fun s => app (app I (s ∩ H)) γ = ν)
    H h1
  refine leC_of (F := app v) (fun γ hγ => (hv' γ hγ).1) fun γ γ' hγ hγ' he => ?_
  have h2 := (hv' γ hγ).2
  have h3 := (hv' γ' hγ').2
  obtain ⟨s, -, ⟨h4, h5⟩, h6, h7, h8⟩ := hU.ae_exists (by prove_def)
    (hU.ae_and hω (by prove_def) (by prove_def) (hU.ae_and hω (by prove_def) (by prove_def) h2 h3)
      (hU.ae_and hω (by prove_def) (by prove_def) h (hU.ae_and hω (by prove_def) (by prove_def)
        (hU.ae_fine (hHX γ hγ)) (hU.ae_fine (hHX γ' hγ')))))
  exact (hI' _ h6).2 γ γ' (mem_inter.2 ⟨h7, hγ⟩) (mem_inter.2 ⟨h8, hγ'⟩) (by rw [h4, h5, he])

end IsNormalMeasure

namespace IsSupercompact

variable {δ : V} (hδ : IsSupercompact δ)

include hδ

/-- The least cardinal that does not inject into an element of `δ` is an element of `δ`. -/
theorem hartogs_mem {α H : V} (hα : α ∈ δ) (hH : IsCard H) (hH' : ∀ β, β ∈ H ↔ IsOrd β ∧ β ≼ᶜ α) :
    H ∈ δ := by
  have hself : ¬ H ≼ᶜ α := fun h => mem_irrefl H ((hH' H).2 ⟨hH.1, h⟩)
  refine (hH.1.mem_or_subset hδ.1).resolve_right fun hsub => hself ?_
  obtain ⟨l, U, hl, hδl, hHl, hU⟩ := hδ.exists_measure_ord hH.1
  refine hU.leC_of_ae_inter_mem hδ.2.1 hHl hα (fun β hβ => ((hH' β).1 hβ).2) ?_
  refine hU.ae_mono (by prove_def) (by prove_def) (hU.ae_isOrd_inter hδ.2.1 hH.1 hHl fun β hβ =>
    ⟨α, hα, ((hH' β).1 hβ).2⟩) fun s hs h => ?_
  refine h.mem_of_subset hH.1 (fun z hz => (mem_inter.1 hz).2) fun he => hself ?_
  obtain ⟨γ, hγ, h1⟩ := (mem_Pk.1 hs).2
  exact ((leC_of_subset fun z hz => (mem_inter.1 (by rw [he]; exact hz : z ∈ s ∩ H)).1).trans h1).trans
    ((hH' γ).1 (hsub γ hγ)).2

theorem isCard : IsCard δ := ⟨hδ.1, fun α hα h => by
  obtain ⟨H, hH, hH'⟩ := exists_hartogs α
  have h1 := hδ.hartogs_mem hα hH hH'
  exact mem_irrefl H ((hH' H).2 ⟨hH.1, (leC_of_subset (hδ.1.1 H h1)).trans h⟩)⟩

theorem isLim : IsLim δ := ⟨hδ.1, ⟨_, hδ.2.1⟩, fun α hα => by
  obtain ⟨H, hH, hH'⟩ := exists_hartogs α
  have h1 := (hH' α).2 ⟨hδ.1.mem hα, .refl _⟩
  refine (hδ.1.mem hα).succ.mem_of_subset_of_mem hδ.1 (fun z hz => ?_) (hδ.hartogs_mem hα hH hH')
  rcases mem_succ.1 hz with hz | rfl
  · exact hH.1.trans hz h1
  · exact h1⟩

/-- For a measure on `Pk δ l`, the trace on `δ` is almost everywhere an element of `δ`. -/
theorem ae_inter_mem {U X : V} (hU : IsNormalMeasure U δ X) (hX : δ ⊆ X) : AEs U δ X fun s => s ∩ δ ∈ δ := by
  refine hU.ae_mono (by prove_def) (by prove_def) (hU.ae_isOrd_inter hδ.2.1 hδ.1 hX fun β hβ =>
    ⟨β, hβ, .refl _⟩) fun s hs h => ?_
  refine h.mem_of_subset hδ.1 (fun z hz => (mem_inter.1 hz).2) fun he => ?_
  obtain ⟨γ, hγ, h1⟩ := (mem_Pk.1 hs).2
  exact hδ.isCard.2 γ hγ ((leC_of_subset fun z hz => (mem_inter.1 (by rw [he]; exact hz : z ∈ s ∩ δ)).1).trans h1)

/-- A supercompact cardinal is inaccessible. -/
theorem isInacc : IsInacc δ := by
  obtain ⟨l, U, hl, hδl, -, hU⟩ := hδ.exists_measure_ord hδ.1
  have hae := hδ.ae_inter_mem hU hδl
  refine ⟨⟨hδ.isLim, fun α hα f hf => ?_⟩, hδ.2.1, fun α hα => ?_⟩
  · obtain ⟨s, -, h1, h2⟩ := hU.ae_exists (by prove_def) (hU.ae_and hδ.2.1 (by prove_def) (by prove_def) hae
      (hU.ae_ball ⟨α, hα, .refl _⟩ (R := fun ξ s => app f ξ ∈ s) (by prove_def) fun ξ hξ =>
        hU.ae_fine (hδl _ (hf.app_mem hξ))))
    exact ⟨_, h1, fun ξ hξ => mem_inter.2 ⟨h2 ξ hξ, hf.app_mem hξ⟩⟩
  · rw [hδ.isCard.sizeLt_iff]
    rintro ⟨i, hi, hinj⟩
    -- the subset of `α` given by the trace is constant almost everywhere
    have h1 : ∀ ξ, ξ ∈ α → AEs U δ l (fun s => ξ ∈ app i (s ∩ δ)) ∨ AEs U δ l fun s => ¬ ξ ∈ app i (s ∩ δ) :=
      fun ξ _ => or_iff_not_imp_left.2 fun h => hU.ae_not (by prove_def) h
    let A : V := sep α fun ξ => AEs U δ l fun s => ξ ∈ app i (s ∩ δ)
    have hA : ∀ ξ, ξ ∈ A ↔ ξ ∈ α ∧ AEs U δ l fun s => ξ ∈ app i (s ∩ δ) := fun ξ => mem_sep
    have h2 : AEs U δ l fun s => ∀ ξ, ξ ∈ α → (ξ ∈ app i (s ∩ δ) ↔ ξ ∈ A) :=
      hU.ae_ball ⟨α, hα, .refl _⟩ (R := fun ξ s => (ξ ∈ app i (s ∩ δ) ↔ ξ ∈ A)) (by prove_def)
        fun ξ hξ => by
          rcases h1 ξ hξ with h | h
          · exact hU.ae_mono (by prove_def) (by prove_def) h fun s _ hs => ⟨fun _ => (hA ξ).2 ⟨hξ, h⟩, fun _ => hs⟩
          · refine hU.ae_mono (by prove_def) (by prove_def) h fun s _ hs => ⟨fun h' => (hs h').elim, fun h' => ?_⟩
            obtain ⟨t, -, h3, h4⟩ := hU.ae_exists (by prove_def)
              (hU.ae_and hδ.2.1 (by prove_def) (by prove_def) h ((hA ξ).1 h').2)
            exact (h3 h4).elim
    have h3 : AEs U δ l fun s => s ∩ δ ∈ δ ∧ app i (s ∩ δ) = A :=
      hU.ae_mono (by prove_def) (by prove_def) (hU.ae_and hδ.2.1 (by prove_def) (by prove_def) hae h2)
        fun s _ ⟨h4, h5⟩ => ⟨h4, SetModel.ext fun ξ => ⟨fun h => (h5 ξ (mem_power.1 (hi.app_mem h4) ξ h)).1 h,
          fun h => (h5 ξ ((hA ξ).1 h).1).2 h⟩⟩
    obtain ⟨s, -, h4, h5⟩ := hU.ae_exists (by prove_def) h3
    obtain ⟨t, -, ⟨h6, h7⟩, h8⟩ := hU.ae_exists (by prove_def)
      (hU.ae_and hδ.2.1 (by prove_def) (by prove_def) h3 (hU.ae_fine (hδl _ h4)))
    have h9 := hinj _ _ h4 h6 (by rw [h5, h7])
    exact mem_irrefl (s ∩ δ) (by
      have : s ∩ δ ∈ t ∩ δ := mem_inter.2 ⟨h8, h4⟩
      rwa [← h9] at this)

theorem smallCard : SmallCard δ := hδ.isInacc.smallCard

/-- There is a normal measure on `Pk δ X` for every set `X` that does not have size less than `δ`. -/
theorem exists_measure {X : V} (hX : ¬ SizeLt X δ) : ∃ U, IsNormalMeasure U δ X := by
  obtain ⟨l, f, hl, hf, hran, hinj⟩ := exists_ordinal_enum X
  have hfX : IsFunc f l X := hf.isFunc fun ξ hξ => hran ▸ mem_ran.2 ⟨ξ, hf.isFunc (fun a ha => mem_ran.2
    ⟨a, (IsFunc.opair_mem_iff hf ha).2 rfl⟩) |>.opair_app_mem hξ⟩
  have hsurj : ∀ x, x ∈ X → ∃ ξ, ξ ∈ l ∧ app f ξ = x := fun x hx => by
    rw [← hran, mem_ran] at hx
    obtain ⟨ξ, hξ⟩ := hx
    have h1 : ξ ∈ l := by rw [← hf.dom_eq]; exact mem_dom.2 ⟨x, hξ⟩
    exact ⟨ξ, h1, ((IsFunc.opair_mem_iff hf h1).1 hξ).symm⟩
  have hδl : δ ⊆ l := (hl.mem_or_subset hδ.1).resolve_left fun h => hX
    ⟨l, h, leC_of_surj (F := app f) hsurj⟩
  obtain ⟨U, hU⟩ := hδ.2.2 l hl hδl
  -- the image of the measure under the bijection
  let im : V → V := fun s => repl s (app f)
  have him : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => im (f c) := fun hf => by prove_def
  have hm : ∀ s z, z ∈ im s ↔ ∃ ξ, ξ ∈ s ∧ z = app f ξ := fun s z => mem_repl
  have hmi : ∀ s ξ, s ⊆ l → ξ ∈ l → (app f ξ ∈ im s ↔ ξ ∈ s) := fun s ξ hs hξ => by
    rw [hm]
    exact ⟨fun ⟨η, h1, h2⟩ => hinj ξ η hξ (hs η h1) h2 ▸ h1, fun h => ⟨ξ, h, rfl⟩⟩
  have himPk : ∀ s, s ∈ Pk δ l → im s ∈ Pk δ X := fun s hs => mem_Pk.2 ⟨fun z hz => by
    obtain ⟨ξ, hξ, rfl⟩ := (hm s z).1 hz
    exact hfX.app_mem ((mem_Pk.1 hs).1 ξ hξ), SmallCard.repl (by prove_def) (mem_Pk.1 hs).2⟩
  let W : V := sep (power (Pk δ X)) fun A => AEs U δ l fun s => im s ∈ A
  have hW : ∀ A, A ∈ W ↔ A ⊆ Pk δ X ∧ AEs U δ l fun s => im s ∈ A := fun A => by
    rw [show W = sep (power (Pk δ X)) fun A => AEs U δ l fun s => im s ∈ A from rfl, mem_sep, mem_power]
  have hWP : ∀ {P : V → Prop}, (DP fun c : Fin 1 → V => P (c 0)) →
      (sep (Pk δ X) P ∈ W ↔ AEs U δ l fun s => P (im s)) := fun {P} hP => by
    have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
    rw [hW]
    refine ⟨fun h => hU.ae_mono (by prove_def) (by prove_def) h.2 fun s _ hs => ((mem_sep hP).1 hs).2,
      fun h => ⟨fun s hs => ((mem_sep hP).1 hs).1, hU.ae_mono (by prove_def) (by prove_def) h fun s hs h' =>
        (mem_sep hP).2 ⟨himPk s hs, h'⟩⟩⟩
  refine ⟨W, fun A hA => ((hW A).1 hA).1, fun h => ?_, fun A B hA hAB hB => ?_, fun A hA => ?_,
    fun α k hα hk => ?_, fun x hx => ?_, fun k hk h => ?_⟩
  · obtain ⟨s, -, hs⟩ := hU.ae_exists (by prove_def) ((hW _).1 h).2
    exact notMem_empty _ hs
  · exact (hW B).2 ⟨hB, hU.ae_mono (by prove_def) (by prove_def) ((hW A).1 hA).2 fun s _ hs => hAB _ hs⟩
  · by_cases h : AEs U δ l fun s => im s ∈ A
    · exact .inl ((hW A).2 ⟨hA, h⟩)
    · exact .inr ((hW _).2 ⟨fun z hz => (mem_sdiff.1 hz).1, hU.ae_mono (by prove_def) (by prove_def)
        (hU.ae_not (by prove_def) h) fun s hs h' => mem_sdiff.2 ⟨himPk s hs, h'⟩⟩)
  · exact (hWP (by prove_def)).2 (hU.ae_ball ⟨α, hα, .refl _⟩ (R := fun ξ s => im s ∈ app k ξ)
      (by prove_def) fun ξ hξ => ((hW _).1 (hk.app_mem hξ)).2)
  · obtain ⟨ξ, hξ, rfl⟩ := hsurj x hx
    exact (hWP (by prove_def)).2 (hU.ae_mono (by prove_def) (by prove_def) (hU.ae_fine hξ) fun s hs h =>
      (hmi s ξ (mem_Pk.1 hs).1 hξ).2 h)
  · obtain ⟨ξ, hξ, h1⟩ := hU.ae_normal hδ.2.1 (R := fun ξ s => app k (im s) = app f ξ) (by prove_def)
      (hU.ae_mono (by prove_def) (by prove_def) ((hWP (by prove_def)).1 h) fun s _ hs => (hm s _).1 hs)
    exact ⟨app f ξ, (hWP (by prove_def)).2 h1⟩

end IsSupercompact

end ZFC

end SetModel
