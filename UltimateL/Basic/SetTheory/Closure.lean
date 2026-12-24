module

public import UltimateL.Basic.SetTheory.SmallSets

/-!
# Closure of a set under operations

`clo F A` is the least set that contains `A` and, with `x` and `y`, all elements of `F x y`. It is small
when `A` and the sets `F x y` are small.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- One step of the closure. -/
noncomputable def cloStep (F : V → V → V) (C : V) : V := C ∪ bigU C fun x => bigU C fun y => F x y

/-- The stages of the closure. -/
noncomputable def cloN (F : V → V → V) (A i : V) : V :=
  recV (fun i g => A ∪ bigU i fun j => cloStep F (app g j)) i

/-- The least set that contains `A` and all elements of `F x y` for `x`, `y` in it. -/
noncomputable def clo (F : V → V → V) (A : V) : V := bigU omega (cloN F A)

@[defn] protected theorem DT.cloN {F : (Fin n → V) → V → V → V} {a i : (Fin n → V) → V}
    (hF : DT fun c : Fin (n + 2) → V =>
      F (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) (ha : DT a) (hi : DT i) :
    DT fun c => cloN (F c) (a c) (i c) := by
  have hF' := @DT.closed₂ _ _ _ F hF
  unfold SetModel.cloN SetModel.cloStep; prove_def

@[defn] protected theorem DT.clo {F : (Fin n → V) → V → V → V} {a : (Fin n → V) → V}
    (hF : DT fun c : Fin (n + 2) → V =>
      F (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) (ha : DT a) :
    DT fun c => clo (F c) (a c) := by
  have hF' := @DT.closed₂ _ _ _ F hF
  unfold SetModel.clo; prove_def

section

variable {F : V → V → V} (hF : DT fun c : Fin 2 → V => F (c 0) (c 1)) {A : V}

include hF

theorem mem_cloStep {C z : V} : z ∈ cloStep F C ↔ z ∈ C ∨ ∃ x, x ∈ C ∧ ∃ y, y ∈ C ∧ z ∈ F x y := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) :=
    fun hf hg => hF.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  have h1 : ∀ x, z ∈ (bigU C fun y => F x y) ↔ ∃ y, y ∈ C ∧ z ∈ F x y := fun x => mem_bigU
  rw [cloStep, mem_union, mem_bigU]
  simp only [h1]

theorem cloN_eq (i : V) : cloN F A i = A ∪ bigU i fun j => cloStep F (cloN F A j) := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) :=
    fun hf hg => hF.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  refine (recV_eq (H := fun i g => A ∪ bigU i fun j => cloStep F (app g j)) i
    (by unfold cloStep; prove_def)).trans (congrArg (fun t : V => A ∪ t)
      (bigU_congr (fun η hη => ?_) (by unfold cloStep; prove_def) (by unfold cloStep; prove_def)))
  rw [app_lam hη (by change DT fun c : Fin 1 → V => cloN F A (c 0); prove_def)]
  rfl

theorem mem_cloN {i z : V} : z ∈ cloN F A i ↔ z ∈ A ∨ ∃ j, j ∈ i ∧ z ∈ cloStep F (cloN F A j) := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) :=
    fun hf hg => hF.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  rw [cloN_eq hF, mem_union, mem_bigU (by unfold cloStep; prove_def)]

theorem mem_clo {z : V} : z ∈ clo F A ↔ ∃ i, i ∈ (omega : V) ∧ z ∈ cloN F A i := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) :=
    fun hf hg => hF.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  rw [clo, mem_bigU]

theorem cloN_mono {i j : V} (h : i ⊆ j) : cloN F A i ⊆ cloN F A j := fun z hz => by
  rcases (mem_cloN hF).1 hz with h1 | ⟨k, hk, h1⟩
  · exact (mem_cloN hF).2 (.inl h1)
  · exact (mem_cloN hF).2 (.inr ⟨k, h k hk, h1⟩)

theorem subset_clo : A ⊆ clo F A := fun _ hz =>
  (mem_clo hF).2 ⟨∅, empty_mem_omega, (mem_cloN hF).2 (.inl hz)⟩

theorem clo_closed {x y : V} (hx : x ∈ clo F A) (hy : y ∈ clo F A) : F x y ⊆ clo F A := fun z hz => by
  obtain ⟨i, hi, hx⟩ := (mem_clo hF).1 hx
  obtain ⟨j, hj, hy⟩ := (mem_clo hF).1 hy
  obtain ⟨k, hk, h1, h2⟩ : ∃ k, k ∈ (omega : V) ∧ i ⊆ k ∧ j ⊆ k := by
    rcases (isOrd_omega.mem hi).mem_or_subset (isOrd_omega.mem hj) with h | h
    · exact ⟨j, hj, (isOrd_omega.mem hj).1 i h, Subset.refl _⟩
    · exact ⟨i, hi, Subset.refl _, h⟩
  exact (mem_clo hF).2 ⟨succ k, succ_mem_omega hk, (mem_cloN hF).2 (.inr ⟨k, mem_succ.2 (.inr rfl),
    (mem_cloStep hF).2 (.inr ⟨x, cloN_mono hF h1 _ hx, y, cloN_mono hF h2 _ hy, hz⟩)⟩)⟩

/-- Induction on the closure. -/
theorem clo_induction {Q : V → Prop} (hQ : DP fun c : Fin 1 → V => Q (c 0)) (h0 : ∀ z, z ∈ A → Q z)
    (hs : ∀ x y, x ∈ clo F A → y ∈ clo F A → Q x → Q y → ∀ z, z ∈ F x y → Q z) :
    ∀ z, z ∈ clo F A → Q z := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) :=
    fun hf hg => hF.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  have hQ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => Q (f c) :=
    fun hf => DP.comp₁ hQ hf
  have key : ∀ i, IsOrd i → i ∈ (omega : V) → ∀ z, z ∈ cloN F A i → Q z := fun i hi => by
    refine IsOrd.induction (P := fun i => i ∈ (omega : V) → ∀ z, z ∈ cloN F A i → Q z)
      (fun i _ ih hio z hz => ?_) hi
    rcases (mem_cloN hF).1 hz with h | ⟨j, hj, h⟩
    · exact h0 z h
    · have hjo := isOrd_omega.trans hj hio
      rcases (mem_cloStep hF).1 h with h | ⟨x, hx, y, hy, h⟩
      · exact ih j hj hjo z h
      · exact hs x y ((mem_clo hF).2 ⟨j, hjo, hx⟩) ((mem_clo hF).2 ⟨j, hjo, hy⟩)
          (ih j hj hjo x hx) (ih j hj hjo y hy) z h
  intro z hz
  obtain ⟨i, hi, h⟩ := (mem_clo hF).1 hz
  exact key i (isOrd_omega.mem hi) hi z h

theorem clo_subset {C : V} (h0 : A ⊆ C) (hs : ∀ x y, x ∈ C → y ∈ C → F x y ⊆ C) : clo F A ⊆ C :=
  clo_induction hF (Q := fun z => z ∈ C) (by prove_def) h0 fun x y _ _ hx hy => hs x y hx hy

end

end ZF

section ZFC

variable [IsZFC V]

variable {F : V → V → V} (hF : DT fun c : Fin 2 → V => F (c 0) (c 1)) {A : V}

include hF

/-- The closure of a small set under operations with small values is small. -/
theorem sizeLt_clo {κ : V} (hκ : SmallCard κ) (hA : SizeLt A κ)
    (hs : ∀ x y, x ∈ clo F A → y ∈ clo F A → SizeLt (F x y) κ) : SizeLt (clo F A) κ := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) :=
    fun hf hg => hF.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  have key : ∀ i, IsOrd i → i ∈ (omega : V) → SizeLt (cloN F A i) κ := fun i hi => by
    refine IsOrd.induction (P := fun i => i ∈ (omega : V) → SizeLt (cloN F A i) κ)
      (fun i _ ih hio => ?_) hi
    rw [cloN_eq hF]
    refine hκ.union hA (hκ.bigU (SmallCard.subset (isOrd_omega.1 i hio) hκ.omega_lt)
      (by unfold cloStep; prove_def) fun j hj => ?_)
    have hjo := isOrd_omega.trans hj hio
    have h1 := ih j hj hjo
    have h2 : ∀ x, x ∈ cloN F A j → x ∈ clo F A := fun x hx => (mem_clo hF).2 ⟨j, hjo, hx⟩
    exact hκ.union h1 (hκ.bigU h1 (by prove_def) fun x hx => hκ.bigU h1 (by prove_def) fun y hy =>
      hs x y (h2 x hx) (h2 y hy))
  exact hκ.bigU hκ.omega_lt (by prove_def) fun i hi => key i (isOrd_omega.mem hi) hi

end ZFC

end SetModel
