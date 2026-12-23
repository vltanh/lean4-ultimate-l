module

public import UltimateL.Basic.Forcing.Names

/-!
# The forcing relation

`Forces P R φ p v` says that the condition `p` of the forcing notion `(P, R)` forces the formula `φ`
of the names `v`. It is defined by recursion on `φ` from the atomic case, and for each `φ` it is a
definable predicate of all its other arguments (`DP.forces`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

/-- The name given to a term by the names of its variables. -/
def tv {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (v : Fin n → V) : V := t.realize (Sum.elim Empty.elim v)

@[simp] theorem tv_var {n : ℕ} (i : Fin n) (v : Fin n → V) : tv (Term.var (Sum.inr i)) v = v i := rfl

theorem DT.tv {m n : ℕ} {v : Fin n → (Fin m → V) → V} (hv : ∀ i, DT (v i))
    (t : L.Term (Empty ⊕ Fin n)) : DT fun c => SetModel.tv t fun i => v i c := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact hv i
  | func f _ => exact f.elim

variable [IsZT V]

/-- The forcing relation for atomic formulas of the language. -/
def FRel (P R p : V) : ∀ {l : ℕ}, Rel l → (Fin l → V) → Prop
  | _, .mem, w => FMem P R p (w 0) (w 1)

/-- The condition `p` forces the formula `φ` of the names `v`. -/
def Forces (P R : V) : ∀ {n : ℕ}, L.BoundedFormula Empty n → V → (Fin n → V) → Prop
  | _, .falsum, _, _ => False
  | _, .equal t₁ t₂, p, v => FEq P R p (tv t₁ v) (tv t₂ v)
  | _, .rel r ts, p, v => FRel P R p r fun i => tv (ts i) v
  | _, .imp φ ψ, p, v => p ∈ P ∧ ∀ q, Le P R q p → Forces P R φ q v → Forces P R ψ q v
  | _, .all φ, p, v => p ∈ P ∧ ∀ a, Forces P R φ p (Fin.snoc v a)

theorem DP.forces {n : ℕ} (φ : L.BoundedFormula Empty n) : ∀ {m : ℕ} {f g h : (Fin m → V) → V}
    {v : Fin n → (Fin m → V) → V}, DT f → DT g → DT h → (∀ i, DT (v i)) →
      DP fun c => Forces (f c) (g c) φ (h c) fun i => v i c := by
  induction φ with
  | falsum => exact fun _ _ _ _ => DP.const False
  | equal t₁ t₂ =>
    exact fun hf hg hh hv => DP.FEq hf hg hh (DT.tv hv t₁) (DT.tv hv t₂)
  | rel r ts =>
    cases r
    exact fun hf hg hh hv => DP.FMem hf hg hh (DT.tv hv (ts 0)) (DT.tv hv (ts 1))
  | imp φ ψ ih₁ ih₂ =>
    intro m f g h v hf hg hh hv
    refine (DP.mem hh hf).and (DP.all ((DP.Le hf.comp_init hg.comp_init (DT.var _) hh.comp_init).imp
      ((ih₁ hf.comp_init hg.comp_init (DT.var _) fun i => (hv i).comp_init).imp
        (ih₂ hf.comp_init hg.comp_init (DT.var _) fun i => (hv i).comp_init))))
  | @all k φ ih =>
    intro m f g h v hf hg hh hv
    refine (DP.mem hh hf).and (DP.all ?_)
    let w : Fin (k + 1) → (Fin (m + 1) → V) → V :=
      Fin.snoc (α := fun _ => (Fin (m + 1) → V) → V) (fun i c => v i (Fin.init c))
        fun c => c (Fin.last m)
    have hw : ∀ i, DT (w i) := by
      refine Fin.lastCases ?_ fun i => ?_
      · simpa [w] using DT.var (V := V) (Fin.last m)
      · simpa [w] using (hv i).comp_init
    refine (ih hf.comp_init hg.comp_init hh.comp_init hw).congr fun c => iff_of_eq (congrArg _ ?_)
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [w]

section

variable {P R p q : V} {n : ℕ} {φ ψ : L.BoundedFormula Empty n} {v : Fin n → V}

theorem Forces.mem (h : Forces P R φ p v) : p ∈ P := by
  cases φ with
  | falsum => exact h.elim
  | equal => exact FEq.mem h
  | rel r ts => cases r; exact h.1
  | imp => exact h.1
  | all => exact h.1

theorem Forces.mono (hP : IsPoset P R) (h : Forces P R φ p v) (hq : Le P R q p) :
    Forces P R φ q v := by
  induction φ with
  | falsum => exact h
  | equal => exact FEq.mono hP h hq
  | rel r ts => cases r; exact FMem.mono hP h hq
  | imp => exact ⟨hq.1, fun r hr => h.2 r (hP.trans hr hq)⟩
  | all φ ih => exact ⟨hq.1, fun a => ih (h.2 a)⟩

/-- What is forced densely below `p` is forced by `p`. -/
theorem Forces.of_dense (hP : IsPoset P R) (hp : p ∈ P)
    (h : ∀ q, Le P R q p → ∃ r, Le P R r q ∧ Forces P R φ r v) : Forces P R φ p v := by
  induction φ generalizing p with
  | falsum => exact (h p (hP.refl hp)).choose_spec.2
  | equal => exact FEq.of_dense hP hp h
  | rel r ts => cases r; exact FMem.of_dense hP hp h
  | imp φ ψ _ ih =>
    refine ⟨hp, fun q hq hφ => ih hq.1 fun r hr => ?_⟩
    obtain ⟨r', hr', h'⟩ := h r (hP.trans hr hq)
    exact ⟨r', hr', h'.2 r' (hP.refl hr'.1) (hφ.mono hP (hP.trans hr' hr))⟩
  | all φ ih =>
    refine ⟨hp, fun a => ih hp fun q hq => ?_⟩
    obtain ⟨r, hr, h'⟩ := h q hq
    exact ⟨r, hr, h'.2 a⟩

theorem forces_not : Forces P R ∼φ p v ↔ p ∈ P ∧ ∀ q, Le P R q p → ¬ Forces P R φ q v := Iff.rfl

/-- Some extension of each condition decides a formula. -/
theorem exists_decides (hP : IsPoset P R) (φ : L.BoundedFormula Empty n) (v : Fin n → V)
    (hp : p ∈ P) : ∃ q, Le P R q p ∧ (Forces P R φ q v ∨ Forces P R ∼φ q v) := by
  by_cases h : ∃ q, Le P R q p ∧ Forces P R φ q v
  · obtain ⟨q, hq, h⟩ := h; exact ⟨q, hq, .inl h⟩
  · exact ⟨p, hP.refl hp, .inr ⟨hp, fun q hq h' => h ⟨q, hq, h'⟩⟩⟩

end

end SetModel
