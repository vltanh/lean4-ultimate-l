module

public import UltimateL.Basic.Forcing.Relation
public import UltimateL.Basic.Forcing.Filter
public import UltimateL.Basic.SetTheory.UniformRecursion

/-!
# The forcing relation in all models of ZF

`UP.forces`: for each formula one formula defines its forcing relation in all models of ZF. It rests on the uniform definitions of the check names
(`UT.chk`), of the name of the generic filter (`UT.genN`) and of the forcing relation of the atomic formulas (`UP.fEq`, `UP.fMem`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {n : ℕ} {f g h k l : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.fEq (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) (hl : UT l) :
    UP fun A c => FEq (f A c) (g A c) (h A c) (k A c) (l A c) := by unfold FEq Bisim Match; prove_up

@[defnu] protected theorem UP.fMem (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) (hl : UT l) :
    UP fun A c => FMem (f A c) (g A c) (h A c) (k A c) (l A c) := by unfold FMem; prove_up

@[defnu] protected theorem UT.chk (hf : UT f) : UT fun A c => chk (f A c) := by unfold SetModel.chk; prove_up

@[defnu] protected theorem UT.genN (hf : UT f) : UT fun A c => genN (f A c) := by unfold SetModel.genN SetModel.selN SetModel.nm; prove_up

/-- The value of a term is uniformly definable. -/
theorem UT.tv {m : ℕ} {v : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A} (hv : ∀ i, UT (v i)) (t : L.Term (Empty ⊕ Fin n)) :
    UT fun A c => SetModel.tv t fun i => v i A c := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact hv i
  | func f _ => exact f.elim

/-- One formula defines the forcing relation for `φ` in all models of ZF. -/
theorem UP.forces (φ : L.BoundedFormula Empty n) : ∀ {m : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin m → A) → A} {v : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A},
    UT f → UT g → UT h → (∀ i, UT (v i)) → UP fun A c => Forces (f A c) (g A c) φ (h A c) fun i => v i A c := by
  induction φ with
  | falsum => exact fun _ _ _ _ => UP.false
  | equal t₁ t₂ => exact fun hf hg hh hv => UP.fEq hf hg hh (UT.tv hv t₁) (UT.tv hv t₂)
  | rel r ts =>
    cases r
    exact fun hf hg hh hv => UP.fMem hf hg hh (UT.tv hv (ts 0)) (UT.tv hv (ts 1))
  | imp φ ψ ih₁ ih₂ =>
    intro m f g h v hf hg hh hv
    refine (UP.mem hh hf).and (UP.all (UP.imp ?_ ((ih₁ hf.comp_init hg.comp_init (.var _) fun i => (hv i).comp_init).imp
      (ih₂ hf.comp_init hg.comp_init (.var _) fun i => (hv i).comp_init))))
    unfold Le; prove_up
  | @all k φ ih =>
    intro m f g h v hf hg hh hv
    refine (UP.mem hh hf).and (UP.all ?_)
    let w : Fin (k + 1) → ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A :=
      Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A) (fun i A c => v i A (Fin.init c)) fun _ c => c (Fin.last m)
    have hw : ∀ i, UT (w i) := by
      refine Fin.lastCases ?_ fun i => ?_
      · simpa [w] using UT.var (Fin.last m)
      · simpa [w] using (hv i).comp_init
    refine (ih hf.comp_init hg.comp_init hh.comp_init hw).congr fun A c => iff_of_eq (congrArg _ ?_)
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [w]

end SetModel
