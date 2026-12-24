module

public import UltimateL.Basic.SetTheory.Elementary
public import UltimateL.Basic.SetTheory.RankAlgebra
public import UltimateL.Basic.SetTheory.UniformAttr
public meta import UltimateL.Basic.SetTheory.UniformAttr

/-!
# Notions defined by one formula in all models

`UP P` says that one formula without parameters defines the predicate `P` in every model of ZF, and `UT f` that one
formula defines the graph of `f` in every model. So the formula has the same meaning in a model of ZFC and in its inner models of ZF, such as `L(X)`. A condition of a forcing notion can force a notion of this kind, and the
forced statement can be transferred to another model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-- A model of ZF. -/
structure ZModel : Type (u + 1) where
  /-- The universe of the model. -/
  carrier : Type u
  [str : L.Structure carrier]
  [zf : IsZF carrier]

instance : CoeSort ZModel.{u} (Type u) := ⟨ZModel.carrier⟩

attribute [instance] ZModel.str ZModel.zf

variable {n : ℕ}

/-- One formula defines the predicate `P` in all models. -/
def UP (P : ∀ A : ZModel.{u}, (Fin n → A) → Prop) : Prop :=
  ∃ φ : L.BoundedFormula Empty n, ∀ (A : ZModel.{u}) (c : Fin n → A), P A c ↔ φ.Realize Empty.elim c

/-- One formula defines the graph of `f` in all models. -/
def UT (f : ∀ A : ZModel.{u}, (Fin n → A) → A) : Prop :=
  UP fun A (c : Fin (n + 1) → A) => c (Fin.last n) = f A (Fin.init c)

namespace UP

variable {P Q : ∀ A : ZModel.{u}, (Fin n → A) → Prop}

theorem congr (h : UP P) (h1 : ∀ A c, Q A c ↔ P A c) : UP Q :=
  let ⟨φ, h⟩ := h; ⟨φ, fun A c => (h1 A c).trans (h A c)⟩

theorem imp (h : UP P) (h' : UP Q) : UP fun A c => P A c → Q A c := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, h'⟩ := h'
  exact ⟨φ.imp ψ, fun A c => (imp_congr (h A c) (h' A c)).trans BoundedFormula.realize_imp.symm⟩

theorem not (h : UP P) : UP fun A c => ¬ P A c := by
  obtain ⟨φ, h⟩ := h
  exact ⟨∼φ, fun A c => (not_congr (h A c)).trans BoundedFormula.realize_not.symm⟩

theorem and (h : UP P) (h' : UP Q) : UP fun A c => P A c ∧ Q A c :=
  (h.imp h'.not).not.congr fun _ _ => by tauto

theorem or (h : UP P) (h' : UP Q) : UP fun A c => P A c ∨ Q A c :=
  (h.not.imp h').congr fun _ _ => by tauto

theorem iff (h : UP P) (h' : UP Q) : UP fun A c => P A c ↔ Q A c :=
  ((h.imp h').and (h'.imp h)).congr fun _ _ => by tauto

theorem rename {m : ℕ} (h : UP P) (g : Fin n → Fin m) : UP fun A (c : Fin m → A) => P A (c ∘ g) :=
  let ⟨φ, h⟩ := h; ⟨renameF g φ, fun A _ => (h A _).trans (realize_renameF ..).symm⟩

theorem init (h : UP P) : UP fun A (c : Fin (n + 1) → A) => P A (Fin.init c) := h.rename Fin.castSucc

theorem all {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (h : UP fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : UP fun A c => ∀ x, P A c x := by
  obtain ⟨φ, h⟩ := h
  refine ⟨∀' φ, fun A c => ?_⟩
  rw [BoundedFormula.realize_all]
  exact forall_congr' fun x => by rw [← h]; simp

theorem ex {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (h : UP fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : UP fun A c => ∃ x, P A c x :=
  (UP.all (P := fun A c x => ¬ P A c x) h.not).not.congr fun _ _ => by simp

theorem var_eq (i j : Fin n) : UP fun A (c : Fin n → A) => c i = c j :=
  ⟨(Term.var (Sum.inr i)) =' (Term.var (Sum.inr j)), fun _ c => by simp⟩

theorem var_mem (i j : Fin n) : UP fun A (c : Fin n → A) => c i ∈ c j :=
  ⟨(Term.var (Sum.inr i)) ∈' (Term.var (Sum.inr j)), fun _ c => by simp⟩

theorem false : UP fun A (_ : Fin n → A) => False := ⟨⊥, fun _ _ => Iff.rfl⟩

theorem true : UP fun A (_ : Fin n → A) => True := (UP.not .false).congr fun _ _ => by simp

/-- The predicate is definable in each model. -/
theorem dp (h : UP P) (A : ZModel.{u}) : DP (P A) := let ⟨φ, h⟩ := h; (DP.of_formula φ).congr (h A)

/-- Substitution of a definable function for the last variable. -/
theorem inst {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f)
    (h : UP fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : UP fun A c => P A c (f A c) :=
  (UP.ex (P := fun A c x => x = f A c ∧ P A c x) (hf.and h)).congr fun _ _ => by simp

end UP

namespace UT

variable {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem var (i : Fin n) : UT fun A (c : Fin n → A) => c i := UP.var_eq (Fin.last n) i.castSucc

theorem comp_init (h : UT f) : UT fun A (c : Fin (n + 1) → A) => f A (Fin.init c) := by
  refine (h.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n + 1)))).congr fun A c => ?_
  rw [show Fin.init (c ∘ Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n + 1))) = Fin.init (Fin.init c) by
    ext i; simp [Fin.init] ]
  simp

end UT

namespace UP

variable {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem eq (hf : UT f) (hg : UT g) : UP fun A c => f A c = g A c :=
  UP.inst (P := fun A c x => x = g A c) hf hg

@[defnu] theorem mem (hf : UT f) (hg : UT g) : UP fun A c => f A c ∈ g A c :=
  UP.inst (P := fun A c x => x ∈ g A c) hf
    (UP.inst (P := fun _ c x => c (Fin.last n) ∈ x) hg.comp_init (UP.var_mem (Fin.last n).castSucc (Fin.last (n + 1))))

theorem ne (hf : UT f) (hg : UT g) : UP fun A c => f A c ≠ g A c := (UP.eq hf hg).not

@[defnu] theorem subset (hf : UT f) (hg : UT g) : UP fun A c => f A c ⊆ g A c :=
  (by prove_up : UP fun A c => ∀ z, z ∈ f A c → z ∈ g A c).congr fun _ _ => Iff.rfl

/-- A bounded universal quantifier. -/
theorem ball {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : UT f)
    (h : UP fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : UP fun A c => ∀ x, x ∈ f A c → P A c x :=
  UP.all (P := fun A c x => x ∈ f A c → P A c x) ((UP.mem (.var _) hf.comp_init).imp h)

end UP

namespace UT

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem of_mem (h : UP fun A (c : Fin (n + 1) → A) => c (Fin.last n) ∈ f A (Fin.init c)) : UT f := by
  refine (UP.all (P := fun A c z => z ∈ c (Fin.last n) ↔ z ∈ f A (Fin.init c))
    (UP.iff (UP.var_mem (Fin.last (n + 1)) (Fin.last n).castSucc) ((h.rename (Fin.snoc (fun i => i.castSucc.castSucc)
      (Fin.last (n + 1)))).congr fun A c => ?_))).congr fun A c => ⟨fun h z => h ▸ Iff.rfl, fun h => ext h⟩
  rw [show Fin.init (c ∘ Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n + 1))) = Fin.init (Fin.init c) by
    ext i; simp [Fin.init] ]
  simp

@[defnu] protected theorem upair (hf : UT f) (hg : UT g) : UT fun A c => SetModel.upair (f A c) (g A c) :=
  .of_mem (((UP.eq (.var (Fin.last n)) hf.comp_init).or (UP.eq (.var (Fin.last n)) hg.comp_init)).congr fun _ _ => by simp)

@[defnu] protected theorem opair (hf : UT f) (hg : UT g) : UT fun A c => SetModel.opair (f A c) (g A c) :=
  (hf.upair hf).upair (hf.upair hg)

@[defnu] protected theorem sUnion (hf : UT f) : UT fun A c => SetModel.sUnion (f A c) :=
  .of_mem ((UP.ex (P := fun A c y => y ∈ f A (Fin.init c) ∧ c (Fin.last n) ∈ y)
    ((UP.mem (.var _) hf.comp_init.comp_init).and (UP.var_mem _ _))).congr fun _ _ => by simp)

@[defnu] protected theorem inter (hf : UT f) (hg : UT g) : UT fun A c => f A c ∩ g A c :=
  .of_mem (((UP.mem (.var (Fin.last n)) hf.comp_init).and (UP.mem (.var (Fin.last n)) hg.comp_init)).congr fun _ _ => by simp)

@[defnu] protected theorem dom (hf : UT f) : UT fun A c => SetModel.dom (f A c) :=
  .of_mem ((UP.ex (P := fun A c y => SetModel.opair (c (Fin.last n)) y ∈ f A (Fin.init c))
    (UP.mem (.opair (.var (Fin.last n).castSucc) (.var _)) hf.comp_init.comp_init)).congr fun _ _ => by simp)

@[defnu] protected theorem app (hf : UT f) (hg : UT g) : UT fun A c => SetModel.app (f A c) (g A c) :=
  .of_mem ((UP.ex (P := fun A c y => SetModel.opair (g A (Fin.init c)) y ∈ f A (Fin.init c) ∧ c (Fin.last n) ∈ y)
    ((UP.mem (.opair hg.comp_init.comp_init (.var _)) hf.comp_init.comp_init).and (UP.var_mem _ _))).congr
      fun _ _ => by rw [mem_app])

@[defnu] theorem empty : UT fun A (_ : Fin n → A) => (∅ : A) := .of_mem (UP.false.congr fun _ _ => by simp)

@[defnu] protected theorem power (hf : UT f) : UT fun A c => SetModel.power (f A c) :=
  .of_mem ((by prove_up : UP fun A (c : Fin (n + 1) → A) => c (Fin.last n) ⊆ f A (Fin.init c)).congr fun _ _ => mem_power)

@[defnu] protected theorem union (hf : UT f) (hg : UT g) : UT fun A c => f A c ∪ g A c :=
  .of_mem ((by prove_up : UP fun A (c : Fin (n + 1) → A) =>
    c (Fin.last n) ∈ f A (Fin.init c) ∨ c (Fin.last n) ∈ g A (Fin.init c)).congr fun _ _ => mem_union)

@[defnu] protected theorem sdiff (hf : UT f) (hg : UT g) : UT fun A c => f A c \ g A c :=
  .of_mem ((by prove_up : UP fun A (c : Fin (n + 1) → A) =>
    c (Fin.last n) ∈ f A (Fin.init c) ∧ c (Fin.last n) ∉ g A (Fin.init c)).congr fun _ _ => mem_sdiff)

@[defnu] protected theorem sep {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : UT f)
    (hP : UP fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) :
    UT fun A c => SetModel.sep (f A c) (P A c) :=
  .of_mem (((UP.mem (.var _) hf.comp_init).and hP).congr fun A _ => mem_sep ((hP.dp A).fix _))

@[defnu] protected theorem omega : UT fun A (_ : Fin n → A) => (omega : A) :=
  .of_mem ((by prove_up : UP fun A (c : Fin (n + 1) → A) => ∀ w, IsInductive w → c (Fin.last n) ∈ w).congr
    fun _ _ => mem_omega)

end UT

end SetModel
