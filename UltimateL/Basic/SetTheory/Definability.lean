module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Tactic.DefEqTransformations
public import Mathlib.Tactic.FinCases
public meta import UltimateL.Basic.SetTheory.DefnAttr

/-!
# The language of set theory and definable predicates

`SetModel.L` is the first-order language with one binary relation, membership. A structure `V` for
it carries the notation `x ∈ y`, with no assumption of well-foundedness.

`DP P` says that the predicate `P` of `n` variables is definable over `V` with parameters, and
`DT f` that the function `f` of `n` variables has a definable graph. The tactic `prove_def` proves such
goals by recursion on the expression.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-- The only relation symbol of the language of set theory. -/
inductive Rel : ℕ → Type
  | mem : Rel 2

/-- The language of set theory. -/
def L : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

variable {V : Type u} [L.Structure V]

/-- Membership in a structure for the language of set theory. -/
instance instMembership : Membership V V :=
  ⟨fun y x => Structure.RelMap (L := L) (M := V) Rel.mem ![x, y]⟩

/-- The atomic formula `s ∈ t`. -/
def memF {α : Type} {n : ℕ} (s t : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := L) Rel.mem s t

@[simp] theorem realize_memF {α : Type} {n : ℕ} (s t : L.Term (α ⊕ Fin n)) (v : α → V)
    (c : Fin n → V) : (memF s t).Realize v c ↔
      s.realize (Sum.elim v c) ∈ t.realize (Sum.elim v c) := by
  exact BoundedFormula.realize_rel₂

/-- `P` is definable over `V`, with parameters. -/
def DP {n : ℕ} (P : (Fin n → V) → Prop) : Prop :=
  (Set.univ : Set V).Definable L {c | P c}

/-- The graph of `f` is definable over `V`, with parameters. -/
def DT {n : ℕ} (f : (Fin n → V) → V) : Prop :=
  (Set.univ : Set V).DefinableFun L f

namespace DP

variable {n : ℕ} {P Q : (Fin n → V) → Prop}

theorem congr (hP : DP P) (h : ∀ c, Q c ↔ P c) : DP Q := by
  have : Q = P := funext fun c => propext (h c)
  exact this ▸ hP

theorem and (hP : DP P) (hQ : DP Q) : DP fun c => P c ∧ Q c := Set.Definable.inter hP hQ

theorem or (hP : DP P) (hQ : DP Q) : DP fun c => P c ∨ Q c := Set.Definable.union hP hQ

theorem not (hP : DP P) : DP fun c => ¬ P c := Set.Definable.compl hP

theorem imp (hP : DP P) (hQ : DP Q) : DP fun c => P c → Q c :=
  (hP.not.or hQ).congr fun _ => imp_iff_not_or

theorem iff (hP : DP P) (hQ : DP Q) : DP fun c => P c ↔ Q c :=
  ((hP.imp hQ).and (hQ.imp hP)).congr fun _ => iff_iff_implies_and_implies

/-- Renaming of variables. -/
theorem rename {m : ℕ} (hP : DP P) (g : Fin n → Fin m) : DP fun c : Fin m → V => P (c ∘ g) :=
  Set.Definable.preimage_comp g hP

theorem ex {P : (Fin n → V) → V → Prop}
    (hP : DP fun c : Fin (n + 1) → V => P (Fin.init c) (c (Fin.last n))) :
    DP fun c => ∃ x, P c x := by
  have h := Set.Definable.image_comp (f := (Fin.castSucc : Fin n → Fin (n + 1))) hP
  refine DP.congr (P := fun c => c ∈ (fun g : Fin (n + 1) → V => g ∘ Fin.castSucc) ''
    {c | P (Fin.init c) (c (Fin.last n))}) h fun c => ?_
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Fin.snoc c x, by simpa using hx, by ext i; simp⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨_, hd⟩

theorem all {P : (Fin n → V) → V → Prop}
    (hP : DP fun c : Fin (n + 1) → V => P (Fin.init c) (c (Fin.last n))) :
    DP fun c => ∀ x, P c x :=
  (DP.ex (P := fun c x => ¬ P c x) hP.not).not.congr fun c => by simp

/-- Weakening by one variable. -/
theorem init (hP : DP P) : DP fun c : Fin (n + 1) → V => P (Fin.init c) := hP.rename Fin.castSucc

theorem const (p : Prop) : DP fun _ : Fin n → V => p := by
  by_cases h : p
  · simp [DP, h]
  · simp [DP, h]

/-- Every formula defines a predicate. -/
theorem of_formula (φ : L.BoundedFormula Empty n) :
    DP fun c : Fin n → V => φ.Realize Empty.elim c := by
  refine Set.Definable.mono (A := ∅) ?_ (Set.empty_subset _)
  refine Set.empty_definable_iff.2 ⟨φ.toFormula.relabel (Sum.elim Empty.elim id), ?_⟩
  ext c
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel,
    BoundedFormula.realize_toFormula]
  have : (c ∘ Sum.elim Empty.elim id) ∘ Sum.inl = (Empty.elim : Empty → V) := funext fun e => e.elim
  rw [this]; rfl

/-- Substitution of definable functions in a definable predicate. -/
theorem subst {k : ℕ} {P : (Fin k → V) → Prop} (hP : DP P) {t : Fin k → (Fin n → V) → V}
    (ht : ∀ i, DT (t i)) : DP fun c => P fun i => t i c :=
  Set.Definable.preimage_map (F := fun c i => t i c) ht hP

end DP

namespace DT

variable {n : ℕ}

theorem var (i : Fin n) : DT fun c : Fin n → V => c i := Set.DefinableFun.proj L

theorem const (a : V) : DT fun _ : Fin n → V => a :=
  L.definableFun_const (Fin n) (Set.mem_univ a)

theorem init_var (i : Fin n) : DT fun c : Fin (n + 1) → V => Fin.init c i :=
  var i.castSucc

/-- A definable function of the variables other than the last one. -/
theorem comp_init {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c : Fin (n + 1) → V => f (Fin.init c) :=
  hf.preimage_comp (Option.map Fin.castSucc)

end DT

namespace DP

variable {n : ℕ} {f g : (Fin n → V) → V}

@[defn] theorem mem (hf : DT f) (hg : DT g) : DP fun c => f c ∈ g c := by
  have h := (of_formula (V := V) (n := 2)
    (memF (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))).subst (t := ![f, g])
    (fun i => by fin_cases i <;> assumption)
  exact h.congr fun c => by simp

theorem eq (hf : DT f) (hg : DT g) : DP fun c => f c = g c :=
  Set.DefinableFun.ofPred_eq hf hg

theorem ne (hf : DT f) (hg : DT g) : DP fun c => f c ≠ g c := (eq hf hg).not

/-- Substitution in a definable predicate of one variable. -/
theorem comp₁ {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0)) (hf : DT f) :
    DP fun c => P (f c) :=
  hP.subst (t := fun _ => f) fun _ => hf

/-- Substitution in a definable predicate of two variables. -/
theorem comp₂ {P : V → V → Prop} (hP : DP fun c : Fin 2 → V => P (c 0) (c 1)) (hf : DT f)
    (hg : DT g) : DP fun c => P (f c) (g c) :=
  hP.subst (t := ![f, g]) fun i => by fin_cases i <;> assumption

/-- Substitution in a definable predicate of three variables. -/
theorem comp₃ {P : V → V → V → Prop} (hP : DP fun c : Fin 3 → V => P (c 0) (c 1) (c 2))
    {h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => P (f c) (g c) (h c) :=
  hP.subst (t := ![f, g, h]) fun i => by fin_cases i <;> assumption

/-- Substitution in a definable predicate of four variables. -/
theorem comp₄ {P : V → V → V → V → Prop}
    (hP : DP fun c : Fin 4 → V => P (c 0) (c 1) (c 2) (c 3)) {h k : (Fin n → V) → V}
    (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => P (f c) (g c) (h c) (k c) :=
  hP.subst (t := ![f, g, h, k]) fun i => by fin_cases i <;> assumption

/-- Substitution in a definable predicate of five variables. -/
theorem comp₅ {P : V → V → V → V → V → Prop}
    (hP : DP fun c : Fin 5 → V => P (c 0) (c 1) (c 2) (c 3) (c 4))
    {h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hl : DT l) :
    DP fun c => P (f c) (g c) (h c) (k c) (l c) :=
  hP.subst (t := ![f, g, h, k, l]) fun i => by fin_cases i <;> assumption

/-- A definable predicate of parameters and one more variable, after substitution. -/
theorem closed₁ {k : ℕ} {P : (Fin k → V) → V → Prop}
    (hP : DP fun c : Fin (k + 1) → V => P (Fin.init c) (c (Fin.last k))) {m : ℕ}
    {t : Fin k → (Fin m → V) → V} {g : (Fin m → V) → V} (ht : ∀ i, DT (t i)) (hg : DT g) :
    DP fun c => P (fun i => t i c) (g c) := by
  have h := hP.subst (t := Fin.snoc (α := fun _ => (Fin m → V) → V) t g)
    (Fin.lastCases (by simpa using hg) fun i => by simpa using ht i)
  simpa [Fin.init_def] using h

/-- A definable predicate of parameters and two more variables, after substitution. -/
theorem closed₂ {k : ℕ} {P : (Fin k → V) → V → V → Prop}
    (hP : DP fun c : Fin (k + 2) → V =>
      P (Fin.init (Fin.init c)) (Fin.init c (Fin.last k)) (c (Fin.last (k + 1)))) {m : ℕ}
    {t : Fin k → (Fin m → V) → V} {g h : (Fin m → V) → V} (ht : ∀ i, DT (t i)) (hg : DT g)
    (hh : DT h) : DP fun c => P (fun i => t i c) (g c) (h c) := by
  have h' := closed₁ (k := k + 1) (P := fun c y => P (Fin.init c) (c (Fin.last k)) y) hP
    (t := Fin.snoc (α := fun _ => (Fin m → V) → V) t g) (g := h)
    (Fin.lastCases (by simpa using hg) fun i => by simpa using ht i) hh
  simpa [Fin.init_def] using h'

end DP

namespace DT

variable {n : ℕ} {f g : (Fin n → V) → V}

/-- A function is definable when its graph is. -/
theorem of_graph (h : DP fun c : Fin (n + 1) → V => c (Fin.last n) = f (Fin.init c)) : DT f := by
  have h' := h.rename (m := n + 1) id
  let e : Fin (n + 1) → Option (Fin n) := Fin.lastCases none some
  have he : (Set.univ : Set V).Definable L
      ((fun w : Option (Fin n) → V => w ∘ e) ⁻¹' {c | c (Fin.last n) = f (Fin.init c)}) :=
    Set.Definable.preimage_comp e h'
  have hset : f.tupleGraph =
      (fun w : Option (Fin n) → V => w ∘ e) ⁻¹' {c | c (Fin.last n) = f (Fin.init c)} := by
    ext w
    have hw : Fin.init (w ∘ e) = w ∘ some := by ext i; simp [Fin.init, e]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hw, Function.tupleGraph]
    simp [e, eq_comm]
  exact (congrArg _ hset).mpr he

/-- Substitution of definable functions in a definable function. -/
theorem subst {k : ℕ} {f : (Fin k → V) → V} (hf : DT f) {t : Fin k → (Fin n → V) → V}
    (ht : ∀ i, DT (t i)) : DT fun c => f fun i => t i c :=
  Set.DefinableFun.comp (g := fun c i => t i c) ht hf

/-- A definable function of parameters and one more variable, after substitution. -/
theorem closed₁ {k : ℕ} {F : (Fin k → V) → V → V}
    (hF : DT fun c : Fin (k + 1) → V => F (Fin.init c) (c (Fin.last k))) {m : ℕ}
    {t : Fin k → (Fin m → V) → V} {g : (Fin m → V) → V} (ht : ∀ i, DT (t i)) (hg : DT g) :
    DT fun c => F (fun i => t i c) (g c) := by
  have h := hF.subst (t := Fin.snoc (α := fun _ => (Fin m → V) → V) t g)
    (Fin.lastCases (by simpa using hg) fun i => by simpa using ht i)
  simpa [Fin.init_def] using h

/-- A definable function of parameters and two more variables, after substitution. -/
theorem closed₂ {k : ℕ} {F : (Fin k → V) → V → V → V}
    (hF : DT fun c : Fin (k + 2) → V =>
      F (Fin.init (Fin.init c)) (Fin.init c (Fin.last k)) (c (Fin.last (k + 1)))) {m : ℕ}
    {t : Fin k → (Fin m → V) → V} {g h : (Fin m → V) → V} (ht : ∀ i, DT (t i)) (hg : DT g)
    (hh : DT h) : DT fun c => F (fun i => t i c) (g c) (h c) := by
  have h' := closed₁ (k := k + 1) (F := fun c y => F (Fin.init c) (c (Fin.last k)) y) hF
    (t := Fin.snoc (α := fun _ => (Fin m → V) → V) t g) (g := h)
    (Fin.lastCases (by simpa using hg) fun i => by simpa using ht i) hh
  simpa [Fin.init_def] using h'

/-- An operation of one variable applied to a definable function. -/
theorem comp₁ {F : V → V} (hF : DP fun c : Fin 2 → V => c 1 = F (c 0)) (hf : DT f) :
    DT fun c => F (f c) := by
  refine of_graph ?_
  exact DP.comp₂ (P := fun x y => y = F x) hF (f := fun c => f (Fin.init c))
    (g := fun c => c (Fin.last n)) (hf.preimage_comp (Option.map Fin.castSucc)) (var _)

/-- An operation of two variables applied to definable functions. -/
theorem comp₂ {F : V → V → V} (hF : DP fun c : Fin 3 → V => c 2 = F (c 0) (c 1)) (hf : DT f)
    (hg : DT g) : DT fun c => F (f c) (g c) := by
  refine of_graph ?_
  exact DP.comp₃ (P := fun x y z => z = F x y) hF (f := fun c => f (Fin.init c))
    (g := fun c => g (Fin.init c)) (h := fun c => c (Fin.last n))
    (hf.preimage_comp (Option.map Fin.castSucc)) (hg.preimage_comp (Option.map Fin.castSucc))
    (var _)

/-- Definition by cases. -/
@[defn] protected theorem ite {P : (Fin n → V) → Prop} [∀ c, Decidable (P c)] (hP : DP P)
    (hf : DT f) (hg : DT g) : DT fun c => if P c then f c else g c := by
  refine of_graph (((hP.init.and (DP.eq (var (Fin.last n)) hf.comp_init)).or
    (hP.init.not.and (DP.eq (var (Fin.last n)) hg.comp_init))).congr fun c => ?_)
  by_cases h : P (Fin.init c) <;> simp [h]

end DT

section Test

example (a : V) : DP fun c : Fin 1 → V => ∀ y, y ∈ c 0 → ∃ z, z ∈ a ∧ (y = z ∨ ¬ z ∈ c 0) := by
  prove_def

end Test

end SetModel
