module

public import Mathlib.Data.Finset.Sum
public import UltimateL.Basic.SetTheory.Definability

/-!
# Zermelo set theory with transitive closures, and ZFC

The theories `ZT` and `ZFC` are sets of sentences of the language of set theory.

* `ZT` has extensionality, pairing, union, power set, infinity, foundation, the separation schema,
  and the axiom that every set is an element of a transitive set. Every rank `V_θ` with `θ > ω` a
  limit satisfies it.
* `ZFC` has the usual axioms: those of `ZT` other than transitive sets, the replacement schema and
  choice.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

@[inherit_doc] scoped infix:88 " ∈' " => memF

/-- Extensionality. -/
def axExt : L.Sentence := ∀' ∀' ((∀' ((&2 ∈' &0) ⇔ (&2 ∈' &1))) ⟹ (&0 =' &1))

/-- Unordered pairs. -/
def axPair : L.Sentence := ∀' ∀' ∃' ∀' ((&3 ∈' &2) ⇔ ((&3 =' &0) ⊔ (&3 =' &1)))

/-- Unions. -/
def axUnion : L.Sentence := ∀' ∃' ∀' ((&2 ∈' &1) ⇔ ∃' ((&3 ∈' &0) ⊓ (&2 ∈' &3)))

/-- Power sets. -/
def axPower : L.Sentence := ∀' ∃' ∀' ((&2 ∈' &1) ⇔ ∀' ((&3 ∈' &2) ⟹ (&3 ∈' &0)))

/-- Infinity: a set with an empty element, closed under `x ↦ x ∪ {x}`. -/
def axInf : L.Sentence :=
  ∃' ((∃' ((&1 ∈' &0) ⊓ ∀' ∼(&2 ∈' &1))) ⊓
    ∀' ((&1 ∈' &0) ⟹ ∃' ((&2 ∈' &0) ⊓ ∀' ((&3 ∈' &2) ⇔ ((&3 ∈' &1) ⊔ (&3 =' &1))))))

/-- Foundation: a nonempty set has an element disjoint from it. -/
def axFound : L.Sentence :=
  ∀' ((∃' (&1 ∈' &0)) ⟹ ∃' ((&1 ∈' &0) ⊓ ∀' ((&2 ∈' &1) ⟹ ∼(&2 ∈' &0))))

/-- Every set is an element of a transitive set. -/
def axTrans : L.Sentence :=
  ∀' ∃' ((&0 ∈' &1) ⊓ ∀' ((&2 ∈' &1) ⟹ ∀' ((&3 ∈' &2) ⟹ (&3 ∈' &1))))

/-- Choice: a family of nonempty, pairwise disjoint sets has a set that meets each in one point. -/
def axChoice : L.Sentence :=
  ∀' ((∀' ((&1 ∈' &0) ⟹ ∃' (&2 ∈' &1))) ⟹
    (∀' ∀' (((&1 ∈' &0) ⊓ (&2 ∈' &0)) ⟹
      ((∃' ((&3 ∈' &1) ⊓ (&3 ∈' &2))) ⟹ (&1 =' &2)))) ⟹
    ∃' ∀' ((&2 ∈' &0) ⟹ ∃' ∀' (((&4 ∈' &1) ⊓ (&4 ∈' &2)) ⇔ (&4 =' &3))))

/-- The formula `φ` with its variables renamed by `g`. -/
def renameF {m n : ℕ} (g : Fin m → Fin n) (φ : L.BoundedFormula Empty m) :
    L.BoundedFormula Empty n :=
  (BoundedFormula.relabel (Sum.elim Empty.elim fun i => Sum.inr (g i)) φ.toFormula :
    L.BoundedFormula Empty (n + 0))

/-- Separation for `φ(c, x)`, with the parameters `c`. -/
def axSep (n : ℕ) (φ : L.BoundedFormula Empty (n + 1)) : L.Sentence :=
  BoundedFormula.alls (n := n) (∀' ∃' ∀' ((Term.var (Sum.inr (Fin.last (n + 2))) ∈'
      Term.var (Sum.inr (Fin.last (n + 1)).castSucc)) ⇔
    ((Term.var (Sum.inr (Fin.last (n + 2))) ∈'
      Term.var (Sum.inr (Fin.last n).castSucc.castSucc)) ⊓
      renameF (Fin.snoc (fun i => i.castSucc.castSucc.castSucc) (Fin.last (n + 2))) φ)))

/-- Replacement for `φ(c, x, y)`, with the parameters `c`: if `φ` is functional on `a`, the images
of the elements of `a` form a set. -/
def axRep (n : ℕ) (φ : L.BoundedFormula Empty (n + 2)) : L.Sentence :=
  BoundedFormula.alls (n := n) (∀' (
    (∀' ∀' ∀' ((Term.var (Sum.inr (Fin.last (n + 1)).castSucc.castSucc) ∈'
        Term.var (Sum.inr (Fin.last n).castSucc.castSucc.castSucc)) ⟹
      renameF (Fin.snoc (Fin.snoc (fun i => i.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (n + 1)).castSucc.castSucc) (Fin.last (n + 2)).castSucc) φ ⟹
      renameF (Fin.snoc (Fin.snoc (fun i => i.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (n + 1)).castSucc.castSucc) (Fin.last (n + 3))) φ ⟹
      Term.bdEqual (Term.var (Sum.inr (Fin.last (n + 2)).castSucc))
        (Term.var (Sum.inr (Fin.last (n + 3)))))) ⟹
    ∃' ∀' ((Term.var (Sum.inr (Fin.last (n + 2))) ∈'
        Term.var (Sum.inr (Fin.last (n + 1)).castSucc)) ⇔
      ∃' ((Term.var (Sum.inr (Fin.last (n + 3))) ∈'
          Term.var (Sum.inr (Fin.last n).castSucc.castSucc.castSucc)) ⊓
        renameF (Fin.snoc (Fin.snoc (fun i => i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 3))) (Fin.last (n + 2)).castSucc) φ))))

/-- Zermelo set theory with transitive closures. -/
def ZT : L.Theory :=
  {axExt, axPair, axUnion, axPower, axInf, axFound, axTrans} ∪
    Set.range fun φ : Σ n, L.BoundedFormula Empty (n + 1) => axSep φ.1 φ.2

/-- Zermelo-Fraenkel set theory with choice. -/
def ZFC : L.Theory :=
  {axExt, axPair, axUnion, axPower, axInf, axFound, axChoice} ∪
    (Set.range fun φ : Σ n, L.BoundedFormula Empty (n + 1) => axSep φ.1 φ.2) ∪
    Set.range fun φ : Σ n, L.BoundedFormula Empty (n + 2) => axRep φ.1 φ.2

variable {V : Type u} [L.Structure V]

theorem realize_renameF {m n : ℕ} (g : Fin m → Fin n) (φ : L.BoundedFormula Empty m)
    (v : Empty → V) (c : Fin n → V) :
    (renameF g φ).Realize v c ↔ φ.Realize Empty.elim (c ∘ g) := by
  have h : (renameF g φ).Realize v c ↔ φ.toFormula.Realize
      (Sum.elim v c ∘ Sum.elim Empty.elim fun i => Sum.inr (g i)) := by
    unfold renameF
    erw [BoundedFormula.realize_relabel]
    exact iff_of_eq (congrArg₂ _ rfl (Subsingleton.elim _ _))
  rw [h, BoundedFormula.realize_toFormula]
  exact iff_of_eq (congrArg₂ _ (funext fun e => e.elim) rfl)

/-- A definable predicate is given by a formula and finitely many parameters. -/
theorem DP.exists_formula {k : ℕ} {P : (Fin k → V) → Prop} (hP : DP P) :
    ∃ (n : ℕ) (φ : L.BoundedFormula Empty (n + k)) (a : Fin n → V),
      ∀ c, P c ↔ φ.Realize Empty.elim (Fin.append a c) := by
  classical
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hP
  let S := φ.freeVarFinset.toLeft
  let e := S.equivFin
  let g : φ.freeVarFinset → Empty ⊕ Fin (S.card + k) := fun x => match h : x.1 with
    | .inl a => .inr (Fin.castAdd k (e ⟨a, Finset.mem_toLeft.2 (h ▸ x.2)⟩))
    | .inr i => .inr (Fin.natAdd S.card i)
  refine ⟨S.card, (BoundedFormula.relabel id (φ.restrictFreeVar g) :
    L.BoundedFormula Empty (S.card + k + 0)), fun i => (e.symm i).1.1, fun c => ?_⟩
  have h : P c ↔ φ.Realize (Sum.elim (↑) c) := by
    simpa using Set.ext_iff.1 hφ c
  rw [h]
  erw [BoundedFormula.realize_relabel]
  symm
  refine (BoundedFormula.realize_restrictFreeVar (Sum.elim (↑) c) ?_).trans
    (iff_of_eq (congrArg₂ _ rfl (Subsingleton.elim _ _)))
  rintro ⟨x, hx⟩
  rcases x with a | i
  · simp [g]
  · simp [g]

/-- The laws of Zermelo set theory with transitive closures, as statements about `V`. -/
class IsZT (V : Type u) [L.Structure V] : Prop where
  ext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  pair : ∀ x y : V, ∃ p : V, ∀ z, z ∈ p ↔ z = x ∨ z = y
  union : ∀ x : V, ∃ u : V, ∀ z, z ∈ u ↔ ∃ y, y ∈ x ∧ z ∈ y
  power : ∀ x : V, ∃ p : V, ∀ y, y ∈ p ↔ ∀ z, z ∈ y → z ∈ x
  infinity : ∃ w : V, (∃ e, e ∈ w ∧ ∀ z, z ∉ e) ∧
    ∀ x, x ∈ w → ∃ y, y ∈ w ∧ ∀ z, z ∈ y ↔ z ∈ x ∨ z = x
  foundation : ∀ x : V, (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x
  trans : ∀ x : V, ∃ t : V, x ∈ t ∧ ∀ y, y ∈ t → ∀ z, z ∈ y → z ∈ t
  sep : ∀ P : V → Prop, DP (fun c : Fin 1 → V => P (c 0)) → ∀ a : V, ∃ b : V,
    ∀ x, x ∈ b ↔ x ∈ a ∧ P x

theorem realize_axSep {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) :
    V ⊨ axSep n φ ↔ ∀ (c : Fin n → V) (a : V), ∃ b : V, ∀ x, x ∈ b ↔
      x ∈ a ∧ φ.Realize Empty.elim (Fin.snoc c x) := by
  have key : ∀ (c : Fin n → V) (a b x : V),
      (Fin.snoc (Fin.snoc (Fin.snoc c a) b) x : Fin (n + 3) → V) ∘
        (Fin.snoc (fun i => i.castSucc.castSucc.castSucc) (Fin.last (n + 2))) =
      Fin.snoc c x := by
    intro c a b x
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  refine BoundedFormula.realize_alls.trans (forall_congr' fun c => ?_)
  rw [Subsingleton.elim (default : Empty → V) Empty.elim]
  simp [realize_renameF, key]

instance [h : V ⊨ ZT] : IsZT V := by
  have ax : ∀ φ ∈ ZT, V ⊨ φ := fun φ hφ => Theory.realize_sentence_of_mem ZT hφ
  have h1 := ax axExt (by simp [ZT])
  have h2 := ax axPair (by simp [ZT])
  have h3 := ax axUnion (by simp [ZT])
  have h4 := ax axPower (by simp [ZT])
  have h5 := ax axInf (by simp [ZT])
  have h6 := ax axFound (by simp [ZT])
  have h7 := ax axTrans (by simp [ZT])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [axExt, Sentence.Realize, Formula.Realize, Fin.snoc] using h1
  · simpa [axPair, Sentence.Realize, Formula.Realize, Fin.snoc] using h2
  · simpa [axUnion, Sentence.Realize, Formula.Realize, Fin.snoc] using h3
  · simpa [axPower, Sentence.Realize, Formula.Realize, Fin.snoc] using h4
  · simpa [axInf, Sentence.Realize, Formula.Realize, Fin.snoc] using h5
  · simpa [axFound, Sentence.Realize, Formula.Realize, Fin.snoc] using h6
  · simpa [axTrans, Sentence.Realize, Formula.Realize, Fin.snoc] using h7
  · intro P hP a
    obtain ⟨n, φ, c, hφ⟩ := hP.exists_formula
    obtain ⟨b, hb⟩ := (realize_axSep φ).1 (ax _ (Or.inr ⟨⟨n, φ⟩, rfl⟩)) c a
    refine ⟨b, fun x => (hb x).trans (and_congr_right fun _ => ?_)⟩
    rw [← Fin.append_right_eq_snoc c fun _ => x]
    exact (hφ fun _ => x).symm

end SetModel
