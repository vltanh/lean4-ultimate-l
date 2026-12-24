module

public import Mathlib.Data.Finset.Sum
public import UltimateL.Basic.SetTheory.Definability

/-!
# Zermelo set theory with transitive closures, ZF and ZFC

The theories `ZT`, `ZF` and `ZFC` are sets of sentences of the language of set theory.

* `ZT` has extensionality, pairing, union, power set, infinity, foundation, the separation schema,
  and the axiom that every set is an element of a transitive set. Every rank `V_θ` with `θ > ω` a
  limit satisfies it.
* `ZF` has the usual axioms: those of `ZT` other than transitive sets, and the replacement schema.
* `ZFC` has the axioms of `ZF` and choice.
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

/-- Zermelo-Fraenkel set theory. -/
def ZF : L.Theory :=
  {axExt, axPair, axUnion, axPower, axInf, axFound} ∪
    (Set.range fun φ : Σ n, L.BoundedFormula Empty (n + 1) => axSep φ.1 φ.2) ∪
    Set.range fun φ : Σ n, L.BoundedFormula Empty (n + 2) => axRep φ.1 φ.2

/-- Zermelo-Fraenkel set theory with choice. -/
def ZFC : L.Theory := ZF ∪ {axChoice}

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

/-- The laws of Zermelo set theory with foundation, as statements about `V`. -/
class IsZ (V : Type u) [L.Structure V] : Prop where
  ext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  pair : ∀ x y : V, ∃ p : V, ∀ z, z ∈ p ↔ z = x ∨ z = y
  union : ∀ x : V, ∃ u : V, ∀ z, z ∈ u ↔ ∃ y, y ∈ x ∧ z ∈ y
  power : ∀ x : V, ∃ p : V, ∀ y, y ∈ p ↔ ∀ z, z ∈ y → z ∈ x
  infinity : ∃ w : V, (∃ e, e ∈ w ∧ ∀ z, z ∉ e) ∧
    ∀ x, x ∈ w → ∃ y, y ∈ w ∧ ∀ z, z ∈ y ↔ z ∈ x ∨ z = x
  foundation : ∀ x : V, (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x
  sep : ∀ P : V → Prop, DP (fun c : Fin 1 → V => P (c 0)) → ∀ a : V, ∃ b : V,
    ∀ x, x ∈ b ↔ x ∈ a ∧ P x

/-- The laws of Zermelo set theory with transitive closures, as statements about `V`. -/
class IsZT (V : Type u) [L.Structure V] : Prop extends IsZ V where
  trans : ∀ x : V, ∃ t : V, x ∈ t ∧ ∀ y, y ∈ t → ∀ z, z ∈ y → z ∈ t

/-- The laws of Zermelo-Fraenkel set theory, as statements about `V`. -/
class IsZF (V : Type u) [L.Structure V] : Prop extends IsZ V where
  replacement : ∀ F : V → V → Prop, DP (fun c : Fin 2 → V => F (c 0) (c 1)) → ∀ a : V,
    (∀ x, x ∈ a → ∀ y z, F x y → F x z → y = z) → ∃ b : V, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ F x y

/-- The laws of Zermelo-Fraenkel set theory with choice, as statements about `V`. -/
class IsZFC (V : Type u) [L.Structure V] : Prop extends IsZF V where
  choice : ∀ a : V, (∀ x, x ∈ a → ∃ y, y ∈ x) →
    (∀ x y, x ∈ a → y ∈ a → (∃ z, z ∈ x ∧ z ∈ y) → x = y) →
    ∃ c : V, ∀ x, x ∈ a → ∃ y, ∀ z, z ∈ c ∧ z ∈ x ↔ z = y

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

theorem realize_axRep {n : ℕ} (φ : L.BoundedFormula Empty (n + 2)) :
    V ⊨ axRep n φ ↔ ∀ (c : Fin n → V) (a : V),
      (∀ x y z, x ∈ a → φ.Realize Empty.elim (Fin.snoc (Fin.snoc c x : Fin (n + 1) → V) y) →
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc c x : Fin (n + 1) → V) z) → y = z) →
      ∃ b : V, ∀ y, y ∈ b ↔
        ∃ x, x ∈ a ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc c x : Fin (n + 1) → V) y) := by
  have k1 : ∀ (c : Fin n → V) (a x y z : V),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc c a) x) y) z : Fin (n + 4) → V) ∘
        (Fin.snoc (Fin.snoc (fun i => i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 1)).castSucc.castSucc : Fin (n + 1) → Fin (n + 4))
            (Fin.last (n + 2)).castSucc) = Fin.snoc (Fin.snoc c x : Fin (n + 1) → V) y := by
    intro c a x y z
    ext i
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i <;> simp
  have k2 : ∀ (c : Fin n → V) (a x y z : V),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc c a) x) y) z : Fin (n + 4) → V) ∘
        (Fin.snoc (Fin.snoc (fun i => i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 1)).castSucc.castSucc : Fin (n + 1) → Fin (n + 4))
            (Fin.last (n + 3))) = Fin.snoc (Fin.snoc c x : Fin (n + 1) → V) z := by
    intro c a x y z
    ext i
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i <;> simp
  have k3 : ∀ (c : Fin n → V) (a b y x : V),
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc c a) b) y) x : Fin (n + 4) → V) ∘
        (Fin.snoc (Fin.snoc (fun i => i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 3)) : Fin (n + 1) → Fin (n + 4))
            (Fin.last (n + 2)).castSucc) = Fin.snoc (Fin.snoc c x : Fin (n + 1) → V) y := by
    intro c a b y x
    ext i
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i <;> simp
  refine BoundedFormula.realize_alls.trans (forall_congr' fun c => ?_)
  rw [Subsingleton.elim (default : Empty → V) Empty.elim]
  simp [realize_renameF, k1, k2, k3]

private theorem isZ_of_axioms (ax : ∀ φ ∈ ({axExt, axPair, axUnion, axPower, axInf, axFound} :
      Set L.Sentence), V ⊨ φ)
    (hs : ∀ n (φ : L.BoundedFormula Empty (n + 1)), V ⊨ axSep n φ) : IsZ V := by
  have h1 := ax axExt (by simp)
  have h2 := ax axPair (by simp)
  have h3 := ax axUnion (by simp)
  have h4 := ax axPower (by simp)
  have h5 := ax axInf (by simp)
  have h6 := ax axFound (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [axExt, Sentence.Realize, Formula.Realize, Fin.snoc] using h1
  · simpa [axPair, Sentence.Realize, Formula.Realize, Fin.snoc] using h2
  · simpa [axUnion, Sentence.Realize, Formula.Realize, Fin.snoc] using h3
  · simpa [axPower, Sentence.Realize, Formula.Realize, Fin.snoc] using h4
  · simpa [axInf, Sentence.Realize, Formula.Realize, Fin.snoc] using h5
  · simpa [axFound, Sentence.Realize, Formula.Realize, Fin.snoc] using h6
  · intro P hP a
    obtain ⟨n, φ, c, hφ⟩ := hP.exists_formula
    obtain ⟨b, hb⟩ := (realize_axSep φ).1 (hs n φ) c a
    refine ⟨b, fun x => (hb x).trans (and_congr_right fun _ => ?_)⟩
    rw [← Fin.append_right_eq_snoc c fun _ => x]
    exact (hφ fun _ => x).symm

instance [h : V ⊨ ZT] : IsZT V := by
  have ax : ∀ φ ∈ ZT, V ⊨ φ := fun φ hφ => Theory.realize_sentence_of_mem ZT hφ
  have := isZ_of_axioms (V := V)
    (fun φ hφ => ax φ (.inl (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ ⊢; tauto)))
    (fun n φ => ax _ (.inr ⟨⟨n, φ⟩, rfl⟩))
  have h7 := ax axTrans (by simp [ZT])
  exact ⟨by simpa [axTrans, Sentence.Realize, Formula.Realize, Fin.snoc] using h7⟩

instance [h : V ⊨ ZF] : IsZF V := by
  have ax : ∀ φ ∈ ZF, V ⊨ φ := fun φ hφ => Theory.realize_sentence_of_mem ZF hφ
  have := isZ_of_axioms (V := V) (fun φ hφ => ax φ (.inl (.inl hφ))) (fun n φ => ax _ (.inl (.inr ⟨⟨n, φ⟩, rfl⟩)))
  refine { replacement := fun F hF a hfun => ?_ }
  obtain ⟨n, φ, c, hφ⟩ := hF.exists_formula
  have key : ∀ x y, F x y ↔
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc c x : Fin (n + 1) → V) y) := fun x y => by
    refine (hφ ![x, y]).trans (iff_of_eq (congrArg _ ?_))
    ext i
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
    · rw [Fin.snoc_last]; exact Fin.append_right c ![x, y] 1
    · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact Fin.append_right c ![x, y] 0
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact Fin.append_left c ![x, y] k
  simp only [key] at hfun ⊢
  exact (realize_axRep φ).1 (ax _ (.inr ⟨⟨n, φ⟩, rfl⟩)) c a fun x y z hx => hfun x hx y z

instance [h : V ⊨ ZFC] : IsZFC V := by
  have ax : ∀ φ ∈ ZFC, V ⊨ φ := fun φ hφ => Theory.realize_sentence_of_mem ZFC hφ
  have : V ⊨ ZF := (Theory.model_iff _).2 fun φ hφ => ax φ (.inl hφ)
  exact { choice := by simpa [axChoice, Sentence.Realize, Formula.Realize, Fin.snoc] using ax axChoice (.inr rfl) }

/-- A model with the laws of ZF satisfies the theory `ZF`. -/
theorem models_ZF [IsZF V] : V ⊨ ZF := by
  have hdef : ∀ {n k : ℕ} (φ : L.BoundedFormula Empty (n + k)) (c : Fin n → V),
      DP fun x : Fin k → V => φ.Realize Empty.elim (Fin.append c x) := fun φ c =>
    ((DP.of_formula (V := V) φ).subst (t := Fin.append (fun i _ => c i) fun i x => x i)
      (Fin.addCases (fun i => by simpa using DT.const (c i)) fun i => by
        simpa using DT.var (V := V) i)).congr fun x => iff_of_eq (congrArg _ (by
          ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp))
  refine (Theory.model_iff _).2 ?_
  rintro φ ((h | ⟨⟨n, φ⟩, rfl⟩) | ⟨⟨n, φ⟩, rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [axExt, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZ.ext (V := V)
    · simpa [axPair, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZ.pair (V := V)
    · simpa [axUnion, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZ.union (V := V)
    · simpa [axPower, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZ.power (V := V)
    · simpa [axInf, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZ.infinity (V := V)
    · simpa [axFound, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZ.foundation (V := V)
  · refine (realize_axSep φ).2 fun c a => ?_
    obtain ⟨b, hb⟩ := IsZ.sep (fun x => φ.Realize Empty.elim (Fin.snoc c x)) ((hdef φ c).congr
      fun x => iff_of_eq (congrArg _ (by
        rw [← Fin.append_right_eq_snoc c fun _ => x 0]
        exact congrArg _ (funext fun i => by fin_cases i; rfl)))) a
    exact ⟨b, hb⟩
  · refine (realize_axRep φ).2 fun c a h => ?_
    have key : ∀ x y, (Fin.snoc (Fin.snoc c x : Fin (n + 1) → V) y : Fin (n + 2) → V) =
        Fin.append c ![x, y] := fun x y => by
      ext i
      refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
      · rw [Fin.snoc_last]; exact (Fin.append_right c ![x, y] 1).symm
      · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact (Fin.append_right c ![x, y] 0).symm
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact (Fin.append_left c ![x, y] k).symm
    exact IsZF.replacement (fun x y => φ.Realize Empty.elim
      (Fin.snoc (Fin.snoc c x : Fin (n + 1) → V) y)) ((hdef φ c).congr
        fun x => iff_of_eq (congrArg _ (by
          rw [key]; exact congrArg _ (funext fun i => by fin_cases i <;> rfl)))) a
      fun x hx y z => h x y z hx

/-- A model with the laws of ZFC satisfies the theory `ZFC`. -/
theorem models_ZFC [IsZFC V] : V ⊨ ZFC := by
  refine (Theory.model_iff _).2 ?_
  rintro φ (h | rfl)
  · exact (Theory.model_iff _).1 models_ZF φ h
  · simpa [axChoice, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZFC.choice (V := V)

end SetModel
