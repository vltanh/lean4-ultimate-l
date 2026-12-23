module

public import UltimateL.Basic.SetTheory.Axioms

/-!
# The Lévy hierarchy up to the second level

`IsDelta0`, `IsSigma1`, `IsPi1`, `IsPi2` and `IsSigma2` are classes of formulas of the language of set theory: bounded
formulas; a block of existential, or of universal, quantifiers before a bounded formula; a block of universal quantifiers
before a `Σ₁` formula; and a block of existential quantifiers before a `Π₁` formula.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

/-- The bounded formulas: all quantifiers are of the form `∀ x ∈ y`. -/
inductive IsDelta0 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | falsum {n : ℕ} : IsDelta0 (⊥ : L.BoundedFormula Empty n)
  | equal {n : ℕ} (s t : L.Term (Empty ⊕ Fin n)) : IsDelta0 (s =' t)
  | mem {n : ℕ} (s t : L.Term (Empty ⊕ Fin n)) : IsDelta0 (s ∈' t)
  | imp {n : ℕ} {φ ψ : L.BoundedFormula Empty n} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (φ ⟹ ψ)
  | ball {n : ℕ} (i : Fin n) {φ : L.BoundedFormula Empty (n + 1)} : IsDelta0 φ →
      IsDelta0 (∀' ((Term.var (Sum.inr (Fin.last n)) ∈' Term.var (Sum.inr i.castSucc)) ⟹ φ))

/-- The `Σ₁` formulas. -/
inductive IsSigma1 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | delta0 {n : ℕ} {φ : L.BoundedFormula Empty n} : IsDelta0 φ → IsSigma1 φ
  | ex {n : ℕ} {φ : L.BoundedFormula Empty (n + 1)} : IsSigma1 φ → IsSigma1 (∃' φ)

/-- The `Π₂` formulas. -/
inductive IsPi2 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | sigma1 {n : ℕ} {φ : L.BoundedFormula Empty n} : IsSigma1 φ → IsPi2 φ
  | all {n : ℕ} {φ : L.BoundedFormula Empty (n + 1)} : IsPi2 φ → IsPi2 (∀' φ)

/-- The `Π₁` formulas. -/
inductive IsPi1 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | delta0 {n : ℕ} {φ : L.BoundedFormula Empty n} : IsDelta0 φ → IsPi1 φ
  | all {n : ℕ} {φ : L.BoundedFormula Empty (n + 1)} : IsPi1 φ → IsPi1 (∀' φ)

/-- The `Σ₂` formulas. -/
inductive IsSigma2 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | pi1 {n : ℕ} {φ : L.BoundedFormula Empty n} : IsPi1 φ → IsSigma2 φ
  | ex {n : ℕ} {φ : L.BoundedFormula Empty (n + 1)} : IsSigma2 φ → IsSigma2 (∃' φ)

end SetModel
