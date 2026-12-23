module

public import UltimateL.Basic.SetTheory.Axioms

/-!
# The Lévy hierarchy up to `Π₂`

`IsDelta0`, `IsSigma1` and `IsPi2` are classes of formulas of the language of set theory: bounded
formulas, a block of existential quantifiers before a bounded formula, and a block of universal
quantifiers before a `Σ₁` formula.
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

end SetModel
