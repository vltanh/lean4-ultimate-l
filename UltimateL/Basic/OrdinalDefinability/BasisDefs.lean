module

public import UltimateL.Basic.Determinacy.ImagesOfReals
public import UltimateL.Basic.Determinacy.RealFormulas
public import UltimateL.Basic.OrdinalDefinability.HOD
public import UltimateL.Basic.UniversallyBaire.Defs

/-!
# The basis property for real formulas

`BasisUB 𝒟` is a property of a class `𝒟` of sets of reals in a model `W` of ZF. Let `x` be a real in `HOD`, and let the real formula `ψ` hold at `x` for a set in `𝒟`. Then `ψ` holds at `x` for an
ordinal definable set `E` of reals such that `HOD` satisfies: the preimages of `E ∩ HOD` under continuous functions from the spaces in `V_Θ` have the property of Baire. The model `HOD` of `W` is
`HM ∅`, and `Θ` is computed in `W`.

## References

* J. R. Steel, *The derived model theorem*, Lemma 7.2.
* G. Goldberg, D. Hathaway, *On `(Σ²₁)^{uB}` absoluteness between V and HOD*, arXiv:2505.01393, Lemma 9.2.
-/

@[expose] public section

namespace SetModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W]

/-- **The basis property.** A real formula with a real parameter in `HOD` that holds for a set in `𝒟` holds for an ordinal definable set of reals whose intersection with `HOD` is, in `HOD`,
universally Baire for the spaces in `V_Θ`. -/
def BasisUB (𝒟 : W → Prop) : Prop :=
  ∀ (ψ : RF 1) (x : W), x ∈ Rl W → HD ∅ x → (∃ E, 𝒟 E ∧ ψ.Real E ![x]) →
    ∃ E, IsOD ∅ E ∧ E ⊆ Rl W ∧ ψ.Real E ![x] ∧
      ∀ e X τ f θ : HM (∅ : W), (∀ y : HM (∅ : W), y ∈ e ↔ (y : W) ∈ E) → IsTheta (θ : W) →
        X ∈ Vs θ → τ ∈ Vs θ → f ∈ Vs θ → IsTop X τ → IsContR X τ f → HasBP X τ (pre X f e)

end SetModel
