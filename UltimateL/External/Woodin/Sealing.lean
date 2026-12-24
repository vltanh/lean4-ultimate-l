module

public import UltimateL.Basic.Forcing.GenericExtension
public import UltimateL.Basic.Forcing.LevyCollapse
public import UltimateL.External.Woodin.Defs

/-!
# Two theorems of Woodin

W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic*, Singapore, 2019: Theorem 4.9(2) and Remark 4.4. The notes state both
results without proof. The first is proved in `UltimateL.weakSealing`. The second is a hypothesis of the theorems that use it.
-/

@[expose] public section

namespace UltimateL.Woodin

open SetModel

universe u

/-- **The Weak Sealing Theorem** (Woodin, Theorem 4.9(2); `woodin:weak-sealing`): if `δ` is supercompact, there is a proper class of Woodin cardinals, and `H` is
a `V`-generic filter on `Col(ω, <δ)`, then `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)` in `V[H]`. The proof is `UltimateL.weakSealing`. -/
def WeakSealing : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (δ : V), IsSupercompact δ → ManyWoodin V →
    ∀ H : Set V, IsGen (colP δ) (colR δ) H →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt H W i → Sealed W

/-- **Woodin, Remark 4.4** (`woodin:wellorder`): if `V = Ultimate-L`, then `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)`. The reflection clause
of `IsUltimateL` is a schema over the sentences of the language. It follows from the formulation inside the theory, so this statement is at
least as strong as the one for that formulation. Goldberg and Hathaway (arXiv:2505.01393, Lemmas 9.3 and 9.4) derive the main point, that each real is ordinal
definable in `L(A, ℝ)` for some universally Baire `A`, from one instance of the clause, for a standard sentence. This is a hypothesis of the theorems that use it. -/
def NotSealed : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V], IsUltimateL V → ¬ Sealed V

end UltimateL.Woodin
