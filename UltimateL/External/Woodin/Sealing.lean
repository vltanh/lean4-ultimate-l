module

public import UltimateL.Basic.Forcing.GenericExtension
public import UltimateL.Basic.Forcing.LevyCollapse
public import UltimateL.External.Woodin.Defs

/-!
# Two theorems of Woodin

W. H. Woodin, *The Ultimate-L Conjecture*, lectures at the Institute for Mathematical Sciences, Singapore, 2019: Theorem 4.9(2) and
Remark 4.4. The lectures state both results without proof.
-/

@[expose] public section

namespace UltimateL.Woodin

open SetModel

universe u

/-- **The Weak Sealing Theorem** (Woodin, Theorem 4.9(2); `woodin:weak-sealing`): if `δ` is supercompact, there is a proper class of Woodin cardinals, and `H` is
a `V`-generic filter on `Col(ω, <δ)`, then `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)` in `V[H]`. This is a hypothesis of the theorems that use it. -/
def WeakSealing : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (δ : V), IsSupercompact δ → ManyWoodin V →
    ∀ H : Set V, IsGen (colP δ) (colR δ) H →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt H W i → Sealed W

/-- **Woodin, Remark 4.4** (`woodin:wellorder`): if `V = Ultimate-L`, then `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)`. The reflection clause
of `IsUltimateL` is a schema over the sentences of the language. It follows from the formulation inside the theory, so this statement is at
least as strong as the one for that formulation. This is a hypothesis of the theorems that use it. -/
def NotSealed : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V], IsUltimateL V → ¬ Sealed V

end UltimateL.Woodin
