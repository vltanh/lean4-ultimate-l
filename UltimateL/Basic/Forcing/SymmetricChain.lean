module

public import UltimateL.Basic.Forcing.Absorption

/-!
# Chains of generic filters

Let `e` be an end embedding of a model `V` of ZF in a model `U`, and `l` a limit ordinal of `V`. A chain is a sequence `g ∈ U` of type `ω` of `V`-generic filters for posets in `V_l`,
such that each filter belongs to the extension by the next one, and each `V_η`, `η < l`, is countable in one of the extensions (`IsChain`). The reals of a chain are the ones
that belong to one of the extensions.

## References

* J. R. Steel, *The derived model theorem*, Section 6.
-/

@[expose] public section

namespace SetModel

universe u

variable {V U : Type u} [L.Structure V] [L.Structure U] [IsZF V] [IsZF U]

/-- The sequence `g` consists of the images of `V`-generic filters for posets in `V_l`. Each filter is given by a name and the next filter, and every `V_η`, `η ∈ l`, is the range of a
sequence of type `ω` given by a name and one of the filters. -/
structure IsChain (e : EndEmb V U) (l : V) (g : U) : Prop where
  small : ∀ n, n ∈ (omega : U) → ∃ ℚ : ForcingNotion V, ℚ.P ∈ Vs l ∧ ℚ.R ∈ Vs l ∧ ∃ k : Generic ℚ, ∀ x, x ∈ app g n ↔ ∃ q, q ∈ k ∧ x = e q
  mono : ∀ n, n ∈ (omega : U) → ∃ a, app g n = ev (app g (succ n)) (e a)
  ctbl : ∀ η, η ∈ l → ∃ n, n ∈ (omega : U) ∧ ∃ a, ∀ x, x ∈ e (Vs η) → ∃ i, i ∈ (omega : U) ∧ app (ev (app g n) (e a)) i = x

end SetModel
