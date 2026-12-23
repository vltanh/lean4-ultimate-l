module

public import UltimateL.Basic.StationaryTower.EndExtension

/-!
# The poset of small elementary submodels

Section 2.2 of the paper. The poset `𝕏(𝒜)` is defined in `UltimateL.Basic.StationaryTower.EndExtension` (`xP`, `xR`). Here `κ` is `δ` for the
full tower and `ω₁` for the countable one.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ κ B g c : V}

/-- **Lemma 2.7** (`lemma:closure`). The poset `𝕏(𝒜)` is `κ`-directed-closed: the union of a directed set of fewer than
`κ` conditions is a lower bound. -/
theorem dirClosed_xR (hκ : SmallCard κ) : DirClosed κ (xP κ B g c) (xR δ (xP κ B g c)) := SetModel.dirClosed_xR hκ

end UltimateL
