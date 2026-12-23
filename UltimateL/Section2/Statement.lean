module

public import UltimateL.Basic.StationaryTower.Defs
public import UltimateL.Basic.Forcing.Closed
public import UltimateL.Basic.SetTheory.Levy
public import UltimateL.Basic.SetTheory.Supercompact

/-!
# The main technical theorem

Section 2 of the paper. `V` is a countable model of ZFC, `δ` a supercompact cardinal of `V`, `ℙ` one of
the two stationary towers at `δ`, and `J` a `V`-generic filter on `ℙ`. The generic ultrapower is
`(J.uf hℙ).Ult`, and `M` is its image under the Mostowski collapse `π`, so that a formula is true in
`M` at `π a` when it is true in the ultrapower at `a`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Theorem 2.1** (`thm:Magidorsconjectureisfalse`). Let `δ` be supercompact, `φ` a `Π₂` formula, `ℙ`
the full or the countable stationary tower at `δ`, `J ⊆ ℙ` generic, and `a ∈ M`. If
`M ⊨ □^{ω₁} φ(a)`, then `V[J] ⊨ φ(a)`. For the full tower, `M ⊨ □^δ φ(a)` is enough. -/
theorem theorem2_1 [Countable V] {δ : V} (hδ : IsSupercompact δ) {φ : L.BoundedFormula Empty 1}
    (hφ : IsPi2 φ) {ℙ : ForcingNotion V} (hℙ : IsTower δ ℙ) (J : Generic ℙ)
    {π : (J.uf hℙ).Ult → J.Ext} (hπ : J.IsCollapse hℙ π) (a : (J.uf hℙ).Ult) :
    (∀ κ, IsOmega1 κ → Box κ φ ![a] → φ.Realize Empty.elim ![π a]) ∧
      (ℙ.P = condP δ → ∀ d, π d = J.val (chk δ) → Box d φ ![a] → φ.Realize Empty.elim ![π a]) := by
  sorry

/-- The generic ultrapower by a stationary tower at a supercompact cardinal is well founded: it has a
Mostowski collapse, and only one. -/
theorem existsUnique_isCollapse [Countable V] {δ : V} (hδ : IsSupercompact δ) {ℙ : ForcingNotion V}
    (hℙ : IsTower δ ℙ) (J : Generic ℙ) :
    ∃! π : (J.uf hℙ).Ult → J.Ext, J.IsCollapse hℙ π := by
  sorry

end UltimateL
