module

public import UltimateL.Basic.SetTheory.LargeCardinals
public import UltimateL.Basic.StationaryTower.MeasureTransfer

/-!
# Universally Baire sets of the extension by the countable tower

J. R. Steel, *The derived model theorem*, Corollary 4.6, in the form in which the paper uses it.
-/

@[expose] public section

namespace UltimateL.Steel

open SetModel

universe u

/-- **Steel, Corollary 4.6** (`steel:cor4.6`), as used in the proof of Tower Sealing: if `δ` is a Woodin cardinal, there is a proper class of Woodin
cardinals, and `J` is a generic filter on the countable tower `ℚ_{<δ}` with embedding `j : V → M ⊆ V[J]`, then every universally Baire
set of `V[J]` belongs to `M`.

Steel states the result for the pointclasses `Hom_{<l}`, where `l > δ` is a limit of Woodin cardinals, and proves it for homogeneity systems and their
Martin–Solovay trees. The argument here uses countable completeness of sequences of measures in place of these trees. In `V[J]`, a universally Baire set `A` is
given by countably many measures of `V`, which are `κ`-complete for some `κ > δ` (`Generic.exists_measures`, with a Woodin cardinal above `δ`): a real `x` is in
`A` when one of certain sequences of these measures is countably complete. Such a sequence is countably complete if and only if the sequence of the images under
`j` is (`Generic.IsCollapse.cc_jmap`, `Generic.IsCollapse.cc_of_jmap`). Since `M` is closed under countable sequences, it contains the sequence of the images, and
countable completeness means the same in `M` and in `V[J]` (`EndEmb.cc_iff`). -/
theorem corollary4_6 {V : Type u} [L.Structure V] [IsZFC V] {δ : V} (hδ : IsWoodin δ) (hW : ManyWoodin V) (hl : IsLim δ)
    (J : Generic (towerQ δ hl)) {π : (J.uf (.countable hl)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hl) π) {A : J.Ext} (hA : IsUB A) :
    ∃ a, π a = A :=
  let ⟨_, hδδ, hδ₁⟩ := hW δ hl.1
  hπ.exists_eq_of_isUB hl hδ.hasStrongEmb hδ₁.hasStrongEmb hδδ hA

end UltimateL.Steel
