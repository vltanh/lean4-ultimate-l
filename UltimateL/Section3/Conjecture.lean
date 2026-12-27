module

public import UltimateL.Section3.Sealing2
public import Woodin2019.Basic.WeakExtenderModels

/-!
# The Ultimate-L Conjecture

The last corollaries of Section 3 of the paper. A weak extender model for the supercompactness of `δ` satisfies that `δ` is supercompact
(`Woodin2019.IsWeakExtenderModel.isSupercompact`), so by Corollary 3.8 it does not satisfy `V = Ultimate-L` (`not_isUltimateL_of_weakExtender`). If
ZFC with an extendible cardinal is consistent, the Ultimate-L Conjecture fails (`corollary3_9`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel
open Woodin2019 (IsUltimateL IsWeakExtenderModel UltimateLConjecture)

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {N : V → Prop} {δ : V}

/-- **Corollary 3.9** (`cor:conjecture-fails`), the main step: no weak extender model for the supercompactness of a cardinal satisfies
`V = Ultimate-L`. It needs no consistency hypothesis. -/
theorem not_isUltimateL_of_weakExtender (h : IsWeakExtenderModel N δ) :
    haveI := h.zfc
    ¬ IsUltimateL (classSub N) := by
  have := h.zfc
  have : Countable (classSub N) := inferInstanceAs (Countable {x // N x})
  exact fun hU => corollary3_8 hU ⟨_, h.isSupercompact⟩

omit [L.Structure V] [IsZFC V] [Countable V] in
/-- **Corollary 3.9** (`cor:conjecture-fails`). If ZFC with an extendible cardinal is consistent, the Ultimate-L Conjecture
fails.

The consistency of the theory is expressed by a countable model. The paper does not state this hypothesis: an inconsistent theory proves
the conclusion of the conjecture. -/
theorem corollary3_9 (hcon : ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W), ∃ κ : W, IsExtendible κ) :
    ¬ UltimateLConjecture.{u} := by
  obtain ⟨W, _, _, _, hκ⟩ := hcon
  intro hC
  obtain ⟨N, δ, h, hU, -⟩ := hC W hκ
  exact not_isUltimateL_of_weakExtender h hU

end UltimateL
