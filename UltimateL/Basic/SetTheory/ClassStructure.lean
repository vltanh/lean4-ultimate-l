module

public import UltimateL.Basic.SetTheory.EndEmbedding
public import UltimateL.Basic.SetTheory.Collapse

/-!
# Classes as structures

A class `N` of a model `V` is a structure for the language of set theory (`classSub N`). If the class is transitive, its inclusion is
an end embedding (`classEmb`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

/-- The structure whose elements are the elements of the class `N`. -/
def classSub (N : V → Prop) : L.Substructure V := ⟨{x | N x}, fun f => f.elim⟩

@[simp] theorem mem_classSub {N : V → Prop} {x : V} : x ∈ classSub N ↔ N x := Iff.rfl

/-- The inclusion of a transitive class, as an end embedding. -/
def classEmb {N : V → Prop} (h : ∀ x y, N x → y ∈ x → N y) : EndEmb (classSub N) V where
  toFun x := x
  mem_iff' _ _ := SetModel.coe_mem_coe
  inj := Subtype.val_injective
  exists_eq' x u hu := ⟨⟨u, h x u x.2 hu⟩, rfl⟩

@[simp] theorem classEmb_apply {N : V → Prop} (h : ∀ x y, N x → y ∈ x → N y) (x : classSub N) :
    classEmb h x = x := rfl

end SetModel
