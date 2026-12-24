module

public import UltimateL.Basic.SetTheory.Axioms
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Skolem
public import Mathlib.SetTheory.ZFC.Basic

/-!
# Countable models of ZFC

* `exists_countable_isZFC`: in each universe there is a countable model of ZFC, elementarily equivalent to Mathlib's type `ZFSet` of sets. So a
  theorem about all countable models of ZFC is not vacuous.
* `models_of_countable`: a sentence that holds in every countable model of ZFC is a consequence of the theory `ZFC`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Cardinal

namespace SetModel

universe u

/-- Mathlib's type of sets, as a structure for the language of set theory. -/
structure ZFM : Type (u + 1) where
  /-- The set. -/
  set : ZFSet.{u}

namespace ZFM

instance : L.Structure ZFM.{u} where
  funMap := fun f => f.elim
  RelMap := fun r => match r with | .mem => fun v => (v 0).set ∈ (v 1).set

theorem mem_iff {x y : ZFM.{u}} : x ∈ y ↔ x.set ∈ y.set := Iff.rfl

theorem mem_mk_sep {P : ZFSet.{u} → Prop} {a : ZFSet.{u}} {x : ZFM.{u}} : x ∈ (⟨ZFSet.sep P a⟩ : ZFM.{u}) ↔ x.set ∈ a ∧ P x.set := ZFSet.mem_sep

theorem set_injective : Function.Injective ZFM.set.{u} := fun ⟨_⟩ ⟨_⟩ h => congrArg _ h

theorem exists_iff {P : ZFM.{u} → Prop} : (∃ x, P x) ↔ ∃ x : ZFSet.{u}, P ⟨x⟩ := ⟨fun ⟨x, h⟩ => ⟨x.set, h⟩, fun ⟨x, h⟩ => ⟨⟨x⟩, h⟩⟩

theorem forall_iff {P : ZFM.{u} → Prop} : (∀ x, P x) ↔ ∀ x : ZFSet.{u}, P ⟨x⟩ := ⟨fun h x => h ⟨x⟩, fun h x => h x.set⟩

open Classical in
/-- Mathlib's type of sets has the laws of ZFC. -/
instance : IsZFC ZFM.{u} where
  ext x y h := set_injective (ZFSet.ext fun z => h ⟨z⟩)
  pair x y := ⟨⟨{x.set, y.set}⟩, fun z => by simp [mem_iff, set_injective.eq_iff]⟩
  union x := ⟨⟨ZFSet.sUnion x.set⟩, fun z => by simp [mem_iff, exists_iff]⟩
  power x := ⟨⟨ZFSet.powerset x.set⟩, fun y => by simp [mem_iff, forall_iff, ZFSet.subset_def]⟩
  infinity := ⟨⟨ZFSet.omega⟩, ⟨⟨∅⟩, ZFSet.omega_zero, fun z => ZFSet.notMem_empty z.set⟩, fun x hx =>
    ⟨⟨insert x.set x.set⟩, ZFSet.omega_succ hx, fun z => by simp [mem_iff, ← set_injective.eq_iff, or_comm]⟩⟩
  foundation := by
    rintro x ⟨y, hy⟩
    obtain ⟨z, hz, h⟩ := ZFSet.regularity x.set fun h => ZFSet.notMem_empty y.set (h ▸ hy)
    exact ⟨⟨z⟩, hz, fun w hw hwx => ZFSet.notMem_empty w.set (h ▸ ZFSet.mem_inter.2 ⟨hwx, hw⟩)⟩
  sep P _ a := ⟨⟨ZFSet.sep (fun x => P ⟨x⟩) a.set⟩, fun x => mem_mk_sep⟩
  replacement F _ a hF := by
    let f : ZFSet.{u} → ZFSet.{u} := fun x => if h : ∃ y, F ⟨x⟩ y then h.choose.set else ∅
    let _ : ZFSet.Definable₁ f := Classical.allZFSetDefinable _
    refine ⟨⟨ZFSet.image f (ZFSet.sep (fun x => ∃ y, F ⟨x⟩ y) a.set)⟩, fun y => ZFSet.mem_image.trans ?_⟩
    have hf : ∀ x y, F x y → x ∈ a → f x.set = y.set := fun x y h hx => by
      have h' : ∃ y, F ⟨x.set⟩ y := ⟨y, h⟩
      change dite _ _ _ = _
      rw [dite_eq_left h', hF x hx _ _ h'.choose_spec h]
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨hx, y', h⟩ := ZFSet.mem_sep.1 hx
      have h2 : y' = y := set_injective ((hf _ _ h hx).symm.trans hxy)
      exact ⟨⟨x⟩, hx, h2 ▸ h⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x.set, ZFSet.mem_sep.2 ⟨hx, y, h⟩, hf x y h hx⟩
  choice a ha hd := by
    refine ⟨⟨ZFSet.sep (fun z => ∃ (x : ZFM.{u}) (h : ∃ y, y ∈ x), x ∈ a ∧ z = h.choose.set) (ZFSet.sUnion a.set)⟩, fun x hx => ⟨(ha x hx).choose, fun z => ?_⟩⟩
    constructor
    · rintro ⟨h, hz⟩
      obtain ⟨-, x', h', hx', h2⟩ := mem_mk_sep.1 h
      obtain rfl : z = h'.choose := set_injective h2
      obtain rfl := hd x x' hx hx' ⟨_, hz, h'.choose_spec⟩
      rfl
    · rintro rfl
      have h := (ha x hx).choose_spec
      exact ⟨mem_mk_sep.2 ⟨ZFSet.mem_sUnion.2 ⟨x.set, hx, h⟩, x, ha x hx, hx, rfl⟩, h⟩

instance : Infinite ZFM.{u} := by
  by_contra h
  have h' : Finite ZFM.{u} := not_infinite_iff_finite.1 h
  have : Small.{u} ZFM.{u} := Countable.toSmall _
  exact ZFSet.mem_irrefl (ZFSet.range ZFM.set.{u}) (ZFSet.mem_range.2 (Set.mem_range.2 ⟨⟨ZFSet.range ZFM.set.{u}⟩, rfl⟩))

end ZFM

theorem card_L_le : L.card ≤ ℵ₀ := by
  have h1 : ∀ n, Countable (L.Relations n) := fun n => Function.Injective.countable (f := fun _ => ()) fun a b _ => by
    change Rel n at a b; cases a; cases b; rfl
  have h2 : ∀ n, IsEmpty (L.Functions n) := fun n => inferInstanceAs (IsEmpty Empty)
  exact Cardinal.mk_le_aleph0_iff.2 inferInstance

/-- **ZFC has a countable model**, in every universe. -/
theorem exists_countable_isZFC : ∃ (V : Type u) (_ : L.Structure V), Countable V ∧ IsZFC V := by
  obtain ⟨N, hN, hc⟩ := exists_elementarilyEquivalent_card_eq L ZFM.{0} (ℵ₀ : Cardinal.{u}) le_rfl (by simpa using card_L_le)
  have h : N ⊨ ZFC := hN.theory_model_iff.1 models_ZFC
  exact ⟨N, inferInstance, Cardinal.mk_le_aleph0_iff.1 hc.le, inferInstance⟩

/-- A sentence that holds in every countable model of ZFC is a consequence of the theory `ZFC`. By the completeness theorem of first-order logic, it is provable
in ZFC. -/
theorem models_of_countable {φ : L.Sentence} (h : ∀ (V : Type) [L.Structure V] [Countable V] [IsZFC V], V ⊨ φ) : ZFC ⊨ᵇ φ := by
  refine Theory.models_sentence_iff.2 fun M => ?_
  rcases finite_or_infinite M with hM | hM
  · exact h M
  · obtain ⟨S, -, hS⟩ := Language.exists_elementarySubstructure_card_eq L (∅ : Set M) (ℵ₀ : Cardinal.{0}) le_rfl (by simp) (by simpa using card_L_le)
      (by simp)
    have h1 : Countable S := Cardinal.mk_le_aleph0_iff.1 (by simpa using hS.le)
    have h2 : S ⊨ ZFC := inferInstance
    exact (S.realize_sentence φ).1 (h S)

end SetModel
