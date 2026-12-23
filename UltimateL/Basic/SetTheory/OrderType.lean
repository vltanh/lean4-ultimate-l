module

public import UltimateL.Basic.SetTheory.Collapse

/-!
# Order types of sets of ordinals

The order type of a set `A` of ordinals is its collapse `col A A`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

variable {A a b : V} (hA : ∀ a, a ∈ A → IsOrd a)

/-- The collapse of an ordinal along any set is an ordinal, not above it. -/
theorem IsOrd.col (ha : IsOrd a) : IsOrd (SetModel.col A a) ∧ SetModel.col A a ⊆ a := by
  refine mem_induction (P := fun a => IsOrd a → IsOrd (SetModel.col A a) ∧ SetModel.col A a ⊆ a) (by prove_def)
    (fun a ih ha => ?_) a ha
  refine ⟨⟨fun y hy z hz => ?_, fun y hy => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨b, hb, hbA, rfl⟩ := mem_col.1 hy
    obtain ⟨c, hc, hcA, rfl⟩ := mem_col.1 hz
    exact mem_col.2 ⟨c, ha.trans hc hb, hcA, rfl⟩
  · obtain ⟨b, hb, hbA, rfl⟩ := mem_col.1 hy
    exact (ih b hb (ha.mem hb)).1.1
  · obtain ⟨b, hb, hbA, rfl⟩ := mem_col.1 hy
    obtain ⟨h1, h2⟩ := ih b hb (ha.mem hb)
    rcases (h1.subset_iff (ha.mem hb)).1 h2 with h | h
    · exact ha.trans h hb
    · rwa [h]

include hA

theorem isExt_of_isOrd : IsExt A := fun x y hx hy h => by
  rcases (hA x hx).trichotomy (hA y hy) with h1 | h1 | h1
  · exact (mem_irrefl x ((h x hx).2 h1)).elim
  · exact h1
  · exact (mem_irrefl y ((h y hy).1 h1)).elim

theorem isOrd_otp : IsOrd (col A A) := by
  refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
  · obtain ⟨b, hb, -, rfl⟩ := mem_col.1 hy
    obtain ⟨c, -, hcA, rfl⟩ := mem_col.1 hz
    exact mem_col.2 ⟨c, hcA, hcA, rfl⟩
  · obtain ⟨b, hb, -, rfl⟩ := mem_col.1 hy
    exact ((hA b hb).col).1.1

omit hA in
/-- The collapse of an ordinal along a set `m` is the order type of the part of `m` below it. -/
theorem IsOrd.col_eq_otp {m : V} (ha : IsOrd a) : SetModel.col m a = SetModel.col (m ∩ a) (m ∩ a) := ext fun z => by
  have h1 : ∀ b, b ∈ a → b ∈ m → SetModel.col m b = SetModel.col (m ∩ a) b := fun b hb hbm =>
    col_congr (T := a) (fun y hy _ z hz _ => ha.trans hz hy) (fun z hz => by rw [mem_inter]; exact ⟨fun h => ⟨h, hz⟩,
      fun h => h.1⟩) (fun y hy _ z hz _ => ha.trans hz hy) hb hbm
  rw [mem_col, mem_col]
  constructor
  · rintro ⟨b, hb, hbm, rfl⟩
    exact ⟨b, mem_inter.2 ⟨hbm, hb⟩, mem_inter.2 ⟨hbm, hb⟩, h1 b hb hbm⟩
  · rintro ⟨b, hb, -, rfl⟩
    obtain ⟨hbm, hb⟩ := mem_inter.1 hb
    exact ⟨b, hb, hbm, (h1 b hb hbm).symm⟩

end SetModel
