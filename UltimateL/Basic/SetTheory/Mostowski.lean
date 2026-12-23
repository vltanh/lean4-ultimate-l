module

public import UltimateL.Basic.SetTheory.SmallSets

/-!
# Collapsing a well-founded relation on a set

If every nonempty subset of `S` has an `R`-minimal element, then there is a function `c` with
`c(x) = {c(y) : y ∈ S, y R x}` for `x ∈ S` (`exists_collapse`).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Mostowski's collapsing theorem**, for a relation on a set. -/
theorem exists_collapse {S : V} {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (hwf : ∀ B, B ⊆ S → (∃ x, x ∈ B) → ∃ x, x ∈ B ∧ ∀ y, y ∈ B → ¬ R y x) :
    ∃ c : V, ∀ x, x ∈ S → ∀ z, z ∈ app c x ↔ ∃ y, y ∈ S ∧ R y x ∧ z = app c y := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  -- the stages of the well-founded part
  let W : V → V := recV fun α r => sep S fun x => ∀ y, y ∈ S → R y x → ∃ β, β ∈ α ∧ y ∈ app r β
  have hW : ∀ α x, x ∈ W α ↔ x ∈ S ∧ ∀ y, y ∈ S → R y x → ∃ β, β ∈ α ∧ y ∈ W β := fun α x => by
    change x ∈ recV _ α ↔ _
    rw [recV_eq, mem_sep]
    refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun _ => forall_congr' fun _ =>
      exists_congr fun β => and_congr_right fun hβ => ?_
    rw [app_lam hβ]
  have hWd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => W (f c) := fun hf => by prove_def
  have hall : ∀ x, x ∈ S → ∃ α, IsOrd α ∧ x ∈ W α := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₀, hx₀, h0⟩ := hcon
    obtain ⟨x, hx, hmin⟩ := hwf (sep S fun x => ∀ α, IsOrd α → x ∉ W α) (fun x hx => ((mem_sep).1 hx).1)
      ⟨x₀, (mem_sep).2 ⟨hx₀, h0⟩⟩
    obtain ⟨hxS, hx⟩ := (mem_sep).1 hx
    obtain ⟨a, ha, ha'⟩ := exists_fn (R := fun y α => IsOrd α ∧ y ∈ W α) (sep S fun y => R y x) fun y hy => by
      obtain ⟨hyS, hyx⟩ := (mem_sep).1 hy
      by_contra h
      push Not at h
      exact hmin y ((mem_sep).2 ⟨hyS, h⟩) hyx
    refine hx (bigU (sep S fun y => R y x) fun y => succ (app a y)) ?_ ((hW _ _).2 ⟨hxS, fun y hy hyx => ?_⟩)
    · rw [bigU]
      refine isOrd_sUnion fun w hw => ?_
      obtain ⟨y, hy, rfl⟩ := (mem_repl).1 hw
      exact (ha' y hy).1.succ
    · have hy' := (mem_sep (P := fun y => R y x)).2 ⟨hy, hyx⟩
      exact ⟨app a y, (mem_bigU).2 ⟨y, hy', by simp⟩, (ha' y hy').2⟩
  -- a rank function
  obtain ⟨w, hw, hw'⟩ := exists_fn (R := fun x α => IsOrd α ∧ x ∈ W α ∧ ∀ β, β ∈ α → x ∉ W β) S fun x hx => by
    obtain ⟨α, hα, h⟩ := hall x hx
    obtain ⟨β, hβ, h1, h2⟩ := hα.exists_least (P := fun α => x ∈ W α) h
    exact ⟨β, hβ, h1, h2⟩
  have hrk : ∀ x y, x ∈ S → y ∈ S → R y x → app w y ∈ app w x := fun x y hx hy hyx => by
    obtain ⟨h1, h2, -⟩ := hw' x hx
    obtain ⟨h3, -, h4⟩ := hw' y hy
    obtain ⟨β, hβ, h5⟩ := ((hW _ _).1 h2).2 y hy hyx
    exact h3.mem_of_subset_of_mem h1 (((h1.mem hβ).not_mem_iff h3).1 fun h => h4 β h h5) hβ
  -- recursion along the rank
  let C : V → V := recV fun α r => lam S fun x => repl (sep S fun y => R y x) fun y => app (app r (app w y)) y
  have hCd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => C (f c) := fun hf => by prove_def
  refine ⟨lam S fun x => app (C (app w x)) x, fun x hx z => ?_⟩
  rw [app_lam hx, show C (app w x) = _ from recV_eq _, app_lam hx, mem_repl]
  refine exists_congr fun y => ?_
  rw [mem_sep, and_assoc]
  refine and_congr_right fun hy => and_congr_right fun hyx => ?_
  rw [app_lam (hrk x y hx hy hyx), app_lam hy]

end SetModel
