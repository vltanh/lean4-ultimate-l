module

public import UltimateL.Basic.HODWoodin.DegreeModels
public import UltimateL.Basic.OrdinalDefinability.InL
public import UltimateL.Basic.Suslin.SuslinTrees

/-!
# Sets of reals that are not Suslin

`AD.exists_not_isSuslin`: let `A` be a set in a model of ZF and the axiom of determinacy in which every set of reals is ordinal definable from `A` and a real. Then some set of reals is not Suslin.
The example is the set of the pairs `⟨x, y⟩` of reals such that `y` is not ordinal definable from `A` and `x`. For each `x` there is such a `y`, because a well-ordered set of reals is countable
(`AD.exists_not_isOD`). If the set were Suslin, a uniformizing function would be ordinal definable from `A` and a real `r`, and its value at `r` would be so as well.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The set of the reals is not countable. -/
theorem not_Rl_leC_omega : ¬ Rl V ≼ᶜ omega := fun h => by
  obtain ⟨f, -, h1, h2⟩ := exists_enum_omega (cstR (∅ : V)) h
  have hf : ∀ k, k ∈ (omega : V) → app f k ∈ Rl V := fun k hk => (h1 k hk).elim id fun h3 => h3 ▸ cstR_mem empty_mem_omega
  have hd : ∀ k, k ∈ (omega : V) → app (lam omega fun k => succ (app (app f k) k)) k = succ (app (app f k) k) := fun k hk => app_lam hk
  obtain ⟨k, hk, h3⟩ := h2 (lam omega fun k => succ (app (app f k) k)) (mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by
    rw [hd k hk]; exact succ_mem_omega ((mem_Rl.1 (hf k hk)).app_mem hk)))
  have h4 := hd k hk
  rw [← h3] at h4
  have h5 : app (app f k) k ∈ succ (app (app f k) k) := mem_succ.2 (.inr rfl)
  rw [← h4] at h5
  exact mem_irrefl _ h5

/-- Under AD, not all reals are ordinal definable from one parameter. -/
theorem AD.exists_not_isOD (h : AD V) (P : V) : ∃ y, y ∈ Rl V ∧ ¬ IsOD P y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨α, hα, h1⟩ := exists_leC_ord_of_isOD hcon
  exact not_Rl_leC_omega (h.countable_of_leC_ord (.refl _) hα h1)

/-- **Some set of reals is not Suslin**, if AD holds and every set of reals is ordinal definable from `A` and a real. -/
theorem AD.exists_not_isSuslin (h : AD V) {A : V} (hA : ∀ E, E ⊆ Rl V → IsODR A E) : ∃ E, E ⊆ Rl V ∧ ¬ IsSuslin E := by
  have hm : ∀ v, v ∈ sep (Rl V) (fun v => ¬ IsOD (opair A (evn v)) (odd v)) ↔ v ∈ Rl V ∧ ¬ IsOD (opair A (evn v)) (odd v) := fun v => mem_sep
  refine ⟨sep (Rl V) fun v => ¬ IsOD (opair A (evn v)) (odd v), fun v hv => ((hm v).1 hv).1, fun hE => ?_⟩
  obtain ⟨F, hF, h1⟩ := hE.exists_unif
  obtain ⟨r, hr, h2⟩ := hA F fun v hv => ((hm v).1 (hF v hv)).1
  obtain ⟨y, hy, h3⟩ := h.exists_not_isOD (opair A r)
  obtain ⟨z, ⟨hz, h4⟩, h5⟩ := h1 r hr ⟨y, hy, (hm _).2 ⟨jn_mem hr hy, by rwa [evn_jn hr hy, odd_jn hr hy]⟩⟩
  have h6 := ((hm _).1 (hF _ h4)).2
  rw [evn_jn hr hz, odd_jn hr hz] at h6
  refine h6 (IsOD.of_UP (Φ := fun A c z => z ∈ Rl A ∧ jn (c 0) z ∈ c 1) (by prove_up) (c := ![r, F]) (fun i => ?_) fun y => ⟨fun h7 => h5 y h7, fun h7 => h7 ▸ ⟨hz, h4⟩⟩)
  fin_cases i
  · exact .of_opair_right (.self r)
  · exact h2

end SetModel
