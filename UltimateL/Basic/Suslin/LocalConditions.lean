module

public import UltimateL.Basic.Suslin.SuslinTrees

/-!
# Suslin sets from locally determined conditions

Let `Q t v`, `t ∈ ω`, be conditions on sequences `v : ω → ω × Y`, each of which depends on finitely many terms of `v`. If `Y` injects into the infinite ordinal `l`, then the set of the reals `y` that
are the sequence of the first coordinates of some `v` with all properties `Q t` is the projection of a tree on `ω × l` (`isSus_of_locAt`). The tree consists of the initial segments that extend to a
sequence with each one of the first conditions.

## References

* Y. N. Moschovakis, *Descriptive set theory*, Section 2B.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **The projection of the solutions of locally determined conditions is Suslin.** -/
theorem isSus_of_locAt {Y l : V} {Q : V → V → Prop} (hl : IsOrd l) (hω : omega ⊆ l) (hY : Y ≼ᶜ l) (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1))
    (hloc : ∀ t, t ∈ (omega : V) → ∀ v, IsFunc v omega (prod omega Y) → ∃ k, k ∈ (omega : V) ∧ ∀ v', IsFunc v' omega (prod omega Y) → rst v' k = rst v k → (Q t v' ↔ Q t v)) :
    IsSus l (sep (Rl V) fun y => ∃ v, IsFunc v omega (prod omega Y) ∧ fsq v = y ∧ ∀ t, t ∈ (omega : V) → Q t v) := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  let C : V → V → V → Prop := fun k a s => a = fsq s ∧ ∀ i, i ∈ succ k → ∃ v, IsFunc v omega (prod omega Y) ∧ rst v (succ k) = s ∧ Q i v
  have hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2) := by prove_def
  have h1 := isSus_proj (isTreeOn_iniTree hC) ((prod_leC (.refl _) hY).trans (omega_prod_leC_ord hl hω))
  rwa [show proj (iniTree (prod omega Y) C) (prod omega Y) = _ from SetModel.ext fun y => ?_] at h1
  rw [mem_proj_iniTree_iff hC, mem_sep, mem_Rl]
  refine and_congr_right fun hy => exists_congr fun v => and_congr_right fun hv => ?_
  have hs := fun {k : V} (hk : k ∈ (omega : V)) => mem_omega_subset (succ_mem_omega hk)
  constructor
  · intro h
    refine ⟨(isFunc_fsq hv).ext hy fun k hk => ?_, fun t ht => ?_⟩
    · rw [← (isFunc_fsq hv).app_rst (hs hk) (mem_succ.2 (.inr rfl)), rst_fsq hv (hs hk), ← (h k hk).1, hy.app_rst (hs hk) (mem_succ.2 (.inr rfl))]
    · obtain ⟨k, hk, h2⟩ := hloc t ht v hv
      obtain ⟨N, hN, h3, h4⟩ := exists_omega_max hk ht
      obtain ⟨v', hv', h5, h6⟩ := (h N hN).2 t (mem_succ.2 (.inl h4))
      exact (h2 v' hv' (rst_eq_of_subset (fun z hz => mem_succ.2 (.inl (h3 z hz))) h5)).1 h6
  · rintro ⟨rfl, h⟩ k hk
    exact ⟨rst_fsq hv (hs hk), fun i hi => ⟨v, hv, rfl, h i (mem_omega_subset (succ_mem_omega hk) i hi)⟩⟩

end SetModel
