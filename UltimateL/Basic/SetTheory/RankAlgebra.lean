module

public import UltimateL.Basic.SetTheory.Skolem

/-!
# Algebras on rank-initial segments

For a limit ordinal `l`, the algebra `(V_l, ∈, g, c)` is closed under unions, successors and application of functions, and
so are its elementary submodels. Every set belongs to such an algebra (`exists_isAlg_mem`).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### Closure of elementary submodels of rank-initial segments -/

theorem sUnion_mem_Vs {l x : V} (hl : IsLim l) (hx : x ∈ Vs l) : sUnion x ∈ Vs l := by
  refine (mem_Vs hl.1).2 ((isOrd_rk _).mem_of_subset_of_mem hl.1 (rk_subset (isOrd_rk x) fun z hz => ?_)
    ((mem_Vs hl.1).1 hx))
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  exact (isOrd_rk x).trans (rk_mem hz) (rk_mem hy)

theorem mem_app {f x z : V} : z ∈ app f x ↔ ∃ y, opair x y ∈ f ∧ z ∈ y := by
  rw [app, mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩; exact ⟨y, ((mem_sep).1 hy).2, hz⟩
  · rintro ⟨y, hy, hz⟩; exact ⟨y, (mem_sep).2 ⟨mem_ran.2 ⟨x, hy⟩, hy⟩, hz⟩

/-- The value of a cut function. -/
theorem app_cut {f x W W' y : V} (hy : y ∈ W) (h : app f (opair x y) ∈ W') :
    app (cut f (opair x (opair W W'))) y = app f (opair x y) := ext fun w => by
  rw [mem_app]
  constructor
  · rintro ⟨v, hv, hw⟩; exact (opair_mem_cut.1 hv).2.2 ▸ hw
  · exact fun hw => ⟨_, opair_mem_cut.2 ⟨hy, h, rfl⟩, hw⟩

theorem cut_subset (f x W W' : V) : cut f (opair x (opair W W')) ⊆ prod W W' := fun p hp => by
  obtain ⟨u, h1, h2, rfl⟩ := mem_cut.1 hp
  exact opair_mem_prod.2 ⟨h1, h2⟩

theorem app_mem_Vs {l f x : V} (hl : IsLim l) (hf : f ∈ Vs l) : app f x ∈ Vs l :=
  isTrans_mem_Vs hl (fun z hz => by
    obtain ⟨y, hy, hz⟩ := mem_app.1 hz
    exact mem_sUnion.2 ⟨y, mem_sUnion_sUnion_right hy, hz⟩) (sUnion_mem_Vs hl (sUnion_mem_Vs hl (sUnion_mem_Vs hl hf)))

section Alg

variable {l g c : V} (hl : IsLim l) (hB : IsAlg (Vs l) g c) {F G : V → V}

include hl hB

theorem SkF.succ (hF : SkF (Vs l) g c F) : SkF (Vs l) g c fun x => SetModel.succ (F x) := by
  have key : SkF (Vs l) g c SetModel.succ := by
    refine SkF.of_graph hB (fun x hx => union_mem_Vs hl hx (upair_mem_Vs hl hx hx)) ?_
    refine (by prove_sk : SkP (Vs l) g c fun z => ∀ w, w ∈ Vs l → (w ∈ psnd z ↔ w ∈ pfst z ∨ w = pfst z)).congr
      fun z hz => ⟨fun h w _ => by rw [h, mem_succ], fun h => ext fun w => ?_⟩
    by_cases hw : w ∈ Vs l
    · rw [h w hw, mem_succ]
    · refine iff_of_false (fun h' => hw (hB.trans _ (hB.psnd_mem hz) w h')) fun h' => hw ?_
      rcases mem_succ.1 h' with h' | rfl
      · exact hB.trans _ (hB.pfst_mem hz) w h'
      · exact hB.pfst_mem hz
  exact key.comp hB hF

theorem SkF.app₂ (hF : SkF (Vs l) g c F) (hG : SkF (Vs l) g c G) :
    SkF (Vs l) g c fun x => SetModel.app (F x) (G x) := by
  have key : SkF (Vs l) g c fun p => SetModel.app (pfst p) (psnd p) := by
    refine SkF.of_graph hB (fun x hx => app_mem_Vs hl (hB.pfst_mem hx)) ?_
    refine (by prove_sk : SkP (Vs l) g c fun z => ∀ w, w ∈ Vs l → (w ∈ psnd z ↔ ∃ y, y ∈ Vs l ∧
      (opair (psnd (pfst z)) y ∈ pfst (pfst z) ∧ w ∈ y))).congr fun z hz => ?_
    have h1 : ∀ w, w ∈ SetModel.app (pfst (pfst z)) (psnd (pfst z)) ↔ ∃ y, y ∈ Vs l ∧
        (opair (psnd (pfst z)) y ∈ pfst (pfst z) ∧ w ∈ y) := fun w => by
      rw [mem_app]
      refine exists_congr fun y => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      exact hB.trans _ (sUnion_mem_Vs hl (sUnion_mem_Vs hl (hB.pfst_mem (hB.pfst_mem hz)))) y
        (mem_sUnion_sUnion_right h.1)
    refine ⟨fun h w _ => by rw [h, h1], fun h => ext fun w => ?_⟩
    by_cases hw : w ∈ Vs l
    · rw [h w hw, h1]
    · exact iff_of_false (fun h' => hw (hB.trans _ (hB.psnd_mem hz) w h'))
        fun h' => hw (hB.trans _ (app_mem_Vs hl (hB.pfst_mem (hB.pfst_mem hz))) w h')
  simpa using key.comp hB (hF.pair hG)

theorem SkClosed.succ_mem {X : V → Prop} (hX : SkClosed (Vs l) g c X) {x : V} (hx : X x) : X (SetModel.succ x) :=
  hX.skF (SkF.succ hl hB .id) hx

theorem SkClosed.app_mem {X : V → Prop} (hX : SkClosed (Vs l) g c X) {f x : V} (hf : X f) (hx : X x) :
    X (SetModel.app f x) := by
  simpa using hX.skF (SkF.app₂ hl hB (SkF.fst hB .id) (SkF.snd hB .id)) (hX.opair f x hf hx)

end Alg

/-- A limit ordinal of the form `α + ω`. -/
theorem exists_add_omega {α : V} (hα : IsOrd α) :
    ∃ l : V, IsLim l ∧ α ∈ l ∧ ∀ β, β ∈ l → ∃ k, k ∈ (omega : V) ∧ β ⊆ addN α k ∧ addN α k ∈ l := by
  have hO : ∀ k, k ∈ (omega : V) → IsOrd (addN α k) := fun k hk =>
    omega_induction (P := fun k => IsOrd (addN α k)) (by unfold addN; prove_def) (by rwa [addN_zero])
      (fun k _ ih => by rw [addN_succ]; exact ih.succ) hk
  have hl : ∀ z, z ∈ bigU (omega : V) (addN α) ↔ ∃ k, k ∈ (omega : V) ∧ z ∈ addN α k := fun z =>
    mem_bigU (V := V) (by unfold addN; prove_def)
  have h1 : ∀ k, k ∈ (omega : V) → addN α k ∈ bigU (omega : V) (addN α) := fun k hk =>
    (hl _).2 ⟨_, succ_mem_omega hk, by rw [addN_succ]; simp⟩
  have h2 : ∀ β, β ∈ bigU (omega : V) (addN α) → ∃ k, k ∈ (omega : V) ∧ β ∈ addN α k := fun β hβ => (hl β).1 hβ
  have h3 : IsOrd (bigU (omega : V) (addN α)) := by
    rw [bigU]
    refine isOrd_sUnion fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := (mem_repl (V := V) (by unfold addN; prove_def)).1 hx
    exact hO k hk
  refine ⟨_, ⟨h3, ⟨_, h1 ∅ empty_mem_omega⟩, fun β hβ => ?_⟩, by
    have := h1 ∅ empty_mem_omega; rwa [addN_zero] at this, fun β hβ => ?_⟩
  · obtain ⟨k, hk, h4⟩ := h2 β hβ
    refine (hl _).2 ⟨_, succ_mem_omega hk, ?_⟩
    rw [addN_succ]
    exact ((h3.mem hβ).succ).mem_of_subset_of_mem (hO k hk).succ (fun z hz => by
      rcases mem_succ.1 hz with h | rfl
      · exact (hO k hk).trans h h4
      · exact h4) (by simp)
  · obtain ⟨k, hk, h4⟩ := h2 β hβ
    exact ⟨k, hk, (hO k hk).1 β h4, h1 k hk⟩

end ZF

section ZFC

variable [IsZFC V]

/-- Every set is in an algebra. -/
theorem exists_isAlg_mem (a : V) : ∃ l g : V, IsLim l ∧ a ∈ Vs l ∧ IsAlg (Vs l) g a := by
  obtain ⟨l, hl, h, -⟩ := exists_add_omega (isOrd_rk a)
  obtain ⟨g, hg⟩ := exists_isAlg hl
  have ha := (mem_Vs hl.1).2 h
  exact ⟨l, g, hl, ha, hg a ha⟩

end ZFC

end SetModel
