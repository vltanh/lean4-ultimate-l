module

public import UltimateL.Basic.SetTheory.LargeCardinals

/-!
# A supercompact cardinal is a limit of Woodin cardinals

* `EndEmb.Full.isWoodin`: an end embedding whose range contains the subsets of its members preserves Woodin cardinals.
* `IsSupercompact.exists_isWoodin`: below a supercompact cardinal there are arbitrarily large Woodin cardinals. The proof is by Magidor's reflection.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem EndEmb.map_cmp (j s : W) : e (cmp j s) = cmp (e j) (e s) := by
  unfold cmp
  rw [e.map_lam (F' := fun i => app (e j) (app (e s) i)) (fun i _ => by simp), e.map_dom]

theorem EndEmb.isElemEmb {j M N : W} (h : IsElemEmb j M N) : IsElemEmb (e j) (e M) (e N) := by
  refine ⟨e.isFunc_iff.2 h.1, fun c hc s hs => ?_⟩
  rw [← e.map_Vs_omega] at hc
  rw [← e.map_FinSeq] at hs
  obtain ⟨c, hc', rfl⟩ := e.mem_map.1 hc
  obtain ⟨s, hs', rfl⟩ := e.mem_map.1 hs
  rw [← e.map_cmp, ← e.map_Sat, ← e.map_Sat, e.mem_iff, e.mem_iff]
  exact h.2 c hc' s hs'

variable {e}

theorem EndEmb.Full.isWoodin (he : e.Full) {η : W} (hη : IsWoodin η) : IsWoodin (e η) := by
  have hO : IsOrd η := hη.1.1.1.1
  have hV : ∀ {α : W}, α ∈ η → e (Vs α) = Vs (e α) := fun hα => he.map_Vs (hO.mem hα)
  refine ⟨he.isInacc_iff.2 hη.1, fun A hA => ?_⟩
  rw [← he.map_Vs hO] at hA
  obtain ⟨A, rfl⟩ := he _ _ hA
  obtain ⟨κ, hκ, h⟩ := hη.2 A (e.subset_iff.1 hA)
  refine ⟨e κ, e.mem_iff.2 hκ, fun l hl => ?_⟩
  obtain ⟨l, hl', rfl⟩ := e.mem_map.1 hl
  obtain ⟨θ, hθ, h1, N, j, h2, h3, h4, h5, h6, h7⟩ := h l hl'
  refine ⟨e θ, e.mem_iff.2 hθ, fun h => h1 (he.leC_iff.1 h), e N, e j, e.isTrans_iff.2 h2, hV hθ ▸ e.isElemEmb h3, ⟨fun α hα => ?_, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨α, hα', rfl⟩ := e.mem_map.1 hα
    rw [← e.map_app, h4.1 α hα']
  · rw [← e.map_app, e.mem_iff]; exact h4.2
  · rw [← e.map_app, e.mem_iff]; exact h5
  · rw [← hV hl', e.subset_iff]; exact h6
  · rw [← hV hκ, ← hV hl', ← e.map_inter, ← e.map_app, ← e.map_inter, ← e.map_inter, h7]

end

variable {V : Type u} [L.Structure V]

section ZFC

variable [IsZFC V]

/-- **A supercompact cardinal is a limit of Woodin cardinals.** -/
theorem IsSupercompact.exists_isWoodin [Countable V] {δ ρ : V} (hδ : IsSupercompact δ) (hρ : ρ ∈ δ) : ∃ η, η ∈ δ ∧ ρ ∈ η ∧ IsWoodin η := by
  obtain ⟨W, _, _, _, e, Θ, hΘ, hδΘ, -, hr⟩ := exists_reflecting_extension hδ.isInacc.1 δ
  have hδ' : IsSupercompact (e δ) := (UP.isSupercompact.map_iff e ![δ]).2 hδ
  have hw : IsWoodin (e δ) := (UP.isWoodin.map_iff e ![δ]).2 hδ.isWoodin
  have hδO := hδ'.1
  have hρ' : e ρ ∈ e δ := (UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) e ![ρ, δ]).2 hρ
  refine (UP.map_iff (P := fun _ c => ∃ η, η ∈ c 0 ∧ c 1 ∈ η ∧ IsWoodin η) (by unfold IsWoodin; prove_up) e ![δ, ρ]).1 ?_
  obtain ⟨l, g, -, -, hB⟩ := exists_isAlg_mem (Vs Θ)
  have hδΘ' : e δ ∈ Θ := by have := (mem_Vs hΘ.1).1 hδΘ; rwa [rk_ord hδO] at this
  obtain ⟨r, hr'⟩ := hδ'.exists_reflection hB hΘ .const hr hδΘ' (isTrans_Vs hΘ.1 _ hδΘ _ hρ')
  have h1 : IsWoodin (⟨e δ, r.δ_mem⟩ : r.M) := (UP.isWoodin.map_iff (Sub.inc r.M) ![⟨e δ, r.δ_mem⟩]).1 hw
  have h2 : r.ι ⟨e δ, r.δ_mem⟩ = r.m ∩ e δ := r.col_δ hδO
  exact ⟨r.m ∩ e δ, r.inter_mem, mem_inter.2 ⟨(r.mem_m _).2 hr', hρ'⟩, h2 ▸ r.ι_full.isWoodin h1⟩

end ZFC

end SetModel
