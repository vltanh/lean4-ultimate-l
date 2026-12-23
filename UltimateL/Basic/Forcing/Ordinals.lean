module

public import UltimateL.Basic.Forcing.Filter
public import UltimateL.Basic.SetTheory.Satisfaction

/-!
# The ordinals of a generic extension

A generic extension has the ordinals of the ground model (`Generic.exists_eq_chk_of_isOrd`), because the rank of the value of a name
is at most the rank of the name (`rk_ev_subset`).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem rk_mem_of_mem_tc {x y : V} (h : y ∈ tc x) : rk y ∈ rk x := by
  refine mem_induction (P := fun x => ∀ y, y ∈ tc x → rk y ∈ rk x) (by prove_def) (fun x ih y hy => ?_) x y h
  rcases mem_tc.1 hy with h | ⟨z, hz, h⟩
  · exact rk_mem h
  · exact (isOrd_rk x).trans (ih z hz y h) (rk_mem hz)

theorem rk_ev_subset (g t : V) : rk (ev g t) ⊆ rk t := by
  refine tc_induction (P := fun t => rk (ev g t) ⊆ rk t) (fun t ih => ?_) t
  by_cases h1 : ∃ x, t = chk x
  · obtain ⟨x, rfl⟩ := h1
    rw [ev_chk]
    exact (isOrd_rk _).1 _ (rk_mem_of_mem_tc mem_tc_opair)
  by_cases h2 : ∃ x, t = nm x
  · obtain ⟨τ, rfl⟩ := h2
    refine rk_subset (isOrd_rk _) fun u hu => ?_
    obtain ⟨c, s, hs, h, rfl⟩ := mem_ev_nm.1 hu
    have h3 : c ∈ tc (nm τ) := isTrans_tc _ _ (isTrans_tc _ _ (isTrans_tc _ _ mem_tc_opair _ h) (upair c c)
      (by simp [opair])) _ (by simp)
    exact (isOrd_rk _).mem_of_subset_of_mem (isOrd_rk _) (ih c h3) (rk_mem_of_mem_tc h3)
  · rw [ev_of_ne (fun x h => h1 ⟨x, h⟩) fun x h => h2 ⟨x, h⟩]
    refine rk_subset (isOrd_rk _) fun u hu => (notMem_empty u hu).elim

namespace Generic

variable {ℙ : ForcingNotion V} (G : Generic ℙ)

/-- Every ordinal of a generic extension is an ordinal of the ground model. -/
theorem exists_eq_chk_of_isOrd {α : G.Ext} (hα : IsOrd α) : ∃ β, G.chkEmb β = α := by
  obtain ⟨a, rfl⟩ := G.val_surjective α
  let E : EndEmb G.Ext G.Ext := evEmb G.chkEmb (g := G.gen) fun q => G.chk_mem_gen
  have h1 : IsOrd (E (G.val a)) := E.isOrd_iff.2 hα
  have h2 : E (G.val a) ⊆ G.chkEmb (rk a) := by
    rw [← rk_ord h1, EndEmb.map_rk]; exact rk_ev_subset _ _
  have h3 : ∃ β, G.chkEmb β = E (G.val a) := by
    rcases (h1.subset_iff (G.chkEmb.isOrd_iff.2 (isOrd_rk a))).1 h2 with h | h
    · obtain ⟨β, hβ⟩ := G.chkEmb.exists_eq' _ _ h; exact ⟨β, hβ.symm⟩
    · exact ⟨_, h.symm⟩
  obtain ⟨β, hβ⟩ := h3
  exact ⟨β, E.inj ((evEmb_chk _ _ β).trans hβ)⟩

end Generic

end SetModel
