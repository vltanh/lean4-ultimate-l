module

public import UltimateL.Basic.Determinacy.Wadge

/-!
# Martin's cone theorem

A *notion of degree* is a transitive relation `D` on the reals, read "`x` is computed from `y`", such that a real computes its two halves, and such that each strategy has a code `r` with
the property that a play against `z` is computed from `z` as soon as `r` is (`IsDegree`). If a set of reals is invariant under `D` and the games with this payoff are determined,
the set or its complement contains a cone `{z : D r z}` (`IsDegree.cone`).

## Reference

* D. A. Martin, *The axiom of determinateness and reduction principles in the analytical hierarchy*, 1968.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-- The even numbers. -/
noncomputable def evs : V := sep omega fun n => ∃ k, k ∈ (omega : V) ∧ n = dbl k

@[defn] protected theorem DT.evs {n : ℕ} : DT fun _ : Fin n → V => (evs : V) := by unfold SetModel.evs; prove_def

theorem mem_evs {n : V} : n ∈ (evs : V) ↔ n ∈ (omega : V) ∧ ∃ k, k ∈ (omega : V) ∧ n = dbl k := by unfold evs; exact mem_sep

theorem dbl_mem_evs {k : V} (hk : k ∈ (omega : V)) : dbl k ∈ (evs : V) := mem_evs.2 ⟨dbl_mem hk, k, hk, rfl⟩

theorem succ_dbl_notMem_evs {k : V} (hk : k ∈ (omega : V)) : succ (dbl k) ∉ (evs : V) := fun h => by
  obtain ⟨-, m, hm, h⟩ := mem_evs.1 h
  exact dbl_ne hm hk h.symm

theorem evn_mem {w : V} (hw : w ∈ Rl V) : evn w ∈ Rl V := mem_Rl.2 (isFunc_evn (mem_Rl.1 hw))

theorem odd_mem {w : V} (hw : w ∈ Rl V) : odd w ∈ Rl V := mem_Rl.2 (isFunc_odd (mem_Rl.1 hw))

theorem app_evn {w k : V} (hk : k ∈ (omega : V)) : app (evn w) k = app w (dbl k) := app_lam (F := fun k => app w (dbl k)) hk

theorem app_odd {w k : V} (hk : k ∈ (omega : V)) : app (odd w) k = app w (succ (dbl k)) := app_lam (F := fun k => app w (succ (dbl k))) hk

/-- A notion of degree on the reals: `D x y` says that `x` is computed from `y`. -/
structure IsDegree (D : V → V → Prop) : Prop where
  trans : ∀ x y z, D x y → D y z → D x z
  even : ∀ w, w ∈ Rl V → D (evn w) w
  odd' : ∀ w, w ∈ Rl V → D (odd w) w
  first : ∀ σ, IsFunc σ (FinSeq omega) omega → ∃ r, r ∈ Rl V ∧ ∀ w, w ∈ Rl V → Follows σ evs w → D r (odd w) → D w (odd w)
  second : ∀ σ, IsFunc σ (FinSeq omega) omega → ∃ r, r ∈ Rl V ∧ ∀ w, w ∈ Rl V → Follows σ (omega \ evs) w → D r (evn w) → D w (evn w)

end ZF

section ZFC

variable [IsZFC V]

/-- The real with the given halves. -/
theorem exists_join {x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) : ∃ w, w ∈ Rl V ∧ evn w = x ∧ odd w = y := by
  obtain ⟨w, hw, h⟩ := exists_pairR (mem_Rl.1 hx) (mem_Rl.1 hy)
  exact ⟨w, mem_Rl.2 hw, h⟩

section

variable {D : V → V → Prop}

/-- **Martin's cone theorem** for the payoff `A`. -/
theorem IsDegree.cone (hD : IsDegree D) {A : V} (hdet : IsDet omega evs A) (hinv : ∀ x y, x ∈ A → y ∈ Rl V → D x y → D y x → y ∈ A) :
    ∃ r, r ∈ Rl V ∧ ((∀ z, z ∈ Rl V → D r z → z ∈ A) ∨ ∀ z, z ∈ Rl V → D r z → z ∉ A) := by
  rcases hdet with ⟨σ, hσ, h⟩ | ⟨σ, hσ, h⟩
  · obtain ⟨r, hr, h1⟩ := hD.first σ hσ
    refine ⟨r, hr, .inl fun z hz hrz => ?_⟩
    obtain ⟨x, hx, -, hxz⟩ := exists_join hz hz
    obtain ⟨w, hw, h2, h3⟩ := exists_against (E := evs) hσ (mem_Rl.1 hx)
    have hw' : w ∈ Rl V := mem_Rl.2 hw
    have h4 : odd w = z := by
      rw [← hxz]
      exact (mem_Rl.1 (odd_mem hw')).ext (mem_Rl.1 (odd_mem hx)) fun k hk => by rw [app_odd hk, app_odd hk, h3 _ (succ_mem_omega (dbl_mem hk)) (succ_dbl_notMem_evs hk)]
    exact hinv w z (h w hw h2) hz (by have := h1 w hw' h2; rw [h4] at this; exact this hrz) (h4 ▸ hD.odd' w hw')
  · obtain ⟨r, hr, h1⟩ := hD.second σ hσ
    refine ⟨r, hr, .inr fun z hz hrz hzA => ?_⟩
    obtain ⟨x, hx, hxz, -⟩ := exists_join hz hz
    obtain ⟨w, hw, h2, h3⟩ := exists_against (E := omega \ evs) hσ (mem_Rl.1 hx)
    have hw' : w ∈ Rl V := mem_Rl.2 hw
    have h4 : evn w = z := by
      rw [← hxz]
      exact (mem_Rl.1 (evn_mem hw')).ext (mem_Rl.1 (evn_mem hx)) fun k hk => by rw [app_evn hk, app_evn hk, h3 _ (dbl_mem hk) fun h => (mem_sdiff.1 h).2 (dbl_mem_evs hk)]
    exact (mem_sdiff.1 (h w hw h2)).2 (hinv z w hzA hw' (h4 ▸ hD.even w hw') (by have := h1 w hw' h2; rw [h4] at this; exact this hrz))

end

end ZFC

end SetModel
