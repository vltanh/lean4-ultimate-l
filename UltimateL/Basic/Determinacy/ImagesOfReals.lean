module

public import UltimateL.Basic.Determinacy.RealCodes
public import UltimateL.Basic.SetTheory.UniformTerms

/-!
# Images of the reals and the ordinal `Θ`

`IsImR S` says that some function maps the reals onto the set `S`. `IsTheta θ` says that `θ` is the set of the ordinals that are empty or an image of the reals. In a model of ZF there is
exactly one such `θ` (`exists_isTheta`, `IsTheta.unique`). It is a limit ordinal above `ω` (`IsTheta.isLim`, `IsTheta.omega_mem`).

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Section 2.
* J. R. Steel, *The derived model theorem*, Section 7.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `S` is an image of the reals. -/
def IsImR (S : V) : Prop := ∃ g, IsFunc g (Rl V) S ∧ ∀ s, s ∈ S → ∃ x, x ∈ Rl V ∧ app g x = s

@[defn] protected theorem DP.isImR {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsImR (f c) := by unfold SetModel.IsImR; prove_def

@[defnu] protected theorem UP.isImR {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UP fun A c => IsImR (f A c) := by
  unfold SetModel.IsImR; prove_up

/-- `θ` is the set of the ordinals that are empty or an image of the reals. -/
def IsTheta (θ : V) : Prop := IsOrd θ ∧ ∀ α, α ∈ θ ↔ IsOrd α ∧ (α = ∅ ∨ IsImR α)

@[defn] protected theorem DP.isTheta {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsTheta (f c) := by unfold SetModel.IsTheta; prove_def

@[defnu] protected theorem UP.isTheta {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UP fun A c => IsTheta (f A c) := by
  unfold SetModel.IsTheta; prove_up

/-! ### Images of the reals -/

section

variable {S T : V}

/-- A definable map of the reals onto `S`. -/
theorem isImR_of {F : V → V} (h : ∀ x, x ∈ Rl V → F x ∈ S) (h' : ∀ s, s ∈ S → ∃ x, x ∈ Rl V ∧ F x = s)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsImR S :=
  ⟨lam (Rl V) F, (isFn_lam _ hF).isFunc fun x hx => by rw [app_lam hx hF]; exact h x hx, fun s hs => by
    obtain ⟨x, hx, h1⟩ := h' s hs
    exact ⟨x, hx, by rw [app_lam hx hF, h1]⟩⟩

theorem isImR_Rl : IsImR (Rl V) := isImR_of (F := fun x => x) (fun _ h => h) fun x hx => ⟨x, hx, rfl⟩

theorem IsImR.nonempty (h : IsImR S) : ∃ s, s ∈ S := by
  obtain ⟨g, hg, -⟩ := h
  exact ⟨_, hg.app_mem (cstR_mem empty_mem_omega)⟩

/-- An image of an image of the reals is an image of the reals. -/
theorem IsImR.image (hS : IsImR S) {F : V → V} (h : ∀ x, x ∈ S → F x ∈ T) (h' : ∀ t, t ∈ T → ∃ x, x ∈ S ∧ F x = t)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsImR T := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨g, hg, hg'⟩ := hS
  refine isImR_of (F := fun x => F (app g x)) (fun x hx => h _ (hg.app_mem hx)) fun t ht => ?_
  obtain ⟨s, hs, h1⟩ := h' t ht
  obtain ⟨x, hx, rfl⟩ := hg' s hs
  exact ⟨x, hx, h1⟩

/-- A nonempty subset of an image of the reals is an image of the reals. -/
theorem IsImR.of_subset (hS : IsImR S) (h : T ⊆ S) (h0 : ∃ t, t ∈ T) : IsImR T := by
  classical
  obtain ⟨t, ht⟩ := h0
  refine hS.image (F := fun x => if x ∈ T then x else t) (fun x _ => ?_) (fun s hs => ⟨s, h s hs, ite_eq_left hs⟩) (.ite (by prove_def) (by prove_def) (by prove_def))
  by_cases hx : x ∈ T
  · simp [hx]
  · simpa [hx] using ht

/-- If `S` is an image of the reals, a definable map covers the nonempty set `T` with its values on `S`, and the other values are arbitrary, then `T` is an image of the reals. -/
theorem IsImR.of_cover (hS : IsImR S) (h0 : ∃ t, t ∈ T) {F : V → V} (h : ∀ t, t ∈ T → ∃ x, x ∈ S ∧ F x = t)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsImR T :=
  (hS.image (T := repl S F) (F := F) (fun x hx => mem_repl_of_mem hx hF) (fun t ht => by
    obtain ⟨x, hx, rfl⟩ := (mem_repl hF).1 ht
    exact ⟨x, hx, rfl⟩) hF).of_subset (fun t ht => by
    obtain ⟨x, hx, rfl⟩ := h t ht
    exact mem_repl_of_mem hx hF) h0

theorem IsImR.prod (hS : IsImR S) (hT : IsImR T) : IsImR (prod S T) := by
  obtain ⟨g, hg, hg'⟩ := hS
  obtain ⟨h, hh, hh'⟩ := hT
  refine isImR_of (F := fun w => opair (app g (evn w)) (app h (odd w))) (fun w hw => opair_mem_prod.2 ⟨hg.app_mem (evn_mem hw), hh.app_mem (odd_mem hw)⟩) fun p hp => ?_
  obtain ⟨s, t, hs, ht, rfl⟩ := mem_prod.1 hp
  obtain ⟨x, hx, rfl⟩ := hg' s hs
  obtain ⟨y, hy, rfl⟩ := hh' t ht
  exact ⟨jn x y, jn_mem hx hy, by rw [evn_jn hx hy, odd_jn hx hy]⟩

theorem isImR_omega : IsImR (omega : V) :=
  isImR_of (F := tg) (fun _ hx => tg_mem hx) fun k hk => ⟨cstR k, cstR_mem hk, app_cstR empty_mem_omega⟩

/-- An image of the reals injects into the power set of the reals. -/
theorem IsImR.leC_power (h : IsImR S) : S ≼ᶜ power (Rl V) := by
  obtain ⟨g, -, hg⟩ := h
  exact leC_power_of_surj (F := fun x => app g x) hg

/-- The successor of an image of the reals is an image of the reals. -/
theorem IsImR.succ (hS : IsImR S) : IsImR (succ S) := by
  classical
  refine (isImR_omega.prod hS).image (F := fun p => if pfst p = ∅ then S else psnd p) (fun p hp => ?_) (fun s hs => ?_)
    (.ite (by prove_def) (by prove_def) (by prove_def))
  · obtain ⟨m, s, hm, hs, rfl⟩ := mem_prod.1 hp
    rw [pfst_opair, psnd_opair]
    split
    · exact mem_succ.2 (.inr rfl)
    · exact mem_succ.2 (.inl hs)
  · rcases mem_succ.1 hs with h | rfl
    · exact ⟨opair (SetModel.succ ∅) s, opair_mem_prod.2 ⟨succ_mem_omega empty_mem_omega, h⟩, by
        rw [pfst_opair, psnd_opair, ite_eq_right (succ_ne_empty _)]⟩
    · obtain ⟨t, ht⟩ := hS.nonempty
      exact ⟨opair ∅ t, opair_mem_prod.2 ⟨empty_mem_omega, ht⟩, by rw [pfst_opair, ite_eq_left rfl]⟩

end

/-! ### The ordinal `Θ` -/

theorem exists_isTheta : ∃ θ : V, IsTheta θ := by
  obtain ⟨κ, hκ, h1⟩ := exists_hartogs (power (Rl V))
  have hm : ∀ α, α ∈ sep κ (fun α => α = ∅ ∨ IsImR α) ↔ α ∈ κ ∧ (α = ∅ ∨ IsImR α) := fun α => mem_sep
  refine ⟨sep κ fun α => α = ∅ ∨ IsImR α, ⟨fun α hα β hβ => ?_, fun α hα => (hκ.1.mem ((hm α).1 hα).1).1⟩, fun α => ⟨fun h => ⟨hκ.1.mem ((hm α).1 h).1, ((hm α).1 h).2⟩, fun h => ?_⟩⟩
  · obtain ⟨h2, h3⟩ := (hm α).1 hα
    refine (hm β).2 ⟨hκ.1.trans hβ h2, or_iff_not_imp_left.2 fun h4 => ?_⟩
    have h5 := h3.resolve_left fun h => notMem_empty β (h ▸ hβ)
    exact h5.of_subset ((hκ.1.mem h2).1 β hβ) (nonempty_iff.1 h4)
  · refine (hm α).2 ⟨(h1 α).2 ⟨h.1, ?_⟩, h.2⟩
    rcases h.2 with rfl | h2
    · exact leC_of_subset fun z hz => (notMem_empty z hz).elim
    · exact h2.leC_power

namespace IsTheta

variable {θ θ' α : V} (h : IsTheta θ)

include h

theorem unique (h' : IsTheta θ') : θ = θ' := SetModel.ext fun α => (h.2 α).trans (h'.2 α).symm

theorem isOrd : IsOrd θ := h.1

theorem mem_of_isImR (hα : IsOrd α) (h1 : IsImR α) : α ∈ θ := (h.2 α).2 ⟨hα, .inr h1⟩

theorem isImR (hα : α ∈ θ) (h0 : α ≠ ∅) : IsImR α := ((h.2 α).1 hα).2.resolve_left h0

theorem omega_mem : (omega : V) ∈ θ := h.mem_of_isImR isOrd_omega isImR_omega

/-- `Θ` is a limit ordinal. -/
theorem isLim : IsLim θ := by
  refine ⟨h.1, ⟨_, h.omega_mem⟩, fun α hα => ?_⟩
  by_cases h0 : α = ∅
  · subst h0
    exact h.1.trans (succ_mem_omega empty_mem_omega) h.omega_mem
  · exact h.mem_of_isImR (h.1.mem hα).succ (h.isImR hα h0).succ

end IsTheta

end SetModel
