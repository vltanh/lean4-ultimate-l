module

public import UltimateL.Basic.Determinacy.CodingLemma
public import UltimateL.Basic.Determinacy.WadgeDeterminacy
public import UltimateL.Basic.SetTheory.Hessenberg

/-!
# The ordinal `Θ` under the axiom of determinacy

`Θ` is the set of the ordinals that are empty or an image of the reals (`IsTheta`).

* `AD.isImR_power_prod`, `AD.hartogs_mem_theta`: under AD, the power set of `κ × κ` is an image of the reals for an infinite ordinal `κ < Θ`, and the cardinal successor of `κ` is below `Θ`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Power sets and cardinal successors -/

/-- If `S` injects into `T` and the power set of `T` is an image of the reals, then the power set of `S` is one. -/
theorem IsImR.power_of_leC {S T : V} (hT : IsImR (power T)) (h : S ≼ᶜ T) : IsImR (power S) := by
  obtain ⟨j, hj, hinj⟩ := h
  have hm : ∀ A p, p ∈ sep S (fun p => app j p ∈ A) ↔ p ∈ S ∧ app j p ∈ A := fun A p => mem_sep
  refine hT.image (F := fun A => sep S fun p => app j p ∈ A) (fun A _ => mem_power.2 fun p hp => ((hm A p).1 hp).1) fun B hB => ?_
  have hB := mem_power.1 hB
  refine ⟨repl B (app j), mem_power.2 fun z hz => ?_, SetModel.ext fun p => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hz
    exact hj.app_mem (hB p hp)
  · rw [hm, mem_repl]
    constructor
    · rintro ⟨hp, q, hq, h1⟩
      rwa [hinj p q hp (hB q hq) h1]
    · exact fun hp => ⟨hB p hp, p, hp, rfl⟩

/-- Under AD, the power set of `κ × κ` is an image of the reals if the infinite ordinal `κ` is one. -/
theorem AD.isImR_power_prod (h : AD V) {κ : V} (hκ : IsOrd κ) (hω : omega ⊆ κ) (hI : IsImR κ) : IsImR (power (prod κ κ)) :=
  (h.isImR_power hκ hI).power_of_leC (square_leC_ord hκ hω)

/-- The order of the values of an injection `i` of the ordinal `α` is a well-order with the order type `α`. -/
theorem IsInj.isWellOn {i α κ : V} (hα : IsOrd α) (hi : IsInj i α κ) :
    IsWellOn (sep (prod κ κ) fun p => ∃ ξ η, ξ ∈ η ∧ η ∈ α ∧ p = opair (app i ξ) (app i η)) (repl α (app i)) ∧
      ran (wrk (sep (prod κ κ) fun p => ∃ ξ η, ξ ∈ η ∧ η ∈ α ∧ p = opair (app i ξ) (app i η)) (repl α (app i))) = α := by
  have hR : ∀ ξ η, ξ ∈ α → η ∈ α → (opair (app i ξ) (app i η) ∈ sep (prod κ κ) (fun p => ∃ ξ η, ξ ∈ η ∧ η ∈ α ∧ p = opair (app i ξ) (app i η)) ↔ ξ ∈ η) := fun ξ η hξ hη => by
    rw [mem_sep, opair_mem_prod, and_iff_right ⟨hi.1.app_mem hξ, hi.1.app_mem hη⟩]
    constructor
    · rintro ⟨ξ', η', h1, h2, h3⟩
      obtain ⟨h4, h5⟩ := opair_inj.1 h3
      rwa [hi.2 _ _ hξ (hα.trans h1 h2) h4, hi.2 _ _ hη h2 h5]
    · exact fun h1 => ⟨ξ, η, h1, hη, rfl⟩
  generalize sep (prod κ κ) (fun p => ∃ ξ η, ξ ∈ η ∧ η ∈ α ∧ p = opair (app i ξ) (app i η)) = R at hR
  have hS : ∀ z, z ∈ repl α (app i) ↔ ∃ ξ, ξ ∈ α ∧ z = app i ξ := fun z => mem_repl
  have hw : IsWellOn R (repl α (app i)) := by
    refine ⟨fun x hx y hy z hz hxy hyz => ?_, fun x hx y hy => ?_, fun B hB ⟨b, hb⟩ => ?_⟩
    · obtain ⟨ξ, hξ, rfl⟩ := (hS x).1 hx
      obtain ⟨η, hη, rfl⟩ := (hS y).1 hy
      obtain ⟨ζ, hζ, rfl⟩ := (hS z).1 hz
      exact (hR _ _ hξ hζ).2 ((hα.mem hζ).trans ((hR _ _ hξ hη).1 hxy) ((hR _ _ hη hζ).1 hyz))
    · obtain ⟨ξ, hξ, rfl⟩ := (hS x).1 hx
      obtain ⟨η, hη, rfl⟩ := (hS y).1 hy
      rw [hR _ _ hξ hη, hR _ _ hη hξ]
      exact ((hα.mem hξ).trichotomy (hα.mem hη)).imp_right (Or.imp_left fun h => by rw [h])
    · obtain ⟨β, hβ, rfl⟩ := (hS b).1 (hB b hb)
      obtain ⟨γ, -, ⟨h1, h2⟩, h3⟩ := (hα.mem hβ).exists_least (P := fun ξ => ξ ∈ α ∧ app i ξ ∈ B) ⟨hβ, hb⟩
      refine ⟨_, h2, fun y hy h4 => ?_⟩
      obtain ⟨ξ, hξ, rfl⟩ := (hS y).1 (hB y hy)
      exact h3 ξ ((hR _ _ hξ h1).1 h4) ⟨hξ, hy⟩
  refine ⟨hw, ?_⟩
  have h1 : ∀ ξ, IsOrd ξ → ξ ∈ α → app (wrk R (repl α (app i))) (app i ξ) = ξ := fun ξ hξ =>
    IsOrd.induction (P := fun ξ => ξ ∈ α → app (wrk R (repl α (app i))) (app i ξ) = ξ) (fun ξ _ ih hξ => SetModel.ext fun z => by
      rw [hw.isRkOn_wrk.mem_iff ((hS _).2 ⟨ξ, hξ, rfl⟩)]
      constructor
      · rintro ⟨y, hy, h2, rfl⟩
        obtain ⟨η, hη, rfl⟩ := (hS y).1 hy
        have h3 := (hR _ _ hη hξ).1 h2
        rwa [ih η h3 hη]
      · intro hz
        have hzα := hα.trans hz hξ
        exact ⟨_, (hS _).2 ⟨z, hzα, rfl⟩, (hR _ _ hzα hξ).2 hz, (ih z hz hzα).symm⟩) hξ
  refine SetModel.ext fun z => ?_
  rw [mem_ran]
  constructor
  · rintro ⟨x, hx⟩
    have hxS := (opair_mem_prod.1 (hw.isFunc_wrk.1 _ hx)).1
    obtain ⟨ξ, hξ, rfl⟩ := (hS x).1 hxS
    rwa [(hw.isFunc_wrk.opair_mem_iff hxS).1 hx, h1 ξ (hα.mem hξ) hξ]
  · intro hz
    have h2 := hw.isFunc_wrk.opair_app_mem ((hS _).2 ⟨z, hz, rfl⟩)
    rw [h1 z (hα.mem hz) hz] at h2
    exact ⟨_, h2⟩

/-- Under AD, the set `μ` of the ordinals that inject into the infinite ordinal `κ` is an image of the reals if `κ` is one. -/
theorem AD.isImR_hartogs (h : AD V) {κ μ : V} (hκ : IsOrd κ) (hω : omega ⊆ κ) (hI : IsImR κ) (hμ : ∀ α, α ∈ μ ↔ IsOrd α ∧ α ≼ᶜ κ) : IsImR μ := by
  refine ((h.isImR_power_prod hκ hω hI).prod (h.isImR_power hκ hI)).of_cover ⟨κ, (hμ κ).2 ⟨hκ, .refl κ⟩⟩ (F := fun p => ran (wrk (pfst p) (psnd p))) fun α hα => ?_
  obtain ⟨hα, i, hi⟩ := (hμ α).1 hα
  refine ⟨opair (sep (prod κ κ) fun p => ∃ ξ η, ξ ∈ η ∧ η ∈ α ∧ p = opair (app i ξ) (app i η)) (repl α (app i)),
    opair_mem_prod.2 ⟨mem_power.2 fun p hp => ((mem_sep).1 hp).1, mem_power.2 fun z hz => ?_⟩, by rw [pfst_opair, psnd_opair]; exact (hi.isWellOn hα).2⟩
  obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hz
  exact hi.1.app_mem hξ

/-- **`Θ` is a limit of cardinals** under AD: the set `μ` of the ordinals that inject into the infinite ordinal `κ < Θ` is below `Θ`. -/
theorem AD.hartogs_mem_theta (h : AD V) {θ κ μ : V} (hθ : IsTheta θ) (hκ : κ ∈ θ) (hω : omega ⊆ κ) (hμo : IsOrd μ) (hμ : ∀ α, α ∈ μ ↔ IsOrd α ∧ α ≼ᶜ κ) : μ ∈ θ :=
  hθ.mem_of_isImR hμo (h.isImR_hartogs (hθ.1.mem hκ) hω (hθ.isImR hκ fun h0 => notMem_empty _ (h0 ▸ hω _ empty_mem_omega)) hμ)

end SetModel
