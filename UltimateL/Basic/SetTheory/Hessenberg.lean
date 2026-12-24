module

public import UltimateL.Basic.SetTheory.Lift
public import UltimateL.Basic.SetTheory.Club
public import UltimateL.Basic.SetTheory.Skolem

/-!
# Squares of infinite sets

* `square_leC`: Hessenberg's theorem, `A × A` injects into `A` for every infinite set `A`.
* `exists_succCard`: the cardinal successor of an infinite set is an uncountable regular cardinal.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-- A finite set does not contain a copy of `ω`. -/
theorem not_omega_leC_of_mem_fins {X s : V} (hs : s ∈ fins X) : ¬ omega ≼ᶜ s := by
  refine fins_induction (P := fun s => ¬ omega ≼ᶜ s) (fun ⟨f, hf, _⟩ => notMem_empty _ (hf.app_mem empty_mem_omega))
    (fun s x _ _ ih ⟨f, hf, hi⟩ => ih ?_) hs
  have hi_inj : ∀ {a b : V}, a ∈ omega → b ∈ omega → app f a = app f b → a = b := fun {a b} ha hb => hi a b ha hb
  classical
  have hs' : ∀ i, i ∈ (omega : V) → app f i ≠ x → app f i ∈ s := fun i hi h => by
    rcases mem_union.1 (hf.app_mem hi) with h1 | h1
    · exact h1
    · rw [mem_upair, or_self] at h1; exact (h h1).elim
  by_cases hx : ∃ k, k ∈ (omega : V) ∧ app f k = x
  · obtain ⟨k, hk, rfl⟩ := hx
    have hkO := isOrd_of_mem_omega hk
    have hne : ∀ i, i ∉ k → succ i ≠ k := fun i hi h => hi (h ▸ mem_succ.2 (.inr rfl))
    refine leC_of (F := fun i => if i ∈ k then app f i else app f (succ i)) (fun i hi => ?_) fun a b ha hb h => ?_
    · split_ifs with h1
      · exact hs' i hi fun h => mem_irrefl k (hi_inj hi hk h ▸ h1)
      · exact hs' _ (succ_mem_omega hi) fun h => hne i h1 (hi_inj (succ_mem_omega hi) hk h)
    · split_ifs at h with h1 h2 h2
      · exact hi_inj ha hb h
      · have := hi_inj ha (succ_mem_omega hb) h
        exact (h2 (hkO.trans (mem_succ.2 (.inr rfl)) (this ▸ h1))).elim
      · have := hi_inj (succ_mem_omega ha) hb h
        exact (h1 (hkO.trans (mem_succ.2 (.inr rfl)) (this.symm ▸ h2))).elim
      · exact succ_inj (hi_inj (succ_mem_omega ha) (succ_mem_omega hb) h)
  · push Not at hx
    exact leC_of (F := app f) (fun i hi => hs' i hi (hx i hi)) fun a b ha hb => hi_inj ha hb

theorem self_mem_fins {k : V} (hk : k ∈ (omega : V)) : k ∈ fins k :=
  omega_induction (P := fun k => k ∈ fins k) (by prove_def) (empty_mem_fins _) (fun k _ h =>
    insert_mem_fins (fins_mono (fun z hz => mem_succ.2 (.inl hz)) k h) (mem_succ.2 (.inr rfl))) hk

theorem isCard_omega : IsCard (omega : V) := ⟨isOrd_omega, fun _ hα => not_omega_leC_of_mem_fins (self_mem_fins hα)⟩

theorem succ_leC_square {γ : V} (h0 : ∅ ∈ γ) (h1 : succ ∅ ∈ γ) : succ γ ≼ᶜ prod γ γ := by
  classical
  refine leC_of (F := fun ξ => if ξ = γ then opair (succ ∅) ∅ else opair ∅ ξ) (fun ξ hξ => ?_) fun ξ η _ _ h => ?_
  · split_ifs with h
    · exact opair_mem_prod.2 ⟨h1, h0⟩
    · exact opair_mem_prod.2 ⟨h0, (mem_succ.1 hξ).resolve_right h⟩
  · split_ifs at h with h2 h3 h3
    · rw [h2, h3]
    · exact (succ_ne_empty _ (opair_inj.1 h).1).elim
    · exact (succ_ne_empty _ (opair_inj.1 h).1.symm).elim
    · exact (opair_inj.1 h).2

/-- **Hessenberg's theorem**, for ordinals. The pairs are listed so that their maximum does not decrease. An initial segment of the list is
contained in the square of an ordinal below `α`. -/
theorem square_leC_ord {α : V} (hα : IsOrd α) (hω : omega ⊆ α) : prod α α ≼ᶜ α := by
  revert hα hω
  refine mem_induction (P := fun α => IsOrd α → omega ⊆ α → prod α α ≼ᶜ α) (by prove_def) (fun κ ih hκ hω => ?_) α
  have hωle : omega ≼ᶜ κ := leC_of_subset hω
  -- an ordinal that is not a cardinal
  by_cases hc : ∃ β, β ∈ κ ∧ κ ≼ᶜ β
  · obtain ⟨β, hβ, h⟩ := hc
    have h1 : omega ⊆ β := (isOrd_omega.mem_or_subset (hκ.mem hβ)).elim (fun h2 => (hκ.mem hβ).1 _ h2) fun h2 => by
      rcases ((hκ.mem hβ).subset_iff isOrd_omega).1 h2 with h3 | h3
      · exact (isCard_omega.2 β h3 (hωle.trans h)).elim
      · exact h3 ▸ Subset.refl _
    exact (prod_leC h h).trans ((ih β hβ (hκ.mem hβ) h1).trans (leC_of_subset (hκ.1 β hβ)))
  push Not at hc
  by_cases hκω : κ = omega
  · rw [hκω]; exact omega_prod_leC
  have hωκ : (omega : V) ∈ κ := ((isOrd_omega.subset_iff hκ).1 hω).resolve_right fun h => hκω h.symm
  -- the list of the pairs
  let mx : V → V := fun p => pfst p ∪ psnd p
  let sl : V → V := fun S => sep S fun p => ∀ q, q ∈ S → mx p ⊆ mx q
  have hsl : ∀ S p, p ∈ sl S ↔ p ∈ S ∧ ∀ q, q ∈ S → mx p ⊆ mx q := fun S p => mem_sep
  have hmx : ∀ {p}, p ∈ prod κ κ → mx p ∈ κ ∧ p ∈ prod (succ (mx p)) (succ (mx p)) := fun {p} hp => by
    obtain ⟨ξ, η, hξ, hη, rfl⟩ := mem_prod.1 hp
    have h1 : mx (opair ξ η) = ξ ∪ η := by simp [mx]
    have h2 : IsOrd (ξ ∪ η) := hκ.mem (hκ.union_mem hξ hη)
    rw [h1]
    exact ⟨hκ.union_mem hξ hη, opair_mem_prod.2 ⟨((hκ.mem hξ).mem_succ_iff h2).2 fun z hz => mem_union.2 (.inl hz),
      ((hκ.mem hη).mem_succ_iff h2).2 fun z hz => mem_union.2 (.inr hz)⟩⟩
  -- the lexicographically first element of a set of pairs
  let g₁ : V → V := fun S => lst fun ξ => ∃ η, opair ξ η ∈ S
  let g : V → V := fun S => opair (g₁ S) (lst fun η => opair (g₁ S) η ∈ S)
  have hg : ∀ S, S ⊆ prod κ κ → S ≠ ∅ → g S ∈ S := fun S hS hS0 => by
    obtain ⟨p, hp⟩ := nonempty_iff.1 hS0
    obtain ⟨ξ, η, hξ, -, rfl⟩ := mem_prod.1 (hS p hp)
    obtain ⟨-, ⟨η', hη'⟩, -⟩ := lst_spec (P := fun ξ => ∃ η, opair ξ η ∈ S) (hκ.mem hξ) ⟨η, hp⟩
    exact (lst_spec (P := fun η => opair (g₁ S) η ∈ S) (hκ.mem (opair_mem_prod.1 (hS _ hη')).2) hη').2.1
  have hne : ∀ S, S ⊆ prod κ κ → S ≠ ∅ → g (sl S) ∈ sl S := fun S hS hS0 => by
    obtain ⟨p, hp⟩ := nonempty_iff.1 hS0
    obtain ⟨μ, -, ⟨q, hq, rfl⟩, hmin⟩ := (hκ.mem (hmx (hS p hp)).1).exists_least (P := fun μ => ∃ q, q ∈ S ∧ mx q = μ) ⟨p, hp, rfl⟩
    have h1 : q ∈ sl S := (hsl S q).2 ⟨hq, fun r hr => ((hκ.mem (hmx (hS r hr)).1).not_mem_iff
      (hκ.mem (hmx (hS q hq)).1)).1 fun h => hmin _ h ⟨r, hr, rfl⟩⟩
    exact hg (sl S) (fun z hz => hS z ((hsl S z).1 hz).1) (nonempty_iff.2 ⟨q, h1⟩)
  obtain ⟨α', f, hα', hf, hran, hinj, hpick⟩ := exists_enum_of_pick (prod κ κ) (G := fun S => g (sl S))
    fun S hS hS0 => ((hsl S _).1 (hne S hS hS0)).1
  have hfm : ∀ ξ, ξ ∈ α' → app f ξ ∈ prod κ κ := fun ξ hξ => hran ▸ mem_ran.2 ⟨ξ, hf.opair_app_mem hξ⟩
  -- the list is not longer than `κ`
  have hle : α' ⊆ κ := by
    by_contra hcon
    have h := (hα'.mem_or_subset hκ).resolve_left fun h => hcon (hκ.1 _ h)
    rcases (hκ.subset_iff hα').1 h with h | h
    swap
    · exact hcon (h ▸ Subset.refl _)
    obtain ⟨h1, -⟩ := hmx (hfm κ h)
    have h2 : κ ≼ᶜ prod (succ (mx (app f κ))) (succ (mx (app f κ))) :=
      leC_of (F := app f) (fun ξ hξ => by
        have hξ' := hα'.trans hξ h
        have hS : prod κ κ \ repl ξ (app f) ⊆ prod κ κ := fun z hz => (mem_sdiff.1 hz).1
        obtain ⟨h3, h4⟩ := hpick ξ hξ'
        have h5 : app f κ ∈ prod κ κ \ repl ξ (app f) := mem_sdiff.2 ⟨hfm κ h, fun h6 => by
          obtain ⟨ζ, hζ, h7⟩ := (mem_repl).1 h6
          have := hinj κ ζ h (hα'.trans hζ hξ') h7
          exact mem_irrefl κ (this ▸ hκ.trans hζ hξ)⟩
        have h6 := ((hsl _ _).1 (h3 ▸ hne _ hS h4)).2 _ h5
        obtain ⟨h7, h8⟩ := hmx (hfm ξ hξ')
        have h9 : succ (mx (app f ξ)) ⊆ succ (mx (app f κ)) := fun z hz =>
          ((hκ.mem h7).succ.mem hz).mem_succ_iff (hκ.mem h1) |>.2 (Subset.trans (((hκ.mem h7).succ.mem hz).mem_succ_iff (hκ.mem h7) |>.1 hz) h6)
        obtain ⟨u, v, hu, hv, h10⟩ := mem_prod.1 h8
        rw [h10]; exact opair_mem_prod.2 ⟨h9 u hu, h9 v hv⟩) fun ξ η hξ hη => hinj ξ η (hα'.trans hξ h) (hα'.trans hη h)
    have h3 : mx (app f κ) ∪ omega ∈ κ := hκ.union_mem h1 hωκ
    have h4 : omega ⊆ mx (app f κ) ∪ omega := fun z hz => mem_union.2 (.inr hz)
    have h5 := ih _ h3 (hκ.mem h3) h4
    have h6 : succ (mx (app f κ)) ⊆ succ (mx (app f κ) ∪ omega) := fun z hz => by
      by_cases h7 : z = mx (app f κ)
      · rw [h7]; exact ((hκ.mem h1).mem_succ_iff (hκ.mem h3)).2 fun z hz => mem_union.2 (.inl hz)
      · exact mem_succ.2 (.inl (mem_union.2 (.inl ((mem_succ.1 hz).resolve_right h7))))
    have h7 : succ (mx (app f κ) ∪ omega) ≼ᶜ mx (app f κ) ∪ omega :=
      (succ_leC_square (h4 _ empty_mem_omega) (h4 _ (succ_mem_omega empty_mem_omega))).trans h5
    have h8 := (leC_of_subset h6).trans h7
    exact hc _ h3 (h2.trans ((prod_leC h8 h8).trans h5))
  obtain ⟨h, hh, h1⟩ := exists_fn_of_unique (R := fun p ξ => ξ ∈ α' ∧ app f ξ = p) (prod κ κ) (fun p hp => by
    rw [← hran] at hp
    obtain ⟨ξ, hξ⟩ := mem_ran.1 hp
    have h2 := (opair_mem_prod.1 (hf.1 _ hξ)).1
    exact ⟨ξ, h2, ((hf.opair_mem_iff h2).1 hξ).symm⟩) fun p _ ξ η h2 h3 => hinj ξ η h2.1 h3.1 (h2.2.trans h3.2.symm)
  exact leC_of (F := app h) (fun p hp => hle _ (h1 p hp).1) fun p q hp hq h2 => by
    rw [← (h1 p hp).2, h2, (h1 q hq).2]

end ZF

/-! ### Models of ZFC -/

section ZFC

variable [IsZFC V]

/-- **Hessenberg's theorem.** -/
theorem square_leC {A : V} (h : omega ≼ᶜ A) : prod A A ≼ᶜ A := by
  obtain ⟨κ, hκ, h1, h2⟩ := exists_card A
  have h3 : omega ⊆ κ := (hκ.1.mem_or_subset isOrd_omega).elim (fun h4 => (isCard_omega.2 κ h4 (h.trans h1)).elim) id
  exact (prod_leC h1 h1).trans ((square_leC_ord hκ.1 h3).trans h2)

/-- The cardinal successor of an infinite set is an uncountable regular cardinal. -/
theorem exists_succCard {A : V} (h : omega ≼ᶜ A) : ∃ μ : V, SmallCard μ ∧ ∀ α, α ∈ μ ↔ IsOrd α ∧ α ≼ᶜ A := by
  obtain ⟨μ, hμ, h1⟩ := exists_hartogs A
  exact ⟨μ, smallCard_hartogs h (square_leC h) hμ.1 h1, h1⟩

end ZFC

end SetModel
