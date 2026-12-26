module

public import UltimateL.Basic.Determinacy.CodingComplexity

/-!
# Well-ordered unions of sets in a pointclass

Under AD, a pointclass that has a universal set and contains a prewellorder of length `l` is closed under unions of length `l` (`AD.bigU_mem`), and under unions of length `m ⊆ l`
(`AD.bigU_mem_of_subset`). A pointclass in which every set is a continuous preimage of one set has a universal set (`IsPtCl.exists_univ`).

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 4.
* Y. N. Moschovakis, *Descriptive set theory*, 7D.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Γ U X π l m B : V}

/-- `U` is a universal set for `Γ`: it is in `Γ`, and every set in `Γ` is one of its sections. -/
def IsUniv (Γ U : V) : Prop := U ∈ Γ ∧ ∀ A, A ∈ Γ → ∃ e, e ∈ Rl V ∧ ∀ x, x ∈ Rl V → (x ∈ A ↔ jn e x ∈ U)

@[defn] protected theorem DP.isUniv {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsUniv (f c) (g c) := by unfold IsUniv; prove_def

/-- **A complete set gives a universal set.** -/
theorem IsPtCl.exists_univ (hΓ : IsPtCl Γ) (hX : X ∈ Γ) (h : ∀ A, A ∈ Γ → ∃ f, IsCts f ∧ A = SetModel.pre (Rl V) f X) : ∃ U, IsUniv Γ U := by
  refine ⟨sep (Rl V) fun w => cf (evn w) (odd w) ∈ X, InP.sep_mem hΓ (by prove_inp), fun A hA => ?_⟩
  obtain ⟨f, hf, rfl⟩ := h A hA
  obtain ⟨c, hc, h1⟩ := exists_code_cts hf
  refine ⟨c, hc, fun x hx => ?_⟩
  rw [mem_sep, and_iff_right (jn_mem hc hx), evn_jn hc hx, odd_jn hc hx, h1 x hx, mem_pre, and_iff_right hx]

/-- **Closure under well-ordered unions.** Let `Γ` be a pointclass with a universal set that contains a prewellorder of length `l`. Then the union of a sequence of length `l` of sets in `Γ` is in
`Γ`. -/
theorem AD.bigU_mem (h : AD V) (hΓ : IsPtCl Γ) (hU : IsUniv Γ U) (hπ : IsNmIn Γ X π l) (hB : ∀ α, α ∈ l → app B α ∈ Γ) : bigU l (app B) ∈ Γ := by
  -- the pairs of an element `a` of `X` and an index of the set with the number `π(a)`
  obtain ⟨Z, hZ, h1, h2, h3⟩ := h.exists_subset_mem hΓ hπ (Z := sep (Rl V) fun p => evn p ∈ X ∧ ∀ x, x ∈ Rl V → (x ∈ app B (app π (evn p)) ↔ jn (odd p) x ∈ U)) fun p hp => ((mem_sep).1 hp).1
  have hUΓ := hU.1
  refine InP.mem hΓ (InP.congr (P := fun x => ∃ p, p ∈ Rl V ∧ p ∈ Z ∧ jn (odd p) x ∈ U) (by prove_inp) fun x hx => ?_) fun x hx => ?_
  · rw [mem_bigU]
    constructor
    · rintro ⟨α, hα, hx'⟩
      obtain ⟨a, ha, rfl⟩ := hπ.nm.2.2 α hα
      have ha' := hπ.sub hΓ a ha
      obtain ⟨e, he, h4⟩ := hU.2 _ (hB _ hα)
      have hp := jn_mem ha' he
      obtain ⟨q, hq, h5⟩ := h3 (jn a e) ((mem_sep).2 ⟨hp, by rwa [evn_jn ha' he], by rw [evn_jn ha' he, odd_jn ha' he]; exact h4⟩) (by rwa [evn_jn ha' he])
      obtain ⟨hq1, -, hq2⟩ := (mem_sep).1 (h1 q hq)
      rw [evn_jn ha' he] at h5
      exact ⟨q, hq1, hq, (hq2 x hx).1 (h5 ▸ hx')⟩
    · rintro ⟨p, hp, hpZ, h4⟩
      obtain ⟨-, h5, h6⟩ := (mem_sep).1 (h1 p hpZ)
      exact ⟨_, hπ.nm.2.1.app_mem h5, (h6 x hx).2 h4⟩
  · obtain ⟨α, hα, hx⟩ := (mem_bigU).1 hx
    exact hΓ.sub _ (hB α hα) x hx

/-- Closure under unions that are not longer than a prewellorder in the pointclass. -/
theorem AD.bigU_mem_of_subset (h : AD V) (hΓ : IsPtCl Γ) (hU : IsUniv Γ U) (hπ : IsNmIn Γ X π l) (hm : m ⊆ l) (hB : ∀ α, α ∈ m → app B α ∈ Γ) : bigU m (app B) ∈ Γ := by
  have h1 : ∀ α, α ∈ l → app (lam l fun α => sep (app B α) fun _ => α ∈ m) α = sep (app B α) fun _ => α ∈ m := fun α hα => app_lam hα
  have h2 := h.bigU_mem (B := lam l fun α => sep (app B α) fun _ => α ∈ m) hΓ hU hπ fun α hα => by
    rw [h1 α hα]
    by_cases hα' : α ∈ m
    · rw [show sep (app B α) (fun _ => α ∈ m) = app B α from SetModel.ext fun x => (mem_sep).trans (and_iff_left hα')]; exact hB α hα'
    · exact InP.mem hΓ ((hΓ.const False).congr fun x _ => (mem_sep).trans (iff_of_false (fun h => hα' h.2) id)) fun x hx => (hα' ((mem_sep).1 hx).2).elim
  rwa [show bigU l (app (lam l fun α => sep (app B α) fun _ => α ∈ m)) = bigU m (app B) from ?_] at h2
  refine SetModel.ext fun x => ?_
  rw [mem_bigU, mem_bigU]
  constructor
  · rintro ⟨α, hα, hx⟩; rw [h1 α hα, mem_sep] at hx; exact ⟨α, hx.2, hx.1⟩
  · rintro ⟨α, hα, hx⟩; exact ⟨α, hm α hα, by rw [h1 α (hm α hα), mem_sep]; exact ⟨hx, hα⟩⟩

end SetModel
