module

public import UltimateL.Section2.Equality

/-!
# Construction of the setting of Section 2.2

Given a supercompact cardinal `δ`, a height `Θ` that reflects every formula, and finitely many parameters in `V_Θ`, there
is a `Frame` whose algebras have the parameters among their constants (`exists_frame`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- If `V_Θ` reflects all formulas, then an existential statement with a parameter in `V_Θ` has a witness in `V_Θ`. -/
theorem exists_mem_of_reflects {Θ : V} (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) {P : V → V → Prop}
    (hP : DP2 (fun c : Fin 2 → V => P (c 0) (c 1)) fun c : Fin 2 → V => P (c 0) (c 1)) {x : V} (hx : x ∈ Vs Θ)
    (h : ∃ u, P x u) : ∃ u, u ∈ Vs Θ ∧ P x u := by
  obtain ⟨φ, hφ, -⟩ := hP
  obtain ⟨u, hu⟩ := h
  have hsn : ∀ u, (Fin.snoc ![x] u : Fin 2 → V) = ![x, u] := fun u => by
    ext i; fin_cases i <;> rfl
  have h1 := (hr 1 (∼(∀' ∼φ)) ![x] fun i => by fin_cases i; exact hx).2 (by
    rw [BoundedFormula.realize_not, BoundedFormula.realize_all]
    exact fun h => h u (by rw [hsn]; exact (hφ ![x, u]).1 hu))
  by_contra hcon
  refine h1 fun u hu h2 => hcon ⟨u, hu, ?_⟩
  refine (hφ ![x, u]).2 ((hr 2 φ ![x, u] fun i => ?_).1 ?_)
  · fin_cases i
    · exact hx
    · exact hu
  · rw [← hsn]; exact h2

end SetModel

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem exists_frame {δ κ Θ T : V} (hδ : IsSupercompact δ) (hκ : κ = δ ∨ IsOmega1 κ) (hΘ : IsLim Θ)
    (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) (hc : ∀ s, s ⊆ Vs Θ → SizeLt s δ → s ∈ Vs Θ)
    (hT : T ∈ Vs Θ) (hδT : δ ∈ T) {n : ℕ} (t : Fin n → V) (ht : ∀ i, t i ∈ T) :
    ∃ F : Frame V, F.δ = δ ∧ F.κ = κ ∧ F.Θ = Θ ∧ ∀ i, t i ∈ Vs F.l ∧ SkF (Vs F.Λ) F.g F.c fun _ => t i := by
  -- the height of the small algebra
  obtain ⟨u, hu, l₀, l, g₀, rfl, hl, hcof, hTl, hg₀⟩ := exists_mem_of_reflects hr (P := fun T u => ∃ l₀ l g₀,
      u = opair l₀ (opair l g₀) ∧ IsLim l ∧ (∀ β, β ∈ l → ∃ k, k ∈ (omega : V) ∧ β ⊆ addN l₀ k ∧ addN l₀ k ∈ l) ∧
        T ∈ Vs l ∧ ∀ c, c ∈ Vs l → IsAlg (Vs l) g₀ c) (by
      have h1 : ∀ B g c : V, IsAlg B g c ↔ IsTrans B ∧ ∅ ∈ B ∧ succ ∅ ∈ B ∧ (∀ x y, x ∈ B → y ∈ B → opair x y ∈ B) ∧
        (∀ x y, x ∈ B → y ∈ B → prod x y ∈ B) ∧ (∀ x y, x ⊆ y → y ∈ B → x ∈ B) ∧ IsFunc g (power B) B ∧
          (∀ D, D ⊆ B → D ≠ ∅ → app g D ∈ D) ∧ c ∈ B := fun B g c =>
        ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
          fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
      simp only [h1]
      unfold SetModel.IsTrans IsLim IsOrd addN app IsFunc ran prod opair succ; prove_same) hT (by
    obtain ⟨l, hl, h1, h2⟩ := exists_add_omega (isOrd_rk T)
    obtain ⟨g₀, hg₀⟩ := exists_isAlg hl
    exact ⟨_, _, l, g₀, rfl, hl, h2, (mem_Vs hl.1).2 h1, hg₀⟩)
  have htr := isTrans_Vs hl.1
  have hδl : δ ∈ Vs l := htr T hTl δ hδT
  have hΘtr := isTrans_Vs hΘ.1
  have hu1 : opair l g₀ ∈ Vs Θ := hΘtr _ (hΘtr _ hu (upair l₀ (opair l g₀)) (by simp [opair])) _ (by simp)
  have hu2 := hΘtr _ hu1 (upair l g₀) (by simp [opair])
  have hlΘ : l ∈ Vs Θ := hΘtr _ hu2 _ (by simp)
  have hg₀Θ : g₀ ∈ Vs Θ := hΘtr _ hu2 _ (by simp)
  have hlΘ' : l ∈ Θ := by have := (mem_Vs hΘ.1).1 hlΘ; rwa [rk_ord hl.1] at this
  have hδl' : δ ∈ l := by have := (mem_Vs hl.1).1 hδl; rwa [rk_ord hδ.1] at this
  -- the normal measure
  obtain ⟨U, hU⟩ := hδ.exists_measure (X := Vs Θ) fun h => by
    have h1 : δ ⊆ Vs Θ := fun α hα => ord_mem_Vs hΘ (hΘ.1.trans hα (hΘ.1.trans hδl' hlΘ'))
    exact (hδ.isCard.sizeLt_iff.1 h) (leC_of_subset h1)
  -- the constant of the large algebra
  let c₁ : Fin 8 → V := ![δ, κ, Θ, Vs Θ, l₀, l, g₀, U]
  let c : V := opair (tup ∅ c₁) (tup ∅ t)
  obtain ⟨Λ, g, hΛ, hcΛ, hB⟩ := exists_isAlg_mem c
  obtain ⟨v, hv, hv'⟩ := exists_tup_proj hB ∅ 8
  obtain ⟨w, hw, hw'⟩ := exists_tup_proj hB ∅ n
  have h1 : ∀ i, SkF (Vs Λ) g c fun _ => c₁ i := fun i =>
    (SkF.comp hB (hv i) (SkF.fst hB .const)).congr fun x _ => by
      change c₁ i = v i (pfst (opair _ _)); rw [pfst_opair, hv']
  have h2 : ∀ i, SkF (Vs Λ) g c fun _ => t i := fun i =>
    (SkF.comp hB (hw i) (SkF.snd hB .const)).congr fun x _ => by
      change t i = w i (psnd (opair _ _)); rw [psnd_opair, hw']
  exact ⟨{ δ := δ, κ := κ, Θ := Θ, Λ := Λ, g := g, c := c, l₀ := l₀, l := l, g₀ := g₀, c₀ := δ, U := U, sc := hδ, κ_eq := hκ,
           limΘ := hΘ, refl := hr, closedΘ := hc, limΛ := hΛ
           Θ_mem := by have := (mem_Vs hΛ.1).1 ((h1 2).mem hB hcΛ); rwa [show c₁ 2 = Θ from rfl, rk_ord hΘ.1] at this
           alg := hB, lim_l := hl, cof_l := hcof, δ_mem := hδl', l_mem := hlΘ', alg₀ := hg₀ δ hδl, g₀_mem := hg₀Θ
           meas := hU, skδ := h1 0, skκ := h1 1, skΘ := h1 3, skl₀ := h1 4, skl := h1 5, skg₀ := h1 6, skc₀ := h1 0
           skU := h1 7, skδ₀ := .const }, rfl, rfl, rfl, fun i => ⟨htr T hTl _ (ht i), h2 i⟩⟩

end UltimateL
