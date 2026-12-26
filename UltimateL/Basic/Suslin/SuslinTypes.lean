module

public import UltimateL.Basic.Suslin.CodesOfTypes
public import UltimateL.Basic.Suslin.SuslinOfCodes

/-!
# Types over a tree are Suslin

Let `W` be a transitive class of a larger model `W'` (`EndEmb.IsLarger`), and let `T ∈ W` be a tree on `ω × κ`. In `W'` let `S_T` be the code `tcS T κ`, whose nodes code the types of the finite
sequences of elements of `κ`, let `γ_x` be the number of the classes of its nodes at the real `x`, and let `δ` be the ordinal of the function `x ↦ γ_x` in the ultrapower of `ω₁` by the cone measure.

* `IsIndexing.omega_subset_app`: the ordinal of the bound of an indexing is infinite, because the atoms have infinitely many classes at the reals of a cone.
* `EndEmb.SusOfCodes.single`: the Suslin representation of a set of reals of `W` with one code in `W'`.
* `EndEmb.IsLarger.isSus_type`: if `δ ≤ ν < Θ` in `W`, then every type over `T` that is in `W`, and its complement, are `ν`-Suslin in `W`. The ordinal `δ` depends on the tree `T`, but not on the type.

The proof uses one code for all types over `T` (`AD.exists_code_type`) and the Suslin representation of sets of reals of `W` with codes in `W'` (`EndEmb.IsLarger.susOfCodes`).

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 11.
-/

@[expose] public section

namespace SetModel

universe u v

/-! ### The ordinal of an indexing -/

section Indexing

variable {V : Type u} [L.Structure V] [IsZF V] {κ₁ c S l g I x : V}

/-- If all constant reals are computed from `x`, then an indexing has infinitely many values at `x`. -/
theorem IsIndexing.omega_subset (hS : IsCode S l) (hκ₁ : IsOrd κ₁) (hI : IsIndexing κ₁ S l g I) (hx : x ∈ Rl V) (h : ∀ m, m ∈ (omega : V) → Dg (cstR m) x) : omega ⊆ app g x := by
  have h1 : IsOrd (app g x) := hκ₁.mem ((mem_Fnd.1 hI.bd).1.app_mem hx)
  refine (h1.mem_or_subset isOrd_omega).elim (fun h2 => ?_) id
  refine absurd (leC_of (F := fun m => app I (opair x (pr ∅ m))) (fun m hm => ?_) fun a b ha hb h3 => ?_) (not_omega_leC_of_mem_fins (self_mem_fins h2))
  · exact hI.val _ _ hx (hS.omega_subset _ (pr_mem empty_mem_omega hm))
  · have ho := empty_mem_omega (V := V)
    have h4 := (opair_inj.1 (hI.cls x _ _ hx (hS.omega_subset _ (pr_mem ho ha)) (hS.omega_subset _ (pr_mem ho hb)) h3)).1
    have h5 : cstR a ∈ trN S x (pr ∅ a) := mem_trN.2 ⟨mem_sgR.2 ⟨cstR_mem ha, h a ha⟩, by rw [tru_omega (pr_mem ho ha), atm_pr (cstR_mem ha) ho ha, app_cstR ho]⟩
    rw [h4, mem_trN, tru_omega (pr_mem ho hb), atm_pr (cstR_mem ha) ho hb, app_cstR ho] at h5
    exact h5.2

/-- **The ordinal of an indexing is infinite.** -/
theorem IsIndexing.omega_subset_app (h : AD V) (hS : IsCode S l) (hκ₁ : IsOmega1 κ₁) (hc : IsUltRk κ₁ c) (hI : IsIndexing κ₁ S l g I) : omega ⊆ app c g := fun k hk => by
  have hω : (omega : V) ⊆ κ₁ := hκ₁.1.1 _ ((hκ₁.2 _).2 ⟨isOrd_omega, .refl _⟩)
  have hS' : IsCode (lam κ₁ fun _ => (∅ : V)) κ₁ := ⟨hκ₁.1, hω, isFn_lam _, fun i hi => by rw [app_lam (F := fun _ => (∅ : V)) hi]; exact fun z hz => (notMem_empty z hz).elim⟩
  have h1 : Cn Dg fun x => ∀ m, m ∈ (omega : V) → Dg (cstR m) x := Cn.all h isDegree_Dg (P := fun m x => Dg (cstR m) x) fun m hm => cn_cone (D := Dg) (cstR_mem hm)
  refine (hc.mem_iff hI.bd).2 ⟨_, cst_mem_Fnd (hω k hk), h1.mono fun x hx h2 => ?_, (app_const_omega h hS' hc hk).symm⟩
  rw [app_lam (F := fun _ => k) hx]
  exact hI.omega_subset hS hκ₁.1 hx h2 k hk

end Indexing

/-! ### Types -/

variable {W : Type u} {W' : Type v} [L.Structure W] [L.Structure W'] [IsZF W] [IsZF W'] {e : EndEmb W W'}

/-- A set of reals `D` of `W` that is coded in `W'` by a node of a code is `ν`-Suslin in `W`, if `ν < Θ` in `W` is infinite and bounds the ordinal of an indexing of the code. -/
theorem EndEmb.SusOfCodes.single (H : e.SusOfCodes) {θ ν D : W} {κ₁ c S l i g I : W'} (hθ : IsTheta θ) (hν : ν ∈ θ) (hω : omega ⊆ ν) (hD : D ⊆ Rl W) (hκ₁ : IsOmega1 κ₁)
    (hc : IsUltRk κ₁ c) (hS : IsCode S l) (hi : i ∈ l) (hI : IsIndexing κ₁ S l g I) (hg : app c g ⊆ e ν) (h : e D = cdA S i) : IsSus ν D := by
  have h0 : (∅ : W') ∈ succ ∅ := mem_succ.2 (.inr rfl)
  have h1 : ∀ {α : W'}, α ∈ succ (∅ : W') → α = ∅ := fun hα => (mem_succ.1 hα).elim (fun h2 => (notMem_empty _ h2).elim) fun h2 => h2
  have h2 : ∀ a : W', app (lam (succ ∅) fun _ => a) ∅ = a := fun a => app_lam (F := fun _ => a) h0
  have h3 : succ (∅ : W') ⊆ e ν := fun z hz => by
    rw [h1 hz, ← e.map_empty]; exact e.mem_iff.2 (hω _ empty_mem_omega)
  refine H (ρ := succ ∅) (S := lam (succ ∅) fun _ => S) (l := lam (succ ∅) fun _ => l) (R := lam (succ ∅) fun _ => i) (G := lam (succ ∅) fun _ => g) (I := lam (succ ∅) fun _ => I)
    hθ hν hω hD hκ₁ hc (leC_of_subset h3) (fun α hα => ?_) (h.trans (SetModel.ext fun z => ?_))
  · rw [h1 hα]; simp only [h2]; exact ⟨hS, hi, hI, hg⟩
  · rw [mem_bigU]
    constructor
    · exact fun hz => ⟨∅, h0, by simp only [h2]; exact hz⟩
    · rintro ⟨α, hα, hz⟩
      rw [h1 hα] at hz; simpa only [h2] using hz

/-- **Types are Suslin.** Every type over `T` in `W` and its complement are `ν`-Suslin in `W`, if `ν < Θ` in `W` bounds the ordinal of the standard indexing of the code of the types of finite
sequences. -/
theorem EndEmb.isSus_type (hL : e.IsLarger) (H : e.SusOfCodes) {T κ θ ν C : W} {κ₁ c₁ : W'} (hκ : IsOrd κ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hκ₁ : IsOmega1 κ₁) (hc₁ : IsUltRk κ₁ c₁)
    (hθ : IsTheta θ) (hν : ν ∈ θ) (hle : app c₁ (gmN (tcS (e T) (e κ)) (tcL (e T) (e κ))) ⊆ e ν) (hC : IsType T κ C) : IsSus ν C ∧ IsSus ν (Rl W \ C) := by
  obtain ⟨S, l, I, hS, hI, h1⟩ := hL.ad.exists_code_type (e.isOrd_iff.2 hκ) (by rw [← e.map_omega, e.subset_iff]; exact hω) (e.isTreeOn_iff.2 hT) hκ₁ (hL.dc _)
  obtain ⟨⟨i, hi, h2⟩, j, hj, h3⟩ := h1 (e C) ((e.isType_iff hL.rl hκ hT).2 hC)
  have h4 : omega ⊆ ν := e.subset_iff.1 (by rw [e.map_omega]; exact fun z hz => hle z (hI.omega_subset_app hL.ad hS hκ₁ hc₁ z hz))
  exact ⟨H.single hθ hν h4 (SetModel.isType_iff.1 hC).1 hκ₁ hc₁ hS hi hI hle h2.symm, H.single hθ hν h4 (fun x hx => (mem_sdiff.1 hx).1) hκ₁ hc₁ hS hj hI hle (by rw [h3, e.map_sdiff, hL.rl])⟩

/-- **The ordinal of the codes of types.** One ordinal `ν` of `W`, the ordinal of the standard indexing of the code of the types of finite sequences, is such that all types over `T` in `W` and their
complements are `ν`-Suslin in `W`, provided that `ν < Θ` in `W`. -/
theorem EndEmb.exists_isSus_type (hL : e.IsLarger) (H : e.SusOfCodes) {T κ θ : W} {κ₁ c₁ : W'} (hκ : IsOrd κ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hκ₁ : IsOmega1 κ₁) (hc₁ : IsUltRk κ₁ c₁)
    (hθ : IsTheta θ) : ∃ ν, IsOrd ν ∧ omega ⊆ ν ∧ e ν = app c₁ (gmN (tcS (e T) (e κ)) (tcL (e T) (e κ))) ∧ (ν ∈ θ → ∀ C, IsType T κ C → IsSus ν C ∧ IsSus ν (Rl W \ C)) := by
  have hS := isCode_tcS (e.isOrd_iff.2 hκ) (e.isTreeOn_iff.2 hT)
  have hI := hL.ad.isIndexing_std hκ₁ hS
  obtain ⟨ν, h1⟩ := hL.ord _ (hc₁.isOrd_app hκ₁.1 hI.bd)
  exact ⟨ν, e.isOrd_iff.1 (h1 ▸ hc₁.isOrd_app hκ₁.1 hI.bd), e.subset_iff.1 (by rw [e.map_omega, h1]; exact hI.omega_subset_app hL.ad hS hκ₁ hc₁), h1,
    fun h3 C hC => EndEmb.isSus_type hL H hκ hω hT hκ₁ hc₁ hθ h3 (h1 ▸ Subset.refl _) hC⟩

/-- **Types are Suslin.** Every type over `T` in `W` and its complement are `ν`-Suslin in `W`, if `ν < Θ` in `W` bounds the ordinal of the standard indexing of the code of the types of finite
sequences. -/
theorem EndEmb.IsLarger.isSus_type (hL : e.IsLarger) {T κ θ ν C : W} {κ₁ c₁ : W'} (hκ : IsOrd κ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hκ₁ : IsOmega1 κ₁) (hc₁ : IsUltRk κ₁ c₁)
    (hθ : IsTheta θ) (hν : ν ∈ θ) (hle : app c₁ (gmN (tcS (e T) (e κ)) (tcL (e T) (e κ))) ⊆ e ν) (hC : IsType T κ C) : IsSus ν C ∧ IsSus ν (Rl W \ C) :=
  EndEmb.isSus_type hL hL.susOfCodes hκ hω hT hκ₁ hc₁ hθ hν hle hC

/-- **The ordinal of the codes of types.** One ordinal `ν` of `W`, the ordinal of the standard indexing of the code of the types of finite sequences, is such that all types over `T` in `W` and their
complements are `ν`-Suslin in `W`, provided that `ν < Θ` in `W`. -/
theorem EndEmb.IsLarger.exists_isSus_type (hL : e.IsLarger) {T κ θ : W} {κ₁ c₁ : W'} (hκ : IsOrd κ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hκ₁ : IsOmega1 κ₁) (hc₁ : IsUltRk κ₁ c₁)
    (hθ : IsTheta θ) : ∃ ν, IsOrd ν ∧ omega ⊆ ν ∧ e ν = app c₁ (gmN (tcS (e T) (e κ)) (tcL (e T) (e κ))) ∧ (ν ∈ θ → ∀ C, IsType T κ C → IsSus ν C ∧ IsSus ν (Rl W \ C)) :=
  EndEmb.exists_isSus_type hL hL.susOfCodes hκ hω hT hκ₁ hc₁ hθ

end SetModel
