module

public import UltimateL.Basic.SetTheory.Delta0Embeddings
public import UltimateL.Basic.Forcing.SmallForcing
public import UltimateL.Basic.UniversallyBaire.CountableSystem
public import UltimateL.Basic.UniversallyBaire.Threads

/-!
# The measures of a strong embedding

* `StrongEmb.isInacc`: the critical point of a strong embedding is inaccessible.
* `der`: the ultrafilter on `V_κ` that a point `u ∈ j(V_κ)` generates; it is `κ`-complete (`StrongEmb.isCM_der`).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-- The ultrafilter on `Y` that the embedding `j` and the point `u` generate. -/
noncomputable def der (j Y u : V) : V := sep (power Y) fun Z => u ∈ app j Z

theorem mem_der {j Y u Z : V} : Z ∈ der j Y u ↔ Z ⊆ Y ∧ u ∈ app j Z := by rw [der, mem_sep, mem_power]

@[defn] protected theorem DT.der {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => der (f c) (g c) (h c) := by unfold SetModel.der; prove_def

namespace StrongEmb

variable {A κ l μ N j : V} (h : StrongEmb A κ l μ N j)
include h


/-- A point of `j(V_κ)` generates a `κ`-complete ultrafilter. -/
theorem isCM_der {u : V} (hu : u ∈ app j (Vs κ)) : IsCM κ (Vs κ) (der j (Vs κ) u) := by
  have hl := h.card.1.1
  have hκ := h.Vsκ_mem
  have hsub : ∀ {Z}, Z ⊆ Vs κ → Z ∈ Vs μ := fun hZ => h.mem_of_subset hZ
  have hF : ∀ {I F : V}, I ∈ Vs κ → (∀ i, i ∈ I → app F i ⊆ Vs κ) → lam I (app F) ∈ Vs μ := fun {I F} hI hF =>
    isTrans_mem_Vs hl (((isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact mem_power.2 (hF i hi)).1)
      (prod_mem_Vs hl (h.mem_of_mem hI) (power_mem_Vs hl hκ))
  have hFi : ∀ {I F i : V}, I ∈ Vs κ → (∀ i, i ∈ I → app F i ⊆ Vs κ) → i ∈ I → app (app j (lam I (app F))) i = app j (app F i) :=
    fun {I F i} hI hF' hi => by
      have := h.isZT
      have hiV := SetModel.isTrans_Vs h.lim.1 _ hI i hi
      have h1 := (h.emb.map_app h.isTrans_Vs h.trans (hF hI hF') (h.mem_of_mem hiV)).2
      rw [h.app_eq_self hiV, app_lam hi] at h1
      exact h1.symm
  refine ⟨fun Z hZ => (mem_der.1 hZ).1, fun Z Z' hZ h1 h2 => ?_, fun I F hI h1 => ?_, fun I F hI h1 h2 => ?_⟩
  · have := h.isZT
    obtain ⟨h3, h4⟩ := mem_der.1 hZ
    exact mem_der.2 ⟨h2, (h.emb.subset_iff h.isTrans_Vs h.trans (hsub h3) (hsub h2)).2 h1 u h4⟩
  · have h1' : ∀ i, i ∈ I → app F i ⊆ Vs κ := fun i hi => (mem_der.1 (h1 i hi)).1
    let X : V := sep (Vs κ) fun y => ∀ i, i ∈ I → y ∈ app F i
    have hX : X ⊆ Vs κ := fun y hy => ((mem_sep).1 hy).1
    refine mem_der.2 ⟨hX, ?_⟩
    refine (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ y, y ∈ c 0 → (∀ i, i ∈ c 1 → y ∈ app (c 2) i) → y ∈ c 3) (by prove_d0)
      ![Vs κ, I, lam I (app F), X] (by simp [Fin.forall_fin_succ, hκ, h.mem_of_mem hI, hF hI h1', hsub hX])).2 (fun y hy h2 => ?_) u hu
        fun i hi => ?_
    · change y ∈ X
      refine (mem_sep).2 ⟨hy, fun i (hi : i ∈ I) => ?_⟩
      have h3 := h2 i hi
      change y ∈ app (lam I (app F)) i at h3
      rwa [app_lam hi] at h3
    · change i ∈ app j I at hi
      rw [h.app_eq_self hI] at hi
      change u ∈ app (app j (lam I (app F))) i
      rw [hFi hI h1' hi]
      exact (mem_der.1 (h1 i hi)).2
  · obtain ⟨hX, h3⟩ := mem_der.1 h2
    obtain ⟨i, hi, h4⟩ := (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ y, y ∈ c 0 → ∃ i, i ∈ c 1 ∧ y ∈ app (c 2) i) (by prove_d0)
      ![sep (Vs κ) fun y => ∃ i, i ∈ I ∧ y ∈ app F i, I, lam I (app F)]
      (by simp [Fin.forall_fin_succ, h.mem_of_mem hI, hF hI h1, hsub hX])).2 (fun y hy => by
        change y ∈ sep (Vs κ) fun y => ∃ i, i ∈ I ∧ y ∈ app F i at hy
        obtain ⟨-, i, hi, h4⟩ := (mem_sep).1 hy
        exact ⟨i, hi, by change y ∈ app (lam I (app F)) i; rwa [app_lam hi]⟩) u h3
    change i ∈ app j I at hi
    change u ∈ app (app j (lam I (app F))) i at h4
    rw [h.app_eq_self hI] at hi
    rw [hFi hI h1 hi] at h4
    exact ⟨i, hi, mem_der.2 ⟨h1 i hi, h4⟩⟩

end StrongEmb

end ZF

section ZFC

variable [IsZFC V]

namespace StrongEmb

variable {A κ l μ N j : V} (h : StrongEmb A κ l μ N j)
include h

/-- The critical point of a strong embedding is an inaccessible cardinal. -/
theorem isInacc : IsInacc κ := by
  have := h.isZT
  have hκO := h.lim.1
  refine ⟨h.isReg, h.omega_mem, fun α hα => ?_⟩
  by_contra hcon
  have hpV : power α ∈ Vs κ := power_mem_Vs h.lim (ord_mem_Vs h.lim hα)
  obtain ⟨f, hf, hfi⟩ := not_not.1 fun h1 => hcon (h.isReg.isCard.sizeLt_iff.2 h1)
  let g : V := lam (power α) fun x => sUnion (sep κ fun ξ => app f ξ = x)
  have hg : ∀ ξ, ξ ∈ κ → app g (app f ξ) = ξ := fun ξ hξ => by
    rw [show app g (app f ξ) = _ from app_lam (hf.app_mem hξ)]
    refine SetModel.ext fun z => ?_
    rw [mem_sUnion]
    constructor
    · rintro ⟨η, hη, hz⟩
      obtain ⟨h1, h2⟩ := (mem_sep).1 hη
      rwa [← hfi η ξ h1 hξ h2]
    · exact fun hz => ⟨ξ, (mem_sep).2 ⟨hξ, rfl⟩, hz⟩
  have hgκ : IsFunc g (power α) κ := (isFn_lam _).isFunc fun x hx => by
    by_cases h1 : ∃ ξ, ξ ∈ κ ∧ app f ξ = x
    · obtain ⟨ξ, hξ, rfl⟩ := h1; rw [hg ξ hξ]; exact hξ
    · rw [show app g x = _ from app_lam hx, show sUnion (sep κ fun ξ => app f ξ = x) = ∅ from eq_empty_iff.2 fun z hz => by
        obtain ⟨η, hη, -⟩ := mem_sUnion.1 hz; exact h1 ⟨η, (mem_sep).1 hη⟩]
      exact empty_mem_lim h.lim
  have hκV : κ ∈ Vs μ := ord_mem_Vs h.card.1.1 h.κ_mem
  have hpV' := h.mem_of_mem hpV
  have hgV : g ∈ Vs μ := isTrans_mem_Vs h.card.1.1 hgκ.1 (prod_mem_Vs h.card.1.1 hpV' hκV)
  obtain ⟨x, hx, h2⟩ := (h.emb.d0_iff h.isTrans_Vs h.trans
    (P := fun _ c => ∀ y, y ∈ c 0 → ∃ x, x ∈ c 1 ∧ y = app (c 2) x) (by prove_d0) ![κ, power α, g]
    (by simp [Fin.forall_fin_succ, hκV, hpV', hgV])).2 (fun ξ hξ => ⟨_, hf.app_mem hξ, (hg ξ hξ).symm⟩) κ h.crit.2
  change x ∈ app j (power α) at hx
  change κ = app (app j g) x at h2
  rw [h.app_eq_self hpV] at hx
  have hxV : x ∈ Vs κ := SetModel.isTrans_Vs hκO _ hpV x hx
  have h3 := (h.emb.map_app h.isTrans_Vs h.trans hgV (h.mem_of_mem hxV)).2
  rw [h.app_eq_self hxV, h.crit.1 _ (hgκ.app_mem hx), ← h2] at h3
  exact mem_irrefl κ (by have := hgκ.app_mem hx; rwa [h3] at this)

theorem sizeLt_Vsκ : SizeLt (Vs κ) μ := ⟨κ, h.κ_mem, h.isInacc.Vs_leC⟩

end StrongEmb

end ZFC

end SetModel
