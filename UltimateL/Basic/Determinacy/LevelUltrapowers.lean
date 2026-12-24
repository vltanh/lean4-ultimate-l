module

public import UltimateL.Basic.Determinacy.Stretching

/-!
# Ultrapowers of the levels of a model

* `FnCl M B Q`: the level `Q` of `M` contains the functions from `B` to `Q` that belong to `M`.
* `UltCtx.of_level`, `IsUlt.of_level`: in this case, the ultrapower of `Q` by an extender `E` on subsets of `B` is the image of `Q` in the ultrapower of `M` by `E`.

## References

* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- `Q` contains the functions from `B` to `Q` that belong to `M`. -/
def FnCl (M B Q : V) : Prop := ∀ f, f ∈ M → IsFunc f B Q → f ∈ Q

@[defn] protected theorem DP.fnCl {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => FnCl (f c) (g c) (h c) := by
  unfold SetModel.FnCl; prove_def

variable {M W E P B C N v Q : V}

theorem Fun_of_level (hQ : IsLvl M Q) (hM : IsTrans M) (hcl : FnCl M B Q) {f : V} : f ∈ Fun Q B ↔ f ∈ Fun M B ∧ IsFunc f B Q := by
  rw [mem_Fun, mem_Fun]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨hM _ hQ.mem _ h1, h2⟩, h2.isFunc fun i _ => hQ.app_mem' h1 i⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨hcl f h1 h3, h2⟩

theorem UltCtx.of_level (h : UltCtx M W E P B C) (hQ : IsLvl M Q) (hQ' : IsMdl Q) (hB : B ∈ Q) : UltCtx Q W E P B C where
  mdl := hQ'
  B_mem := hB
  mem_P X := (h.mem_P X).trans ⟨fun h1 => ⟨hQ.full _ hB _ h1.1 h1.2, h1.2⟩, fun h1 => ⟨h.mdl.trans _ hQ.mem _ h1.1, h1.2⟩⟩
  ext := h.ext
  seqW := h.seqW
  funW f hf := h.funW f (h.mdl.trans _ hQ.mem _ hf)
  empty_mem := h.empty_mem
  transB := h.transB
  transC := h.transC
  sub := h.sub
  omB := h.omB
  omC := h.omC
  appB := h.appB
  appC := h.appC
  codes := h.codes
  fullB u hu y hy := h.fullB u hu y (h.mdl.trans _ hQ.mem _ hy)
  tcC := h.tcC

end ZF

section ZFC

variable [IsZFC V]

section

variable {M W E P B C N v Q : V}

/-- **The ultrapower of a level** is the image of the level. -/
theorem IsUlt.of_level (h : UltCtx M W E P B C) (hU : IsUlt E P B C M N v) (hQ : IsLvl M Q) (hcl : FnCl M B Q) :
    IsUlt E P B C Q (iu B v Q) (rst v (prod (Fun Q B) C)) := by
  have hF := fun {f} => Fun_of_level (f := f) hQ h.mdl.trans hcl
  have hsub : prod (Fun Q B) C ⊆ prod (Fun M B) C := fun p hp => by
    obtain ⟨f, a, hf, ha, rfl⟩ := mem_prod.1 hp
    exact opair_mem_prod.2 ⟨(hF.1 hf).1, ha⟩
  have hv : ∀ {f a}, f ∈ Fun Q B → a ∈ C → app (rst v (prod (Fun Q B) C)) (opair f a) = app v (opair f a) := fun hf ha =>
    hU.func.app_rst hsub (opair_mem_prod.2 ⟨hf, ha⟩)
  refine ⟨(h.isLvl_iu hU hQ).trans, (hU.func.rst hsub).isFn.isFunc fun p hp => ?_, fun x hx => ?_, fun f hf a ha g hg b hb => ?_, fun f hf a ha g hg b hb => ?_⟩
  · obtain ⟨f, a, hf, ha, rfl⟩ := mem_prod.1 hp
    rw [hv hf ha]
    exact (h.mem_iu hU (hF.1 hf).1 ha hQ.mem).2 ⟨B, h.B_mem_P, h.ext.2.2.1 a ha, fun u hu => (hF.1 hf).2.app_mem hu⟩
  · obtain ⟨f, hf, hf', a, ha, rfl⟩ := h.exists_of_mem_iu hU hQ.mem hx
    have hfQ := hF.2 ⟨hf, hf'⟩
    exact ⟨f, hfQ, a, ha, (hv hfQ ha).symm⟩
  · rw [hv hf ha, hv hg hb]; exact hU.mem_iff f (hF.1 hf).1 a ha g (hF.1 hg).1 b hb
  · rw [hv hf ha, hv hg hb]; exact hU.eq_iff f (hF.1 hf).1 a ha g (hF.1 hg).1 b hb

end

end ZFC

end SetModel
