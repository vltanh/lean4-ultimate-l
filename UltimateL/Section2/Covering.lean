module

public import UltimateL.Section2.Frame

/-!
# The covering lemma

For every `x ∈ V_Θ`, every condition of `𝕏^*` has an extension that contains a set `y ∋ x` of size less than `δ`
(`Frame.covering`). The proof uses the normal measure on `Pk δ V_Θ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

namespace Frame

variable (F : Frame V)

/-- For almost all `y ∈ Pk δ V_Θ`, the hull of `X ∪ {y}` is an end-extension of `X`.

Departure from the paper: the paper proves this for the single set `y = i``V_Θ` in the ultrapower `i : V → M_𝒰` by the normal measure. The ultrapower of the
universe is a proper class of the model `V`, and by Łoś's theorem a statement about `i``V_Θ` in it is the statement for almost all `y`. -/
theorem ae_endExt {X : V} (hX : X ∈ xP F.κ (Vs F.Λ) F.g F.c) :
    AEs F.U F.δ (Vs F.Θ) fun y => EndExt F.δ (hul (Vs F.Λ) F.g F.c X (upair y y)) X := by
  obtain ⟨hE, hs⟩ := mem_xP.1 hX
  have hsk := isElem_iff.1 hE
  have hU := F.meas
  have hω := F.sc.2.1
  have hdl := dl_mem F.smallδ (F.sizeLt_δ hs)
  have hPk : ∀ s, s ∈ Pk F.δ (Vs F.Θ) → s ∈ Vs F.Λ := fun s hs =>
    isTrans_mem_Vs F.limΛ (mem_Pk.1 hs).1 F.VsΘ_mem
  -- one Skolem function and one parameter
  have h1 : ∀ p, p ∈ prod (Sk (Vs F.Λ) F.g F.c) X → AEs F.U F.δ (Vs F.Θ) fun y =>
      app (pfst p) (opair (psnd p) y) ∈ Vs (dl F.δ X) → app (pfst p) (opair (psnd p) y) ∈ X := by
    intro p hp
    obtain ⟨f, x, hf, hx, rfl⟩ := mem_prod.1 hp
    simp only [pfst_opair, psnd_opair]
    by_cases h : AEs F.U F.δ (Vs F.Θ) fun y => app f (opair x y) ∈ Vs (dl F.δ X)
    · -- the value is constant, and definable
      obtain ⟨w, hw, h2⟩ := hU.ae_const hω (F.inacc.sizeLt_Vs hdl) (by prove_def) h
      have hB := F.alg
      have hU' := F.skU
      have hR : SkP (Vs F.Λ) F.g F.c fun z => ∃ A, A ∈ Vs F.Λ ∧ (A ∈ F.U ∧ ∀ s, s ∈ Vs F.Λ →
          (s ∈ A → app f (opair (pfst z) s) = psnd z)) := by prove_sk
      obtain ⟨w', hw', A, -, hAU, h3⟩ := hsk.exists_mem hB (P := fun x w => ∃ A, A ∈ Vs F.Λ ∧ (A ∈ F.U ∧
          ∀ s, s ∈ Vs F.Λ → (s ∈ A → app f (opair x s) = w))) hR hx
        ⟨w, F.VsΘ_subset w (F.Vsl_subset w (F.Vsδ_subset w (Vs_mono (F.ordδ.mem hdl) F.ordδ (F.ordδ.1 _ hdl) w hw))),
          _, F.alg.trans _ (F.skU.mem F.alg F.alg.const_mem) _ h2, h2, fun s _ hs => ((mem_sep).1 hs).2⟩
      have h4 : AEs F.U F.δ (Vs F.Θ) fun s => app f (opair x s) = w' := by
        refine hU.mono A _ hAU (fun s hs => (mem_sep).2 ⟨hU.subset A hAU s hs, h3 s (hPk s (hU.subset A hAU s hs)) hs⟩)
          fun s hs => ((mem_sep).1 hs).1
      obtain ⟨s, -, h5, h6⟩ := hU.ae_exists (by prove_def) (hU.ae_and hω (by prove_def) (by prove_def) h2 h4)
      have hww : w = w' := h5.symm.trans h6
      exact hU.ae_mono (by prove_def) (by prove_def) h2 fun s _ h7 _ => by rw [h7, hww]; exact hw'
    · exact hU.ae_mono (by prove_def) (by prove_def) (hU.ae_not (by prove_def) h) fun s _ h7 h8 => (h7 h8).elim
  have h2 := hU.ae_ball (F.sizeLt_δ (F.smallκ.prod (sizeLt_Sk F.smallκ) hs)) (R := fun p y =>
    app (pfst p) (opair (psnd p) y) ∈ Vs (dl F.δ X) → app (pfst p) (opair (psnd p) y) ∈ X) (by prove_def) h1
  refine hU.ae_mono (by prove_def) (by prove_def) h2 fun y hy h3 => .of_mem (subset_hul_left F.alg hE.1 (fun z hz => by
    rw [mem_upair, or_self] at hz; exact hz ▸ hPk y hy) ⟨y, by simp⟩) fun z hz hzV => ?_
  obtain ⟨f, hf, x, hx, y', hy', rfl⟩ := mem_hul.1 hz
  rw [mem_upair, or_self] at hy'
  subst hy'
  simpa using h3 (opair f x) (opair_mem_prod.2 ⟨hf, hx⟩) (by simpa using hzV)

/-- **Lemma 2.12** (`lemma:covering`). The conditions that contain a set `y ∋ x` of size less than `δ` are dense. They form an open set, because
an extension of a condition contains it.

Departure from the paper: the ultrapower by the normal measure is replaced by statements for almost all `y` (`Frame.ae_endExt`). -/
theorem covering {X x : V} (hX : X ∈ xP F.κ (Vs F.Λ) F.g F.c) (hx : x ∈ Vs F.Θ) :
    ∃ Y, Y ∈ xP F.κ (Vs F.Λ) F.g F.c ∧ EndExt F.δ Y X ∧ ∃ y, y ∈ Y ∧ y ∈ Pk F.δ (Vs F.Θ) ∧ x ∈ y := by
  obtain ⟨hE, hs⟩ := mem_xP.1 hX
  obtain ⟨y, hy, h1, h2⟩ := F.meas.ae_exists (by prove_def) (F.meas.ae_and F.sc.2.1 (by prove_def) (by prove_def)
    (F.ae_endExt hX) (F.meas.ae_fine hx))
  have hyB : y ∈ Vs F.Λ := isTrans_mem_Vs F.limΛ (mem_Pk.1 hy).1 F.VsΘ_mem
  exact ⟨_, mem_xP.2 ⟨isElem_hul_singleton F.alg hE hyB, sizeLt_hul F.smallκ hs (F.smallκ.singleton y)⟩, h1, y,
    subset_hul_right F.alg hE.1 (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hyB) hE.2.1 y (by simp),
    hy, h2⟩

end Frame

end UltimateL
