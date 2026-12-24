module

public import UltimateL.Basic.SetTheory.Measures
public import UltimateL.Basic.SetTheory.OrderType
public import UltimateL.Basic.SetTheory.EndEmbedding

/-!
# Normal measures in inner models

Let `e` be an end embedding of a model `W` in a model `U`, let `δ` be a cardinal in `U`, and let `l` be an ordinal of `W`. Then
`Pk δ l` of `W` is the part of `Pk δ l` of `U` in the range of `e` (`EndEmb.mem_Pk_iff`). If a normal measure of `U` contains that part, and its
trace on `W` is an element of `W`, then the trace is a normal measure in `W` (`EndEmb.isNormalMeasure_trace`).

`IsNormalMeasure.proj` projects a normal measure on `Pk δ Y` to `Pk δ X` for `X ⊆ Y`.
-/

@[expose] public section

namespace SetModel

universe u v

section Projection

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The projection of a normal measure on `Pk δ Y` to `Pk δ X`, for `X ⊆ Y`. -/
theorem IsNormalMeasure.proj {U δ X Y : V} (hU : IsNormalMeasure U δ Y) (hδ : omega ∈ δ) (hX : X ⊆ Y) :
    ∃ W, IsNormalMeasure W δ X := by
  have himPk : ∀ s, s ∈ Pk δ Y → s ∩ X ∈ Pk δ X := fun s hs => mem_Pk.2 ⟨fun z hz => (mem_inter.1 hz).2,
    SmallCard.subset (fun z hz => (mem_inter.1 hz).1) (mem_Pk.1 hs).2⟩
  let W : V := sep (power (Pk δ X)) fun A => AEs U δ Y fun s => s ∩ X ∈ A
  have hW : ∀ A, A ∈ W ↔ A ⊆ Pk δ X ∧ AEs U δ Y fun s => s ∩ X ∈ A := fun A => by
    rw [show W = sep (power (Pk δ X)) fun A => AEs U δ Y fun s => s ∩ X ∈ A from rfl, mem_sep, mem_power]
  have hWP : ∀ {P : V → Prop}, (DP fun c : Fin 1 → V => P (c 0)) →
      (sep (Pk δ X) P ∈ W ↔ AEs U δ Y fun s => P (s ∩ X)) := fun {P} hP => by
    have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
    rw [hW]
    refine ⟨fun h => hU.ae_mono (by prove_def) (by prove_def) h.2 fun s _ hs => ((mem_sep hP).1 hs).2,
      fun h => ⟨fun s hs => ((mem_sep hP).1 hs).1, hU.ae_mono (by prove_def) (by prove_def) h fun s hs h' =>
        (mem_sep hP).2 ⟨himPk s hs, h'⟩⟩⟩
  refine ⟨W, fun A hA => ((hW A).1 hA).1, fun h => ?_, fun A B hA hAB hB => ?_, fun A hA => ?_,
    fun α k hα hk => ?_, fun x hx => ?_, fun k hk h => ?_⟩
  · obtain ⟨s, -, hs⟩ := hU.ae_exists (by prove_def) ((hW _).1 h).2
    exact notMem_empty _ hs
  · exact (hW B).2 ⟨hB, hU.ae_mono (by prove_def) (by prove_def) ((hW A).1 hA).2 fun s _ hs => hAB _ hs⟩
  · by_cases h : AEs U δ Y fun s => s ∩ X ∈ A
    · exact .inl ((hW A).2 ⟨hA, h⟩)
    · exact .inr ((hW _).2 ⟨fun z hz => (mem_sdiff.1 hz).1, hU.ae_mono (by prove_def) (by prove_def)
        (hU.ae_not (by prove_def) h) fun s hs h' => mem_sdiff.2 ⟨himPk s hs, h'⟩⟩)
  · exact (hWP (by prove_def)).2 (hU.ae_ball ⟨α, hα, .refl _⟩ (R := fun ξ s => s ∩ X ∈ app k ξ)
      (by prove_def) fun ξ hξ => ((hW _).1 (hk.app_mem hξ)).2)
  · exact (hWP (by prove_def)).2 (hU.ae_mono (by prove_def) (by prove_def) (hU.ae_fine (hX x hx)) fun s _ h =>
      mem_inter.2 ⟨h, hx⟩)
  · obtain ⟨ξ, -, h1⟩ := hU.ae_eq_of_mem hδ (F := fun s => app k (s ∩ X)) (by prove_def)
      (hU.ae_mono (by prove_def) (by prove_def) ((hWP (by prove_def)).1 h) fun s _ hs => (mem_inter.1 hs).1)
    exact ⟨ξ, (hWP (by prove_def)).2 h1⟩

end Projection

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem leC {x y : W} (h : x ≼ᶜ y) : e x ≼ᶜ e y := let ⟨f, hf⟩ := h; ⟨e f, e.isInj_iff.2 hf⟩

/-- A set of ordinals of `W` that has size less than the cardinal `δ` in `U` has size less than `δ` in `W`: its order type is less
than `δ`. -/
theorem sizeLt_iff_of_ord {s δ : W} (hs : ∀ a, a ∈ s → IsOrd a) (hδ : IsCard (e δ)) : SizeLt (e s) (e δ) ↔ SizeLt s δ := by
  constructor
  · rintro ⟨α, hα, h⟩
    have h1 : IsOrd (col s s) := isOrd_otp hs
    have h2 : col s s ≼ᶜ s := leC_of_bij (F := col s) (fun b hb => by
      obtain ⟨a, ha, -, rfl⟩ := mem_col.1 hb; exact ⟨a, ha, rfl⟩) fun a b ha hb hab => (isExt_of_isOrd hs).col_inj ha hb hab
    have h3 : s ≼ᶜ col s s := leC_of (F := col s) (fun a ha => col_mem_col ha ha) fun a b ha hb hab =>
      (isExt_of_isOrd hs).col_inj ha hb hab
    refine ⟨col s s, e.mem_iff.1 (((e.isOrd_iff.2 h1).mem_or_subset hδ.1).resolve_right fun h4 => ?_), h3⟩
    exact hδ.2 α hα ((leC_of_subset h4).trans ((e.leC h2).trans h))
  · rintro ⟨α, hα, h⟩
    exact ⟨e α, e.mem_iff.2 hα, e.leC h⟩

theorem mem_Pk_iff {s l δ : W} (hl : IsOrd l) (hδ : IsCard (e δ)) : e s ∈ Pk (e δ) (e l) ↔ s ∈ Pk δ l := by
  rw [mem_Pk, mem_Pk, e.subset_iff]
  exact and_congr_right fun h => e.sizeLt_iff_of_ord (fun a ha => hl.mem (h a ha)) hδ

/-- The trace on `W` of a normal measure of `U` is a normal measure in `W`, if it is an element of `W` and the measure contains
`Pk δ l` of `W`. -/
theorem isNormalMeasure_trace {δ l D : W} {D' : U} (hl : IsOrd l) (hδ : IsCard (e δ)) (hω : omega ∈ δ)
    (hD' : IsNormalMeasure D' (e δ) (e l)) (hP : e (Pk δ l) ∈ D') (hD : ∀ A, A ∈ D ↔ A ⊆ Pk δ l ∧ e A ∈ D') :
    IsNormalMeasure D δ l := by
  have hω' : omega ∈ e δ := by rw [← e.map_omega]; exact e.mem_iff.2 hω
  have hPk : ∀ s, s ∈ Pk (e δ) (e l) → ∀ w, s = e w → w ∈ Pk δ l := fun s hs w hw => (e.mem_Pk_iff hl hδ).1 (hw ▸ hs)
  have hsub : ∀ A, A ⊆ Pk δ l → e A ⊆ Pk (e δ) (e l) := fun A hA u hu => by
    obtain ⟨w, hw, rfl⟩ := e.mem_map.1 hu
    exact (e.mem_Pk_iff hl hδ).2 (hA w hw)
  -- a set of the trace is found from a property that holds almost everywhere
  have key : ∀ (A : W) (Q : U → Prop), A ⊆ Pk δ l → (DP fun c : Fin 1 → U => Q (c 0)) → AEs D' (e δ) (e l) Q →
      (∀ s, s ∈ Pk δ l → Q (e s) → s ∈ A) → A ∈ D := fun A Q hA hQ h h' => by
    have hQ' : ∀ {n : ℕ} {f : (Fin n → U) → U}, DT f → DP fun c => Q (f c) := fun hf => DP.comp₁ hQ hf
    have h1 : AEs D' (e δ) (e l) fun s => s ∈ e (Pk δ l) := by
      refine hD'.mono _ _ hP (fun s hs => (mem_sep).2 ⟨hsub _ (fun _ h => h) s hs, hs⟩) fun s hs => ((mem_sep).1 hs).1
    refine (hD A).2 ⟨hA, hD'.mono _ _ (hD'.ae_and hω' (by prove_def) (by prove_def) h1 h) (fun s hs => ?_) (hsub A hA)⟩
    obtain ⟨-, h2, h3⟩ := (mem_sep (by prove_def)).1 hs
    obtain ⟨w, hw, rfl⟩ := e.mem_map.1 h2
    exact e.mem_iff.2 (h' w hw h3)
  have hae : ∀ A, A ∈ D → AEs D' (e δ) (e l) fun s => s ∈ e A := fun A hA =>
    hD'.mono _ _ ((hD A).1 hA).2 (fun s hs => (mem_sep).2 ⟨hsub A ((hD A).1 hA).1 s hs, hs⟩) fun s hs => ((mem_sep).1 hs).1
  refine ⟨fun A hA => ((hD A).1 hA).1, fun h => ?_, fun A B hA hAB hB => ?_, fun A hA => ?_, fun α f hα hf => ?_,
    fun x hx => ?_, fun f hf h => ?_⟩
  · exact hD'.empty_notMem (by simpa using ((hD ∅).1 h).2)
  · exact key B (fun s => s ∈ e A) hB (by prove_def) (hae A hA) fun s _ hs => hAB s (e.mem_iff.1 hs)
  · rcases hD'.ultra (e A) (hsub A hA) with h | h
    · exact .inl ((hD A).2 ⟨hA, h⟩)
    · exact .inr (key _ (fun s => s ∈ Pk (e δ) (e l) \ e A) (fun s hs => (mem_sdiff.1 hs).1) (by prove_def)
        (hD'.mono _ _ h (fun s hs => (mem_sep).2 ⟨(mem_sdiff.1 hs).1, hs⟩) fun s hs => ((mem_sep).1 hs).1)
        fun s hs hs' => mem_sdiff.2 ⟨hs, fun h2 => (mem_sdiff.1 hs').2 (e.mem_iff.2 h2)⟩)
  · refine key _ (fun s => ∀ ξ, ξ ∈ e α → s ∈ app (e f) ξ) (fun s hs => ((mem_sep).1 hs).1) (by prove_def)
      (hD'.ae_ball ⟨e α, e.mem_iff.2 hα, .refl _⟩ (R := fun ξ s => s ∈ app (e f) ξ) (by prove_def) fun ξ hξ => ?_)
      fun s hs hs' => (mem_sep).2 ⟨hs, fun ξ hξ => ?_⟩
    · obtain ⟨η, hη, rfl⟩ := e.mem_map.1 hξ
      rw [← e.map_app]; exact hae _ (hf.app_mem hη)
    · have := hs' _ (e.mem_iff.2 hξ)
      rwa [← e.map_app, e.mem_iff] at this
  · exact key _ (fun s => e x ∈ s) (fun s hs => ((mem_sep).1 hs).1) (by prove_def) (hD'.ae_fine (e.mem_iff.2 hx))
      fun s hs hs' => (mem_sep).2 ⟨hs, e.mem_iff.1 hs'⟩
  · obtain ⟨ξ, -, h1⟩ := hD'.ae_eq_of_mem hω' (F := app (e f)) (by prove_def)
      (hD'.ae_mono (by prove_def) (by prove_def) (hae _ h) fun s _ hs => by
        obtain ⟨w, hw, rfl⟩ := e.mem_map.1 hs
        rw [← e.map_app]; exact e.mem_iff.2 ((mem_sep).1 hw).2)
    obtain ⟨s, -, h2, h3⟩ := hD'.ae_exists (by prove_def) (hD'.ae_and hω' (by prove_def) (by prove_def) h1 (hae _ h))
    obtain ⟨w, hw, rfl⟩ := e.mem_map.1 h3
    refine ⟨app f w, key _ (fun s => app (e f) s = ξ) (fun s hs => ((mem_sep).1 hs).1) (by prove_def) h1 fun s hs hs' =>
      (mem_sep).2 ⟨hs, ?_⟩⟩
    rw [← h2, ← e.map_app, ← e.map_app, e.eq_iff] at hs'
    exact hs'

end EndEmb

end SetModel
