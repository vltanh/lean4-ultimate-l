module

public import UltimateL.Basic.Determinacy.DependentChoice
public import UltimateL.Basic.Reflection.ConeUltrapower

/-!
# The ultrapower of a tree by the cone measure in models with the same reals

Let `Q` be an initial segment of a model `W` of ZF, AD and DC, with end embedding `e : Q → W`. Suppose that both models have the same reals, and that each function of `W` from the reals to `e(κ)` that
is constant on degrees belongs to `Q`. Then the ultrapower `ulT κ T` of a tree by the cone measure is the same in `Q` and in `W` (`EndEmb.map_ulT`).

The relation `Dg` and the quantifier over cones are absolute, since a cone is given by a real (`EndEmb.cn_iff`). The order `CLt` on `Fnd κ` is well-founded in `W`, and hence in `Q`. So `Q` has a rank
function `c` for this order (`IsUltRk κ c`), and `e(c)` is the rank function of `W`.

## References

* A. S. Kechris, *AD and projective ordinals*, Section 5.
* J. R. Steel, *The derived model theorem*, Section 7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {Q : Type u} {W : Type v} [L.Structure Q] [L.Structure W] [IsZF Q] [IsZF W]

namespace EndEmb

/-- The quantifier over the cones of reals is absolute between models with the same reals. -/
theorem cn_iff (e : EndEmb Q W) (hR : e (Rl Q) = Rl W) {P : Q → Prop} {P' : W → Prop} (h : ∀ z, z ∈ Rl Q → (P' (e z) ↔ P z)) : Cn Dg P' ↔ Cn Dg P := by
  unfold Cn
  rw [← hR, e.exists_mem]
  refine exists_congr fun r => and_congr_right fun hr => ?_
  rw [e.forall_mem]
  exact forall₂_congr fun z hz => by rw [e.dg_iff, h z hz]

theorem map_evS (e : EndEmb Q W) (H x : Q) : e (evS H x) = evS (e H) (e x) := by
  unfold evS
  rw [e.map_lam (F' := fun i => app (app (e H) i) (e x)) fun w _ => by simp, e.map_dom]

theorem reps_iff (e : EndEmb Q W) {c H v : Q} : Reps (e c) (e H) (e v) ↔ Reps c H v := by
  unfold Reps
  rw [← e.map_dom, ← e.map_dom, e.eq_iff, e.forall_mem]
  exact and_congr_right fun _ => forall₂_congr fun i _ => by rw [← e.map_app, ← e.map_app, ← e.map_app, e.eq_iff]

section Fnd

variable (e : EndEmb Q W) (hR : e (Rl Q) = Rl W) {κ : Q}

include hR

theorem cLt_iff {f g : Q} : CLt (e f) (e g) ↔ CLt f g := e.cn_iff hR fun z _ => by rw [← e.map_app, ← e.map_app, e.mem_iff]

theorem mem_Fnd_iff {f : Q} : e f ∈ Fnd (e κ) ↔ f ∈ Fnd κ := by
  rw [mem_Fnd, mem_Fnd, ← hR, e.isFunc_iff, e.forall_mem]
  refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
  rw [e.forall_mem]
  exact forall₂_congr fun y _ => by rw [e.dg_iff, e.dg_iff, ← e.map_app, ← e.map_app, e.eq_iff]

variable (hF : ∀ f, f ∈ Fnd (e κ) → ∃ g, e g = f)

include hF

theorem map_Fnd : e (Fnd κ) = Fnd (e κ) := e.eq_of fun u => by
  constructor
  · intro hu
    obtain ⟨g, rfl⟩ := hF u hu
    exact ⟨g, (e.mem_Fnd_iff hR).1 hu, rfl⟩
  · rintro ⟨g, hg, rfl⟩; exact (e.mem_Fnd_iff hR).2 hg

theorem isUltRk_iff {c : Q} : IsUltRk (e κ) (e c) ↔ IsUltRk κ c := by
  have h1 : ∀ g, e (repl (sep (Fnd κ) fun f => CLt f g) fun f => app c f) = repl (sep (Fnd (e κ)) fun f => CLt f (e g)) fun f => app (e c) f := fun g => by
    rw [e.map_repl (F' := fun f => app (e c) f) fun f _ => e.map_app c f, e.map_sep (P' := fun f => CLt f (e g)) fun f _ => e.cLt_iff hR, e.map_Fnd hR hF]
  have h2 : (∀ g, g ∈ Fnd (e κ) → app (e c) g = repl (sep (Fnd (e κ)) fun f => CLt f g) fun f => app (e c) f) ↔
      ∀ g, g ∈ Fnd κ → app c g = repl (sep (Fnd κ) fun f => CLt f g) fun f => app c f := by
    rw [← e.map_Fnd hR hF, e.forall_mem]
    exact forall₂_congr fun g _ => by rw [e.map_Fnd hR hF, ← h1 g, ← e.map_app, e.eq_iff]
  exact and_congr (by rw [← e.map_Fnd hR hF, e.isFn_iff]) h2

/-- The smaller model has a rank function for the functions modulo the cones. -/
theorem exists_isUltRk (hAD : AD W) (hDC : DCon (Fnd (e κ))) : ∃ c, IsUltRk κ c := by
  obtain ⟨c, hc⟩ := exists_collapse (S := Fnd κ) (R := fun f g => CLt f g) (by prove_def) fun B hB h0 => by
    obtain ⟨g₀, h0⟩ := h0
    obtain ⟨g, hg, h1⟩ := cone_wf hAD hDC (B := e B) (by rw [← e.map_Fnd hR hF]; exact e.subset_iff.2 hB) ⟨_, e.mem_iff.2 h0⟩
    obtain ⟨g, hg', rfl⟩ := e.mem_map.1 hg
    exact ⟨g, hg', fun f hf h2 => h1 _ (e.mem_iff.2 hf) ((e.cLt_iff hR).2 h2)⟩
  refine ⟨lam (Fnd κ) fun g => app c g, isFn_lam _, fun g hg => SetModel.ext fun z => ?_⟩
  rw [app_lam hg, hc g hg, mem_repl]
  refine exists_congr fun f => ?_
  rw [mem_sep, and_assoc]
  exact and_congr_right fun hf => and_congr_right fun _ => by rw [app_lam hf]

end Fnd

/-- **The ultrapower of a tree by the cone measure** is the same in two models with the same reals and the same functions from the degrees to the ordinal of the tree. -/
theorem map_ulT (e : EndEmb Q W) (hR : e (Rl Q) = Rl W) (hAD : AD W) (hDC : DC W) {κ : Q} (hκ : IsOrd κ) (hF : ∀ f, f ∈ Fnd (e κ) → ∃ g, e g = f) :
    e (ulO κ) = ulO (e κ) ∧ ∀ T, e (ulT κ T) = ulT (e κ) (e T) := by
  obtain ⟨c, hc⟩ := e.exists_isUltRk hR hF hAD (hDC _)
  have hc' := (e.isUltRk_iff hR hF).2 hc
  have hu : ∀ {c'}, IsUltRk (e κ) c' → c' = e c := fun h => h.unique hAD (hDC _) hc'
  have hu₀ : ∀ {c'}, IsUltRk κ c' → c' = c := fun h => e.eq_iff.1 (hu ((e.isUltRk_iff hR hF).2 h))
  have hP : ∀ γ : Q, (∃ c', IsUltRk (e κ) c' ∧ ∀ g, g ∈ Fnd (e κ) → app c' g ∈ e γ) ↔ ∃ c', IsUltRk κ c' ∧ ∀ g, g ∈ Fnd κ → app c' g ∈ γ := fun γ => by
    have h1 : (∀ g, g ∈ Fnd (e κ) → app (e c) g ∈ e γ) ↔ ∀ g, g ∈ Fnd κ → app c g ∈ γ := by
      rw [← e.map_Fnd hR hF, e.forall_mem]
      exact forall₂_congr fun g _ => by rw [← e.map_app, e.mem_iff]
    constructor
    · rintro ⟨c', h2, h3⟩
      obtain rfl := hu h2
      exact ⟨c, hc, h1.1 h3⟩
    · rintro ⟨c', h2, h3⟩
      obtain rfl := hu₀ h2
      exact ⟨e c', hc', h1.2 h3⟩
  have hO : e (ulO κ) = ulO (e κ) := by
    obtain ⟨h1, h2, h3⟩ := lst_spec (P := fun γ => ∃ c', IsUltRk κ c' ∧ ∀ g, g ∈ Fnd κ → app c' g ∈ γ) (isOrd_ulO κ) (ulO_spec ⟨c, hc⟩ hκ) (by prove_def)
    refine lst_eq_iff.2 (.inl ⟨e.isOrd_iff.2 h1, (hP _).2 h2, fun γ hγ => ?_⟩)
    obtain ⟨γ, hγ', rfl⟩ := e.mem_map.1 hγ
    exact fun h4 => h3 γ hγ' ((hP γ).1 h4)
  refine ⟨hO, fun T => ?_⟩
  unfold ulT
  rw [← hO, ← e.map_omega, ← e.map_FinSeq, ← e.map_FinSeq, ← e.map_prod]
  refine e.map_sep fun z hz => ?_
  obtain ⟨s, v, -, -, rfl⟩ := mem_prod.1 hz
  simp only [e.map_opair, pfst_opair, psnd_opair]
  have h1 : ∀ H, Cn Dg (fun x => opair (e s) (evS (e H) x) ∈ e T) ↔ Cn Dg fun x => opair s (evS H x) ∈ T := fun H =>
    e.cn_iff hR fun x _ => by rw [← e.map_evS, ← e.map_opair, e.mem_iff]
  refine and_congr (by rw [← e.map_dom, ← e.map_dom, e.eq_iff]) ⟨?_, ?_⟩
  · rintro ⟨c', H, h2, h3, h4, h5⟩
    obtain rfl := hu h2
    rw [← e.map_Fnd hR hF, ← e.map_FinSeq] at h3
    obtain ⟨H, h6, rfl⟩ := e.mem_map.1 h3
    exact ⟨c, H, hc, h6, e.reps_iff.1 h4, (h1 H).1 h5⟩
  · rintro ⟨c', H, h2, h3, h4, h5⟩
    obtain rfl := hu₀ h2
    exact ⟨e c', e H, hc', by rw [← e.map_Fnd hR hF, ← e.map_FinSeq]; exact e.mem_iff.2 h3, e.reps_iff.2 h4, (h1 H).2 h5⟩

end EndEmb

end SetModel
