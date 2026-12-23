module

public import UltimateL.Basic.SetTheory.EndEmbedding

/-!
# `Σ₁` and `Π₂` formulas in transitive classes

`Σ₁` formulas are preserved by end embeddings (`EndEmb.realize_sigma1`). A `Π₂` formula is equivalent, in all structures, to
the universal closure of a `Σ₁` formula in some of its variables (`IsPi2.exists_sigma1`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

/-- `Σ₁` formulas are preserved by end embeddings. -/
theorem EndEmb.realize_sigma1 {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] (e : EndEmb W U) {n : ℕ}
    {φ : L.BoundedFormula Empty n} (hφ : IsSigma1 φ) :
    ∀ c : Fin n → W, φ.Realize Empty.elim c → φ.Realize Empty.elim fun i => e (c i) := by
  induction hφ with
  | delta0 h => exact fun c => (e.realize_delta0 h c).2
  | ex _ ih =>
    intro c h
    rw [BoundedFormula.realize_ex] at h ⊢
    obtain ⟨w, hw⟩ := h
    refine ⟨e w, ?_⟩
    have := ih _ hw
    convert this using 1
    ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- A `Π₂` formula says that a `Σ₁` formula holds for all values of some of its variables. -/
theorem IsPi2.exists_sigma1 {n : ℕ} {φ : L.BoundedFormula Empty n} (hφ : IsPi2 φ) :
    ∃ (m : ℕ) (ι : Fin n → Fin m) (ψ : L.BoundedFormula Empty m), IsSigma1 ψ ∧
      ∀ (M : Type u) [L.Structure M] (v : Fin n → M), φ.Realize Empty.elim v ↔
        ∀ w : Fin m → M, (∀ i, w (ι i) = v i) → ψ.Realize Empty.elim w := by
  induction hφ with
  | @sigma1 n φ h =>
    refine ⟨n, id, φ, h, fun M _ v => ⟨fun h w hw => ?_, fun h => h v fun _ => rfl⟩⟩
    rwa [show w = v from funext hw]
  | @all n φ _ ih =>
    obtain ⟨m, ι, ψ, hψ, h⟩ := ih
    refine ⟨m, fun i => ι i.castSucc, ψ, hψ, fun M _ v => ?_⟩
    rw [BoundedFormula.realize_all]
    constructor
    · intro h1 w hw
      refine (h M _).1 (h1 (w (ι (Fin.last n)))) w fun i => ?_
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simpa using hw i
    · intro h1 x
      refine (h M _).2 fun w hw => h1 w fun i => ?_
      simpa using hw i.castSucc

end SetModel
