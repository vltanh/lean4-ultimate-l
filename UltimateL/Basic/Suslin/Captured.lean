module

public import UltimateL.Basic.Suslin.TraceList
public import UltimateL.Basic.Suslin.TypeSemiscale

/-!
# Sets of reals whose traces are in the list of the traces of types

Let `T` be a tree on `ω × κ`, `κ` a regular uncountable cardinal. A set of reals `E` is captured (`Captured T κ E`) if for all reals `x` in a cone the trace `trE E x` is a member of the list
`trL T κ x`.

* `captured_of_wLe`: a set of reals that is Wadge reducible to a type of `T` is captured.
* `captured_of_not_isSuslin`: under AD and dependent choice for reals, if the complement of `proj T κ` is not Suslin, every set of reals is captured.
* `AD.exists_isTSq_of_not_captured`: under the same axioms, if some set `E` of reals is not captured, there is a semiscale on the complement of `proj T κ` whose norms are given by types with a
  Wadge rank below the rank of `E`.

## References

* T. M. Wilson, *Contributions to descriptive inner model theory*, PhD thesis, University of California, Berkeley, 2012, Chapter 3.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {T κ E C : V}

/-- On a cone of reals `x`, the trace of `E` on `x` is in the list `trL T κ x`. -/
def Captured (T κ E : V) : Prop := Cn Dg fun x => ∃ β, β ∈ dom (trL T κ x) ∧ app (trL T κ x) β = trE E x

@[defn] protected theorem DP.captured {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => Captured (f c) (g c) (h c) := by
  unfold SetModel.Captured; prove_def

/-- **A set that is Wadge reducible to a type is captured.** -/
theorem captured_of_wLe (hκ : IsReg κ) (hω : omega ∈ κ) (hT : IsTreeOn T κ) (hC : IsType T κ C) (hE : WLe E C) : Captured T κ E := by
  obtain ⟨c, hc, -, rfl⟩ := hE.exists_rd
  refine ⟨c, hc, fun x hx ⟨k, hk, hcx⟩ => ?_⟩
  have hm : ∀ m, m ∈ (omega : V) → cf (odd c) (tvD x m) ∈ Rl V := fun m hm => ((Dg.odd ⟨k, hk, hcx⟩).cf ⟨m, hm, rfl⟩).mem hx
  obtain ⟨z, hz, h1⟩ := exists_row (f := lam omega fun m => cf (odd c) (tvD x m)) ((isFn_lam _).isFunc fun m h => by rw [app_lam h]; exact hm m h)
  obtain ⟨γ, hγ, s, hs, h2⟩ := hC.exists_trT hκ hω hT hz
  obtain ⟨β, hβ, h3⟩ := exists_app_trL_eq (T := T) (x := x) hκ hω hγ hs hk
  refine ⟨β, hβ, h3.trans (trE_eq_iff.2 fun m hm => ?_)⟩
  have h4 := h2 m hm
  rw [h1 m hm, app_lam hm] at h4
  rw [mem_rd, mem_rd, ← hcx, h4]

/-- **Every set of reals is captured** if the complement of the projection is not Suslin. -/
theorem captured_of_not_isSuslin (h : AD V) (hd : DCon (Rl V)) (hκ : IsReg κ) (hω : omega ∈ κ) (hT : IsTreeOn T κ)
    (hs : ¬ IsSuslin (Rl V \ proj T κ)) (hE : E ⊆ Rl V) : Captured T κ E :=
  let ⟨_, hC, hEC⟩ := h.exists_wLe_isType hd hκ.1.1 hT hs hE
  captured_of_wLe hκ hω hT hC hEC

/-- **A set of reals that is not captured gives a semiscale** on the complement of the projection, whose norms come from types of a smaller Wadge rank. -/
theorem AD.exists_isTSq_of_not_captured (h : AD V) (hd : DCon (Rl V)) (hκ : IsReg κ) (hω : omega ∈ κ) (hT : IsTreeOn T κ) (hE : E ⊆ Rl V) (hn : ¬ Captured T κ E) :
    ∃ F, IsTSq T κ F ∧ IsSemiscale (lam omega fun i => phT T κ (app F i)) (Rl V \ proj T κ) ∧ ∀ i, i ∈ (omega : V) → wr (app F i) ∈ wr E := by
  obtain ⟨F, hF, h1⟩ := h.exists_isTSq_of_not_wLe hd hκ.1.1 hT hE fun C hC hEC => hn (captured_of_wLe hκ hω hT hC hEC)
  exact ⟨F, hF, (isTSq_iff hκ.1.1 hT hd hF.1).1 hF, fun i hi => ((h.isWadgeWo hd).wr_mem_iff (let ⟨_, _, h2⟩ := hF.1 i hi; h2.1) hE).2 (h1 i hi).2⟩

end SetModel
