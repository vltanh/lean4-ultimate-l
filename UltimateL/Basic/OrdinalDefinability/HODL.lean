module

public import UltimateL.Basic.Forcing.GenericExtension
public import UltimateL.Basic.SetTheory.ConstructibleChoice

/-!
# `HOD` of `L(X)`

`IsODL X z` says that `z` is defined in some `(V_α ∩ L(X), ∈)` from finitely many ordinals, and `IsHODL X` is the class of the sets that are hereditarily so. These are the
notions "ordinal definable" and "hereditarily ordinal definable" in the sense of the model `L(X)`.

* `isODL_iff`, `isHODL_iff`: for `z` in `L(X)`, `IsODL X z` holds if and only if `IsOD ∅ z` holds in `L(X)`, and `IsHODL X z` if and only if `HD ∅ z` holds in `L(X)`.
* `hodlEquiv X`: the class `IsHODL X` is isomorphic to the model `HM ∅` of `L(X)`. So **`IsHODL X` is a model of ZFC** (`isZFC_isHODL`), for every set `X` in a model of ZF. For
  `X = ⟨A, ℝ⟩` this is the model `HOD^{L(A, ℝ)}`.
* `HD.sep`: if `E` is ordinal definable, then `E ∩ HOD` is in `HOD`. `isOD_iff_HD`: a real is ordinal definable if and only if it is in `HOD`. `IsODL.sep` and
  `isODL_iff_isHODL` are the same statements for `L(X)`.

## References

* J. Myhill, D. Scott, *Ordinal definability*, Axiomatic Set Theory I (1971), 271-278.
* T. Jech, *Set Theory*, third millennium edition, Chapter 13.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-! ### Intersections with `HOD`, and reals -/

section HOD

variable {P E x : V}

/-- **The intersection of an ordinal definable set with `HOD` is in `HOD`.** -/
protected theorem HD.sep (hE : IsOD P E) : HD P (sep E (HD P)) :=
  .of_subset (IsOD.sep (Φ := fun _ c x => HD (c 0) x) (by prove_up) (c := ![P]) (fun i => by fin_cases i; exact .self P) hE) fun _ hu => ((mem_sep).1 hu).2

/-- An ordinal definable set of hereditarily finite sets is in `HOD`. -/
theorem HD.of_subset_Vs_omega (hx : x ⊆ Vs omega) (h : IsOD P x) : HD P x := .of_subset h fun u hu => .of_mem_Vs_omega (hx u hu)

/-- **A real is ordinal definable if and only if it is in `HOD`.** -/
theorem isOD_iff_HD (hx : x ∈ Rl V) : IsOD P x ↔ HD P x := ⟨.of_subset_Vs_omega fun w hw => by
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_Rl.1 hx).1 w hw)
  exact opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega ha) (ord_mem_Vs isLim_omega hb), HD.isOD⟩

end HOD

/-! ### The link between the two notions -/

section Link

variable {X : V}

/-- `V_α` in the sense of `L(X)`. -/
theorem InL.map_Vs (X : V) {α : classSub (InL X)} (hα : IsOrd α) : (InL.emb X (Vs α)) = sep (Vs (α : V)) (InL X) :=
  (InL.emb X).eq_of fun u => by
    rw [mem_sep]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨u, h2⟩, ((InL.emb X).mem_Vs_iff hα).1 h1, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨((InL.emb X).mem_Vs_iff hα).2 hw, w.2⟩

theorem IsODL.inL {z : V} (h : IsODL X z) : InL X z := let ⟨_, _, h, _⟩ := h; ((mem_sep).1 h).2

theorem IsHODL.isODL {x : V} (h : IsHODL X x) : IsODL X x := h x (subset_tc _ _ (by simp))

/-- **`IsODL X` is ordinal definability in the sense of `L(X)`.** -/
theorem isODL_iff (z : classSub (InL X)) : IsODL X (z : V) ↔ IsOD ∅ z := by
  have he : ∀ {x y : classSub (InL X)}, (x : V) ∈ (y : V) ↔ x ∈ y := (InL.emb X).mem_iff
  constructor
  · rintro ⟨α, hα, hz, c, hc, s, hs, h⟩
    obtain ⟨α, rfl⟩ := InL.exists_ord X hα
    have hα' : IsOrd α := (InL.emb X).isOrd_iff.1 hα
    rw [← (InL.emb X).map_Vs_omega] at hc
    rw [← (InL.emb X).map_FinSeq] at hs
    obtain ⟨c, hc', rfl⟩ := (InL.emb X).mem_map.1 hc
    obtain ⟨s, hs', rfl⟩ := (InL.emb X).mem_map.1 hs
    rw [InL.emb_apply, ← InL.map_Vs X hα'] at hz h
    refine IsOD.of_UP (Φ := fun _ d y => y ∈ Vs (d 0) ∧ snoc (d 1) y ∈ Sat (Vs (d 0)) (d 2)) (by prove_up) (c := ![α, s, c]) (fun i => ?_) fun y => ?_
    · fin_cases i
      · exact .ord hα'
      · exact .of_mem_FinSeq (fun x hx => .ord (hα'.mem hx)) hs'
      · exact .of_mem_Vs_omega hc'
    · have h1 : ∀ y, y ∈ Vs α → (y = z ↔ snoc s y ∈ Sat (Vs α) c) := fun y hy => by
        rw [← (InL.emb X).mem_iff (x := snoc s y), (InL.emb X).map_snoc, (InL.emb X).map_Sat, ← (InL.emb X).eq_iff]
        exact h _ ((InL.emb X).mem_iff.2 hy)
      exact ⟨fun hy => (h1 y hy.1).2 hy.2, fun hy => hy ▸ ⟨he.1 hz, (h1 z (he.1 hz)).1 rfl⟩⟩
  · rintro ⟨α, β, n, hα, hβ, hn, h0, hz, hβα, h⟩
    have h1 : ∀ {γ : classSub (InL X)}, IsOrd γ → γ ∈ Vs α → γ ∈ α := fun hγ h2 => by rwa [mem_Vs hα, rk_ord hγ] at h2
    refine ⟨α, (InL.emb X).isOrd_iff.2 hα, ?_, (hfe n : classSub (InL X)), ?_, (snoc (snoc ∅ ∅) β : classSub (InL X)), ?_, ?_⟩
    · rw [← InL.map_Vs X hα]; exact he.2 hz
    · have h2 := (InL.emb X).mem_iff.2 (hfe_mem hn)
      rwa [(InL.emb X).map_Vs_omega] at h2
    · have h2 : snoc (snoc ∅ ∅) β ∈ FinSeq α := sq_mem_FinSeq (c := ![∅, β]) fun i => by fin_cases i <;> [exact h1 isOrd_empty h0; exact h1 hβ hβα]
      have h3 := (InL.emb X).mem_iff.2 h2
      rwa [(InL.emb X).map_FinSeq] at h3
    · rw [← InL.map_Vs X hα]
      refine (InL.emb X).forall_mem.2 fun y hy => ?_
      have h2 : y = z ↔ snoc (snoc (snoc ∅ ∅) β) y ∈ Sat (Vs α) (hfe n) := h y hy
      rwa [← (InL.emb X).eq_iff, ← (InL.emb X).mem_iff, (InL.emb X).map_Sat, (InL.emb X).map_snoc _ y] at h2

/-- **`IsHODL X` is hereditary ordinal definability in the sense of `L(X)`.** -/
theorem isHODL_iff (z : classSub (InL X)) : IsHODL X (z : V) ↔ HD ∅ z := by
  have h1 : InL.emb X (tc (upair z z)) = tc (upair (z : V) z) := by rw [EndEmb.map_tc, EndEmb.map_upair]; rfl
  unfold IsHODL HD
  rw [← h1, (InL.emb X).forall_mem]
  exact forall₂_congr fun u _ => isODL_iff u

theorem IsHODL.inL {x : V} (h : IsHODL X x) : InL X x := h.isODL.inL

theorem IsHODL.mem {x y : V} (h : IsHODL X x) (hy : y ∈ x) : IsHODL X y :=
  (isHODL_iff ⟨y, h.inL.mem hy⟩).2 (((isHODL_iff ⟨x, h.inL⟩).1 h).mem (SetModel.coe_mem_coe.1 hy))

theorem IsHODL.ord (X : V) {α : V} (hα : IsOrd α) : IsHODL X α := (isHODL_iff ⟨α, InL.ord X hα⟩).2 (.ord ((InL.emb X).isOrd_iff.1 hα))

/-- The isomorphism between the model `HOD` of `L(X)` and the class `IsHODL X`. -/
noncomputable def hodlEquiv (X : V) : HM (∅ : classSub (InL X)) ≃[L] classSub (IsHODL X) :=
  equivOfMem
    { toFun := fun x => ⟨x, (isHODL_iff _).2 x.2⟩
      invFun := fun x => ⟨⟨x, x.2.inL⟩, (isHODL_iff _).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    fun x y => by rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]; rfl

@[simp] theorem coe_hodlEquiv (X : V) (x : HM (∅ : classSub (InL X))) : (hodlEquiv X x : V) = ((x : classSub (InL X)) : V) := rfl

/-- **The hereditarily ordinal definable sets of `L(X)` are a model of ZFC.** -/
instance isZFC_isHODL (X : V) : IsZFC (classSub (IsHODL X)) := .of_equiv (hodlEquiv X)

/-- The intersection of an ordinal definable set of `L(X)` with `HOD^{L(X)}` is in `HOD^{L(X)}`. -/
protected theorem IsODL.sep {E : V} (hE : IsODL X E) : IsHODL X (sep E (IsHODL X)) := by
  have h1 := (isHODL_iff _).2 (HD.sep ((isODL_iff ⟨E, hE.inL⟩).1 hE))
  have h2 : InL.emb X (sep ⟨E, hE.inL⟩ (HD ∅)) = sep E (IsHODL X) := (InL.emb X).map_sep fun w _ => isHODL_iff w
  exact h2 ▸ h1

/-- A real is ordinal definable in `L(X)` if and only if it is in `HOD^{L(X)}`. -/
theorem isODL_iff_isHODL {x : V} (hx : x ∈ Rl V) : IsODL X x ↔ IsHODL X x := by
  refine ⟨fun h => ?_, IsHODL.isODL⟩
  have h1 : (⟨x, h.inL⟩ : classSub (InL X)) ∈ Rl (classSub (InL X)) := (InL.emb X).mem_Rl_iff.1 hx
  exact (isHODL_iff ⟨x, h.inL⟩).2 ((isOD_iff_HD h1).1 ((isODL_iff _).1 h))

end Link

end SetModel
