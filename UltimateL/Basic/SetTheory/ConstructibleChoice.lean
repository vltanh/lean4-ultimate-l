module

public import UltimateL.Basic.OrdinalDefinability.HOD

/-!
# Choice in `L(X)` for a relation on an ordinal

Let `X` be a set that is hereditarily ordinal definable from itself in `L(X)`. Then every element of `L(X)` is, because the sets that are hereditarily
ordinal definable from `X` form a transitive model of ZF that contains `X` and the ordinals, and `L(X)` is the least such model. So `L(X)` is a model of
ZFC, and `pick X`, in the sense of `L(X)`, picks an element of each nonempty definable subclass of `L(X)`.

This applies to a relation on an ordinal, and to `X = ⟨Y, H⟩` where `Y` is a relation on an ordinal and `H` is a sequence of relations on an ordinal
(`IsRelPair`, `isZFC_inL`).

## References

* T. Jech, *Set Theory*, third millennium edition, Chapter 13, Theorem 13.26, and Chapter 14.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### `L(X)` from inside -/

section Inner

variable [IsZF V] {X x : V}

/-- The inclusion of `L(X)`, as an end embedding. -/
def InL.emb (X : V) : EndEmb (classSub (InL X)) V := classEmb fun _ _ h hy => h.mem hy

@[simp] theorem InL.emb_apply (X : V) (x : classSub (InL X)) : InL.emb X x = x := rfl

/-- **`L(X)` contains the ordinals.** -/
theorem InL.ord (X : V) {α : V} (hα : IsOrd α) : InL X α := by
  refine IsOrd.induction (P := fun α => InL X α) (fun α hα ih => ?_) hα
  obtain ⟨β, hβ, h⟩ := InL.exists_bound (X := X) α
  obtain ⟨b, hb⟩ := InL.exists_sep (P := fun x => IsOrd x) (by prove_def) ⟨Lv X β, inL_Lv hβ⟩
  have hb' : ∀ x : V, x ∈ (b : V) ↔ x ∈ Lv X β ∧ IsOrd x := fun x => by
    constructor
    · intro hx
      obtain ⟨h1, h2⟩ := (hb ⟨x, b.2.mem hx⟩).1 (SetModel.coe_mem_coe.1 hx)
      exact ⟨SetModel.coe_mem_coe.2 h1, (InL.emb X).isOrd_iff.2 h2⟩
    · rintro ⟨h1, h2⟩
      exact SetModel.coe_mem_coe.2 ((hb ⟨x, β, hβ, h1⟩).2 ⟨SetModel.coe_mem_coe.1 h1, (InL.emb X).isOrd_iff.1 h2⟩)
  have hbo : IsOrd (b : V) := ⟨fun x hx y hy => by
    obtain ⟨h1, h2⟩ := (hb' x).1 hx
    exact (hb' y).2 ⟨isTrans_Lv X β x h1 y hy, h2.mem hy⟩, fun x hx => ((hb' x).1 hx).2.1⟩
  have hsub : ∀ γ, γ ∈ α → γ ∈ (b : V) := fun γ hγ => (hb' γ).2 ⟨h γ hγ (ih γ hγ), hα.mem hγ⟩
  rcases hα.trichotomy hbo with h1 | h1 | h1
  · exact b.2.mem h1
  · exact h1 ▸ b.2
  · exact (mem_irrefl _ (hsub _ h1)).elim

theorem InL.exists_ord (X : V) {α : V} (hα : IsOrd α) : ∃ β, InL.emb X β = α := ⟨⟨α, InL.ord X hα⟩, rfl⟩

/-- `X` as an element of `L(X)`. -/
def InL.base (X : V) : classSub (InL X) := ⟨X, inL_self X⟩

@[simp] theorem InL.coe_base (X : V) : (InL.base X : V) = X := rfl

/-- **`V = L(X)` holds in `L(X)`.** -/
theorem InL.forall_base (X : V) (x : classSub (InL X)) : InL (InL.base X) x :=
  ((InL.emb X).inL_iff fun _ hα => InL.exists_ord X hα).1 x.2

/-- **Minimality of `L(X)`.** If `X` is in `L(Y)`, then `L(X) ⊆ L(Y)`. -/
theorem InL.trans {Y : V} (hX : InL Y X) (hx : InL X x) : InL Y x := by
  obtain ⟨z, rfl⟩ := (InL.emb Y).exists_of_inL (fun _ hα => InL.exists_ord Y hα) (X := ⟨X, hX⟩) hx
  exact z.2

/-- A transitive model of ZF that contains `X` and the ordinals contains `L(X)`. -/
theorem InL.exists_of_emb {M : Type*} [L.Structure M] [IsZF M] (e : EndEmb M V) (he : ∀ α : V, IsOrd α → ∃ β, e β = α) (hX : ∃ y, e y = X) (hx : InL X x) :
    ∃ y, e y = x := by
  obtain ⟨y, rfl⟩ := hX
  obtain ⟨z, hz⟩ := e.exists_of_inL he hx
  exact ⟨z, hz.symm⟩

end Inner

/-! ### Every set is hereditarily ordinal definable -/

section Choice

variable [IsZF V] {P X : V}

/-- If `V = L(X)` and `X` is hereditarily ordinal definable from `P`, then every set is. -/
theorem HD.of_forall_inL (h : ∀ u : V, InL X u) (hX : HD P X) (u : V) : HD P u := by
  obtain ⟨z, rfl⟩ := (HM.emb P).exists_of_inL (fun _ hα => HM.exists_ord P hα) (X := ⟨X, hX⟩) (h u)
  exact z.2

/-- If every set is hereditarily ordinal definable from `P`, then the axiom of choice holds. -/
theorem isZFC_of_forall_HD (h : ∀ u : V, HD P u) : IsZFC V := by
  have h1 : classSub (HD P) = ⊤ := SetLike.ext fun x => iff_of_true (h x) (Substructure.mem_top x)
  have h2 : (⊤ : L.Substructure V) ⊨ ZFC := h1 ▸ (models_ZFC : (classSub (HD P)) ⊨ ZFC)
  have h3 : V ⊨ ZFC := (Substructure.topEquiv.toElementaryEmbedding.theory_model_iff ZFC).1 h2
  infer_instance

/-- If `X` is hereditarily ordinal definable from itself in `L(X)`, then `L(X)` is a model of ZFC. -/
theorem isZFC_inL_of_HD (h : HD (InL.base X) (InL.base X)) : IsZFC (classSub (InL X)) := isZFC_of_forall_HD (HD.of_forall_inL (InL.forall_base X) h)

/-- `X = ⟨Y, H⟩` for a relation `Y` on an ordinal and a sequence `H` of relations on an ordinal, given as a set of triples. -/
def IsRelPair (X : V) : Prop := ∃ Y H ν ν', IsOrd ν ∧ IsOrd ν' ∧ Y ⊆ prod ν ν ∧ H ⊆ prod omega (prod ν' ν') ∧ X = opair Y H

@[defn] protected theorem DP.isRelPair {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsRelPair (f c) := by unfold IsRelPair; prove_def

theorem HD.of_subset_prod₃ {ν ν' y : V} (hν : IsOrd ν) (hν' : IsOrd ν') (hy : y ⊆ prod ν (prod ν' ν')) (h : IsOD P y) : HD P y := HD.of_subset h fun u hu => by
  obtain ⟨a, p, ha, hp, rfl⟩ := mem_prod.1 (hy u hu)
  obtain ⟨b, c, hb, hc, rfl⟩ := mem_prod.1 hp
  exact (HD.ord (hν.mem ha)).opair ((HD.ord (hν'.mem hb)).opair (HD.ord (hν'.mem hc)))

theorem IsRelPair.hD (h : IsRelPair X) : HD X X := by
  obtain ⟨Y, H, ν, ν', hν, hν', hY, hH, rfl⟩ := h
  exact (HD.of_subset_prod hν hν hY (.of_opair_left (.self Y))).opair (HD.of_subset_prod₃ isOrd_omega hν' hH (.of_opair_right (.self H)))

theorem IsRelPair.base (h : IsRelPair X) : IsRelPair (InL.base X) := by
  obtain ⟨Y, H, ν, ν', hν, hν', hY, hH, rfl⟩ := h
  refine ⟨⟨Y, inL_left Y H⟩, ⟨H, inL_right Y H⟩, ⟨ν, InL.ord _ hν⟩, ⟨ν', InL.ord _ hν'⟩, (InL.emb (opair Y H)).isOrd_iff.1 hν, (InL.emb (opair Y H)).isOrd_iff.1 hν', ?_, ?_, ?_⟩
  · rw [← (InL.emb (opair Y H)).subset_iff, EndEmb.map_prod]; exact hY
  · rw [← (InL.emb (opair Y H)).subset_iff, EndEmb.map_prod, EndEmb.map_prod, EndEmb.map_omega]; exact hH
  · rw [← (InL.emb (opair Y H)).eq_iff, EndEmb.map_opair]; rfl

/-- In `L(X)` every set is hereditarily ordinal definable from `X`. -/
theorem IsRelPair.forall_HD (h : IsRelPair X) (x : classSub (InL X)) : HD (InL.base X) x := HD.of_forall_inL (InL.forall_base X) h.base.hD x

/-- **`L(X)` is a model of ZFC** for a pair `X` of a relation on an ordinal and a sequence of relations on an ordinal. -/
theorem isZFC_inL (h : IsRelPair X) : IsZFC (classSub (InL X)) := isZFC_of_forall_HD h.forall_HD

/-- `pick X`, in the sense of `L(X)`, picks an element of each nonempty definable class. -/
theorem IsRelPair.pick_spec (h : IsRelPair X) {𝒜 : classSub (InL X) → Prop} (hA : ∃ z, 𝒜 z)
    (h𝒜 : DP fun c : Fin 1 → classSub (InL X) => 𝒜 (c 0) := by prove_def) : 𝒜 (pick (InL.base X) 𝒜) :=
  let ⟨z, hz⟩ := hA; (SetModel.pick_spec ⟨z, (h.forall_HD z).isOD, hz⟩ h𝒜).1

/-- In `L(Y)`, for a relation `Y` on an ordinal, every set is hereditarily ordinal definable from `Y`. -/
theorem forall_HD_of_subset_prod {ν Y : V} (hν : IsOrd ν) (hY : Y ⊆ prod ν ν) (x : classSub (InL Y)) : HD (InL.base Y) x := by
  refine HD.of_forall_inL (InL.forall_base Y) (HD.of_subset_prod (ν := ⟨ν, InL.ord _ hν⟩) (ν' := ⟨ν, InL.ord _ hν⟩) ((InL.emb Y).isOrd_iff.1 hν)
    ((InL.emb Y).isOrd_iff.1 hν) ?_ (.self _)) x
  rw [← (InL.emb Y).subset_iff, EndEmb.map_prod]; exact hY

/-- **`L(Y)` is a model of ZFC** for a relation `Y` on an ordinal. -/
theorem isZFC_inL_of_subset_prod {ν Y : V} (hν : IsOrd ν) (hY : Y ⊆ prod ν ν) : IsZFC (classSub (InL Y)) :=
  isZFC_of_forall_HD (forall_HD_of_subset_prod hν hY)

end Choice

/-! ### Notions of `L(X)` -/

section RelInL

variable {k : ℕ} {F : ∀ A : ZModel.{u}, (Fin k → A) → A} {Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop}

@[defnu] theorem UT.relT_InL {p : ∀ A : ZModel.{u}, (Fin n → A) → A} {w : ∀ A : ZModel.{u}, (Fin n → A) → Fin k → A} (hF : UT F) (hp : UT p)
    (hw : ∀ i, UT fun A c => w A c i) : UT fun A c => SetModel.relT (InL (p A c)) F (w A c) :=
  UT.relT (N := fun _ P x => InL P x) (by prove_up) hF hp (w := fun i A c => w A c i) hw

@[defnu] theorem UP.relP_InL {p : ∀ A : ZModel.{u}, (Fin n → A) → A} {w : ∀ A : ZModel.{u}, (Fin n → A) → Fin k → A} (hΦ : UP Φ) (hp : UT p)
    (hw : ∀ i, UT fun A c => w A c i) : UP fun A c => SetModel.relP (InL (p A c)) Φ (w A c) :=
  UP.relP (N := fun _ P x => InL P x) (by prove_up) hΦ hp (w := fun i A c => w A c i) hw

variable [IsZF V]

@[defn] theorem DT.relT_InL {p : (Fin n → V) → V} {w : (Fin n → V) → Fin k → V} (hF : UT F) (hp : DT p) (hw : ∀ i, DT fun c => w c i) :
    DT fun c => SetModel.relT (InL (p c)) F (w c) :=
  ((UT.relT_InL (p := fun _ c => c 0) (w := fun _ (c : Fin (k + 1) → _) i => c i.succ) hF (.var 0) fun i => .var i.succ).dt ⟨V⟩).subst
    (t := Fin.cons p fun i c => w c i) (Fin.cases hp hw)

@[defn] theorem DP.relP_InL {p : (Fin n → V) → V} {w : (Fin n → V) → Fin k → V} (hΦ : UP Φ) (hp : DT p) (hw : ∀ i, DT fun c => w c i) :
    DP fun c => SetModel.relP (InL (p c)) Φ (w c) :=
  ((UP.relP_InL (p := fun _ c => c 0) (w := fun _ (c : Fin (k + 1) → _) i => c i.succ) hΦ (.var 0) fun i => .var i.succ).dp ⟨V⟩).subst
    (t := Fin.cons p fun i c => w c i) (Fin.cases hp hw)

end RelInL

end SetModel
