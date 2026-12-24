module

public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.ModelTheory.Skolem
public import Mathlib.ModelTheory.Encoding
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import UltimateL.Basic.SetTheory.Reflection

/-!
# Elementary extensions with a reflecting stage

A countable model `V` of ZF has a countable elementary extension `W` with an ordinal `Θ` such that
`V_Θ` is an elementary submodel of `W` for all formulas of the language (`exists_reflecting_extension_zf`). If `V` satisfies
the axiom of choice, then so does `W` (`exists_reflecting_extension`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

/-- The class of a sequence in the ultrapower of `V` by an ultrafilter on the natural numbers. -/
def seqCls (D : Ultrafilter ℕ) (x : ℕ → V) : (D : Filter ℕ).Product fun _ => V :=
  @Quotient.mk' _ ((D : Filter ℕ).productSetoid fun _ => V) x

/-- **Łoś's theorem** for formulas without parameters. -/
theorem realize_seqCls [Nonempty V] (D : Ultrafilter ℕ) {n : ℕ} (φ : L.BoundedFormula Empty n)
    (x : Fin n → ℕ → V) : φ.Realize Empty.elim (fun i => seqCls D (x i)) ↔
      ∀ᶠ k in (D : Filter ℕ), φ.Realize Empty.elim fun i => x i k := by
  have := Ultraproduct.boundedFormula_realize_cast (M := fun _ : ℕ => V) (u := D) φ
    (fun e : Empty => e.elim) x
  refine (iff_of_eq (congrArg (fun z => φ.Realize z _) (funext fun e => e.elim))).trans
    (this.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun k => ?_)))
  exact iff_of_eq (congrArg (fun z => φ.Realize z _) (funext fun e => e.elim))

/-- A predicate defined by the same formula in `V` and in an ultrapower of `V` holds in the ultrapower
when it holds almost everywhere. -/
theorem DP2.ultrapower [Nonempty V] (D : Ultrafilter ℕ) {n : ℕ} {P : (Fin n → V) → Prop}
    {P' : (Fin n → (D : Filter ℕ).Product fun _ => V) → Prop} (h : DP2 P P') (x : Fin n → ℕ → V) :
    P' (fun i => seqCls D (x i)) ↔ ∀ᶠ k in (D : Filter ℕ), P fun i => x i k := by
  obtain ⟨φ, h1, h2⟩ := h
  exact (h2 _).trans ((realize_seqCls D φ x).trans
    (Filter.eventually_congr (Filter.Eventually.of_forall fun k => (h1 _).symm)))

/-- The free variables of a formula turned into bound ones. -/
theorem realize_relabel_inr {M : Type*} [L.Structure M] {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → M) :
    (BoundedFormula.relabel (n := n) (k := 0) (Sum.inr : Fin n → Empty ⊕ Fin n) φ).Realize
      Empty.elim x ↔ φ.Realize x := by
  rw [BoundedFormula.realize_relabel]
  exact iff_of_eq (congrArg₂ _ (funext fun i => by simp) (Subsingleton.elim _ _))

/-- A map that preserves the formulas without parameters, in finitely many variables, is elementary. -/
def elemOf {W : Type*} [L.Structure W] (e : V → W)
    (h : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n) (x : Fin n → V),
      φ.Realize Empty.elim (fun i => e (x i)) ↔ φ.Realize Empty.elim x) : V ↪ₑ[L] W where
  toFun := e
  map_formula' {_} φ x := (realize_relabel_inr φ (e ∘ x)).symm.trans
    ((h _ _ _).trans (realize_relabel_inr φ x))

@[simp] theorem elemOf_apply {W : Type*} [L.Structure W] (e : V → W) (h) (x : V) :
    elemOf e h x = e x := rfl

/-- A model of ZF is infinite. -/
theorem infinite_of_isZF [IsZF V] : Infinite V := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have : ∀ s : Set V, s.Finite → ∃ A : V, ∀ x ∈ s, x ∈ A := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨∅, fun x hx => hx.elim⟩
    | @insert a s _ _ ih =>
      obtain ⟨A, hA⟩ := ih
      refine ⟨A ∪ upair a a, fun x hx => mem_union.2 ?_⟩
      rcases hx with rfl | hx
      · exact .inr (mem_upair.2 (.inl rfl))
      · exact .inl (hA x hx)
  obtain ⟨A, hA⟩ := this Set.univ Set.finite_univ
  exact rk_notMem A (hA _ (Set.mem_univ _))

/-- A countable model of ZF has a countable elementary extension with a stage that reflects all formulas. -/
theorem exists_reflecting_extension_zf [Countable V] [IsZF V] {δ : V} (hδ : IsReg δ) (a : V) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZF W) (e : V ↪ₑ[L] W) (Θ : W),
      IsLim Θ ∧ e a ∈ Vs Θ ∧ (∀ s, s ⊆ Vs Θ → SizeLt s (e δ) → s ∈ Vs Θ) ∧
        ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ := by
  classical
  have : Nonempty V := ⟨a⟩
  have : Countable L.Symbols := by
    have : Countable (Σ l, L.Functions l) := ⟨⟨fun x => x.2.elim, fun x => x.2.elim⟩⟩
    have : Countable (Σ l, L.Relations l) := ⟨⟨fun _ => 0, by rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ _; rfl⟩⟩
    exact inferInstanceAs (Countable ((Σ l, L.Functions l) ⊕ Σ l, L.Relations l))
  have : Nonempty (Σ n, L.BoundedFormula Empty n) := ⟨⟨0, ⊥⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Σ n, L.BoundedFormula Empty n)
  -- a stage that reflects the first formulas
  have hstage : ∀ k : ℕ, ∃ Θ : V, IsLim Θ ∧ succ (rk a) ∈ Θ ∧ (∀ s, s ⊆ Vs Θ → SizeLt s δ → s ∈ Vs Θ) ∧
      ∀ φ, φ ∈ (List.range (k + 1)).map f → Reflects φ.2 Θ := fun k =>
    exists_reflects hδ (isOrd_rk a).succ _
  choose Θ h1 h2 h3 h4 using hstage
  let D : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let M := (D : Filter ℕ).Product fun _ : ℕ => V
  let : L.Structure M := Ultraproduct.structure
  have : M ⊨ ZF := by
    refine (Theory.model_iff _).2 fun φ hφ => ?_
    exact (Ultraproduct.sentence_realize (M := fun _ : ℕ => V) (u := D) φ).2
      (Filter.Eventually.of_forall fun _ => (models_ZF (V := V)).realize_of_mem φ hφ)
  have : IsZF M := inferInstance
  let i : V → M := fun v => seqCls D fun _ => v
  let Θ' : M := seqCls D Θ
  -- a countable elementary submodel of the ultrapower
  have hinf : Infinite M := infinite_of_isZF
  obtain ⟨S, hS, hcard⟩ := exists_elementarySubstructure_card_eq L (insert Θ' (Set.range i))
    Cardinal.aleph0.{u} le_rfl
    (by
      rw [Cardinal.lift_id, Cardinal.lift_id]
      exact ((Set.countable_range i).insert Θ').le_aleph0)
    (by
      have : L.card ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.2 ‹_›
      simpa using this)
    (by simp)
  have hc : Countable S := by
    rw [← Cardinal.mk_le_aleph0_iff]
    simpa using hcard.le
  have hZ : IsZF S := by
    have : S ⊨ ZF := S.theory_model
    infer_instance
  have hi : ∀ v, i v ∈ S := fun v => hS (.inr ⟨v, rfl⟩)
  have hsub : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n) (x : Fin n → S),
      φ.Realize Empty.elim (fun i => (x i : M)) ↔ φ.Realize Empty.elim x := fun n φ x => by
    rw [← S.subtype.map_boundedFormula φ Empty.elim x]
    exact iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) rfl)
  let e : V ↪ₑ[L] S := elemOf (fun v => ⟨i v, hi v⟩) fun n φ x =>
    (hsub n φ _).symm.trans ((realize_seqCls D φ fun j _ => x j).trans Filter.eventually_const)
  refine ⟨S, inferInstance, hc, hZ, e, ⟨Θ', hS (.inl rfl)⟩, ?_⟩
  -- a property of the stages passes to the submodel
  have hS2 : ∀ {n : ℕ} {P : (Fin n → S) → Prop} {P' : (Fin n → M) → Prop}, DP2 P P' →
      ∀ y : Fin n → S, P' (fun i => (y i : M)) → P y := by
    rintro n P P' ⟨φ, h5, h6⟩ y hy
    exact (h5 y).2 ((hsub n φ y).1 ((h6 _).1 hy))
  have hA := hS2 (by prove_same : DP2
      (fun c : Fin 3 → S => IsLim (c 0) ∧ c 1 ∈ Vs (c 0) ∧
        ∀ s, s ⊆ Vs (c 0) → SizeLt s (c 2) → s ∈ Vs (c 0))
      fun c : Fin 3 → M => IsLim (c 0) ∧ c 1 ∈ Vs (c 0) ∧
        ∀ s, s ⊆ Vs (c 0) → SizeLt s (c 2) → s ∈ Vs (c 0)) ![⟨Θ', hS (.inl rfl)⟩, e a, e δ] (by
    have h7 := (DP2.ultrapower D (by prove_same : DP2
      (fun c : Fin 3 → V => IsLim (c 0) ∧ c 1 ∈ Vs (c 0) ∧
        ∀ s, s ⊆ Vs (c 0) → SizeLt s (c 2) → s ∈ Vs (c 0))
      fun c : Fin 3 → M => IsLim (c 0) ∧ c 1 ∈ Vs (c 0) ∧
        ∀ s, s ⊆ Vs (c 0) → SizeLt s (c 2) → s ∈ Vs (c 0)) ![Θ, fun _ => a, fun _ => δ]).2
          (Filter.Eventually.of_forall fun k => ⟨h1 k, (mem_Vs (h1 k).1).2
            ((h1 k).1.trans (mem_succ.2 (.inr rfl)) (h2 k)), h3 k⟩)
    exact h7)
  refine ⟨hA.1, hA.2.1, hA.2.2, fun n φ => ?_⟩
  refine hS2 (P := fun c : Fin 1 → S => Reflects φ (c 0)) (P' := fun c : Fin 1 → M => Reflects φ (c 0))
    (DP2.reflects φ) ![⟨Θ', hS (.inl rfl)⟩] ?_
  refine (DP2.ultrapower D (DP2.reflects φ) ![Θ]).2 ?_
  obtain ⟨k, hk⟩ := hf ⟨n, φ⟩
  have h8 : ∀ᶠ j in Filter.cofinite, k ≤ j := by
    rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop k
  have h9 : ∀ᶠ j in (D : Filter ℕ), k ≤ j := Filter.hyperfilter_le_cofinite h8
  exact h9.mono fun j hj => h4 j ⟨n, φ⟩
    (List.mem_map.2 ⟨k, List.mem_range.2 (by omega), hk⟩)

/-- A countable model of ZFC has a countable elementary extension with a stage that reflects all formulas. -/
theorem exists_reflecting_extension [Countable V] [IsZFC V] {δ : V} (hδ : IsReg δ) (a : V) :
    ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W) (e : V ↪ₑ[L] W) (Θ : W),
      IsLim Θ ∧ e a ∈ Vs Θ ∧ (∀ s, s ⊆ Vs Θ → SizeLt s (e δ) → s ∈ Vs Θ) ∧
        ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ := by
  obtain ⟨W, _, hc, _, e, Θ, h⟩ := exists_reflecting_extension_zf hδ a
  have hZ : IsZFC W := by
    have : W ⊨ ZFC := (e.theory_model_iff ZFC).1 models_ZFC
    infer_instance
  exact ⟨W, _, hc, hZ, e, Θ, h⟩

end SetModel
