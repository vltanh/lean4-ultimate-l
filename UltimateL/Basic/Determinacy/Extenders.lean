module

public import UltimateL.Basic.SetTheory.DerivedMeasures
public import UltimateL.Basic.SetTheory.RankAlgebra
public import UltimateL.Basic.SetTheory.Skolem

/-!
# Extenders

An extender is given by a function `E` from a family `P` of subsets of `B` to the subsets of `C`. In the examples `B = V_κ`, `C = V_l`, and
`E(X) = j(X) ∩ V_l` for an elementary embedding `j` with critical point `κ`. An element `a` of `C` gives the ultrafilter of the sets `X` with
`a ∈ E(X)`. The elements of `B` and of `C` are used as infinite sequences, through their values `u(i)` for `i < ω`.

* `IsExtender W E P B C`: the axioms. Their quantifiers are bounded by `W`, which contains the sets that are used, so that the notion is
  absolute (`D0.extD`).
* `StrongEmb.isExtender`: the extender of a strong embedding.

## References

* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- `X` contains the sequences of length `ω` of its elements. -/
def OmCl (X : V) : Prop := ∀ s, IsFunc s omega X → s ∈ X

@[defn] protected theorem DP.omCl {f : (Fin n → V) → V} (hf : DT f) : DP fun c => OmCl (f c) := by unfold OmCl; prove_def

/-- The value `u(z)` belongs to `B` and is equal to `u(e)`. -/
def ValEq (B u z e : V) : Prop := ∃ v, v ∈ B ∧ v = app u z ∧ v = app u e

/-- `u(z)(i) = u(e)`, with values in `B`. -/
def ValNest (B u i z e : V) : Prop := ∃ v, v ∈ B ∧ v = app u z ∧ ∃ w, w ∈ B ∧ w = app v i ∧ w = app u e

/-- `h(u(z)) ⊆ u(e)`, with values in `B`. -/
def ValSub (B h u z e : V) : Prop := ∃ v, v ∈ B ∧ v = app u z ∧ ∀ t, t ∈ B → t ∈ app h v → t ∈ app u e

/-- `h(u(z)) = u(e)`, with values in `B`. -/
def ValApp (B h u z e : V) : Prop := ∃ v, v ∈ B ∧ v = app u z ∧ ∃ w, w ∈ B ∧ w = app h v ∧ w = app u e

/-- `E` is a function on `P` whose values are subsets of `C`. -/
def ExtFun (W E P C : V) : Prop := ∃ Q, Q ∈ W ∧ IsFunc E P Q ∧ ∀ Y, Y ∈ Q → ∀ a, a ∈ Y → a ∈ C

/-- `E` respects complements. -/
def ExtCompl (E P B C : V) : Prop :=
  ∀ X, X ∈ P → ∀ Y, Y ∈ P → (∀ u, u ∈ B → (u ∈ Y ↔ u ∉ X)) → ∀ a, a ∈ C → (a ∈ app E Y ↔ a ∉ app E X)

/-- `E` respects countable intersections. -/
def ExtInter (W o E P B C : V) : Prop :=
  ∀ F, F ∈ W → IsFunc F o P → ∀ Y, Y ∈ P → (∀ u, u ∈ B → (∀ i, i ∈ o → u ∈ app F i) → u ∈ Y) →
    ∀ a, a ∈ C → (∀ i, i ∈ o → ∃ X, X ∈ P ∧ X = app F i ∧ a ∈ app E X) → a ∈ app E Y

/-- `E` respects the maps `u ↦ u(i)`. -/
def ExtProj (o E P B C : V) : Prop :=
  ∀ i, i ∈ o → ∀ X, X ∈ P → ∀ Y, Y ∈ P → (∀ u, u ∈ B → (u ∈ Y ↔ ∃ v, v ∈ X ∧ v = app u i)) → ∀ a, a ∈ C → (a ∈ app E Y ↔ app a i ∈ app E X)

/-- `E` respects the relations `u(z) ∈ u(e)`. -/
def ExtMem (o E P B C : V) : Prop :=
  ∀ z, z ∈ o → ∀ e, e ∈ o → ∀ Y, Y ∈ P → (∀ u, u ∈ B → (u ∈ Y ↔ app u z ∈ app u e)) → ∀ a, a ∈ C → (a ∈ app E Y ↔ app a z ∈ app a e)

/-- `E` respects the relations `u(z) = u(e)`. -/
def ExtEq (o E P B C : V) : Prop :=
  ∀ z, z ∈ o → ∀ e, e ∈ o → ∀ Y, Y ∈ P → (∀ u, u ∈ B → (u ∈ Y ↔ ValEq B u z e)) → ∀ a, a ∈ C → (a ∈ app E Y ↔ ValEq C a z e)

/-- `E` respects the relations `u(z)(i) = u(e)`. -/
def ExtNest (o E P B C : V) : Prop :=
  ∀ i, i ∈ o → ∀ z, z ∈ o → ∀ e, e ∈ o → ∀ Y, Y ∈ P → (∀ u, u ∈ B → (u ∈ Y ↔ ValNest B u i z e)) →
    ∀ a, a ∈ C → (a ∈ app E Y ↔ ValNest C a i z e)

/-- `E` is the identity on the elements of `B`. -/
def ExtPt (E P B C : V) : Prop := ∀ b, b ∈ B → ∀ Y, Y ∈ P → (∀ u, u ∈ B → (u ∈ Y ↔ u = b)) → ∀ a, a ∈ C → (a ∈ app E Y ↔ a = b)

/-- A function that is bounded by an element of `C` takes a value in `C`. -/
def ExtNorm (W z e E P B C : V) : Prop :=
  ∀ h, h ∈ W → IsFunc h B B → ∀ Y, Y ∈ P → (∀ u, u ∈ B → (u ∈ Y ↔ ValSub B h u z e)) → ∀ a, a ∈ C → a ∈ app E Y →
    ∃ p, p ∈ C ∧ (∃ v, v ∈ C ∧ v = app p z ∧ v = app a z) ∧ ∀ Z, Z ∈ P → (∀ u, u ∈ B → (u ∈ Z ↔ ValApp B h u z e)) → p ∈ app E Z

/-- `E` respects transitivity. -/
def ExtTr (E P B C : V) : Prop := ∀ Y, Y ∈ P → (∀ u, u ∈ B → (u ∈ Y ↔ ∀ x, x ∈ u → ∀ y, y ∈ x → y ∈ u)) →
  ∀ a, a ∈ C → (a ∈ app E Y ↔ ∀ x, x ∈ a → ∀ y, y ∈ x → y ∈ a)

/-- The sequence of length `ω` with the first value `x` and the other values `y`. -/
noncomputable def tw (x y : V) : V := lam omega fun i => sUnion (sep (upair x y) fun w => (i = ∅ → w = x) ∧ (i ≠ ∅ → w = y))

@[defn] protected theorem DT.tw {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => tw (f c) (g c) := by
  unfold SetModel.tw; prove_def

theorem app_tw_zero (x y : V) : app (tw x y) ∅ = x := by
  rw [tw, app_lam empty_mem_omega]
  exact ext fun z => by rw [mem_sUnion]; exact ⟨fun ⟨w, hw, hz⟩ => ((mem_sep).1 hw).2.1 rfl ▸ hz, fun hz => ⟨x, (mem_sep).2 (by simp), hz⟩⟩

theorem app_tw_of_ne {x y i : V} (hi : i ∈ (omega : V)) (h : i ≠ ∅) : app (tw x y) i = y := by
  rw [tw, app_lam hi]
  exact ext fun z => by rw [mem_sUnion]; exact ⟨fun ⟨w, hw, hz⟩ => ((mem_sep).1 hw).2.2 h ▸ hz, fun hz => ⟨y, (mem_sep).2 (by simp [h]), hz⟩⟩

theorem app_tw_one (x y : V) : app (tw x y) (succ ∅) = y := app_tw_of_ne (succ_mem_omega empty_mem_omega) (succ_ne_empty _)

theorem isFunc_tw {X x y : V} (hx : x ∈ X) (hy : y ∈ X) : IsFunc (tw x y) omega X := (isFn_lam _).isFunc fun i hi => by
  by_cases h : i = ∅
  · subst h; exact (app_tw_zero x y).symm ▸ hx
  · exact (app_tw_of_ne hi h).symm ▸ hy

/-- The axioms of extenders, for `o = ω`, `z = 0` and `e = 1`. -/
def ExtD (W o z e E P B C : V) : Prop :=
  ExtFun W E P C ∧ (∀ X, X ∈ P → ∀ u, u ∈ X → u ∈ B) ∧ (∀ a, a ∈ C → a ∈ app E B) ∧ ExtCompl E P B C ∧ ExtInter W o E P B C ∧
    ExtProj o E P B C ∧ ExtMem o E P B C ∧ ExtEq o E P B C ∧ ExtNest o E P B C ∧ ExtPt E P B C ∧ ExtNorm W z e E P B C ∧ ExtTr E P B C

@[defn] protected theorem DP.extD {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) : DP fun c => ExtD (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by
  unfold SetModel.ExtD ExtFun ExtCompl ExtInter ExtProj ExtMem ExtEq ExtNest ExtPt ExtNorm ExtTr ValEq ValNest ValSub ValApp; prove_def

/-- `E` is an extender on the family `P` of subsets of `B`, with the support `C`. -/
def IsExtender (W E P B C : V) : Prop := ExtD W omega ∅ (succ ∅) E P B C

@[defn] protected theorem DP.isExtender {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => IsExtender (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.IsExtender; prove_def

end Defs

/-! ### The axioms are bounded formulas -/

namespace D0

variable {n k : ℕ}

theorem rename_formula {φ : L.BoundedFormula Empty k} (hφ : IsDelta0 φ) : ∀ {n : ℕ} (g : Fin k → Fin n), ∃ ψ : L.BoundedFormula Empty n, IsDelta0 ψ ∧
    ∀ (A : Type u) [L.Structure A] (c : Fin n → A), φ.Realize Empty.elim (fun i => c (g i)) ↔ ψ.Realize Empty.elim c := by
  have ht : ∀ {k n : ℕ} (t : L.Term (Empty ⊕ Fin k)) (g : Fin k → Fin n), ∃ i, ∀ (A : Type u) [L.Structure A] (c : Fin n → A),
      t.realize (Sum.elim (Empty.elim : Empty → A) fun i => c (g i)) = c i := fun t g => by
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact ⟨g i, fun _ _ _ => rfl⟩
    | func f _ => exact f.elim
  induction hφ with
  | falsum => exact fun _ => ⟨⊥, .falsum, fun _ _ _ => Iff.rfl⟩
  | equal s t =>
    intro n g
    obtain ⟨i, hi⟩ := ht s g
    obtain ⟨j, hj⟩ := ht t g
    refine ⟨(Term.var (Sum.inr i)) =' (Term.var (Sum.inr j)), .equal _ _, fun A _ c => ?_⟩
    rw [BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual, hi, hj]; rfl
  | mem s t =>
    intro n g
    obtain ⟨i, hi⟩ := ht s g
    obtain ⟨j, hj⟩ := ht t g
    refine ⟨(Term.var (Sum.inr i)) ∈' (Term.var (Sum.inr j)), .mem _ _, fun A _ c => ?_⟩
    have h1 := hi A c
    have h2 := hj A c
    rw [realize_memF, realize_memF, h1, h2]; rfl
  | imp _ _ ih₁ ih₂ =>
    intro n g
    obtain ⟨ψ₁, h₁, h₁'⟩ := ih₁ g
    obtain ⟨ψ₂, h₂, h₂'⟩ := ih₂ g
    exact ⟨ψ₁.imp ψ₂, h₁.imp h₂, fun A _ c => imp_congr (h₁' A c) (h₂' A c)⟩
  | ball i _ ih =>
    intro n g
    obtain ⟨ψ, h, h'⟩ := ih (Fin.snoc (fun i => (g i).castSucc) (Fin.last n))
    refine ⟨_, h.ball (g i), fun A _ c => ?_⟩
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    refine forall_congr' fun x => ?_
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, ← h']
    refine imp_congr (by simp) (iff_of_eq (congrArg _ (funext fun j => ?_)))
    refine Fin.lastCases (by simp) (fun j => by simp) j

/-- Substitution of variables for the variables. -/
theorem subst {P : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (h : D0 P) {t : Fin k → ∀ A : ZModel.{u}, (Fin n → A) → A} (ht : ∀ i, Vr (t i)) :
    D0 fun A c => P A fun i => t i A c := by
  obtain ⟨φ, hφ, h⟩ := h
  choose g hg using ht
  obtain ⟨ψ, hψ, h'⟩ := rename_formula hφ g
  refine ⟨ψ, hψ, fun A c => ?_⟩
  rw [← h', ← h]
  exact iff_of_eq (congrArg _ (funext fun i => hg i A c))

variable {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅)

include h₁ h₂ h₃ h₄

theorem valEq : D0 fun A c => ValEq (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) :=
  (show D0 fun _ (c : Fin 4 → _) => ValEq (c 0) (c 1) (c 2) (c 3) by unfold ValEq; prove_d0).subst (t := ![f₁, f₂, f₃, f₄])
    (by simp [Fin.forall_fin_succ, *])

include h₅

theorem valNest : D0 fun A c => ValNest (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) :=
  (show D0 fun _ (c : Fin 5 → _) => ValNest (c 0) (c 1) (c 2) (c 3) (c 4) by unfold ValNest; prove_d0).subst (t := ![f₁, f₂, f₃, f₄, f₅])
    (by simp [Fin.forall_fin_succ, *])

theorem valSub : D0 fun A c => ValSub (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) :=
  (show D0 fun _ (c : Fin 5 → _) => ValSub (c 0) (c 1) (c 2) (c 3) (c 4) by unfold ValSub; prove_d0).subst (t := ![f₁, f₂, f₃, f₄, f₅])
    (by simp [Fin.forall_fin_succ, *])

theorem valApp : D0 fun A c => ValApp (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) :=
  (show D0 fun _ (c : Fin 5 → _) => ValApp (c 0) (c 1) (c 2) (c 3) (c 4) by unfold ValApp; prove_d0).subst (t := ![f₁, f₂, f₃, f₄, f₅])
    (by simp [Fin.forall_fin_succ, *])

end D0

namespace D0

variable {n : ℕ}

section Ext

variable {W o z e E P B C : ∀ A : ZModel.{u}, (Fin n → A) → A} (hW : Vr W) (ho : Vr o) (hz : Vr z) (he : Vr e) (hE : Vr E) (hP : Vr P) (hB : Vr B) (hC : Vr C)

include hE hP hC in
theorem extFun (hW : Vr W) : D0 fun A c => ExtFun (W A c) (E A c) (P A c) (C A c) :=
  .bex hW (.and (.isFunc hE.init hP.init ⟨_, fun _ _ => rfl⟩) (.ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩ (.mem ⟨_, fun _ _ => rfl⟩ hC.init.init.init))))

include hE hP hB hC in
theorem extCompl : D0 fun A c => ExtCompl (E A c) (P A c) (B A c) (C A c) := by
  unfold SetModel.ExtCompl
  exact .ball hP (.ball hP.init (.imp (.ball hB.init.init (.iff (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.not (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))
    (.ball hC.init.init (.iff (.memApp hE.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.not (.memApp hE.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))

include hW ho hE hP hB hC in
theorem extInter : D0 fun A c => ExtInter (W A c) (o A c) (E A c) (P A c) (B A c) (C A c) := by
  unfold SetModel.ExtInter
  exact .ball hW (.imp (.isFunc ⟨_, fun _ _ => rfl⟩ ho.init hP.init) (.ball hP.init (.imp (.ball hB.init.init (.imp (.ball ho.init.init.init
    (.memApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
    (.ball hC.init.init (.imp (.ball ho.init.init.init (.bex hP.init.init.init.init (.and (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (.memApp hE.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))) (.memApp hE.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))

include ho hE hP hB hC in
theorem extProj : D0 fun A c => ExtProj (o A c) (E A c) (P A c) (B A c) (C A c) := by
  unfold SetModel.ExtProj
  exact .ball ho (.ball hP.init (.ball hP.init.init (.imp (.ball hB.init.init.init (.iff (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    (.bex ⟨_, fun _ _ => rfl⟩ (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))
    (.ball hC.init.init.init (.iff (.memApp hE.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (.appMemApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ hE.init.init.init.init ⟨_, fun _ _ => rfl⟩))))))

include ho hE hP hB hC in
theorem extMem : D0 fun A c => ExtMem (o A c) (E A c) (P A c) (B A c) (C A c) := by
  unfold SetModel.ExtMem
  exact .ball ho (.ball ho.init (.ball hP.init.init (.imp (.ball hB.init.init.init (.iff (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    (.appMemApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
    (.ball hC.init.init.init (.iff (.memApp hE.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (.appMemApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))

include ho hE hP hB hC in
theorem extEq : D0 fun A c => ExtEq (o A c) (E A c) (P A c) (B A c) (C A c) := by
  unfold SetModel.ExtEq
  exact .ball ho (.ball ho.init (.ball hP.init.init (.imp (.ball hB.init.init.init (.iff (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    (.valEq hB.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
    (.ball hC.init.init.init (.iff (.memApp hE.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (.valEq hC.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))

include ho hE hP hB hC in
theorem extNest : D0 fun A c => ExtNest (o A c) (E A c) (P A c) (B A c) (C A c) := by
  unfold SetModel.ExtNest
  exact .ball ho (.ball ho.init (.ball ho.init.init (.ball hP.init.init.init (.imp (.ball hB.init.init.init.init (.iff (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    (.valNest hB.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
    (.ball hC.init.init.init.init (.iff (.memApp hE.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (.valNest hC.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))))

include hE hP hB hC in
theorem extPt : D0 fun A c => ExtPt (E A c) (P A c) (B A c) (C A c) := by
  unfold SetModel.ExtPt
  exact .ball hB (.ball hP.init (.imp (.ball hB.init.init (.iff (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
    (.ball hC.init.init (.iff (.memApp hE.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))

include hW hz he hE hP hB hC in
theorem extNorm : D0 fun A c => ExtNorm (W A c) (z A c) (e A c) (E A c) (P A c) (B A c) (C A c) := by
  unfold SetModel.ExtNorm
  exact .ball hW (.imp (.isFunc ⟨_, fun _ _ => rfl⟩ hB.init hB.init) (.ball hP.init (.imp (.ball hB.init.init (.iff (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    (.valSub hB.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ hz.init.init.init he.init.init.init)))
    (.ball hC.init.init (.imp (.memApp hE.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.bex hC.init.init.init (.and
      (.bex hC.init.init.init.init (.and (.eqApp ⟨_, fun _ _ => rfl⟩ hz.init.init.init.init.init ⟨_, fun _ _ => rfl⟩) (.eqApp ⟨_, fun _ _ => rfl⟩ hz.init.init.init.init.init ⟨_, fun _ _ => rfl⟩)))
      (.ball hP.init.init.init.init (.imp (.ball hB.init.init.init.init.init (.iff (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
        (.valApp hB.init.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ hz.init.init.init.init.init.init he.init.init.init.init.init.init)))
        (.memApp hE.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))))))

include hE hP hB hC in
theorem extTr : D0 fun A c => ExtTr (E A c) (P A c) (B A c) (C A c) := by
  unfold SetModel.ExtTr
  have h1 : ∀ {m : ℕ} {f : ∀ A : ZModel.{u}, (Fin m → A) → A}, Vr f → D0 fun A c => ∀ x, x ∈ f A c → ∀ y, y ∈ x → y ∈ f A c := fun hf =>
    .ball hf (.ball ⟨_, fun _ _ => rfl⟩ (.mem ⟨_, fun _ _ => rfl⟩ hf.init.init))
  exact .ball hP (.imp (.ball hB.init (.iff (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (h1 ⟨_, fun _ _ => rfl⟩)))
    (.ball hC.init (.iff (.memApp hE.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (h1 ⟨_, fun _ _ => rfl⟩))))

include hW ho hz he hE hP hB hC in
/-- The axioms of extenders are bounded formulas. -/
theorem extD : D0 fun A c => ExtD (W A c) (o A c) (z A c) (e A c) (E A c) (P A c) (B A c) (C A c) := by
  unfold SetModel.ExtD
  exact .and (.extFun hE hP hC hW) (.and (.ball hP (.ball ⟨_, fun _ _ => rfl⟩ (.mem ⟨_, fun _ _ => rfl⟩ hB.init.init))) (.and
    (.ball hC (.memApp hE.init hB.init ⟨_, fun _ _ => rfl⟩)) (.and (.extCompl hE hP hB hC) (.and (.extInter hW ho hE hP hB hC) (.and (.extProj ho hE hP hB hC)
      (.and (.extMem ho hE hP hB hC) (.and (.extEq ho hE hP hB hC) (.and (.extNest ho hE hP hB hC) (.and (.extPt hE hP hB hC) (.and (.extNorm hW hz he hE hP hB hC)
        (.extTr hE hP hB hC)))))))))))

end Ext

end D0

/-- Bounded formulas that define a set `Y = c 1` of elements of `B = c 0` by a predicate. -/
theorem D0.defines {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin (n + 2) → A) → A → Prop}
    (h : D0 fun A (c : Fin (n + 3) → A) => P A (Fin.init c) (c (Fin.last _))) : D0 fun A c => ∀ u, u ∈ c 0 → (u ∈ c 1 ↔ P A c u) :=
  .ball ⟨_, fun _ _ => rfl⟩ (.iff (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) h)

theorem forall_vecCons {X : Type u} {P : X → Prop} {n : ℕ} {a : X} {v : Fin n → X} (h : P a) (h' : ∀ i, P (v i)) :
    ∀ i, P (Matrix.vecCons a v i) := Fin.cases h h'

theorem forall_vecEmpty {X : Type u} {P : X → Prop} : ∀ i, P (Matrix.vecEmpty i) := fun i => i.elim0

section Strong

variable {V : Type u} [L.Structure V] [IsZFC V] {A κ l μ N j : V} (h : StrongEmb A κ l μ N j)

namespace StrongEmb

include h

omit h in
/-- The restriction to `V_l` of the images of the subsets of `V_κ`. -/
noncomputable def _root_.SetModel.extOf (j κ l : V) : V := lam (power (Vs κ)) fun X => app j X ∩ Vs l

omit h in
@[defn] protected theorem _root_.SetModel.DT.extOf {n : ℕ} {f g k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) :
    DT fun c => extOf (f c) (g c) (k c) := by unfold SetModel.extOf; prove_def

omit h in
theorem _root_.SetModel.mem_app_extOf {X a : V} (hX : X ∈ power (Vs κ)) (ha : a ∈ Vs l) : a ∈ app (extOf j κ l) X ↔ a ∈ app j X := by
  rw [extOf, app_lam hX, mem_inter, and_iff_left ha]

/-- A statement with bounded quantifiers holds for the images. -/
theorem d0 {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D0 P) (c : Fin n → V) (hc : ∀ i, c i ∈ Vs μ) (h1 : P ⟨V⟩ c) :
    P ⟨V⟩ fun i => app j (c i) := (h.emb.d0_iff h.isTrans_Vs h.trans hP c hc).2 h1

theorem map_nat {i : V} (hi : i ∈ (omega : V)) : app j i = i := h.app_eq_self (ord_mem_Vs h.lim (h.omega_sub i hi))

theorem nat_mem {i : V} (hi : i ∈ (omega : V)) : i ∈ Vs μ := h.mem_of_mem (ord_mem_Vs h.lim (h.omega_sub i hi))

theorem pow_mem {X : V} (hX : X ∈ power (Vs κ)) : X ∈ Vs μ := h.mem_of_subset (mem_power.1 hX)

theorem extProj (hl : IsLim l) : ExtProj omega (extOf j κ l) (power (Vs κ)) (Vs κ) (Vs l) := by
  intro i hi X hX Y hY hXY a ha
  rw [mem_app_extOf hX (app_mem_Vs hl ha), mem_app_extOf hY ha]
  have := h.d0 (P := fun _ c => ∀ u, u ∈ c 0 → (u ∈ c 2 ↔ ∃ v, v ∈ c 1 ∧ v = app u (c 3))) (by prove_d0) ![Vs κ, X, Y, i]
    (by simp [Fin.forall_fin_succ, h.pow_mem hX, h.pow_mem hY, h.Vsκ_mem, h.nat_mem hi]) hXY a (h.Vs_sub _ ha)
  change a ∈ app j Y ↔ ∃ v, v ∈ app j X ∧ v = app a (app j i) at this
  rw [this, h.map_nat hi]; simp

theorem extCompl : ExtCompl (extOf j κ l) (power (Vs κ)) (Vs κ) (Vs l) := by
  intro X hX Y hY hXY a ha
  rw [mem_app_extOf hX ha, mem_app_extOf hY ha]
  exact h.d0 (P := fun _ c => ∀ u, u ∈ c 0 → (u ∈ c 2 ↔ u ∉ c 1)) (by prove_d0) ![Vs κ, X, Y]
    (by simp [Fin.forall_fin_succ, h.pow_mem hX, h.pow_mem hY, h.Vsκ_mem]) hXY a (h.Vs_sub _ ha)

theorem extInter {W : V} : ExtInter W omega (extOf j κ l) (power (Vs κ)) (Vs κ) (Vs l) := by
  intro F _ hF Y hY hFY a ha h2
  have := h.isZT
  have hμ := h.card.1.1
  have hFμ : F ∈ Vs μ := isTrans_mem_Vs hμ hF.1 (prod_mem_Vs hμ (ord_mem_Vs hμ h.card.2.1) (power_mem_Vs hμ h.Vsκ_mem))
  rw [mem_app_extOf hY ha]
  refine h.d0 (P := fun _ c => ∀ u, u ∈ c 0 → (∀ i, i ∈ c 1 → u ∈ app (c 2) i) → u ∈ c 3) (by prove_d0) ![Vs κ, omega, F, Y]
    (by simp [Fin.forall_fin_succ, hFμ, h.pow_mem hY, h.Vsκ_mem, ord_mem_Vs hμ h.card.2.1]) hFY a (h.Vs_sub _ ha) fun i hi => ?_
  change i ∈ app j omega at hi
  rw [h.app_eq_self (ord_mem_Vs h.lim h.omega_mem)] at hi
  obtain ⟨X, hX, rfl, h3⟩ := h2 i hi
  rw [mem_app_extOf hX ha] at h3
  have h4 := (h.emb.map_app h.isTrans_Vs h.trans hFμ (h.nat_mem hi)).2
  rw [h.map_nat hi] at h4
  exact h4 ▸ h3

theorem extPt : ExtPt (extOf j κ l) (power (Vs κ)) (Vs κ) (Vs l) := by
  intro b hb Y hY hXY a ha
  rw [mem_app_extOf hY ha]
  have := h.d0 (P := fun _ c => ∀ u, u ∈ c 0 → (u ∈ c 1 ↔ u = c 2)) (by prove_d0) ![Vs κ, Y, b]
    (by simp [Fin.forall_fin_succ, h.pow_mem hY, h.Vsκ_mem, h.mem_of_mem hb]) hXY a (h.Vs_sub _ ha)
  change a ∈ app j Y ↔ a = app j b at this
  rwa [h.app_eq_self hb] at this

omit h in
theorem _root_.SetModel.one_mem_omega : succ (∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega

theorem extMem : ExtMem omega (extOf j κ l) (power (Vs κ)) (Vs κ) (Vs l) := by
  intro z hz e he Y hY hXY a ha
  rw [mem_app_extOf hY ha]
  have := h.d0 (P := fun _ c => ∀ u, u ∈ c 0 → (u ∈ c 1 ↔ app u (c 2) ∈ app u (c 3))) (by prove_d0) ![Vs κ, Y, z, e]
    (by simp [Fin.forall_fin_succ, h.pow_mem hY, h.Vsκ_mem, h.nat_mem hz, h.nat_mem he]) hXY a (h.Vs_sub _ ha)
  change a ∈ app j Y ↔ app a (app j z) ∈ app a (app j e) at this
  rwa [h.map_nat hz, h.map_nat he] at this

theorem extEq (hl : IsLim l) : ExtEq omega (extOf j κ l) (power (Vs κ)) (Vs κ) (Vs l) := by
  intro z hz e he Y hY hXY a ha
  rw [mem_app_extOf hY ha]
  have := h.d0 (P := fun _ c => ∀ u, u ∈ c 0 → (u ∈ c 1 ↔ ValEq (c 0) u (c 2) (c 3)))
    (.defines (.valEq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) ![Vs κ, Y, z, e]
    (by simp [Fin.forall_fin_succ, h.pow_mem hY, h.Vsκ_mem, h.nat_mem hz, h.nat_mem he]) hXY a (h.Vs_sub _ ha)
  change a ∈ app j Y ↔ ValEq (app j (Vs κ)) a (app j z) (app j e) at this
  rw [this, h.map_nat hz, h.map_nat he]
  exact ⟨fun ⟨v, _, h1, h2⟩ => ⟨v, h1 ▸ app_mem_Vs hl ha, h1, h2⟩, fun ⟨v, h0, h1, h2⟩ => ⟨v, h.Vs_sub _ h0, h1, h2⟩⟩

theorem extNest (hl : IsLim l) : ExtNest omega (extOf j κ l) (power (Vs κ)) (Vs κ) (Vs l) := by
  intro i hi z hz e he Y hY hXY a ha
  rw [mem_app_extOf hY ha]
  have := h.d0 (P := fun _ c => ∀ u, u ∈ c 0 → (u ∈ c 1 ↔ ValNest (c 0) u (c 4) (c 2) (c 3)))
    (.defines (.valNest ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) ![Vs κ, Y, z, e, i]
    (forall_vecCons h.Vsκ_mem (forall_vecCons (h.pow_mem hY) (forall_vecCons (h.nat_mem hz) (forall_vecCons (h.nat_mem he) (forall_vecCons (h.nat_mem hi) forall_vecEmpty))))) hXY a
    (h.Vs_sub _ ha)
  change a ∈ app j Y ↔ ValNest (app j (Vs κ)) a (app j i) (app j z) (app j e) at this
  rw [this, h.map_nat hz, h.map_nat he, h.map_nat hi]
  have hv : ∀ {a i}, a ∈ Vs l → app a i ∈ Vs l := fun ha => app_mem_Vs hl ha
  exact ⟨fun ⟨v, _, h1, w, _, h2, h3⟩ => ⟨v, h1 ▸ hv ha, h1, w, h2 ▸ hv (h1 ▸ hv ha), h2, h3⟩,
    fun ⟨v, h0, h1, w, h2, h3, h4⟩ => ⟨v, h.Vs_sub _ h0, h1, w, h.Vs_sub _ h2, h3, h4⟩⟩

theorem mem_fun {f : V} (hf : IsFunc f (Vs κ) (Vs κ)) : f ∈ Vs μ :=
  isTrans_mem_Vs h.card.1.1 hf.1 (prod_mem_Vs h.card.1.1 h.Vsκ_mem h.Vsκ_mem)

theorem map_isFunc {f : V} (hf : IsFunc f (Vs κ) (Vs κ)) : IsFunc (app j f) (app j (Vs κ)) (app j (Vs κ)) :=
  h.d0 (P := fun _ c => IsFunc (c 0) (c 1) (c 1)) (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ![f, Vs κ]
    (forall_vecCons (h.mem_fun hf) (forall_vecCons h.Vsκ_mem forall_vecEmpty)) hf

theorem mem_iff_valSub {f Y a : V} (hf : f ∈ Vs μ) (hY : Y ∈ power (Vs κ)) (hXY : ∀ u, u ∈ Vs κ → (u ∈ Y ↔ ValSub (Vs κ) f u ∅ (succ ∅)))
    (ha : a ∈ Vs l) : a ∈ app j Y ↔ ValSub (app j (Vs κ)) (app j f) a ∅ (succ ∅) := by
  have h3 := h.d0 (P := fun _ c => ∀ u, u ∈ c 0 → (u ∈ c 1 ↔ ValSub (c 0) (c 4) u (c 2) (c 3)))
    (.defines (.valSub ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) ![Vs κ, Y, ∅, succ ∅, f]
    (forall_vecCons h.Vsκ_mem (forall_vecCons (h.pow_mem hY) (forall_vecCons (h.nat_mem empty_mem_omega) (forall_vecCons (h.nat_mem one_mem_omega) (forall_vecCons hf forall_vecEmpty))))) hXY a (h.Vs_sub _ ha)
  change a ∈ app j Y ↔ ValSub (app j (Vs κ)) (app j f) a (app j ∅) (app j (succ ∅)) at h3
  rwa [h.map_nat empty_mem_omega, h.map_nat one_mem_omega] at h3

theorem mem_iff_valApp {f Y a : V} (hf : f ∈ Vs μ) (hY : Y ∈ power (Vs κ)) (hXY : ∀ u, u ∈ Vs κ → (u ∈ Y ↔ ValApp (Vs κ) f u ∅ (succ ∅)))
    (ha : a ∈ Vs l) : a ∈ app j Y ↔ ValApp (app j (Vs κ)) (app j f) a ∅ (succ ∅) := by
  have h3 := h.d0 (P := fun _ c => ∀ u, u ∈ c 0 → (u ∈ c 1 ↔ ValApp (c 0) (c 4) u (c 2) (c 3)))
    (.defines (.valApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) ![Vs κ, Y, ∅, succ ∅, f]
    (forall_vecCons h.Vsκ_mem (forall_vecCons (h.pow_mem hY) (forall_vecCons (h.nat_mem empty_mem_omega) (forall_vecCons (h.nat_mem one_mem_omega) (forall_vecCons hf forall_vecEmpty))))) hXY a (h.Vs_sub _ ha)
  change a ∈ app j Y ↔ ValApp (app j (Vs κ)) (app j f) a (app j ∅) (app j (succ ∅)) at h3
  rwa [h.map_nat empty_mem_omega, h.map_nat one_mem_omega] at h3

theorem extNorm {W : V} (hl : IsLim l) (hl' : OmCl (Vs l)) : ExtNorm W ∅ (succ ∅) (extOf j κ l) (power (Vs κ)) (Vs κ) (Vs l) := by
  intro f _ hf Y hY hXY a ha h2
  have := h.isZT
  rw [mem_app_extOf hY ha, h.mem_iff_valSub (h.mem_fun hf) hY hXY ha] at h2
  obtain ⟨v, hv, h4, h5⟩ := h2
  have htr : IsTrans (app j (Vs κ)) := h.emb.isTrans_app h.isTrans_Vs h.trans h.Vsκ_mem (SetModel.isTrans_Vs h.lim.1)
  have hvl : v ∈ Vs l := h4 ▸ app_mem_Vs hl ha
  have hw : app (app j f) v ∈ Vs l :=
    isTrans_mem_Vs hl (fun t ht => h5 t (htr _ ((h.map_isFunc hf).app_mem hv) t ht) ht) (app_mem_Vs (x := succ ∅) hl ha)
  have hp : tw v (app (app j f) v) ∈ Vs l := hl' _ (isFunc_tw hvl hw)
  refine ⟨_, hp, ⟨v, hvl, (app_tw_zero _ _).symm, h4⟩, fun Z hZ hZ' => ?_⟩
  rw [mem_app_extOf hZ hp, h.mem_iff_valApp (h.mem_fun hf) hZ hZ' hp]
  exact ⟨v, hv, (app_tw_zero _ _).symm, _, h.Vs_sub _ hw, rfl, (app_tw_one _ _).symm⟩

theorem extTr : ExtTr (extOf j κ l) (power (Vs κ)) (Vs κ) (Vs l) := by
  intro Y hY hXY a ha
  rw [mem_app_extOf hY ha]
  exact h.d0 (P := fun _ c => ∀ u, u ∈ c 0 → (u ∈ c 1 ↔ ∀ x, x ∈ u → ∀ y, y ∈ x → y ∈ u)) (by prove_d0) ![Vs κ, Y]
    (forall_vecCons h.Vsκ_mem (forall_vecCons (h.pow_mem hY) forall_vecEmpty)) hXY a (h.Vs_sub _ ha)

/-- The extender of a strong embedding, with the support `V_l`. -/
theorem isExtender {W : V} (hl : IsLim l) (hl' : OmCl (Vs l)) (hW : power (Vs l) ∈ W) :
    IsExtender W (extOf j κ l) (power (Vs κ)) (Vs κ) (Vs l) := by
  refine ⟨⟨_, hW, (isFn_lam _).isFunc fun X hX => ?_, fun Y hY a ha => mem_power.1 hY a ha⟩, fun X hX => mem_power.1 hX, fun a ha => ?_,
    h.extCompl, h.extInter, h.extProj hl, h.extMem, h.extEq hl, h.extNest hl, h.extPt, h.extNorm hl hl', h.extTr⟩
  · rw [app_lam hX]; exact mem_power.2 fun a ha => (mem_inter.1 ha).2
  · exact (mem_app_extOf (mem_power.2 (Subset.refl _)) ha).2 (h.Vs_sub _ ha)

end StrongEmb

end Strong

end SetModel
