module

public import UltimateL.Basic.Determinacy.Models
public import UltimateL.Basic.SetTheory.Mostowski
public import UltimateL.Basic.UniversallyBaire.CountableSystem

/-!
# The ultrapower of a model by an extender

Let `M` be a set model and `E` an extender on the family `P` of the subsets of `B` in `M`, with the support `C`; the extender need not belong
to `M`. A function `f ∈ M` with domain `B` and an element `a ∈ C` represent an element of the ultrapower.

* `Al E P a p`: the property `p` holds for almost all `u ∈ B` with respect to the ultrafilter of `a`.
* `UltCtx.al_app`: the ultrafilter of `a(i)` is the image of the ultrafilter of `a` under `u ↦ u(i)`.
* `IsUlt E P B C M N v`: `N` is transitive, and `v(f, a)` is the element of `N` that `f` and `a` represent.
* `UltCtx.exists_isUlt`: the ultrapower exists; it is well-founded because `E` is countably complete.

## References

* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### Finite sequences as sequences of length `ω` -/

/-- The sequence of length `ω` with the first values `c 0, …, c (k - 1)`, and the other values `∅`. -/
noncomputable def vc {k : ℕ} (c : Fin k → V) : V := lam omega (app (sq c))

theorem exists_bound {V : Type u} [L.Structure V] [IsZF V] : ∀ {k : ℕ} (c : Fin k → V), ∃ X : V, ∀ i, c i ∈ X
  | 0, _ => ⟨(∅ : V), fun i => i.elim0⟩
  | k + 1, c => by
    obtain ⟨X, hX⟩ := exists_bound fun i : Fin k => c i.castSucc
    refine ⟨X ∪ upair (c (Fin.last k)) (c (Fin.last k)), fun i => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · exact mem_union.2 (.inl (hX i))

theorem app_vc {k : ℕ} (c : Fin k → V) (i : Fin k) : app (vc c) (num i) = c i := by
  obtain ⟨X, hX⟩ := exists_bound c
  rw [vc, app_lam (num_mem_omega _), app_sq hX]

theorem isFunc_vc {k : ℕ} {c : Fin k → V} {X : V} (hX : ∀ i, c i ∈ X) (h0 : ∅ ∈ X) : IsFunc (vc c) omega X := (isFn_lam _).isFunc fun i hi => by
  rw [app_lam hi]
  have h1 := isFunc_sq hX
  by_cases h : i ∈ (num k : V)
  · exact h1.app_mem h
  · rwa [show app (sq c) i = ∅ from eq_empty_iff.2 fun z hz => by
      obtain ⟨y, hy, -⟩ := mem_app.1 hz
      exact h (opair_mem_prod.1 (h1.1 _ hy)).1]

/-! ### The ultrafilters of an extender -/

/-- The property `p` holds for almost all elements of `B`, for the ultrafilter that `a` generates. -/
def Al (E P a : V) (p : V → Prop) : Prop := ∃ X, X ∈ P ∧ a ∈ app E X ∧ ∀ u, u ∈ X → p u

theorem DP.al {f g h : (Fin n → V) → V} {p : (Fin n → V) → V → Prop} (hf : DT f) (hg : DT g) (hh : DT h)
    (hp : DP fun c : Fin (n + 1) → V => p (Fin.init c) (c (Fin.last n))) : DP fun c => Al (f c) (g c) (h c) (p c) := by
  have hp' : DP fun c : Fin (n + 2) → V => p (Fin.init (Fin.init c)) (c (Fin.last _)) :=
    (hp.subst (t := Fin.snoc (fun i c => c i.castSucc.castSucc) fun c => c (Fin.last _)) (Fin.lastCases (by simpa using DT.var _) fun i => by
      simpa using DT.var _)).congr fun c => by
        refine iff_of_eq (congrArg₂ p (funext fun i => ?_) ?_) <;> simp [Fin.init]
  unfold SetModel.Al; prove_def

theorem Al.mono {E P a : V} {p q : V → Prop} (h : Al E P a p) (h' : ∀ u, p u → q u) : Al E P a q :=
  let ⟨X, h1, h2, h3⟩ := h; ⟨X, h1, h2, fun u hu => h' u (h3 u hu)⟩

/-- A set model `M`, an extender `E` on the subsets of `B` that belong to `M`, and its support `C`. The set `W` bounds the quantifiers in the
axioms of the extender. -/
structure UltCtx (M W E P B C : V) : Prop where
  mdl : IsMdl M
  B_mem : B ∈ M
  mem_P : ∀ X, X ∈ P ↔ X ∈ M ∧ X ⊆ B
  ext : IsExtender W E P B C
  seqW : ∀ F, IsFunc F omega P → F ∈ W
  funW : ∀ f, f ∈ M → IsFunc f B B → f ∈ W
  empty_mem : ∅ ∈ B
  transB : IsTrans B
  transC : IsTrans C
  sub : B ⊆ C
  omB : OmCl B
  omC : OmCl C
  appB : ∀ u, u ∈ B → ∀ i, app u i ∈ B
  appC : ∀ a, a ∈ C → ∀ i, app a i ∈ C
  codes : Vs omega ∈ B
  fullB : ∀ u, u ∈ B → ∀ y, y ∈ M → y ⊆ u → y ∈ B
  tcC : ∀ a, a ∈ C → ∃ t, t ∈ C ∧ a ∈ t ∧ IsTrans t

namespace UltCtx

variable {M W E P B C : V} (h : UltCtx M W E P B C)

include h

theorem empty_memC : ∅ ∈ C := h.sub _ h.empty_mem

theorem twB {x y : V} (hx : x ∈ B) (hy : y ∈ B) : tw x y ∈ B := h.omB _ (isFunc_tw hx hy)

theorem twC {x y : V} (hx : x ∈ C) (hy : y ∈ C) : tw x y ∈ C := h.omC _ (isFunc_tw hx hy)

theorem vcC {k : ℕ} {c : Fin k → V} (hc : ∀ i, c i ∈ C) : vc c ∈ C := h.omC _ (isFunc_vc hc h.empty_memC)

theorem B_mem_P : B ∈ P := (h.mem_P B).2 ⟨h.B_mem, Subset.refl B⟩

theorem mem_M {u : V} (hu : u ∈ B) : u ∈ M := h.mdl.trans _ h.B_mem _ hu

theorem nat_mem {i : V} (hi : i ∈ (omega : V)) : i ∈ M := by
  obtain ⟨Q, hQ, -⟩ := h.mdl.lvl _ h.B_mem
  exact h.mdl.trans _ hQ.mem _ (hQ.nat_mem hi)

theorem omega_mem : omega ∈ M := by
  obtain ⟨Q, hQ, -⟩ := h.mdl.lvl _ h.B_mem
  exact h.mdl.trans _ hQ.mem _ hQ.nat

/-- A subset of `B` that is defined by a bounded formula. -/
theorem sep_mem {k : ℕ} {p : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop} (hp : D0 p) {c : Fin k → V} (hc : ∀ i, c i ∈ M) :
    sep B (fun x => p ⟨V⟩ (Fin.snoc c x)) ∈ P ∧ ∀ u, u ∈ sep B (fun x => p ⟨V⟩ (Fin.snoc c x)) ↔ u ∈ B ∧ p ⟨V⟩ (Fin.snoc c u) :=
  ⟨(h.mem_P _).2 ⟨h.mdl.sep_mem hp hc h.B_mem, fun _ hu => ((mem_sep (hp.dp_snoc c)).1 hu).1⟩, fun _ => mem_sep (hp.dp_snoc c)⟩

section

variable {a : V} (ha : a ∈ C)

include ha

theorem al_mem : Al E P a fun u => u ∈ B := ⟨B, h.B_mem_P, h.ext.2.2.1 a ha, fun _ h => h⟩

theorem al_iff {X : V} (hX : X ∈ P) : Al E P a (fun u => u ∈ X) ↔ a ∈ app E X := by
  refine ⟨fun ⟨Y, hY, h1, h2⟩ => ?_, fun h1 => ⟨X, hX, h1, fun _ h => h⟩⟩
  have hF : IsFunc (tw Y Y) omega P := isFunc_tw hY hY
  have hv : ∀ i, i ∈ (omega : V) → app (tw Y Y) i = Y := fun i hi => by
    by_cases h0 : i = ∅
    · rw [h0, app_tw_zero]
    · exact app_tw_of_ne hi h0
  refine h.ext.2.2.2.2.1 _ (h.seqW _ hF) hF X hX (fun u _ h3 => h2 u ?_) a ha fun i hi => ⟨Y, hY, (hv i hi).symm, h1⟩
  have := h3 ∅ empty_mem_omega
  rwa [hv _ empty_mem_omega] at this

theorem al_em {k : ℕ} {p : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop} (hp : D0 p) {c : Fin k → V} (hc : ∀ i, c i ∈ M) :
    Al E P a (fun u => p ⟨V⟩ (Fin.snoc c u)) ∨ Al E P a fun u => ¬ p ⟨V⟩ (Fin.snoc c u) := by
  obtain ⟨h1, h2⟩ := h.sep_mem hp hc
  obtain ⟨h3, h4⟩ := h.sep_mem hp.not hc
  by_cases h5 : a ∈ app E (sep B fun x => p ⟨V⟩ (Fin.snoc c x))
  · exact .inl ⟨_, h1, h5, fun u hu => ((h2 u).1 hu).2⟩
  · refine .inr ⟨_, h3, (h.ext.2.2.2.1 _ h1 _ h3 (fun u hu => ?_) a ha).2 h5, fun u hu => ((h4 u).1 hu).2⟩
    rw [h4, h2]; tauto

theorem al_exists {p : V → Prop} (h1 : Al E P a p) : ∃ u, u ∈ B ∧ p u := by
  obtain ⟨X, hX, h2, h3⟩ := h1
  have hXB := ((h.mem_P X).1 hX).2
  by_contra hcon
  push Not at hcon
  refine (h.ext.2.2.2.1 X hX B h.B_mem_P (fun u hu => iff_of_true hu fun h4 => hcon u hu (h3 u h4)) a ha).1 (h.ext.2.2.1 a ha) h2

/-- The ultrafilter of `a(i)` is the image of the ultrafilter of `a` under `u ↦ u(i)`. -/
theorem al_app {i : V} (hi : i ∈ (omega : V)) {p : V → Prop} : Al E P (app a i) p ↔ Al E P a fun u => p (app u i) := by
  have hiM := h.nat_mem hi
  constructor
  · rintro ⟨X, hX, h1, h2⟩
    obtain ⟨h3, h4⟩ := h.sep_mem (p := fun _ c => ∃ v, v ∈ c 0 ∧ v = app (c 2) (c 1)) (by prove_d0) (c := ![X, i])
      (forall_vecCons ((h.mem_P X).1 hX).1 (forall_vecCons hiM forall_vecEmpty))
    refine ⟨_, h3, (h.ext.2.2.2.2.2.1 i hi X hX _ h3 (fun u hu => (h4 u).trans (and_iff_right hu)) a ha).2 h1, fun u hu => ?_⟩
    obtain ⟨-, v, hv, h5⟩ := (h4 u).1 hu
    change v ∈ X at hv
    change v = app u i at h5
    exact h5 ▸ h2 v hv
  · rintro ⟨X, hX, h1, h2⟩
    obtain ⟨hXM, hXB⟩ := (h.mem_P X).1 hX
    obtain ⟨h3, h4⟩ := h.sep_mem (p := fun _ c => ∃ v, v ∈ c 0 ∧ c 2 = app v (c 1)) (by prove_d0) (c := ![X, i])
      (forall_vecCons hXM (forall_vecCons hiM forall_vecEmpty))
    refine ⟨_, h3, ?_, fun u hu => ?_⟩
    · obtain ⟨h5, h6⟩ := h.sep_mem (p := fun _ c => ∃ v, v ∈ c 0 ∧ v = app (c 2) (c 1)) (by prove_d0) (c := ![_, i])
        (forall_vecCons ((h.mem_P _).1 h3).1 (forall_vecCons hiM forall_vecEmpty))
      refine (h.ext.2.2.2.2.2.1 i hi _ h3 _ h5 (fun u hu => (h6 u).trans (and_iff_right hu)) a ha).1 ((h.al_iff ha h5).1 ⟨X, hX, h1, fun u hu => ?_⟩)
      have hu' := hXB u hu
      exact (h6 u).2 ⟨hu', _, (h4 _).2 ⟨h.appB u hu' i, u, hu, rfl⟩, rfl⟩
    · obtain ⟨-, v, hv, h5⟩ := (h4 u).1 hu
      change v ∈ X at hv
      change u = app v i at h5
      exact h5 ▸ h2 v hv

theorem al_nest {i m k : V} (hi : i ∈ (omega : V)) (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) (h1 : app (app a i) m = app a k) :
    Al E P a fun u => app (app u i) m = app u k := by
  obtain ⟨h3, h4⟩ := h.sep_mem (p := fun _ c => ValNest (c 0) (c 4) (c 1) (c 2) (c 3))
    (.valNest ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![B, m, i, k])
    (forall_vecCons h.B_mem (forall_vecCons (h.nat_mem hm) (forall_vecCons (h.nat_mem hi) (forall_vecCons (h.nat_mem hk) forall_vecEmpty))))
  refine ⟨_, h3, (h.ext.2.2.2.2.2.2.2.2.1 m hm i hi k hk _ h3 (fun u hu => (h4 u).trans (and_iff_right hu)) a ha).2
    ⟨_, h.appC a ha i, rfl, _, h.appC _ (h.appC a ha i) m, rfl, h1⟩, fun u hu => ?_⟩
  obtain ⟨-, v, -, h5, w, -, h6, h7⟩ := (h4 u).1 hu
  change v = app u i at h5
  change w = app v m at h6
  change w = app u k at h7
  rw [← h5, ← h6, h7]

end

end UltCtx

/-! ### The ultrapower -/

/-- `f` and `a` represent an element of the element that `g` and `b` represent. -/
def UMem (E P f a g b : V) : Prop := Al E P (tw a b) fun u => app f (app u ∅) ∈ app g (app u (succ ∅))

/-- `f` and `a` represent the same element as `g` and `b`. -/
def UEq (E P f a g b : V) : Prop := Al E P (tw a b) fun u => app f (app u ∅) = app g (app u (succ ∅))

@[defn] protected theorem DP.uMem {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) : DP fun c => UMem (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  unfold SetModel.UMem; exact .al h₁ h₂ (by prove_def) (by prove_def)

@[defn] protected theorem DP.uEq {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) : DP fun c => UEq (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  unfold SetModel.UEq; exact .al h₁ h₂ (by prove_def) (by prove_def)

/-- The functions in `M` with domain `B`. -/
noncomputable def Fun (M B : V) : V := sep M fun f => IsFn f B

theorem mem_Fun {M B f : V} : f ∈ Fun M B ↔ f ∈ M ∧ IsFn f B := mem_sep

@[defn] protected theorem DT.Fun {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => Fun (f c) (g c) := by
  unfold SetModel.Fun; prove_def

/-- `N` is the transitive collapse of the ultrapower of `M` by `E`, and `v(f, a)` is the element of `N` that `f` and `a` represent. -/
structure IsUlt (E P B C M N v : V) : Prop where
  trans : IsTrans N
  func : IsFunc v (prod (Fun M B) C) N
  surj : ∀ x, x ∈ N → ∃ f, f ∈ Fun M B ∧ ∃ a, a ∈ C ∧ x = app v (opair f a)
  mem_iff : ∀ f, f ∈ Fun M B → ∀ a, a ∈ C → ∀ g, g ∈ Fun M B → ∀ b, b ∈ C → (app v (opair f a) ∈ app v (opair g b) ↔ UMem E P f a g b)
  eq_iff : ∀ f, f ∈ Fun M B → ∀ a, a ∈ C → ∀ g, g ∈ Fun M B → ∀ b, b ∈ C → (app v (opair f a) = app v (opair g b) ↔ UEq E P f a g b)

theorem isUlt_iff {E P B C M N v : V} : IsUlt E P B C M N v ↔ IsTrans N ∧ IsFunc v (prod (Fun M B) C) N ∧
    (∀ x, x ∈ N → ∃ f, f ∈ Fun M B ∧ ∃ a, a ∈ C ∧ x = app v (opair f a)) ∧
    (∀ f, f ∈ Fun M B → ∀ a, a ∈ C → ∀ g, g ∈ Fun M B → ∀ b, b ∈ C → (app v (opair f a) ∈ app v (opair g b) ↔ UMem E P f a g b)) ∧
    ∀ f, f ∈ Fun M B → ∀ a, a ∈ C → ∀ g, g ∈ Fun M B → ∀ b, b ∈ C → (app v (opair f a) = app v (opair g b) ↔ UEq E P f a g b) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

@[defn] protected theorem DP.isUlt {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) (h₇ : DT f₇) : DP fun c => IsUlt (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) :=
  (by prove_def : DP fun c => _).congr fun _ => isUlt_iff

end ZF

section ZFC

variable [IsZFC V]

namespace UltCtx

variable {M W E P B C : V} (h : UltCtx M W E P B C)

include h

section

variable {a : V} (ha : a ∈ C)

include ha

/-- Countably many properties that hold almost everywhere hold together almost everywhere. -/
theorem al_nat {p : V → V → Prop} (hp : DP fun c : Fin 2 → V => p (c 0) (c 1)) (h1 : ∀ i, i ∈ (omega : V) → Al E P a (p i)) :
    Al E P a fun u => ∀ i, i ∈ (omega : V) → p i u := by
  have hp' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => p (f c) (g c) := fun hf hg => DP.comp₂ hp hf hg
  obtain ⟨F, hF, hF'⟩ := exists_fn (R := fun i X => X ∈ P ∧ a ∈ app E X ∧ ∀ u, u ∈ X → p i u) omega h1
  have hFP : IsFunc F omega P := hF.isFunc fun i hi => (hF' i hi).1
  have hFM : F ∈ M := h.mdl.omCl _ (hF.isFunc fun i hi => ((h.mem_P _).1 (hF' i hi).1).1)
  obtain ⟨h2, h3⟩ := h.sep_mem (p := fun _ c => ∀ i, i ∈ c 1 → c 2 ∈ app (c 0) i) (by prove_d0) (c := ![F, omega])
    (forall_vecCons hFM (forall_vecCons h.omega_mem forall_vecEmpty))
  refine ⟨_, h2, h.ext.2.2.2.2.1 F (h.seqW _ hFP) hFP _ h2 (fun u hu h4 => (h3 u).2 ⟨hu, h4⟩) a ha fun i hi => ⟨_, (hF' i hi).1, rfl, (hF' i hi).2.1⟩,
    fun u hu i hi => (hF' i hi).2.2 u (((h3 u).1 hu).2 i hi)⟩

theorem al_and {p q : V → Prop} (h1 : Al E P a p) (h2 : Al E P a q) : Al E P a fun u => p u ∧ q u := by
  obtain ⟨X, hX, h3, h4⟩ := h1
  obtain ⟨Y, hY, h5, h6⟩ := h2
  refine (h.al_nat ha (p := fun i u => u ∈ app (tw X Y) i) (by prove_def) fun i hi => ?_).mono fun u hu =>
    ⟨h4 u (by have := hu ∅ empty_mem_omega; rwa [app_tw_zero] at this), h6 u (by have := hu _ one_mem_omega; rwa [app_tw_one] at this)⟩
  by_cases h0 : i = ∅
  · subst h0; exact ⟨X, hX, h3, fun u hu => by rwa [app_tw_zero]⟩
  · exact ⟨Y, hY, h5, fun u hu => by rwa [app_tw_of_ne hi h0]⟩

theorem not_al_and_not {p : V → Prop} (h1 : Al E P a p) (h2 : Al E P a fun u => ¬ p u) : False :=
  let ⟨_, _, h3, h4⟩ := h.al_exists ha (h.al_and ha h1 h2); h4 h3

theorem al_mem_iff {i k : V} (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) : Al E P a (fun u => app u i ∈ app u k) ↔ app a i ∈ app a k := by
  obtain ⟨h3, h4⟩ := h.sep_mem (p := fun _ c => app (c 2) (c 0) ∈ app (c 2) (c 1)) (by prove_d0) (c := ![i, k])
    (forall_vecCons (h.nat_mem hi) (forall_vecCons (h.nat_mem hk) forall_vecEmpty))
  rw [← h.ext.2.2.2.2.2.2.1 i hi k hk _ h3 (fun u hu => (h4 u).trans (and_iff_right hu)) a ha, ← h.al_iff ha h3]
  exact ⟨fun h1 => (h.al_and ha (h.al_mem ha) h1).mono fun u hu => (h4 u).2 hu, fun h1 => h1.mono fun u hu => ((h4 u).1 hu).2⟩

end

end UltCtx

namespace UltCtx

variable {M W E P B C : V} (h : UltCtx M W E P B C)

include h

/-- Coordinates with the same values give the same ultrafilter on pairs. -/
theorem al_pair {e e' i k i' k' : V} (he : e ∈ C) (he' : e' ∈ C) (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) (hi' : i' ∈ (omega : V))
    (hk' : k' ∈ (omega : V)) (h1 : app e i = app e' i') (h2 : app e k = app e' k') {q : V → V → Prop}
    (hq : Al E P e fun u => q (app u i) (app u k)) : Al E P e' fun u => q (app u i') (app u k') := by
  have hz : vc ![e, e', app e i, app e k] ∈ C := h.vcC (forall_vecCons he (forall_vecCons he' (forall_vecCons (h.appC e he i)
    (forall_vecCons (h.appC e he k) forall_vecEmpty))))
  have hn : ∀ j : ℕ, (num j : V) ∈ (omega : V) := num_mem_omega
  have z0 : app (vc ![e, e', app e i, app e k]) (num 0) = e := app_vc ![e, e', app e i, app e k] 0
  have z1 : app (vc ![e, e', app e i, app e k]) (num 1) = e' := app_vc ![e, e', app e i, app e k] 1
  have z2 : app (vc ![e, e', app e i, app e k]) (num 2) = app e i := app_vc ![e, e', app e i, app e k] 2
  have z3 : app (vc ![e, e', app e i, app e k]) (num 3) = app e k := app_vc ![e, e', app e i, app e k] 3
  generalize vc ![e, e', app e i, app e k] = z at hz z0 z1 z2 z3
  rw [← z0, h.al_app hz (hn 0)] at hq
  rw [← z1, h.al_app hz (hn 1)]
  have h3 := h.al_nest hz (hn 0) hi (hn 2) (by rw [z0, z2])
  have h4 := h.al_nest hz (hn 0) hk (hn 3) (by rw [z0, z3])
  have h5 := h.al_nest hz (hn 1) hi' (hn 2) (by rw [z1, z2, h1])
  have h6 := h.al_nest hz (hn 1) hk' (hn 3) (by rw [z1, z3, h2])
  refine (h.al_and hz hq (h.al_and hz (h.al_and hz h3 h4) (h.al_and hz h5 h6))).mono fun u ⟨h7, ⟨h8, h9⟩, h10, h11⟩ => ?_
  rwa [h10, h11, ← h8, ← h9]

end UltCtx

namespace UltCtx

variable {M W E P B C : V} (h : UltCtx M W E P B C)

include h

section

variable {f a g b : V}

/-- The membership relation can be tested with any element of `C` that has the coordinates `a` and `b`. -/
theorem uMem_iff (ha : a ∈ C) (hb : b ∈ C) {e i k : V} (he : e ∈ C) (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) (h1 : app e i = a)
    (h2 : app e k = b) : UMem E P f a g b ↔ Al E P e fun u => app f (app u i) ∈ app g (app u k) :=
  ⟨h.al_pair (h.twC ha hb) he empty_mem_omega one_mem_omega hi hk (by rw [app_tw_zero, h1]) (by rw [app_tw_one, h2]) (q := fun v w => app f v ∈ app g w),
    h.al_pair he (h.twC ha hb) hi hk empty_mem_omega one_mem_omega (by rw [app_tw_zero, h1]) (by rw [app_tw_one, h2])
      (q := fun v w => app f v ∈ app g w)⟩

theorem uEq_iff (ha : a ∈ C) (hb : b ∈ C) {e i k : V} (he : e ∈ C) (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) (h1 : app e i = a)
    (h2 : app e k = b) : UEq E P f a g b ↔ Al E P e fun u => app f (app u i) = app g (app u k) :=
  ⟨h.al_pair (h.twC ha hb) he empty_mem_omega one_mem_omega hi hk (by rw [app_tw_zero, h1]) (by rw [app_tw_one, h2]) (q := fun v w => app f v = app g w),
    h.al_pair he (h.twC ha hb) hi hk empty_mem_omega one_mem_omega (by rw [app_tw_zero, h1]) (by rw [app_tw_one, h2])
      (q := fun v w => app f v = app g w)⟩

theorem em_mem (hf : f ∈ M) (hg : g ∈ M) {e i k : V} (he : e ∈ C) (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    Al E P e (fun u => app f (app u i) ∈ app g (app u k)) ∨ Al E P e fun u => app f (app u i) ∉ app g (app u k) := by
  have h1 := h.al_em he (p := fun _ c => ∃ v, v ∈ c 0 ∧ v = app (c 5) (c 3) ∧ ∃ w, w ∈ c 0 ∧ w = app (c 5) (c 4) ∧ app (c 1) v ∈ app (c 2) w)
    (.bex ⟨_, fun _ _ => rfl⟩ (.and (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.bex ⟨_, fun _ _ => rfl⟩
      (.and (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
        (.appMemApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))) (c := ![B, f, g, i, k])
    (forall_vecCons h.B_mem (forall_vecCons hf (forall_vecCons hg (forall_vecCons (h.nat_mem hi) (forall_vecCons (h.nat_mem hk) forall_vecEmpty)))))
  have key : ∀ u, u ∈ B → ((∃ v, v ∈ B ∧ v = app u i ∧ ∃ w, w ∈ B ∧ w = app u k ∧ app f v ∈ app g w) ↔ app f (app u i) ∈ app g (app u k)) :=
    fun u hu => ⟨fun ⟨_, _, e1, _, _, e2, h2⟩ => e1 ▸ e2 ▸ h2, fun h2 => ⟨_, h.appB u hu i, rfl, _, h.appB u hu k, rfl, h2⟩⟩
  refine h1.imp (fun h1 => (h.al_and he (h.al_mem he) h1).mono fun u hu => (key u hu.1).1 hu.2)
    fun h1 => (h.al_and he (h.al_mem he) h1).mono fun u (hu : _ ∧ ¬ _) h2 => hu.2 ((key u hu.1).2 h2)

theorem uMem_congr_left (ha : a ∈ C) (hb : b ∈ C) {d e : V} (he : e ∈ C) (h1 : UEq E P f a d e) (h2 : UMem E P f a g b) : UMem E P d e g b := by
  have hz := h.vcC (c := ![a, b, e]) (forall_vecCons ha (forall_vecCons hb (forall_vecCons he forall_vecEmpty)))
  have hn : ∀ j : ℕ, (num j : V) ∈ (omega : V) := num_mem_omega
  rw [h.uEq_iff ha he hz (hn 0) (hn 2) (app_vc _ 0) (app_vc _ 2)] at h1
  rw [h.uMem_iff ha hb hz (hn 0) (hn 1) (app_vc _ 0) (app_vc _ 1)] at h2
  rw [h.uMem_iff he hb hz (hn 2) (hn 1) (app_vc _ 2) (app_vc _ 1)]
  exact (h.al_and hz h1 h2).mono fun u ⟨h3, h4⟩ => h3 ▸ h4

theorem uMem_congr_right (ha : a ∈ C) (hb : b ∈ C) {d e : V} (he : e ∈ C) (h1 : UEq E P g b d e) (h2 : UMem E P f a g b) : UMem E P f a d e := by
  have hz := h.vcC (c := ![a, b, e]) (forall_vecCons ha (forall_vecCons hb (forall_vecCons he forall_vecEmpty)))
  have hn : ∀ j : ℕ, (num j : V) ∈ (omega : V) := num_mem_omega
  rw [h.uEq_iff hb he hz (hn 1) (hn 2) (app_vc _ 1) (app_vc _ 2)] at h1
  rw [h.uMem_iff ha hb hz (hn 0) (hn 1) (app_vc _ 0) (app_vc _ 1)] at h2
  rw [h.uMem_iff ha he hz (hn 0) (hn 2) (app_vc _ 0) (app_vc _ 2)]
  exact (h.al_and hz h1 h2).mono fun u ⟨h3, h4⟩ => h3 ▸ h4

theorem uEq_symm (ha : a ∈ C) (hb : b ∈ C) (h1 : UEq E P f a g b) : UEq E P g b f a := by
  rw [h.uEq_iff hb ha (h.twC ha hb) one_mem_omega empty_mem_omega (app_tw_one _ _) (app_tw_zero _ _)]
  exact h1.mono fun u h2 => h2.symm

/-- If `f` and `a` do not represent the same element as `g` and `b`, then some element distinguishes them. -/
theorem exists_diff (hf : f ∈ Fun M B) (ha : a ∈ C) (hg : g ∈ Fun M B) (hb : b ∈ C) (h1 : ¬ UEq E P f a g b) :
    ∃ d, d ∈ Fun M B ∧ ∃ e, e ∈ C ∧ ((UMem E P d e f a ∧ ¬ UMem E P d e g b) ∨ (UMem E P d e g b ∧ ¬ UMem E P d e f a)) := by
  obtain ⟨hfM, hfB⟩ := mem_Fun.1 hf
  obtain ⟨hgM, hgB⟩ := mem_Fun.1 hg
  have hab := h.twC ha hb
  have h0 := h.nat_mem empty_mem_omega
  have h1' := h.nat_mem one_mem_omega
  obtain ⟨Q, hQ, hBQ, hfgQ⟩ := h.mdl.exists_lvl ![f, g] (forall_vecCons hfM (forall_vecCons hgM forall_vecEmpty)) B h.B_mem
  have hfQ : f ∈ Q := hfgQ 0
  have hgQ : g ∈ Q := hfgQ 1
  have hval : ∀ {f x t : V}, f ∈ Q → x ∈ B → t ∈ app f x → t ∈ Q := fun hf hx ht => hQ.trans _ (hQ.app_mem hf (hQ.trans _ hBQ _ hx)) _ ht
  -- a function that chooses an element of the difference
  have key : ∀ {f g i k : V}, f ∈ M → g ∈ M → f ∈ Q → i ∈ (omega : V) → k ∈ (omega : V) → ∃ d, d ∈ Fun M B ∧ ∀ u, u ∈ B →
      (∃ t, t ∈ app f (app u i) ∧ t ∉ app g (app u k)) → app d u ∈ app f (app u i) ∧ app d u ∉ app g (app u k) := by
    intro f g i k hf hg hfQ hi hk
    obtain ⟨d, hd, hd1, hd2⟩ := h.mdl.exists_fun (c := ![B, f, g, i, k, Q]) (a := B) (b := Q)
      (R := fun _ c => ∀ v, v ∈ c 0 → v = app (c 6) (c 3) → ∀ w, w ∈ c 0 → w = app (c 6) (c 4) →
        (∃ t, t ∈ c 5 ∧ (t ∈ app (c 1) v ∧ ¬ t ∈ app (c 2) w)) → c 7 ∈ app (c 1) v ∧ ¬ c 7 ∈ app (c 2) w)
      (.ball ⟨_, fun _ _ => rfl⟩ (.imp (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.ball ⟨_, fun _ _ => rfl⟩
        (.imp (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.imp (.bex ⟨_, fun _ _ => rfl⟩
          (.and (.memApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.not (.memApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))
          (.and (.memApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.not (.memApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))))
      (forall_vecCons h.B_mem (forall_vecCons hf (forall_vecCons hg (forall_vecCons (h.nat_mem hi) (forall_vecCons (h.nat_mem hk)
        (forall_vecCons hQ.mem forall_vecEmpty)))))) h.B_mem hQ.mem fun u hu => by
          by_cases h2 : ∃ t, t ∈ app f (app u i) ∧ t ∉ app g (app u k)
          · obtain ⟨t, ht, ht'⟩ := h2
            refine ⟨t, hval hfQ (h.appB u hu i) ht, ?_⟩
            rintro v - rfl w - rfl -
            exact ⟨ht, ht'⟩
          · refine ⟨∅, hQ.empty_mem, ?_⟩
            rintro v - rfl w - rfl ⟨t, -, ht⟩
            exact (h2 ⟨t, ht⟩).elim
    exact ⟨d, mem_Fun.2 ⟨hd, hd1.isFn⟩, fun u hu ⟨t, ht, ht'⟩ => hd2 u hu _ (h.appB u hu i) rfl _ (h.appB u hu k) rfl
      ⟨t, hval hfQ (h.appB u hu i) ht, ht, ht'⟩⟩
  obtain ⟨d, hd, hd'⟩ := key hfM hgM hfQ empty_mem_omega one_mem_omega
  obtain ⟨d', hdM', hd''⟩ := key hgM hfM hgQ one_mem_omega empty_mem_omega
  have hz := h.vcC (c := ![tw a b, a, b]) (forall_vecCons hab (forall_vecCons ha (forall_vecCons hb forall_vecEmpty)))
  have hn : ∀ j : ℕ, (num j : V) ∈ (omega : V) := num_mem_omega
  have z0 := app_vc ![tw a b, a, b] 0
  have z1 := app_vc ![tw a b, a, b] 1
  have z2 := app_vc ![tw a b, a, b] 2
  generalize vc ![tw a b, a, b] = z at hz z0 z1 z2
  change app z (num 0) = tw a b at z0
  change app z (num 1) = a at z1
  change app z (num 2) = b at z2
  have h3 := h.al_nest hz (hn 0) empty_mem_omega (hn 1) (by rw [z0, z1, app_tw_zero])
  have h4 := h.al_nest hz (hn 0) one_mem_omega (hn 2) (by rw [z0, z2, app_tw_one])
  by_contra hcon
  push Not at hcon
  refine h1 ((h.uEq_iff ha hb hz (hn 1) (hn 2) z1 z2).2 ?_)
  obtain ⟨h5, -⟩ := hcon d hd _ hab
  obtain ⟨-, h6⟩ := hcon d' hdM' _ hab
  rw [h.uMem_iff hab ha hz (hn 0) (hn 1) z0 z1, h.uMem_iff hab hb hz (hn 0) (hn 2) z0 z2] at h5 h6
  have h5' : Al E P z fun u => ¬ (app d (app u (num 0)) ∈ app f (app u (num 1)) ∧ app d (app u (num 0)) ∉ app g (app u (num 2))) := by
    rcases h.em_mem (mem_Fun.1 hd).1 hfM hz (hn 0) (hn 1) with h7 | h7
    · exact (h5 h7).mono fun u h8 h9 => h9.2 h8
    · exact h7.mono fun u h8 h9 => h8 h9.1
  have h6' : Al E P z fun u => ¬ (app d' (app u (num 0)) ∈ app g (app u (num 2)) ∧ app d' (app u (num 0)) ∉ app f (app u (num 1))) := by
    rcases h.em_mem (mem_Fun.1 hdM').1 hgM hz (hn 0) (hn 2) with h7 | h7
    · exact (h6 h7).mono fun u h8 h9 => h9.2 h8
    · exact h7.mono fun u h8 h9 => h8 h9.1
  refine (h.al_and hz (h.al_and hz (h.al_mem hz) (h.al_and hz h3 h4)) (h.al_and hz h5' h6')).mono fun u ⟨⟨h7, h8, h9⟩, h10, h11⟩ => ?_
  have hu := h.appB u h7 (num 0)
  have h12 := hd' _ hu
  have h13 := hd'' _ hu
  rw [h8, h9] at h12 h13
  exact SetModel.ext fun t => ⟨fun ht => by_contra fun ht' => h10 (h12 ⟨t, ht, ht'⟩), fun ht => by_contra fun ht' => h11 (h13 ⟨t, ht, ht'⟩)⟩

end

end UltCtx

namespace UltCtx

variable {M W E P B C : V} (h : UltCtx M W E P B C)

include h

/-- The membership relation of the ultrapower is well-founded. -/
theorem wf {D : V} (hD : D ⊆ prod (Fun M B) C) (hD0 : ∃ x, x ∈ D) :
    ∃ x, x ∈ D ∧ ∀ y, y ∈ D → ¬ UMem E P (pfst y) (psnd y) (pfst x) (psnd x) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀⟩ := hD0
  obtain ⟨s, hs, -, hs'⟩ := exists_dc (S := D) (R := fun _ x y => UMem E P (pfst y) (psnd y) (pfst x) (psnd x)) (by prove_def) hx₀ fun _ _ => hcon
  have hsD : ∀ i, i ∈ (omega : V) → pfst (app s i) ∈ Fun M B ∧ psnd (app s i) ∈ C := fun i hi => by
    obtain ⟨f, a, hf, ha, h1⟩ := mem_prod.1 (hD _ (hs.app_mem hi))
    rw [h1, pfst_opair, psnd_opair]; exact ⟨hf, ha⟩
  let e : V := lam omega fun i => psnd (app s i)
  have he' : ∀ i, i ∈ (omega : V) → app e i = psnd (app s i) := fun i hi => app_lam hi
  have he : e ∈ C := h.omC _ ((isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact (hsD i hi).2)
  obtain ⟨u, -, hu⟩ := h.al_exists he (h.al_nat he (p := fun i u => app (pfst (app s (succ i))) (app u (succ i)) ∈ app (pfst (app s i)) (app u i))
    (by prove_def) fun i hi => (h.uMem_iff (hsD _ (succ_mem_omega hi)).2 (hsD i hi).2 he (succ_mem_omega hi) hi (he' _ (succ_mem_omega hi)) (he' i hi)).1
      (hs' i hi))
  exact not_descending_from (F := fun i => app (pfst (app s i)) (app u i)) (by prove_def) empty_mem_omega fun i hi _ => hu i hi

/-- The ultrapower of a model by an extender exists. -/
theorem exists_isUlt : ∃ N v, IsUlt E P B C M N v := by
  let S : V := prod (Fun M B) C
  obtain ⟨c, hc⟩ := exists_collapse (S := S) (R := fun y x => UMem E P (pfst y) (psnd y) (pfst x) (psnd x)) (by prove_def) fun D hD hD0 => h.wf hD hD0
  have hS : ∀ {f a}, f ∈ Fun M B → a ∈ C → opair f a ∈ S := fun hf ha => opair_mem_prod.2 ⟨hf, ha⟩
  have hc' : ∀ {f a}, f ∈ Fun M B → a ∈ C → ∀ z, z ∈ app c (opair f a) ↔ ∃ d, d ∈ Fun M B ∧ ∃ e, e ∈ C ∧ UMem E P d e f a ∧ z = app c (opair d e) :=
    fun {f a} hf ha z => by
      rw [hc _ (hS hf ha)]
      constructor
      · rintro ⟨y, hy, h1, rfl⟩
        obtain ⟨d, e, hd, he, rfl⟩ := mem_prod.1 hy
        simp only [pfst_opair, psnd_opair] at h1
        exact ⟨d, hd, e, he, h1, rfl⟩
      · rintro ⟨d, hd, e, he, h1, rfl⟩
        exact ⟨_, hS hd he, by simpa using h1, rfl⟩
  have heq : ∀ x, ∀ f, f ∈ Fun M B → ∀ a, a ∈ C → x = app c (opair f a) → ∀ g, g ∈ Fun M B → ∀ b, b ∈ C →
      app c (opair f a) = app c (opair g b) → UEq E P f a g b := fun x => by
    refine mem_induction (P := fun x => ∀ f, f ∈ Fun M B → ∀ a, a ∈ C → x = app c (opair f a) → ∀ g, g ∈ Fun M B → ∀ b, b ∈ C →
      app c (opair f a) = app c (opair g b) → UEq E P f a g b) (by prove_def) (fun x ih f hf a ha hx g hg b hb h1 => ?_) x
    by_contra hcon
    obtain ⟨d, hd, e, he, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h.exists_diff hf ha hg hb hcon
    · have h4 := (hc' hf ha _).2 ⟨d, hd, e, he, h2, rfl⟩
      obtain ⟨d', hd', e', he', h5, h6⟩ := (hc' hg hb _).1 (h1 ▸ h4)
      exact h3 (h.uMem_congr_left he' hb he (h.uEq_symm he he' (ih _ (hx ▸ h4) d hd e he rfl d' hd' e' he' h6)) h5)
    · have h4 := (hc' hg hb _).2 ⟨d, hd, e, he, h2, rfl⟩
      rw [← h1] at h4
      obtain ⟨d', hd', e', he', h5, h6⟩ := (hc' hf ha _).1 h4
      exact h3 (h.uMem_congr_left he' ha he (h.uEq_symm he he' (ih _ (hx ▸ h4) d hd e he rfl d' hd' e' he' h6)) h5)
  have hN : ∀ x, x ∈ repl S (app c) ↔ ∃ f, f ∈ Fun M B ∧ ∃ a, a ∈ C ∧ x = app c (opair f a) := fun x => by
    rw [mem_repl]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨f, a, hf, ha, rfl⟩ := mem_prod.1 hy
      exact ⟨f, hf, a, ha, rfl⟩
    · rintro ⟨f, hf, a, ha, rfl⟩
      exact ⟨_, hS hf ha, rfl⟩
  have hv : ∀ {f a}, f ∈ Fun M B → a ∈ C → app (lam S (app c)) (opair f a) = app c (opair f a) := fun hf ha => app_lam (hS hf ha)
  refine ⟨repl S (app c), lam S (app c), fun x hx z hz => ?_, (isFn_lam _).isFunc fun x hx => ?_, fun x hx => ?_, fun f hf a ha g hg b hb => ?_,
    fun f hf a ha g hg b hb => ?_⟩
  · obtain ⟨f, hf, a, ha, rfl⟩ := (hN x).1 hx
    obtain ⟨d, hd, e, he, -, rfl⟩ := (hc' hf ha z).1 hz
    exact (hN _).2 ⟨d, hd, e, he, rfl⟩
  · rw [app_lam hx]; exact (mem_repl).2 ⟨x, hx, rfl⟩
  · obtain ⟨f, hf, a, ha, rfl⟩ := (hN x).1 hx
    exact ⟨f, hf, a, ha, (hv hf ha).symm⟩
  · rw [hv hf ha, hv hg hb, hc' hg hb]
    constructor
    · rintro ⟨d, hd, e, he, h1, h2⟩
      exact h.uMem_congr_left he hb ha (h.uEq_symm ha he (heq _ f hf a ha rfl d hd e he h2)) h1
    · exact fun h1 => ⟨f, hf, a, ha, h1, rfl⟩
  · rw [hv hf ha, hv hg hb]
    refine ⟨heq _ f hf a ha rfl g hg b hb, fun h1 => SetModel.ext fun z => ?_⟩
    rw [hc' hf ha, hc' hg hb]
    refine exists_congr fun d => and_congr_right fun hd => exists_congr fun e => and_congr_right fun he => and_congr_left fun _ => ?_
    exact ⟨h.uMem_congr_right he ha hb h1, h.uMem_congr_right he hb ha (h.uEq_symm ha hb h1)⟩

end UltCtx

end ZFC

end SetModel
