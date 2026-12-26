module

public import UltimateL.Basic.SetTheory.LevyLevels
public import UltimateL.Basic.Determinacy.Lipschitz
public import UltimateL.Basic.Determinacy.RealFormulas
public import UltimateL.Basic.OrdinalDefinability.Defs

/-!
# Models coded by sets of reals

A set `E` of reals gives the relation `jn a b ∈ E` on the reals. This module gives a real formula `ψ(x)` with a predicate for `E` that says: `E` codes a transitive set `N`, and in `N` the
real `x` is defined, from ordinals, in a level `L_β(P)` of the constructible hierarchy over a closed family `P` of sets of reals.

* `LvDat P β α ξ m x`: the real `x` is the element of `L_β(P)` that the triple `(α, ξ, m)` defines in it (`odc ∅ α ξ m`), and `P` is a closed family. It has at most one solution `x`
  (`LvDat.unique`), one formula defines it in all models of ZF (`UP.lvDat`), and it is absolute between models with the same reals (`EndEmb.lvDat_iff`).
* `datFormula`: a formula of set theory for "`LvDat P β α ξ m x` has a solution `(P, β, α, ξ, m)`" that is correct in transitive sets that contain all reals (`lvDat_of_rIn`), and true in the transitive sets that
  contain some witness (`LvDat.exists_rIn`). The sets need not be models of ZF.
* `IsCoded E x`: the clauses of the formula `ψ`. `codedFormula` is the real formula `ψ`, and `real_codedFormula` its meaning.
* `IsCoded.exists_dat`, `exists_dat_of_codedFormula`: soundness. If `ψ(x)` is true for `E`, then `LvDat P β α ξ m x` for some family `P` that `E` and a real code (`codedFam E p`).
* `IsCollE.isCoded`: if a function on the reals maps the relation `jn a b ∈ E` to membership in a transitive set `N`, the reals `cnum m` and `crl y` to `m` and `y`, and `datFormula` is true for `x` in `N`, then
  `IsCoded E x`.

Reference: Goldberg and Hathaway, *On `(Σ²₁)^{uB}` absoluteness between V and HOD* (arXiv:2505.01393), Section 9, where the levels are those of `L(B, ℝ)` for a set `B` of reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Reals that are defined in a level of a hierarchy -/

/-- One formula defines the function `odc ∅` in all models of ZF. -/
theorem exists_odFormula : ∃ φ : L.BoundedFormula Empty 4, ∀ (A : ZModel.{u}) (c : Fin 4 → A), c 0 = odc ∅ (c 1) (c 2) (c 3) ↔ φ.Realize Empty.elim c :=
  (by prove_up : UP fun A (c : Fin 4 → A) => c 0 = odc ∅ (c 1) (c 2) (c 3))

/-- A formula that defines the function `odc ∅` in all models of ZF. -/
noncomputable def odFormula : L.BoundedFormula Empty 4 := exists_odFormula.{u}.choose

section Dat

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

theorem realize_odFormula {y α ξ m : V} : odFormula.{u}.Realize Empty.elim ![y, α, ξ, m] ↔ y = odc ∅ α ξ m := (exists_odFormula.{u}.choose_spec ⟨V⟩ ![y, α, ξ, m]).symm

/-- In the level `L_β(P)` of the hierarchy over the closed family `P`, the set `x` is the one that the triple `(α, ξ, m)` defines. -/
def LvDat (P β α ξ m x : V) : Prop :=
  IsClFam P ∧ IsOrd β ∧ α ∈ β ∧ ξ ∈ β ∧ m ∈ (omega : V) ∧ x ∈ Lv P β ∧ ∀ y, y ∈ Lv P β → (y = x ↔ RIn (Lv P β) odFormula.{u} ![y, α, ξ, m])

theorem LvDat.unique {P β α ξ m x x' : V} (h : LvDat P β α ξ m x) (h' : LvDat P β α ξ m x') : x = x' :=
  (h'.2.2.2.2.2.2 x h.2.2.2.2.2.1).2 ((h.2.2.2.2.2.2 x h.2.2.2.2.2.1).1 rfl)

/-- The conditions of `LvDat`, with a set `R` in place of the set of reals and a coding `T` of the initial segments of the elements of `R`. -/
def LvDatIn (R T P β α ξ m x : V) : Prop :=
  (IsFunc T R R ∧ ∀ z, z ∈ R → ∀ z', z' ∈ R → ∀ k, k ∈ (omega : V) → ∀ k', k' ∈ (omega : V) →
    (app (app T z) k = app (app T z') k' ↔ k = k' ∧ rst z (succ k) = rst z' (succ k'))) ∧
  ((∀ B, B ∈ P → B ⊆ R) ∧ R ∈ P ∧ (∀ B, B ∈ P → ∃ C, C ∈ P ∧ ∀ z, z ∈ R → (z ∈ C ↔ z ∉ B)) ∧
    ∀ B, B ∈ P → ∀ y, y ∈ R → ∃ C, C ∈ P ∧ ∀ z, z ∈ R → (z ∈ C ↔ lip T y z ∈ B)) ∧
  IsOrd β ∧ α ∈ β ∧ ξ ∈ β ∧ m ∈ (omega : V) ∧ x ∈ Lv P β ∧ ∀ y, y ∈ Lv P β → (y = x ↔ RIn (Lv P β) odFormula.{u} ![y, α, ξ, m])

theorem lvDatIn_iff {T P β α ξ m x : V} : LvDatIn (Rl V) T P β α ξ m x ↔ IsSegC T ∧ LvDat P β α ξ m x := by
  have h1 : (IsFunc T (Rl V) (Rl V) ∧ ∀ z, z ∈ Rl V → ∀ z', z' ∈ Rl V → ∀ k, k ∈ (omega : V) → ∀ k', k' ∈ (omega : V) →
      (app (app T z) k = app (app T z') k' ↔ k = k' ∧ rst z (succ k) = rst z' (succ k'))) ↔ IsSegC T :=
    and_congr_right fun _ => ⟨fun h z z' k k' hz hz' hk hk' => h z hz z' hz' k hk k' hk', fun h z hz z' hz' k hk k' hk' => h z z' k k' hz hz' hk hk'⟩
  rw [LvDatIn, h1, LvDat]
  refine and_congr_right fun hT => and_congr_left fun _ => ?_
  rw [hT.isClFam_iff]
  refine and_congr_right fun h2 => and_congr_right fun _ => and_congr (forall₂_congr fun B hB => ?_) ⟨fun h B y hB hy => h B hB y hy, fun h B hB y hy => h B y hB hy⟩
  constructor
  · rintro ⟨C, hC, h⟩
    rwa [show Rl V \ B = C from SetModel.ext fun z => ?_]
    rw [mem_sdiff]
    exact ⟨fun hz => (h z hz.1).2 hz.2, fun hz => ⟨h2 C hC z hz, (h z (h2 C hC z hz)).1 hz⟩⟩
  · exact fun h => ⟨_, h, fun z hz => by rw [mem_sdiff]; exact and_iff_right hz⟩

end Dat

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem S1T.rst (hf : S1T f) (hg : S1T g) : S1T fun A c => rst (f A c) (g A c) := by
  have hf1 := hf.comp_init
  have hf2 := hf1.comp_init
  have hg1 := hg.comp_init
  have h : S1T fun A c => SetModel.sep (f A c) fun p => ∃ x, x ∈ g A c ∧ ∃ y, y ∈ SetModel.sUnion (SetModel.sUnion (f A c)) ∧ p = SetModel.opair x y := by prove_s1
  refine h.congr fun A c => SetModel.ext fun p => ?_
  rw [SetModel.rst, mem_sep, mem_sep]
  refine and_congr_right fun hp => exists_congr fun x => and_congr_right fun _ => exists_congr fun y => ⟨?_, And.right⟩
  rintro rfl; exact ⟨mem_sUnion_sUnion_right hp, rfl⟩

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.rst ?_ ?_)

theorem S1T.lip (hf : S1T f) (hg : S1T g) (hh : S1T h) : S1T fun A c => lip (f A c) (g A c) (h A c) := by
  have hf1 := hf.comp_init
  have hg1 := hg.comp_init
  have hh1 := hh.comp_init
  unfold SetModel.lip; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.lip ?_ ?_ ?_)

theorem D1.rIn₄ {φ : L.BoundedFormula Empty 4} {N t₀ t₁ t₂ t₃ : ∀ A : ZModel.{u}, (Fin n → A) → A} (hN : S1T N) (h₀ : S1T t₀) (h₁ : S1T t₁) (h₂ : S1T t₂) (h₃ : S1T t₃) :
    D1 fun A c => RIn (N A c) φ ![t₀ A c, t₁ A c, t₂ A c, t₃ A c] :=
  (D1.rIn φ hN (t := ![t₀, t₁, t₂, t₃]) fun i => by fin_cases i <;> assumption).congr fun A c =>
    iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.rIn₄ ?_ ?_ ?_ ?_ ?_)

theorem D1.datIn : D1 fun (A : ZModel.{u}) (c : Fin 8 → A) => LvDatIn (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) := by
  unfold LvDatIn; prove_s1

end Uniform

theorem rIn_and {V : Type u} [L.Structure V] {n : ℕ} {N : V} {φ ψ : L.BoundedFormula Empty n} {c : Fin n → V} : RIn N (φ ⊓ ψ) c ↔ RIn N φ c ∧ RIn N ψ c := by
  change ((RIn N φ c → RIn N ψ c → False) → False) ↔ _
  tauto

theorem D0.setOfFunctions : D0 fun (A : ZModel.{u}) (c : Fin 5 → A) => IsFunc (c 4) (c 3) (c 3) → c 4 ∈ c 2 :=
  .imp (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)

theorem S1.dat : S1 fun (A : ZModel.{u}) (c : Fin 4 → A) => (c 3 = omega ∧ (∀ y, y ∈ c 2 → IsFunc y (c 3) (c 3)) ∧ c 0 ∈ c 2) ∧
    ∃ T β α ξ m, LvDatIn (c 2) T (c 1) β α ξ m (c 0) := by
  refine S1.and (D1.pos (by prove_s1)) (.ex (.ex (.ex (.ex (.ex ?_)))))
  exact (D1.datIn.pos.rename ![2, 4, 1, 5, 6, 7, 8, 0]).congr fun _ _ => Iff.rfl

/-- A formula `χ(x)` that says that `x` is a real for which `LvDat P β α ξ m x` has a solution. It is correct in the transitive sets that contain all reals, although they need not be
models of ZF; and if there is a solution, then `χ(x)` is true in the transitive sets that contain some witness. -/
theorem exists_datFormula : ∃ χ : L.BoundedFormula Empty 1,
    (∀ (A : ZModel.{u}) (N x : A), IsTrans N → Rl A ⊆ N → x ∈ N → RIn N χ ![x] → x ∈ Rl A ∧ ∃ P, P ∈ N ∧ ∃ β α ξ m, LvDat P β α ξ m x) ∧
    ∀ (A : ZModel.{u}) (x P β α ξ m : A), x ∈ Rl A → LvDat P β α ξ m x → ∃ t, ∀ N, IsTrans N → t ∈ N → RIn N χ ![x] := by
  obtain ⟨φ₁, -, -, h1, h2⟩ := S1.dat.{u}.exists_rIn
  obtain ⟨φ₂, hφ₂, h3⟩ := D0.setOfFunctions.{u}
  have hs : ∀ {A : ZModel.{u}} {a b c d : A} {N : A}, a ∈ N → b ∈ N → c ∈ N → d ∈ N → ∀ i, (![a, b, c, d] : Fin 4 → A) i ∈ N := fun ha hb hc hd i => by fin_cases i <;> assumption
  have hs' : ∀ {A : ZModel.{u}} {a b c d e : A} {N : A}, a ∈ N → b ∈ N → c ∈ N → d ∈ N → e ∈ N → ∀ i, (![a, b, c, d, e] : Fin 5 → A) i ∈ N := fun ha hb hc hd he i => by
    fin_cases i <;> assumption
  have e1 : ∀ {A : ZModel.{u}} {a b c d : A}, (Fin.snoc (Fin.snoc (Fin.snoc ![a] b) c) d : Fin 4 → A) = ![a, b, c, d] := fun {A a b c d} => funext fun i => by fin_cases i <;> rfl
  have e2 : ∀ {A : ZModel.{u}} {a b c d e : A}, (Fin.snoc ![a, b, c, d] e : Fin 5 → A) = ![a, b, c, d, e] := fun {A a b c d e} => funext fun i => by fin_cases i <;> rfl
  have key : ∀ (A : ZModel.{u}) (N x : A), RIn N (∃' ∃' ∃' (φ₁ ⊓ ∀' φ₂)) ![x] ↔ ∃ P, P ∈ N ∧ ∃ R, R ∈ N ∧ ∃ w, w ∈ N ∧ RIn N φ₁ ![x, P, R, w] ∧ ∀ y, y ∈ N → RIn N φ₂ ![x, P, R, w, y] := fun A N x => by
    simp only [rIn_ex, rIn_and, e1]
    refine exists_congr fun P => and_congr_right fun _ => exists_congr fun R => and_congr_right fun _ => exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact forall₂_congr fun y _ => by rw [e2]
  refine ⟨∃' ∃' ∃' (φ₁ ⊓ ∀' φ₂), fun A N x hN hR hx h => ?_, fun A x P β α ξ m hx h => ?_⟩
  · obtain ⟨P, hP, R, hRN, w, hw, h4, h5⟩ := (key A N x).1 h
    obtain ⟨⟨h6, h7, h8⟩, T, β, α, ξ, m, h9⟩ := h1 A N _ hN (hs hx hP hRN hw) h4
    change w = omega at h6
    change ∀ y, y ∈ R → IsFunc y w w at h7
    subst h6
    have h10 : R = Rl A := SetModel.ext fun y => ⟨fun hy => mem_Rl.2 (h7 y hy), fun hy => ?_⟩
    · subst h10
      exact ⟨h8, P, hP, β, α, ξ, m, (lvDatIn_iff.1 h9).2⟩
    · exact (h3 A _).2 ((rIn_iff_of_delta0 hN hφ₂ (hs' hx hP hRN hw (hR y hy))).1 (h5 y (hR y hy))) (mem_Rl.1 hy)
  · obtain ⟨t, ht⟩ := h2 A ![x, P, Rl A, omega] ⟨⟨rfl, fun y hy => mem_Rl.1 hy, hx⟩, sgc A, β, α, ξ, m, lvDatIn_iff.2 ⟨isSegC_sgc, h⟩⟩
    refine ⟨opair (opair t P) (opair (Rl A) omega), fun N hN h4 => (key A N x).2 ?_⟩
    have h5 : ∀ a b, opair a b ∈ N → a ∈ N ∧ b ∈ N := fun a b hab =>
      ⟨hN _ (hN _ hab (upair a a) (by simp [opair])) a (by simp), hN _ (hN _ hab (upair a b) (by simp [opair])) b (by simp)⟩
    obtain ⟨h6, h7⟩ := h5 _ _ h4
    obtain ⟨htN, hPN⟩ := h5 _ _ h6
    obtain ⟨hRN, hωN⟩ := h5 _ _ h7
    have hxN := hN _ hRN x hx
    refine ⟨P, hPN, Rl A, hRN, omega, hωN, ht N hN (hs hxN hPN hRN hωN) htN, fun y hy => (rIn_iff_of_delta0 hN hφ₂ (hs' hxN hPN hRN hωN hy)).2 ((h3 A _).1 fun h => mem_Rl.2 h)⟩

/-- A formula `χ(x)` that says that `LvDat P β α ξ m x` has a solution, as in `exists_datFormula`. -/
noncomputable def datFormula : L.BoundedFormula Empty 1 := exists_datFormula.{u}.choose

section Dat

variable {V : Type u} [L.Structure V] [IsZF V] {N x P β α ξ m : V}

theorem lvDat_of_rIn (hN : IsTrans N) (hR : Rl V ⊆ N) (hx : x ∈ N) (h : RIn N datFormula.{u} ![x]) : x ∈ Rl V ∧ ∃ P, P ∈ N ∧ ∃ β α ξ m, LvDat P β α ξ m x :=
  exists_datFormula.{u}.choose_spec.1 ⟨V⟩ N x hN hR hx h

theorem LvDat.exists_rIn (h : LvDat P β α ξ m x) (hx : x ∈ Rl V) : ∃ t, ∀ N, IsTrans N → t ∈ N → RIn N datFormula.{u} ![x] :=
  exists_datFormula.{u}.choose_spec.2 ⟨V⟩ x P β α ξ m hx h

end Dat

@[defnu] protected theorem UP.lvDat {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UP fun A c => LvDat (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  have h : ∀ {n : ℕ} {N t₀ t₁ t₂ t₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT N → UT t₀ → UT t₁ → UT t₂ → UT t₃ → UP fun A c => RIn (N A c) odFormula.{u} ![t₀ A c, t₁ A c, t₂ A c, t₃ A c] :=
    fun hN h₀ h₁ h₂ h₃ => (UP.subst (D1.rIn₄ (φ := odFormula.{u}) (.var (0 : Fin 5)) (.var 1) (.var 2) (.var 3) (.var 4)).pos.up (t := ![_, _, _, _, _]) fun i => by
      fin_cases i <;> assumption)
  unfold LvDat
  refine .and (by prove_up) (.and (by prove_up) (.and (by prove_up) (.and (by prove_up) (.and (by prove_up) (.and (by prove_up) (.all (.imp (by prove_up) (.iff (by prove_up) ?_))))))))
  exact h (.Lv h₁.comp_init h₂.comp_init) (.var _) h₃.comp_init h₄.comp_init h₅.comp_init

@[defn] protected theorem DP.lvDat {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) : DP fun c => LvDat (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) :=
  (((by prove_up : UP fun (A : ZModel.{u}) (c : Fin 6 → A) => LvDat (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)).dp ⟨V⟩).subst (t := ![f₁, f₂, f₃, f₄, f₅, f₆]) fun i => by
    fin_cases i <;> assumption)

/-- The relation `LvDat` is absolute between models of ZF with the same reals. -/
theorem EndEmb.lvDat_iff {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) (hR : e (Rl W) = Rl U) {P β α ξ m x : W} :
    LvDat (e P) (e β) (e α) (e ξ) (e m) (e x) ↔ LvDat P β α ξ m x := by
  unfold LvDat
  rw [e.isClFam_iff hR, e.isOrd_iff, e.mem_iff, e.mem_iff, ← e.map_omega, e.mem_iff, ← e.map_Lv, e.mem_iff, e.forall_mem]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall₂_congr fun y _ => iff_congr e.eq_iff ?_
  refine Iff.trans (iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))) (D0.endEmb (D0.rIn odFormula.{u} (f := fun _ c => c 0) (t := fun i _ c => c i.succ) ⟨_, fun _ _ => rfl⟩
    fun _ => ⟨_, fun _ _ => rfl⟩) e ![Lv P β, y, α, ξ, m])

/-! ### Sets of reals that code transitive sets -/

section Coded

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The same reals are below `a` and `b` in the relation `jn x y ∈ E`. -/
def EqE (E a b : V) : Prop := ∀ d, d ∈ Rl V → (jn d a ∈ E ↔ jn d b ∈ E)

@[defn] protected theorem DP.eqE {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => EqE (f c) (g c) (h c) := by unfold SetModel.EqE; prove_def

/-- The real `e` codes the unordered pair of the sets that are coded by `a` and `b`. -/
def PairE (E e a b : V) : Prop := ∀ d, d ∈ Rl V → (jn d e ∈ E ↔ EqE E d a ∨ EqE E d b)

@[defn] protected theorem DP.pairE {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => PairE (f c) (g c) (h c) (k c) := by
  unfold SetModel.PairE; prove_def

/-- The real `e` codes the ordered pair of the sets that are coded by `a` and `b`. -/
def OpE (E e a b : V) : Prop := (∃ d, d ∈ Rl V ∧ PairE E d a a ∧ jn d e ∈ E) ∧ (∃ d, d ∈ Rl V ∧ PairE E d a b ∧ jn d e ∈ E) ∧
  ∀ d, d ∈ Rl V → jn d e ∈ E → PairE E d a a ∨ PairE E d a b

@[defn] protected theorem DP.opE {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => OpE (f c) (g c) (h c) (k c) := by
  unfold SetModel.OpE; prove_def

/-- The code of the natural number `m`. -/
noncomputable def cnum (m : V) : V := mk (succ ∅) (cstR m)

/-- The code of the real `y`. -/
noncomputable def crl (y : V) : V := mk ∅ y

@[defn] protected theorem DT.cnum {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cnum (f c) := by unfold SetModel.cnum; prove_def

@[defn] protected theorem DT.crl {f : (Fin n → V) → V} (hf : DT f) : DT fun c => crl (f c) := by unfold SetModel.crl; prove_def

theorem cnum_mem {m : V} (hm : m ∈ (omega : V)) : cnum m ∈ Rl V := mk_mem (succ_mem_omega empty_mem_omega) (cstR_mem hm)

theorem crl_mem {y : V} (hy : y ∈ Rl V) : crl y ∈ Rl V := mk_mem empty_mem_omega hy

/-- The function `f` on the reals maps the relation `jn x y ∈ E` to membership in the transitive set `N`. -/
structure IsCollE (E N f : V) : Prop where
  trans : IsTrans N
  mem : ∀ x, x ∈ Rl V → app f x ∈ N
  surj : ∀ y, y ∈ N → ∃ x, x ∈ Rl V ∧ app f x = y
  iff : ∀ x y, x ∈ Rl V → y ∈ Rl V → (jn x y ∈ E ↔ app f x ∈ app f y)

namespace IsCollE

variable {E N f a b e : V} (h : IsCollE E N f)

include h

theorem mem_iff (ha : a ∈ Rl V) {z : V} : z ∈ app f a ↔ ∃ b, b ∈ Rl V ∧ jn b a ∈ E ∧ z = app f b := by
  constructor
  · intro hz
    obtain ⟨b, hb, rfl⟩ := h.surj z (h.trans _ (h.mem a ha) z hz)
    exact ⟨b, hb, (h.iff b a hb ha).2 hz, rfl⟩
  · rintro ⟨b, hb, h1, rfl⟩; exact (h.iff b a hb ha).1 h1

theorem eqE_iff (ha : a ∈ Rl V) (hb : b ∈ Rl V) : EqE E a b ↔ app f a = app f b := by
  constructor
  · intro h1
    refine SetModel.ext fun z => ?_
    rw [h.mem_iff ha, h.mem_iff hb]
    exact exists_congr fun d => and_congr_right fun hd => by rw [h1 d hd]
  · intro h1 d hd
    rw [h.iff d a hd ha, h.iff d b hd hb, h1]

theorem pairE_iff (he : e ∈ Rl V) (ha : a ∈ Rl V) (hb : b ∈ Rl V) : PairE E e a b ↔ app f e = upair (app f a) (app f b) := by
  constructor
  · intro h1
    refine SetModel.ext fun z => ?_
    rw [h.mem_iff he, mem_upair]
    constructor
    · rintro ⟨d, hd, h2, rfl⟩
      exact ((h1 d hd).1 h2).imp (h.eqE_iff hd ha).1 (h.eqE_iff hd hb).1
    · rintro (rfl | rfl)
      · exact ⟨a, ha, (h1 a ha).2 (.inl fun _ _ => Iff.rfl), rfl⟩
      · exact ⟨b, hb, (h1 b hb).2 (.inr fun _ _ => Iff.rfl), rfl⟩
  · intro h1 d hd
    rw [h.iff d e hd he, h1, mem_upair, h.eqE_iff hd ha, h.eqE_iff hd hb]

theorem opE_iff (he : e ∈ Rl V) (ha : a ∈ Rl V) (hb : b ∈ Rl V) : OpE E e a b ↔ app f e = opair (app f a) (app f b) := by
  constructor
  · rintro ⟨⟨d, hd, h1, h2⟩, ⟨d', hd', h1', h2'⟩, h3⟩
    rw [h.pairE_iff hd ha ha] at h1
    rw [h.pairE_iff hd' ha hb] at h1'
    refine SetModel.ext fun z => ?_
    rw [h.mem_iff he, opair, mem_upair]
    constructor
    · rintro ⟨c, hc, h4, rfl⟩
      exact (h3 c hc h4).imp (h.pairE_iff hc ha ha).1 (h.pairE_iff hc ha hb).1
    · rintro (rfl | rfl)
      · exact ⟨d, hd, h2, h1.symm⟩
      · exact ⟨d', hd', h2', h1'.symm⟩
  · intro h1
    have h2 : ∀ z, z ∈ app f e ↔ z = upair (app f a) (app f a) ∨ z = upair (app f a) (app f b) := fun z => by rw [h1, opair, mem_upair]
    obtain ⟨d, hd, h3, h4⟩ := (h.mem_iff he).1 ((h2 _).2 (.inl rfl))
    obtain ⟨d', hd', h3', h4'⟩ := (h.mem_iff he).1 ((h2 _).2 (.inr rfl))
    refine ⟨⟨d, hd, (h.pairE_iff hd ha ha).2 h4.symm, h3⟩, ⟨d', hd', (h.pairE_iff hd' ha hb).2 h4'.symm, h3'⟩, fun c hc h5 => ?_⟩
    exact ((h2 _).1 ((h.iff c e hc he).1 h5)).imp (h.pairE_iff hc ha ha).2 (h.pairE_iff hc ha hb).2

theorem real_tr (φ : L.BoundedFormula Empty n) {c : Fin n → V} (hc : ∀ i, c i ∈ Rl V) : (RF.tr φ).Real E c ↔ RIn N φ fun i => app f (c i) :=
  RF.real_tr h.trans h.mem h.surj h.iff φ hc

end IsCollE

/-- The set `E` of reals codes a transitive set in which the real `x` satisfies `datFormula`: the relation `jn x y ∈ E` has no descending sequence and only depends on the elements of the sets that are coded,
the reals `cnum m` and `crl y` code the natural number `m` and the real `y`, and the translation of the formula is true for `crl x`. -/
def IsCoded (E x : V) : Prop :=
  (¬ ∃ z, z ∈ Rl V ∧ ∀ m, m ∈ (omega : V) → jn (sc z (succ m)) (sc z m) ∈ E) ∧
  (∀ a, a ∈ Rl V → ∀ a', a' ∈ Rl V → ∀ b, b ∈ Rl V → EqE E a a' → jn a b ∈ E → jn a' b ∈ E) ∧
  (∀ a, a ∈ Rl V → jn a (cnum ∅) ∉ E) ∧
  (∀ m, m ∈ (omega : V) → ∀ a, a ∈ Rl V → (jn a (cnum (succ m)) ∈ E ↔ jn a (cnum m) ∈ E ∨ EqE E a (cnum m))) ∧
  (∀ m, m ∈ (omega : V) → ∀ k, k ∈ (omega : V) → ∃ a, a ∈ Rl V ∧ OpE E a (cnum m) (cnum k)) ∧
  (∀ y, y ∈ Rl V → ∀ a, a ∈ Rl V → (jn a (crl y) ∈ E ↔ ∃ m, m ∈ (omega : V) ∧ OpE E a (cnum m) (cnum (app y m)))) ∧
  (RF.tr datFormula.{u}).Real E ![crl x]

/-- The set of the sets of reals that are coded by the elements of `p`. -/
noncomputable def codedFam (E p : V) : V := repl (sep (Rl V) fun b => jn b p ∈ E) fun b => sep (Rl V) fun y => jn (crl y) b ∈ E

@[defn] protected theorem DT.codedFam {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => codedFam (f c) (g c) := by unfold SetModel.codedFam; prove_def

namespace IsCollE

variable {E N f x : V} (h : IsCollE E N f)

include h

theorem app_cnum (h3 : ∀ a, a ∈ Rl V → jn a (cnum ∅) ∉ E)
    (h4 : ∀ m, m ∈ (omega : V) → ∀ a, a ∈ Rl V → (jn a (cnum (succ m)) ∈ E ↔ jn a (cnum m) ∈ E ∨ EqE E a (cnum m))) {m : V} (hm : m ∈ (omega : V)) : app f (cnum m) = m := by
  refine omega_induction (P := fun m => app f (cnum m) = m) (by prove_def) ?_ (fun m hm ih => SetModel.ext fun z => ?_) hm
  · refine eq_empty_iff.2 fun z hz => ?_
    obtain ⟨b, hb, h1, -⟩ := (h.mem_iff (cnum_mem empty_mem_omega)).1 hz
    exact h3 b hb h1
  · rw [h.mem_iff (cnum_mem (succ_mem_omega hm)), mem_succ]
    constructor
    · rintro ⟨b, hb, h1, rfl⟩
      rcases (h4 m hm b hb).1 h1 with h2 | h2
      · exact .inl (ih ▸ (h.iff b _ hb (cnum_mem hm)).1 h2)
      · exact .inr (((h.eqE_iff hb (cnum_mem hm)).1 h2).trans ih)
    · rintro (hz | rfl)
      · rw [← ih] at hz
        obtain ⟨b, hb, h1, rfl⟩ := (h.mem_iff (cnum_mem hm)).1 hz
        exact ⟨b, hb, (h4 m hm b hb).2 (.inl h1), rfl⟩
      · exact ⟨_, cnum_mem hm, (h4 z hm _ (cnum_mem hm)).2 (.inr fun _ _ => Iff.rfl), ih.symm⟩

theorem app_crl (h1 : ∀ m, m ∈ (omega : V) → app f (cnum m) = m) (h5 : ∀ m, m ∈ (omega : V) → ∀ k, k ∈ (omega : V) → ∃ a, a ∈ Rl V ∧ OpE E a (cnum m) (cnum k))
    (h6 : ∀ y, y ∈ Rl V → ∀ a, a ∈ Rl V → (jn a (crl y) ∈ E ↔ ∃ m, m ∈ (omega : V) ∧ OpE E a (cnum m) (cnum (app y m)))) {y : V} (hy : y ∈ Rl V) : app f (crl y) = y := by
  have hy' := mem_Rl.1 hy
  have h7 : ∀ {a m k : V}, a ∈ Rl V → m ∈ (omega : V) → k ∈ (omega : V) → (OpE E a (cnum m) (cnum k) ↔ app f a = opair m k) := fun ha hm hk => by
    rw [h.opE_iff ha (cnum_mem hm) (cnum_mem hk), h1 _ hm, h1 _ hk]
  refine SetModel.ext fun z => ?_
  rw [h.mem_iff (crl_mem hy), hy'.isFn.mem_iff]
  constructor
  · rintro ⟨a, ha, h2, rfl⟩
    obtain ⟨m, hm, h3⟩ := (h6 y hy a ha).1 h2
    exact ⟨m, hm, (h7 ha hm (hy'.app_mem hm)).1 h3⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨a, ha, h2⟩ := h5 m hm _ (hy'.app_mem hm)
    exact ⟨a, ha, (h6 y hy a ha).2 ⟨m, hm, h2⟩, ((h7 ha hm (hy'.app_mem hm)).1 h2).symm⟩

/-- If `cnum m` and `crl y` code `m` and `y`, and `datFormula` is true for `x` in the transitive set that `E` codes, then `IsCoded E x`. -/
theorem isCoded (h1 : ∀ m, m ∈ (omega : V) → app f (cnum m) = m) (h2 : ∀ y, y ∈ Rl V → app f (crl y) = y) (hx : x ∈ Rl V) (hχ : RIn N datFormula.{u} ![x]) : IsCoded E x := by
  have h7 : ∀ {a m k : V}, a ∈ Rl V → m ∈ (omega : V) → k ∈ (omega : V) → (OpE E a (cnum m) (cnum k) ↔ app f a = opair m k) := fun ha hm hk => by
    rw [h.opE_iff ha (cnum_mem hm) (cnum_mem hk), h1 _ hm, h1 _ hk]
  have hRN : Rl V ⊆ N := fun y hy => h2 y hy ▸ h.mem _ (crl_mem hy)
  refine ⟨fun ⟨z, hz, h3⟩ => ?_, fun a ha a' ha' b hb h3 h4 => ?_, fun a ha h3 => ?_, fun m hm a ha => ?_, fun m hm k hk => ?_, fun y hy a ha => ?_, ?_⟩
  · refine not_descending (c := f) (f := lam omega (sc z)) fun m hm => ?_
    rw [app_lam (succ_mem_omega hm), app_lam hm]
    exact (h.iff _ _ (sc_mem hz (succ_mem_omega hm)) (sc_mem hz hm)).1 (h3 m hm)
  · rw [h.iff a' b ha' hb, ← (h.eqE_iff ha ha').1 h3]; exact (h.iff a b ha hb).1 h4
  · have := (h.iff _ _ ha (cnum_mem empty_mem_omega)).1 h3
    rw [h1 _ empty_mem_omega] at this; exact notMem_empty _ this
  · rw [h.iff _ _ ha (cnum_mem (succ_mem_omega hm)), h.iff _ _ ha (cnum_mem hm), h.eqE_iff ha (cnum_mem hm), h1 _ (succ_mem_omega hm), h1 _ hm, mem_succ]
  · have h3 : IsFunc (lam omega fun _ : V => k) omega omega := (isFn_lam _).isFunc fun i hi => by rwa [app_lam hi]
    have h4 : opair m k ∈ N := h.trans _ (hRN _ (mem_Rl.2 h3)) _ ((mem_lam).2 ⟨m, hm, rfl⟩)
    obtain ⟨a, ha, h5⟩ := h.surj _ h4
    exact ⟨a, ha, (h7 ha hm hk).2 h5⟩
  · have hy' := mem_Rl.1 hy
    rw [h.iff _ _ ha (crl_mem hy), h2 y hy, hy'.isFn.mem_iff]
    exact exists_congr fun m => and_congr_right fun hm => (h7 ha hm (hy'.app_mem hm)).symm
  · refine (h.real_tr _ fun i => ?_).2 ?_
    · fin_cases i; exact crl_mem hx
    · rwa [show (fun i => app f ((![crl x] : Fin 1 → V) i)) = ![x] from funext fun i => by fin_cases i; exact h2 x hx]

end IsCollE

end Coded

section Soundness

variable {V : Type u} [L.Structure V] [IsZFC V] {E x : V}

/-- The relation of a set `E` with `IsCoded E x` collapses to membership in a transitive set. -/
theorem IsCoded.exists_isCollE (h : IsCoded E x) : ∃ N f, IsCollE E N f := by
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨c, hc⟩ := exists_collapse (S := Rl V) (R := fun a b => jn a b ∈ E) (by prove_def) fun B hB ⟨x₀, hx₀⟩ => by
    by_contra hcon
    push Not at hcon
    obtain ⟨f, hf, -, h3⟩ := exists_dc (S := B) (R := fun _ a b => jn b a ∈ E) (by prove_def) hx₀ fun _ _ a ha => hcon a ha
    have hf' : IsFunc f omega (Rl V) := hf.isFn.isFunc fun m hm => hB _ (hf.app_mem hm)
    obtain ⟨z, hz, h4⟩ := exists_sc hf'
    exact h1 ⟨z, hz, fun m hm => by rw [h4 _ (succ_mem_omega hm), h4 _ hm]; exact h3 m hm⟩
  have h3 : ∀ u a b, a ∈ Rl V → b ∈ Rl V → app c a = u → app c b = u → EqE E a b := fun u => by
    refine mem_induction (P := fun u => ∀ a b, a ∈ Rl V → b ∈ Rl V → app c a = u → app c b = u → EqE E a b) (by prove_def) (fun u ih a b ha hb hau hbu => ?_) u
    have key : ∀ a b, a ∈ Rl V → b ∈ Rl V → app c a = u → app c b = u → ∀ d, d ∈ Rl V → jn d a ∈ E → jn d b ∈ E := fun a b ha hb hau hbu d hd h4 => by
      have h5 : app c d ∈ u := hau ▸ (hc a ha _).2 ⟨d, hd, h4, rfl⟩
      obtain ⟨d', hd', h6, h7⟩ := (hc b hb _).1 (hbu ▸ h5)
      exact h2 d' hd' d hd b hb (ih _ h5 d' d hd' hd h7.symm rfl) h6
    exact fun d hd => ⟨key a b ha hb hau hbu d hd, key b a hb ha hbu hau d hd⟩
  refine ⟨repl (Rl V) (app c), c, fun y hy z hz => ?_, fun a ha => mem_repl_of_mem ha, fun y hy => ?_, fun a b ha hb => ⟨fun h4 => (hc b hb _).2 ⟨a, ha, h4, rfl⟩, fun h4 => ?_⟩⟩
  · obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hy
    obtain ⟨b, hb, -, rfl⟩ := (hc a ha z).1 hz
    exact mem_repl_of_mem hb
  · obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hy
    exact ⟨a, ha, rfl⟩
  · obtain ⟨d, hd, h5, h6⟩ := (hc b hb _).1 h4
    exact h2 d hd a ha b hb (h3 _ d a hd ha rfl h6) h5

/-- **Soundness.** If `E` codes a transitive set in which the real `x` satisfies `datFormula`, then `x` is defined in a level of the hierarchy over a closed family, and
the family is the set of the sets of reals that are coded by the elements of a real `p`. -/
theorem IsCoded.exists_dat (h : IsCoded E x) (hx : x ∈ Rl V) : ∃ p, p ∈ Rl V ∧ ∃ β α ξ m, LvDat (codedFam E p) β α ξ m x := by
  obtain ⟨N, f, hf⟩ := h.exists_isCollE
  obtain ⟨-, -, h3, h4, h5, h6, h7⟩ := h
  have hn := fun m hm => hf.app_cnum h3 h4 (m := m) hm
  have hr := fun y hy => hf.app_crl hn h5 h6 (y := y) hy
  have hRN : Rl V ⊆ N := fun y hy => hr y hy ▸ hf.mem _ (crl_mem hy)
  have h8 := (hf.real_tr _ fun i => by fin_cases i; exact crl_mem hx).1 h7
  rw [show (fun i => app f ((![crl x] : Fin 1 → V) i)) = ![x] from funext fun i => by fin_cases i; exact hr x hx] at h8
  obtain ⟨-, P, hP, β, α, ξ, m, h9⟩ := lvDat_of_rIn hf.trans hRN (hRN x hx) h8
  obtain ⟨p, hp, rfl⟩ := hf.surj P hP
  refine ⟨p, hp, β, α, ξ, m, ?_⟩
  have h10 : ∀ b, b ∈ Rl V → jn b p ∈ E → app f b = sep (Rl V) fun y => jn (crl y) b ∈ E := fun b hb h11 => SetModel.ext fun z => by
    have h12 := h9.1.sub _ ((hf.iff b p hb hp).1 h11)
    rw [mem_sep]
    constructor
    · intro hz
      have hzR := h12 z hz
      exact ⟨hzR, (hf.iff _ b (crl_mem hzR) hb).2 (by rwa [hr z hzR])⟩
    · rintro ⟨hzR, h13⟩
      have := (hf.iff _ b (crl_mem hzR) hb).1 h13
      rwa [hr z hzR] at this
  rwa [show codedFam E p = app f p from ?_]
  refine SetModel.ext fun z => ?_
  rw [codedFam, mem_repl, hf.mem_iff hp]
  refine exists_congr fun b => ?_
  rw [mem_sep, and_assoc]
  exact and_congr_right fun hb => and_congr_right fun h11 => by rw [h10 b hb h11]

end Soundness

/-- The family that `E` and `p` code is absolute between models of ZF with the same reals. -/
theorem EndEmb.map_codedFam {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) (hR : e (Rl W) = Rl U) {E p : W} (hp : p ∈ Rl W) :
    e (codedFam E p) = codedFam (e E) (e p) := by
  have h1 : e (sep (Rl W) fun b => jn b p ∈ E) = sep (Rl U) fun b => jn b (e p) ∈ e E := by
    rw [← hR]; exact e.map_sep fun b hb => by rw [← e.map_jn hb hp, e.mem_iff]
  rw [codedFam, codedFam, ← h1]
  refine e.map_repl fun b hb => ?_
  have hb := ((mem_sep).1 hb).1
  rw [← hR]
  refine e.map_sep fun y hy => ?_
  have h2 : e (crl y) = crl (e y) := by rw [crl, e.map_mk empty_mem_omega hy, e.map_empty]; rfl
  rw [← h2, ← e.map_jn (crl_mem hy) hb, e.mem_iff]

/-! ### The real formula -/

section Real

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, A → (Fin n → A) → A}

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.mem ?_)

theorem URT.cnum (hf : URN f) : URT fun A E c => cnum (f A E c) := by unfold SetModel.cnum; prove_ur

theorem URT.crl (hf : URT f) : URT fun A E c => crl (f A E c) := by unfold SetModel.crl; prove_ur

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URT.cnum ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URT.crl ?_)

theorem UR.eqE (hf : URT f) (hg : URT g) : UR fun A E c => EqE E (f A E c) (g A E c) := by
  have hf1 := hf.comp_init
  have hg1 := hg.comp_init
  unfold EqE; prove_ur

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.eqE ?_ ?_)

theorem UR.pairE (hf : URT f) (hg : URT g) (hh : URT h) : UR fun A E c => PairE E (f A E c) (g A E c) (h A E c) := by
  have hf1 := hf.comp_init
  have hg1 := hg.comp_init
  have hh1 := hh.comp_init
  unfold PairE; prove_ur

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.pairE ?_ ?_ ?_)

theorem UR.opE (hf : URT f) (hg : URT g) (hh : URT h) : UR fun A E c => OpE E (f A E c) (g A E c) (h A E c) := by
  have hf1 := hf.comp_init
  have hg1 := hg.comp_init
  have hh1 := hh.comp_init
  unfold OpE; prove_ur

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.opE ?_ ?_ ?_)

theorem UR.isCoded : UR fun (A : ZModel.{u}) E (c : Fin 1 → A) => IsCoded E (c 0) := by
  have h : UR fun (A : ZModel.{u}) E (c : Fin 1 → A) => (RF.tr datFormula.{u}).Real E ![SetModel.crl (c 0)] :=
    (UR.comp (P := fun A E c => (RF.tr datFormula.{u}).Real E c) ⟨_, fun _ _ _ _ => Iff.rfl⟩ (θ := ![fun A _ c => SetModel.crl (c 0)]) fun i => by
      fin_cases i; exact .crl (.var 0)).congr fun A E c _ => iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))
  unfold IsCoded; prove_ur

end Real

/-- One real formula says that `x` satisfies `datFormula` in the transitive set that is coded by the predicate. -/
theorem exists_codedFormula : ∃ ψ : RF 1, ∀ (A : ZModel.{u}) (E x : A), x ∈ Rl A → (ψ.Real E ![x] ↔ IsCoded E x) :=
  let ⟨ψ, h⟩ := UR.isCoded.{u}; ⟨ψ, fun A E x hx => (h A E ![x] fun i => by fin_cases i; exact hx).symm⟩

/-- **The coding formula** `ψ(x)`, with a predicate for a set of reals: the predicate codes a transitive set in which `x` satisfies `datFormula`. -/
noncomputable def codedFormula : RF 1 := exists_codedFormula.{u}.choose

theorem real_codedFormula {V : Type u} [L.Structure V] [IsZF V] {E x : V} (hx : x ∈ Rl V) : codedFormula.{u}.Real E ![x] ↔ IsCoded E x :=
  exists_codedFormula.{u}.choose_spec ⟨V⟩ E x hx

/-- **Soundness of the coding formula.** If `ψ(x)` is true for a set `E` of reals, then `x` is defined, from ordinals, in a level of the hierarchy over a closed family,
and this family is the set of the sets of reals that `E` and a real `p` code. -/
theorem exists_dat_of_codedFormula {V : Type u} [L.Structure V] [IsZFC V] {E x : V} (hx : x ∈ Rl V) (h : codedFormula.{u}.Real E ![x]) :
    ∃ p, p ∈ Rl V ∧ ∃ β α ξ m, LvDat (codedFam E p) β α ξ m x := ((real_codedFormula hx).1 h).exists_dat hx

end SetModel
