module

public import UltimateL.Basic.SetTheory.LevyLevels
public import UltimateL.Basic.Determinacy.Lipschitz
public import UltimateL.Basic.Determinacy.RealFormulas
public import UltimateL.Basic.OrdinalDefinability.Defs

/-!
# Models coded by sets of reals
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
def Dat (P β α ξ m x : V) : Prop :=
  IsClFam P ∧ IsOrd β ∧ α ∈ β ∧ ξ ∈ β ∧ m ∈ (omega : V) ∧ x ∈ Lv P β ∧ ∀ y, y ∈ Lv P β → (y = x ↔ RIn (Lv P β) odFormula.{u} ![y, α, ξ, m])

theorem Dat.unique {P β α ξ m x x' : V} (h : Dat P β α ξ m x) (h' : Dat P β α ξ m x') : x = x' :=
  (h'.2.2.2.2.2.2 x h.2.2.2.2.2.1).2 ((h.2.2.2.2.2.2 x h.2.2.2.2.2.1).1 rfl)

/-- The conditions of `Dat`, with a set `R` in place of the set of reals and a coding `T` of the initial segments of the elements of `R`. -/
def DatIn (R T P β α ξ m x : V) : Prop :=
  (IsFunc T R R ∧ ∀ z, z ∈ R → ∀ z', z' ∈ R → ∀ k, k ∈ (omega : V) → ∀ k', k' ∈ (omega : V) →
    (app (app T z) k = app (app T z') k' ↔ k = k' ∧ rst z (succ k) = rst z' (succ k'))) ∧
  ((∀ B, B ∈ P → B ⊆ R) ∧ R ∈ P ∧ (∀ B, B ∈ P → ∃ C, C ∈ P ∧ ∀ z, z ∈ R → (z ∈ C ↔ z ∉ B)) ∧
    ∀ B, B ∈ P → ∀ y, y ∈ R → ∃ C, C ∈ P ∧ ∀ z, z ∈ R → (z ∈ C ↔ lip T y z ∈ B)) ∧
  IsOrd β ∧ α ∈ β ∧ ξ ∈ β ∧ m ∈ (omega : V) ∧ x ∈ Lv P β ∧ ∀ y, y ∈ Lv P β → (y = x ↔ RIn (Lv P β) odFormula.{u} ![y, α, ξ, m])

theorem datIn_iff {T P β α ξ m x : V} : DatIn (Rl V) T P β α ξ m x ↔ IsSegC T ∧ Dat P β α ξ m x := by
  have h1 : (IsFunc T (Rl V) (Rl V) ∧ ∀ z, z ∈ Rl V → ∀ z', z' ∈ Rl V → ∀ k, k ∈ (omega : V) → ∀ k', k' ∈ (omega : V) →
      (app (app T z) k = app (app T z') k' ↔ k = k' ∧ rst z (succ k) = rst z' (succ k'))) ↔ IsSegC T :=
    and_congr_right fun _ => ⟨fun h z z' k k' hz hz' hk hk' => h z hz z' hz' k hk k' hk', fun h z hz z' hz' k hk k' hk' => h z z' k k' hz hz' hk hk'⟩
  rw [DatIn, h1, Dat]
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

theorem D1.datIn : D1 fun (A : ZModel.{u}) (c : Fin 8 → A) => DatIn (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) := by
  unfold DatIn; prove_s1

end Uniform

theorem rIn_and {V : Type u} [L.Structure V] {n : ℕ} {N : V} {φ ψ : L.BoundedFormula Empty n} {c : Fin n → V} : RIn N (φ ⊓ ψ) c ↔ RIn N φ c ∧ RIn N ψ c := by
  change ((RIn N φ c → RIn N ψ c → False) → False) ↔ _
  tauto

theorem D0.setOfFunctions : D0 fun (A : ZModel.{u}) (c : Fin 5 → A) => IsFunc (c 4) (c 3) (c 3) → c 4 ∈ c 2 :=
  .imp (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)

theorem S1.dat : S1 fun (A : ZModel.{u}) (c : Fin 4 → A) => (c 3 = omega ∧ (∀ y, y ∈ c 2 → IsFunc y (c 3) (c 3)) ∧ c 0 ∈ c 2) ∧
    ∃ T β α ξ m, DatIn (c 2) T (c 1) β α ξ m (c 0) := by
  refine S1.and (D1.pos (by prove_s1)) (.ex (.ex (.ex (.ex (.ex ?_)))))
  exact (D1.datIn.pos.rename ![2, 4, 1, 5, 6, 7, 8, 0]).congr fun _ _ => Iff.rfl

/-- A formula `χ(x)` that says that `x` is a real for which `Dat P β α ξ m x` has a solution. It is correct in the transitive sets that contain all reals, although they need not be
models of ZF; and if there is a solution, then `χ(x)` is true in the transitive sets that contain some witness. -/
theorem exists_datFormula : ∃ χ : L.BoundedFormula Empty 1,
    (∀ (A : ZModel.{u}) (N x : A), IsTrans N → Rl A ⊆ N → x ∈ N → RIn N χ ![x] → x ∈ Rl A ∧ ∃ P, P ∈ N ∧ ∃ β α ξ m, Dat P β α ξ m x) ∧
    ∀ (A : ZModel.{u}) (x P β α ξ m : A), x ∈ Rl A → Dat P β α ξ m x → ∃ t, ∀ N, IsTrans N → t ∈ N → RIn N χ ![x] := by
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
      exact ⟨h8, P, hP, β, α, ξ, m, (datIn_iff.1 h9).2⟩
    · exact (h3 A _).2 ((rIn_iff_of_delta0 hN hφ₂ (hs' hx hP hRN hw (hR y hy))).1 (h5 y (hR y hy))) (mem_Rl.1 hy)
  · obtain ⟨t, ht⟩ := h2 A ![x, P, Rl A, omega] ⟨⟨rfl, fun y hy => mem_Rl.1 hy, hx⟩, sgc A, β, α, ξ, m, datIn_iff.2 ⟨isSegC_sgc, h⟩⟩
    refine ⟨opair (opair t P) (opair (Rl A) omega), fun N hN h4 => (key A N x).2 ?_⟩
    have h5 : ∀ a b, opair a b ∈ N → a ∈ N ∧ b ∈ N := fun a b hab =>
      ⟨hN _ (hN _ hab (upair a a) (by simp [opair])) a (by simp), hN _ (hN _ hab (upair a b) (by simp [opair])) b (by simp)⟩
    obtain ⟨h6, h7⟩ := h5 _ _ h4
    obtain ⟨htN, hPN⟩ := h5 _ _ h6
    obtain ⟨hRN, hωN⟩ := h5 _ _ h7
    have hxN := hN _ hRN x hx
    refine ⟨P, hPN, Rl A, hRN, omega, hωN, ht N hN (hs hxN hPN hRN hωN) htN, fun y hy => (rIn_iff_of_delta0 hN hφ₂ (hs' hxN hPN hRN hωN hy)).2 ((h3 A _).1 fun h => mem_Rl.2 h)⟩

end SetModel
