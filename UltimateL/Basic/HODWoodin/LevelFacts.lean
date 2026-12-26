module

public import UltimateL.Basic.Determinacy.CodingLemma
public import UltimateL.Basic.Determinacy.Elastic
public import UltimateL.Basic.OrdinalDefinability.Defs

/-!
# Statements with a witness below a regular cardinal

Let `Θ` be a regular cardinal above the size of the set of the reals. This module replaces the model `L_Θ(ℝ)[T, A, B]` of [KW, 5.15 to 5.17] by the levels
`(V_γ, ∈, S ∩ V_γ)`, where `γ` is a limit of limit ordinals below `Θ`, and `S` is one set that contains the data and the operations on reals with tags (`str`).

* `Lf S G`: the relation `G c γ` is a first order statement about the tuple `c` over the levels `V_γ`, with a real parameter. It is given by one bounded formula
  about `V_γ` (`D0`). These statements are closed under the logical operations, under quantifiers over `V_γ`, and under "over some smaller level" (`Lf.up`).
* `Sg Θ S M R`: for the tuples `c` in the class `M`, `R c` says that some level below `Θ` satisfies such a statement.
* `Dl Θ S M R`: this holds for `R` and for its negation. `Fn Θ S M f`: the graph of `f` is such a relation, and the values belong to `V_Θ`.
* `Wt S γ z l d`: the level `V_γ` satisfies the statement with the code `z ∈ ℝ` about `l` and `d`. `Tr Θ S z l d`: some level below `Θ` does. `Tr` is universal
  (`Sg.exists_code`), and a level that satisfies the code of an existential statement contains a witness (`Sg.exists_code_ex`).
* The relations are closed under the logical operations and under quantifiers over sets that are smaller than `Θ` (`Sg.ball`, `Dl.ball`, `Dl.bex`), and functions can
  be substituted (`Sg.comp`, `Dl.comp`, `Fn.comp`). The tactic `prove_dl` proves goals `Dl Θ S M R` and `Fn Θ S M f` by recursion on the expression.

## References

* [KW] P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### Stages -/

section Stages

variable [IsZF V]

/-- `γ` is a limit of limit ordinals above `ω`. -/
def IsStg (γ : V) : Prop := IsLim γ ∧ omega ∈ γ ∧ ∀ α, α ∈ γ → ∃ β, β ∈ γ ∧ α ∈ β ∧ IsLim β

@[defn] protected theorem DP.isStg {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsStg (f c) := by unfold SetModel.IsStg; prove_def

/-- The stages below `Θ`. -/
noncomputable def Stg (Θ : V) : V := sep Θ IsStg

@[defn] protected theorem DT.Stg {f : (Fin n → V) → V} (hf : DT f) : DT fun c => Stg (f c) := by unfold SetModel.Stg; prove_def

theorem mem_Stg {Θ γ : V} : γ ∈ Stg Θ ↔ γ ∈ Θ ∧ IsStg γ := mem_sep

/-- The least limit ordinal above `γ`. -/
noncomputable def nl (γ : V) : V := lst fun β => IsLim β ∧ γ ∈ β

@[defn] protected theorem DT.nl {f : (Fin n → V) → V} (hf : DT f) : DT fun c => nl (f c) := by unfold SetModel.nl; prove_def

theorem nl_spec {γ : V} (h : IsOrd γ) : IsLim (nl γ) ∧ γ ∈ nl γ ∧ ∀ β, IsLim β → γ ∈ β → nl γ ⊆ β := by
  obtain ⟨l, hl, h1, -⟩ := exists_add_omega h
  obtain ⟨-, ⟨h2, h3⟩, -⟩ := lst_spec hl.1 (P := fun β => IsLim β ∧ γ ∈ β) ⟨hl, h1⟩
  exact ⟨h2, h3, fun β hβ h4 => lst_subset hβ.1 (P := fun β => IsLim β ∧ γ ∈ β) ⟨hβ, h4⟩⟩

theorem IsStg.isLim {γ : V} (h : IsStg γ) : IsLim γ := h.1

theorem IsStg.isOrd {γ : V} (h : IsStg γ) : IsOrd γ := h.1.1

theorem IsStg.nl_mem {γ α : V} (h : IsStg γ) (hα : α ∈ γ) : nl α ∈ γ := by
  obtain ⟨β, hβ, h1, h2⟩ := h.2.2 α hα
  obtain ⟨h3, -, h4⟩ := nl_spec (h.isOrd.mem hα)
  exact h3.1.mem_of_subset_of_mem h.isOrd (h4 β h2 h1) hβ

/-- The rank of an element of a level is an ordinal of the level. -/
theorem IsStg.isTrans_Vs {γ : V} (h : IsStg γ) : IsTrans (Vs γ) := SetModel.isTrans_Vs h.isOrd

theorem Vs_mono_mem {γ γ' : V} (h : IsOrd γ) (h' : γ' ∈ γ) : Vs γ' ⊆ Vs γ := Vs_mono (h.mem h') h (h.1 _ h')

end Stages

section Unbounded

variable [IsZFC V] {Θ : V} (hΘ : SmallCard Θ)

include hΘ

/-- The stages are unbounded in `Θ`. -/
theorem exists_stg {α : V} (hα : α ∈ Θ) : ∃ γ, γ ∈ Stg Θ ∧ α ∈ γ := by
  have hO := hΘ.isOrd
  have hn : ∀ β, β ∈ Θ → nl β ∈ Θ := fun β hβ => by
    obtain ⟨l, hl, h1, h2, -⟩ := hΘ.exists_isLim hβ
    obtain ⟨h3, -, h4⟩ := nl_spec (hO.mem hβ)
    exact h3.1.mem_of_subset_of_mem hO (h4 l h1 h2) hl
  let a : V → V := natRec (α ∪ omega) (fun _ r => nl r)
  have ha : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => a (f c) := fun hf => by prove_def
  have h0 : a ∅ = α ∪ omega := natRec_empty (by prove_def)
  have h1 : ∀ k, k ∈ (omega : V) → a (succ k) = nl (a k) := fun k hk => natRec_succ (H := fun _ r => nl r) (by prove_def) hk
  have h2 : ∀ k, k ∈ (omega : V) → a k ∈ Θ := fun k hk =>
    omega_induction (P := fun k => a k ∈ Θ) (by prove_def) (h0 ▸ hO.union_mem hα hΘ.2.1) (fun k hk ih => h1 k hk ▸ hn _ ih) hk
  have h3 := hΘ.sup_mem hΘ.omega_lt (F := a) (by prove_def) h2
  set γ := SetModel.bigU omega fun x => succ (a x)
  have hm : ∀ {z}, z ∈ γ ↔ ∃ k, k ∈ (omega : V) ∧ z ∈ succ (a k) := fun {z} => mem_bigU
  have hγ : IsOrd γ := hO.mem h3
  have h4 : ∀ k, k ∈ (omega : V) → a k ∈ γ := fun k hk => hm.2 ⟨k, hk, by simp⟩
  have h5 : ∀ β, β ∈ γ → ∃ l, l ∈ γ ∧ β ∈ l ∧ IsLim l := fun β hβ => by
    obtain ⟨k, hk, h5⟩ := hm.1 hβ
    obtain ⟨h6, h7, -⟩ := nl_spec (hO.mem (h2 k hk))
    refine ⟨nl (a k), h1 k hk ▸ h4 _ (succ_mem_omega hk), ?_, h6⟩
    rcases mem_succ.1 h5 with h5 | rfl
    · exact h6.1.trans h5 h7
    · exact h7
  have h6 : ∀ z, z ⊆ a ∅ → IsOrd z → z ∈ γ := fun z hz hzo => hzo.mem_of_subset_of_mem hγ hz (h4 _ empty_mem_omega)
  refine ⟨γ, mem_Stg.2 ⟨h3, ⟨hγ, ⟨_, h4 _ empty_mem_omega⟩, fun β hβ => ?_⟩, ?_, h5⟩, ?_⟩
  · obtain ⟨l, hl, h7, h8⟩ := h5 β hβ
    exact hγ.trans (h8.2.2 _ h7) hl
  · exact h6 _ (h0 ▸ fun z hz => mem_union.2 (.inr hz)) isOrd_omega
  · exact h6 _ (h0 ▸ fun z hz => mem_union.2 (.inl hz)) (hO.mem hα)

end Unbounded

/-! ### The predicate -/

section Str

variable [IsZF V]

/-- The set `X` with the tag `j`. -/
noncomputable def tgs (j : ℕ) (X : V) : V := prod (upair (num j) (num j)) X

@[defn] protected theorem DT.tgs (j : ℕ) {f : (Fin n → V) → V} (hf : DT f) : DT fun c => tgs j (f c) := by unfold SetModel.tgs; prove_def

theorem mem_tgs {i j : ℕ} {q X : V} : opair (num i) q ∈ tgs j X ↔ i = j ∧ q ∈ X := by
  rw [tgs, opair_mem_prod, mem_upair, or_self, num_eq_iff]

/-- The graph of `row`. -/
noncomputable def rowG (V : Type u) [L.Structure V] [IsZF V] : V :=
  sep (prod (prod omega (Rl V)) (Rl V)) fun p => ∃ n x, n ∈ (omega : V) ∧ x ∈ Rl V ∧ p = opair (opair n x) (row n x)

/-- The graph of `cf`. -/
noncomputable def cfG (V : Type u) [L.Structure V] [IsZF V] : V :=
  sep (prod (prod (Rl V) (Rl V)) (Rl V)) fun p => ∃ c x, c ∈ Rl V ∧ x ∈ Rl V ∧ p = opair (opair c x) (cf c x)

/-- The relation `x ∈ Uc a c e` for sets of reals `a` and `c`. -/
noncomputable def UcG (V : Type u) [L.Structure V] [IsZF V] : V :=
  sep (prod (prod (prod (power (Rl V)) (power (Rl V))) (Rl V)) (Rl V)) fun p => ∃ a c e x, x ∈ Uc a c e ∧ p = opair (opair (opair a c) e) x

/-- The predicate on the levels: the function `P`, the sets `B`, `t`, `A` and `C`, and operations on reals and on sets of reals, with tags. -/
noncomputable def str (P B t A C : V) : V := tgs 0 P ∪ (tgs 1 B ∪ (tgs 2 t ∪ (tgs 3 A ∪ (tgs 4 C ∪ (tgs 5 (lam (Rl V) evn) ∪
  (tgs 6 (lam (Rl V) odd) ∪ (tgs 7 (lam (omega : V) cstR) ∪ (tgs 8 (rowG V) ∪ (tgs 9 (cfG V) ∪ (tgs 10 (UcG V) ∪ tgs 11 (lam (omega : V) hfe)))))))))))

/-- The part of `S` with the tag `j`. -/
noncomputable def prt (S : V) (j : ℕ) : V := sep (sUnion (sUnion S)) fun q => opair (num j) q ∈ S

@[defn] protected theorem DT.prt (j : ℕ) {f : (Fin n → V) → V} (hf : DT f) : DT fun c => prt (f c) j := by unfold SetModel.prt; prove_def

theorem mem_prt {S q : V} {j : ℕ} : q ∈ prt S j ↔ opair (num j) q ∈ S := by
  rw [prt, mem_sep, and_iff_right_iff_imp]
  exact fun h => mem_sUnion_sUnion_right h

/-- The parts of `S` with the tags of the operations are the graphs of the operations. -/
structure IsStr (S : V) : Prop where
  evn : prt S 5 = lam (Rl V) SetModel.evn
  odd : prt S 6 = lam (Rl V) SetModel.odd
  cst : prt S 7 = lam (omega : V) cstR
  row : prt S 8 = rowG V
  cf : prt S 9 = cfG V
  uc : prt S 10 = UcG V
  hfe : prt S 11 = lam (omega : V) SetModel.hfe

theorem mem_str {P B t A C q : V} {j : ℕ} : opair (num j) q ∈ str P B t A C ↔ j = 0 ∧ q ∈ P ∨ j = 1 ∧ q ∈ B ∨ j = 2 ∧ q ∈ t ∨ j = 3 ∧ q ∈ A ∨ j = 4 ∧ q ∈ C ∨
    j = 5 ∧ q ∈ lam (Rl V) evn ∨ j = 6 ∧ q ∈ lam (Rl V) odd ∨ j = 7 ∧ q ∈ lam (omega : V) cstR ∨ j = 8 ∧ q ∈ rowG V ∨ j = 9 ∧ q ∈ cfG V ∨ j = 10 ∧ q ∈ UcG V ∨
    j = 11 ∧ q ∈ lam (omega : V) hfe := by
  simp only [str, mem_union, mem_tgs]

theorem prt_str (P B t A C : V) : prt (str P B t A C) 0 = P ∧ prt (str P B t A C) 1 = B ∧ prt (str P B t A C) 2 = t ∧ prt (str P B t A C) 3 = A ∧
    prt (str P B t A C) 4 = C := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact ext fun q => by rw [mem_prt, mem_str]; simp

theorem isStr_str (P B t A C : V) : IsStr (str P B t A C) := by
  constructor <;> exact ext fun q => by rw [mem_prt, mem_str]; simp

end Str

/-! ### First order statements over a level -/

section Lf

variable [IsZF V] {k : ℕ}

/-- The variables of a statement over the level `V_γ` with the real parameter `r`: the parameter, the level, the part of the predicate `S` in the level,
the sets `ω` and `V_ω`, and the tuple `c`. -/
noncomputable def env (S r γ : V) (c : Fin k → V) : Fin (k + 5) → V :=
  Matrix.vecCons r (Matrix.vecCons (Vs γ) (Matrix.vecCons (S ∩ Vs γ) (Matrix.vecCons omega (Matrix.vecCons (Vs omega) c))))

/-- `G c γ` is a first order statement about `c` over the levels `(V_γ, ∈, S ∩ V_γ)`, with a real parameter. -/
def Lf (S : V) (G : (Fin k → V) → V → Prop) : Prop := ∃ r, r ∈ Rl V ∧ ∃ P : ∀ A : ZModel.{u}, (Fin (k + 5) → A) → Prop, D0 P ∧
  ∀ c γ, IsStg γ → (∀ i, c i ∈ Vs γ) → (G c γ ↔ P ⟨V⟩ (env S r γ c))

theorem env_snoc (S r γ : V) (c : Fin k → V) (y : V) : env S r γ (Fin.snoc c y : Fin (k + 1) → V) = (Fin.snoc (env S r γ c) y : Fin (k + 5 + 1) → V) := by
  unfold env Matrix.vecCons
  rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_snoc_eq_snoc_cons, Fin.cons_snoc_eq_snoc_cons, Fin.cons_snoc_eq_snoc_cons, Fin.cons_snoc_eq_snoc_cons]

theorem D0.allFin : ∀ {m n : ℕ} {P : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → Prop}, (∀ i, D0 (P i)) → D0 fun A c => ∀ i, P i A c
  | 0, _, _, _ => ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩ |> D0.not |>.congr fun _ _ => iff_of_true (fun i => i.elim0) id
  | m + 1, _, _, h => ((h 0).and (D0.allFin fun i : Fin m => h i.succ)).congr fun _ _ => Fin.forall_fin_succ

theorem D0.isNum : ∀ (j : ℕ) {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}, Vr f → D0 fun A c => f A c = num j
  | 0, _, _, hf => (D0.isEmpty hf).congr fun _ _ => eq_empty_iff
  | j + 1, _, _, hf => (D0.bex (P := fun A c m => m = num j ∧ _ = succ m) hf (.and (D0.isNum j ⟨_, fun _ _ => rfl⟩) (.isSucc hf.init ⟨_, fun _ _ => rfl⟩))).congr
      fun _ _ => ⟨fun h => ⟨num j, by rw [h]; simp [num], rfl, h⟩, by rintro ⟨_, _, rfl, h'⟩; exact h'⟩

/-- `p` is the element `q` with the tag `j`. -/
theorem D0.isTag (j : ℕ) {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) (hg : Vr g) : D0 fun A c => f A c = opair (num j) (g A c) :=
  (D0.bex (P := fun A c a => ∃ m, m ∈ a ∧ m = num j ∧ f A c = opair m (g A c)) hf (.bex ⟨_, fun _ _ => rfl⟩ (.and (D0.isNum j ⟨_, fun _ _ => rfl⟩)
    (.isOpair hf.init.init ⟨_, fun _ _ => rfl⟩ hg.init.init)))).congr fun A c =>
      ⟨fun h => ⟨upair (num j) (g A c), by rw [h, opair]; simp, _, by simp, rfl, h⟩, by rintro ⟨_, _, _, _, rfl, h'⟩; exact h'⟩

theorem D0.tagMem (j : ℕ) {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) (hg : Vr g) : D0 fun A c => opair (num j) (g A c) ∈ f A c :=
  (D0.bex (P := fun A c p => p = opair (num j) (g A c)) hf (.isTag j ⟨_, fun _ _ => rfl⟩ hg.init)).congr fun _ _ => by simp

/-- The pair of `x` and `y` belongs to the part of `s` with the tag `j`, with a bound `v` for the pair. -/
def TgW (j : ℕ) (v s x y : V) : Prop := ∃ q, q ∈ v ∧ q = opair x y ∧ opair (num j) q ∈ s

theorem D0.tgW (j : ℕ) {n : ℕ} {f₀ f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) :
    D0 fun A c => TgW j (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) :=
  .bex h₀ (.and (.isOpair ⟨_, fun _ _ => rfl⟩ h₂.init h₃.init) (.tagMem j h₁.init ⟨_, fun _ _ => rfl⟩))

theorem num_mem_Vs {γ : V} (h : IsStg γ) (j : ℕ) : (num j : V) ∈ Vs γ := ord_mem_Vs h.isLim (h.isOrd.trans (num_mem_omega j) h.2.1)

theorem Rl_mem_Vs {γ : V} (h : IsStg γ) : Rl V ∈ Vs γ := by
  have h1 := ord_mem_Vs h.isLim h.2.1
  exact isTrans_mem_Vs h.isLim (fun x hx => mem_power.2 (mem_Rl.1 hx).1) (power_mem_Vs h.isLim (prod_mem_Vs h.isLim h1 h1))

theorem mem_Vs_of_mem_Rl {γ x : V} (h : IsStg γ) (hx : x ∈ Rl V) : x ∈ Vs γ := h.isTrans_Vs _ (Rl_mem_Vs h) _ hx

theorem tag_mem_inter {γ S q : V} (h : IsStg γ) (j : ℕ) (hq : q ∈ Vs γ) : opair (num j) q ∈ S ∩ Vs γ ↔ q ∈ prt S j := by
  rw [mem_inter, mem_prt, and_iff_left (opair_mem_Vs h.isLim (num_mem_Vs h j) hq)]

theorem tgW_iff {γ S x y : V} (h : IsStg γ) (j : ℕ) (hx : x ∈ Vs γ) (hy : y ∈ Vs γ) : TgW j (Vs γ) (S ∩ Vs γ) x y ↔ opair x y ∈ prt S j := by
  have h1 := opair_mem_Vs h.isLim hx hy
  exact ⟨by rintro ⟨_, _, rfl, h2⟩; exact (tag_mem_inter h j h1).1 h2, fun h2 => ⟨_, h1, rfl, (tag_mem_inter h j h1).2 h2⟩⟩

theorem IsStr.evn_iff {S x y : V} (hS : IsStr S) (hx : x ∈ Rl V) : opair x y ∈ prt S 5 ↔ y = SetModel.evn x := by
  rw [hS.evn, (isFn_lam _).opair_mem_iff hx, app_lam hx]

theorem IsStr.odd_iff {S x y : V} (hS : IsStr S) (hx : x ∈ Rl V) : opair x y ∈ prt S 6 ↔ y = SetModel.odd x := by
  rw [hS.odd, (isFn_lam _).opair_mem_iff hx, app_lam hx]

/-- The replacement of the real parameter by one of the parts of the parameter `r`. -/
theorem exists_param (j : ℕ) {P : ∀ A : ZModel.{u}, (Fin (k + 5) → A) → Prop} (hP : D0 P) : ∃ P' : ∀ A : ZModel.{u}, (Fin (k + 5) → A) → Prop, D0 P' ∧
    ∀ (S r r' : V), r ∈ Rl V → r' ∈ Rl V → (∀ y, opair r y ∈ prt S j ↔ y = r') → ∀ c γ, IsStg γ → (P ⟨V⟩ (env S r' γ c) ↔ P' ⟨V⟩ (env S r γ c)) := by
  refine ⟨fun A c => ∃ y, y ∈ c 1 ∧ TgW j (c 1) (c 2) (c 0) y ∧ P A (Fin.cases y fun i => c i.succ), .bex ⟨_, fun _ _ => rfl⟩ (.and
    (.tgW j ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ((hP.subst (t := fun i A (c : Fin (k + 5 + 1) → A) =>
      (Fin.cases (c (Fin.last _)) (fun i => c i.succ.castSucc) i : A)) fun i => ?_).congr fun A c => ?_)), fun S r r' hr hr' h c γ hγ => ?_⟩
  · exact Fin.cases ⟨_, fun _ _ => rfl⟩ (fun i => ⟨_, fun _ _ => rfl⟩) i
  · exact iff_of_eq (congrArg _ (funext fun i => Fin.cases rfl (fun i => rfl) i))
  · have h1 : P ⟨V⟩ (env S r' γ c) ↔ P ⟨V⟩ (Fin.cases r' fun i => env S r γ c i.succ) :=
      iff_of_eq (congrArg _ (funext fun i => Fin.cases rfl (fun i => rfl) i))
    rw [h1]
    constructor
    · exact fun h2 => ⟨r', mem_Vs_of_mem_Rl hγ hr', (tgW_iff hγ j (mem_Vs_of_mem_Rl hγ hr) (mem_Vs_of_mem_Rl hγ hr')).2 ((h _).2 rfl), h2⟩
    · rintro ⟨y, hy, h2, h3⟩
      obtain rfl := (h y).1 ((tgW_iff hγ j (mem_Vs_of_mem_Rl hγ hr) hy).1 h2)
      exact h3

namespace Lf

variable {S : V} {G G' : (Fin k → V) → V → Prop}

theorem congr (h : Lf S G) (h' : ∀ c γ, IsStg γ → (∀ i, c i ∈ Vs γ) → (G' c γ ↔ G c γ)) : Lf S G' :=
  let ⟨r, hr, P, hP, h⟩ := h; ⟨r, hr, P, hP, fun c γ hγ hc => (h' c γ hγ hc).trans (h c γ hγ hc)⟩

theorem of_d0 {P : ∀ A : ZModel.{u}, (Fin (k + 5) → A) → Prop} (hP : D0 P) {r : V} (hr : r ∈ Rl V) : Lf S fun c γ => P ⟨V⟩ (env S r γ c) :=
  ⟨r, hr, P, hP, fun _ _ _ _ => Iff.rfl⟩

/-- A bounded statement about the tuple. -/
theorem of_abs {P : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hP : D0 P) : Lf S fun c _ => P ⟨V⟩ c :=
  of_d0 (P := fun A c => P A fun i => c (i.addNat 5)) (hP.subst fun _ => ⟨_, fun _ _ => rfl⟩) (cstR_mem empty_mem_omega)

/-- Two statements have a common parameter. -/
theorem exists_common (hS : IsStr S) (h : Lf S G) {k' : ℕ} {G' : (Fin k' → V) → V → Prop} (h' : Lf S G') : ∃ r, r ∈ Rl V ∧
    (∃ P : ∀ A : ZModel.{u}, (Fin (k + 5) → A) → Prop, D0 P ∧ ∀ c γ, IsStg γ → (∀ i, c i ∈ Vs γ) → (G c γ ↔ P ⟨V⟩ (env S r γ c))) ∧
    ∃ P : ∀ A : ZModel.{u}, (Fin (k' + 5) → A) → Prop, D0 P ∧ ∀ c γ, IsStg γ → (∀ i, c i ∈ Vs γ) → (G' c γ ↔ P ⟨V⟩ (env S r γ c)) := by
  obtain ⟨r, hr, P, hP, h⟩ := h
  obtain ⟨r', hr', P', hP', h'⟩ := h'
  obtain ⟨Q, hQ, h1⟩ := exists_param (V := V) 5 hP
  obtain ⟨Q', hQ', h2⟩ := exists_param (V := V) 6 hP'
  have hj := jn_mem hr hr'
  refine ⟨jn r r', hj, ⟨Q, hQ, fun c γ hγ hc => (h c γ hγ hc).trans (h1 S _ r hj hr (fun y => ?_) c γ hγ)⟩,
    Q', hQ', fun c γ hγ hc => (h' c γ hγ hc).trans (h2 S _ r' hj hr' (fun y => ?_) c γ hγ)⟩
  · rw [hS.evn_iff hj, evn_jn hr hr']
  · rw [hS.odd_iff hj, odd_jn hr hr']

theorem not (h : Lf S G) : Lf S fun c γ => ¬ G c γ :=
  let ⟨r, hr, _, hP, h⟩ := h; ⟨r, hr, _, hP.not, fun c γ hγ hc => not_congr (h c γ hγ hc)⟩

theorem and (hS : IsStr S) (h : Lf S G) (h' : Lf S G') : Lf S fun c γ => G c γ ∧ G' c γ :=
  let ⟨r, hr, ⟨_, hP, h1⟩, _, hP', h2⟩ := exists_common hS h h'
  ⟨r, hr, _, hP.and hP', fun c γ hγ hc => and_congr (h1 c γ hγ hc) (h2 c γ hγ hc)⟩

theorem or (hS : IsStr S) (h : Lf S G) (h' : Lf S G') : Lf S fun c γ => G c γ ∨ G' c γ :=
  (and hS h.not h'.not).not.congr fun _ _ _ _ => by tauto

theorem imp (hS : IsStr S) (h : Lf S G) (h' : Lf S G') : Lf S fun c γ => G c γ → G' c γ :=
  (or hS h.not h').congr fun _ _ _ _ => by tauto

theorem iff (hS : IsStr S) (h : Lf S G) (h' : Lf S G') : Lf S fun c γ => G c γ ↔ G' c γ :=
  (and hS (imp hS h h') (imp hS h' h)).congr fun _ _ _ _ => by tauto

/-- Quantification over the level. -/
theorem ex {G : (Fin k → V) → V → V → Prop} (h : Lf S fun (c : Fin (k + 1) → V) γ => G (Fin.init c) γ (c (Fin.last k))) :
    Lf S fun c γ => ∃ y, y ∈ Vs γ ∧ G c γ y := by
  obtain ⟨r, hr, P, hP, h⟩ := h
  refine ⟨r, hr, _, .bex (f := fun A c => c 1) (P := fun A c y => P A (Fin.snoc c y : Fin (k + 5 + 1) → A)) ⟨_, fun _ _ => rfl⟩ (hP.congr fun A c => by rw [Fin.snoc_init_self]),
    fun c γ hγ hc => exists_congr fun y => and_congr_right fun hy => ?_⟩
  have h1 := h (Fin.snoc c y) γ hγ (Fin.lastCases (by simpa using hy) fun i => by simpa using hc i)
  rw [env_snoc] at h1
  simpa using h1

theorem all {G : (Fin k → V) → V → V → Prop} (h : Lf S fun (c : Fin (k + 1) → V) γ => G (Fin.init c) γ (c (Fin.last k))) :
    Lf S fun c γ => ∀ y, y ∈ Vs γ → G c γ y :=
  (ex (G := fun c γ y => ¬ G c γ y) h.not).not.congr fun _ _ _ _ => by simp

/-- Renaming of the variables. -/
theorem rename (h : Lf S G) {m : ℕ} (σ : Fin k → Fin m) : Lf S fun c γ => G (fun i => c (σ i)) γ := by
  obtain ⟨r, hr, P, hP, h⟩ := h
  let τ : Fin (k + 5) → Fin (m + 5) := Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (Fin.cases 3 (Fin.cases 4 fun i => (σ i).addNat 5))))
  refine ⟨r, hr, fun A c => P A fun i => c (τ i), hP.subst fun i => ⟨_, fun _ _ => rfl⟩, fun c γ hγ hc => (h _ γ hγ fun i => hc _).trans ?_⟩
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => rfl)))) i

theorem allFin (hS : IsStr S) : ∀ {m : ℕ} {G : Fin m → (Fin k → V) → V → Prop}, (∀ i, Lf S (G i)) → Lf S fun c γ => ∀ i, G i c γ
  | 0, _, _ => (of_abs (P := fun _ _ => ¬ False) (D0.not ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩)).congr fun _ _ _ _ => iff_of_true (fun i => i.elim0) id
  | m + 1, _, h => (and hS (h 0) (allFin hS fun i : Fin m => h i.succ)).congr fun _ _ _ _ => Fin.forall_fin_succ

/-- Quantification over tuples of elements of the level. -/
theorem exs : ∀ {m : ℕ} {G : (Fin k → V) → V → (Fin m → V) → Prop}, (Lf S fun (c : Fin (k + m) → V) γ => G (fun i => c (i.castAdd m)) γ fun i => c (i.natAdd k)) →
    Lf S fun c γ => ∃ y : Fin m → V, (∀ i, y i ∈ Vs γ) ∧ G c γ y
  | 0, G, h => h.congr fun c γ _ _ => ⟨fun ⟨y, _, hy⟩ => by rwa [Subsingleton.elim (fun i => c (i.natAdd k)) y], fun h => ⟨_, fun i => i.elim0, h⟩⟩
  | m + 1, G, h => by
    refine (exs (G := fun c γ y => ∃ z, z ∈ Vs γ ∧ G c γ (Fin.snoc y z)) (ex ?_)).congr fun c γ _ _ => ?_
    · refine h.congr fun c γ _ _ => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases (by simp) (fun i => (Fin.snoc_castSucc (α := fun _ => V) ..).trans rfl) i
    · constructor
      · rintro ⟨y, hy, h1⟩
        exact ⟨Fin.init y, fun i => hy _, _, hy (Fin.last m), by rwa [Fin.snoc_init_self]⟩
      · rintro ⟨y, hy, z, hz, h1⟩
        exact ⟨_, Fin.lastCases (by simpa using hz) fun i => by simpa using hy i, h1⟩

end Lf

end Lf

/-! ### Levels inside levels -/

section StgW

variable [IsZF V]

/-- `w` is the level `V_γ` of `v` for a stage `γ`. -/
def StgW (o W v w : V) : Prop := LvD o W v w ∧ ∀ x, x ∈ w → ∃ u, u ∈ w ∧ x ∈ u ∧ LvD o W w u

theorem D0.stgW {f₀ f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) :
    D0 fun A c => StgW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) :=
  .and (.lvD h₀ h₁ h₂ h₃) (.ball h₃ (.bex h₃.init (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.lvD h₀.init.init h₁.init.init h₃.init.init ⟨_, fun _ _ => rfl⟩))))

end StgW

section Up

variable [IsZFC V] {k : ℕ}

theorem isLvl_Vs_of_mem {γ η : V} (h : IsStg γ) (hη : IsLim η) (hω : omega ∈ η) (h1 : η ∈ γ) : IsLvl (Vs γ) (Vs η) := isLvl_Vs h.isLim hη hω h1

theorem isStg_iff {γ : V} (h : IsLim γ) (hω : omega ∈ γ) : IsStg γ ↔ ∀ x, x ∈ Vs γ → ∃ u, u ∈ Vs γ ∧ x ∈ u ∧ IsLvl (Vs γ) u := by
  constructor
  · intro hγ x hx
    obtain ⟨β, hβ, h1, h2⟩ := hγ.2.2 _ (h.1.union_mem ((mem_Vs h.1).1 hx) hω)
    have h3 : ∀ {z}, IsOrd z → z ⊆ rk x ∪ omega → z ∈ β := fun hz h4 => hz.mem_of_subset_of_mem h2.1 h4 h1
    exact ⟨Vs β, Vs_mem_Vs h hβ, (mem_Vs h2.1).2 (h3 (isOrd_rk x) fun z hz => mem_union.2 (.inl hz)),
      isLvl_Vs h h2 (h3 isOrd_omega fun z hz => mem_union.2 (.inr hz)) hβ⟩
  · refine fun h1 => ⟨h, hω, fun α hα => ?_⟩
    obtain ⟨u, -, h2, h3⟩ := h1 α (ord_mem_Vs h hα)
    obtain ⟨h4, -, h5, h6⟩ := h3.eq_Vs h
    rw [h6, mem_Vs h4.1, rk_ord (h.1.mem hα)] at h2
    exact ⟨_, h5, h2, h4⟩

theorem stgW_iff {γ w : V} (h : IsStg γ) : StgW omega (Vs omega) (Vs γ) w ↔ ∃ β, β ∈ γ ∧ IsStg β ∧ w = Vs β := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4, h5, h6⟩ := IsLvl.eq_Vs h.isLim h1
    exact ⟨_, h5, (isStg_iff h3 h4).2 (h6 ▸ h2), h6⟩
  · rintro ⟨β, hβ, h1, rfl⟩
    exact ⟨isLvl_Vs h.isLim h1.isLim h1.2.1 hβ, (isStg_iff h1.isLim h1.2.1).1 h1⟩

/-- A first order statement that is true over a smaller level is a first order statement. -/
theorem Lf.up {S : V} {G : (Fin k → V) → V → Prop} (h : Lf S G) : Lf S fun c γ => ∃ β, β ∈ γ ∧ IsStg β ∧ (∀ i, c i ∈ Vs β) ∧ G c β := by
  obtain ⟨r, hr, P, hP, h⟩ := h
  refine ⟨r, hr, fun A c => ∃ w, w ∈ c 1 ∧ StgW (c 3) (c 4) (c 1) w ∧ ∃ t, t ∈ c 1 ∧ ((∀ x, x ∈ t → x ∈ c 2 ∧ x ∈ w) ∧ ∀ x, x ∈ w → x ∈ c 2 → x ∈ t) ∧
      (∀ i : Fin k, c (i.addNat 5) ∈ w) ∧ P A (Fin.cases (c 0) (Fin.cases w (Fin.cases t fun i => c i.succ.succ.succ))), ?_, fun c γ hγ hc => ?_⟩
  · refine .bex ⟨_, fun _ _ => rfl⟩ (.and (.stgW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.bex ⟨_, fun _ _ => rfl⟩ (.and
      (.and (.ball ⟨_, fun _ _ => rfl⟩ (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
        (.ball ⟨_, fun _ _ => rfl⟩ (.imp (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))
      (.and (D0.allFin fun i => .mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ((hP.subst (t := fun i A (c : Fin (k + 5 + 1 + 1) → A) =>
      (Fin.cases (c 0) (Fin.cases (c (Fin.last _).castSucc) (Fin.cases (c (Fin.last _)) fun i => c i.succ.succ.succ.castSucc.castSucc)) i : A)) fun i => ?_).congr fun A c => ?_)))))
    · exact Fin.cases ⟨_, fun _ _ => rfl⟩ (Fin.cases ⟨_, fun _ _ => rfl⟩ (Fin.cases ⟨_, fun _ _ => rfl⟩ fun i => ⟨_, fun _ _ => rfl⟩)) i
    · exact iff_of_eq (congrArg _ (funext fun i => Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => rfl)) i))
  · have h1 : ∀ β, (Fin.cases r (Fin.cases (Vs β) (Fin.cases (S ∩ Vs β) fun i => env S r γ c i.succ.succ.succ)) : Fin (k + 5) → V) = env S r β c :=
      fun β => funext fun i => Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => rfl)) i
    constructor
    · rintro ⟨β, hβ, h2, h3, h4⟩
      have h5 : Vs β ⊆ Vs γ := Vs_mono_mem hγ.isOrd hβ
      refine ⟨Vs β, Vs_mem_Vs hγ.isLim hβ, (stgW_iff hγ).2 ⟨β, hβ, h2, rfl⟩, S ∩ Vs β, isTrans_mem_Vs hγ.isLim (fun x hx => (mem_inter.1 hx).2) (Vs_mem_Vs hγ.isLim hβ),
        ⟨fun x hx => ?_, fun x h6 h7 => mem_inter.2 ⟨(mem_inter.1 h7).1, h6⟩⟩, h3, ?_⟩
      · obtain ⟨h6, h7⟩ := mem_inter.1 hx
        exact ⟨mem_inter.2 ⟨h6, h5 _ h7⟩, h7⟩
      · exact (h1 β).symm ▸ (h c β h2 h3).1 h4
    · rintro ⟨w, hw, h2, t, -, ⟨h3, h4⟩, h5, h6⟩
      obtain ⟨β, hβ, h7, rfl⟩ := (stgW_iff hγ).1 h2
      obtain rfl : t = S ∩ Vs β := SetModel.ext fun x => ⟨fun hx => mem_inter.2 ⟨(mem_inter.1 (h3 x hx).1).1, (h3 x hx).2⟩, fun hx =>
        h4 x (mem_inter.1 hx).2 (mem_inter.2 ⟨(mem_inter.1 hx).1, Vs_mono_mem hγ.isOrd hβ _ (mem_inter.1 hx).2⟩)⟩
      exact ⟨β, hβ, h7, h5, (h c β h7 h5).2 (h1 β ▸ h6)⟩

end Up

/-! ### Relations with a witness below `Θ` -/

section Data

variable [IsZF V]

/-- The value of the function `P` at the ordinal `α` and the real `x`. -/
noncomputable def pv (S α x : V) : V := app (prt S 0) (opair α x)

@[defn] protected theorem DT.pv {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => pv (f c) (g c) (h c) := by unfold SetModel.pv; prove_def

/-- The data: `Θ` is a regular cardinal above the size of the reals, and `S` contains a function that maps the reals onto each nonzero ordinal below `Θ`,
a nonempty set of reals, and the operations on reals. -/
structure Dat (Θ S : V) : Prop where
  card : SmallCard Θ
  real : SizeLt (Rl V) Θ
  str : IsStr S
  base : ∃ b, b ∈ prt S 1
  base_sub : prt S 1 ⊆ Rl V
  func : IsFunc (prt S 0) (prod Θ (Rl V)) Θ
  zero : ∀ x, x ∈ Rl V → pv S ∅ x = ∅
  maps : ∀ α, α ∈ Θ → α ≠ ∅ → ∀ x, x ∈ Rl V → pv S α x ∈ α
  onto : ∀ α, α ∈ Θ → ∀ β, β ∈ α → ∃ x, x ∈ Rl V ∧ pv S α x = β

/-- The level `V_γ` satisfies the statement with the code `z` about `l` and `d`. -/
def Wt (S γ z l d : V) : Prop := IsStg γ ∧ z ∈ Rl V ∧ l ∈ Vs γ ∧ d ∈ Vs γ ∧ sq (env S (odd z) γ ![l, d]) ∈ Sat (Vs (nl γ)) (hfe (tg z))

/-- The universal relation: some level below `Θ` satisfies the statement with the code `z` about `l` and `d`. -/
def Tr (Θ S z l d : V) : Prop := ∃ γ, γ ∈ Θ ∧ Wt S γ z l d

end Data

section Calculus

variable [IsZFC V] {k : ℕ} {Θ S : V}

/-- The tuples of elements of `V_Θ`. -/
def Tpl (Θ : V) (c : Fin k → V) : Prop := ∀ i, c i ∈ Vs Θ

/-- On the class `M` the relation `R` says that some level below `Θ` satisfies a first order statement. -/
def Sg (Θ S : V) (M R : (Fin k → V) → Prop) : Prop :=
  ∃ G, Lf S G ∧ ∀ c, Tpl Θ c → M c → (R c ↔ ∃ γ, γ ∈ Stg Θ ∧ (∀ i, c i ∈ Vs γ) ∧ G c γ)

/-- On the class `M` the relation `R` and its negation are relations with a witness. -/
def Dl (Θ S : V) (M R : (Fin k → V) → Prop) : Prop := Sg Θ S M R ∧ Sg Θ S M fun c => ¬ R c

/-- On the class `M` the function `f` has values in `V_Θ`, and its graph is a relation with a witness. -/
def Fn (Θ S : V) (M : (Fin k → V) → Prop) (f : (Fin k → V) → V) : Prop := (∀ c, Tpl Θ c → M c → f c ∈ Vs Θ) ∧
  Sg Θ S (fun c : Fin (k + 1) → V => M (Fin.init c)) fun c => c (Fin.last k) = f (Fin.init c)

theorem Tpl.snoc {c : Fin k → V} (hc : Tpl Θ c) {y : V} (hy : y ∈ Vs Θ) : Tpl Θ (Fin.snoc c y : Fin (k + 1) → V) :=
  Fin.lastCases (by simpa using hy) fun i => by simpa using hc i

theorem Tpl.init {c : Fin (k + 1) → V} (hc : Tpl Θ c) : Tpl Θ (Fin.init c) := fun _ => hc _

omit [IsZFC V] in
theorem DP.allFin : ∀ {m n : ℕ} {P : Fin m → (Fin n → V) → Prop}, (∀ i, DP (P i)) → DP fun c => ∀ i, P i c
  | 0, _, _, _ => (DP.const True).congr fun _ => iff_of_true (fun i => i.elim0) trivial
  | m + 1, _, _, h => ((h 0).and (DP.allFin fun i : Fin m => h i.succ)).congr fun _ => Fin.forall_fin_succ

/-- Finitely many ordinals below `Θ` belong to one stage. -/
theorem exists_stg_fin (hΘ : SmallCard Θ) : ∀ {m : ℕ} (f : Fin m → V), (∀ i, f i ∈ Θ) → ∃ γ, γ ∈ Stg Θ ∧ ∀ i, f i ∈ γ
  | 0, _, _ => let ⟨γ, hγ, _⟩ := exists_stg hΘ hΘ.2.1; ⟨γ, hγ, fun i => i.elim0⟩
  | m + 1, f, h => by
    obtain ⟨γ, hγ, h1⟩ := exists_stg_fin hΘ (fun i : Fin m => f i.succ) fun i => h _
    obtain ⟨γ', hγ', h2⟩ := exists_stg hΘ (hΘ.isOrd.union_mem (mem_Stg.1 hγ).1 (h 0))
    have hO := (mem_Stg.1 hγ').2.isOrd
    have h3 : ∀ {z}, IsOrd z → z ⊆ γ ∪ f 0 → z ∈ γ' := fun hz h4 => hz.mem_of_subset_of_mem hO h4 h2
    exact ⟨γ', hγ', Fin.cases (h3 (hΘ.isOrd.mem (h 0)) fun z hz => mem_union.2 (.inr hz)) fun i =>
      hO.trans (h1 i) (h3 (mem_Stg.1 hγ).2.isOrd fun z hz => mem_union.2 (.inl hz))⟩

/-- A tuple of elements of `V_Θ` belongs to a level. -/
theorem Tpl.exists_stg (hΘ : SmallCard Θ) {c : Fin k → V} (hc : Tpl Θ c) : ∃ γ, γ ∈ Stg Θ ∧ ∀ i, c i ∈ Vs γ :=
  let ⟨γ, hγ, h⟩ := exists_stg_fin hΘ (fun i => rk (c i)) fun i => (mem_Vs hΘ.isOrd).1 (hc i)
  ⟨γ, hγ, fun i => (mem_Vs (mem_Stg.1 hγ).2.isOrd).2 (h i)⟩

theorem Tpl.of_stg (hΘ : SmallCard Θ) {γ : V} (hγ : γ ∈ Stg Θ) {c : Fin k → V} (hc : ∀ i, c i ∈ Vs γ) : Tpl Θ c :=
  fun i => Vs_mono_mem hΘ.isOrd (mem_Stg.1 hγ).1 _ (hc i)

/-- The statement in a relation with a witness can be chosen so that it stays true in larger stages. -/
theorem Sg.exists_rep (hΘ : SmallCard Θ) {M R : (Fin k → V) → Prop} (h : Sg Θ S M R) : ∃ G : (Fin k → V) → V → Prop, Lf S G ∧
    (∀ c γ, G c γ → ∀ i, c i ∈ Vs γ) ∧ (∀ c γ γ', IsStg γ' → γ ∈ γ' → G c γ → G c γ') ∧ (DP fun d : Fin (k + 1) → V => G (Fin.init d) (d (Fin.last k))) ∧
    ∀ c, Tpl Θ c → M c → (R c ↔ ∃ γ, γ ∈ Stg Θ ∧ G c γ) := by
  obtain ⟨G, ⟨r, hr, P, hP, h⟩, hG⟩ := h
  have h0 : Lf S fun c γ => P ⟨V⟩ (env S r γ c) := .of_d0 hP hr
  refine ⟨_, h0.up.congr (G' := fun c γ => (∀ i, c i ∈ Vs γ) ∧ ∃ β, β ∈ γ ∧ IsStg β ∧ (∀ i, c i ∈ Vs β) ∧ P ⟨V⟩ (env S r β c)) fun c γ _ hc => and_iff_right hc,
    fun c γ hc => hc.1, ?_, ?_, fun c hc hM => (hG c hc hM).trans ?_⟩
  · rintro c γ γ' hγ' h1 ⟨h2, β, hβ, h3⟩
    exact ⟨fun i => Vs_mono_mem hγ'.isOrd h1 _ (h2 i), β, hγ'.isOrd.trans hβ h1, h3⟩
  · obtain ⟨φ, -, hφ⟩ := hP
    have h1 : DP fun d : Fin (k + 1) → V => P ⟨V⟩ (env S r (d (Fin.last k)) (Fin.init d)) := by
      refine ((DP.of_formula φ).subst (t := fun i d => env S r (d (Fin.last k)) (Fin.init d) i) fun i => ?_).congr fun d => hφ _ _
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)))) i
      · exact DT.const r
      · change DT fun d : Fin (k + 1) → V => Vs (d (Fin.last k)); prove_def
      · change DT fun d : Fin (k + 1) → V => S ∩ Vs (d (Fin.last k)); prove_def
      · exact DT.const omega
      · exact DT.const (Vs omega)
      · exact DT.init_var i
    have h2 : DP fun d : Fin (k + 1) → V => ∀ i, (Fin.init d : Fin k → V) i ∈ Vs (d (Fin.last k)) :=
      DP.allFin fun i => by change DP fun d : Fin (k + 1) → V => d i.castSucc ∈ Vs (d (Fin.last k)); prove_def
    refine h2.and (.ex (P := fun d β => β ∈ d (Fin.last k) ∧ IsStg β ∧ (∀ i, (Fin.init d : Fin k → V) i ∈ Vs β) ∧ P ⟨V⟩ (env S r β (Fin.init d))) ?_)
    have h3 : ∀ {Q : (Fin k → V) → V → Prop}, (DP fun d : Fin (k + 1) → V => Q (Fin.init d) (d (Fin.last k))) →
        DP fun d : Fin (k + 1 + 1) → V => Q (Fin.init (Fin.init d)) (d (Fin.last (k + 1))) := fun {Q} hQ =>
      (hQ.rename (m := k + 1 + 1) (Fin.lastCases (Fin.last _) fun i => i.castSucc.castSucc)).congr fun d => by
        simp [Fin.init_def, Function.comp_def]
    exact .and (by prove_def) (.and (by prove_def) (.and (h3 (Q := fun c β => ∀ i, c i ∈ Vs β) h2) (h3 (Q := fun c β => P ⟨V⟩ (env S r β c)) h1)))
  · constructor
    · rintro ⟨γ, hγ, h1, h2⟩
      obtain ⟨γ', hγ', h3⟩ := SetModel.exists_stg hΘ (mem_Stg.1 hγ).1
      have h4 := (mem_Stg.1 hγ).2
      exact ⟨γ', hγ', fun i => Vs_mono_mem (mem_Stg.1 hγ').2.isOrd h3 _ (h1 i), γ, h3, h4, h1, (h c γ h4 h1).1 h2⟩
    · rintro ⟨γ, hγ, -, β, hβ, h1, h2, h3⟩
      exact ⟨β, mem_Stg.2 ⟨hΘ.isOrd.trans hβ (mem_Stg.1 hγ).1, h1⟩, h2, (h c β h1 h2).2 h3⟩

namespace Sg

variable {M R R' : (Fin k → V) → Prop}

theorem congr (h : Sg Θ S M R) (h' : ∀ c, Tpl Θ c → M c → (R' c ↔ R c)) : Sg Θ S M R' :=
  let ⟨G, hG, h⟩ := h; ⟨G, hG, fun c hc hM => (h' c hc hM).trans (h c hc hM)⟩

theorem mono (h : Sg Θ S M R) {M' : (Fin k → V) → Prop} (h' : ∀ c, Tpl Θ c → M' c → M c) : Sg Θ S M' R :=
  let ⟨G, hG, h⟩ := h; ⟨G, hG, fun c hc hM => h c hc (h' c hc hM)⟩

/-- The conjunction, where the second relation is used only if the first one is true. -/
theorem and (D : Dat Θ S) (h : Sg Θ S M R) (h' : Sg Θ S (fun c => M c ∧ R c) R') : Sg Θ S M fun c => R c ∧ R' c := by
  obtain ⟨G, hG, h1, h2, -, h3⟩ := h.exists_rep D.card
  obtain ⟨G', hG', -, h2', -, h3'⟩ := h'.exists_rep D.card
  refine ⟨_, hG.and D.str hG', fun c hc hM => ⟨fun ⟨h4, h5⟩ => ?_, fun ⟨γ, hγ, _, h4, h5⟩ => ?_⟩⟩
  · obtain ⟨γ, hγ, h6⟩ := (h3 c hc hM).1 h4
    obtain ⟨γ', hγ', h7⟩ := (h3' c hc ⟨hM, h4⟩).1 h5
    obtain ⟨β, hβ, h8⟩ := exists_stg_fin D.card ![γ, γ'] (by simp [Fin.forall_fin_succ, (mem_Stg.1 hγ).1, (mem_Stg.1 hγ').1])
    have h9 := h2 c γ β (mem_Stg.1 hβ).2 (h8 0) h6
    exact ⟨β, hβ, h1 c β h9, h9, h2' c γ' β (mem_Stg.1 hβ).2 (h8 1) h7⟩
  · have h6 := (h3 c hc hM).2 ⟨γ, hγ, h4⟩
    exact ⟨h6, (h3' c hc ⟨hM, h6⟩).2 ⟨γ, hγ, h5⟩⟩

theorem or (D : Dat Θ S) (h : Sg Θ S M R) (h' : Sg Θ S M R') : Sg Θ S M fun c => R c ∨ R' c := by
  obtain ⟨G, hG, h⟩ := h
  obtain ⟨G', hG', h'⟩ := h'
  refine ⟨_, hG.or D.str hG', fun c hc hM => ?_⟩
  beta_reduce
  rw [h c hc hM, h' c hc hM, ← exists_or]
  exact exists_congr fun γ => by tauto

theorem ex (D : Dat Θ S) {R : (Fin k → V) → V → Prop} (h : Sg Θ S (fun c : Fin (k + 1) → V => M (Fin.init c)) fun c => R (Fin.init c) (c (Fin.last k))) :
    Sg Θ S M fun c => ∃ y, y ∈ Vs Θ ∧ R c y := by
  obtain ⟨G, hG, h1, -, -, h⟩ := h.exists_rep D.card
  refine ⟨_, Lf.ex (G := fun c γ y => G (Fin.snoc c y) γ) (hG.congr fun c γ _ _ => by rw [Fin.snoc_init_self]), fun c hc hM => ?_⟩
  have h2 : ∀ y, y ∈ Vs Θ → (R c y ↔ ∃ γ, γ ∈ Stg Θ ∧ G (Fin.snoc c y) γ) := fun y hy => by
    simpa using h (Fin.snoc c y) (hc.snoc hy) (by simpa using hM)
  constructor
  · rintro ⟨y, hy, h3⟩
    obtain ⟨γ, hγ, h3⟩ := (h2 y hy).1 h3
    have h4 := h1 _ _ h3
    exact ⟨γ, hγ, fun i => by simpa using h4 i.castSucc, y, by simpa using h4 (Fin.last k), h3⟩
  · rintro ⟨γ, hγ, -, y, hy, h3⟩
    have h4 := Vs_mono_mem D.card.isOrd (mem_Stg.1 hγ).1 _ hy
    exact ⟨y, h4, (h2 y h4).2 ⟨γ, hγ, h3⟩⟩

/-- Substitution of functions. -/
theorem comp (D : Dat Θ S) {m : ℕ} {N P : (Fin m → V) → Prop} (h : Sg Θ S N P) {f : Fin m → (Fin k → V) → V} (hf : ∀ i, Fn Θ S M (f i))
    (hN : ∀ c, Tpl Θ c → M c → N fun i => f i c) : Sg Θ S M fun c => P fun i => f i c := by
  obtain ⟨G, hG, -, h2, -, h3⟩ := h.exists_rep D.card
  choose H hH h1' h2' _ h3' using fun i => (hf i).2.exists_rep D.card
  have h4 : ∀ i, Lf S fun (c : Fin (k + m) → V) γ => H i (Fin.snoc (fun j => c (j.castAdd m)) (c (i.natAdd k))) γ := fun i =>
    ((hH i).rename (m := k + m) (Fin.snoc (fun j => j.castAdd m) (i.natAdd k))).congr fun c γ _ _ => by
      refine iff_of_eq (congrArg (H i · γ) (funext fun j => ?_))
      refine Fin.lastCases (by simp) (fun j => by simp) j
  refine ⟨_, Lf.exs (G := fun c γ y => (∀ i, H i (Fin.snoc c (y i)) γ) ∧ G y γ) (.and D.str (.allFin D.str h4) (hG.rename fun i => i.natAdd k)), fun c hc hM => ?_⟩
  have hv : Tpl Θ fun i => f i c := fun i => (hf i).1 c hc hM
  have h5 : ∀ i y, y ∈ Vs Θ → (y = f i c ↔ ∃ γ, γ ∈ Stg Θ ∧ H i (Fin.snoc c y) γ) := fun i y hy => by
    simpa using h3' i (Fin.snoc c y) (hc.snoc hy) (by simpa using hM)
  constructor
  · intro h6
    obtain ⟨γ, hγ, h7⟩ := (h3 _ hv (hN c hc hM)).1 h6
    choose δ hδ h8 using fun i => (h5 i _ (hv i)).1 rfl
    obtain ⟨β, hβ, h9⟩ := exists_stg_fin D.card (Fin.snoc δ γ : Fin (m + 1) → V)
      (Fin.lastCases (by simpa using (mem_Stg.1 hγ).1) fun i => by simpa using (mem_Stg.1 (hδ i)).1)
    obtain ⟨β', hβ', h10⟩ := exists_stg_fin D.card (Fin.snoc (fun i => rk (c i)) β : Fin (k + 1) → V)
      (Fin.lastCases (by simpa using (mem_Stg.1 hβ).1) fun i => by simpa using (mem_Vs D.card.isOrd).1 (hc i))
    have hs := (mem_Stg.1 hβ').2
    have hb : β ∈ β' := by simpa using h10 (Fin.last k)
    have h11 : ∀ i, H i (Fin.snoc c (f i c)) β' := fun i =>
      h2' i _ _ _ hs (hs.isOrd.trans (by simpa using h9 i.castSucc) hb) (h8 i)
    exact ⟨β', hβ', fun i => (mem_Vs hs.isOrd).2 (by simpa using h10 i.castSucc), _, fun i => by simpa using h1' i _ _ (h11 i) (Fin.last k), h11,
      h2 _ _ _ hs (hs.isOrd.trans (by simpa using h9 (Fin.last m)) hb) h7⟩
  · rintro ⟨γ, hγ, -, y, hy, h6, h7⟩
    have h8 : y = fun i => f i c := funext fun i =>
      (h5 i _ (Vs_mono_mem D.card.isOrd (mem_Stg.1 hγ).1 _ (hy i))).2 ⟨γ, hγ, h6 i⟩
    exact (h3 _ hv (hN c hc hM)).2 ⟨γ, hγ, h8 ▸ h7⟩

/-- Quantification over a small set. -/
theorem ball (D : Dat Θ S) {f : (Fin k → V) → V} (hf : Fn Θ S M f) (hs : ∀ c, Tpl Θ c → M c → SizeLt (f c) Θ) {R : (Fin k → V) → V → Prop}
    (h : Sg Θ S (fun c : Fin (k + 1) → V => M (Fin.init c) ∧ c (Fin.last k) ∈ f (Fin.init c)) fun c => R (Fin.init c) (c (Fin.last k))) :
    Sg Θ S M fun c => ∀ y, y ∈ f c → R c y := by
  obtain ⟨G, hG, h1, h2, hd, h3⟩ := h.exists_rep D.card
  obtain ⟨H, hH, h1', h2', -, h3'⟩ := hf.2.exists_rep D.card
  have hT := isTrans_Vs D.card.isOrd
  refine ⟨_, Lf.ex (G := fun c γ a => H (Fin.snoc c a) γ ∧ ∀ y, y ∈ Vs γ → y ∈ a → G (Fin.snoc c y) γ) (.and D.str
    (hH.congr fun c γ _ _ => by rw [Fin.snoc_init_self]) (.all (G := fun c γ y => y ∈ c (Fin.last k) → G (Fin.snoc (Fin.init c) y) γ) (.imp D.str
      (.of_abs (P := fun A c => c (Fin.last (k + 1)) ∈ c (Fin.last k).castSucc) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))
      ((hG.rename (m := k + 1 + 1) (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last _))).congr fun c γ _ _ => ?_)))), fun c hc hM => ?_⟩
  · refine iff_of_eq (congrArg (G · γ) (funext fun j => ?_))
    refine Fin.lastCases (by simp) (fun j => by simp [Fin.init]) j
  have h4 : ∀ y, y ∈ f c → (R c y ↔ ∃ γ, γ ∈ Stg Θ ∧ G (Fin.snoc c y) γ) := fun y hy => by
    simpa using h3 (Fin.snoc c y) (hc.snoc (hT _ (hf.1 c hc hM) _ hy)) (by simpa using ⟨hM, hy⟩)
  have h5 : ∀ y, y ∈ Vs Θ → (y = f c ↔ ∃ γ, γ ∈ Stg Θ ∧ H (Fin.snoc c y) γ) := fun y hy => by
    simpa using h3' (Fin.snoc c y) (hc.snoc hy) (by simpa using hM)
  constructor
  · intro h6
    have hd' : DP fun d : Fin 2 → V => d 1 ∈ Stg Θ ∧ G (Fin.snoc c (d 0)) (d 1) := by
      refine .and (by prove_def) ((hd.subst (t := (Fin.snoc (Fin.snoc (fun i _ => c i) fun d => d 0 : Fin (k + 1) → (Fin 2 → V) → V) fun d => d 1 :
        Fin (k + 1 + 1) → (Fin 2 → V) → V)) fun i => ?_).congr fun d => ?_)
      · refine Fin.lastCases (by simpa using .var 1) (fun i => ?_) i
        refine Fin.lastCases (by simpa using .var 0) (fun i => by simpa using .const (c i)) i
      · simp only [Fin.snoc_last]
        refine iff_of_eq (congrArg (G · (d 1)) (funext fun i => ?_))
        refine Fin.lastCases (by simp [Fin.init]) (fun i => by simp [Fin.init]) i
    obtain ⟨g, hg, h7⟩ := exists_fn (R := fun y γ => γ ∈ Stg Θ ∧ G (Fin.snoc c y) γ) (f c) (fun y hy => (h4 y hy).1 (h6 y hy)) hd'
    obtain ⟨β, hβ, h8⟩ := D.card.bounded (hs c hc hM) (F := app g) (by prove_def) fun y hy => (mem_Stg.1 (h7 y hy).1).1
    obtain ⟨γ, hγ, h9⟩ := (h5 _ (hf.1 c hc hM)).1 rfl
    obtain ⟨γ', hγ', h10⟩ := exists_stg_fin D.card ![β, γ] (by simp [Fin.forall_fin_succ, hβ, (mem_Stg.1 hγ).1])
    have hs' := (mem_Stg.1 hγ').2
    have h11 := h2' _ _ _ hs' (h10 1) h9
    exact ⟨γ', hγ', fun i => by simpa using h1' _ _ h11 i.castSucc, f c, by simpa using h1' _ _ h11 (Fin.last k), h11, fun y _ hy =>
      h2 _ _ _ hs' (hs'.isOrd.trans (h8 y hy) (h10 0)) (h7 y hy).2⟩
  · rintro ⟨γ, hγ, -, a, ha, h6, h7⟩ y hy
    obtain rfl := (h5 a (Vs_mono_mem D.card.isOrd (mem_Stg.1 hγ).1 _ ha)).2 ⟨γ, hγ, h6⟩
    exact (h4 y hy).2 ⟨γ, hγ, h7 y ((mem_Stg.1 hγ).2.isTrans_Vs _ ha _ hy) hy⟩

/-- An absolute relation has a witness. -/
theorem of_lf (D : Dat Θ S) (h : Lf S fun c _ => R c) : Sg Θ S M R :=
  ⟨_, h, fun _ hc _ => ⟨fun h1 => let ⟨γ, hγ, h2⟩ := hc.exists_stg D.card; ⟨γ, hγ, h2, h1⟩, fun ⟨_, _, _, h1⟩ => h1⟩⟩

theorem comp₁ (D : Dat Θ S) {N P : V → Prop} (h : Sg Θ S (fun c : Fin 1 → V => N (c 0)) fun c => P (c 0)) {f : (Fin k → V) → V} (hf : Fn Θ S M f)
    (hN : ∀ c, Tpl Θ c → M c → N (f c)) : Sg Θ S M fun c => P (f c) := h.comp D (f := fun _ => f) (fun _ => hf) hN

theorem comp₂ (D : Dat Θ S) {N P : V → V → Prop} (h : Sg Θ S (fun c : Fin 2 → V => N (c 0) (c 1)) fun c => P (c 0) (c 1)) {f g : (Fin k → V) → V}
    (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hN : ∀ c, Tpl Θ c → M c → N (f c) (g c)) : Sg Θ S M fun c => P (f c) (g c) :=
  h.comp D (f := ![f, g]) (by simp [Fin.forall_fin_succ, *]) hN

theorem comp₃ (D : Dat Θ S) {N P : V → V → V → Prop} (h : Sg Θ S (fun c : Fin 3 → V => N (c 0) (c 1) (c 2)) fun c => P (c 0) (c 1) (c 2)) {f g h : (Fin k → V) → V}
    (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hh : Fn Θ S M h) (hN : ∀ c, Tpl Θ c → M c → N (f c) (g c) (h c)) : Sg Θ S M fun c => P (f c) (g c) (h c) :=
  Sg.comp D (P := fun c => P (c 0) (c 1) (c 2)) (N := fun c => N (c 0) (c 1) (c 2)) ‹_› (f := ![f, g, h]) (by simp [Fin.forall_fin_succ, *]) hN

theorem comp₄ (D : Dat Θ S) {N P : V → V → V → V → Prop} (h' : Sg Θ S (fun c : Fin 4 → V => N (c 0) (c 1) (c 2) (c 3)) fun c => P (c 0) (c 1) (c 2) (c 3))
    {f g h i : (Fin k → V) → V} (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hh : Fn Θ S M h) (hi : Fn Θ S M i) (hN : ∀ c, Tpl Θ c → M c → N (f c) (g c) (h c) (i c)) :
    Sg Θ S M fun c => P (f c) (g c) (h c) (i c) :=
  h'.comp D (f := ![f, g, h, i]) (by simp [Fin.forall_fin_succ, *]) hN

theorem of_dl (h : Dl Θ S M R) : Sg Θ S M R := h.1

end Sg

namespace Dl

variable {M R R' : (Fin k → V) → Prop}

theorem congr (h : Dl Θ S M R) (h' : ∀ c, Tpl Θ c → M c → (R' c ↔ R c)) : Dl Θ S M R' :=
  ⟨h.1.congr h', h.2.congr fun c hc hM => not_congr (h' c hc hM)⟩

theorem mono (h : Dl Θ S M R) {M' : (Fin k → V) → Prop} (h' : ∀ c, Tpl Θ c → M' c → M c) : Dl Θ S M' R := ⟨h.1.mono h', h.2.mono h'⟩

theorem of_lf (D : Dat Θ S) (h : Lf S fun c _ => R c) : Dl Θ S M R := ⟨.of_lf D h, .of_lf D h.not⟩

theorem not (h : Dl Θ S M R) : Dl Θ S M fun c => ¬ R c := ⟨h.2, h.1.congr fun _ _ _ => not_not⟩

/-- The conjunction, where the second relation is used only if the first one is true. -/
theorem and (D : Dat Θ S) (h : Dl Θ S M R) (h' : Dl Θ S (fun c => M c ∧ R c) R') : Dl Θ S M fun c => R c ∧ R' c :=
  ⟨h.1.and D h'.1, (h.2.or D (h.1.and D h'.2)).congr fun _ _ _ => by tauto⟩

/-- The implication, where the second relation is used only if the first one is true. -/
theorem imp (D : Dat Θ S) (h : Dl Θ S M R) (h' : Dl Θ S (fun c => M c ∧ R c) R') : Dl Θ S M fun c => R c → R' c :=
  (h.and D h'.not).not.congr fun _ _ _ => by tauto

/-- The disjunction, where the second relation is used only if the first one is false. -/
theorem or (D : Dat Θ S) (h : Dl Θ S M R) (h' : Dl Θ S (fun c => M c ∧ ¬ R c) R') : Dl Θ S M fun c => R c ∨ R' c :=
  (h.not.and D h'.not).not.congr fun _ _ _ => by tauto

theorem iff (D : Dat Θ S) (h : Dl Θ S M R) (h' : Dl Θ S M R') : Dl Θ S M fun c => R c ↔ R' c :=
  ((h.imp D (h'.mono fun _ _ h => h.1)).and D ((h'.imp D (h.mono fun _ _ h => h.1)).mono fun _ _ h => h.1)).congr fun _ _ _ => by tauto

theorem comp (D : Dat Θ S) {m : ℕ} {N P : (Fin m → V) → Prop} (h : Dl Θ S N P) {f : Fin m → (Fin k → V) → V} (hf : ∀ i, Fn Θ S M (f i))
    (hN : ∀ c, Tpl Θ c → M c → N fun i => f i c) : Dl Θ S M fun c => P fun i => f i c := ⟨h.1.comp D hf hN, h.2.comp D hf hN⟩

theorem comp₁ (D : Dat Θ S) {N P : V → Prop} (h : Dl Θ S (fun c : Fin 1 → V => N (c 0)) fun c => P (c 0)) {f : (Fin k → V) → V} (hf : Fn Θ S M f)
    (hN : ∀ c, Tpl Θ c → M c → N (f c)) : Dl Θ S M fun c => P (f c) := ⟨h.1.comp₁ D hf hN, h.2.comp₁ (P := fun x => ¬ P x) D hf hN⟩

theorem comp₂ (D : Dat Θ S) {N P : V → V → Prop} (h : Dl Θ S (fun c : Fin 2 → V => N (c 0) (c 1)) fun c => P (c 0) (c 1)) {f g : (Fin k → V) → V}
    (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hN : ∀ c, Tpl Θ c → M c → N (f c) (g c)) : Dl Θ S M fun c => P (f c) (g c) :=
  ⟨h.1.comp₂ D hf hg hN, h.2.comp₂ (P := fun x y => ¬ P x y) D hf hg hN⟩

theorem comp₃ (D : Dat Θ S) {N P : V → V → V → Prop} (h' : Dl Θ S (fun c : Fin 3 → V => N (c 0) (c 1) (c 2)) fun c => P (c 0) (c 1) (c 2)) {f g h : (Fin k → V) → V}
    (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hh : Fn Θ S M h) (hN : ∀ c, Tpl Θ c → M c → N (f c) (g c) (h c)) : Dl Θ S M fun c => P (f c) (g c) (h c) :=
  ⟨h'.1.comp₃ D hf hg hh hN, h'.2.comp₃ (P := fun x y z => ¬ P x y z) D hf hg hh hN⟩

theorem comp₄ (D : Dat Θ S) {N P : V → V → V → V → Prop} (h' : Dl Θ S (fun c : Fin 4 → V => N (c 0) (c 1) (c 2) (c 3)) fun c => P (c 0) (c 1) (c 2) (c 3))
    {f g h i : (Fin k → V) → V} (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hh : Fn Θ S M h) (hi : Fn Θ S M i) (hN : ∀ c, Tpl Θ c → M c → N (f c) (g c) (h c) (i c)) :
    Dl Θ S M fun c => P (f c) (g c) (h c) (i c) :=
  ⟨h'.1.comp₄ D hf hg hh hi hN, h'.2.comp₄ (P := fun x y z w => ¬ P x y z w) D hf hg hh hi hN⟩

theorem mem (D : Dat Θ S) {f g : (Fin k → V) → V} (hf : Fn Θ S M f) (hg : Fn Θ S M g) : Dl Θ S M fun c => f c ∈ g c :=
  comp₂ D (P := fun x y => x ∈ y) (N := fun _ _ => True) (.of_lf D (.of_abs (P := fun _ c => c 0 ∈ c 1) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))) hf hg
    fun _ _ _ => trivial

theorem eq (D : Dat Θ S) {f g : (Fin k → V) → V} (hf : Fn Θ S M f) (hg : Fn Θ S M g) : Dl Θ S M fun c => f c = g c :=
  comp₂ D (P := fun x y => x = y) (N := fun _ _ => True) (.of_lf D (.of_abs (P := fun _ c => c 0 = c 1) (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))) hf hg
    fun _ _ _ => trivial

end Dl

namespace Fn

variable {M : (Fin k → V) → Prop} {f g h : (Fin k → V) → V}

theorem mem (hf : Fn Θ S M f) {c : Fin k → V} (hc : Tpl Θ c) (hM : M c) : f c ∈ Vs Θ := hf.1 c hc hM

theorem mono (hf : Fn Θ S M f) {M' : (Fin k → V) → Prop} (h' : ∀ c, Tpl Θ c → M' c → M c) : Fn Θ S M' f :=
  ⟨fun c hc hM => hf.1 c hc (h' c hc hM), hf.2.mono fun _ hc => h' _ hc.init⟩

theorem congr (hf : Fn Θ S M f) (h' : ∀ c, Tpl Θ c → M c → g c = f c) : Fn Θ S M g :=
  ⟨fun c hc hM => h' c hc hM ▸ hf.1 c hc hM, hf.2.congr fun c hc hM => by rw [h' _ hc.init hM]⟩

/-- A function with an absolute graph. -/
theorem of_lf (D : Dat Θ S) (hf : ∀ c, Tpl Θ c → M c → f c ∈ Vs Θ) {G : (Fin (k + 1) → V) → Prop} (h : Lf S fun c _ => G c)
    (h' : ∀ c y, Tpl Θ c → y ∈ Vs Θ → M c → (y = f c ↔ G (Fin.snoc c y))) : Fn Θ S M f :=
  ⟨hf, (Sg.of_lf D h).congr fun c hc hM => by simpa using h' (Fin.init c) _ hc.init (hc (Fin.last k)) hM⟩

theorem var (D : Dat Θ S) (i : Fin k) : Fn Θ S M fun c => c i :=
  of_lf D (fun _ hc _ => hc i) (.of_abs (P := fun _ c => c (Fin.last k) = c i.castSucc) (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) fun c y _ _ _ => by simp

theorem var₁ (D : Dat Θ S) {M : (Fin (k + 1) → V) → Prop} (i : Fin k) : Fn Θ S M fun c => Fin.init c i := var D _

theorem var₂ (D : Dat Θ S) {M : (Fin (k + 2) → V) → Prop} (i : Fin k) : Fn Θ S M fun c => Fin.init (Fin.init c) i := var D i.castSucc.castSucc

theorem var₃ (D : Dat Θ S) {M : (Fin (k + 3) → V) → Prop} (i : Fin k) : Fn Θ S M fun c => Fin.init (Fin.init (Fin.init c)) i :=
  var D i.castSucc.castSucc.castSucc

theorem var₄ (D : Dat Θ S) {M : (Fin (k + 4) → V) → Prop} (i : Fin k) : Fn Θ S M fun c => Fin.init (Fin.init (Fin.init (Fin.init c))) i :=
  var D i.castSucc.castSucc.castSucc.castSucc

theorem var₅ (D : Dat Θ S) {M : (Fin (k + 5) → V) → Prop} (i : Fin k) : Fn Θ S M fun c => Fin.init (Fin.init (Fin.init (Fin.init (Fin.init c)))) i :=
  var D i.castSucc.castSucc.castSucc.castSucc.castSucc

theorem comp (D : Dat Θ S) {m : ℕ} {N : (Fin m → V) → Prop} {F : (Fin m → V) → V} (h : Fn Θ S N F) {f : Fin m → (Fin k → V) → V} (hf : ∀ i, Fn Θ S M (f i))
    (hN : ∀ c, Tpl Θ c → M c → N fun i => f i c) : Fn Θ S M fun c => F fun i => f i c := by
  refine ⟨fun c hc hM => h.1 _ (fun i => (hf i).1 c hc hM) (hN c hc hM), ?_⟩
  have h1 : ∀ i, Fn Θ S (fun c : Fin (k + 1) → V => M (Fin.init c)) fun c => f i (Fin.init c) := fun i =>
    ⟨fun c hc hM => (hf i).1 _ hc.init hM, ((hf i).2.comp D (f := (Fin.snoc (fun i c => c i.castSucc.castSucc) fun c => c (Fin.last (k + 1)) :
      Fin (k + 1) → (Fin (k + 1 + 1) → V) → V)) (Fin.lastCases (by simpa using var D _) fun i => by simpa using var D _) fun c _ hM => by
        simpa [Fin.init_def] using hM).congr fun c _ _ => by simp [Fin.init_def]⟩
  exact (h.2.comp D (f := (Fin.snoc (fun i c => f i (Fin.init c)) fun c => c (Fin.last k) : Fin (m + 1) → (Fin (k + 1) → V) → V))
    (Fin.lastCases (by simpa using var D _) fun i => by simpa using h1 i) fun c hc hM => by simpa [Fin.init_def] using hN _ hc.init hM).congr
      fun c _ _ => by simp [Fin.init_def]

/-- Weakening by one variable. -/
theorem init (D : Dat Θ S) (hf : Fn Θ S M f) : Fn Θ S (fun c : Fin (k + 1) → V => M (Fin.init c)) fun c => f (Fin.init c) :=
  comp D (F := f) hf (f := fun i c => c i.castSucc) (fun _ => var D _) fun _ _ h => h

/-- Weakening by one variable with a condition. -/
theorem weak (D : Dat Θ S) (hf : Fn Θ S M f) {Q : (Fin (k + 1) → V) → Prop} : Fn Θ S (fun c : Fin (k + 1) → V => M (Fin.init c) ∧ Q c) fun c => f (Fin.init c) :=
  (hf.init D).mono fun _ _ h => h.1

theorem comp₁ (D : Dat Θ S) {N : V → Prop} {F : V → V} (h : Fn Θ S (fun c : Fin 1 → V => N (c 0)) fun c => F (c 0)) (hf : Fn Θ S M f)
    (hN : ∀ c, Tpl Θ c → M c → N (f c)) : Fn Θ S M fun c => F (f c) := h.comp D (f := fun _ => f) (fun _ => hf) hN

theorem comp₂ (D : Dat Θ S) {N : V → V → Prop} {F : V → V → V} (h : Fn Θ S (fun c : Fin 2 → V => N (c 0) (c 1)) fun c => F (c 0) (c 1)) (hf : Fn Θ S M f)
    (hg : Fn Θ S M g) (hN : ∀ c, Tpl Θ c → M c → N (f c) (g c)) : Fn Θ S M fun c => F (f c) (g c) :=
  h.comp D (f := ![f, g]) (by simp [Fin.forall_fin_succ, *]) hN

theorem comp₃ (D : Dat Θ S) {N : V → V → V → Prop} {F : V → V → V → V} (h' : Fn Θ S (fun c : Fin 3 → V => N (c 0) (c 1) (c 2)) fun c => F (c 0) (c 1) (c 2))
    (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hh : Fn Θ S M h) (hN : ∀ c, Tpl Θ c → M c → N (f c) (g c) (h c)) : Fn Θ S M fun c => F (f c) (g c) (h c) :=
  h'.comp D (f := ![f, g, h]) (by simp [Fin.forall_fin_succ, *]) hN

end Fn

namespace Dl

variable {M R : (Fin k → V) → Prop}

theorem ball (D : Dat Θ S) {f : (Fin k → V) → V} (hf : Fn Θ S M f) (hs : ∀ c, Tpl Θ c → M c → SizeLt (f c) Θ) {R : (Fin k → V) → V → Prop}
    (h : Dl Θ S (fun c : Fin (k + 1) → V => M (Fin.init c) ∧ c (Fin.last k) ∈ f (Fin.init c)) fun c => R (Fin.init c) (c (Fin.last k))) :
    Dl Θ S M fun c => ∀ y, y ∈ f c → R c y := by
  refine ⟨.ball D hf hs h.1, (Sg.ex D (R := fun c y => y ∈ f c ∧ ¬ R c y) (.and D (Dl.mem D (.var D _) (hf.init D)).1 h.2)).congr fun c hc hM => ?_⟩
  push Not
  exact exists_congr fun y => ⟨fun h => ⟨isTrans_Vs D.card.isOrd _ (hf.1 c hc hM) _ h.1, h⟩, fun h => h.2⟩

theorem bex (D : Dat Θ S) {f : (Fin k → V) → V} (hf : Fn Θ S M f) (hs : ∀ c, Tpl Θ c → M c → SizeLt (f c) Θ) {R : (Fin k → V) → V → Prop}
    (h : Dl Θ S (fun c : Fin (k + 1) → V => M (Fin.init c) ∧ c (Fin.last k) ∈ f (Fin.init c)) fun c => R (Fin.init c) (c (Fin.last k))) :
    Dl Θ S M fun c => ∃ y, y ∈ f c ∧ R c y := (ball D (R := fun c y => ¬ R c y) hf hs h.not).not.congr fun _ _ _ => by simp

end Dl

/-- Quantification over the elements of a set. -/
theorem Sg.bex {M : (Fin k → V) → Prop} (D : Dat Θ S) {f : (Fin k → V) → V} (hf : Fn Θ S M f) {R : (Fin k → V) → V → Prop}
    (h : Sg Θ S (fun c : Fin (k + 1) → V => M (Fin.init c) ∧ c (Fin.last k) ∈ f (Fin.init c)) fun c => R (Fin.init c) (c (Fin.last k))) :
    Sg Θ S M fun c => ∃ y, y ∈ f c ∧ R c y :=
  (Sg.ex D (R := fun c y => y ∈ f c ∧ R c y) (.and D (Dl.mem D (.var D _) (hf.init D)).1 h)).congr fun c hc hM =>
    exists_congr fun _ => ⟨fun h => ⟨isTrans_Vs D.card.isOrd _ (hf.1 c hc hM) _ h.1, h⟩, fun h => h.2⟩

end Calculus

/-! ### The functions and relations of the data -/

section Bounded

variable [IsZF V]

theorem D0.isOrd {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) : D0 fun A c => IsOrd (f A c) :=
  .and (.isTrans hf) (.ball hf (.isTrans ⟨_, fun _ _ => rfl⟩))

theorem D0.isLim {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) : D0 fun A c => IsLim (f A c) :=
  (D0.and (.isOrd hf) (.and (.bex (P := fun _ _ _ => ¬ False) hf (D0.not ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩)) (.ball (P := fun A c β => ∃ β', β' ∈ f A c ∧ β' = succ β) hf (.bex hf.init
    (.isSucc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))).congr fun A c => and_congr_right fun _ => and_congr (by simp) (by simp)

theorem exists_mem_tuple : ∀ {m : ℕ} (c : Fin m → V), ∃ M : V, ∀ i, c i ∈ M
  | 0, _ => ⟨∅, fun i => i.elim0⟩
  | m + 1, c => let ⟨M, h⟩ := exists_mem_tuple fun i : Fin m => c i.castSucc
    ⟨M ∪ upair (c (Fin.last m)) (c (Fin.last m)), Fin.lastCases (mem_union.2 (.inr (by simp))) fun i => mem_union.2 (.inl (h i))⟩

theorem mem_sq : ∀ {m : ℕ} {c : Fin m → V} {p : V}, p ∈ sq c ↔ ∃ i : Fin m, p = opair (num i) (c i)
  | 0, _, _ => iff_of_false (notMem_empty _) fun ⟨i, _⟩ => i.elim0
  | m + 1, c, p => by
    obtain ⟨M, hM⟩ := exists_mem_tuple c
    have h : dom (sq fun i : Fin m => c i.castSucc) = num m := (isFunc_sq fun _ => hM _).dom_eq
    rw [sq, snoc, mem_union, mem_sq, mem_upair, or_self, Fin.exists_fin_succ', h]; simp

theorem D0.isSq {m : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A} {g : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) (hg : ∀ i, Vr (g i)) :
    D0 fun A c => f A c = sq fun i => g i A c := by
  refine (D0.and (D0.allFin (P := fun i A c => opair (num i) (g i A c) ∈ f A c) fun i => .tagMem i hf (hg i)) (.ball (P := fun A c p => ¬ ∀ i : Fin m, ¬ p = opair (num i) (g i A c)) hf
    (.not (D0.allFin fun i => .not (.isTag i ⟨_, fun _ _ => rfl⟩ (hg i).init))))).congr fun A c => ?_
  constructor
  · intro h
    rw [h]
    exact ⟨fun i => mem_sq.2 ⟨i, rfl⟩, fun p hp => by simpa using mem_sq.1 hp⟩
  · rintro ⟨h1, h2⟩
    refine SetModel.ext fun p => ⟨fun hp => mem_sq.2 (by simpa using h2 p hp), fun hp => ?_⟩
    obtain ⟨i, rfl⟩ := mem_sq.1 hp
    exact h1 i

/-- `u` is a level `V_η` for a limit ordinal `η > ω`. -/
def IsLev (u : V) : Prop := ∃ η, IsLim η ∧ omega ∈ η ∧ u = Vs η

@[defn] protected theorem DP.isLev {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsLev (f c) := by unfold SetModel.IsLev; prove_def

end Bounded

section Base

variable [IsZFC V] {k : ℕ} {Θ S : V}

theorem isLev_iff {γ u : V} (h : IsStg γ) (hu : u ∈ Vs γ) : IsLev u ↔ IsLvl (Vs γ) u := by
  constructor
  · rintro ⟨η, h1, h2, rfl⟩
    refine isLvl_Vs h.isLim h1 h2 ?_
    have h3 := (mem_Vs h.isOrd).1 hu
    exact h1.1.mem_of_subset_of_mem h.isOrd (fun z hz => by rw [← rk_ord (h1.1.mem hz)]; exact rk_mem (ord_mem_Vs h1 hz)) h3
  · exact fun h1 => let ⟨h2, h3, _, h4⟩ := IsLvl.eq_Vs h.isLim h1; ⟨_, h2, h3, h4⟩

theorem Lf.isLev (i : Fin k) : Lf S fun c _ => IsLev (c i) :=
  (Lf.of_d0 (P := fun _ c => LvD (c 3) (c 4) (c 1) (c (i.addNat 5))) (.lvD ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    (cstR_mem empty_mem_omega)).congr fun _ _ hγ hc => isLev_iff hγ (hc i)

theorem Lf.isStg (i : Fin k) : Lf S fun c _ => IsStg (c i) :=
  (Lf.of_d0 (P := fun _ c => IsLim (c (i.addNat 5)) ∧ c 3 ∈ c (i.addNat 5) ∧ ∀ α, α ∈ c (i.addNat 5) → ∃ β, β ∈ c (i.addNat 5) ∧ α ∈ β ∧ IsLim β)
    (.and (.isLim ⟨_, fun _ _ => rfl⟩) (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.ball ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.and
      (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.isLim ⟨_, fun _ _ => rfl⟩)))))) (cstR_mem empty_mem_omega)).congr fun _ _ _ _ => Iff.rfl

theorem Lf.memS (i : Fin k) : Lf S fun c _ => c i ∈ S :=
  (Lf.of_d0 (P := fun _ c => c (i.addNat 5) ∈ c 2) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (cstR_mem empty_mem_omega)).congr fun _ _ _ hc =>
    (mem_inter.trans (and_iff_left (hc i))).symm

theorem Lf.tag (j : ℕ) (i : Fin k) : Lf S fun c _ => c i ∈ prt S j :=
  (Lf.of_d0 (P := fun _ c => opair (num j) (c (i.addNat 5)) ∈ c 2) (.tagMem j ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (cstR_mem empty_mem_omega)).congr
    fun _ _ hγ hc => (tag_mem_inter hγ j (hc i)).symm

namespace Dl

variable {M : (Fin k → V) → Prop} {f g : (Fin k → V) → V} (D : Dat Θ S)

include D

/-- An absolute relation given by a bounded formula. -/
theorem of_d0 {P : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hP : D0 P) : Dl Θ S M fun c => P ⟨V⟩ c := .of_lf D (.of_abs hP)

theorem subset (hf : Fn Θ S M f) (hg : Fn Θ S M g) : Dl Θ S M fun c => f c ⊆ g c :=
  comp₂ D (P := fun x y => x ⊆ y) (N := fun _ _ => True) (.of_d0 D (P := fun _ c => ∀ x, x ∈ c 0 → x ∈ c 1) (.subset ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) hf hg
    fun _ _ _ => trivial

theorem isOrd (hf : Fn Θ S M f) : Dl Θ S M fun c => IsOrd (f c) :=
  comp₁ D (P := IsOrd) (N := fun _ => True) (.of_d0 D (P := fun _ c => IsOrd (c 0)) (.isOrd ⟨_, fun _ _ => rfl⟩)) hf fun _ _ _ => trivial

theorem isFn (hf : Fn Θ S M f) (hg : Fn Θ S M g) : Dl Θ S M fun c => IsFn (f c) (g c) :=
  comp₂ D (P := IsFn) (N := fun _ _ => True) (.of_d0 D (P := fun _ c => IsFn (c 0) (c 1)) (.isFn ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) hf hg fun _ _ _ => trivial

theorem isStg (hf : Fn Θ S M f) : Dl Θ S M fun c => IsStg (f c) :=
  comp₁ D (P := IsStg) (N := fun _ => True) (.of_lf D (Lf.isStg 0)) hf fun _ _ _ => trivial

theorem tag (j : ℕ) (hf : Fn Θ S M f) : Dl Θ S M fun c => f c ∈ prt S j :=
  comp₁ D (P := fun x => x ∈ prt S j) (N := fun _ => True) (.of_lf D (Lf.tag j 0)) hf fun _ _ _ => trivial

end Dl

namespace Fn

variable {M : (Fin k → V) → Prop} {f g h : (Fin k → V) → V}

/-- A function whose graph has a witness. -/
theorem of_graph (hf : ∀ c, Tpl Θ c → M c → f c ∈ Vs Θ) {G : (Fin (k + 1) → V) → Prop} (h : Sg Θ S (fun c : Fin (k + 1) → V => M (Fin.init c)) G)
    (h' : ∀ c y, Tpl Θ c → y ∈ Vs Θ → M c → (y = f c ↔ G (Fin.snoc c y))) : Fn Θ S M f :=
  ⟨hf, h.congr fun c hc hM => by simpa using h' (Fin.init c) _ hc.init (hc (Fin.last k)) hM⟩

variable (D : Dat Θ S)

include D

theorem isLim : IsLim Θ := D.card.1.1

theorem real {a : V} (ha : a ∈ Rl V) : Fn Θ S M fun _ => a := by
  have h : ∀ γ, IsStg γ → a ∈ Vs γ := fun γ hγ => mem_Vs_of_mem_Rl hγ ha
  obtain ⟨γ, hγ, -⟩ := exists_stg D.card D.card.2.1
  exact of_lf D (fun _ _ _ => Vs_mono_mem D.card.isOrd (mem_Stg.1 hγ).1 _ (h γ (mem_Stg.1 hγ).2)) (G := fun c => c (Fin.last k) = a)
    (Lf.of_d0 (P := fun _ c => c (Fin.last (k + 5)) = c 0) (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ha) fun c y _ _ _ => by simp

theorem omega : Fn Θ S M fun _ => omega :=
  of_lf D (fun _ _ _ => ord_mem_Vs (isLim D) D.card.2.1) (G := fun c => c (Fin.last k) = SetModel.omega)
    (Lf.of_d0 (P := fun _ c => c (Fin.last (k + 5)) = c 3) (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (cstR_mem empty_mem_omega)) fun c y _ _ _ => by simp

theorem Vomega : Fn Θ S M fun _ => Vs SetModel.omega :=
  of_lf D (fun _ _ _ => Vs_mem_Vs (isLim D) D.card.2.1) (G := fun c => c (Fin.last k) = Vs SetModel.omega)
    (Lf.of_d0 (P := fun _ c => c (Fin.last (k + 5)) = c 4) (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (cstR_mem empty_mem_omega)) fun c y _ _ _ => by simp

theorem num (j : ℕ) : Fn Θ S M fun _ => num j :=
  of_lf D (fun _ _ _ => ord_mem_Vs (isLim D) (D.card.isOrd.trans (num_mem_omega j) D.card.2.1))
    (.of_abs (P := fun _ c => c (Fin.last k) = SetModel.num j) (.isNum j ⟨_, fun _ _ => rfl⟩))
    fun c y _ _ _ => by simp

theorem empty : Fn Θ S M fun _ => ∅ := num D 0

theorem opair (hf : Fn Θ S M f) (hg : Fn Θ S M g) : Fn Θ S M fun c => opair (f c) (g c) :=
  comp₂ D (N := fun _ _ => True) (of_lf D (fun _ hc _ => opair_mem_Vs (isLim D) (hc 0) (hc 1)) (.of_abs (P := fun _ c => c 2 = SetModel.opair (c 0) (c 1))
    (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) fun _ _ _ _ _ => Iff.rfl) hf hg fun _ _ _ => trivial

theorem app (hf : Fn Θ S M f) (hg : Fn Θ S M g) : Fn Θ S M fun c => app (f c) (g c) :=
  comp₂ D (N := fun _ _ => True) (of_lf D (fun _ hc _ => app_mem_Vs (isLim D) (hc 0)) (.of_abs (P := fun _ c => c 2 = SetModel.app (c 0) (c 1))
    (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) fun _ _ _ _ _ => Iff.rfl) hf hg fun _ _ _ => trivial

theorem succ (hf : Fn Θ S M f) : Fn Θ S M fun c => succ (f c) :=
  comp₁ D (N := fun _ => True) (of_lf D (fun _ hc _ => union_mem_Vs (isLim D) (hc 0) (upair_mem_Vs (isLim D) (hc 0) (hc 0))) (.of_abs (P := fun _ c => c 1 = SetModel.succ (c 0))
    (.isSucc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) fun _ _ _ _ _ => Iff.rfl) hf fun _ _ _ => trivial

/-- The set of the elements with an absolute property. -/
theorem of_mem_iff {X : V} (hX : X ∈ Vs Θ) (h : Lf S fun (c : Fin 1 → V) _ => c 0 ∈ X) (hX' : ∀ γ, IsStg γ → X ⊆ Vs γ) : Fn Θ S M fun _ => X := by
  refine of_lf D (fun _ _ _ => hX) (G := fun c => c (Fin.last k) = X) ?_ fun c y _ _ _ => by simp
  refine (Lf.all (G := fun (c : Fin (k + 1) → V) _ y => y ∈ c (Fin.last k) ↔ y ∈ X) (.iff D.str (.of_abs (P := fun _ c => c (Fin.last (k + 1)) ∈ c (Fin.last k).castSucc)
    (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) (h.rename fun _ => Fin.last (k + 1)))).congr fun c γ hγ hc => ?_
  refine ⟨fun h y _ => h ▸ Iff.rfl, fun h => SetModel.ext fun y => ⟨fun hy => (h y (hγ.isTrans_Vs _ (hc _) _ hy)).1 hy, fun hy => (h y (hX' γ hγ _ hy)).2 hy⟩⟩

theorem reals : Fn Θ S M fun _ => Rl V := by
  obtain ⟨γ, hγ, -⟩ := exists_stg D.card D.card.2.1
  refine of_mem_iff D (Vs_mono_mem D.card.isOrd (mem_Stg.1 hγ).1 _ (Rl_mem_Vs (mem_Stg.1 hγ).2)) ((Lf.of_d0 (P := fun _ c => IsFunc (c 5) (c 3) (c 3))
    (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (cstR_mem empty_mem_omega)).congr fun c γ _ _ => mem_Rl)
      fun γ hγ x hx => mem_Vs_of_mem_Rl hγ hx

/-- The set `B` of the data. -/
theorem base : Fn Θ S M fun _ => prt S 1 := by
  obtain ⟨γ, hγ, -⟩ := exists_stg D.card D.card.2.1
  exact of_mem_iff D (isTrans_mem_Vs (isLim D) D.base_sub (Vs_mono_mem D.card.isOrd (mem_Stg.1 hγ).1 _ (Rl_mem_Vs (mem_Stg.1 hγ).2))) (Lf.tag 1 0)
    fun γ hγ x hx => mem_Vs_of_mem_Rl hγ (D.base_sub x hx)

/-- An operation whose graph is a part of `S`. -/
theorem of_tag {j : ℕ} {X : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (hj : prt S j = lam X F) (hX : ∀ x, x ∈ X → F x ∈ Vs Θ) (hf : Fn Θ S M f)
    (hM : ∀ c, Tpl Θ c → M c → f c ∈ X) : Fn Θ S M fun c => F (f c) := by
  refine comp₁ D (N := fun x => x ∈ X) (of_graph (G := fun c => SetModel.opair (c 0) (c 1) ∈ prt S j) (fun c _ h => hX _ h) (Dl.tag D j (opair D (var D 0) (var D 1))).1
    fun c y _ _ h => ?_) hf hM
  change _ ↔ SetModel.opair (c 0) y ∈ prt S j
  rw [hj, (isFn_lam X hF).opair_mem_iff h, app_lam h hF]

theorem mem_of_real {x : V} (hx : x ∈ Rl V) : x ∈ Vs Θ := by
  obtain ⟨γ, hγ, -⟩ := exists_stg D.card D.card.2.1
  exact Vs_mono_mem D.card.isOrd (mem_Stg.1 hγ).1 _ (mem_Vs_of_mem_Rl (mem_Stg.1 hγ).2 hx)

theorem mem_of_Vomega {x : V} (hx : x ∈ Vs (SetModel.omega : V)) : x ∈ Vs Θ := Vs_mono_mem D.card.isOrd D.card.2.1 _ hx

theorem evn (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → f c ∈ Rl V) : Fn Θ S M fun c => evn (f c) :=
  of_tag D (by prove_def) D.str.evn (fun _ hx => mem_of_real D (evn_mem hx)) hf hM

theorem odd (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → f c ∈ Rl V) : Fn Θ S M fun c => odd (f c) :=
  of_tag D (by prove_def) D.str.odd (fun _ hx => mem_of_real D (odd_mem hx)) hf hM

theorem cstR (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → f c ∈ (SetModel.omega : V)) : Fn Θ S M fun c => cstR (f c) :=
  of_tag D (by prove_def) D.str.cst (fun _ hx => mem_of_real D (cstR_mem hx)) hf hM

theorem hfe (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → f c ∈ (SetModel.omega : V)) : Fn Θ S M fun c => hfe (f c) :=
  of_tag D (by prove_def) D.str.hfe (fun _ hx => mem_of_Vomega D (hfe_mem hx)) hf hM

theorem tg (hf : Fn Θ S M f) : Fn Θ S M fun c => tg (f c) := app D hf (empty D)

theorem jn (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hM : ∀ c, Tpl Θ c → M c → f c ∈ Rl V ∧ g c ∈ Rl V) : Fn Θ S M fun c => jn (f c) (g c) := by
  refine comp₂ D (N := fun x y => x ∈ Rl V ∧ y ∈ Rl V) (of_graph (G := fun c => c 2 ∈ Rl V ∧ SetModel.evn (c 2) = c 0 ∧ SetModel.odd (c 2) = c 1)
    (fun c _ h => mem_of_real D (jn_mem h.1 h.2)) (Dl.and D (.mem D (var D 2) (reals D)) (.and D (.eq D (evn D (var D 2) fun _ _ h => h.2) (var D 0))
      (.eq D (odd D (var D 2) fun _ _ h => h.1.2) (var D 1)))).1 fun c y _ _ h => ?_) hf hg hM
  change _ ↔ y ∈ Rl V ∧ SetModel.evn y = c 0 ∧ SetModel.odd y = c 1
  constructor
  · rintro rfl; exact ⟨jn_mem h.1 h.2, evn_jn h.1 h.2, odd_jn h.1 h.2⟩
  · rintro ⟨h1, h2, h3⟩; rw [← h2, ← h3, jn_evn_odd h1]

theorem mk (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hM : ∀ c, Tpl Θ c → M c → f c ∈ (SetModel.omega : V) ∧ g c ∈ Rl V) : Fn Θ S M fun c => mk (f c) (g c) :=
  jn D (cstR D hf fun c hc h => (hM c hc h).1) hg fun c hc h => ⟨cstR_mem (hM c hc h).1, (hM c hc h).2⟩

theorem row (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hM : ∀ c, Tpl Θ c → M c → f c ∈ (SetModel.omega : V) ∧ g c ∈ Rl V) : Fn Θ S M fun c => row (f c) (g c) := by
  refine comp₂ D (N := fun x y => x ∈ (SetModel.omega : V) ∧ y ∈ Rl V) (of_graph (G := fun c => SetModel.opair (SetModel.opair (c 0) (c 1)) (c 2) ∈ prt S 8)
    (fun c _ h => mem_of_real D (row_mem h.2 h.1)) (Dl.tag D 8 (opair D (opair D (var D 0) (var D 1)) (var D 2))).1 fun c y _ _ h => ?_) hf hg hM
  change _ ↔ SetModel.opair (SetModel.opair (c 0) (c 1)) y ∈ prt S 8
  rw [D.str.row, rowG, mem_sep]
  constructor
  · rintro rfl
    exact ⟨opair_mem_prod.2 ⟨opair_mem_prod.2 h, row_mem h.2 h.1⟩, _, _, h.1, h.2, rfl⟩
  · rintro ⟨-, n, x, -, -, h1⟩
    obtain ⟨h2, h3⟩ := opair_inj.1 h1
    obtain ⟨h4, h5⟩ := opair_inj.1 h2
    rw [h3, h4, h5]

theorem cf (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hM : ∀ c, Tpl Θ c → M c → f c ∈ Rl V ∧ g c ∈ Rl V) : Fn Θ S M fun c => cf (f c) (g c) := by
  refine comp₂ D (N := fun x y => x ∈ Rl V ∧ y ∈ Rl V) (of_graph (G := fun c => SetModel.opair (SetModel.opair (c 0) (c 1)) (c 2) ∈ prt S 9)
    (fun c _ h => mem_of_real D (cf_mem h.1 h.2)) (Dl.tag D 9 (opair D (opair D (var D 0) (var D 1)) (var D 2))).1 fun c y _ _ h => ?_) hf hg hM
  change _ ↔ SetModel.opair (SetModel.opair (c 0) (c 1)) y ∈ prt S 9
  rw [D.str.cf, cfG, mem_sep]
  constructor
  · rintro rfl
    exact ⟨opair_mem_prod.2 ⟨opair_mem_prod.2 h, cf_mem h.1 h.2⟩, _, _, h.1, h.2, rfl⟩
  · rintro ⟨-, n, x, -, -, h1⟩
    obtain ⟨h2, h3⟩ := opair_inj.1 h1
    obtain ⟨h4, h5⟩ := opair_inj.1 h2
    rw [h3, h4, h5]

theorem pv (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hM : ∀ c, Tpl Θ c → M c → f c ∈ Θ ∧ g c ∈ Rl V) : Fn Θ S M fun c => pv S (f c) (g c) := by
  refine comp₂ D (N := fun x y => x ∈ Θ ∧ y ∈ Rl V) (of_graph (G := fun c => SetModel.opair (SetModel.opair (c 0) (c 1)) (c 2) ∈ prt S 0)
    (fun c _ h => ord_mem_Vs (isLim D) (D.func.app_mem (opair_mem_prod.2 h))) (Dl.tag D 0 (opair D (opair D (var D 0) (var D 1)) (var D 2))).1 fun c y _ _ h => ?_) hf hg hM
  exact (D.func.opair_mem_iff (opair_mem_prod.2 h)).symm

/-- The part of a small set that is given by a relation. -/
theorem sep (hf : Fn Θ S M f) (hs : ∀ c, Tpl Θ c → M c → SizeLt (f c) Θ) {R : (Fin k → V) → V → Prop} (hd : ∀ c, DP fun d : Fin 1 → V => R c (d 0))
    (h : Dl Θ S (fun c : Fin (k + 1) → V => M (Fin.init c) ∧ c (Fin.last k) ∈ f (Fin.init c)) fun c => R (Fin.init c) (c (Fin.last k))) :
    Fn Θ S M fun c => sep (f c) (R c) := by
  refine of_graph (G := fun c => c (Fin.last k) ⊆ f (Fin.init c) ∧ ∀ y, y ∈ f (Fin.init c) → (y ∈ c (Fin.last k) ↔ R (Fin.init c) y))
    (fun c hc hM => isTrans_mem_Vs (isLim D) (fun x hx => ((mem_sep (hd c)).1 hx).1) (hf.1 c hc hM))
    (Dl.and D (.subset D (var D _) (hf.init D)) (.ball D ((hf.init D).mono fun _ _ h => h.1) (fun c hc hM => hs _ hc.init hM.1)
      (.iff D (.mem D (var D _) (var D (Fin.last k).castSucc)) ?_))).1
      fun c y _ _ hM => ?_
  · refine (h.comp D (f := (Fin.snoc (fun i c => c i.castSucc.castSucc) fun c => c (Fin.last (k + 1)) : Fin (k + 1) → (Fin (k + 1 + 1) → V) → V))
      (Fin.lastCases (by simpa using var D _) fun i => by simpa using var D _) fun c _ hM => ?_).congr fun c _ _ => by simp [Fin.init_def]
    simpa [Fin.init_def] using ⟨hM.1.1, hM.2⟩
  · simp only [Fin.snoc_last, Fin.init_snoc]
    constructor
    · rintro rfl
      exact ⟨fun x hx => ((mem_sep (hd c)).1 hx).1, fun x hx => (mem_sep (hd c)).trans (and_iff_right hx)⟩
    · rintro ⟨h1, h2⟩
      exact SetModel.ext fun x => ⟨fun hx => (mem_sep (hd c)).2 ⟨h1 x hx, (h2 x (h1 x hx)).1 hx⟩, fun hx =>
        let ⟨h3, h4⟩ := (mem_sep (hd c)).1 hx; (h2 x h3).2 h4⟩

end Fn

/-- The relation `x ∈ Uc a c e` for sets of reals `a` and `c`. -/
theorem Dl.uc {M : (Fin k → V) → Prop} {f g h i : (Fin k → V) → V} (D : Dat Θ S) (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hh : Fn Θ S M h) (hi : Fn Θ S M i)
    (hM : ∀ c, Tpl Θ c → M c → f c ⊆ Rl V ∧ g c ⊆ Rl V ∧ h c ∈ Rl V) : Dl Θ S M fun c => i c ∈ Uc (f c) (g c) (h c) := by
  refine (Dl.tag D 10 (.opair D (.opair D (.opair D hf hg) hh) hi)).congr fun c hc h1 => ?_
  obtain ⟨h2, h3, h4⟩ := hM c hc h1
  rw [D.str.uc, UcG, mem_sep]
  constructor
  · exact fun h5 => ⟨opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨mem_power.2 h2, mem_power.2 h3⟩, h4⟩, Uc_subset _ _ _ _ h5⟩, _, _, _, _, h5, rfl⟩
  · rintro ⟨-, a, c', e, x, h5, h6⟩
    obtain ⟨h6, h7⟩ := opair_inj.1 h6
    obtain ⟨h6, h8⟩ := opair_inj.1 h6
    obtain ⟨h6, h9⟩ := opair_inj.1 h6
    rwa [h6, h7, h8, h9]

/-! ### The universal relation -/

/-- Quantification over an element of the tuple. -/
theorem Lf.ball (hS : IsStr S) (i : Fin k) {G : (Fin k → V) → V → V → Prop} (h : Lf S fun (c : Fin (k + 1) → V) γ => G (Fin.init c) γ (c (Fin.last k))) :
    Lf S fun c γ => ∀ y, y ∈ c i → G c γ y :=
  (Lf.all (G := fun c γ y => y ∈ c i → G c γ y) (.imp hS (.of_abs (P := fun _ c => c (Fin.last k) ∈ c i.castSucc) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) h)).congr
    fun _ _ hγ hc => ⟨fun h y _ => h y, fun h y hy => h y (hγ.isTrans_Vs _ (hc i) _ hy) hy⟩

theorem Dat.ord_mem (D : Dat Θ S) {x : V} (h : IsOrd x) (hx : x ∈ Vs Θ) : x ∈ Θ := by rw [← rk_ord h]; exact (mem_Vs D.card.isOrd).1 hx

theorem Dat.sizeLt (_ : Dat Θ S) {x : V} (hx : x ∈ Θ) : SizeLt x Θ := ⟨x, hx, .refl _⟩

theorem sq_mem_Vs {l : V} (hl : IsLim l) (hω : omega ∈ l) : ∀ {m : ℕ} {c : Fin m → V}, (∀ i, c i ∈ Vs l) → sq c ∈ Vs l
  | 0, _, _ => ord_mem_Vs hl (hl.1.trans empty_mem_omega hω)
  | m + 1, c, h => by
    have h1 : dom (sq fun i : Fin m => c i.castSucc) = num m := (isFunc_sq fun i => h _).dom_eq
    have h2 := opair_mem_Vs hl (ord_mem_Vs hl (hl.1.trans (num_mem_omega m) hω)) (h (Fin.last m))
    rw [sq, snoc, h1]
    exact union_mem_Vs hl (sq_mem_Vs hl hω fun i => h _) (upair_mem_Vs hl h2 h2)

namespace Fn

variable {M : (Fin k → V) → Prop} {f : (Fin k → V) → V} (D : Dat Θ S)

include D

theorem Vs (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → IsLim (f c) ∧ SetModel.omega ∈ f c) : Fn Θ S M fun c => Vs (f c) := by
  refine comp₁ D (N := fun x => IsLim x ∧ SetModel.omega ∈ x) (of_lf D (G := fun c => IsLev (c 1) ∧ ¬ c 0 ∈ c 1 ∧ ∀ x, x ∈ c 0 → x ∈ c 1)
    (fun c hc h => Vs_mem_Vs (isLim D) (D.ord_mem h.1.1 (hc 0))) (.and D.str (.isLev 1) (.of_abs (P := fun _ c => ¬ c 0 ∈ c 1 ∧ ∀ x, x ∈ c 0 → x ∈ c 1)
      (.and (.not (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) (.subset ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))) fun c y _ _ h => ?_) hf hM
  change _ ↔ IsLev y ∧ ¬ c 0 ∈ y ∧ ∀ x, x ∈ c 0 → x ∈ y
  obtain ⟨h1, h2⟩ := h
  constructor
  · rintro rfl
    refine ⟨⟨_, h1, h2, rfl⟩, fun h3 => ?_, fun x hx => ord_mem_Vs h1 hx⟩
    rw [mem_Vs h1.1, rk_ord h1.1] at h3
    exact mem_irrefl _ h3
  · rintro ⟨⟨η, h3, -, rfl⟩, h4, h5⟩
    have h6 : ∀ {x}, IsOrd x → (x ∈ SetModel.Vs η ↔ x ∈ η) := fun hx => by rw [mem_Vs h3.1, rk_ord hx]
    rw [h6 h1.1] at h4
    rw [Subset.antisymm (fun x hx => (h6 (h1.1.mem hx)).1 (h5 x hx)) ((h1.1.mem_or_subset h3.1).resolve_left h4)]

/-- The least level that contains an ordinal. -/
theorem VsNl (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → IsStg (f c)) : Fn Θ S M fun c => SetModel.Vs (nl (f c)) := by
  refine comp₁ D (N := IsStg) (F := fun x => SetModel.Vs (nl x)) (of_lf D (G := fun c => IsLev (c 1) ∧ c 0 ∈ c 1 ∧ ∀ u, u ∈ c 1 → ¬ (IsLev u ∧ c 0 ∈ u))
    (fun c hc h => ?_) (.and D.str (.isLev 1)
    (.and D.str (.of_abs (P := fun _ c => c 0 ∈ c 1) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) (.ball D.str 1 (.not (.and D.str (.isLev 2)
      (.of_abs (P := fun _ c => c 0 ∈ c 2) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))) fun c y _ _ h => ?_) hf hM
  · obtain ⟨γ, hγ, h1⟩ := exists_stg D.card (D.ord_mem h.isOrd (hc 0))
    exact Vs_mem_Vs (isLim D) (D.card.isOrd.trans ((mem_Stg.1 hγ).2.nl_mem h1) (mem_Stg.1 hγ).1)
  change _ ↔ IsLev y ∧ c 0 ∈ y ∧ ∀ u, u ∈ y → ¬ (IsLev u ∧ c 0 ∈ u)
  obtain ⟨h1, h2, h3⟩ := nl_spec h.isOrd
  have h6 : ∀ {η}, IsLim η → (c 0 ∈ SetModel.Vs η ↔ c 0 ∈ η) := fun hη => by rw [mem_Vs hη.1, rk_ord h.isOrd]
  have h7 : ∀ {η ζ : V}, IsLim η → IsLim ζ → SetModel.Vs η ∈ SetModel.Vs ζ → η ∈ ζ := fun hη hζ h => by
    refine hη.1.mem_of_subset_of_mem hζ.1 (fun x hx => ?_) ((mem_Vs hζ.1).1 h)
    rw [← rk_ord (hη.1.mem hx)]
    exact rk_mem (ord_mem_Vs hη hx)
  constructor
  · rintro rfl
    refine ⟨⟨_, h1, h1.1.trans h.2.1 h2, rfl⟩, (h6 h1).2 h2, ?_⟩
    rintro u hu ⟨⟨η, h4, -, rfl⟩, h5⟩
    exact mem_irrefl _ (h3 η h4 ((h6 h4).1 h5) _ (h7 h4 h1 hu))
  · rintro ⟨⟨η, h4, h4', rfl⟩, h5, h8⟩
    have h9 := h3 η h4 ((h6 h4).1 h5)
    rw [Subset.antisymm h9 ((h1.1.mem_or_subset h4.1).resolve_left fun h10 => h8 _ (Vs_mem_Vs h4 h10) ⟨⟨_, h1, h1.1.trans h.2.1 h2, rfl⟩, (h6 h1).2 h2⟩)]

/-- The satisfaction relation of a level. -/
theorem sat (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → IsLev (f c)) : Fn Θ S M fun c => lam (SetModel.Vs SetModel.omega) (Sat (f c)) := by
  refine comp₁ D (N := IsLev) (F := fun x => lam (SetModel.Vs SetModel.omega) (Sat x)) (of_lf D (G := fun c => c 1 = lam (SetModel.Vs SetModel.omega) (Sat (c 0)) ∨ ¬ IsLev (c 0))
    (fun c hc h => ?_) (((Lf.of_d0 (P := fun _ c => ∃ F, F ∈ c 1 ∧ SeqW (c 3) (c 5) F ∧
    ∃ n₀, n₀ ∈ c 3 ∧ ∃ n₁, n₁ ∈ c 3 ∧ ∃ n₂, n₂ ∈ c 3 ∧ ∃ n₃, n₃ ∈ c 3 ∧ NumW n₀ n₁ n₂ n₃ ∧ SatW n₀ n₁ n₂ n₃ (c 3) (c 4) (c 5) F (c 6)) ?_ (cstR_mem empty_mem_omega)).or D.str
      (Lf.isLev 0).not).congr fun c γ hγ hc => ?_) fun c y _ _ h => ?_) hf hM
  · obtain ⟨γ, hγ, h1⟩ := hc.exists_stg D.card
    exact Vs_mono_mem D.card.isOrd (mem_Stg.1 hγ).1 _ ((isLev_iff (mem_Stg.1 hγ).2 (h1 0)).1 h).sat
  · exact .bex ⟨_, fun _ _ => rfl⟩ (.and (.seqW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.bex ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩
      (.bex ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.and (.numW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
        (.satW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
          ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))))
  · refine or_congr_left' fun h => ?_
    have hl := (isLev_iff hγ (hc 0)).1 (not_not.1 h)
    have h0 := empty_mem_omega (V := V)
    have h2 := succ_mem_omega (succ_mem_omega h0)
    constructor
    · intro h3
      exact ⟨FinSeq (c 0), hl.finSeq, seqW_iff.2 rfl, _, h0, _, succ_mem_omega h0, _, h2, _, succ_mem_omega h2, numW_iff.2 ⟨rfl, rfl, rfl, rfl⟩,
        (satW_iff hl.empty_mem).2 h3⟩
    · rintro ⟨F, -, h3, n₀, -, n₁, -, n₂, -, n₃, -, h4, h5⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := numW_iff.1 h4
      obtain rfl := seqW_iff.1 h3
      exact (satW_iff hl.empty_mem).1 h5
  · exact ⟨.inl, fun h1 => h1.resolve_right (not_not.2 h)⟩

/-- The part of `S` in a set. -/
theorem interS (hf : Fn Θ S M f) : Fn Θ S M fun c => S ∩ f c := by
  refine comp₁ D (N := fun _ => True) (of_lf D (G := fun c => c 1 = S ∩ c 0) (fun c hc _ => isTrans_mem_Vs (isLim D) (fun x hx => (mem_inter.1 hx).2) (hc 0))
    ((Lf.all (G := fun (c : Fin 2 → V) _ z => z ∈ c 1 ↔ z ∈ S ∧ z ∈ c 0) (.iff D.str (.of_abs (P := fun _ c => c 2 ∈ c 1) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))
      (.and D.str (.memS 2) (.of_abs (P := fun _ c => c 2 ∈ c 0) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))).congr
        fun c γ hγ hc => ?_) fun c y _ _ _ => Iff.rfl) hf fun _ _ _ => trivial
  refine ⟨fun h z _ => by rw [h, mem_inter], fun h => SetModel.ext fun z => ⟨fun hz => mem_inter.2 ((h z (hγ.isTrans_Vs _ (hc 1) _ hz)).1 hz), fun hz => ?_⟩⟩
  exact (h z (hγ.isTrans_Vs _ (hc 0) _ (mem_inter.1 hz).2)).2 (mem_inter.1 hz)

theorem sq {m : ℕ} {g : Fin m → (Fin k → V) → V} (hg : ∀ i, Fn Θ S M (g i)) : Fn Θ S M fun c => sq fun i => g i c :=
  comp D (N := fun _ => True) (F := SetModel.sq) (of_lf D (fun c hc _ => sq_mem_Vs (isLim D) D.card.2.1 hc) (.of_abs (P := fun _ c => c (Fin.last m) = SetModel.sq fun i => c i.castSucc)
    (.isSq ⟨_, fun _ _ => rfl⟩ fun i => ⟨_, fun _ _ => rfl⟩)) fun c y _ _ _ => by simp) hg fun _ _ _ => trivial

end Fn

theorem Dl.wt {M : (Fin k → V) → Prop} {f g h i : (Fin k → V) → V} (D : Dat Θ S) (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hh : Fn Θ S M h) (hi : Fn Θ S M i) :
    Dl Θ S M fun c => Wt S (f c) (g c) (h c) (i c) := by
  refine comp₄ D (P := Wt S) (N := fun _ _ _ _ => True) ?_ hf hg hh hi fun _ _ _ => trivial
  unfold Wt
  refine .and D (.isStg D (.var D 0)) (.and D (.mem D (.var D 1) (.reals D)) (.and D (.mem D (.var D 2) (.Vs D (.var D 0) fun _ _ h => ⟨h.1.2.isLim, h.1.2.2.1⟩))
    (.and D (.mem D (.var D 3) (.Vs D (.var D 0) fun _ _ h => ⟨h.1.1.2.isLim, h.1.1.2.2.1⟩))
      ((Dl.mem D (g := fun c : Fin 4 → V => app (lam (Vs omega) (Sat (Vs (nl (c 0))))) (hfe (tg (c 1))))
      (.sq D (g := fun i (c : Fin 4 → V) => env S (odd (c 1)) (c 0) ![c 2, c 3] i) ?_) (.app D (.sat D (.VsNl D (.var D 0) fun _ _ h => h.1.1.1.2) fun c _ h => ?_)
        (.hfe D (.tg D (.var D 1)) fun _ _ h => tg_mem h.1.1.2))).congr fun c _ h => ?_))))
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))))))
    · exact .odd D (.var D 1) fun _ _ h => h.1.1.2
    · exact .Vs D (.var D 0) fun _ _ h => ⟨h.1.1.1.2.isLim, h.1.1.1.2.2.1⟩
    · exact .interS D (.Vs D (.var D 0) fun _ _ h => ⟨h.1.1.1.2.isLim, h.1.1.1.2.2.1⟩)
    · exact .omega D
    · exact .Vomega D
    · exact .var D 2
    · exact .var D 3
  · have h1 := h.1.1.1.2
    obtain ⟨h2, h3, -⟩ := nl_spec h1.isOrd
    exact ⟨_, h2, h2.1.trans h1.2.1 h3, rfl⟩
  · rw [app_lam (hfe_mem (tg_mem h.1.1.2))]

theorem Sg.tr {M : (Fin k → V) → Prop} {f g h : (Fin k → V) → V} (D : Dat Θ S) (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hh : Fn Θ S M h) :
    Sg Θ S M fun c => Tr Θ S (f c) (g c) (h c) :=
  (Sg.ex D (R := fun c γ => Wt S γ (f c) (g c) (h c)) (Dl.wt D (.var D _) (hf.init D) (hg.init D) (hh.init D)).1).congr fun _ _ _ => exists_congr fun _ =>
    ⟨fun ⟨h1, h2⟩ => ⟨ord_mem_Vs (Fn.isLim D) h1, h2⟩, fun ⟨h1, h2⟩ => ⟨D.ord_mem h2.1.isOrd h1, h2⟩⟩

/-- **Each first order statement has a code.** The number `m` codes the formula, and `r` is the parameter. -/
theorem Lf.exists_code (hS : IsStr S) {G : (Fin 3 → V) → V → Prop} (h : Lf S G) : ∃ m, m ∈ (omega : V) ∧ ∃ r, r ∈ Rl V ∧ ∀ x, x ∈ Rl V → ∀ γ l d,
    IsStg γ → l ∈ Vs γ → d ∈ Vs γ → (G ![x, l, d] γ ↔ Wt S γ (mk m (jn r x)) l d) := by
  obtain ⟨r, hr, P, hP, h⟩ := h
  have hQ : D0 fun (A : ZModel.{u}) (c : Fin 7 → A) => ∃ a, a ∈ c 1 ∧ TgW 5 (c 1) (c 2) (c 0) a ∧ ∃ b, b ∈ c 1 ∧ TgW 6 (c 1) (c 2) (c 0) b ∧
      P A ![a, c 1, c 2, c 3, c 4, b, c 5, c 6] := by
    refine .bex ⟨_, fun _ _ => rfl⟩ (.and (.tgW 5 ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.bex ⟨_, fun _ _ => rfl⟩
      (.and (.tgW 6 ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ((hP.subst
        (t := fun i A (c : Fin 9 → A) => (![c 7, c 1, c 2, c 3, c 4, c 8, c 5, c 6] : Fin 8 → A) i) fun i => ?_).congr fun A c => Iff.rfl))))
    fin_cases i <;> exact ⟨_, fun _ _ => rfl⟩
  obtain ⟨φ, hφ, h1⟩ := hQ
  obtain ⟨m, hm, h2⟩ := exists_hfe (code_mem_Vs (V := V) φ)
  refine ⟨m, hm, r, hr, fun x hx γ l d hγ hl hd => ?_⟩
  have hj := jn_mem hr hx
  have hr' := mem_Vs_of_mem_Rl hγ hr
  have hx' := mem_Vs_of_mem_Rl hγ hx
  have hj' := mem_Vs_of_mem_Rl hγ hj
  obtain ⟨h3, h4, -⟩ := nl_spec hγ.isOrd
  have h5 : Vs γ ⊆ Vs (nl γ) := Vs_mono_mem h3.1 h4
  have h6 : ∀ i, env S (jn r x) γ ![l, d] i ∈ Vs (nl γ) := by
    have h7 := Vs_mem_Vs h3 h4
    refine Fin.cases (h5 _ hj') (Fin.cases h7 (Fin.cases (isTrans_mem_Vs h3 (fun x hx => (mem_inter.1 hx).2) h7) (Fin.cases (h5 _ (ord_mem_Vs hγ.isLim hγ.2.1))
      (Fin.cases (h5 _ (Vs_mem_Vs hγ.isLim hγ.2.1)) (Fin.cases (h5 _ hl) (Fin.cases (h5 _ hd) fun i => i.elim0))))))
  have h7 : ∀ c : Fin 7 → V, (∀ i, c i ∈ Vs (nl γ)) → (RIn (Vs (nl γ)) φ c ↔ φ.Realize Empty.elim c) := fun c hc =>
    (rIn_iff φ fun i => ⟨c i, hc i⟩).trans ((setEmb (SetModel.isTrans_Vs h3.1)).realize_delta0 hφ _).symm
  rw [h _ γ hγ (by simp [Fin.forall_fin_succ, *]), Wt, tg_mk hm hj, odd_mk hm hj, h2, sq_mem_Sat φ h6, h7 _ h6]
  rw [and_iff_right hγ, and_iff_right (mk_mem hm hj), and_iff_right hl, and_iff_right hd]
  refine Iff.trans ?_ (h1 ⟨V⟩ _)
  change P ⟨V⟩ (env S r γ ![x, l, d]) ↔ ∃ a, a ∈ Vs γ ∧ TgW 5 (Vs γ) (S ∩ Vs γ) (jn r x) a ∧ ∃ b, b ∈ Vs γ ∧ TgW 6 (Vs γ) (S ∩ Vs γ) (jn r x) b ∧
    P ⟨V⟩ (env S a γ ![b, l, d])
  constructor
  · exact fun h8 => ⟨r, hr', (tgW_iff hγ 5 hj' hr').2 ((hS.evn_iff hj).2 (evn_jn hr hx).symm), x, hx', (tgW_iff hγ 6 hj' hx').2 ((hS.odd_iff hj).2 (odd_jn hr hx).symm), h8⟩
  · rintro ⟨a, ha, h8, b, hb, h9, h10⟩
    obtain rfl := ((hS.evn_iff hj).1 ((tgW_iff hγ 5 hj' ha).1 h8)).trans (evn_jn hr hx)
    obtain rfl := ((hS.odd_iff hj).1 ((tgW_iff hγ 6 hj' hb).1 h9)).trans (odd_jn hr hx)
    exact h10

/-- **The relation `Tr` is universal** for the relations of a real and two elements of `V_Θ` with a witness. -/
theorem Sg.exists_code (D : Dat Θ S) {N R : V → V → V → Prop} (h : Sg Θ S (fun c : Fin 3 → V => N (c 0) (c 1) (c 2)) fun c => R (c 0) (c 1) (c 2)) :
    ∃ m, m ∈ (omega : V) ∧ ∃ r, r ∈ Rl V ∧ ∀ x, x ∈ Rl V → ∀ l d, l ∈ Vs Θ → d ∈ Vs Θ → N x l d → (R x l d ↔ Tr Θ S (mk m (jn r x)) l d) := by
  obtain ⟨G, hG, h⟩ := h
  obtain ⟨m, hm, r, hr, h1⟩ := hG.exists_code D.str
  refine ⟨m, hm, r, hr, fun x hx l d hl hd hN => (h ![x, l, d] (by simp [Tpl, Fin.forall_fin_succ, Fn.mem_of_real D hx, hl, hd]) hN).trans ?_⟩
  constructor
  · rintro ⟨γ, hγ, h2, h3⟩
    exact ⟨γ, (mem_Stg.1 hγ).1, (h1 x hx γ l d (mem_Stg.1 hγ).2 (h2 1) (h2 2)).1 h3⟩
  · rintro ⟨γ, hγ, h3⟩
    have h4 := h3.1; have h5 := h3.2.2.1; have h6 := h3.2.2.2.1
    exact ⟨γ, mem_Stg.2 ⟨hγ, h4⟩, by simp [Fin.forall_fin_succ, mem_Vs_of_mem_Rl h4 hx, h5, h6], (h1 x hx γ l d h4 h5 h6).2 h3⟩

/-- The code of an existential statement, where a level that satisfies the statement contains an element with the property. -/
theorem Sg.exists_code_ex (D : Dat Θ S) {N R : V → V → V → V → Prop} (h : Sg Θ S (fun c : Fin 4 → V => N (c 0) (c 1) (c 2) (c 3)) fun c => R (c 0) (c 1) (c 2) (c 3)) :
    ∃ m, m ∈ (omega : V) ∧ ∃ r, r ∈ Rl V ∧ ∀ x, x ∈ Rl V → ∀ l d, l ∈ Vs Θ → d ∈ Vs Θ → (∀ y, y ∈ Vs Θ → N x l d y) →
      ((∃ y, y ∈ Vs Θ ∧ R x l d y) ↔ Tr Θ S (mk m (jn r x)) l d) ∧ ∀ γ, γ ∈ Θ → Wt S γ (mk m (jn r x)) l d → ∃ y, y ∈ Vs γ ∧ R x l d y := by
  obtain ⟨G, hG, h1, -, -, h⟩ := h.exists_rep D.card
  obtain ⟨m, hm, r, hr, h2⟩ := (Lf.ex (G := fun (c : Fin 3 → V) γ y => G (Fin.snoc c y) γ) (hG.congr fun c γ _ _ => by rw [Fin.snoc_init_self])).exists_code D.str
  refine ⟨m, hm, r, hr, fun x hx l d hl hd hN => ?_⟩
  have h3 : ∀ y, y ∈ Vs Θ → (R x l d y ↔ ∃ γ, γ ∈ Stg Θ ∧ G (Fin.snoc ![x, l, d] y) γ) := fun y hy =>
    h (Fin.snoc ![x, l, d] y) (Tpl.snoc (by simp [Tpl, Fin.forall_fin_succ, Fn.mem_of_real D hx, hl, hd]) hy) (hN y hy)
  have h4 : ∀ γ, γ ∈ Θ → Wt S γ (mk m (jn r x)) l d → ∃ y, y ∈ Vs γ ∧ R x l d y := fun γ hγ h4 => by
    obtain ⟨y, hy, h5⟩ := (h2 x hx γ l d h4.1 h4.2.2.1 h4.2.2.2.1).2 h4
    exact ⟨y, hy, (h3 y (Vs_mono_mem D.card.isOrd hγ _ hy)).2 ⟨γ, mem_Stg.2 ⟨hγ, h4.1⟩, h5⟩⟩
  refine ⟨⟨?_, fun ⟨γ, hγ, h5⟩ => let ⟨y, hy, h6⟩ := h4 γ hγ h5; ⟨y, Vs_mono_mem D.card.isOrd hγ _ hy, h6⟩⟩, h4⟩
  rintro ⟨y, hy, h5⟩
  obtain ⟨γ, hγ, h6⟩ := (h3 y hy).1 h5
  have h7 := h1 _ _ h6
  exact ⟨γ, (mem_Stg.1 hγ).1, (h2 x hx γ l d (mem_Stg.1 hγ).2 (h7 1) (h7 2)).1 ⟨y, h7 3, h6⟩⟩

end Base

/-! ### Definability -/

section Definable

section DP

variable [IsZF V] {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V}

@[defn] theorem DT.sqEnv (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) : DT fun c => sq (env (f₁ c) (f₂ c) (f₃ c) ![f₄ c, f₅ c]) := by
  change DT fun c => snoc (snoc (snoc (snoc (snoc (snoc (snoc ∅ (f₂ c)) (Vs (f₃ c))) (f₁ c ∩ Vs (f₃ c))) omega) (Vs omega)) (f₄ c)) (f₅ c)
  prove_def

@[defn] protected theorem DP.wt (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) : DP fun c => Wt (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold SetModel.Wt; prove_def

@[defn] protected theorem DP.tr (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) : DP fun c => Tr (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold SetModel.Tr; prove_def

end DP

section UP

variable {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] theorem UT.sqEnv (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UT fun A c => sq (env (f₁ A c) (f₂ A c) (f₃ A c) ![f₄ A c, f₅ A c]) := by
  change UT fun A c => snoc (snoc (snoc (snoc (snoc (snoc (snoc ∅ (f₂ A c)) (Vs (f₃ A c))) (f₁ A c ∩ Vs (f₃ A c))) omega) (Vs omega)) (f₄ A c)) (f₅ A c)
  prove_up

@[defnu] protected theorem UP.isStg (h₁ : UT f₁) : UP fun A c => IsStg (f₁ A c) := by unfold SetModel.IsStg; prove_up

@[defnu] protected theorem UT.Stg (h₁ : UT f₁) : UT fun A c => Stg (f₁ A c) := by unfold SetModel.Stg; prove_up

@[defnu] protected theorem UT.nl (h₁ : UT f₁) : UT fun A c => nl (f₁ A c) := by unfold SetModel.nl; prove_up

@[defnu] protected theorem UT.prt (j : ℕ) (h₁ : UT f₁) : UT fun A c => prt (f₁ A c) j := by unfold SetModel.prt; prove_up

@[defnu] protected theorem UT.pv (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UT fun A c => pv (f₁ A c) (f₂ A c) (f₃ A c) := by unfold SetModel.pv; prove_up

@[defnu] protected theorem UT.tgs (j : ℕ) (h₁ : UT f₁) : UT fun A c => tgs j (f₁ A c) := by unfold SetModel.tgs; prove_up

/-- The predicate is a uniform term of its parts. -/
@[defnu] protected theorem UT.str (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UT fun A c => str (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.str rowG cfG UcG; prove_up

@[defnu] protected theorem UP.wt (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => Wt (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.Wt; prove_up

@[defnu] protected theorem UP.tr (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => Tr (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.Tr; prove_up

end UP

end Definable

/-! ### The tactic -/

/-- Proves that a component of the context, or a simple consequence, holds. -/
macro "dl_side" : tactic => `(tactic| (intro _ _ h; repeat' (with_reducible first
    | refine And.intro ?_ ?_
    | refine evn_mem ?_
    | refine odd_mem ?_
    | refine row_mem ?_ ?_
    | refine cf_mem ?_ ?_
    | refine jn_mem ?_ ?_
    | refine mk_mem ?_ ?_
    | refine cstR_mem ?_
    | refine tg_mem ?_
    | fail "no rule")) <;> first
  | assumption
  | trivial
  | exact num_mem_omega _
  | exact empty_mem_omega
  | exact fun _ h => h
  | exact h
  | exact h.1
  | exact h.2
  | exact h.1.1
  | exact h.1.2
  | exact h.2.1
  | exact h.2.2
  | exact h.1.1.1
  | exact h.1.1.2
  | exact h.1.2.1
  | exact h.1.2.2
  | exact h.2.2.1
  | exact h.2.2.2
  | exact h.1.1.1.1
  | exact h.1.1.1.2
  | exact h.1.1.2.1
  | exact h.1.1.2.2
  | exact h.1.1.1.1.1
  | exact h.1.1.1.1.2
  | exact h.1.1.1.2.1
  | exact h.1.1.1.2.2
  | exact h.1.1.1.1.1.1
  | exact h.1.1.1.1.1.2
  | exact h.1.1.1.1.2.1
  | exact h.1.1.1.1.2.2
  | fail "no component")

/-- One step of `prove_dl`. -/
macro "dl_step" : tactic => `(tactic| first
  | with_reducible exact Fn.var (by assumption) _
  | with_reducible exact Fn.var₁ (by assumption) _
  | with_reducible exact Fn.var₂ (by assumption) _
  | with_reducible exact Fn.var₃ (by assumption) _
  | with_reducible exact Fn.var₄ (by assumption) _
  | with_reducible exact Fn.var₅ (by assumption) _
  | with_reducible exact Fn.real (by assumption) (by assumption)
  | with_reducible exact Fn.omega (by assumption)
  | with_reducible exact Fn.empty (by assumption)
  | with_reducible exact Fn.reals (by assumption)
  | with_reducible exact Fn.base (by assumption)
  | with_reducible exact Fn.num (by assumption) _
  | with_reducible refine Dl.not ?_
  | with_reducible refine Dl.ball (by assumption) ?_ ?_ ?_
  | with_reducible refine Dl.bex (by assumption) ?_ ?_ ?_
  | with_reducible refine Dl.and (by assumption) ?_ ?_
  | with_reducible refine Dl.or (by assumption) ?_ ?_
  | with_reducible refine Dl.iff (by assumption) ?_ ?_
  | with_reducible refine Dl.imp (by assumption) ?_ ?_
  | with_reducible refine Dl.wt (by assumption) ?_ ?_ ?_ ?_
  | with_reducible refine Dl.isStg (by assumption) ?_
  | with_reducible refine Dl.isOrd (by assumption) ?_
  | with_reducible refine Dl.isFn (by assumption) ?_ ?_
  | with_reducible refine Dl.uc (by assumption) ?_ ?_ ?_ ?_ ?_
  | with_reducible refine Dl.tag (by assumption) _ ?_
  | with_reducible refine Dl.subset (by assumption) ?_ ?_
  | with_reducible refine Dl.eq (by assumption) ?_ ?_
  | with_reducible refine Dl.mem (by assumption) ?_ ?_
  | with_reducible refine Fn.opair (by assumption) ?_ ?_
  | with_reducible refine Fn.succ (by assumption) ?_
  | with_reducible refine Fn.app (by assumption) ?_ ?_
  | with_reducible refine Fn.evn (by assumption) ?_ ?_
  | with_reducible refine Fn.odd (by assumption) ?_ ?_
  | with_reducible refine Fn.cstR (by assumption) ?_ ?_
  | with_reducible refine Fn.mk (by assumption) ?_ ?_ ?_
  | with_reducible refine Fn.jn (by assumption) ?_ ?_ ?_
  | with_reducible refine Fn.row (by assumption) ?_ ?_ ?_
  | with_reducible refine Fn.cf (by assumption) ?_ ?_ ?_
  | with_reducible refine Fn.pv (by assumption) ?_ ?_ ?_
  | with_reducible exact fun _ _ _ => Dat.real (by assumption)
  | with_reducible exact fun _ _ _ => SmallCard.omega_lt (Dat.card (by assumption))
  | dl_side
  | fail "no rule")

/-- Proves goals `Dl Θ S M R` and `Fn Θ S M f` by recursion on the expression. Side goals about the class `M` that do not follow from the components of the context are left. -/
macro "prove_dl" : tactic => `(tactic| repeat' dl_step)

section Test

variable [IsZFC V] {Θ S : V}

example (D : Dat Θ S) (r : V) (hr : r ∈ Rl V) : Dl Θ S (fun c : Fin 2 → V => c 0 ∈ Rl V ∧ c 1 ∈ Θ) fun c =>
    ∀ x, x ∈ Rl V → ∃ n, n ∈ (omega : V) ∧ (cf (row n x) (c 0) = r ∨ pv S (c 1) x ∈ c 1) := by
  prove_dl

end Test

end SetModel
