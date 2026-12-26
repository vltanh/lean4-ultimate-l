module

public import UltimateL.Basic.Determinacy.RealCodes
public import UltimateL.Basic.SetTheory.UniformTerms

/-!
# Real formulas

A real formula (`RF`) is a formula over the reals with a predicate `E` for a set of reals: the atoms are `x ∈ E` and arithmetical relations between reals, and the quantifiers range over the
reals. `φ.Real E c` is the truth of `φ` at the reals `c`.

* `sc z n`: the `n`-th section of the real `z`. The digit `k` of `sc z n` is the digit `pr n k - 1` of `z` (`app_sc`), so each sequence of reals is the sequence of the sections of one
  real (`exists_sc`).
* `RF.rename`, `RF.subst`: renaming of the variables, and substitution of a formula for the predicate `E`.
* `IsGood 𝒟`: the class `𝒟` of sets of reals is closed under the operations of real formulas and has uniformizations. `ReflectsGood 𝒟`: a real formula that holds for some set of reals `E`
  holds for some `E` in `𝒟`.
* `UR P`, `URT f`, `URN f`: one real formula defines, in all models of ZF, the relation `P` of reals, the graph of the function `f` with reals as values, or that of the function `f` with
  numbers as values. The tactic `prove_ur` proves such goals for terms and relations that are built from the operations on numbers and on codes of reals (`pr`, `encn`, `cf`, `jn`, `row`,
  recursion on the numbers, the least number with a property). `exists_real_cf` is the case of the relation `z = cf x y`.
* `RF.real_endEmb`: the truth of real formulas is preserved by end embeddings that are onto the reals.
* `RF.realV v w E φ c`: the form of `φ.Real E c` with all quantifiers bounded by `v` and `w` (`D0.realV`). It is `φ.Real E c` if `w = ω` and all reals are in `v` (`RF.realV_iff`), as for
  `v = V_γ` (`RF.realV_Vs`).
* `RF.tr φ`: the formula `φ` of set theory for the relation `jn x y ∈ E` between reals. If this relation is carried to membership by a map of the reals onto a transitive set `N`, then
  `RF.tr φ` holds for `E` if and only if `φ` holds in `N` (`RF.real_tr`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Sections

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The sections of a real -/

/-- The `n`-th section of the real `z`: the row `n` of `z`. -/
noncomputable def sc (z n : V) : V := row n z

@[defn] protected theorem DT.sc {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => sc (f c) (g c) := by unfold SetModel.sc; prove_def

theorem sc_mem {z n : V} (hz : z ∈ Rl V) (hn : n ∈ (omega : V)) : sc z n ∈ Rl V := row_mem hz hn

theorem sc_empty (z : V) : sc z ∅ = evn z := row_empty z

theorem sc_succ {z n : V} (hn : n ∈ (omega : V)) : sc z (succ n) = sc (odd z) n := row_succ z hn

/-- The digit `k` of the `n`-th section of `z` is the digit `j` of `z` with `j + 1 = 2^n (2k + 1)`. -/
theorem app_sc {n k : V} (hn : n ∈ (omega : V)) (hk : k ∈ (omega : V)) {z j : V} (hj : j ∈ (omega : V)) (h : succ j = pr n k) :
    app (sc z n) k = app z j := app_row hn hk hj h

/-- **Every sequence of reals is the sequence of the sections of one real.** -/
theorem exists_sc {F : V} (hF : IsFunc F omega (Rl V)) : ∃ z, z ∈ Rl V ∧ ∀ n, n ∈ (omega : V) → sc z n = app F n := exists_row hF

/-- A definable sequence of reals is the sequence of the sections of one real. -/
theorem exists_sc_of {F : V → V} (h : ∀ n, n ∈ (omega : V) → F n ∈ Rl V) (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    ∃ z, z ∈ Rl V ∧ ∀ n, n ∈ (omega : V) → sc z n = F n := by
  obtain ⟨z, hz, h1⟩ := exists_sc (F := lam omega F) ((isFn_lam _ hF).isFunc fun n hn => by rw [app_lam hn hF]; exact h n hn)
  exact ⟨z, hz, fun n hn => by rw [h1 n hn, app_lam hn hF]⟩

end Sections

@[defnu] protected theorem UT.sc {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => sc (f A c) (g A c) := by
  unfold SetModel.sc; prove_up

/-! ### Real formulas -/

/-- The formulas over the reals with a predicate `E` for a set of reals, in the variables `x_0, …, x_{n-1}`. -/
inductive RF : ℕ → Type
  /-- The false formula. -/
  | falsum {n : ℕ} : RF n
  /-- `x_i ∈ E`. -/
  | mem {n : ℕ} (i : Fin n) : RF n
  /-- `x_j` and `x_k` are the even and the odd half of `x_i`. -/
  | jn {n : ℕ} (i j k : Fin n) : RF n
  /-- `x_i` is the section of `x_j` whose number is the first digit of `x_k`. -/
  | sec {n : ℕ} (i j k : Fin n) : RF n
  /-- The value of `x_i` at the first digit of `x_j` is the first digit of `x_k`. -/
  | val {n : ℕ} (i j k : Fin n) : RF n
  /-- The first digit of `x_j` is the successor of the first digit of `x_i`. -/
  | suc {n : ℕ} (i j : Fin n) : RF n
  /-- Implication. -/
  | imp {n : ℕ} : RF n → RF n → RF n
  /-- The quantifier over all reals for the last variable. -/
  | all {n : ℕ} : RF (n + 1) → RF n

namespace RF

section Real

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The truth of a real formula for the set `E` of reals at the reals `c`. -/
def Real (E : V) : ∀ {n : ℕ}, RF n → (Fin n → V) → Prop
  | _, falsum, _ => False
  | _, mem i, c => c i ∈ E
  | _, jn i j k, c => evn (c i) = c j ∧ odd (c i) = c k
  | _, sec i j k, c => c i = sc (c j) (app (c k) ∅)
  | _, val i j k, c => app (c i) (app (c j) ∅) = app (c k) ∅
  | _, suc i j, c => app (c j) ∅ = succ (app (c i) ∅)
  | _, imp φ ψ, c => Real E φ c → Real E ψ c
  | _, all φ, c => ∀ y, y ∈ Rl V → Real E φ (Fin.snoc c y)

end Real

/-- The predicate `E` does not occur in the formula. -/
def EFree : ∀ {n : ℕ}, RF n → Prop
  | _, falsum => True
  | _, mem _ => False
  | _, jn _ _ _ => True
  | _, sec _ _ _ => True
  | _, val _ _ _ => True
  | _, suc _ _ => True
  | _, imp φ ψ => EFree φ ∧ EFree ψ
  | _, all φ => EFree φ

/-- The formula with the variable `x_{g i}` in place of `x_i`. -/
def rename : ∀ {m n : ℕ}, (Fin m → Fin n) → RF m → RF n
  | _, _, _, falsum => falsum
  | _, _, g, mem i => mem (g i)
  | _, _, g, jn i j k => jn (g i) (g j) (g k)
  | _, _, g, sec i j k => sec (g i) (g j) (g k)
  | _, _, g, val i j k => val (g i) (g j) (g k)
  | _, _, g, suc i j => suc (g i) (g j)
  | _, _, g, imp φ ψ => imp (rename g φ) (rename g ψ)
  | _, _, g, all φ => all (rename (Fin.snoc (fun i => (g i).castSucc) (Fin.last _)) φ)

/-- The formula with `θ(x_{g 0}, …, x_{g (n-1)}, x_i)` in place of `x_i ∈ E`. -/
def subst {n : ℕ} (θ : RF (n + 1)) : ∀ {m : ℕ}, (Fin n → Fin m) → RF m → RF m
  | _, _, falsum => falsum
  | _, g, mem i => rename (Fin.snoc g i) θ
  | _, _, jn i j k => jn i j k
  | _, _, sec i j k => sec i j k
  | _, _, val i j k => val i j k
  | _, _, suc i j => suc i j
  | _, g, imp φ ψ => imp (subst θ g φ) (subst θ g ψ)
  | _, g, all φ => all (subst θ (fun i => (g i).castSucc) φ)

theorem snoc_comp {α : Type*} {m n : ℕ} (g : Fin m → Fin n) (c : Fin n → α) (y : α) :
    (Fin.snoc c y : Fin (n + 1) → α) ∘ (Fin.snoc (fun i => (g i).castSucc) (Fin.last n) : Fin (m + 1) → Fin (n + 1)) = Fin.snoc (c ∘ g) y := by
  funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

section Real

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {E : V}

theorem real_rename : ∀ {m n : ℕ} (φ : RF m) (g : Fin m → Fin n) (c : Fin n → V), (φ.rename g).Real E c ↔ φ.Real E (c ∘ g)
  | _, _, falsum, _, _ => Iff.rfl
  | _, _, mem _, _, _ => Iff.rfl
  | _, _, jn _ _ _, _, _ => Iff.rfl
  | _, _, sec _ _ _, _, _ => Iff.rfl
  | _, _, val _ _ _, _, _ => Iff.rfl
  | _, _, suc _ _, _, _ => Iff.rfl
  | _, _, imp φ ψ, g, c => imp_congr (real_rename φ g c) (real_rename ψ g c)
  | _, _, all φ, g, c => forall_congr' fun y => imp_congr_right fun _ => (real_rename φ _ _).trans (by rw [snoc_comp])

/-- A formula without the predicate has the same truth value for all sets. -/
theorem EFree.real_iff {E' : V} : ∀ {n : ℕ} {φ : RF n}, φ.EFree → ∀ c : Fin n → V, φ.Real E c ↔ φ.Real E' c
  | _, falsum, _, _ => Iff.rfl
  | _, mem _, h, _ => h.elim
  | _, jn _ _ _, _, _ => Iff.rfl
  | _, sec _ _ _, _, _ => Iff.rfl
  | _, val _ _ _, _, _ => Iff.rfl
  | _, suc _ _, _, _ => Iff.rfl
  | _, imp _ _, h, c => imp_congr (EFree.real_iff h.1 c) (EFree.real_iff h.2 c)
  | _, all φ, h, _ => forall_congr' fun _ => imp_congr_right fun _ => EFree.real_iff (φ := φ) h _

/-- The truth of a formula depends only on the reals in `E`. -/
theorem real_congr {E' : V} (h : ∀ y, y ∈ Rl V → (y ∈ E ↔ y ∈ E')) : ∀ {n : ℕ} (φ : RF n) {c : Fin n → V}, (∀ i, c i ∈ Rl V) → (φ.Real E c ↔ φ.Real E' c)
  | _, falsum, _, _ => Iff.rfl
  | _, mem i, _, hc => h _ (hc i)
  | _, jn _ _ _, _, _ => Iff.rfl
  | _, sec _ _ _, _, _ => Iff.rfl
  | _, val _ _ _, _, _ => Iff.rfl
  | _, suc _ _, _, _ => Iff.rfl
  | _, imp φ ψ, _, hc => imp_congr (real_congr h φ hc) (real_congr h ψ hc)
  | _, all φ, _, hc => forall_congr' fun _ => imp_congr_right fun hy => real_congr h φ (Fin.lastCases (by simpa using hy) fun i => by simpa using hc i)

end Real

end RF

/-- Truth of a fixed real formula is given by one formula in all models. -/
theorem UP.real : ∀ {n : ℕ} (φ : RF n) {m : ℕ} {f : ∀ A : ZModel.{u}, (Fin m → A) → A} {t : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A}, UT f → (∀ i, UT (t i)) →
    UP fun A c => φ.Real (f A c) fun i => t i A c
  | _, .falsum, _, _, _, _, _ => UP.false
  | _, .mem i, _, _, _, hf, ht => UP.mem (ht i) hf
  | _, .jn i j k, _, _, _, _, ht => (UP.eq (ht i).evn (ht j)).and (UP.eq (ht i).odd (ht k))
  | _, .sec i j k, _, _, _, _, ht => UP.eq (ht i) (.sc (ht j) (.app (ht k) .empty))
  | _, .val i j k, _, _, _, _, ht => UP.eq (.app (ht i) (.app (ht j) .empty)) (.app (ht k) .empty)
  | _, .suc i j, _, _, _, _, ht => UP.eq (.app (ht j) .empty) (.succ (.app (ht i) .empty))
  | _, .imp φ ψ, _, _, _, hf, ht => (UP.real φ hf ht).imp (UP.real ψ hf ht)
  | n, .all φ, m, f, t, hf, ht => by
    refine UP.all (P := fun A c y => y ∈ Rl A → φ.Real (f A c) (Fin.snoc (fun i => t i A c) y)) ((UP.mem (.var _) .Rl).imp ?_)
    refine (UP.real φ (t := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A) (fun i A c => t i A (Fin.init c)) fun _ c => c (Fin.last m)) hf.comp_init
      (Fin.lastCases (by simpa using UT.var _) fun i => by simpa using (ht i).comp_init)).congr fun A c => iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

section Real

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- Truth of a real formula is definable. -/
@[defn] protected theorem DP.real (φ : RF n) {m : ℕ} {f : (Fin m → V) → V} {t : Fin n → (Fin m → V) → V} (hf : DT f) (ht : ∀ i, DT (t i)) :
    DP fun c => φ.Real (f c) fun i => t i c := by
  have h := (UP.real.{u} φ (m := n + 1) (f := fun _ c => c (Fin.last n)) (t := fun i _ c => c i.castSucc) (.var _) fun i => .var _).dp ⟨V⟩
  refine (h.subst (t := Fin.snoc (α := fun _ => (Fin m → V) → V) t f) (Fin.lastCases (by simpa using hf) fun i => by simpa using ht i)).congr fun c => ?_
  simp

@[defn] theorem DP.real₁ (φ : RF 1) {m : ℕ} {f g : (Fin m → V) → V} (hf : DT f) (hg : DT g) : DP fun c => φ.Real (f c) ![g c] :=
  (DP.real φ (t := ![g]) hf fun i => by fin_cases i; exact hg).congr fun c => iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))

@[defn] theorem DP.real₂ (φ : RF 2) {m : ℕ} {f g h : (Fin m → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => φ.Real (f c) ![g c, h c] :=
  (DP.real φ (t := ![g, h]) hf fun i => by fin_cases i <;> assumption).congr fun c =>
    iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

/-- The set of the reals that the formula `θ` defines from `E` and the reals `c`. -/
noncomputable def RF.ext (θ : RF (n + 1)) (E : V) (c : Fin n → V) : V := sep (Rl V) fun y => θ.Real E (Fin.snoc c y)

theorem RF.mem_ext {θ : RF (n + 1)} {E : V} {c : Fin n → V} {y : V} : y ∈ θ.ext E c ↔ y ∈ Rl V ∧ θ.Real E (Fin.snoc c y) := by
  refine mem_sep ((DP.real θ (t := Fin.snoc (α := fun _ => (Fin 1 → V) → V) (fun i _ => c i) fun d => d 0) (.const E) (Fin.lastCases (by simpa using DT.var 0)
    fun i => by simpa using DT.const (c i))).congr fun d => iff_of_eq (congrArg _ (funext fun i => ?_)))
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- Substitution of `θ` for the predicate gives the truth for the set that `θ` defines. -/
theorem RF.real_subst {E : V} (θ : RF (n + 1)) : ∀ {m : ℕ} (φ : RF m) (g : Fin n → Fin m) {c : Fin m → V}, (∀ i, c i ∈ Rl V) →
    ((θ.subst g φ).Real E c ↔ φ.Real (θ.ext E (c ∘ g)) c)
  | _, falsum, _, _, _ => Iff.rfl
  | _, mem i, g, c, hc => by
    refine (real_rename θ _ c).trans (Iff.trans (iff_of_eq (congrArg _ (funext fun j => ?_))) (mem_ext.trans (and_iff_right (hc i))).symm)
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  | _, jn _ _ _, _, _, _ => Iff.rfl
  | _, sec _ _ _, _, _, _ => Iff.rfl
  | _, val _ _ _, _, _, _ => Iff.rfl
  | _, suc _ _, _, _, _ => Iff.rfl
  | _, imp φ ψ, g, _, hc => imp_congr (real_subst θ φ g hc) (real_subst θ ψ g hc)
  | _, all φ, g, c, hc => forall_congr' fun y => imp_congr_right fun hy => by
    refine (real_subst θ φ _ (Fin.lastCases (by simpa using hy) fun i => by simpa using hc i)).trans ?_
    rw [show (Fin.snoc c y : Fin _ → V) ∘ (fun i => (g i).castSucc) = c ∘ g from funext fun i => by simp]

end Real

/-! ### Classes of sets of reals -/

section Classes

variable {W : Type u} [L.Structure W] [IsZF W]

/-- A class of sets of reals that is closed under the operations of real formulas and has uniformizations. -/
structure IsGood (𝒟 : W → Prop) : Prop where
  sub : ∀ E, 𝒟 E → E ⊆ Rl W
  arith : ∀ φ : RF 1, φ.EFree → 𝒟 (sep (Rl W) fun y => φ.Real ∅ ![y])
  compl : ∀ E, 𝒟 E → 𝒟 (Rl W \ E)
  inter : ∀ E F, 𝒟 E → 𝒟 F → 𝒟 (E ∩ F)
  pre : ∀ E f, 𝒟 E → IsCts f → 𝒟 (pre (Rl W) f E)
  ex : ∀ E, 𝒟 E → 𝒟 (sep (Rl W) fun y => ∃ z, z ∈ Rl W ∧ jn y z ∈ E)
  unif : ∀ E, 𝒟 E → ∃ F, 𝒟 F ∧ F ⊆ E ∧ ∀ y, y ∈ Rl W → (∃ z, z ∈ Rl W ∧ jn y z ∈ E) → ∃! z, z ∈ Rl W ∧ jn y z ∈ F

/-- A real formula that holds at a real for some set of reals holds there for some set in the class `𝒟`. -/
def ReflectsGood (𝒟 : W → Prop) : Prop :=
  ∀ (ψ : RF 1) (x : W), x ∈ Rl W → (∃ E, E ⊆ Rl W ∧ ψ.Real E ![x]) → ∃ E, 𝒟 E ∧ ψ.Real E ![x]

end Classes

/-! ### Relations that are given by one real formula in all models -/

section Uniform

variable {n : ℕ}

/-- One real formula defines the relation `P` between a set `E` and reals `c` in all models of ZF. -/
def UR (P : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop) : Prop :=
  ∃ φ : RF n, ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), (∀ i, c i ∈ Rl A) → (P A E c ↔ φ.Real E c)

/-- The function `f` of a set `E` and reals has reals as values, and one real formula defines its graph in all models of ZF. -/
def URT (f : ∀ A : ZModel.{u}, A → (Fin n → A) → A) : Prop :=
  (∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), (∀ i, c i ∈ Rl A) → f A E c ∈ Rl A) ∧
    UR fun A E (c : Fin (n + 1) → A) => c (Fin.last n) = f A E (Fin.init c)

/-- The function `f` of a set `E` and reals has numbers as values, and one real formula defines the reals whose first digit is the value, in all models of ZF. -/
def URN (f : ∀ A : ZModel.{u}, A → (Fin n → A) → A) : Prop :=
  (∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), (∀ i, c i ∈ Rl A) → f A E c ∈ (omega : A)) ∧
    UR fun A E (c : Fin (n + 1) → A) => app (c (Fin.last n)) ∅ = f A E (Fin.init c)

theorem forall_snoc_mem {A : Type u} [L.Structure A] [IsZF A] {c : Fin n → A} {y : A} (hc : ∀ i, c i ∈ Rl A) (hy : y ∈ Rl A) :
    ∀ i, (Fin.snoc c y : Fin (n + 1) → A) i ∈ Rl A :=
  Fin.lastCases (by simpa using hy) fun i => by simpa using hc i

namespace UR

variable {P Q : ∀ A : ZModel.{u}, A → (Fin n → A) → Prop}

theorem congr (h : UR P) (h1 : ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), (∀ i, c i ∈ Rl A) → (Q A E c ↔ P A E c)) : UR Q :=
  let ⟨φ, h⟩ := h; ⟨φ, fun A E c hc => (h1 A E c hc).trans (h A E c hc)⟩

theorem imp (h : UR P) (h' : UR Q) : UR fun A E c => P A E c → Q A E c :=
  let ⟨φ, h⟩ := h; let ⟨ψ, h'⟩ := h'; ⟨.imp φ ψ, fun A E c hc => imp_congr (h A E c hc) (h' A E c hc)⟩

theorem false : UR fun A _ (_ : Fin n → A) => False := ⟨.falsum, fun _ _ _ _ => Iff.rfl⟩

theorem not (h : UR P) : UR fun A E c => ¬ P A E c := h.imp .false

theorem true : UR fun A _ (_ : Fin n → A) => True := (UR.not .false).congr fun _ _ _ _ => by simp

theorem and (h : UR P) (h' : UR Q) : UR fun A E c => P A E c ∧ Q A E c := (h.imp h'.not).not.congr fun _ _ _ _ => by tauto

theorem or (h : UR P) (h' : UR Q) : UR fun A E c => P A E c ∨ Q A E c := (h.not.imp h').congr fun _ _ _ _ => by tauto

theorem iff (h : UR P) (h' : UR Q) : UR fun A E c => P A E c ↔ Q A E c := ((h.imp h').and (h'.imp h)).congr fun _ _ _ _ => by tauto

theorem all {P : ∀ A : ZModel.{u}, A → (Fin n → A) → A → Prop} (h : UR fun A E (c : Fin (n + 1) → A) => P A E (Fin.init c) (c (Fin.last n))) :
    UR fun A E c => ∀ y, y ∈ Rl A → P A E c y :=
  let ⟨φ, h⟩ := h
  ⟨.all φ, fun A E c hc => forall_congr' fun y => imp_congr_right fun hy => by have := h A E (Fin.snoc c y) (forall_snoc_mem hc hy); simpa using this⟩

theorem ex {P : ∀ A : ZModel.{u}, A → (Fin n → A) → A → Prop} (h : UR fun A E (c : Fin (n + 1) → A) => P A E (Fin.init c) (c (Fin.last n))) :
    UR fun A E c => ∃ y, y ∈ Rl A ∧ P A E c y :=
  (UR.all (P := fun A E c y => ¬ P A E c y) h.not).not.congr fun _ _ _ _ => by simp

theorem rename {m : ℕ} (h : UR P) (g : Fin n → Fin m) : UR fun A E (c : Fin m → A) => P A E (c ∘ g) :=
  let ⟨φ, h⟩ := h; ⟨φ.rename g, fun A E c hc => (h A E _ fun i => hc (g i)).trans (φ.real_rename g c).symm⟩

theorem init (h : UR P) : UR fun A E (c : Fin (n + 1) → A) => P A E (Fin.init c) := h.rename Fin.castSucc

theorem last₂ {P : ∀ A : ZModel.{u}, A → (Fin n → A) → A → Prop} (h : UR fun A E (c : Fin (n + 1) → A) => P A E (Fin.init c) (c (Fin.last n))) :
    UR fun A E (c : Fin (n + 2) → A) => P A E (Fin.init (Fin.init c)) (c (Fin.last (n + 1))) := by
  refine (h.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n + 1)))).congr fun A E c _ => ?_
  rw [show Fin.init (c ∘ Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n + 1))) = Fin.init (Fin.init c) by ext i; simp [Fin.init] ]
  simp

/-- A relation between parameters and one more real, at some of the variables. -/
theorem closed₁ {P : ∀ A : ZModel.{u}, A → (Fin n → A) → A → Prop} (h : UR fun A E (c : Fin (n + 1) → A) => P A E (Fin.init c) (c (Fin.last n)))
    {m : ℕ} (r : Fin n → Fin m) (j : Fin m) : UR fun A E (c : Fin m → A) => P A E (fun i => c (r i)) (c j) :=
  (h.rename (Fin.snoc r j)).congr fun A E c _ => by simp [Fin.init_def]

/-- A relation between parameters and two more reals, at some of the variables. -/
theorem closed₂ {P : ∀ A : ZModel.{u}, A → (Fin n → A) → A → A → Prop}
    (h : UR fun A E (c : Fin (n + 2) → A) => P A E (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))))
    {m : ℕ} (r : Fin n → Fin m) (j k : Fin m) : UR fun A E (c : Fin m → A) => P A E (fun i => c (r i)) (c j) (c k) :=
  (h.rename (Fin.snoc (Fin.snoc r j : Fin (n + 1) → Fin m) k)).congr fun A E c _ => by simp [Fin.init_def]

/-- A relation between parameters and three more reals, at some of the variables. -/
theorem closed₃ {P : ∀ A : ZModel.{u}, A → (Fin n → A) → A → A → A → Prop}
    (h : UR fun A E (c : Fin (n + 3) → A) => P A E (Fin.init (Fin.init (Fin.init c))) (Fin.init (Fin.init c) (Fin.last n)) (Fin.init c (Fin.last (n + 1))) (c (Fin.last (n + 2))))
    {m : ℕ} (r : Fin n → Fin m) (j k l : Fin m) : UR fun A E (c : Fin m → A) => P A E (fun i => c (r i)) (c j) (c k) (c l) :=
  (h.rename (Fin.snoc (Fin.snoc (Fin.snoc r j : Fin (n + 1) → Fin m) k : Fin (n + 2) → Fin m) l)).congr fun A E c _ => by simp [Fin.init_def]

/-- Equality of two of the variables. -/
theorem var_eq (i j : Fin n) : UR fun A _ (c : Fin n → A) => c i = c j := by
  refine (UR.ex (P := fun _ _ c w => (evn w = c i ∧ odd w = c i) ∧ evn w = c i ∧ odd w = c j) (.and
    ⟨.jn (Fin.last n) i.castSucc i.castSucc, fun _ _ _ _ => Iff.rfl⟩ ⟨.jn (Fin.last n) i.castSucc j.castSucc, fun _ _ _ _ => Iff.rfl⟩)).congr fun A E c hc => ?_
  constructor
  · intro h
    exact ⟨SetModel.jn (c i) (c i), jn_mem (hc i) (hc i), ⟨evn_jn (hc i) (hc i), odd_jn (hc i) (hc i)⟩, evn_jn (hc i) (hc i), (odd_jn (hc i) (hc i)).trans h⟩
  · rintro ⟨w, -, ⟨-, h1⟩, -, h2⟩; exact h1.symm.trans h2

end UR

theorem URT.comp_init {f : ∀ A : ZModel.{u}, A → (Fin n → A) → A} (hf : URT f) : URT fun A E (c : Fin (n + 1) → A) => f A E (Fin.init c) :=
  ⟨fun A E _ hc => hf.1 A E _ fun i => hc i.castSucc, UR.last₂ (P := fun A E c y => y = f A E c) hf.2⟩

theorem URN.comp_init {f : ∀ A : ZModel.{u}, A → (Fin n → A) → A} (hf : URN f) : URN fun A E (c : Fin (n + 1) → A) => f A E (Fin.init c) :=
  ⟨fun A E _ hc => hf.1 A E _ fun i => hc i.castSucc, UR.last₂ (P := fun A E c y => app y ∅ = f A E c) hf.2⟩

theorem URT.var (i : Fin n) : URT fun A _ (c : Fin n → A) => c i := ⟨fun _ _ _ hc => hc i, UR.var_eq _ _⟩

theorem URT.rename {m : ℕ} {f : ∀ A : ZModel.{u}, A → (Fin n → A) → A} (hf : URT f) (r : Fin n → Fin m) : URT fun A E (c : Fin m → A) => f A E (fun i => c (r i)) :=
  ⟨fun A E _ hc => hf.1 A E _ fun i => hc (r i), UR.closed₁ (P := fun A E c y => y = f A E c) hf.2 (fun i => (r i).castSucc) (Fin.last m)⟩

/-- A function that is one of the variables. -/
theorem URT.of_var {f : ∀ A : ZModel.{u}, A → (Fin n → A) → A} (i : Fin n) (h : ∀ A E c, f A E c = c i) : URT f := by
  rw [show f = fun _ _ c => c i from funext fun A => funext fun E => funext fun c => h A E c]; exact .var i

namespace UR

variable {f g : ∀ A : ZModel.{u}, A → (Fin n → A) → A}

/-- Substitution of a function with real values for the last variable. -/
theorem inst {P : ∀ A : ZModel.{u}, A → (Fin n → A) → A → Prop} (hf : URT f)
    (h : UR fun A E (c : Fin (n + 1) → A) => P A E (Fin.init c) (c (Fin.last n))) : UR fun A E c => P A E c (f A E c) :=
  (UR.ex (P := fun A E c y => y = f A E c ∧ P A E c y) (hf.2.and h)).congr fun A E c hc =>
    ⟨fun h => ⟨_, hf.1 A E c hc, rfl, h⟩, by rintro ⟨_, -, rfl, h⟩; exact h⟩

/-- Substitution of a function whose values are numbers for the first digit of the last variable. -/
theorem instN {P : ∀ A : ZModel.{u}, A → (Fin n → A) → A → Prop} (hf : URN f)
    (h : UR fun A E (c : Fin (n + 1) → A) => P A E (Fin.init c) (app (c (Fin.last n)) ∅)) : UR fun A E c => P A E c (f A E c) :=
  (UR.ex (P := fun A E c y => app y ∅ = f A E c ∧ P A E c (app y ∅)) (hf.2.and h)).congr fun A E c hc => by
    constructor
    · intro h
      have h1 : app (cstR (f A E c)) ∅ = f A E c := app_cstR empty_mem_omega
      exact ⟨_, cstR_mem (hf.1 A E c hc), h1, by rwa [h1]⟩
    · rintro ⟨y, -, h1, h⟩; rwa [h1] at h

/-- Substitution of functions with real values for all variables. -/
theorem comp {m : ℕ} {P : ∀ A : ZModel.{u}, A → (Fin m → A) → Prop} (h : UR P) {θ : Fin m → ∀ A : ZModel.{u}, A → (Fin n → A) → A} (hθ : ∀ i, URT (θ i)) :
    UR fun A E c => P A E fun i => θ i A E c := by
  suffices H : ∀ (m : ℕ) (Q : ∀ A : ZModel.{u}, A → (Fin n → A) → (Fin m → A) → Prop), (UR fun A E (c : Fin (n + m) → A) => Q A E (fun i => c (Fin.castAdd m i)) (fun i => c (Fin.natAdd n i))) →
      ∀ θ : Fin m → ∀ A : ZModel.{u}, A → (Fin n → A) → A, (∀ i, URT (θ i)) → UR fun A E c => Q A E c fun i => θ i A E c from
    H m (fun A E _ d => P A E d) (h.rename (Fin.natAdd n)) θ hθ
  clear h hθ θ P m
  intro m
  induction m with
  | zero => intro Q h θ _; exact h.congr fun A E c _ => by rw [show (fun i => θ i A E c) = fun i => c (Fin.natAdd n i) from funext fun i => i.elim0]; rfl
  | succ m ih =>
    intro Q h θ hθ
    refine (ih (fun A E c d => Q A E c (Fin.snoc d (θ (Fin.last m) A E c))) ?_ (fun i => θ i.castSucc) fun i => hθ _).congr fun A E c _ => ?_
    · refine inst (P := fun A E (c : Fin (n + m) → A) y => Q A E (fun i => c (Fin.castAdd m i)) (Fin.snoc (fun i => c (Fin.natAdd n i)) y)) ((hθ (Fin.last m)).rename (Fin.castAdd m)) ?_
      refine h.congr fun A E c _ => ?_
      rw [show (Fin.snoc (fun i => Fin.init c (Fin.natAdd n i)) (c (Fin.last (n + m))) : Fin (m + 1) → A) = fun i => c (Fin.natAdd n i) from
        funext fun i => Fin.lastCases (by simp) (fun i => by simp [Fin.init]) i]
      rfl
    · rw [show (Fin.snoc (fun i => θ i.castSucc A E c) (θ (Fin.last m) A E c) : Fin (m + 1) → A) = fun i => θ i A E c from
        funext fun i => Fin.lastCases (by simp) (fun i => by simp) i]

theorem eq (hf : URT f) (hg : URT g) : UR fun A E c => f A E c = g A E c := UR.inst (P := fun A E c y => y = g A E c) hf hg.2

theorem eqN (hf : URN f) (hg : URN g) : UR fun A E c => f A E c = g A E c := UR.instN (P := fun A E c y => y = g A E c) hf hg.2

theorem mem (hf : URT f) : UR fun A E c => f A E c ∈ E := UR.inst (P := fun _ E _ y => y ∈ E) hf ⟨.mem (Fin.last n), fun _ _ _ _ => Iff.rfl⟩

/-- A quantifier over the numbers. -/
theorem allN {P : ∀ A : ZModel.{u}, A → (Fin n → A) → A → Prop} (h : UR fun A E (c : Fin (n + 1) → A) => P A E (Fin.init c) (app (c (Fin.last n)) ∅)) :
    UR fun A E c => ∀ k, k ∈ (omega : A) → P A E c k :=
  (UR.all (P := fun A E c y => P A E c (app y ∅)) h).congr fun A E c _ =>
    ⟨fun h y hy => h _ (tg_mem hy), fun h k hk => by have := h _ (cstR_mem hk); rwa [app_cstR empty_mem_omega] at this⟩

theorem exN {P : ∀ A : ZModel.{u}, A → (Fin n → A) → A → Prop} (h : UR fun A E (c : Fin (n + 1) → A) => P A E (Fin.init c) (app (c (Fin.last n)) ∅)) :
    UR fun A E c => ∃ k, k ∈ (omega : A) ∧ P A E c k :=
  (UR.allN (P := fun A E c y => ¬ P A E c y) h.not).not.congr fun _ _ _ _ => by simp

end UR

/-! ### Operations on numbers and on reals -/

/-- The extensible list of rules of `prove_ur`. -/
syntax "ur_step" : tactic

/-- Proves goals `UR P`, `URT f` and `URN f`: that one real formula defines a relation or the graph of a function in all models of ZF. -/
macro "prove_ur" : tactic => `(tactic| ((repeat' ur_step); done))

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible exact URT.var _)
macro_rules | `(tactic| ur_step) => `(tactic| (with_reducible refine UR.eq ?_ ?_) <;> prove_ur)
macro_rules | `(tactic| ur_step) => `(tactic| (with_reducible refine UR.eqN ?_ ?_) <;> prove_ur)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.mem ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.imp ?_ ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.not ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.iff ?_ ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.or ?_ ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.and ?_ ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.ex ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.exN ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.all ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.allN ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible exact UR.false)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible exact UR.true)
macro_rules | `(tactic| ur_step) => `(tactic| assumption)
macro_rules | `(tactic| ur_step) => `(tactic| dsimp only [Fin.init])

section Terms

variable {f g h : ∀ A : ZModel.{u}, A → (Fin n → A) → A}

theorem URN.empty : URN fun A _ (_ : Fin n → A) => (∅ : A) := by
  refine ⟨fun _ _ _ _ => empty_mem_omega, ?_⟩
  -- `x(0) = 0`: the first digit is not a successor
  refine (UR.all (P := fun _ _ c y => ¬ app (c (Fin.last n)) ∅ = succ (app y ∅)) (.not ⟨.suc (Fin.last _) (Fin.last n).castSucc, fun _ _ _ _ => Iff.rfl⟩)).congr
    fun A E c hc => ⟨fun h y _ h' => succ_ne_empty _ (h'.symm.trans h), fun h => ?_⟩
  refine (omega_cases (tg_mem (hc (Fin.last n)))).resolve_right ?_
  rintro ⟨j, hj, h1⟩
  exact h _ (cstR_mem hj) (by rw [app_cstR empty_mem_omega]; exact h1)

theorem URN.app (hf : URT f) (hg : URN g) : URN fun A E c => app (f A E c) (g A E c) := by
  refine ⟨fun A E c hc => (mem_Rl.1 (hf.1 A E c hc)).app_mem (hg.1 A E c hc), ?_⟩
  refine UR.inst (P := fun A E c y => SetModel.app (c (Fin.last n)) ∅ = SetModel.app y (g A E (Fin.init c))) hf.comp_init ?_
  refine UR.instN (P := fun A E c y => SetModel.app (c (Fin.last n).castSucc) ∅ = SetModel.app (c (Fin.last (n + 1))) y) hg.comp_init.comp_init ?_
  exact UR.congr ⟨.val (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc, fun _ _ _ _ => Iff.rfl⟩ fun _ _ _ _ => eq_comm

theorem URN.succ (hf : URN f) : URN fun A E c => succ (f A E c) := by
  refine ⟨fun A E c hc => succ_mem_omega (hf.1 A E c hc), ?_⟩
  exact UR.instN (P := fun A E c y => SetModel.app (c (Fin.last n)) ∅ = SetModel.succ y) hf.comp_init ⟨.suc (Fin.last _) (Fin.last n).castSucc, fun _ _ _ _ => Iff.rfl⟩

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible exact URN.empty)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URN.app ?_ ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URN.succ ?_)

/-- A function that is given by its graph. -/
theorem URT.of_graph (h1 : ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), (∀ i, c i ∈ Rl A) → f A E c ∈ Rl A)
    (h2 : UR fun A E (c : Fin (n + 1) → A) => ∀ k, k ∈ (omega : A) → app (c (Fin.last n)) k = app (f A E (Fin.init c)) k) : URT f :=
  ⟨h1, h2.congr fun A E c hc => ⟨fun h _ _ => by rw [h], fun h => Rl_ext (hc _) (h1 A E _ fun i => hc i.castSucc) h⟩⟩

/-- The real whose digits are given by a function with numbers as values. -/
theorem URT.lam {F : ∀ A : ZModel.{u}, A → (Fin n → A) → A → A} (hF : URN fun A E (c : Fin (n + 1) → A) => F A E (Fin.init c) (app (c (Fin.last n)) ∅))
    (hF' : ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), DT fun d : Fin 1 → A => F A E c (d 0) := by intro A E c; prove_def) :
    URT fun A E c => SetModel.lam omega (F A E c) := by
  have h1 : ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), (∀ i, c i ∈ Rl A) → ∀ k, k ∈ (omega : A) → F A E c k ∈ (omega : A) := fun A E c hc k hk => by
    have := hF.1 A E (Fin.snoc c (cstR k)) (forall_snoc_mem hc (cstR_mem hk))
    simpa [app_cstR empty_mem_omega] using this
  refine .of_graph (fun A E c hc => mem_Rl.2 ((isFn_lam _ (hF' A E c)).isFunc fun k hk => by rw [app_lam hk (hF' A E c)]; exact h1 A E c hc k hk)) ?_
  refine (UR.allN (P := fun A E c k => app (c (Fin.last n)) k = F A E (Fin.init c) k) (UR.eqN (.app (.var (Fin.last n).castSucc) (.app (.var _) .empty)) ?_)).congr
    fun A E c hc => forall_congr' fun k => imp_congr_right fun hk => by rw [app_lam hk (hF' A E _)]
  refine ⟨fun A E c hc => h1 A E _ (fun i => hc i.castSucc.castSucc) _ (tg_mem (hc _)), ?_⟩
  exact UR.closed₂ (P := fun A E c k y => app y ∅ = F A E c (app k ∅)) hF.2 (fun i => i.castSucc.castSucc.castSucc) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))

/-- Recursion on the numbers with numbers as values. -/
theorem URN.natRec {a : ∀ A : ZModel.{u}, A → (Fin n → A) → A} {H : ∀ A : ZModel.{u}, A → (Fin n → A) → A → A → A} (ha : URN a)
    (hH : URN fun A E (c : Fin (n + 2) → A) => H A E (Fin.init (Fin.init c)) (SetModel.app (Fin.init c (Fin.last n)) ∅) (SetModel.app (c (Fin.last (n + 1))) ∅)) (hg : URN g)
    (hH' : ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), DT fun d : Fin 2 → A => H A E c (d 0) (d 1) := by intro A E c; prove_def) :
    URN fun A E c => natRec (a A E c) (H A E c) (g A E c) := by
  have h1 : ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), (∀ i, c i ∈ Rl A) → ∀ i r, i ∈ (omega : A) → r ∈ (omega : A) → H A E c i r ∈ (omega : A) := fun A E c hc i r hi hr => by
    have := hH.1 A E (Fin.snoc (Fin.snoc c (cstR i) : Fin (n + 1) → A) (cstR r)) (forall_snoc_mem (forall_snoc_mem hc (cstR_mem hi)) (cstR_mem hr))
    simpa [app_cstR empty_mem_omega, Fin.init_snoc] using this
  have h2 : ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), (∀ i, c i ∈ Rl A) → ∀ k, k ∈ (omega : A) → SetModel.natRec (a A E c) (H A E c) k ∈ (omega : A) := fun A E c hc k hk => by
    have h3 : ∀ {m : ℕ} {f g : (Fin m → A) → A}, DT f → DT g → DT fun d => H A E c (f d) (g d) := fun hf hg =>
      (hH' A E c).subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
    refine omega_induction (P := fun k => SetModel.natRec (a A E c) (H A E c) k ∈ (omega : A)) (by prove_def) ?_ (fun k hk ih => ?_) hk
    · rw [natRec_empty (hH' A E c)]; exact ha.1 A E c hc
    · rw [natRec_succ (hH' A E c) hk]; exact h1 A E c hc _ _ hk ih
  refine ⟨fun A E c hc => h2 A E c hc _ (hg.1 A E c hc), ?_⟩
  -- the computation is one real `w`
  have hR : UR fun A E (c : Fin (n + 2) → A) => ∀ i, i ∈ (omega : A) → SetModel.app (c (Fin.last (n + 1))) (SetModel.succ i) = H A E (Fin.init (Fin.init c)) i (SetModel.app (c (Fin.last (n + 1))) i) := by
    refine UR.allN (P := fun A E c i => SetModel.app (c (Fin.last (n + 1))) (SetModel.succ i) = H A E (Fin.init (Fin.init c)) i (SetModel.app (c (Fin.last (n + 1))) i)) ?_
    refine UR.eqN (f := fun A E (c : Fin (n + 3) → A) => SetModel.app (c (Fin.last (n + 1)).castSucc) (SetModel.succ (SetModel.app (c (Fin.last (n + 2))) ∅)))
      (.app (.var _) (.succ (.app (.var _) .empty))) ⟨fun A E c hc => h1 A E _ (fun i => hc i.castSucc.castSucc.castSucc) _ _ (tg_mem (hc _))
        ((mem_Rl.1 (hc (Fin.last (n + 1)).castSucc)).app_mem (tg_mem (hc _))), ?_⟩
    refine UR.instN (P := fun A E c r => SetModel.app (c (Fin.last (n + 3))) ∅ = H A E (Fin.init (Fin.init (Fin.init (Fin.init c)))) (SetModel.app (c (Fin.last (n + 2)).castSucc) ∅) r)
      (f := fun A E (c : Fin (n + 4) → A) => SetModel.app (c (Fin.last (n + 1)).castSucc.castSucc) (SetModel.app (c (Fin.last (n + 2)).castSucc) ∅)) (.app (.var _) (.app (.var _) .empty)) ?_
    exact UR.closed₃ (P := fun A E c i r y => SetModel.app y ∅ = H A E c (SetModel.app i ∅) (SetModel.app r ∅)) hH.2 (fun i => i.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (n + 2)).castSucc.castSucc (Fin.last (n + 4)) (Fin.last (n + 3)).castSucc
  refine (UR.ex (P := fun A E c w => SetModel.app w ∅ = a A E (Fin.init c) ∧ (∀ i, i ∈ (omega : A) → SetModel.app w (SetModel.succ i) = H A E (Fin.init c) i (SetModel.app w i)) ∧
    SetModel.app (c (Fin.last n)) ∅ = SetModel.app w (g A E (Fin.init c))) (.and (.eqN (.app (.var _) .empty) ha.comp_init.comp_init) (.and hR (.eqN (.app (.var (Fin.last n).castSucc) .empty)
      (.app (.var _) hg.comp_init.comp_init))))).congr fun A E c hc => ?_
  have hc' : ∀ i, Fin.init c i ∈ Rl A := fun i => hc i.castSucc
  have h3 : ∀ {m : ℕ} {f g : (Fin m → A) → A}, DT f → DT g → DT fun d => H A E (Fin.init c) (f d) (g d) := fun hf hg =>
    (hH' A E (Fin.init c)).subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  constructor
  · intro h
    have h4 : ∀ k, k ∈ (omega : A) → SetModel.app (SetModel.lam omega (SetModel.natRec (a A E (Fin.init c)) (H A E (Fin.init c)))) k = SetModel.natRec (a A E (Fin.init c)) (H A E (Fin.init c)) k :=
      fun k hk => app_lam hk
    refine ⟨SetModel.lam omega (SetModel.natRec (a A E (Fin.init c)) (H A E (Fin.init c))), mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [h4 k hk]; exact h2 A E _ hc' k hk), ?_, fun i hi => ?_, ?_⟩
    · rw [h4 _ empty_mem_omega, natRec_empty (hH' A E _)]
    · rw [h4 _ (succ_mem_omega hi), h4 i hi, natRec_succ (hH' A E _) hi]
    · rw [h4 _ (hg.1 A E _ hc')]; exact h
  · rintro ⟨w, -, h4, h5, h6⟩
    refine h6.trans (omega_induction (P := fun k => SetModel.app w k = SetModel.natRec (a A E (Fin.init c)) (H A E (Fin.init c)) k) (by prove_def) ?_ (fun k hk ih => ?_) (hg.1 A E _ hc'))
    · rw [h4, natRec_empty (hH' A E _)]
    · rw [h5 k hk, ih, natRec_succ (hH' A E _) hk]

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URT.lam ?_ (by intros; prove_def))
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URN.natRec ?_ ?_ ?_ (by intros; prove_def))

theorem mem_omega_iff_natRec {V : Type u} [L.Structure V] [IsZF V] {i m : V} (hm : m ∈ (omega : V)) :
    i ∈ m ↔ ∃ k, k ∈ (omega : V) ∧ m = succ (SetModel.natRec i (fun _ r => succ r) k) := by
  constructor
  · refine omega_induction (P := fun m => i ∈ m → ∃ k, k ∈ (omega : V) ∧ m = succ (SetModel.natRec i (fun _ r => succ r) k)) (by prove_def)
      (fun h => absurd h (notMem_empty _)) (fun m _ ih h => ?_) hm
    rcases mem_succ.1 h with h | rfl
    · obtain ⟨k, hk, rfl⟩ := ih h
      exact ⟨succ k, succ_mem_omega hk, by rw [natRec_succ (H := fun _ r => succ r) (by prove_def) hk]⟩
    · exact ⟨∅, empty_mem_omega, by rw [natRec_empty (H := fun _ r => succ r) (by prove_def)]⟩
  · rintro ⟨k, hk, rfl⟩
    refine omega_induction (P := fun k => i ∈ succ (SetModel.natRec i (fun _ r => succ r) k)) (by prove_def) ?_ (fun k hk ih => ?_) hk
    · rw [natRec_empty (H := fun _ r => succ r) (by prove_def)]; exact mem_succ.2 (.inr rfl)
    · rw [natRec_succ (H := fun _ r => succ r) (by prove_def) hk]; exact mem_succ.2 (.inl ih)

/-- The order of the numbers. -/
theorem UR.memN (hf : URN f) (hg : URN g) : UR fun A E c => f A E c ∈ g A E c := by
  have h1 := hf.comp_init
  have h2 := hg.comp_init
  refine (UR.exN (P := fun A E c k => g A E c = succ (SetModel.natRec (f A E c) (fun _ r => succ r) k)) ?_).congr
    fun A E c hc => mem_omega_iff_natRec (hg.1 A E c hc)
  refine UR.eqN h2 (.succ (.natRec h1 (.succ (.app (.var _) .empty)) (.app (.var _) .empty)))

/-- A function with numbers as values that is given by its graph. -/
theorem URN.of_graph {P : ∀ A : ZModel.{u}, A → (Fin n → A) → A → Prop} (h1 : ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), (∀ i, c i ∈ Rl A) → f A E c ∈ (omega : A))
    (h2 : UR fun A E (c : Fin (n + 1) → A) => P A E (Fin.init c) (SetModel.app (c (Fin.last n)) ∅))
    (h3 : ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), (∀ i, c i ∈ Rl A) → ∀ k, k ∈ (omega : A) → (k = f A E c ↔ P A E c k)) : URN f :=
  ⟨h1, h2.congr fun A E _ hc => h3 A E _ (fun i => hc i.castSucc) _ (tg_mem (hc _))⟩

/-- The union of a number is its predecessor. -/
theorem URN.sUnion (hf : URN f) : URN fun A E c => sUnion (f A E c) := by
  have h1 := hf.comp_init
  refine .of_graph (P := fun A E c k => (f A E c = ∅ ∧ k = ∅) ∨ f A E c = SetModel.succ k) (fun A E c hc => sUnion_mem_omega (hf.1 A E c hc))
    (.or (.and (.eqN h1 .empty) (.eqN (.app (.var _) .empty) .empty)) (.eqN h1 (.succ (.app (.var _) .empty)))) fun A E c hc k _ => ?_
  rcases omega_cases (hf.1 A E c hc) with h | ⟨j, hj, h⟩
  · rw [h, show SetModel.sUnion (∅ : A) = ∅ from SetModel.ext fun z => by simp]
    exact ⟨fun h => .inl ⟨rfl, h⟩, fun h => h.elim And.right fun h => absurd h.symm (succ_ne_empty _)⟩
  · rw [h, sUnion_succ (isOrd_of_mem_omega hj).1]
    exact ⟨fun h => .inr (by rw [h]), fun h => h.elim (fun h => absurd h.1 (succ_ne_empty _)) fun h => (succ_inj h).symm⟩

/-- The least number with a property. -/
theorem URN.lst {P : ∀ A : ZModel.{u}, A → (Fin n → A) → A → Prop}
    (h : UR fun A E (c : Fin (n + 1) → A) => P A E (Fin.init c) (SetModel.app (c (Fin.last n)) ∅))
    (hP : ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), DP fun d : Fin 1 → A => P A E c (d 0) := by intro A E c; prove_def) :
    URN fun A E c => SetModel.lst fun k => k ∈ (omega : A) ∧ P A E c k := by
  have h1 : ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), DP fun d : Fin 1 → A => d 0 ∈ (omega : A) ∧ P A E c (d 0) := fun A E c =>
    .and (by prove_def) (hP A E c)
  have h2 := UR.last₂ (P := fun A E c y => P A E c (SetModel.app y ∅)) h
  have h3 : ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), SetModel.lst (fun k => k ∈ (omega : A) ∧ P A E c k) ∈ (omega : A) := fun A E c => by
    rcases lst_eq_iff.1 (rfl : SetModel.lst (fun k => k ∈ (omega : A) ∧ P A E c k) = _) with h | ⟨-, h⟩
    · exact h.2.1.1
    · rw [h]; exact empty_mem_omega
  refine .of_graph (P := fun A E c k => (P A E c k ∧ ∀ i, i ∈ (omega : A) → i ∈ k → ¬ P A E c i) ∨ ((∀ i, i ∈ (omega : A) → ¬ P A E c i) ∧ k = ∅)) (fun A E c _ => h3 A E c)
    (.or (.and h (UR.allN (P := fun A E c i => i ∈ SetModel.app (c (Fin.last n)) ∅ → ¬ P A E (Fin.init c) i) (.imp (.memN (.app (.var _) .empty) (.app (.var _) .empty)) (.not h2))))
      (.and (UR.allN (P := fun A E c i => ¬ P A E (Fin.init c) i) (.not h2)) (.eqN (.app (.var _) .empty) .empty))) fun A E c hc k hk => ?_
  rw [lst_eq_iff]
  constructor
  · rintro (⟨-, h4, h5⟩ | ⟨h4, h5⟩)
    · exact .inl ⟨h4.2, fun i hi h6 h7 => h5 i h6 ⟨hi, h7⟩⟩
    · refine .inr ⟨fun i hi h6 => ?_, h5⟩
      exact h4 _ (lst_spec (P := fun k => k ∈ (omega : A) ∧ P A E c k) (isOrd_of_mem_omega hi) ⟨hi, h6⟩ (h1 A E c))
  · rintro (⟨h4, h5⟩ | ⟨h4, h5⟩)
    · exact .inl ⟨isOrd_of_mem_omega hk, ⟨hk, h4⟩, fun i h6 h7 => h5 i h7.1 h6 h7.2⟩
    · exact .inr ⟨fun i h6 => h4 i h6.2.1.1 h6.2.1.2, h5⟩

/-- The constant sequence with a number as value. -/
theorem URT.cstR (hf : URN f) : URT fun A E c => SetModel.cstR (f A E c) := by
  have h := hf.comp_init
  exact URT.lam (F := fun A E c _ => f A E c) h

theorem URN.comp {m : ℕ} {f : ∀ A : ZModel.{u}, A → (Fin m → A) → A} (hf : URN f) {θ : Fin m → ∀ A : ZModel.{u}, A → (Fin n → A) → A} (hθ : ∀ i, URT (θ i)) :
    URN fun A E c => f A E fun i => θ i A E c := by
  refine ⟨fun A E c hc => hf.1 A E _ fun i => (hθ i).1 A E c hc, ?_⟩
  refine (UR.comp hf.2 (θ := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, A → (Fin (n + 1) → A) → A) (fun i A E c => θ i A E (Fin.init c)) fun _ _ c => c (Fin.last n))
    (Fin.lastCases (by simpa using URT.var _) fun i => by simpa using (hθ i).comp_init)).congr fun A E c _ => ?_
  simp [Fin.init_def]

theorem URT.comp {m : ℕ} {f : ∀ A : ZModel.{u}, A → (Fin m → A) → A} (hf : URT f) {θ : Fin m → ∀ A : ZModel.{u}, A → (Fin n → A) → A} (hθ : ∀ i, URT (θ i)) :
    URT fun A E c => f A E fun i => θ i A E c := by
  refine ⟨fun A E c hc => hf.1 A E _ fun i => (hθ i).1 A E c hc, ?_⟩
  refine (UR.comp hf.2 (θ := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, A → (Fin (n + 1) → A) → A) (fun i A E c => θ i A E (Fin.init c)) fun _ _ c => c (Fin.last n))
    (Fin.lastCases (by simpa using URT.var _) fun i => by simpa using (hθ i).comp_init)).congr fun A E c _ => ?_
  simp [Fin.init_def]

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.memN ?_ ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URN.sUnion ?_)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URN.lst ?_ (by intros; prove_def))
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URT.cstR ?_)

theorem URN.dbl (hf : URN f) : URN fun A E c => dbl (f A E c) := by
  have h : URN fun A _ (c : Fin 1 → A) => SetModel.dbl (SetModel.app (c 0) ∅) := by
    unfold SetModel.dbl; prove_ur
  simpa [app_cstR empty_mem_omega] using h.comp (θ := ![fun A E c => SetModel.cstR (f A E c)]) fun i => by fin_cases i; exact URT.cstR hf

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URN.dbl ?_)

theorem URN.pr (hf : URN f) (hg : URN g) : URN fun A E c => pr (f A E c) (g A E c) := by
  have h : URN fun A _ (c : Fin 2 → A) => SetModel.pr (SetModel.app (c 0) ∅) (SetModel.app (c 1) ∅) := by
    unfold SetModel.pr; prove_ur
  simpa [app_cstR empty_mem_omega] using h.comp (θ := ![fun A E c => SetModel.cstR (f A E c), fun A E c => SetModel.cstR (g A E c)]) fun i => by fin_cases i <;> first | exact URT.cstR hf | exact URT.cstR hg

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URN.pr ?_ ?_)

theorem URN.encn (hf : URT f) (hg : URN g) : URN fun A E c => encn (f A E c) (g A E c) := by
  have h : URN fun A _ (c : Fin 2 → A) => SetModel.encn (c 0) (SetModel.app (c 1) ∅) := by
    unfold SetModel.encn; prove_ur
  simpa [app_cstR empty_mem_omega] using h.comp (θ := ![f, fun A E c => SetModel.cstR (g A E c)]) fun i => by fin_cases i <;> first | exact hf | exact URT.cstR hg

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URN.encn ?_ ?_)

theorem URN.dcd (hf : URT f) (hg : URT g) (hh : URN h) : URN fun A E c => dcd (f A E c) (g A E c) (h A E c) := by
  have h' : URN fun A _ (c : Fin 3 → A) => SetModel.dcd (c 0) (c 1) (SetModel.app (c 2) ∅) := by
    unfold SetModel.dcd; prove_ur
  simpa [app_cstR empty_mem_omega] using h'.comp (θ := ![f, g, fun A E c => SetModel.cstR (h A E c)]) fun i => by fin_cases i <;> first | exact hf | exact hg | exact URT.cstR hh

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URN.dcd ?_ ?_ ?_)

theorem URT.cf (hf : URT f) (hg : URT g) : URT fun A E c => cf (f A E c) (g A E c) := by
  have h : URT fun A _ (c : Fin 2 → A) => SetModel.cf (c 0) (c 1) := by
    unfold SetModel.cf; prove_ur
  simpa [app_cstR empty_mem_omega] using h.comp (θ := ![f, g]) fun i => by fin_cases i <;> first | exact hf | exact hg

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URT.cf ?_ ?_)

theorem URT.evn (hf : URT f) : URT fun A E c => evn (f A E c) := by
  have h : URT fun A _ (c : Fin 1 → A) => SetModel.evn (c 0) := by
    unfold SetModel.evn; prove_ur
  simpa [app_cstR empty_mem_omega] using h.comp (θ := ![f]) fun i => by fin_cases i; exact hf

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URT.evn ?_)

theorem URT.odd (hf : URT f) : URT fun A E c => odd (f A E c) := by
  have h : URT fun A _ (c : Fin 1 → A) => SetModel.odd (c 0) := by
    unfold SetModel.odd; prove_ur
  simpa [app_cstR empty_mem_omega] using h.comp (θ := ![f]) fun i => by fin_cases i; exact hf

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URT.odd ?_)

theorem URN.tg (hf : URT f) : URN fun A E c => tg (f A E c) := by
  have h : URN fun A _ (c : Fin 1 → A) => SetModel.tg (c 0) := by
    unfold SetModel.tg; prove_ur
  simpa [app_cstR empty_mem_omega] using h.comp (θ := ![f]) fun i => by fin_cases i; exact hf

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URN.tg ?_)

theorem URT.jn (hf : URT f) (hg : URT g) : URT fun A E c => jn (f A E c) (g A E c) := by
  have h : URT fun A _ (c : Fin 2 → A) => SetModel.jn (c 0) (c 1) := by
    refine ⟨fun A E c hc => jn_mem (hc 0) (hc 1), ?_⟩
    refine UR.congr (P := fun A E c => SetModel.evn (c (Fin.last 2)) = c 0 ∧ SetModel.odd (c (Fin.last 2)) = c 1) (by prove_ur) fun A E c hc => ?_
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h]; exact ⟨evn_jn (hc 0) (hc 1), odd_jn (hc 0) (hc 1)⟩
    · exact (jn_evn_odd (hc _)).symm.trans (by rw [h.1, h.2]; rfl)
  exact h.comp (θ := ![f, g]) fun i => by fin_cases i <;> first | exact hf | exact hg

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URT.jn ?_ ?_)

theorem URT.mk (hf : URN f) (hg : URT g) : URT fun A E c => mk (f A E c) (g A E c) := by
  unfold SetModel.mk; prove_ur

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URT.mk ?_ ?_)

theorem row_eq_lam {V : Type u} [L.Structure V] [IsZF V] {n x : V} (hn : n ∈ (omega : V)) (hx : x ∈ Rl V) :
    row n x = lam omega fun k => SetModel.app x (sUnion (pr n k)) :=
  Rl_ext (row_mem hx hn) (mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by
    rw [app_lam hk]; exact (mem_Rl.1 hx).app_mem (sUnion_mem_omega (pr_mem hn hk)))) fun k hk => by
    obtain ⟨j, hj, h⟩ := (omega_cases (pr_mem hn hk)).resolve_left (pr_ne hn hk)
    rw [app_lam hk, app_row hn hk hj h.symm, h, sUnion_succ (isOrd_of_mem_omega hj).1]

theorem URT.row (hf : URN f) (hg : URT g) : URT fun A E c => row (f A E c) (g A E c) := by
  have h : URT fun A E c => SetModel.lam omega fun k => SetModel.app (g A E c) (SetModel.sUnion (SetModel.pr (f A E c) k)) := by
    have hf' := hf.comp_init
    have hg' := hg.comp_init
    prove_ur
  exact ⟨fun A E c hc => row_mem (hg.1 A E c hc) (hf.1 A E c hc), h.2.congr fun A E c hc => by
    beta_reduce
    rw [Fin.init_def, row_eq_lam (hf.1 A E _ fun i => hc i.castSucc) (hg.1 A E _ fun i => hc i.castSucc)]⟩

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URT.row ?_ ?_)

theorem URT.sc (hf : URT f) (hg : URN g) : URT fun A E c => sc (f A E c) (g A E c) := URT.row hg hf

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine URT.sc ?_ ?_)

end Terms

/-- A formula without the predicate stays one after a substitution, and after the substitution of such a formula every formula is one. -/
theorem RF.EFree.rename : ∀ {m n : ℕ} {φ : RF m} (g : Fin m → Fin n), φ.EFree → (φ.rename g).EFree
  | _, _, .falsum, _, _ => trivial
  | _, _, .mem _, _, h => h.elim
  | _, _, .jn _ _ _, _, _ => trivial
  | _, _, .sec _ _ _, _, _ => trivial
  | _, _, .val _ _ _, _, _ => trivial
  | _, _, .suc _ _, _, _ => trivial
  | _, _, .imp φ ψ, g, h => ⟨rename (φ := φ) g h.1, rename (φ := ψ) g h.2⟩
  | _, _, .all φ, _, h => rename (φ := φ) _ h

theorem RF.EFree.subst {θ : RF (n + 1)} (hθ : θ.EFree) : ∀ {m : ℕ} (g : Fin n → Fin m) (φ : RF m), (θ.subst g φ).EFree
  | _, _, .falsum => trivial
  | _, _, .mem _ => hθ.rename _
  | _, _, .jn _ _ _ => trivial
  | _, _, .sec _ _ _ => trivial
  | _, _, .val _ _ _ => trivial
  | _, _, .suc _ _ => trivial
  | _, g, .imp φ ψ => ⟨hθ.subst g φ, hθ.subst g ψ⟩
  | _, _, .all φ => hθ.subst _ φ

/-- A relation of reals that is given by one real formula is given by one without the predicate. -/
theorem UR.exists_efree {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : UR fun A _ c => P A c) :
    ∃ φ : RF n, φ.EFree ∧ ∀ (A : ZModel.{u}) (E : A) (c : Fin n → A), (∀ i, c i ∈ Rl A) → (P A c ↔ φ.Real E c) := by
  obtain ⟨φ, h⟩ := h
  refine ⟨(RF.falsum : RF 1).subst (n := 0) Fin.elim0 φ, RF.EFree.subst (θ := .falsum) (by unfold RF.EFree; trivial) _ φ, fun A E c hc => ?_⟩
  exact (h A _ c hc).trans (RF.real_subst _ φ _ hc).symm

/-- The graph of the evaluation of codes of continuous functions is given by a real formula without the predicate. -/
theorem exists_real_cf : ∃ φ : RF 3, φ.EFree ∧ ∀ (A : ZModel.{u}) (E : A) (c : Fin 3 → A), (∀ i, c i ∈ Rl A) → (c 2 = cf (c 0) (c 1) ↔ φ.Real E c) :=
  UR.exists_efree (P := fun _ c => c 2 = cf (c 0) (c 1)) (by prove_ur)

/-- Sets of reals that one real formula without the predicate defines are in every good class. -/
theorem IsGood.of_UR {W : Type u} [L.Structure W] [IsZF W] {𝒟 : W → Prop} (h𝒟 : IsGood 𝒟) {P : ∀ A : ZModel.{u}, A → Prop} (h : UR fun A _ (c : Fin 1 → A) => P A (c 0))
    (hP : DP fun d : Fin 1 → W => P ⟨W⟩ (d 0) := by prove_def) : 𝒟 (sep (Rl W) (P ⟨W⟩)) := by
  obtain ⟨φ, h1, h2⟩ := UR.exists_efree (P := fun A c => P A (c 0)) h
  have h3 := h𝒟.arith φ h1
  rwa [show sep (Rl W) (P ⟨W⟩) = sep (Rl W) fun y => φ.Real ∅ ![y] from SetModel.ext fun y => by
    rw [mem_sep hP, mem_sep]; exact and_congr_right fun hy => h2 ⟨W⟩ ∅ ![y] fun i => by fin_cases i; exact hy]

end Uniform

/-! ### Absoluteness -/

namespace RF

section EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]

/-- An end embedding that is onto the reals preserves the truth of real formulas. -/
theorem real_endEmb (e : EndEmb W U) (he : ∀ y, y ∈ Rl U → ∃ x, y = e x) {E : W} : ∀ {n : ℕ} (φ : RF n) (c : Fin n → W), φ.Real (e E) (fun i => e (c i)) ↔ φ.Real E c
  | _, falsum, _ => Iff.rfl
  | _, mem _, _ => e.mem_iff
  | _, jn _ _ _, _ => by simp only [Real, ← e.map_evn, ← e.map_odd, e.eq_iff]
  | _, sec _ _ _, _ => by simp only [Real, sc, ← e.map_empty, ← e.map_app, ← e.map_row, e.eq_iff]
  | _, val _ _ _, _ => by simp only [Real, ← e.map_empty, ← e.map_app, e.eq_iff]
  | _, suc _ _, _ => by simp only [Real, ← e.map_empty, ← e.map_app, ← e.map_succ, e.eq_iff]
  | _, imp φ ψ, c => imp_congr (real_endEmb e he φ c) (real_endEmb e he ψ c)
  | _, all φ, c => by
    have h : ∀ x : W, (Fin.snoc (fun i => e (c i)) (e x) : Fin _ → U) = fun i => e ((Fin.snoc c x : Fin _ → W) i) := fun x => funext fun i =>
      Fin.lastCases (by simp) (fun i => by simp) i
    constructor
    · intro h1 x hx
      have h2 := h1 (e x) (e.mem_Rl_iff.2 hx)
      rw [h] at h2
      exact (real_endEmb e he φ _).1 h2
    · intro h1 y hy
      obtain ⟨x, rfl⟩ := he y hy
      rw [h]
      exact (real_endEmb e he φ _).2 (h1 x (e.mem_Rl_iff.1 hy))

end EndEmb

section RealV

variable {V : Type u} [L.Structure V] [IsZF V]

/-- `D` is a function on `w` that satisfies the recursion clauses of the doubling function. -/
def DblV (w D : V) : Prop :=
  IsFunc D w w ∧ ∀ m, m ∈ w → ((∀ t, t ∉ m) → m = app D m) ∧
    ∀ m', m' ∈ w → m' = succ m → ∀ a, a ∈ w → a = app D m → ∀ a', a' ∈ w → a' = succ a → ∀ b, b ∈ w → b = succ a' → b = app D m'

/-- The bounded form of the relation that `y` and `z` are the even and the odd half of `x`. -/
def JnV (v w x y z : V) : Prop :=
  ∃ D, D ∈ v ∧ DblV w D ∧ ∀ k, k ∈ w → ∀ d, d ∈ w → d = app D k → (∀ a, a ∈ w → a = app y k → a = app x d) ∧
    ∀ d', d' ∈ w → d' = succ d → ∀ a, a ∈ w → a = app z k → a = app x d'

/-- The bounded form of the relation that `x` is the section of `y` whose number is the first digit of `z`. -/
def SecV (v w x y z : V) : Prop :=
  ∃ D, D ∈ v ∧ DblV w D ∧ ∀ o, o ∈ w → (∀ t, t ∉ o) → ∀ n, n ∈ w → n = app z o → ∀ m, m ∈ w → ∃ h, h ∈ v ∧ IsFunc h w w ∧
    (∀ a, a ∈ w → a = app D m → a = app h o) ∧
    (∀ r, r ∈ w → ∀ r', r' ∈ w → r' = succ r → ∀ a, a ∈ w → a = app h r → ∀ b, b ∈ w → b = app D a → ∀ b', b' ∈ w → b' = succ b → b' = app h r') ∧
    ∀ a, a ∈ w → a = app h n → ∀ b, b ∈ w → b = app y a → b = app x m

/-- The bounded form of truth of a real formula: the quantifiers range over the functions from `w` to `w` in `v`. -/
def realV (v w E : V) : ∀ {n : ℕ}, RF n → (Fin n → V) → Prop
  | _, falsum, _ => False
  | _, mem i, c => c i ∈ E
  | _, jn i j k, c => JnV v w (c i) (c j) (c k)
  | _, sec i j k, c => SecV v w (c i) (c j) (c k)
  | _, val i j k, c => ∀ o, o ∈ w → (∀ t, t ∉ o) → ∀ a, a ∈ w → a = app (c j) o → ∀ b, b ∈ w → b = app (c k) o → b = app (c i) a
  | _, suc i j, c => ∀ o, o ∈ w → (∀ t, t ∉ o) → ∀ a, a ∈ w → a = app (c i) o → ∀ b, b ∈ w → b = app (c j) o → b = succ a
  | _, imp φ ψ, c => realV v w E φ c → realV v w E ψ c
  | _, all φ, c => ∀ y, y ∈ v → IsFunc y w w → realV v w E φ (Fin.snoc c y)

omit [IsZF V] in
/-- A bounded quantifier over an element that is given by a term. -/
theorem forall_mem_eq {w t : V} {P : V → Prop} (ht : t ∈ w) : (∀ a, a ∈ w → a = t → P a) ↔ P t :=
  ⟨fun h => h t ht rfl, by rintro h _ - rfl; exact h⟩

theorem forall_empty {P : V → Prop} : (∀ o, o ∈ (omega : V) → (∀ t, t ∉ o) → P o) ↔ P ∅ :=
  ⟨fun h => h ∅ empty_mem_omega notMem_empty, fun h o _ ho => by rwa [show o = ∅ from SetModel.ext fun t => iff_of_false (ho t) (notMem_empty t)]⟩

theorem isFunc_dbl : IsFunc (lam omega fun k : V => dbl k) omega omega := (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact dbl_mem hk

theorem dblV_iff {D : V} : DblV omega D ↔ D = lam omega fun k => dbl k := by
  constructor
  · rintro ⟨h1, h2⟩
    refine h1.ext isFunc_dbl fun k hk => ?_
    rw [app_lam hk]
    refine omega_induction (P := fun k => app D k = dbl k) (by prove_def) ?_ (fun k hk ih => ?_) hk
    · rw [dbl_empty]; exact ((h2 ∅ empty_mem_omega).1 notMem_empty).symm
    · have h3 := h1.app_mem hk
      have h4 := (h2 k hk).2 _ (succ_mem_omega hk) rfl _ h3 rfl _ (succ_mem_omega h3) rfl _ (succ_mem_omega (succ_mem_omega h3)) rfl
      rw [← h4, ih, dbl_succ hk]
  · rintro rfl
    refine ⟨isFunc_dbl, fun m hm => ⟨fun h => ?_, ?_⟩⟩
    · rw [show m = ∅ from SetModel.ext fun t => iff_of_false (h t) (notMem_empty t), app_lam empty_mem_omega, dbl_empty]
    · rintro _ - rfl _ - rfl _ - rfl _ - rfl
      rw [app_lam hm, app_lam (succ_mem_omega hm), dbl_succ hm]

variable {v : V} (hv : ∀ y, y ∈ Rl V → y ∈ v) {x y z : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hz : z ∈ Rl V)
include hv hx hy hz

theorem jnV_iff : JnV v omega x y z ↔ evn x = y ∧ odd x = z := by
  have h1 : JnV v omega x y z ↔ ∀ k, k ∈ (omega : V) → app y k = app x (dbl k) ∧ app z k = app x (succ (dbl k)) := by
    unfold JnV
    simp only [dblV_iff]
    constructor
    · rintro ⟨_, -, rfl, h⟩ k hk
      have h2 := h k hk _ (dbl_mem hk) (app_lam (F := fun k => dbl k) hk).symm
      exact ⟨h2.1 _ ((mem_Rl.1 hy).app_mem hk) rfl, h2.2 _ (succ_mem_omega (dbl_mem hk)) rfl _ ((mem_Rl.1 hz).app_mem hk) rfl⟩
    · intro h
      refine ⟨_, hv _ (mem_Rl.2 isFunc_dbl), rfl, fun k hk d _ hd => ?_⟩
      rw [app_lam hk] at hd
      subst hd
      exact ⟨by rintro _ - rfl; exact (h k hk).1, by rintro _ - rfl _ - rfl; exact (h k hk).2⟩
  rw [h1]
  constructor
  · intro h
    exact ⟨Rl_ext (evn_mem hx) hy fun k hk => by rw [app_evn hk, (h k hk).1], Rl_ext (odd_mem hx) hz fun k hk => by rw [app_odd hk, (h k hk).2]⟩
  · rintro ⟨rfl, rfl⟩ k hk
    exact ⟨app_evn hk, app_odd hk⟩

omit hy hz in
theorem secV_iff (hy : y ∈ Rl V) (hz : z ∈ Rl V) : SecV v omega x y z ↔ x = sc y (app z ∅) := by
  have hn := (mem_Rl.1 hz).app_mem empty_mem_omega
  -- the positions of the digits `m` of the sections
  have hq : ∀ m, m ∈ (omega : V) → ∀ r, r ∈ (omega : V) → natRec (dbl m) (fun _ a => succ (dbl a)) r ∈ (omega : V) ∧ succ (natRec (dbl m) (fun _ a => succ (dbl a)) r) = pr r m := by
    intro m hm r hr
    refine omega_induction (P := fun r => natRec (dbl m) (fun _ a => succ (dbl a)) r ∈ (omega : V) ∧ succ (natRec (dbl m) (fun _ a => succ (dbl a)) r) = pr r m) (by prove_def) ?_ (fun r hr ih => ?_) hr
    · rw [natRec_empty (H := fun _ a => succ (dbl a)) (by prove_def), pr_empty]; exact ⟨dbl_mem hm, rfl⟩
    · rw [natRec_succ (H := fun _ a => succ (dbl a)) (by prove_def) hr, pr_succ _ hr, ← ih.2, dbl_succ ih.1]
      exact ⟨succ_mem_omega (dbl_mem ih.1), rfl⟩
  have hq' : ∀ m, m ∈ (omega : V) → IsFunc (lam omega (natRec (dbl m) fun _ a => succ (dbl a))) omega omega := fun m hm =>
    (isFn_lam _).isFunc fun r hr => by rw [app_lam hr]; exact (hq m hm r hr).1
  have h1 : SecV v omega x y z ↔ ∀ m, m ∈ (omega : V) → app x m = app y (natRec (dbl m) (fun _ a => succ (dbl a)) (app z ∅)) := by
    unfold SecV
    simp only [dblV_iff]
    constructor
    · rintro ⟨_, -, rfl, h⟩ m hm
      obtain ⟨g, -, hg, h2, h3, h4⟩ := h ∅ empty_mem_omega notMem_empty _ hn rfl m hm
      have h5 : ∀ r, r ∈ (omega : V) → app g r = natRec (dbl m) (fun _ a => succ (dbl a)) r := fun r hr => by
        refine omega_induction (P := fun r => app g r = natRec (dbl m) (fun _ a => succ (dbl a)) r) (by prove_def) ?_ (fun r hr ih => ?_) hr
        · rw [natRec_empty (H := fun _ a => succ (dbl a)) (by prove_def)]
          exact (h2 _ (dbl_mem hm) (app_lam (F := fun k => dbl k) hm).symm).symm
        · rw [natRec_succ (H := fun _ a => succ (dbl a)) (by prove_def) hr, ← ih]
          have h6 := hg.app_mem hr
          exact (h3 r hr _ (succ_mem_omega hr) rfl _ h6 rfl _ (dbl_mem h6) (app_lam (F := fun k => dbl k) h6).symm _ (succ_mem_omega (dbl_mem h6)) rfl).symm
      have h6 := h4 _ (hg.app_mem hn) rfl _ ((mem_Rl.1 hy).app_mem (hg.app_mem hn)) rfl
      rw [← h6, h5 _ hn]
    · intro h
      refine ⟨_, hv _ (mem_Rl.2 isFunc_dbl), rfl, fun o _ ho n _ hn' m hm => ?_⟩
      obtain rfl : o = ∅ := SetModel.ext fun t => iff_of_false (ho t) (notMem_empty t)
      subst hn'
      refine ⟨_, hv _ (mem_Rl.2 (hq' m hm)), hq' m hm, ?_, ?_, ?_⟩
      · rintro _ - rfl
        rw [app_lam hm, app_lam empty_mem_omega, natRec_empty (H := fun _ a => succ (dbl a)) (by prove_def)]
      · rintro r hr _ - rfl a ha h2 b - h3 _ - rfl
        rw [app_lam hr] at h2
        rw [app_lam ha] at h3
        rw [app_lam (succ_mem_omega hr), natRec_succ (H := fun _ a => succ (dbl a)) (by prove_def) hr, ← h2, h3]
      · rintro a - h2 _ - rfl
        rw [app_lam hn] at h2
        rw [h2, h m hm]
  rw [h1]
  have h2 : ∀ m, m ∈ (omega : V) → app (sc y (app z ∅)) m = app y (natRec (dbl m) (fun _ a => succ (dbl a)) (app z ∅)) := fun m hm =>
    app_sc hn hm (hq m hm _ hn).1 (hq m hm _ hn).2
  constructor
  · exact fun h => Rl_ext hx (sc_mem hy hn) fun k hk => by rw [h k hk, h2 k hk]
  · intro h m hm; rw [← h2 m hm, ← h]

omit hx hy hz in
/-- **The bounded form of truth of a real formula is truth** if all reals are in `v`. -/
theorem realV_iff {E : V} : ∀ {n : ℕ} (φ : RF n) {c : Fin n → V}, (∀ i, c i ∈ Rl V) → (φ.realV v omega E c ↔ φ.Real E c)
  | _, falsum, _, _ => Iff.rfl
  | _, mem _, _, _ => Iff.rfl
  | _, jn i j k, _, hc => jnV_iff hv (hc i) (hc j) (hc k)
  | _, sec i j k, _, hc => secV_iff hv (hc i) (hc j) (hc k)
  | _, val i j k, c, hc => by
    refine Iff.trans (forall_empty (P := fun o => ∀ a, a ∈ (omega : V) → a = app (c j) o → ∀ b, b ∈ (omega : V) → b = app (c k) o → b = app (c i) a)) ?_
    exact (forall_mem_eq (P := fun a => ∀ b, b ∈ (omega : V) → b = app (c k) ∅ → b = app (c i) a) (tg_mem (hc j))).trans ((forall_mem_eq (P := fun b => b = _) (tg_mem (hc k))).trans eq_comm)
  | _, suc i j, c, hc => by
    refine Iff.trans (forall_empty (P := fun o => ∀ a, a ∈ (omega : V) → a = app (c i) o → ∀ b, b ∈ (omega : V) → b = app (c j) o → b = succ a)) ?_
    exact (forall_mem_eq (P := fun a => ∀ b, b ∈ (omega : V) → b = app (c j) ∅ → b = succ a) (tg_mem (hc i))).trans (forall_mem_eq (P := fun b => b = _) (tg_mem (hc j)))
  | _, imp φ ψ, _, hc => imp_congr (realV_iff φ hc) (realV_iff ψ hc)
  | _, all φ, c, hc => by
    have h : ∀ y, y ∈ Rl V → ∀ i, (Fin.snoc c y : Fin _ → V) i ∈ Rl V := fun y hy => Fin.lastCases (by simpa using hy) fun i => by simpa using hc i
    exact ⟨fun h1 y hy => (realV_iff φ (h y hy)).1 (h1 y (hv y hy) (mem_Rl.1 hy)), fun h1 y _ hy => (realV_iff φ (h y (mem_Rl.2 hy))).2 (h1 y (mem_Rl.2 hy))⟩

end RealV

end RF

section D0

variable {n : ℕ} {f g h k l : ∀ A : ZModel.{u}, (Fin n → A) → A}

/-- Proves goals `D0 P` for predicates with quantifiers that are bounded by variables, by matching their form without unfolding of definitions. -/
macro "prove_d0r" : tactic => `(tactic| repeat' with_reducible first
  | refine D0.isEmpty ?_
  | refine D0.ball ?_ ?_
  | refine D0.bex ?_ ?_
  | refine D0.isFunc ?_ ?_ ?_
  | refine D0.isSucc ?_ ?_
  | refine D0.eqApp ?_ ?_ ?_
  | refine D0.and ?_ ?_
  | refine D0.imp ?_ ?_
  | refine D0.eq ?_ ?_
  | (show Vr _; with_unfolding_all exact ⟨_, fun _ _ => rfl⟩))

theorem D0.dblV (hf : Vr f) (hg : Vr g) : D0 fun A c => RF.DblV (f A c) (g A c) := by
  obtain ⟨i, hf⟩ := hf; obtain ⟨j, hg⟩ := hg
  simp only [hf, hg, RF.DblV]
  prove_d0r

theorem D0.jnV (hf : Vr f) (hg : Vr g) (hh : Vr h) (hk : Vr k) (hl : Vr l) : D0 fun A c => RF.JnV (f A c) (g A c) (h A c) (k A c) (l A c) := by
  obtain ⟨i₁, hf⟩ := hf; obtain ⟨i₂, hg⟩ := hg; obtain ⟨i₃, hh⟩ := hh; obtain ⟨i₄, hk⟩ := hk; obtain ⟨i₅, hl⟩ := hl
  simp only [hf, hg, hh, hk, hl, RF.JnV]
  refine .bex ⟨_, fun _ _ => rfl⟩ (.and (.dblV ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ?_)
  prove_d0r

theorem D0.secV (hf : Vr f) (hg : Vr g) (hh : Vr h) (hk : Vr k) (hl : Vr l) : D0 fun A c => RF.SecV (f A c) (g A c) (h A c) (k A c) (l A c) := by
  obtain ⟨i₁, hf⟩ := hf; obtain ⟨i₂, hg⟩ := hg; obtain ⟨i₃, hh⟩ := hh; obtain ⟨i₄, hk⟩ := hk; obtain ⟨i₅, hl⟩ := hl
  simp only [hf, hg, hh, hk, hl, RF.SecV]
  refine .bex ⟨_, fun _ _ => rfl⟩ (.and (.dblV ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ?_)
  prove_d0r

/-- The bounded form of truth of a real formula is given by one `Δ₀` formula in all models. -/
theorem D0.realV : ∀ {n : ℕ} (φ : RF n) {m : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin m → A) → A} {t : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A}, Vr f → Vr g → Vr h → (∀ i, Vr (t i)) →
    D0 fun A c => φ.realV (f A c) (g A c) (h A c) fun i => t i A c
  | _, .falsum, _, _, _, _, _, _, _, _, _ => ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩
  | _, .mem i, _, _, _, _, _, _, _, hh, ht => .mem (ht i) hh
  | _, .jn i j k, _, _, _, _, _, hf, hg, _, ht => .jnV hf hg (ht i) (ht j) (ht k)
  | _, .sec i j k, _, _, _, _, _, hf, hg, _, ht => .secV hf hg (ht i) (ht j) (ht k)
  | _, .val i j k, _, _, _, _, _, _, hg, _, ht => by
    obtain ⟨i₁, hg⟩ := hg; obtain ⟨i₂, h2⟩ := ht i; obtain ⟨i₃, h3⟩ := ht j; obtain ⟨i₄, h4⟩ := ht k
    simp only [hg, h2, h3, h4, RF.realV]
    prove_d0r
  | _, .suc i j, _, _, _, _, _, _, hg, _, ht => by
    obtain ⟨i₁, hg⟩ := hg; obtain ⟨i₂, h2⟩ := ht i; obtain ⟨i₃, h3⟩ := ht j
    simp only [hg, h2, h3, RF.realV]
    prove_d0r
  | _, .imp φ ψ, _, _, _, _, _, hf, hg, hh, ht => (D0.realV φ hf hg hh ht).imp (D0.realV ψ hf hg hh ht)
  | n, .all φ, m, f, g, h, t, hf, hg, hh, ht => by
    refine D0.ball (P := fun A c y => IsFunc y (g A c) (g A c) → φ.realV (f A c) (g A c) (h A c) (Fin.snoc (fun i => t i A c) y)) hf
      (.imp (.isFunc ⟨_, fun _ _ => rfl⟩ hg.init hg.init) ?_)
    refine (D0.realV φ (t := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A) (fun i A c => t i A (Fin.init c)) fun _ c => c (Fin.last m)) hf.init hg.init hh.init
      (Fin.lastCases (by simpa using ⟨_, fun _ _ => rfl⟩) fun i => by simpa using (ht i).init)).congr fun A c => iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

end D0

/-- The bounded form at a limit level of the hierarchy is truth. -/
theorem RF.realV_Vs {V : Type u} [L.Structure V] [IsZF V] {γ : V} (hγ : IsLim γ) (hω : (omega : V) ∈ γ) {E : V} {n : ℕ} (φ : RF n) {c : Fin n → V} (hc : ∀ i, c i ∈ Rl V) :
    φ.realV (Vs γ) omega E c ↔ φ.Real E c :=
  φ.realV_iff (fun _ hy => isTrans_mem_Vs hγ (mem_Rl.1 hy).1 (prod_mem_Vs hγ (ord_mem_Vs hγ hω) (ord_mem_Vs hγ hω))) hc

/-! ### Set theory over a relation on the reals -/

namespace RF

/-- The index of a variable. -/
def tix {n : ℕ} : L.Term (Empty ⊕ Fin n) → Fin n
  | .var (.inr i) => i
  | .var (.inl e) => e.elim
  | .func f _ => nomatch f

theorem tv_eq {V : Type u} [L.Structure V] {n : ℕ} : ∀ (t : L.Term (Empty ⊕ Fin n)) (c : Fin n → V), tv t c = c (tix t)
  | .var (.inr _), _ => rfl
  | .var (.inl e), _ => e.elim
  | .func f _, _ => nomatch f

/-- The pair of `x_i` and `x_j` is in `E`. -/
def eps {n : ℕ} (i j : Fin n) : RF n := imp (all (imp (jn (Fin.last n) i.castSucc j.castSucc) (imp (mem (Fin.last n)) falsum))) falsum

/-- The same `x` have the pair with `x_i` and the pair with `x_j` in `E`. -/
def eqv {n : ℕ} (i j : Fin n) : RF n :=
  all (imp (imp (imp (eps (Fin.last n) i.castSucc) (eps (Fin.last n) j.castSucc)) (imp (imp (eps (Fin.last n) j.castSucc) (eps (Fin.last n) i.castSucc)) falsum)) falsum)

/-- The translation of formulas of set theory: the relation `jn x y ∈ E` in place of `x ∈ y`, and having the same elements for this relation in place of equality. -/
def tr : ∀ {n : ℕ}, L.BoundedFormula Empty n → RF n
  | _, .falsum => falsum
  | _, .equal s t => eqv (tix s) (tix t)
  | _, .rel .mem ts => eps (tix (ts 0)) (tix (ts 1))
  | _, .imp φ ψ => imp (tr φ) (tr ψ)
  | _, .all φ => all (tr φ)

section Real

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {E : V}

theorem real_eps {c : Fin n → V} (hc : ∀ i, c i ∈ Rl V) {i j : Fin n} : (eps i j).Real E c ↔ SetModel.jn (c i) (c j) ∈ E := by
  have h : (eps i j).Real E c ↔ ∃ y, y ∈ Rl V ∧ (evn y = c i ∧ odd y = c j) ∧ y ∈ E := by
    simp only [eps, Real, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · intro h; by_contra h1; exact h fun y hy h2 h3 => h1 ⟨y, hy, h2, h3⟩
    · rintro ⟨y, hy, h2, h3⟩ h; exact h y hy h2 h3
  rw [h]
  constructor
  · rintro ⟨y, hy, ⟨h1, h2⟩, h3⟩; rwa [← h1, ← h2, jn_evn_odd hy]
  · exact fun h => ⟨_, jn_mem (hc i) (hc j), ⟨evn_jn (hc i) (hc j), odd_jn (hc i) (hc j)⟩, h⟩

theorem real_eqv {c : Fin n → V} (hc : ∀ i, c i ∈ Rl V) {i j : Fin n} : (eqv i j).Real E c ↔ ∀ y, y ∈ Rl V → (SetModel.jn y (c i) ∈ E ↔ SetModel.jn y (c j) ∈ E) := by
  refine forall_congr' fun y => imp_congr_right fun hy => ?_
  have h : ∀ i, (Fin.snoc c y : Fin (n + 1) → V) i ∈ Rl V := Fin.lastCases (by simpa using hy) fun i => by simpa using hc i
  have h1 : ∀ i : Fin n, (eps (Fin.last n) i.castSucc).Real E (Fin.snoc c y) ↔ SetModel.jn y (c i) ∈ E := fun i => (real_eps h).trans (by simp)
  simp only [Real, h1]
  tauto

/-- **Truth of a translated formula is truth in a transitive set** that is an image of the reals under a map that carries the relation `jn x y ∈ E` to membership. -/
theorem real_tr {N : V} (hN : IsTrans N) {g : V → V} (hg : ∀ x, x ∈ Rl V → g x ∈ N) (hg' : ∀ y, y ∈ N → ∃ x, x ∈ Rl V ∧ g x = y)
    (hE : ∀ x y, x ∈ Rl V → y ∈ Rl V → (SetModel.jn x y ∈ E ↔ g x ∈ g y)) : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) {c : Fin n → V}, (∀ i, c i ∈ Rl V) →
    ((tr φ).Real E c ↔ RIn N φ fun i => g (c i))
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal s t, c, hc => by
    refine (real_eqv hc).trans (Iff.trans ?_ (show _ ↔ tv s (fun i => g (c i)) = tv t fun i => g (c i) by rw [tv_eq, tv_eq]))
    constructor
    · intro h
      refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
      · obtain ⟨x, hx, rfl⟩ := hg' z (hN _ (hg _ (hc _)) z hz)
        exact (hE x _ hx (hc _)).1 ((h x hx).1 ((hE x _ hx (hc _)).2 hz))
      · obtain ⟨x, hx, rfl⟩ := hg' z (hN _ (hg _ (hc _)) z hz)
        exact (hE x _ hx (hc _)).1 ((h x hx).2 ((hE x _ hx (hc _)).2 hz))
    · intro h y hy
      rw [hE y _ hy (hc _), hE y _ hy (hc _), h]
  | _, .rel .mem ts, c, hc => by
    refine (real_eps hc).trans ((hE _ _ (hc _) (hc _)).trans ?_)
    change _ ↔ tv (ts 0) (fun i => g (c i)) ∈ tv (ts 1) fun i => g (c i)
    rw [tv_eq, tv_eq]
  | _, .imp φ ψ, _, hc => imp_congr (real_tr hN hg hg' hE φ hc) (real_tr hN hg hg' hE ψ hc)
  | _, .all φ, c, hc => by
    have h : ∀ y, y ∈ Rl V → ((tr φ).Real E (Fin.snoc c y) ↔ RIn N φ (Fin.snoc (fun i => g (c i)) (g y))) := fun y hy =>
      (real_tr hN hg hg' hE φ (Fin.lastCases (by simpa using hy) fun i => by simpa using hc i)).trans (iff_of_eq (congrArg _ (funext fun i =>
        Fin.lastCases (by simp) (fun i => by simp) i)))
    constructor
    · intro h1 z hz
      obtain ⟨x, hx, rfl⟩ := hg' z hz
      exact (h x hx).1 (h1 x hx)
    · exact fun h1 y hy => (h y hy).2 (h1 _ (hg y hy))

end Real

end RF

end SetModel
