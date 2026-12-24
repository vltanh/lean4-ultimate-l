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
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Sections

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The sections of a real -/

/-- The `n`-th section of the real `z`: the even half of the real that remains after `n` times the odd half is taken. -/
noncomputable def sc (z n : V) : V := evn (natRec z (fun _ r => odd r) n)

@[defn] protected theorem DT.sc {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => sc (f c) (g c) := by unfold SetModel.sc; prove_def

theorem iterOdd_empty (z : V) : natRec z (fun _ r => odd r) ∅ = z := natRec_empty (by prove_def)

theorem iterOdd_succ (z : V) {n : V} (hn : n ∈ (omega : V)) : natRec z (fun _ r => odd r) (succ n) = odd (natRec z (fun _ r => odd r) n) :=
  natRec_succ (H := fun _ r => odd r) (by prove_def) hn

theorem iterOdd_mem {z n : V} (hz : z ∈ Rl V) (hn : n ∈ (omega : V)) : natRec z (fun _ r => odd r) n ∈ Rl V :=
  omega_induction (P := fun n => natRec z (fun _ r => odd r) n ∈ Rl V) (by prove_def) (by rwa [iterOdd_empty])
    (fun n hn ih => by rw [iterOdd_succ z hn]; exact odd_mem ih) hn

theorem sc_mem {z n : V} (hz : z ∈ Rl V) (hn : n ∈ (omega : V)) : sc z n ∈ Rl V := evn_mem (iterOdd_mem hz hn)

theorem sc_empty (z : V) : sc z ∅ = evn z := by rw [sc, iterOdd_empty]

theorem sc_succ {z n : V} (hn : n ∈ (omega : V)) : sc z (succ n) = sc (odd z) n := by
  have h : natRec z (fun _ r => odd r) (succ n) = natRec (odd z) (fun _ r => odd r) n :=
    omega_induction (P := fun n => natRec z (fun _ r => odd r) (succ n) = natRec (odd z) (fun _ r => odd r) n) (by prove_def)
      (by rw [iterOdd_succ z empty_mem_omega, iterOdd_empty, iterOdd_empty])
      (fun n hn ih => by rw [iterOdd_succ z (succ_mem_omega hn), ih, iterOdd_succ _ hn]) hn
  rw [sc, h, sc]

/-- The digit `k` of the `n`-th section of `z` is the digit `j` of `z` with `j + 1 = 2^n (2k + 1)`. -/
theorem app_sc {n k : V} (hn : n ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    ∀ {z j : V}, j ∈ (omega : V) → succ j = pr n k → app (sc z n) k = app z j := by
  refine fun {z j} hj h => omega_induction (P := fun n => ∀ z j, j ∈ (omega : V) → succ j = pr n k → app (sc z n) k = app z j) (by prove_def)
    (fun z j _ h => ?_) (fun n hn ih z j hj h => ?_) hn z j hj h
  · rw [pr_empty] at h
    rw [sc_empty, app_evn hk, succ_inj h]
  · rw [pr_succ k hn] at h
    obtain ⟨i, hi, h1⟩ := (omega_cases (pr_mem hn hk)).resolve_left (pr_ne hn hk)
    rw [h1, dbl_succ hi] at h
    rw [sc_succ hn, ih _ i hi h1.symm, app_odd hi, succ_inj h]

/-- **Every sequence of reals is the sequence of the sections of one real.** -/
theorem exists_sc {F : V} (hF : IsFunc F omega (Rl V)) : ∃ z, z ∈ Rl V ∧ ∀ n, n ∈ (omega : V) → sc z n = app F n := by
  obtain ⟨z, hz, h⟩ := exists_fn_of_unique (R := fun j y => ∃ n, n ∈ (omega : V) ∧ ∃ k, k ∈ (omega : V) ∧ succ j = pr n k ∧ y = app (app F n) k) (omega : V)
    (fun j hj => by
      obtain ⟨n, k, hn, hk, h⟩ := exists_pr (succ_mem_omega hj) (succ_ne_empty j)
      exact ⟨_, n, hn, k, hk, h, rfl⟩)
    (fun j _ y y' => by
      rintro ⟨n, hn, k, hk, h, rfl⟩ ⟨n', hn', k', hk', h', rfl⟩
      obtain ⟨rfl, rfl⟩ := pr_inj hn hk hn' hk' (h.symm.trans h')
      rfl) (by prove_def)
  have hzR : z ∈ Rl V := mem_Rl.2 (hz.isFunc fun j hj => by
    obtain ⟨n, hn, k, hk, -, h1⟩ := h j hj
    rw [h1]; exact (mem_Rl.1 (hF.app_mem hn)).app_mem hk)
  refine ⟨z, hzR, fun n hn => Rl_ext (sc_mem hzR hn) (hF.app_mem hn) fun k hk => ?_⟩
  obtain ⟨j, hj, h1⟩ := (omega_cases (pr_mem hn hk)).resolve_left (pr_ne hn hk)
  obtain ⟨n', hn', k', hk', h2, h3⟩ := h j hj
  obtain ⟨rfl, rfl⟩ := pr_inj hn hk hn' hk' (h1.trans h2)
  rw [app_sc hn hk hj h1.symm, h3]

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

end SetModel
