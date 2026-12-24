module

public import UltimateL.Basic.SetTheory.Collapse
public import UltimateL.Basic.SetTheory.Reflection
public import UltimateL.Basic.SetTheory.Submodel

/-!
# The satisfaction relation of a set

Formulas are coded by sets: `⟨0, ⟨i, j⟩⟩` for `vᵢ = vⱼ`, `⟨1, ⟨i, j⟩⟩` for `vᵢ ∈ vⱼ`, `⟨2, ⟨a, b⟩⟩` for `a → b`, and
`⟨3, a⟩` for `∀ vₙ a`, where `n` is the length of the assignment; a set of another form codes a false formula.
`Sat M c` is the set of the finite sequences of elements of `M` that satisfy the formula coded by `c` in `(M, ∈)`.

* `sq_mem_Sat`: for the code of a formula of the language of set theory, this is truth in `(M, ∈)`.
* `EndEmb.map_Sat`: satisfaction is absolute between transitive models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Finite sequences -/

/-- The set of the finite sequences of elements of `M`. -/
noncomputable def FinSeq (M : V) : V := sep (fins (prod omega M)) fun s => ∃ n, n ∈ (omega : V) ∧ IsFunc s n M

@[defn] protected theorem DT.FinSeq {f : (Fin n → V) → V} (hf : DT f) : DT fun c => FinSeq (f c) := by
  unfold SetModel.FinSeq; prove_def

theorem mem_FinSeq {M s : V} : s ∈ FinSeq M ↔ ∃ n, n ∈ (omega : V) ∧ IsFunc s n M := by
  rw [FinSeq, mem_sep]
  refine and_iff_right_of_imp fun ⟨n, hn, hs⟩ => ?_
  have h1 : IsFunc (lam n fun i => opair i (app s i)) n (prod omega M) := (isFn_lam n).isFunc fun i hi => by
    rw [app_lam hi]; exact mem_prod.2 ⟨i, app s i, isOrd_omega.1 n hn i hi, hs.app_mem hi, rfl⟩
  have h2 := ran_mem_fins hn h1
  rwa [show ran (lam n fun i => opair i (app s i)) = s from ext fun p => by
    rw [hs.isFn.mem_iff, mem_ran]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj, h⟩ := (mem_lam).1 hi
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h
      exact ⟨i, hj, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, (mem_lam).2 ⟨i, hi, rfl⟩⟩] at h2

/-- The sequence `s` followed by `x`. -/
noncomputable def snoc (s x : V) : V := s ∪ upair (opair (dom s) x) (opair (dom s) x)

@[defn] protected theorem DT.snoc {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => snoc (f c) (g c) := by
  unfold SetModel.snoc; prove_def

section Snoc

variable {s k M x : V} (hs : IsFunc s k M) (hx : x ∈ M)

include hs

theorem opair_mem_snoc {i y : V} : opair i y ∈ snoc s x ↔ opair i y ∈ s ∨ i = k ∧ y = x := by
  rw [snoc, hs.dom_eq, mem_union, mem_upair, or_self, opair_inj]

include hx

theorem isFunc_snoc : IsFunc (snoc s x) (succ k) M := by
  have hk : k ∉ k := mem_irrefl k
  refine ⟨fun p hp => ?_, fun i hi => ?_⟩
  · rw [snoc, hs.dom_eq, mem_union, mem_upair, or_self] at hp
    rcases hp with hp | rfl
    · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hs.1 p hp)
      exact mem_prod.2 ⟨a, b, mem_succ.2 (.inl ha), hb, rfl⟩
    · exact mem_prod.2 ⟨k, x, mem_succ.2 (.inr rfl), hx, rfl⟩
  · rcases mem_succ.1 hi with hi | rfl
    · refine ⟨app s i, (opair_mem_snoc hs).2 (.inl (hs.opair_app_mem hi)), fun b hb => ?_⟩
      rcases (opair_mem_snoc hs).1 hb with h | ⟨rfl, -⟩
      · exact (hs.opair_mem_iff hi).1 h
      · exact (hk hi).elim
    · refine ⟨x, (opair_mem_snoc hs).2 (.inr ⟨rfl, rfl⟩), fun b hb => ?_⟩
      rcases (opair_mem_snoc hs).1 hb with h | ⟨-, h⟩
      · exact (hk (opair_mem_prod.1 (hs.1 _ h)).1).elim
      · exact h

theorem app_snoc_of_mem {i : V} (hi : i ∈ k) : app (snoc s x) i = app s i :=
  (((isFunc_snoc hs hx).opair_mem_iff (mem_succ.2 (.inl hi))).1
    ((opair_mem_snoc hs).2 (.inl (hs.opair_app_mem hi)))).symm

theorem app_snoc_last : app (snoc s x) k = x :=
  (((isFunc_snoc hs hx).opair_mem_iff (mem_succ.2 (.inr rfl))).1 ((opair_mem_snoc hs).2 (.inr ⟨rfl, rfl⟩))).symm

end Snoc

theorem snoc_mem_FinSeq {M s x : V} (hs : s ∈ FinSeq M) (hx : x ∈ M) : snoc s x ∈ FinSeq M := by
  obtain ⟨k, hk, h⟩ := mem_FinSeq.1 hs
  exact mem_FinSeq.2 ⟨succ k, succ_mem_omega hk, isFunc_snoc h hx⟩

theorem empty_mem_FinSeq (M : V) : ∅ ∈ FinSeq M :=
  mem_FinSeq.2 ⟨∅, empty_mem_omega, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩

/-- Finitely many choices: a definable relation with a value at each element of the natural number `N` contains a function on `N`. -/
theorem exists_fn_of_mem_omega {R : V → V → Prop} {N : V} (hN : N ∈ (omega : V)) (h : ∀ j, j ∈ N → ∃ y, R j y)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) : ∃ f, IsFn f N ∧ ∀ j, j ∈ N → R j (app f j) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) := fun hf hg => DP.comp₂ hR hf hg
  revert h
  refine omega_induction (P := fun N => (∀ j, j ∈ N → ∃ y, R j y) → ∃ f, IsFn f N ∧ ∀ j, j ∈ N → R j (app f j)) (by prove_def)
    (fun _ => ⟨lam ∅ fun z => z, isFn_lam _, fun j hj => (notMem_empty j hj).elim⟩) (fun k _ ih h => ?_) hN
  obtain ⟨f, hf, h1⟩ := ih fun j hj => h j (mem_succ.2 (.inl hj))
  obtain ⟨y, hy⟩ := h k (mem_succ.2 (.inr rfl))
  have hf' : IsFunc f k (ran f ∪ upair y y) := hf.isFunc fun j hj => mem_union.2 (.inl (IsFunc.app_mem hf hj))
  have hyM : y ∈ ran f ∪ upair y y := mem_union.2 (.inr (by simp))
  refine ⟨snoc f y, (isFunc_snoc hf' hyM).isFn, fun j hj => ?_⟩
  rcases mem_succ.1 hj with hj | rfl
  · rw [app_snoc_of_mem hf' hyM hj]; exact h1 j hj
  · rw [app_snoc_last hf' hyM]; exact hy

/-! ### Satisfaction -/

/-- `s` satisfies the formula coded by `c` in `(M, ∈)`; `g` gives the assignments that satisfy the parts of the formula. -/
def SatStep (M c g s : V) : Prop :=
  (∃ i j, c = opair ∅ (opair i j) ∧ app s i = app s j) ∨
  (∃ i j, c = opair (succ ∅) (opair i j) ∧ app s i ∈ app s j) ∨
  (∃ a b, c = opair (succ (succ ∅)) (opair a b) ∧ (s ∈ app g a → s ∈ app g b)) ∨
  ∃ a, c = opair (succ (succ (succ ∅))) a ∧ ∀ x, x ∈ M → snoc s x ∈ app g a

@[defn] protected theorem DP.satStep {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => SatStep (f c) (g c) (h c) (k c) := by unfold SatStep; prove_def

/-- The set of the finite sequences of elements of `M` that satisfy the formula coded by `c` in `(M, ∈)`. -/
noncomputable def Sat (M c : V) : V := recT (fun c g => sep (FinSeq M) (SatStep M c g)) c

@[defn] protected theorem DT.Sat {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => Sat (f c) (g c) := by
  unfold SetModel.Sat; prove_def

theorem Sat_subset (M c : V) : Sat M c ⊆ FinSeq M := fun s hs => by
  rw [Sat, recT_eq, mem_sep] at hs; exact hs.1

theorem mem_tc_opair {t a : V} : a ∈ tc (opair t a) :=
  isTrans_tc _ (upair t a) (subset_tc _ _ (by simp [opair])) _ (by simp)

theorem mem_tc_opair_left {t a b : V} : a ∈ tc (opair t (opair a b)) :=
  isTrans_tc _ _ (isTrans_tc _ _ mem_tc_opair (upair a a) (by simp [opair])) _ (by simp)

theorem mem_tc_opair_right {t a b : V} : b ∈ tc (opair t (opair a b)) :=
  isTrans_tc _ _ (isTrans_tc _ _ mem_tc_opair (upair a b) (by simp [opair])) _ (by simp)

section Clauses

variable {M s : V} (hs : s ∈ FinSeq M)

include hs

theorem mem_Sat_eq {i j : V} : s ∈ Sat M (opair ∅ (opair i j)) ↔ app s i = app s j := by
  rw [Sat, recT_eq, mem_sep, and_iff_right hs, SatStep]
  simp only [opair_inj]
  constructor
  · rintro (⟨a, b, ⟨-, rfl, rfl⟩, h⟩ | ⟨a, b, ⟨h, -⟩, -⟩ | ⟨a, b, ⟨h, -⟩, -⟩ | ⟨a, ⟨h, -⟩, -⟩)
    · exact h
    all_goals exact (succ_ne_empty _ h.symm).elim
  · exact fun h => .inl ⟨i, j, ⟨trivial, rfl, rfl⟩, h⟩

theorem mem_Sat_mem {i j : V} : s ∈ Sat M (opair (succ ∅) (opair i j)) ↔ app s i ∈ app s j := by
  rw [Sat, recT_eq, mem_sep, and_iff_right hs, SatStep]
  simp only [opair_inj]
  constructor
  · rintro (⟨a, b, ⟨h, -⟩, -⟩ | ⟨a, b, ⟨-, rfl, rfl⟩, h⟩ | ⟨a, b, ⟨h, -⟩, -⟩ | ⟨a, ⟨h, -⟩, -⟩)
    · exact (succ_ne_empty _ h).elim
    · exact h
    all_goals exact (succ_ne_empty _ (succ_inj h).symm).elim
  · exact fun h => .inr (.inl ⟨i, j, ⟨trivial, rfl, rfl⟩, h⟩)

theorem mem_Sat_imp {a b : V} : s ∈ Sat M (opair (succ (succ ∅)) (opair a b)) ↔ (s ∈ Sat M a → s ∈ Sat M b) := by
  rw [Sat, recT_eq, mem_sep, and_iff_right hs, SatStep]
  have h1 := app_lam (F := Sat M) (mem_tc_opair_left (t := succ (succ ∅)) (a := a) (b := b))
  have h2 := app_lam (F := Sat M) (mem_tc_opair_right (t := succ (succ ∅)) (a := a) (b := b))
  change _ ∨ _ ∨ (∃ a' b', _ ∧ (s ∈ app (lam (tc _) (Sat M)) a' → s ∈ app (lam (tc _) (Sat M)) b')) ∨ _ ↔ _
  constructor
  · rintro (⟨a', b', h, -⟩ | ⟨a', b', h, -⟩ | ⟨a', b', h, h'⟩ | ⟨a', h, -⟩)
    · exact (succ_ne_empty _ (opair_inj.1 h).1).elim
    · exact (succ_ne_empty _ (succ_inj (opair_inj.1 h).1)).elim
    · obtain ⟨rfl, rfl⟩ := opair_inj.1 (opair_inj.1 h).2
      rwa [h1, h2] at h'
    · exact (succ_ne_empty _ (succ_inj (succ_inj (opair_inj.1 h).1)).symm).elim
  · exact fun h => .inr (.inr (.inl ⟨a, b, rfl, by rwa [h1, h2]⟩))

theorem mem_Sat_all {a : V} : s ∈ Sat M (opair (succ (succ (succ ∅))) a) ↔ ∀ x, x ∈ M → snoc s x ∈ Sat M a := by
  rw [Sat, recT_eq, mem_sep, and_iff_right hs, SatStep]
  have h1 := app_lam (F := Sat M) (mem_tc_opair (t := succ (succ (succ ∅))) (a := a))
  change _ ∨ _ ∨ _ ∨ (∃ a', _ ∧ ∀ x, x ∈ M → snoc s x ∈ app (lam (tc _) (Sat M)) a') ↔ _
  constructor
  · rintro (⟨a', b', h, -⟩ | ⟨a', b', h, -⟩ | ⟨a', b', h, -⟩ | ⟨a', h, h'⟩)
    · exact (succ_ne_empty _ (opair_inj.1 h).1).elim
    · exact (succ_ne_empty _ (succ_inj (opair_inj.1 h).1)).elim
    · exact (succ_ne_empty _ (succ_inj (succ_inj (opair_inj.1 h).1))).elim
    · obtain ⟨-, rfl⟩ := opair_inj.1 h
      rwa [h1] at h'
  · exact fun h => .inr (.inr (.inr ⟨a, rfl, by rwa [h1]⟩))

theorem not_mem_Sat_empty : s ∉ Sat M ∅ := by
  have h0 : ∀ a b : V, (∅ : V) ≠ opair a b := fun a b h => notMem_empty (upair a a) (h ▸ by simp [opair])
  rw [Sat, recT_eq, mem_sep, and_iff_right hs, SatStep]
  rintro (⟨a, b, h, -⟩ | ⟨a, b, h, -⟩ | ⟨a, b, h, -⟩ | ⟨a, h, -⟩) <;> exact h0 _ _ h

end Clauses

/-! ### Formulas of the language of set theory -/

/-- The natural number `k` as an element of `V`. -/
noncomputable def num : ℕ → V
  | 0 => ∅
  | k + 1 => succ (num k)

theorem num_mem_omega : ∀ k : ℕ, (num k : V) ∈ (omega : V)
  | 0 => empty_mem_omega
  | k + 1 => succ_mem_omega (num_mem_omega k)

theorem num_mem_num : ∀ {i k : ℕ}, i < k → (num i : V) ∈ (num k : V)
  | _, _ + 1, h => mem_succ.2 ((Nat.lt_succ_iff_lt_or_eq.1 h).imp num_mem_num fun h => congrArg num h)

/-- The finite sequence with the values `c 0, …, c (n - 1)`. -/
noncomputable def sq : ∀ {n : ℕ}, (Fin n → V) → V
  | 0, _ => ∅
  | n + 1, c => snoc (sq fun i : Fin n => c i.castSucc) (c (Fin.last n))

theorem isFunc_sq {M : V} : ∀ {n : ℕ} {c : Fin n → V}, (∀ i, c i ∈ M) → IsFunc (sq c) (num n) M
  | 0, _, _ => ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
  | _ + 1, _, h => isFunc_snoc (isFunc_sq fun i => h i.castSucc) (h _)

theorem sq_mem_FinSeq {M : V} {n : ℕ} {c : Fin n → V} (h : ∀ i, c i ∈ M) : sq c ∈ FinSeq M :=
  mem_FinSeq.2 ⟨num n, num_mem_omega n, isFunc_sq h⟩

theorem app_sq {M : V} : ∀ {n : ℕ} {c : Fin n → V}, (∀ i, c i ∈ M) → ∀ i : Fin n, app (sq c) (num i) = c i
  | n + 1, c, h, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact app_snoc_last (isFunc_sq fun i => h i.castSucc) (h _)
    · exact (app_snoc_of_mem (isFunc_sq fun i => h i.castSucc) (h _) (num_mem_num i.2)).trans
        (app_sq (fun i => h i.castSucc) i)

/-- The index of the variable `t`. -/
noncomputable def codeT {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : V := tv t fun i => num i

/-- The code of an atomic formula, from the indices of its variables. -/
noncomputable def codeR : ∀ {l : ℕ}, Rel l → (Fin l → V) → V
  | _, .mem, w => opair (succ ∅) (opair (w 0) (w 1))

/-- The code of a formula. -/
noncomputable def code : ∀ {n : ℕ}, L.BoundedFormula Empty n → V
  | _, .falsum => ∅
  | _, .equal s t => opair ∅ (opair (codeT s) (codeT t))
  | _, .rel r ts => codeR r fun i => codeT (ts i)
  | _, .imp φ ψ => opair (succ (succ ∅)) (opair (code φ) (code ψ))
  | _, .all φ => opair (succ (succ (succ ∅))) (code φ)

theorem app_sq_codeT {M : V} {n : ℕ} {c : Fin n → V} (h : ∀ i, c i ∈ M) (t : L.Term (Empty ⊕ Fin n)) :
    app (sq c) (codeT t) = tv t c := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact app_sq h i
  | func f _ => exact f.elim

/-- For the code of a formula of the language of set theory, satisfaction is truth in `(M, ∈)`. -/
theorem sq_mem_Sat {M : V} {n : ℕ} (φ : L.BoundedFormula Empty n) : ∀ {c : Fin n → V}, (∀ i, c i ∈ M) →
    (sq c ∈ Sat M (code φ) ↔ RIn M φ c) := by
  induction φ with
  | falsum => exact fun h => iff_of_false (not_mem_Sat_empty (sq_mem_FinSeq h)) id
  | equal s t =>
    intro c h
    rw [code, mem_Sat_eq (sq_mem_FinSeq h), app_sq_codeT h, app_sq_codeT h]; rfl
  | rel r ts =>
    intro c h
    cases r
    change sq c ∈ Sat M (opair (succ ∅) (opair (codeT (ts 0)) (codeT (ts 1)))) ↔ _
    rw [mem_Sat_mem (sq_mem_FinSeq h), app_sq_codeT h, app_sq_codeT h]; rfl
  | imp φ ψ ih₁ ih₂ =>
    intro c h
    rw [code, mem_Sat_imp (sq_mem_FinSeq h), ih₁ h, ih₂ h]; rfl
  | all φ ih =>
    intro c h
    rw [code, mem_Sat_all (sq_mem_FinSeq h)]
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    rw [← ih fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hx
      · simpa using h i]
    simp [sq]

/-- The code of a formula is hereditarily finite. -/
theorem code_mem_Vs {n : ℕ} (φ : L.BoundedFormula Empty n) : code φ ∈ Vs (omega : V) := by
  have h0 : ∀ k : ℕ, (num k : V) ∈ Vs omega := fun k => ord_mem_Vs isLim_omega (num_mem_omega k)
  have hp : ∀ {x y : V}, x ∈ Vs omega → y ∈ Vs omega → opair x y ∈ Vs omega := opair_mem_Vs isLim_omega
  have ht : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)), codeT t ∈ Vs (omega : V) := fun t => by
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact h0 i
    | func f _ => exact f.elim
  induction φ with
  | falsum => exact h0 0
  | equal s t => exact hp (h0 0) (hp (ht s) (ht t))
  | rel r ts => cases r; exact hp (h0 1) (hp (ht _) (ht _))
  | imp φ ψ ih₁ ih₂ => exact hp (h0 2) (hp ih₁ ih₂)
  | all φ ih => exact hp (h0 3) ih

/-! ### Finite sets -/

theorem fins_of_subset {X s t : V} (hs : s ∈ fins X) (h : t ⊆ s) : t ∈ fins X := by
  refine (fins_induction (P := fun s => ∀ t, t ⊆ s → t ∈ fins X) (fun t ht => ?_) (fun s x _ hx ih t ht => ?_) hs) t h
  · rw [show t = ∅ from ext fun z => iff_of_false (fun h => notMem_empty _ (ht z h)) (notMem_empty z)]
    exact empty_mem_fins X
  · have h1 : t \ upair x x ∈ fins X := ih _ fun z hz => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
      exact (mem_union.1 (ht z h1)).resolve_right h2
    by_cases hxt : x ∈ t
    · rw [show t = t \ upair x x ∪ upair x x from ext fun z => by
        simp only [mem_union, mem_sdiff, mem_upair, or_self]
        constructor
        · intro hz; by_cases h : z = x <;> simp [h, hz]
        · rintro (h | rfl)
          · exact h.1
          · exact hxt]
      exact insert_mem_fins h1 hx
    · rwa [show t \ upair x x = t from ext fun z => by
        simp only [mem_sdiff, mem_upair, or_self, and_iff_left_iff_imp]
        rintro hz rfl; exact hxt hz] at h1

theorem power_eq_fins {X s : V} (hs : s ∈ fins X) : power s = fins s := ext fun t => by
  rw [mem_power]
  exact ⟨fun h => mem_fins_of_subset (fins_of_subset hs h) h, fins_subset⟩

theorem repl_mem_fins {X Y s : V} {F : V → V} (hs : s ∈ fins X) (hF : ∀ x, x ∈ s → F x ∈ Y)
    (hF' : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : repl s F ∈ fins Y := by
  have hF1 : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF'.subst (t := fun _ => _) fun _ => hf
  refine (fins_induction (P := fun s => (∀ x, x ∈ s → F x ∈ Y) → repl s F ∈ fins Y) (fun _ => ?_)
    (fun s x _ _ ih h => ?_) hs) hF
  · rw [show repl ∅ F = ∅ from ext fun z => by rw [mem_repl hF']; simp]; exact empty_mem_fins Y
  · rw [show repl (s ∪ upair x x) F = repl s F ∪ upair (F x) (F x) from ext fun z => by
      rw [mem_union, mem_repl hF', mem_repl hF', mem_upair, or_self]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases mem_union.1 hy with hy | hy
        · exact .inl ⟨y, hy, rfl⟩
        · rw [mem_upair, or_self] at hy; exact .inr (hy ▸ rfl)
      · rintro (⟨y, hy, rfl⟩ | rfl)
        · exact ⟨y, mem_union.2 (.inl hy), rfl⟩
        · exact ⟨x, by simp, rfl⟩]
    exact insert_mem_fins (ih fun y hy => h y (mem_union.2 (.inl hy))) (h x (by simp))

theorem power_mem_fins {X s : V} (hs : s ∈ fins X) : power s ∈ fins (power X) := by
  refine fins_induction (P := fun s => power s ∈ fins (power X)) ?_ (fun s x hs' hx ih => ?_) hs
  · rw [show power (∅ : V) = upair ∅ ∅ from ext fun z => by
      rw [mem_power, mem_upair, or_self]
      exact ⟨fun h => ext fun w => iff_of_false (fun hw => notMem_empty _ (h w hw)) (notMem_empty w),
        fun h w hw => h ▸ hw⟩]
    exact singleton_mem_fins (mem_power.2 fun z hz => (notMem_empty z hz).elim)
  · rw [show power (s ∪ upair x x) = power s ∪ repl (power s) (fun t => t ∪ upair x x) from ext fun t => by
      rw [mem_union, mem_power, mem_power, mem_repl]
      constructor
      · intro h
        by_cases hxt : x ∈ t
        · refine .inr ⟨t \ upair x x, mem_power.2 fun z hz => ?_, ext fun z => ?_⟩
          · obtain ⟨h1, h2⟩ := mem_sdiff.1 hz
            exact (mem_union.1 (h z h1)).resolve_right h2
          · simp only [mem_union, mem_sdiff, mem_upair, or_self]
            constructor
            · intro hz; by_cases h : z = x <;> simp [h, hz]
            · rintro (h | rfl)
              · exact h.1
              · exact hxt
        · refine .inl fun z hz => (mem_union.1 (h z hz)).resolve_right fun h' => ?_
          rw [mem_upair, or_self] at h'; exact hxt (h' ▸ hz)
      · rintro (h | ⟨u, hu, rfl⟩) z hz
        · exact mem_union.2 (.inl (h z hz))
        · exact mem_union.2 ((mem_union.1 hz).imp_left (mem_power.1 hu z))]
    refine union_mem_fins ih (repl_mem_fins ih fun t ht => mem_power.2 fun z hz => ?_)
    rcases mem_union.1 hz with h | h
    · exact fins_subset hs' z (mem_power.1 ht z h)
    · rw [mem_upair, or_self] at h; exact h ▸ hx

theorem Vs_mem_fins {k : V} (hk : k ∈ (omega : V)) : Vs k ∈ fins (Vs (omega : V)) := by
  refine omega_induction (P := fun k => Vs k ∈ fins (Vs (omega : V))) (by prove_def) ?_ (fun k hk ih => ?_) hk
  · rw [show Vs (∅ : V) = ∅ from ext fun z => by rw [mem_Vs']; simp]; exact empty_mem_fins _
  · have hO := isOrd_of_mem_omega hk
    rw [Vs_succ hO]
    refine mem_fins_of_subset (power_mem_fins ih) ?_
    rw [← Vs_succ hO]
    exact Vs_mono hO.succ isOrd_omega (isOrd_omega.1 _ (succ_mem_omega hk))

end Defs

/-! ### Absoluteness -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

@[simp] theorem map_FinSeq (M : W) : e (FinSeq M) = FinSeq (e M) := by
  rw [FinSeq, FinSeq, e.map_sep (P' := fun s => ∃ n, n ∈ (omega : U) ∧ IsFunc s n (e M)) fun s _ => ?_]
  · simp
  · rw [← e.map_omega, e.exists_mem]; simp

@[simp] theorem map_snoc (s x : W) : e (snoc s x) = snoc (e s) (e x) := by simp [snoc]

theorem eq_opair {x : W} {t : W} {a : U} (h : e x = opair (e t) a) : ∃ b, x = opair t b ∧ a = e b := by
  obtain ⟨y, z, rfl, h1, rfl⟩ := e.opair_eq h
  exact ⟨z, by rw [e.eq_iff.1 h1], rfl⟩

theorem satStep_iff {M c g s : W} : SatStep (e M) (e c) (e g) (e s) ↔ SatStep M c g s := by
  have h0 : ∀ {t c : W} {a b : U}, e c = opair (e t) (opair a b) → ∃ a' b', c = opair t (opair a' b') ∧ a = e a' ∧ b = e b' :=
    fun h => by
      obtain ⟨x, rfl, h1⟩ := e.eq_opair h
      obtain ⟨y, z, rfl, h2, h3⟩ := e.opair_eq h1.symm
      exact ⟨y, z, rfl, h2, h3⟩
  unfold SatStep
  rw [show (succ (succ (succ ∅)) : U) = e (succ (succ (succ ∅))) by simp,
    show (succ (succ ∅) : U) = e (succ (succ ∅)) by simp, show (succ ∅ : U) = e (succ ∅) by simp,
    show (∅ : U) = e ∅ by simp]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · constructor
    · rintro ⟨i, j, h, h'⟩
      obtain ⟨i, j, rfl, rfl, rfl⟩ := h0 h
      exact ⟨i, j, rfl, by simpa [← map_app] using h'⟩
    · rintro ⟨i, j, rfl, h'⟩
      exact ⟨e i, e j, by simp, by rw [← map_app, h', map_app]⟩
  · constructor
    · rintro ⟨i, j, h, h'⟩
      obtain ⟨i, j, rfl, rfl, rfl⟩ := h0 h
      exact ⟨i, j, rfl, by simpa [← map_app] using h'⟩
    · rintro ⟨i, j, rfl, h'⟩
      exact ⟨e i, e j, by simp, by simpa [← map_app] using h'⟩
  · constructor
    · rintro ⟨i, j, h, h'⟩
      obtain ⟨i, j, rfl, rfl, rfl⟩ := h0 h
      exact ⟨i, j, rfl, by simpa [← map_app] using h'⟩
    · rintro ⟨i, j, rfl, h'⟩
      exact ⟨e i, e j, by simp, by simpa [← map_app] using h'⟩
  · constructor
    · rintro ⟨a, h, h'⟩
      obtain ⟨a, rfl, rfl⟩ := e.eq_opair h
      refine ⟨a, rfl, fun x hx => ?_⟩
      have := h' (e x) (e.mem_iff.2 hx)
      rwa [← map_snoc, ← map_app, e.mem_iff] at this
    · rintro ⟨a, rfl, h'⟩
      refine ⟨e a, by simp, e.forall_mem.2 fun x hx => ?_⟩
      rw [← map_snoc, ← map_app, e.mem_iff]; exact h' x hx

/-- Satisfaction is absolute. -/
@[simp] theorem map_Sat (M c : W) : e (Sat M c) = Sat (e M) (e c) :=
  e.map_recT (fun c g => by
    rw [e.map_sep (P' := SatStep (e M) (e c) (e g)) fun s _ => e.satStep_iff, map_FinSeq]) c

theorem map_power_of_fins {X s : W} (hs : s ∈ fins X) : e (power s) = power (e s) := by
  have h : e s ∈ fins (e X) := by rwa [← map_fins, e.mem_iff]
  rw [power_eq_fins hs, power_eq_fins h, map_fins]

theorem map_Vs_nat {k : W} (hk : k ∈ (omega : W)) : e (Vs k) = Vs (e k) := by
  have h1 : ∀ {k : W}, k ∈ (omega : W) → app (e (lam omega Vs)) (e k) = e (Vs k) := fun hk => by
    rw [← map_app, app_lam hk]
  rw [← h1 hk]
  refine omega_induction (P := fun n => app (e (lam omega Vs)) n = Vs n) (by prove_def) ?_ (fun n hn ih => ?_)
    (by rw [← e.map_omega, e.mem_iff]; exact hk)
  · rw [← e.map_empty, h1 empty_mem_omega]
    refine e.eq_of fun u => ?_
    rw [map_empty, mem_Vs']
    simp [mem_Vs']
  · rw [← e.map_omega] at hn
    obtain ⟨m, hm, rfl⟩ := e.mem_map.1 hn
    rw [h1 hm] at ih
    rw [← map_succ, h1 (succ_mem_omega hm), Vs_succ (isOrd_of_mem_omega hm), e.map_power_of_fins (Vs_mem_fins hm), ih,
      map_succ, Vs_succ (e.isOrd_iff.2 (isOrd_of_mem_omega hm))]

@[simp] theorem map_Vs_omega : e (Vs omega) = Vs omega := by
  rw [Vs_eq_bigU, Vs_eq_bigU, e.map_bigU (F' := fun β => power (Vs β)) fun k hk => by
    rw [e.map_power_of_fins (Vs_mem_fins hk), e.map_Vs_nat hk], map_omega]

end EndEmb

end SetModel
