module

public import UltimateL.Basic.Determinacy.CopyMaps

/-!
# Collapses of elementary subsets of transitive sets

* `D0.exists_rel`: a bounded formula about a transitive set `M` and elements of `M` is a first-order statement about the structure `M`.
* `TV H T`: the subset `H` of `T` satisfies the criterion of Tarski and Vaught, inside `V`.
* `TV.d0`: if `T` is transitive, the collapse of `H` preserves bounded formulas, also those in which `T` is a parameter; its image is the transitive
  set `clp H`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Relativization -/

section Rel

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem IsDelta0.exists_rel {n : ℕ} {φ : L.BoundedFormula Empty n} (hφ : IsDelta0 φ) : ∀ j : Fin n, ∃ ψ : L.BoundedFormula Empty n, ∀ M : V, IsTrans M →
    ∀ c c' : Fin n → V, c j = M → c' j ∈ M → (∀ i, i ≠ j → c i ∈ M ∧ c' i = c i) → (φ.Realize Empty.elim c ↔ RIn M ψ c') := by
  have ht : ∀ {n : ℕ} (i : Fin n) (c : Fin n → V), (Term.var (Sum.inr i) : L.Term (Empty ⊕ Fin n)).realize (Sum.elim Empty.elim c) = c i := fun i c => rfl
  induction hφ with
  | falsum => exact fun j => ⟨⊥, fun _ _ _ _ _ _ _ => Iff.rfl⟩
  | @equal n s t =>
    intro j
    obtain ⟨a, rfl⟩ := exists_eq_var s
    obtain ⟨b, rfl⟩ := exists_eq_var t
    by_cases ha : a = j <;> by_cases hb : b = j
    · exact ⟨⊥ ⟹ ⊥, fun M _ c c' _ _ _ => iff_of_true (by subst ha hb; exact rfl) fun h => h⟩
    · refine ⟨⊥, fun M _ c c' h1 _ h2 => iff_of_false (fun h => ?_) fun h => h⟩
      have h3 : c a = c b := h
      exact mem_irrefl M (by have := (h2 b hb).1; rwa [← h3, ha, h1] at this)
    · refine ⟨⊥, fun M _ c c' h1 _ h2 => iff_of_false (fun h => ?_) fun h => h⟩
      have h3 : c a = c b := h
      exact mem_irrefl M (by have := (h2 a ha).1; rwa [h3, hb, h1] at this)
    · refine ⟨(Term.var (Sum.inr a)) =' (Term.var (Sum.inr b)), fun M _ c c' _ _ h2 => ?_⟩
      change c a = c b ↔ c' a = c' b
      rw [(h2 a ha).2, (h2 b hb).2]
  | @mem n s t =>
    intro j
    obtain ⟨a, rfl⟩ := exists_eq_var s
    obtain ⟨b, rfl⟩ := exists_eq_var t
    have hm : ∀ c : Fin n → V, ((Term.var (Sum.inr a)) ∈' (Term.var (Sum.inr b)) : L.BoundedFormula Empty n).Realize Empty.elim c ↔ c a ∈ c b := fun c => by simp
    by_cases ha : a = j
    · refine ⟨⊥, fun M hM c c' h1 _ h2 => iff_of_false (fun h => ?_) fun h => h⟩
      have h3 := (hm c).1 h
      rw [ha, h1] at h3
      by_cases hb : b = j
      · rw [hb, h1] at h3; exact mem_irrefl M h3
      · exact mem_irrefl M (hM _ (h2 b hb).1 _ h3)
    · by_cases hb : b = j
      · exact ⟨⊥ ⟹ ⊥, fun M _ c c' h1 _ h2 => iff_of_true ((hm c).2 (by rw [hb, h1]; exact (h2 a ha).1)) fun h => h⟩
      · refine ⟨(Term.var (Sum.inr a)) ∈' (Term.var (Sum.inr b)), fun M _ c c' _ _ h2 => (hm c).trans ?_⟩
        rw [← (h2 a ha).2, ← (h2 b hb).2]
        exact Iff.rfl
  | imp _ _ ih₁ ih₂ =>
    intro j
    obtain ⟨ψ₁, h₁⟩ := ih₁ j
    obtain ⟨ψ₂, h₂⟩ := ih₂ j
    exact ⟨ψ₁ ⟹ ψ₂, fun M hM c c' h1 h2 h3 => BoundedFormula.realize_imp.trans (imp_congr (h₁ M hM c c' h1 h2 h3) (h₂ M hM c c' h1 h2 h3))⟩
  | @ball n i φ _ ih =>
    intro j
    obtain ⟨ψ, hψ⟩ := ih j.castSucc
    have key : ∀ M : V, IsTrans M → ∀ c c' : Fin n → V, c j = M → c' j ∈ M → (∀ i, i ≠ j → c i ∈ M ∧ c' i = c i) → ∀ x, x ∈ M →
        (φ.Realize Empty.elim (Fin.snoc c x : Fin (n + 1) → V) ↔ RIn M ψ (Fin.snoc c' x)) := fun M hM c c' h1 h2 h3 x hx => by
      refine hψ M hM _ _ (by simpa using h1) (by simpa using h2) (Fin.lastCases (fun _ => by simpa using hx) fun k hk => ?_)
      simpa using h3 k fun e => hk (e ▸ rfl)
    have hball : ∀ c : Fin n → V, (∀' ((Term.var (Sum.inr (Fin.last n)) ∈' Term.var (Sum.inr i.castSucc)) ⟹ φ)).Realize Empty.elim c ↔
        ∀ x, x ∈ c i → φ.Realize Empty.elim (Fin.snoc c x : Fin (n + 1) → V) := fun c => by
      rw [BoundedFormula.realize_all]
      exact forall_congr' fun x => by rw [BoundedFormula.realize_imp]; simp
    by_cases hi : i = j
    · refine ⟨∀' ψ, fun M hM c c' h1 h2 h3 => (hball c).trans ?_⟩
      rw [hi, h1]
      exact forall₂_congr fun x hx => key M hM c c' h1 h2 h3 x hx
    · refine ⟨∀' ((Term.var (Sum.inr (Fin.last n)) ∈' Term.var (Sum.inr i.castSucc)) ⟹ ψ), fun M hM c c' h1 h2 h3 => (hball c).trans ?_⟩
      have h4 : ∀ x, RIn M ((Term.var (Sum.inr (Fin.last n)) ∈' Term.var (Sum.inr i.castSucc)) ⟹ ψ) (Fin.snoc c' x : Fin (n + 1) → V) ↔
          (x ∈ c' i → RIn M ψ (Fin.snoc c' x)) := fun x => by
        refine imp_congr ?_ Iff.rfl
        change (Fin.snoc c' x : Fin (n + 1) → V) (Fin.last n) ∈ (Fin.snoc c' x : Fin (n + 1) → V) i.castSucc ↔ _
        simp
      change _ ↔ ∀ x, x ∈ M → _
      simp only [h4, (h3 i hi).2]
      exact ⟨fun h x hx hxi => (key M hM c c' h1 h2 h3 x hx).1 (h x hxi), fun h x hxi =>
        have hx := hM _ (h3 i hi).1 _ hxi
        (key M hM c c' h1 h2 h3 x hx).2 (h x hx hxi)⟩

/-- A bounded formula about a transitive set `M` and elements of `M` is a first-order statement about `M`. -/
theorem D0.exists_rel {k : ℕ} {p : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop} (hp : D0 p) : ∃ ψ : L.BoundedFormula Empty (k + 1), ∀ M : V, IsTrans M →
    ∀ c : Fin k → V, (∀ i, c i ∈ M) → ∀ z, z ∈ M → (p ⟨V⟩ (Fin.snoc c M) ↔ RIn M ψ (Fin.snoc c z)) := by
  obtain ⟨φ, hφ, h1⟩ := hp
  obtain ⟨ψ, hψ⟩ := hφ.exists_rel (V := V) (Fin.last k)
  refine ⟨ψ, fun M hM c hc z hz => (h1 _ _).trans (hψ M hM _ _ (by simp) (by simpa using hz) (Fin.lastCases (fun h => (h rfl).elim) fun i _ => ?_))⟩
  simpa using hc i

end Rel

/-! ### The criterion of Tarski and Vaught -/

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- `H` is an elementary subset of `T`, by the criterion of Tarski and Vaught. -/
def TV (H T : V) : Prop := H ⊆ T ∧ (∃ x, x ∈ H) ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq H → (∃ x, x ∈ T ∧ snoc s x ∈ Sat T c) → ∃ x, x ∈ H ∧ snoc s x ∈ Sat T c

@[defn] protected theorem DP.tv {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => TV (f c) (g c) := by unfold SetModel.TV; prove_def

/-- The transitive collapse of `H`. -/
noncomputable def clp (H : V) : V := repl H (col H)

@[defn] protected theorem DT.clp {f : (Fin n → V) → V} (hf : DT f) : DT fun c => clp (f c) := by unfold SetModel.clp; prove_def

theorem mem_clp {H y : V} : y ∈ clp H ↔ ∃ x, x ∈ H ∧ y = col H x := by
  rw [clp, mem_repl]

theorem isTrans_clp (H : V) : IsTrans (clp H) := fun y hy z hz => by
  obtain ⟨x, -, rfl⟩ := mem_clp.1 hy
  obtain ⟨w, -, hw, rfl⟩ := mem_col.1 hz
  exact mem_clp.2 ⟨w, hw, rfl⟩

namespace TV

variable {H T : V} (h : TV H T)

include h

/-- The criterion for the formulas of the language. -/
theorem exists_mem {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) {c : Fin k → V} (hc : ∀ i, c i ∈ H) (h1 : ∃ x, x ∈ T ∧ RIn T φ (Fin.snoc c x)) :
    ∃ x, x ∈ H ∧ RIn T φ (Fin.snoc c x) := by
  have key : ∀ x, x ∈ T → (snoc (sq c) x ∈ Sat T (code φ) ↔ RIn T φ (Fin.snoc c x)) := fun x hx => by
    have h2 := sq_mem_Sat φ (M := T) (c := Fin.snoc c x) (Fin.lastCases (by simpa using hx) fun i => by simpa using h.1 _ (hc i))
    rw [← h2, sq]
    simp
  obtain ⟨x, hx, h2⟩ := h1
  obtain ⟨y, hy, h3⟩ := h.2.2 _ (code_mem_Vs φ) _ (sq_mem_FinSeq hc) ⟨x, hx, (key x hx).2 h2⟩
  exact ⟨y, hy, (key y (h.1 _ hy)).1 h3⟩

theorem isExt (hT : IsTrans T) : IsExt H := fun x y hx hy h1 => by
  refine SetModel.ext fun z => ?_
  by_contra hcon
  have h2 : ∀ {a b : V}, a ∈ H → b ∈ H → (∃ z, z ∈ a ∧ z ∉ b) → ∃ z, z ∈ H ∧ z ∈ a ∧ z ∉ b := fun {a b} ha hb ⟨z, hz, hz'⟩ => by
    obtain ⟨w, hw, h3⟩ := h.exists_mem (((Term.var (Sum.inr 2)) ∈' (Term.var (Sum.inr 0)) ⟹ (Term.var (Sum.inr 2)) ∈' (Term.var (Sum.inr 1))) ⟹ ⊥)
      (c := ![a, b]) (forall_vecCons ha (forall_vecCons hb forall_vecEmpty)) ⟨z, hT _ (h.1 _ ha) _ hz, fun h3 => hz' (h3 hz)⟩
    have h4 : ¬ (w ∈ a → w ∈ b) := h3
    push Not at h4
    exact ⟨w, hw, h4⟩
  by_cases hz : z ∈ x
  · obtain ⟨w, hw, h3, h4⟩ := h2 hx hy ⟨z, hz, fun h3 => hcon (iff_of_true hz h3)⟩
    exact h4 ((h1 w hw).1 h3)
  · obtain ⟨w, hw, h3, h4⟩ := h2 hy hx ⟨z, by by_contra h3; exact hcon (iff_of_false hz h3), hz⟩
    exact h4 ((h1 w hw).2 h3)

/-- The collapse is elementary. -/
theorem rIn (hT : IsTrans T) {k : ℕ} (φ : L.BoundedFormula Empty k) : ∀ {c : Fin k → V}, (∀ i, c i ∈ H) →
    (RIn (clp H) φ (fun i => col H (c i)) ↔ RIn T φ c) := by
  have hE := h.isExt hT
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t =>
    intro c hc
    obtain ⟨a, rfl⟩ := exists_eq_var s
    obtain ⟨b, rfl⟩ := exists_eq_var t
    exact ⟨fun h1 => hE.col_inj (hc a) (hc b) h1, fun h1 => congrArg (col H) h1⟩
  | rel r ts =>
    cases r
    intro c hc
    have ht : ∀ i, ∃ a, ts i = Term.var (Sum.inr a) := fun i => exists_eq_var _
    obtain ⟨a, ha⟩ := ht 0
    obtain ⟨b, hb⟩ := ht 1
    change tv (ts 0) _ ∈ tv (ts 1) _ ↔ tv (ts 0) _ ∈ tv (ts 1) _
    rw [ha, hb]
    exact hE.col_mem_iff (hc a)
  | imp φ ψ ih₁ ih₂ => exact fun hc => imp_congr (ih₁ hc) (ih₂ hc)
  | @all k φ ih =>
    intro c hc
    have hs : ∀ x, (Fin.snoc (fun i => col H (c i)) (col H x) : Fin (k + 1) → V) = fun i => col H ((Fin.snoc c x : Fin (k + 1) → V) i) := fun x => by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hc' : ∀ x, x ∈ H → ∀ i, (Fin.snoc c x : Fin (k + 1) → V) i ∈ H := fun x hx => Fin.lastCases (by simpa using hx) fun i => by simpa using hc i
    constructor
    · intro h1
      by_contra h2
      have h3 : ∃ x, x ∈ T ∧ ¬ RIn T φ (Fin.snoc c x) := by
        by_contra h4; push Not at h4; exact h2 h4
      obtain ⟨x, hx, h4⟩ := h.exists_mem (φ ⟹ ⊥) hc h3
      have h5 := h1 _ (mem_clp.2 ⟨x, hx, rfl⟩)
      rw [hs, ih (hc' x hx)] at h5
      exact h4 h5
    · intro h1 y hy
      obtain ⟨x, hx, rfl⟩ := mem_clp.1 hy
      rw [hs, ih (hc' x hx)]
      exact h1 x (h.1 _ hx)

/-- The collapse preserves bounded formulas about `T`. -/
theorem d0_rel (hT : IsTrans T) {k : ℕ} {p : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop} (hp : D0 p) {c : Fin k → V} (hc : ∀ i, c i ∈ H) :
    p ⟨V⟩ (Fin.snoc (fun i => col H (c i)) (clp H)) ↔ p ⟨V⟩ (Fin.snoc c T) := by
  obtain ⟨ψ, hψ⟩ := hp.exists_rel (V := V)
  obtain ⟨z, hz⟩ := h.2.1
  rw [hψ T hT c (fun i => h.1 _ (hc i)) z (h.1 _ hz), hψ _ (isTrans_clp H) _ (fun i => mem_clp.2 ⟨_, hc i, rfl⟩) (col H z) (mem_clp.2 ⟨z, hz, rfl⟩),
    ← h.rIn hT ψ (c := Fin.snoc c z) (Fin.lastCases (by simpa using hz) fun i => by simpa using hc i)]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- The collapse preserves bounded formulas. -/
theorem d0 (hT : IsTrans T) {k : ℕ} {p : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hp : D0 p) {c : Fin k → V} (hc : ∀ i, c i ∈ H) :
    p ⟨V⟩ (fun i => col H (c i)) ↔ p ⟨V⟩ c := by
  have h1 := h.d0_rel hT (p := fun A c => p A fun i => c i.castSucc) (hp.subst fun i => ⟨_, fun _ _ => rfl⟩) hc
  simpa using h1

end TV

end SetModel
