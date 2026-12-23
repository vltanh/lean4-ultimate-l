module

public import UltimateL.Basic.SetTheory.Elementary
public import UltimateL.Basic.SetTheory.Cardinals
public import UltimateL.Basic.Forcing.Relation

/-!
# The reflection principle

`RIn A φ c` is the truth of `φ` at `c` with all quantifiers restricted to the set `A`, and
`Reflects φ Θ` says that `φ` has the same truth value in `V_Θ` as in `V` at all elements of `V_Θ`.
For finitely many formulas and a regular cardinal `δ` there are arbitrarily large limit ordinals `Θ`
that reflect the formulas and such that `V_Θ` contains its subsets of size less than `δ`
(`exists_reflects`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] {W : Type v} [L.Structure W]

/-! ### Quantification over finite tuples -/

theorem DP.all_tuple {m : ℕ} : ∀ {k : ℕ} {P : (Fin (m + k) → V) → Prop}, DP P →
    DP fun v : Fin m → V => ∀ c : Fin k → V, P (Fin.append v c)
  | 0, P, h => h.congr fun v => by
      refine ⟨fun h => by simpa using h Fin.elim0, fun h c => ?_⟩
      rw [Subsingleton.elim c Fin.elim0]; simpa using h
  | k + 1, P, h => by
      have h1 : DP fun v : Fin (m + k) → V => ∀ x, P (Fin.snoc v x) :=
        DP.all (P := fun v x => P (Fin.snoc v x)) (h.congr fun c => by rw [Fin.snoc_init_self])
      refine (DP.all_tuple h1).congr fun v => ⟨fun h c x => ?_, fun h c => ?_⟩
      · rw [← Fin.append_snoc]; exact h _
      · rw [← Fin.snoc_init_self c, Fin.append_snoc]; exact h _ _

theorem DP2.all_tuple {m : ℕ} : ∀ {k : ℕ} {P : (Fin (m + k) → V) → Prop}
    {P' : (Fin (m + k) → W) → Prop}, DP2 P P' →
    DP2 (fun v : Fin m → V => ∀ c : Fin k → V, P (Fin.append v c))
      fun v : Fin m → W => ∀ c : Fin k → W, P' (Fin.append v c)
  | 0, P, P', h => h.congr
      (fun v => ⟨fun h => by simpa using h Fin.elim0, fun h c => by
        rw [Subsingleton.elim c Fin.elim0]; simpa using h⟩)
      fun v => ⟨fun h => by simpa using h Fin.elim0, fun h c => by
        rw [Subsingleton.elim c Fin.elim0]; simpa using h⟩
  | k + 1, P, P', h => by
      have h1 : DP2 (fun v : Fin (m + k) → V => ∀ x, P (Fin.snoc v x))
          fun v : Fin (m + k) → W => ∀ x, P' (Fin.snoc v x) :=
        DP2.all (P := fun v x => P (Fin.snoc v x)) (P' := fun v x => P' (Fin.snoc v x))
          (h.congr (fun c => by rw [Fin.snoc_init_self]) fun c => by rw [Fin.snoc_init_self])
      refine (DP2.all_tuple h1).congr (fun v => ⟨fun h c x => ?_, fun h c => ?_⟩)
        fun v => ⟨fun h c x => ?_, fun h c => ?_⟩
      · rw [← Fin.append_snoc]; exact h _
      · rw [← Fin.snoc_init_self c, Fin.append_snoc]; exact h _ _
      · rw [← Fin.append_snoc]; exact h _
      · rw [← Fin.snoc_init_self c, Fin.append_snoc]; exact h _ _

/-! ### Truth in a set -/

/-- The truth of an atomic formula. -/
def ARel : ∀ {l : ℕ}, Rel l → (Fin l → V) → Prop
  | _, .mem, w => w 0 ∈ w 1

/-- The truth of `φ` with all quantifiers restricted to `A`. -/
def RIn (A : V) : ∀ {n : ℕ}, L.BoundedFormula Empty n → (Fin n → V) → Prop
  | _, .falsum, _ => False
  | _, .equal s t, c => tv s c = tv t c
  | _, .rel r ts, c => ARel r fun i => tv (ts i) c
  | _, .imp φ ψ, c => RIn A φ c → RIn A ψ c
  | _, .all φ, c => ∀ x, x ∈ A → RIn A φ (Fin.snoc c x)

theorem DT2.tv {m n : ℕ} {v : Fin n → (Fin m → V) → V} {v' : Fin n → (Fin m → W) → W}
    (hv : ∀ i, DT2 (v i) (v' i)) (t : L.Term (Empty ⊕ Fin n)) :
    DT2 (fun c => SetModel.tv t fun i => v i c) fun c => SetModel.tv t fun i => v' i c := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact hv i
  | func f _ => exact f.elim

theorem DP2.rIn {n : ℕ} (φ : L.BoundedFormula Empty n) : ∀ {m : ℕ} {f : (Fin m → V) → V}
    {f' : (Fin m → W) → W} {v : Fin n → (Fin m → V) → V} {v' : Fin n → (Fin m → W) → W},
    DT2 f f' → (∀ i, DT2 (v i) (v' i)) →
      DP2 (fun c => RIn (f c) φ fun i => v i c) fun c => RIn (f' c) φ fun i => v' i c := by
  induction φ with
  | falsum => exact fun _ _ => DP2.false
  | equal s t => exact fun _ hv => DP2.eq (DT2.tv hv s) (DT2.tv hv t)
  | rel r ts =>
    cases r
    exact fun _ hv => DP2.mem (DT2.tv hv (ts 0)) (DT2.tv hv (ts 1))
  | imp φ ψ ih₁ ih₂ => exact fun hf hv => (ih₁ hf hv).imp (ih₂ hf hv)
  | @all n φ ih =>
    intro m f f' v v' hf hv
    refine DP2.all (P := fun c x => x ∈ f c → RIn (f c) φ (Fin.snoc (fun i => v i c) x))
      (P' := fun c x => x ∈ f' c → RIn (f' c) φ (Fin.snoc (fun i => v' i c) x))
        (DP2.imp (DP2.mem (.var _) hf.comp_init) ?_)
    have := ih (v := Fin.snoc (fun i c => v i (Fin.init c)) fun c => c (Fin.last m))
      (v' := Fin.snoc (fun i c => v' i (Fin.init c)) fun c => c (Fin.last m)) hf.comp_init fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using DT2.var _
        · simpa using (hv i).comp_init
    refine this.congr (fun c => iff_of_eq (congrArg _ (funext fun i => ?_))) fun c =>
      iff_of_eq (congrArg _ (funext fun i => ?_)) <;>
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem realize_equal' {n : ℕ} (s t : L.Term (Empty ⊕ Fin n)) (c : Fin n → V) :
    (BoundedFormula.equal s t).Realize Empty.elim c ↔ tv s c = tv t c := Iff.rfl

theorem realize_rel' {n l : ℕ} (r : Rel l) (ts : Fin l → L.Term (Empty ⊕ Fin n)) (c : Fin n → V) :
    (BoundedFormula.rel (L := L) r ts).Realize Empty.elim c ↔ ARel r fun i => tv (ts i) c := by
  cases r
  exact iff_of_eq (congrArg (Structure.RelMap (L := L) (M := V) Rel.mem) (funext fun i => by
    fin_cases i <;> rfl))

section Z

variable [IsZFC V]

/-- The formula `φ` has the same truth value in `V_Θ` as in `V`, at all elements of `V_Θ`. -/
def Reflects {n : ℕ} (φ : L.BoundedFormula Empty n) (Θ : V) : Prop :=
  ∀ c : Fin n → V, (∀ i, c i ∈ Vs Θ) → (RIn (Vs Θ) φ c ↔ φ.Realize Empty.elim c)

theorem DP2.reflects [IsZFC W] {n : ℕ} (φ : L.BoundedFormula Empty n) :
    DP2 (fun c : Fin 1 → V => Reflects φ (c 0)) fun c : Fin 1 → W => Reflects φ (c 0) := by
  have hall : ∀ k : ℕ, k ≤ n → DP2 (fun c : Fin (1 + n) → V => ∀ i : Fin n, i.1 < k →
      c (Fin.natAdd 1 i) ∈ Vs (c (Fin.castAdd n 0)))
      fun c : Fin (1 + n) → W => ∀ i : Fin n, i.1 < k → c (Fin.natAdd 1 i) ∈ Vs (c (Fin.castAdd n 0)) := by
    intro k hk
    induction k with
    | zero => exact DP2.true.congr (fun _ => by simp) fun _ => by simp
    | succ k ih =>
      have h1 : DP2 (fun c : Fin (1 + n) → V => c (Fin.natAdd 1 ⟨k, hk⟩) ∈ Vs (c (Fin.castAdd n 0)))
        fun c : Fin (1 + n) → W => c (Fin.natAdd 1 ⟨k, hk⟩) ∈ Vs (c (Fin.castAdd n 0)) := by prove_same
      refine ((ih (by omega)).and h1).congr (fun c => ?_) fun c => ?_ <;>
      · refine ⟨fun h => ⟨fun i hi => h i (by omega), h ⟨k, hk⟩ (by simp)⟩, fun h i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
        · exact h.1 i h'
        · obtain rfl : i = ⟨k, hk⟩ := Fin.ext h'
          exact h.2
  have h2 : DP2 (fun c : Fin (1 + n) → V => φ.Realize Empty.elim fun i => c (Fin.natAdd 1 i))
      fun c : Fin (1 + n) → W => φ.Realize Empty.elim fun i => c (Fin.natAdd 1 i) :=
    DP2.rename (P := fun c => φ.Realize Empty.elim c) (P' := fun c => φ.Realize Empty.elim c)
      ⟨φ, fun _ => Iff.rfl, fun _ => Iff.rfl⟩ (Fin.natAdd 1)
  have h3 := DP2.rIn φ (V := V) (W := W) (f := fun c : Fin (1 + n) → V => Vs (c (Fin.castAdd n 0)))
    (f' := fun c => Vs (c (Fin.castAdd n 0))) (v := fun i c => c (Fin.natAdd 1 i))
    (v' := fun i c => c (Fin.natAdd 1 i)) (by prove_same) fun i => .var _
  refine (DP2.all_tuple ((hall n le_rfl).imp (h3.iff h2))).congr (fun c => ?_) fun c => ?_ <;>
  · unfold Reflects
    simp

/-! ### The least ordinal with a property -/

open Classical in
/-- The least ordinal with the property `P`, or `∅` if there is none. -/
noncomputable def lst (P : V → Prop) : V :=
  if h : ∃ β, IsOrd β ∧ P β ∧ ∀ γ, γ ∈ β → ¬ P γ then h.choose else ∅

theorem lst_eq_iff {P : V → Prop} {x : V} : x = lst P ↔
    (IsOrd x ∧ P x ∧ ∀ γ, γ ∈ x → ¬ P γ) ∨
      ((∀ β, ¬ (IsOrd β ∧ P β ∧ ∀ γ, γ ∈ β → ¬ P γ)) ∧ x = ∅) := by
  by_cases h : ∃ β, IsOrd β ∧ P β ∧ ∀ γ, γ ∈ β → ¬ P γ
  · rw [lst, dite_eq_left h]
    have h1 := h.choose_spec
    refine ⟨fun hx => .inl (hx ▸ h1), ?_⟩
    rintro (h2 | ⟨h2, -⟩)
    · rcases h2.1.trichotomy h1.1 with h3 | h3 | h3
      · exact (h1.2.2 _ h3 h2.2.1).elim
      · exact h3
      · exact (h2.2.2 _ h3 h1.2.1).elim
    · exact (h2 _ h1).elim
  · rw [lst, dite_eq_right h]
    push Not at h
    exact ⟨fun hx => .inr ⟨fun β hβ => by
      obtain ⟨γ, h1, h2⟩ := h β hβ.1 hβ.2.1; exact hβ.2.2 γ h1 h2, hx⟩, fun h' => by
        rcases h' with h' | h'
        · obtain ⟨γ, h1, h2⟩ := h x h'.1 h'.2.1
          exact (h'.2.2 γ h1 h2).elim
        · exact h'.2⟩

@[defn] protected theorem DT.lst {m : ℕ} {P : (Fin m → V) → V → Prop}
    (hP : DP fun c : Fin (m + 1) → V => P (Fin.init c) (c (Fin.last m))) :
    DT fun c => lst (P c) := by
  have hP' := @DP.closed₁ _ _ _ P hP
  exact DT.of_graph (DP.congr (by prove_def) fun c => lst_eq_iff)

@[defn2] protected theorem DT2.lst [IsZFC W] {m : ℕ} {P : (Fin m → V) → V → Prop}
    {P' : (Fin m → W) → W → Prop}
    (hP : DP2 (fun c : Fin (m + 1) → V => P (Fin.init c) (c (Fin.last m)))
      fun c : Fin (m + 1) → W => P' (Fin.init c) (c (Fin.last m))) :
    DT2 (fun c => lst (P c)) fun c => lst (P' c) := by
  have h1 : DP2 (fun c : Fin (m + 2) → V => P (Fin.init (Fin.init c)) (c (Fin.last (m + 1))))
      fun c : Fin (m + 2) → W => P' (Fin.init (Fin.init c)) (c (Fin.last (m + 1))) := by
    refine (hP.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (m + 1)))).congr
      (fun c => ?_) fun c => ?_ <;>
    · simp [Fin.init_def]
  have h2 : DP2 (fun c : Fin (m + 3) → V => P (Fin.init (Fin.init (Fin.init c))) (c (Fin.last (m + 2))))
      fun c : Fin (m + 3) → W => P' (Fin.init (Fin.init (Fin.init c))) (c (Fin.last (m + 2))) := by
    refine (hP.rename (Fin.snoc (fun i => i.castSucc.castSucc.castSucc) (Fin.last (m + 2)))).congr
      (fun c => ?_) fun c => ?_ <;>
    · simp [Fin.init_def]
  refine DP2.congr (DP2.or (DP2.and (by prove_same) (DP2.and hP (DP2.all (DP2.imp (by prove_same)
    h1.not)))) (DP2.and (DP2.all (DP2.and (by prove_same) (DP2.and h1 (DP2.all (DP2.imp
      (by prove_same) h2.not)))).not) (by prove_same)))
      (fun c => lst_eq_iff) fun c => lst_eq_iff

theorem lst_spec {P : V → Prop} {α : V} (hα : IsOrd α) (h : P α)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    IsOrd (lst P) ∧ P (lst P) ∧ ∀ γ, γ ∈ lst P → ¬ P γ := by
  have h' := hα.exists_least h hP
  rw [lst, dite_eq_left h']; exact h'.choose_spec

theorem isOrd_lst (P : V → Prop) : IsOrd (lst P) := by
  rcases lst_eq_iff.1 (rfl : lst P = lst P) with h | ⟨-, h⟩
  · exact h.1
  · rw [h]; exact isOrd_empty

theorem lst_subset {P : V → Prop} {α : V} (hα : IsOrd α) (h : P α)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : lst P ⊆ α := by
  obtain ⟨h1, -, h3⟩ := lst_spec hα h hP
  exact (hα.mem_or_subset h1).resolve_left fun h' => h3 α h' h

/-! ### Reflection -/

/-- Witnesses for a property of finitely many elements of a set are found below one ordinal. -/
theorem exists_witness_bound (A : V) : ∀ {k : ℕ} {P : (Fin (k + 1) → V) → Prop}, DP P →
    ∃ β : V, IsOrd β ∧ ∀ c : Fin k → V, (∀ i, c i ∈ A) → (∃ y, P (Fin.snoc c y)) →
      ∃ y, y ∈ Vs β ∧ P (Fin.snoc c y)
  | 0, P, _ => by
      by_cases h : ∃ y, P (Fin.snoc Fin.elim0 y)
      · obtain ⟨y, hy⟩ := h
        exact ⟨succ (rk y), (isOrd_rk y).succ, fun c _ _ => ⟨y, mem_Vs_succ_rk y, by
          rwa [Subsingleton.elim c Fin.elim0]⟩⟩
      · exact ⟨∅, isOrd_empty, fun c _ h' => (h (by rwa [Subsingleton.elim c Fin.elim0] at h')).elim⟩
  | k + 1, P, hP => by
      -- the property of the first variables, for a fixed value of the last one
      have hsw : ∀ (c : Fin k → V) (x y : V), (Fin.snoc (Fin.snoc c x) y : Fin (k + 2) → V) =
          fun i => (Fin.snoc (Fin.snoc (fun i (d : Fin (k + 1) → V) => d i.castSucc) fun _ => x)
            (fun d => d (Fin.last k)) : Fin (k + 2) → (Fin (k + 1) → V) → V) i (Fin.snoc c y) := by
        intro c x y
        funext i
        refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i <;> simp
      have hPx : ∀ x, DP fun d : Fin (k + 1) → V => P (Fin.snoc (Fin.snoc (Fin.init d) x) (d (Fin.last k))) := by
        intro x
        refine (hP.subst (t := (Fin.snoc (Fin.snoc (fun i (d : Fin (k + 1) → V) => d i.castSucc)
          fun _ => x) (fun d => d (Fin.last k)) : Fin (k + 2) → (Fin (k + 1) → V) → V)) fun i => ?_).congr
            fun d => ?_
        · refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i
          · simpa using DT.var _
          · simpa using DT.const x
          · simpa using DT.var _
        · rw [hsw, Fin.snoc_init_self]
      let F : V → V → Prop := fun x β => IsOrd β ∧ ∀ c : Fin k → V, ¬ (¬ ((∀ i, c i ∈ A) →
        (∃ y, P (Fin.snoc (Fin.snoc c x) y)) → ∃ y, y ∈ Vs β ∧ P (Fin.snoc (Fin.snoc c x) y)))
      have hF : DP fun c : Fin 2 → V => F (c 0) (c 1) := by
        refine DP.and (by prove_def) ?_
        have hall : DP fun c : Fin (2 + k) → V => ∀ i : Fin k, c (Fin.natAdd 2 i) ∈ A := by
          have : ∀ j : ℕ, j ≤ k → DP fun c : Fin (2 + k) → V => ∀ i : Fin k, i.1 < j →
              c (Fin.natAdd 2 i) ∈ A := by
            intro j hj
            induction j with
            | zero => exact (DP.const True).congr fun _ => by simp
            | succ j ih =>
              refine ((ih (by omega)).and (DP.mem (DT.var (Fin.natAdd 2 ⟨j, hj⟩)) (.const A))).congr
                fun c => ⟨fun h => ⟨fun i hi => h i (by omega), h ⟨j, hj⟩ (by simp)⟩, fun h i hi => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
              · exact h.1 i h'
              · obtain rfl : i = ⟨j, hj⟩ := Fin.ext h'
                exact h.2
          exact (this k le_rfl).congr fun c => by simp
        have hPP : DP fun c : Fin (2 + k + 1) → V => P (Fin.snoc (Fin.snoc
            (fun i => Fin.init c (Fin.natAdd 2 i)) (Fin.init c (Fin.castAdd k 0))) (c (Fin.last _))) := by
          refine (hP.subst (t := (Fin.snoc (Fin.snoc (fun i (d : Fin (2 + k + 1) → V) =>
            Fin.init d (Fin.natAdd 2 i)) fun d => Fin.init d (Fin.castAdd k 0))
              (fun d => d (Fin.last _)) : Fin (k + 2) → (Fin (2 + k + 1) → V) → V)) fun i => ?_).congr
                fun d => iff_of_eq (congrArg P ?_)
          · refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i
            · simpa using DT.var _
            · simpa using DT.init_var _
            · simpa using DT.init_var _
          · funext i
            refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => ?_) i) i <;> simp
        have := DP.all_tuple (m := 2) (k := k) (hall.imp ((DP.ex (P := fun (c : Fin (2 + k) → V) y =>
          P (Fin.snoc (Fin.snoc (fun i => c (Fin.natAdd 2 i)) (c (Fin.castAdd k 0))) y)) hPP).imp
            (DP.ex (P := fun (c : Fin (2 + k) → V) y => y ∈ Vs (c (Fin.castAdd k 1)) ∧
              P (Fin.snoc (Fin.snoc (fun i => c (Fin.natAdd 2 i)) (c (Fin.castAdd k 0))) y))
                (DP.and (by prove_def) hPP))))
        exact this.congr fun c => by simp
      obtain ⟨b, hb⟩ := exists_collection (F := F) A (fun x _ => by
        obtain ⟨β, h1, h2⟩ := exists_witness_bound A (hPx x)
        exact ⟨β, h1, fun c => not_not.2 (by simpa using h2 c)⟩) hF
      have hmem : ∀ z, z ∈ sep b IsOrd ↔ z ∈ b ∧ IsOrd z := fun z => mem_sep
      have hO : IsOrd (sUnion (sep b IsOrd)) := isOrd_sUnion fun α hα => ((hmem α).1 hα).2
      refine ⟨_, hO, fun c hc hy => ?_⟩
      rw [← Fin.snoc_init_self c] at hy ⊢
      obtain ⟨β, hβ, h1, h2⟩ := hb _ (hc (Fin.last k))
      obtain ⟨y, h3, h4⟩ := not_not.1 (h2 (Fin.init c)) (fun i => hc _) hy
      exact ⟨y, Vs_mono h1 hO (fun z hz => mem_sUnion.2 ⟨β, (hmem β).2 ⟨hβ, h1⟩, hz⟩) y h3, h4⟩

/-- Finitely many elements of `V_Θ` are in some `V_α` with `α < Θ`. -/
theorem exists_common_stage {Θ : V} (hΘ : IsLim Θ) : ∀ {n : ℕ} (c : Fin n → V),
    (∀ i, c i ∈ Vs Θ) → ∃ α, α ∈ Θ ∧ ∀ i, c i ∈ Vs α
  | 0, _, _ => let ⟨α, hα⟩ := hΘ.2.1; ⟨α, hα, fun i => i.elim0⟩
  | n + 1, c, h => by
    obtain ⟨α, hα, h1⟩ := exists_common_stage hΘ (fun i : Fin n => c i.castSucc) fun i => h _
    have h2 := hΘ.2.2 _ ((mem_Vs hΘ.1).1 (h (Fin.last n)))
    have hαo := hΘ.1.mem hα
    have h2o := hΘ.1.mem h2
    rcases hαo.mem_or_subset h2o with h3 | h3
    · exact ⟨_, h2, Fin.lastCases (mem_Vs_succ_rk _) fun i =>
        Vs_mono hαo h2o ((hαo.subset_iff h2o).2 (.inl h3)) _ (h1 i)⟩
    · exact ⟨α, hα, Fin.lastCases (Vs_mono h2o hαo h3 _ (mem_Vs_succ_rk _)) h1⟩

theorem IsOrd.union {α β : V} (hα : IsOrd α) (hβ : IsOrd β) : IsOrd (α ∪ β) := by
  have : α ∪ β = sUnion (upair α β) := ext fun z => by
    rw [mem_union, mem_sUnion]
    constructor
    · rintro (h | h)
      · exact ⟨α, by simp, h⟩
      · exact ⟨β, by simp, h⟩
    · rintro ⟨y, hy, h⟩
      rcases mem_upair.1 hy with rfl | rfl
      · exact .inl h
      · exact .inr h
  rw [this]
  exact isOrd_sUnion fun γ hγ => by rcases mem_upair.1 hγ with rfl | rfl <;> assumption

theorem IsOrd.mem_of_subset_of_mem {α β γ : V} (hα : IsOrd α) (hγ : IsOrd γ) (h : α ⊆ β) (hβ : β ∈ γ) :
    α ∈ γ := by
  rcases (hα.subset_iff (hγ.mem hβ)).1 h with h | rfl
  · exact hγ.trans h hβ
  · exact hβ

/-- For every formula there is a definable operation on ordinals such that the limit ordinals closed
under it reflect the formula. -/
theorem exists_reflecting_op {n : ℕ} (φ : L.BoundedFormula Empty n) : ∃ G : V → V,
    (DT fun c : Fin 1 → V => G (c 0)) ∧ (∀ α : V, IsOrd α → IsOrd (G α)) ∧
      ∀ Θ : V, IsLim Θ → (∀ α, α ∈ Θ → G α ∈ Θ) → Reflects φ Θ := by
  have hsplit : ∀ {G H : V → V}, (∀ α, IsOrd α → IsOrd (G α)) → (∀ α, IsOrd α → IsOrd (H α)) →
      ∀ Θ, IsLim Θ → (∀ α, α ∈ Θ → G α ∪ H α ∈ Θ) → ∀ α, α ∈ Θ → G α ∈ Θ ∧ H α ∈ Θ :=
    fun hG hH Θ hΘ hcl α hα =>
      ⟨(hG α (hΘ.1.mem hα)).mem_of_subset_of_mem hΘ.1 (fun z hz => mem_union.2 (.inl hz)) (hcl α hα),
        (hH α (hΘ.1.mem hα)).mem_of_subset_of_mem hΘ.1 (fun z hz => mem_union.2 (.inr hz)) (hcl α hα)⟩
  induction φ with
  | falsum => exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ c _ => Iff.rfl⟩
  | equal s t =>
    exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ c _ => (realize_equal' s t c).symm⟩
  | rel r ts => exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ c _ => (realize_rel' r ts c).symm⟩
  | imp φ ψ ih₁ ih₂ =>
    obtain ⟨G, hG, hGo, h1⟩ := ih₁
    obtain ⟨H, hH, hHo, h2⟩ := ih₂
    have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
      hG.subst (t := fun _ => _) fun _ => hf
    have hH' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => H (f c) := fun hf =>
      hH.subst (t := fun _ => _) fun _ => hf
    refine ⟨fun α => G α ∪ H α, by prove_def, fun α hα => (hGo α hα).union (hHo α hα),
      fun Θ hΘ hcl c hc => ?_⟩
    have key := hsplit hGo hHo Θ hΘ hcl
    exact (imp_congr (h1 Θ hΘ (fun α hα => (key α hα).1) c hc)
      (h2 Θ hΘ (fun α hα => (key α hα).2) c hc)).trans BoundedFormula.realize_imp.symm
  | @all n φ ih =>
    obtain ⟨G, hG, hGo, h1⟩ := ih
    have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
      hG.subst (t := fun _ => _) fun _ => hf
    -- a bound for the witnesses with parameters in `V_α`
    let Q : V → V → Prop := fun α β => ∀ c : Fin n → V, (∀ i, c i ∈ Vs α) →
      (∃ y, ¬ φ.Realize Empty.elim (Fin.snoc c y)) →
        ∃ y, y ∈ Vs β ∧ ¬ φ.Realize Empty.elim (Fin.snoc c y)
    have hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by
      have hall : DP fun c : Fin (2 + n) → V => ∀ i : Fin n, c (Fin.natAdd 2 i) ∈ Vs (c (Fin.castAdd n 0)) := by
        have : ∀ j : ℕ, j ≤ n → DP fun c : Fin (2 + n) → V => ∀ i : Fin n, i.1 < j →
            c (Fin.natAdd 2 i) ∈ Vs (c (Fin.castAdd n 0)) := by
          intro j hj
          induction j with
          | zero => exact (DP.const True).congr fun _ => by simp
          | succ j ih =>
            have h2 : DP fun c : Fin (2 + n) → V => c (Fin.natAdd 2 ⟨j, hj⟩) ∈ Vs (c (Fin.castAdd n 0)) := by
              prove_def
            refine ((ih (by omega)).and h2).congr
              fun c => ⟨fun h => ⟨fun i hi => h i (by omega), h ⟨j, hj⟩ (by simp)⟩, fun h i hi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
            · exact h.1 i h'
            · obtain rfl : i = ⟨j, hj⟩ := Fin.ext h'
              exact h.2
        exact (this n le_rfl).congr fun c => by simp
      have hP : DP fun c : Fin (2 + n + 1) → V => ¬ φ.Realize Empty.elim
          (Fin.snoc (fun i => Fin.init c (Fin.natAdd 2 i)) (c (Fin.last _)) : Fin (n + 1) → V) := by
        refine DP.not (((DP.of_formula φ).rename (Fin.snoc (fun i => (Fin.natAdd 2 i).castSucc)
          (Fin.last _))).congr fun c => iff_of_eq (congrArg _ (funext fun i => ?_)))
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init_def]
      have := DP.all_tuple (m := 2) (k := n) (hall.imp ((DP.ex (P := fun (c : Fin (2 + n) → V) y =>
        ¬ φ.Realize Empty.elim (Fin.snoc (fun i => c (Fin.natAdd 2 i)) y : Fin (n + 1) → V)) hP).imp
          (DP.ex (P := fun (c : Fin (2 + n) → V) y => y ∈ Vs (c (Fin.castAdd n 1)) ∧
            ¬ φ.Realize Empty.elim (Fin.snoc (fun i => c (Fin.natAdd 2 i)) y : Fin (n + 1) → V))
              (DP.and (by prove_def) hP))))
      exact this.congr fun c => by simp [Q]
    have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
      fun hf hg => DP.comp₂ hQ hf hg
    have hex : ∀ α, IsOrd (lst (Q α)) ∧ Q α (lst (Q α)) := fun α => by
      obtain ⟨β, h2, h3⟩ := exists_witness_bound (Vs α) (k := n) (DP.of_formula φ).not
      have := lst_spec (P := Q α) h2 h3
      exact ⟨this.1, this.2.1⟩
    refine ⟨fun α => G α ∪ lst (Q α), by prove_def, fun α hα => (hGo α hα).union (hex α).1,
      fun Θ hΘ hcl c hc => ?_⟩
    have key := hsplit hGo (fun α _ => (hex α).1) Θ hΘ hcl
    have hφ := h1 Θ hΘ fun α hα => (key α hα).1
    have hs : ∀ x, x ∈ Vs Θ → ∀ i, (Fin.snoc c x : Fin (n + 1) → V) i ∈ Vs Θ := fun x hx =>
      Fin.lastCases (by simpa using hx) fun i => by simpa using hc i
    rw [BoundedFormula.realize_all]
    constructor
    · intro h x
      by_contra hx
      obtain ⟨α, hα, h2⟩ := exists_common_stage hΘ c hc
      obtain ⟨y, hy, h3⟩ := (hex α).2 c h2 ⟨x, hx⟩
      have hy' : y ∈ Vs Θ := Vs_mono (hex α).1 hΘ.1
        ((((hex α).1).subset_iff hΘ.1).2 (.inl (key α hα).2)) y hy
      exact h3 ((hφ _ (hs y hy')).1 (h y hy'))
    · intro h x hx
      exact (hφ _ (hs x hx)).2 (h x)

/-! ### Closed stages of large cofinality -/

/-- Above every ordinal there is a limit ordinal `Θ` closed under a given definable operation on ordinals, and
such that `V_Θ` contains its subsets of size less than the regular cardinal `δ`. -/
theorem exists_closed_stage {δ α₀ : V} (hδ : IsReg δ) (hα₀ : IsOrd α₀) {G : V → V}
    (hG : DT fun c : Fin 1 → V => G (c 0)) (hGo : ∀ α, IsOrd α → IsOrd (G α)) :
    ∃ Θ, IsLim Θ ∧ α₀ ∈ Θ ∧ (∀ α, α ∈ Θ → G α ∈ Θ) ∧ ∀ s, s ⊆ Vs Θ → SizeLt s δ → s ∈ Vs Θ := by
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hG.subst (t := fun _ => _) fun _ => hf
  -- one step
  let S : V → V := fun θ => succ (θ ∪ bigU θ fun α => succ (G α))
  have hS : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => S (f c) := fun hf => by prove_def
  have hSo : ∀ θ, IsOrd θ → IsOrd (S θ) := fun θ hθ => (hθ.union (isOrd_sUnion fun α hα => by
    obtain ⟨β, hβ, rfl⟩ := (mem_repl).1 hα
    exact (hGo β (hθ.mem hβ)).succ)).succ
  have hS1 : ∀ θ, IsOrd θ → θ ∈ S θ := fun θ hθ =>
    hθ.mem_of_subset_of_mem (hSo θ hθ) (fun z hz => mem_union.2 (.inl hz)) (mem_succ.2 (.inr rfl))
  have hS2 : ∀ θ, IsOrd θ → ∀ α, α ∈ θ → G α ∈ S θ := fun θ hθ α hα =>
    mem_succ.2 (.inl (mem_union.2 (.inr ((mem_bigU).2 ⟨α, hα, mem_succ.2 (.inr rfl)⟩))))
  -- the sequence of the stages
  let t : V → V := recV fun ξ g => succ α₀ ∪ bigU ξ fun η => S (app g η)
  have ht : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => t (f c) := fun hf => by prove_def
  have ht0 : ∀ ξ, t ξ = succ α₀ ∪ bigU ξ fun η => S (t η) := fun ξ => by
    have h := recV_eq (H := fun ξ g => succ α₀ ∪ bigU ξ fun η => S (app g η)) ξ
    refine h.trans (congrArg _ (bigU_congr fun η hη => ?_))
    rw [app_lam hη (by prove_def)]
  have hmt : ∀ ξ z, z ∈ t ξ ↔ z ∈ succ α₀ ∨ ∃ η, η ∈ ξ ∧ z ∈ S (t η) := fun ξ z => by
    rw [ht0, mem_union, mem_bigU]
  have hto : ∀ ξ, IsOrd ξ → IsOrd (t ξ) := fun ξ hξ => by
    refine IsOrd.induction (P := fun ξ => IsOrd (t ξ)) (fun ξ _ ih => ?_) hξ
    rw [ht0]
    exact hα₀.succ.union (isOrd_sUnion fun α hα => by
      obtain ⟨β, hβ, rfl⟩ := (mem_repl).1 hα
      exact hSo _ (ih β hβ))
  have hΘmem : ∀ z, z ∈ bigU δ t ↔ ∃ ξ, ξ ∈ δ ∧ z ∈ t ξ := fun z => mem_bigU (ht (.var 0))
  have hΘo : IsOrd (bigU δ t) := isOrd_sUnion fun α hα => by
    obtain ⟨β, hβ, rfl⟩ := (mem_repl (ht (.var 0))).1 hα
    exact hto _ (hδ.1.1.mem hβ)
  have htS : ∀ ξ, ξ ∈ δ → ∀ z, z ∈ S (t ξ) → z ∈ bigU δ t := fun ξ hξ z hz =>
    (hΘmem z).2 ⟨succ ξ, hδ.1.2.2 ξ hξ, (hmt _ _).2 (.inr ⟨ξ, mem_succ.2 (.inr rfl), hz⟩)⟩
  have hα₀Θ : α₀ ∈ bigU δ t := by
    obtain ⟨ξ, hξ⟩ := hδ.1.2.1
    exact (hΘmem _).2 ⟨ξ, hξ, (hmt _ _).2 (.inl (mem_succ.2 (.inr rfl)))⟩
  have hLim : IsLim (bigU δ t) := ⟨hΘo, ⟨_, hα₀Θ⟩, fun α hα => by
    obtain ⟨ξ, hξ, h⟩ := (hΘmem α).1 hα
    have h1 := hto ξ (hδ.1.1.mem hξ)
    refine htS ξ hξ _ ((h1.mem h).succ.mem_of_subset_of_mem (hSo _ h1) (fun z hz => ?_) (hS1 _ h1))
    rcases mem_succ.1 hz with hz | rfl
    · exact h1.trans hz h
    · exact h⟩
  refine ⟨bigU δ t, hLim, hα₀Θ, fun α hα => ?_, fun s hs hsz => ?_⟩
  · obtain ⟨ξ, hξ, h⟩ := (hΘmem α).1 hα
    exact htS ξ hξ _ (hS2 _ (hto ξ (hδ.1.1.mem hξ)) α h)
  · obtain ⟨γ, hγ, f, hf, hfi⟩ := hsz
    -- a bound for the stages at which the elements of `s` appear
    let R : V → V → Prop := fun ν ξ => ∃ z, z ∈ s ∧ app f z = ν ∧ rk z ∈ t ξ
    have hR : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
      fun hf hg => by prove_def
    have h0 : ∃ ξ, ξ ∈ δ := hδ.1.2.1
    have hstage : ∀ z, z ∈ s → ∃ ξ, ξ ∈ δ ∧ rk z ∈ t ξ := fun z hz =>
      (hΘmem _).1 ((mem_Vs hΘo).1 (hs z hz))
    have hl : ∀ ν, lst (R ν) ∈ δ := fun ν => by
      by_cases h : ∃ ξ, IsOrd ξ ∧ R ν ξ
      · obtain ⟨ξ, -, z, hz, hzν, -⟩ := h
        obtain ⟨ξ', h1, h2⟩ := hstage z hz
        have h3 : lst (R ν) ⊆ ξ' := lst_subset (hδ.1.1.mem h1) ⟨z, hz, hzν, h2⟩
        exact (isOrd_lst _).mem_of_subset_of_mem hδ.1.1 h3 h1
      · rcases lst_eq_iff.1 (rfl : lst (R ν) = lst (R ν)) with h' | ⟨-, h'⟩
        · exact (h ⟨_, h'.1, h'.2.1⟩).elim
        · rw [h']
          obtain ⟨ξ, hξ⟩ := h0
          exact isOrd_empty.mem_of_subset_of_mem hδ.1.1 (fun z hz => (notMem_empty z hz).elim) hξ
    obtain ⟨β, hβ, hb⟩ := hδ.2 γ hγ (lam γ fun ν => lst (R ν))
      ((isFn_lam _).isFunc fun ν hν => by rw [app_lam hν]; exact hl ν)
    have hmono : ∀ ξ, ξ ∈ β → t ξ ⊆ t β := fun ξ hξ z hz => by
      rcases (hmt ξ z).1 hz with h | ⟨η, hη, h⟩
      · exact (hmt β z).2 (.inl h)
      · exact (hmt β z).2 (.inr ⟨η, (hδ.1.1.mem hβ).trans hη hξ, h⟩)
    have hsβ : ∀ z, z ∈ s → rk z ∈ t β := fun z hz => by
      obtain ⟨ξ, hξ, h1⟩ := hstage z hz
      have hν : app f z ∈ γ := hf.app_mem hz
      have h2 := hb _ hν
      rw [app_lam hν] at h2
      obtain ⟨-, ⟨w, hw, hwz, h3⟩, -⟩ := lst_spec (P := R (app f z)) (hδ.1.1.mem hξ) ⟨z, hz, rfl, h1⟩
      obtain rfl := hfi w z hw hz hwz
      exact hmono _ h2 _ h3
    refine (mem_Vs hΘo).2 (htS β hβ _ ?_)
    have hβo := hto β (hδ.1.1.mem hβ)
    exact (isOrd_rk s).mem_of_subset_of_mem (hSo _ hβo) (rk_subset hβo hsβ) (hS1 _ hβo)

/-- **The reflection principle**, for finitely many formulas. -/
theorem exists_reflects {δ α₀ : V} (hδ : IsReg δ) (hα₀ : IsOrd α₀)
    (l : List (Σ n, L.BoundedFormula Empty n)) : ∃ Θ, IsLim Θ ∧ α₀ ∈ Θ ∧
      (∀ s, s ⊆ Vs Θ → SizeLt s δ → s ∈ Vs Θ) ∧ ∀ φ, φ ∈ l → Reflects φ.2 Θ := by
  have : ∃ G : V → V, (DT fun c : Fin 1 → V => G (c 0)) ∧ (∀ α : V, IsOrd α → IsOrd (G α)) ∧
      ∀ Θ : V, IsLim Θ → (∀ α, α ∈ Θ → G α ∈ Θ) → ∀ φ, φ ∈ l → Reflects φ.2 Θ := by
    induction l with
    | nil => exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ φ h => by simp at h⟩
    | cons φ l ih =>
      obtain ⟨G, hG, hGo, h1⟩ := ih
      obtain ⟨H, hH, hHo, h2⟩ := exists_reflecting_op (V := V) φ.2
      have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
        hG.subst (t := fun _ => _) fun _ => hf
      have hH' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => H (f c) := fun hf =>
        hH.subst (t := fun _ => _) fun _ => hf
      refine ⟨fun α => G α ∪ H α, by prove_def, fun α hα => (hGo α hα).union (hHo α hα),
        fun Θ hΘ hcl χ hχ => ?_⟩
      have k1 : ∀ α, α ∈ Θ → G α ∈ Θ := fun α hα => (hGo α (hΘ.1.mem hα)).mem_of_subset_of_mem hΘ.1
        (fun z hz => mem_union.2 (.inl hz)) (hcl α hα)
      have k2 : ∀ α, α ∈ Θ → H α ∈ Θ := fun α hα => (hHo α (hΘ.1.mem hα)).mem_of_subset_of_mem hΘ.1
        (fun z hz => mem_union.2 (.inr hz)) (hcl α hα)
      rcases List.mem_cons.1 hχ with rfl | hχ
      · exact h2 Θ hΘ k2
      · exact h1 Θ hΘ k1 χ hχ
  obtain ⟨G, hG, hGo, h⟩ := this
  obtain ⟨Θ, h1, h2, h3, h4⟩ := exists_closed_stage hδ hα₀ hG hGo
  exact ⟨Θ, h1, h2, h4, h Θ h1 h3⟩

end Z

end SetModel
