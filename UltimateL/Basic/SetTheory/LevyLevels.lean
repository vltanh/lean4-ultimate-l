module

public import UltimateL.Basic.SetTheory.Constructible
public import UltimateL.Basic.SetTheory.ConstructibleCodes
public import UltimateL.Basic.SetTheory.Delta0Embeddings

/-!
# Σ₁ functions and the levels of the constructible hierarchy

A calculus for `Σ₁` definitions that are uniform in all models of ZF, on top of the classes `D0` and `S1` of
`UltimateL.Basic.SetTheory.Levy`.

* `S1.and`, `S1.or`, `S1.ex` and `S1.ball`: the closure properties of `Σ₁` relations. Bounded quantifiers are moved into the `Δ₀` part by collection.
* `S1T f`: one `Σ₁` formula defines the graph of `f`. `D1 P`: one `Σ₁` formula defines `P`, and one defines its negation.
* `prove_s1` proves goals of the form `D1 P` and `S1T f`.
* `S1T.recV`, `S1T.recT`: recursion on membership, and along the transitive closure, preserves the class.
* `S1T.Sat`, `S1T.PDef`, `S1T.Lv`: satisfaction in a set, the definable subsets and the levels of the constructible hierarchy.
* `S1.exists_rIn`: a `Σ₁` relation that is true in a transitive set is true in the universe, and it is true in the transitive sets that contain a witness.
* `D0.rIn`: truth of a formula in a set is `Δ₀`, with the set as a parameter.
* `P1` and `S2`: the classes of the relations given by one `Π₁`, and by one `Σ₂`, formula. `S2.eq_Vs`: the relation `v = V_γ`, for `γ` a limit ordinal, is in the second one.

References: Jech, *Set Theory*, Chapter 12 and Section 13; Devlin, *Constructibility*, Chapter I.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {n : ℕ}

/-! ### Closure properties of `Σ₁` relations -/

/-- Renaming of the variables of a `Δ₀` predicate. -/
theorem D0.rename {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : D0 P) : ∀ {m : ℕ} (g : Fin n → Fin m), D0 fun A (c : Fin m → A) => P A (c ∘ g) := by
  obtain ⟨φ, hφ, h⟩ := h
  suffices H : ∀ {n : ℕ} {φ : L.BoundedFormula Empty n}, IsDelta0 φ → ∀ {m : ℕ} (g : Fin n → Fin m), D0 fun A (c : Fin m → A) => φ.Realize Empty.elim (c ∘ g) from
    fun {_} g => (H hφ g).congr fun A c => h A _
  intro n φ hφ
  have ht : ∀ {n m : ℕ} (t : L.Term (Empty ⊕ Fin n)) (g : Fin n → Fin m), Vr fun (A : ZModel.{u}) (c : Fin m → A) => t.realize (Sum.elim Empty.elim (c ∘ g)) := fun t g => by
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact ⟨g i, fun _ _ => rfl⟩
    | func f _ => exact f.elim
  induction hφ with
  | falsum => exact fun g => ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩
  | equal s t => exact fun g => (D0.eq (ht s g) (ht t g)).congr fun _ _ => Iff.rfl
  | mem s t => exact fun g => (D0.mem (ht s g) (ht t g)).congr fun _ _ => by simp
  | imp _ _ ih₁ ih₂ => exact fun g => ((ih₁ g).imp (ih₂ g)).congr fun _ _ => Iff.rfl
  | @ball n i φ _ ih =>
    intro m g
    refine (D0.ball (P := fun A c x => φ.Realize Empty.elim (Fin.snoc (c ∘ g) x)) (f := fun A c => c (g i)) ⟨g i, fun _ _ => rfl⟩ ?_).congr fun A c => ?_
    · refine (ih (Fin.snoc (fun i => (g i).castSucc) (Fin.last m))).congr fun A c => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init_def]
    · rw [BoundedFormula.realize_all]
      refine forall_congr' fun x => ?_
      rw [BoundedFormula.realize_imp]
      simp

namespace S1

variable {P Q : ∀ A : ZModel.{u}, (Fin n → A) → Prop}

theorem congr (h : S1 P) (h1 : ∀ A c, Q A c ↔ P A c) : S1 Q :=
  let ⟨φ, hφ, h⟩ := h; ⟨φ, hφ, fun A c => (h1 A c).trans (h A c)⟩

/-- A `Σ₁` relation is given by a `Δ₀` relation and one unbounded quantifier. -/
theorem exists_d0 (h : S1 P) : ∃ Q : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop, (D0 fun A (c : Fin (n + 1) → A) => Q A (Fin.init c) (c (Fin.last n))) ∧ ∀ A c, P A c ↔ ∃ t, Q A c t := by
  obtain ⟨φ, hφ, h⟩ := h
  suffices H : ∃ Q : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop, (D0 fun A (c : Fin (n + 1) → A) => Q A (Fin.init c) (c (Fin.last n))) ∧ ∀ A c, φ.Realize Empty.elim c ↔ ∃ t, Q A c t from
    let ⟨Q, hQ, h'⟩ := H; ⟨Q, hQ, fun A c => (h A c).trans (h' A c)⟩
  clear h
  induction hφ with
  | @delta0 n φ hφ => exact ⟨fun A c _ => φ.Realize Empty.elim c, D0.rename ⟨φ, hφ, fun _ _ => Iff.rfl⟩ Fin.castSucc, fun A c => ⟨fun h => ⟨∅, h⟩, fun ⟨_, h⟩ => h⟩⟩
  | @ex n φ _ ih =>
    obtain ⟨Q, hQ, h⟩ := ih (P := fun _ _ => True)
    refine ⟨fun A c t => ∃ x, x ∈ t ∧ ∃ y, y ∈ t ∧ Q A (Fin.snoc c x) y, ?_, fun A c => ?_⟩
    · refine D0.bex ⟨_, fun _ _ => rfl⟩ (D0.bex ⟨_, fun _ _ => rfl⟩ ?_)
      refine (D0.rename hQ (Fin.snoc (Fin.snoc (fun i => i.castSucc.castSucc.castSucc) (Fin.last (n + 1)).castSucc : Fin (n + 1) → Fin (n + 3)) (Fin.last (n + 2)))).congr fun A c => ?_
      refine iff_of_eq (congrArg₂ _ (funext fun i => ?_) (by simp))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init_def]
    · rw [BoundedFormula.realize_ex]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := (h A _).1 hx
        exact ⟨upair x y, x, by simp, y, by simp, hy⟩
      · rintro ⟨t, x, -, y, -, hy⟩; exact ⟨x, (h A _).2 ⟨y, hy⟩⟩

/-- `P` is given by a `Δ₀` relation `Q` and one unbounded quantifier. -/
theorem of_ex {Q : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hQ : D0 fun A (c : Fin (n + 1) → A) => Q A (Fin.init c) (c (Fin.last n))) (h : ∀ A c, P A c ↔ ∃ t, Q A c t) : S1 P :=
  (S1.ex (.of_d0 hQ)).congr h

/-- A `Δ₀` relation between parameters and one more element, at some of the variables. -/
theorem _root_.SetModel.D0.closed₁ {Q : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hQ : D0 fun A (c : Fin (n + 1) → A) => Q A (Fin.init c) (c (Fin.last n))) {m : ℕ}
    (r : Fin n → Fin m) (j : Fin m) : D0 fun A (c : Fin m → A) => Q A (fun i => c (r i)) (c j) :=
  (hQ.rename (Fin.snoc r j)).congr fun A c => by simp [Fin.init_def]

theorem rename (h : S1 P) {m : ℕ} (g : Fin n → Fin m) : S1 fun A (c : Fin m → A) => P A (c ∘ g) := by
  obtain ⟨Q, hQ, h⟩ := h.exists_d0
  exact of_ex (Q := fun A c t => Q A (c ∘ g) t) (hQ.closed₁ (fun i => (g i).castSucc) (Fin.last m)) fun A c => h A _

theorem and (h : S1 P) (h' : S1 Q) : S1 fun A c => P A c ∧ Q A c := by
  obtain ⟨R, hR, h⟩ := h.exists_d0
  obtain ⟨R', hR', h'⟩ := h'.exists_d0
  refine of_ex (Q := fun A c t => (∃ x, x ∈ t ∧ R A c x) ∧ ∃ y, y ∈ t ∧ R' A c y) (.and (.bex ⟨_, fun _ _ => rfl⟩ (hR.closed₁ (fun i => i.castSucc.castSucc) (Fin.last (n + 1))))
    (.bex ⟨_, fun _ _ => rfl⟩ (hR'.closed₁ (fun i => i.castSucc.castSucc) (Fin.last (n + 1))))) fun A c => ?_
  rw [h, h']
  constructor
  · rintro ⟨⟨x, hx⟩, y, hy⟩; exact ⟨upair x y, ⟨x, by simp, hx⟩, y, by simp, hy⟩
  · rintro ⟨t, ⟨x, -, hx⟩, y, -, hy⟩; exact ⟨⟨x, hx⟩, y, hy⟩

theorem or (h : S1 P) (h' : S1 Q) : S1 fun A c => P A c ∨ Q A c := by
  obtain ⟨R, hR, h⟩ := h.exists_d0
  obtain ⟨R', hR', h'⟩ := h'.exists_d0
  refine of_ex (Q := fun A c t => R A c t ∨ R' A c t) (.or hR hR') fun A c => ?_
  rw [h, h', exists_or]

/-- Bounded quantifiers can be moved into the `Δ₀` part, by collection. -/
theorem ball {f : ∀ A : ZModel.{u}, (Fin n → A) → A} {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : Vr f)
    (h : S1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : S1 fun A c => ∀ x, x ∈ f A c → P A c x := by
  obtain ⟨Q, hQ, h⟩ := h.exists_d0
  have h1 : ∀ (A : ZModel.{u}) (c : Fin n → A) (x : A), P A c x ↔ ∃ t, Q A (Fin.snoc c x) t := fun A c x => by simpa using h A (Fin.snoc c x)
  refine of_ex (Q := fun A c t => ∀ x, x ∈ f A c → ∃ y, y ∈ t ∧ Q A (Fin.snoc c x) y) (.ball hf.init (.bex ⟨_, fun _ _ => rfl⟩ ?_)) fun A c => ?_
  · refine (hQ.closed₁ (Fin.snoc (fun i => i.castSucc.castSucc.castSucc) (Fin.last (n + 1)).castSucc) (Fin.last (n + 2))).congr fun A c => ?_
    refine iff_of_eq (congrArg₂ _ (funext fun i => ?_) rfl)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init_def]
  · constructor
    · intro h2
      have hd : DP fun d : Fin 2 → A => Q A (Fin.snoc c (d 0)) (d 1) := by
        have h3 := (UP.dp hQ.up A).subst (t := Fin.snoc (α := fun _ => (Fin 2 → A) → A) (Fin.snoc (α := fun _ => (Fin 2 → A) → A) (fun i _ => c i) fun d => d 0) fun d => d 1)
          (Fin.lastCases (by simpa using DT.var 1) fun i => Fin.lastCases (by simpa using DT.var 0) (fun i => by simpa using DT.const (c i)) i)
        refine h3.congr fun d => iff_of_eq (congrArg₂ _ (funext fun i => ?_) (by simp))
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init_def]
      exact exists_collection (F := fun x y => Q A (Fin.snoc c x) y) (f A c) (fun x hx => (h1 A c x).1 (h2 x hx)) hd
    · rintro ⟨t, ht⟩ x hx
      obtain ⟨y, -, hy⟩ := ht x hx
      exact (h1 A c x).2 ⟨y, hy⟩

end S1

/-! ### Σ₁ functions and Δ₁ relations -/

/-- One `Σ₁` formula defines the graph of `f` in all models. -/
def S1T (f : ∀ A : ZModel.{u}, (Fin n → A) → A) : Prop := S1 fun A (c : Fin (n + 1) → A) => c (Fin.last n) = f A (Fin.init c)

/-- One `Σ₁` formula defines `P` in all models, and one defines the negation of `P`. -/
structure D1 (P : ∀ A : ZModel.{u}, (Fin n → A) → Prop) : Prop where
  pos : S1 P
  neg : S1 fun A c => ¬ P A c

theorem S1.closed₁ {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hP : S1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) {m : ℕ}
    (r : Fin n → Fin m) (j : Fin m) : S1 fun A (c : Fin m → A) => P A (fun i => c (r i)) (c j) :=
  (hP.rename (Fin.snoc r j)).congr fun A c => by simp [Fin.init_def]

theorem S1.closed₂ {P : ∀ A : ZModel.{u}, (Fin n → A) → A → A → Prop}
    (hP : S1 fun A (c : Fin (n + 2) → A) => P A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) {m : ℕ}
    (r : Fin n → Fin m) (j k : Fin m) : S1 fun A (c : Fin m → A) => P A (fun i => c (r i)) (c j) (c k) :=
  (hP.rename (Fin.snoc (Fin.snoc r j : Fin (n + 1) → Fin m) k)).congr fun A c => by simp [Fin.init_def]

theorem S1.closed₃ {P : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A → Prop}
    (hP : S1 fun A (c : Fin (n + 3) → A) => P A (Fin.init (Fin.init (Fin.init c))) (Fin.init (Fin.init c) (Fin.last n)) (Fin.init c (Fin.last (n + 1))) (c (Fin.last (n + 2)))) {m : ℕ}
    (r : Fin n → Fin m) (j k l : Fin m) : S1 fun A (c : Fin m → A) => P A (fun i => c (r i)) (c j) (c k) (c l) :=
  (hP.rename (Fin.snoc (Fin.snoc (Fin.snoc r j : Fin (n + 1) → Fin m) k : Fin (n + 2) → Fin m) l)).congr fun A c => by simp [Fin.init_def]

theorem S1T.of_d0 {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (h : D0 fun A (c : Fin (n + 1) → A) => c (Fin.last n) = f A (Fin.init c)) : S1T f := S1.of_d0 h

/-- A `Σ₁` relation is given by one formula in all models. -/
theorem S1.up {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : S1 P) : UP P := let ⟨φ, _, h⟩ := h; ⟨φ, h⟩

/-- A `Σ₁` function is given by one formula in all models. -/
theorem S1T.ut {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (h : S1T f) : UT f := S1.up h

/-- A `Σ₁` function of parameters and one more variable is definable in each model. -/
theorem S1T.dt₁ {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A} (hF : S1T fun A (c : Fin (n + 1) → A) => F A (Fin.init c) (c (Fin.last n))) (A : ZModel.{u}) (c : Fin n → A) :
    DT fun d : Fin 1 → A => F A c (d 0) := (hF.ut.dt A).closed₁ (fun i => .const (c i)) (.var 0)

/-- A `Σ₁` function of parameters and two more variables is definable in each model. -/
theorem S1T.dt₂ {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A} (hF : S1T fun A (c : Fin (n + 2) → A) => F A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))))
    (A : ZModel.{u}) (c : Fin n → A) : DT fun d : Fin 2 → A => F A c (d 0) (d 1) := (hF.ut.dt A).closed₂ (fun i => .const (c i)) (.var 0) (.var 1)

theorem S1T.var (i : Fin n) : S1T fun (A : ZModel.{u}) (c : Fin n → A) => c i := .of_d0 (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)

theorem S1T.rename {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) {m : ℕ} (r : Fin n → Fin m) : S1T fun A (c : Fin m → A) => f A (fun i => c (r i)) :=
  S1.closed₁ (P := fun A c y => y = f A c) hf (fun i => (r i).castSucc) (Fin.last m)

theorem S1T.comp_init {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) : S1T fun A (c : Fin (n + 1) → A) => f A (Fin.init c) := hf.rename Fin.castSucc

/-- Substitution of a `Σ₁` function in a `Σ₁` relation. -/
theorem S1.inst {f : ∀ A : ZModel.{u}, (Fin n → A) → A} {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : S1T f)
    (h : S1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : S1 fun A c => P A c (f A c) :=
  (S1.ex (P := fun A c y => y = f A c ∧ P A c y) (S1.and hf h)).congr fun _ _ => by simp

namespace D1

variable {P Q : ∀ A : ZModel.{u}, (Fin n → A) → Prop} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem of_d0 (h : D0 P) : D1 P := ⟨.of_d0 h, .of_d0 h.not⟩

theorem congr (h : D1 P) (h1 : ∀ A c, Q A c ↔ P A c) : D1 Q := ⟨h.pos.congr h1, h.neg.congr fun A c => not_congr (h1 A c)⟩

theorem not (h : D1 P) : D1 fun A c => ¬ P A c := ⟨h.neg, h.pos.congr fun _ _ => not_not⟩

theorem and (h : D1 P) (h' : D1 Q) : D1 fun A c => P A c ∧ Q A c := ⟨h.pos.and h'.pos, (h.neg.or h'.neg).congr fun _ _ => by tauto⟩

theorem or (h : D1 P) (h' : D1 Q) : D1 fun A c => P A c ∨ Q A c := ⟨h.pos.or h'.pos, (h.neg.and h'.neg).congr fun _ _ => by tauto⟩

theorem imp (h : D1 P) (h' : D1 Q) : D1 fun A c => P A c → Q A c := (h.not.or h').congr fun _ _ => by tauto

theorem iff (h : D1 P) (h' : D1 Q) : D1 fun A c => P A c ↔ Q A c := ((h.imp h').and (h'.imp h)).congr fun _ _ => by tauto

theorem inst {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : S1T f) (h : D1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : D1 fun A c => P A c (f A c) :=
  ⟨h.pos.inst hf, S1.inst (P := fun A c y => ¬ P A c y) hf h.neg⟩

theorem mem (hf : S1T f) (hg : S1T g) : D1 fun A c => f A c ∈ g A c :=
  inst (P := fun A c x => x ∈ g A c) hf (inst (P := fun A (c : Fin (n + 1) → A) y => c (Fin.last n) ∈ y) hg.comp_init (.of_d0 (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))

theorem eq (hf : S1T f) (hg : S1T g) : D1 fun A c => f A c = g A c :=
  inst (P := fun A c x => x = g A c) hf (inst (P := fun A (c : Fin (n + 1) → A) y => c (Fin.last n) = y) hg.comp_init (.of_d0 (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))

theorem ball {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : S1T f) (h : D1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) :
    D1 fun A c => ∀ x, x ∈ f A c → P A c x := by
  constructor
  · exact S1.inst (P := fun A c a => ∀ x, x ∈ a → P A c x) hf (S1.ball ⟨_, fun _ _ => rfl⟩ (h.pos.closed₁ (fun i => i.castSucc.castSucc) (Fin.last (n + 1))))
  · exact (S1.ex (P := fun A c x => x ∈ f A c ∧ ¬ P A c x) ((mem (.var _) hf.comp_init).pos.and h.neg)).congr fun _ _ => by simp

theorem bex {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : S1T f) (h : D1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) :
    D1 fun A c => ∃ x, x ∈ f A c ∧ P A c x := (ball (P := fun A c x => ¬ P A c x) hf h.not).not.congr fun _ _ => by simp

theorem closed₁ {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hP : D1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) {m : ℕ}
    (r : Fin n → Fin m) (j : Fin m) : D1 fun A (c : Fin m → A) => P A (fun i => c (r i)) (c j) := ⟨hP.pos.closed₁ r j, S1.closed₁ (P := fun A c x => ¬ P A c x) hP.neg r j⟩

end D1

namespace S1T

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

/-- Substitution in a function of parameters and one more variable. -/
theorem closed₁ {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A} (hF : S1T fun A (c : Fin (n + 1) → A) => F A (Fin.init c) (c (Fin.last n))) {m : ℕ} (r : Fin n → Fin m)
    {g : ∀ A : ZModel.{u}, (Fin m → A) → A} (hg : S1T g) : S1T fun A c => F A (fun i => c (r i)) (g A c) := by
  refine S1.inst (P := fun A c x => c (Fin.last m) = F A (fun i => c (r i).castSucc) x) hg.comp_init ?_
  exact S1.closed₂ (P := fun A c x y => y = F A c x) hF (fun i => (r i).castSucc.castSucc) (Fin.last (m + 1)) (Fin.last m).castSucc

/-- Substitution in a function of parameters and two more variables. -/
theorem closed₂ {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A} (hF : S1T fun A (c : Fin (n + 2) → A) => F A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))))
    {m : ℕ} (r : Fin n → Fin m) {g h : ∀ A : ZModel.{u}, (Fin m → A) → A} (hg : S1T g) (hh : S1T h) : S1T fun A c => F A (fun i => c (r i)) (g A c) (h A c) := by
  refine S1.inst (P := fun A c x => c (Fin.last m) = F A (fun i => c (r i).castSucc) x (h A (Fin.init c))) hg.comp_init ?_
  refine S1.inst (P := fun A c x => c (Fin.last m).castSucc = F A (fun i => c (r i).castSucc.castSucc) (c (Fin.last (m + 1))) x) hh.comp_init.comp_init ?_
  exact S1.closed₃ (P := fun A c x y z => z = F A c x y) hF (fun i => (r i).castSucc.castSucc.castSucc) (Fin.last (m + 1)).castSucc (Fin.last (m + 2)) (Fin.last m).castSucc.castSucc

/-- Substitution in a function whose graph is `Δ₀`. -/
theorem comp₁ {F : ∀ A : ZModel.{u}, A → A} (hF : D0 fun A (c : Fin 2 → A) => c 1 = F A (c 0)) (hf : S1T f) : S1T fun A c => F A (f A c) := by
  refine S1.inst (P := fun A c x => c (Fin.last n) = F A x) hf.comp_init (.of_d0 ?_)
  exact (hF.rename ![Fin.last (n + 1), (Fin.last n).castSucc]).congr fun _ _ => Iff.rfl

theorem comp₂ {F : ∀ A : ZModel.{u}, A → A → A} (hF : D0 fun A (c : Fin 3 → A) => c 2 = F A (c 0) (c 1)) (hf : S1T f) (hg : S1T g) : S1T fun A c => F A (f A c) (g A c) := by
  refine S1.inst (P := fun A c x => c (Fin.last n) = F A x (g A (Fin.init c))) hf.comp_init ?_
  refine S1.inst (P := fun A c x => c (Fin.last n).castSucc = F A (c (Fin.last (n + 1))) x) hg.comp_init.comp_init (.of_d0 ?_)
  exact (hF.rename ![(Fin.last (n + 1)).castSucc, Fin.last (n + 2), (Fin.last n).castSucc.castSucc]).congr fun _ _ => Iff.rfl

end S1T

/-- Substitution of `Σ₁` functions for all variables of a `Σ₁` relation. -/
theorem S1.comp {m : ℕ} {P : ∀ A : ZModel.{u}, (Fin m → A) → Prop} (h : S1 P) {θ : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A} (hθ : ∀ i, S1T (θ i)) :
    S1 fun A c => P A fun i => θ i A c := by
  suffices H : ∀ (m : ℕ) (Q : ∀ A : ZModel.{u}, (Fin n → A) → (Fin m → A) → Prop), (S1 fun A (c : Fin (n + m) → A) => Q A (fun i => c (Fin.castAdd m i)) (fun i => c (Fin.natAdd n i))) →
      ∀ θ : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A, (∀ i, S1T (θ i)) → S1 fun A c => Q A c fun i => θ i A c from
    H m (fun A _ d => P A d) (h.rename (Fin.natAdd n)) θ hθ
  clear h hθ θ P m
  intro m
  induction m with
  | zero => intro Q h θ _; exact h.congr fun A c => by rw [show (fun i => θ i A c) = fun i => c (Fin.natAdd n i) from funext fun i => i.elim0]; rfl
  | succ m ih =>
    intro Q h θ hθ
    refine (ih (fun A c d => Q A c (Fin.snoc d (θ (Fin.last m) A c))) ?_ (fun i => θ i.castSucc) fun i => hθ _).congr fun A c => ?_
    · refine S1.inst (P := fun A (c : Fin (n + m) → A) y => Q A (fun i => c (Fin.castAdd m i)) (Fin.snoc (fun i => c (Fin.natAdd n i)) y)) ((hθ (Fin.last m)).rename (Fin.castAdd m)) ?_
      refine h.congr fun A c => ?_
      rw [show (Fin.snoc (fun i => Fin.init c (Fin.natAdd n i)) (c (Fin.last (n + m))) : Fin (m + 1) → A) = fun i => c (Fin.natAdd n i) from
        funext fun i => Fin.lastCases (by simp) (fun i => by simp [Fin.init]) i]
      rfl
    · rw [show (Fin.snoc (fun i => θ i.castSucc A c) (θ (Fin.last m) A c) : Fin (m + 1) → A) = fun i => θ i A c from
        funext fun i => Fin.lastCases (by simp) (fun i => by simp) i]

/-- Substitution of `Σ₁` functions for all variables of a `Δ₁` relation. -/
theorem D1.comp {m : ℕ} {P : ∀ A : ZModel.{u}, (Fin m → A) → Prop} (h : D1 P) {θ : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A} (hθ : ∀ i, S1T (θ i)) :
    D1 fun A c => P A fun i => θ i A c := ⟨h.pos.comp hθ, h.neg.comp hθ⟩

/-- The extensible list of rules of `prove_s1`. -/
syntax "s1_step" : tactic

/-- Proves goals `D1 P` and `S1T f`: that `Σ₁` formulas define a relation and its negation, or the graph of a function, in all models of ZF. -/
macro "prove_s1" : tactic => `(tactic| ((repeat' s1_step); done))

macro_rules | `(tactic| s1_step) => `(tactic| dsimp only [Fin.init])
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.eq ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.mem ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.imp ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.not ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.iff ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.or ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.and ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.bex ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.ball ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| assumption)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible exact S1T.var _)

/-! ### Operations on sets -/

section Terms

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem S1T.empty : S1T fun A (_ : Fin n → A) => (∅ : A) :=
  .of_d0 ((D0.isEmpty ⟨Fin.last n, fun _ _ => rfl⟩).congr fun _ c => ⟨fun h x => by rw [show c (Fin.last n) = ∅ from h]; exact notMem_empty x,
    fun h => SetModel.ext fun x => iff_of_false (h x) (notMem_empty x)⟩)

theorem S1T.omega : S1T fun A (_ : Fin n → A) => (SetModel.omega : A) := .of_d0 (D0.isOmega ⟨Fin.last n, fun _ _ => rfl⟩)

theorem S1T.succ (hf : S1T f) : S1T fun A c => succ (f A c) := .comp₁ (F := fun _ x => SetModel.succ x) (.isSucc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) hf

theorem S1T.upair (hf : S1T f) (hg : S1T g) : S1T fun A c => upair (f A c) (g A c) :=
  .comp₂ (F := fun _ x y => SetModel.upair x y) (.isUpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) hf hg

theorem S1T.opair (hf : S1T f) (hg : S1T g) : S1T fun A c => opair (f A c) (g A c) :=
  .comp₂ (F := fun _ x y => SetModel.opair x y) (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) hf hg

theorem S1T.app (hf : S1T f) (hg : S1T g) : S1T fun A c => app (f A c) (g A c) :=
  .comp₂ (F := fun _ x y => SetModel.app x y) (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) hf hg

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible exact S1T.empty)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible exact S1T.omega)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.succ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.upair ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.opair ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.app ?_ ?_)

/-- A function is `Σ₁` if its graph is given by a relation of this kind. -/
theorem S1T.of_graph {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hP : D1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n)))
    (h : ∀ (A : ZModel.{u}) (c : Fin n → A) (y : A), y = f A c ↔ P A c y) : S1T f := hP.pos.congr fun A _ => h A _ _

theorem S1T.congr (hf : S1T f) (h : ∀ A c, g A c = f A c) : S1T g := S1.congr hf fun A c => by rw [h]

theorem S1T.union (hf : S1T f) (hg : S1T g) : S1T fun A c => f A c ∪ g A c := by
  have hf' := hf.comp_init
  have hg' := hg.comp_init
  refine .of_graph (P := fun A c y => (∀ x, x ∈ y → x ∈ f A c ∨ x ∈ g A c) ∧ (∀ x, x ∈ f A c → x ∈ y) ∧ ∀ x, x ∈ g A c → x ∈ y) ?_ fun A c y => ?_
  · have hf'' := hf'.comp_init
    have hg'' := hg'.comp_init
    prove_s1
  · constructor
    · rintro rfl; exact ⟨fun x hx => mem_union.1 hx, fun x hx => mem_union.2 (.inl hx), fun x hx => mem_union.2 (.inr hx)⟩
    · exact fun h => SetModel.ext fun x => ⟨fun hx => mem_union.2 (h.1 x hx), fun hx => (mem_union.1 hx).elim (h.2.1 x) (h.2.2 x)⟩

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.union ?_ ?_)

theorem S1T.bigU {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A} (hf : S1T f) (hF : S1T fun A (c : Fin (n + 1) → A) => F A (Fin.init c) (c (Fin.last n))) :
    S1T fun A c => bigU (f A c) (F A c) := by
  refine .of_graph (P := fun A c y => (∀ x, x ∈ y → ∃ a, a ∈ f A c ∧ x ∈ F A c a) ∧ ∀ a, a ∈ f A c → ∀ x, x ∈ F A c a → x ∈ y) ?_ fun A c y => ?_
  · have h1 : S1T fun A (c : Fin (n + 2) → A) => F A (Fin.init (Fin.init c)) (c (Fin.last (n + 1))) := hF.closed₁ (fun i => i.castSucc.castSucc) (.var _)
    have h2 : S1T fun A (c : Fin (n + 3) → A) => F A (Fin.init (Fin.init (Fin.init c))) (c (Fin.last (n + 2))) := hF.closed₁ (fun i => i.castSucc.castSucc.castSucc) (.var _)
    have hf' := hf.comp_init
    have hf'' := hf'.comp_init
    prove_s1
  · have hd : DT fun d : Fin 1 → A => F A c (d 0)  := hF.dt₁ A c
    constructor
    · rintro rfl; exact ⟨fun x hx => (mem_bigU hd).1 hx, fun a ha x hx => (mem_bigU hd).2 ⟨a, ha, hx⟩⟩
    · exact fun h => SetModel.ext fun x => ⟨fun hx => (mem_bigU hd).2 (h.1 x hx), fun hx => let ⟨a, ha, h1⟩ := (mem_bigU hd).1 hx; h.2 a ha x h1⟩

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.bigU ?_ ?_)

/-- A `Δ₀` relation of three variables, at `Σ₁` functions. -/
theorem D1.comp₃ {R : ∀ A : ZModel.{u}, A → A → A → Prop} (hR : D0 fun A (c : Fin 3 → A) => R A (c 0) (c 1) (c 2)) (hf : S1T f) (hg : S1T g) (hh : S1T h) :
    D1 fun A c => R A (f A c) (g A c) (h A c) := (D1.of_d0 hR).comp (θ := ![f, g, h]) fun i => by fin_cases i <;> assumption

theorem D1.isFunc (hf : S1T f) (hg : S1T g) (hh : S1T h) : D1 fun A c => IsFunc (f A c) (g A c) (h A c) :=
  .comp₃ (R := fun _ x y z => IsFunc x y z) (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) hf hg hh

theorem D1.isFn (hf : S1T f) (hg : S1T g) : D1 fun A c => IsFn (f A c) (g A c) :=
  .comp₃ (R := fun _ x y _ => IsFn x y) (.isFn ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) hf hg hg


macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.isFunc ?_ ?_ ?_)
macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.isFn ?_ ?_)

theorem D1.subset (hf : S1T f) (hg : S1T g) : D1 fun A c => f A c ⊆ g A c := by
  have hg' := hg.comp_init
  exact D1.ball (P := fun A c x => x ∈ g A c) hf (by prove_s1)

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.subset ?_ ?_)

theorem D1.isTrans (hf : S1T f) : D1 fun A c => IsTrans (f A c) := by
  have hf' := hf.comp_init
  exact D1.ball (P := fun A c x => x ⊆ f A c) hf (by prove_s1)

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.isTrans ?_)

theorem D1.isOrd (hf : S1T f) : D1 fun A c => IsOrd (f A c) :=
  D1.and (D1.isTrans hf) (D1.ball (P := fun A c x => IsTrans x) hf (by prove_s1))

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.isOrd ?_)

theorem S1T.sep {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : S1T f) (hP : D1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) :
    S1T fun A c => sep (f A c) (P A c) := by
  refine .of_graph (P := fun A c y => (∀ x, x ∈ y → x ∈ f A c ∧ P A c x) ∧ ∀ x, x ∈ f A c → P A c x → x ∈ y) ?_ fun A c y => ?_
  · have h1 : D1 fun A (c : Fin (n + 2) → A) => P A (Fin.init (Fin.init c)) (c (Fin.last (n + 1))) := hP.closed₁ (fun i => i.castSucc.castSucc) (Fin.last (n + 1))
    have hf' := hf.comp_init
    have hf'' := hf'.comp_init
    prove_s1
  · have hd : DP fun d : Fin 1 → A => P A c (d 0) := by
      have h3 := (UP.dp hP.pos.up A).subst (t := Fin.snoc (α := fun _ => (Fin 1 → A) → A) (fun i _ => c i) fun d => d 0) (Fin.lastCases (by simpa using DT.var 0) fun i => by simpa using DT.const (c i))
      exact h3.congr fun d => by simp [Fin.init_def]
    constructor
    · rintro rfl; exact ⟨fun x hx => (mem_sep hd).1 hx, fun x hx h => (mem_sep hd).2 ⟨hx, h⟩⟩
    · exact fun h => SetModel.ext fun x => ⟨fun hx => (mem_sep hd).2 (h.1 x hx), fun hx => h.2 x ((mem_sep hd).1 hx).1 ((mem_sep hd).1 hx).2⟩

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.sep ?_ ?_)

theorem S1T.sUnion (hf : S1T f) : S1T fun A c => sUnion (f A c) :=
  S1T.congr (S1T.bigU (F := fun _ _ x => x) hf (.var _)) fun A c => SetModel.ext fun x => by rw [mem_sUnion, mem_bigU]

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.sUnion ?_)

theorem S1T.repl {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A} (hf : S1T f) (hF : S1T fun A (c : Fin (n + 1) → A) => F A (Fin.init c) (c (Fin.last n))) :
    S1T fun A c => repl (f A c) (F A c) :=
  (S1T.bigU (F := fun A c a => SetModel.upair (F A c a) (F A c a)) hf (.upair hF hF)).congr fun A c => by
    have hd := hF.dt₁ A c
    exact SetModel.ext fun x => by rw [mem_repl hd, mem_bigU (F := fun a => SetModel.upair (F A c a) (F A c a)) (.upair hd hd)]; simp

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.repl ?_ ?_)

theorem S1T.lam {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A} (hf : S1T f) (hF : S1T fun A (c : Fin (n + 1) → A) => F A (Fin.init c) (c (Fin.last n))) :
    S1T fun A c => lam (f A c) (F A c) := .repl (F := fun A c a => SetModel.opair a (F A c a)) hf (.opair (.var _) hF)

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.lam ?_ ?_)

/-- The domain of a relation. -/
theorem S1T.dom (hf : S1T f) : S1T fun A c => dom (f A c) := by
  have hf' := hf.comp_init
  have h : S1T fun A c => SetModel.sep (SetModel.sUnion (SetModel.sUnion (f A c))) fun a => ∃ b, b ∈ SetModel.sUnion (SetModel.sUnion (f A c)) ∧ SetModel.opair a b ∈ f A c := by
    have hf'' := hf'.comp_init
    prove_s1
  refine h.congr fun A c => SetModel.ext fun a => ?_
  rw [mem_dom, mem_sep]
  exact ⟨fun ⟨b, hb⟩ => ⟨mem_sUnion_sUnion_left hb, b, mem_sUnion_sUnion_right hb, hb⟩, fun ⟨_, b, _, hb⟩ => ⟨b, hb⟩⟩

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.dom ?_)

theorem S1T.snoc (hf : S1T f) (hg : S1T g) : S1T fun A c => snoc (f A c) (g A c) := by unfold SetModel.snoc; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.snoc ?_ ?_)

/-! ### Recursion -/

theorem S1T.recV {H : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A} (hH : S1T fun A (c : Fin (n + 2) → A) => H A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))))
    (hf : S1T f) : S1T fun A c => recV (H A c) (f A c) := by
  have h1 : S1 fun A (c : Fin (n + 1) → A) => ∀ p, p ∈ c (Fin.last n) → ∀ t, t ∈ p → ∀ a, a ∈ t → ∀ b, b ∈ t → p = SetModel.opair a b →
      ∃ g, (IsFn g a ∧ g ⊆ c (Fin.last n)) ∧ b = H A (Fin.init c) a g := by
    refine S1.ball ⟨_, fun _ _ => rfl⟩ (S1.ball ⟨_, fun _ _ => rfl⟩ (S1.ball ⟨_, fun _ _ => rfl⟩ (S1.ball ⟨_, fun _ _ => rfl⟩ ?_)))
    refine S1.congr (P := fun A c => ¬ c (Fin.last n).succ.castSucc.castSucc.castSucc = SetModel.opair (c (Fin.last (n + 3)).castSucc) (c (Fin.last (n + 4))) ∨ ∃ g, (IsFn g (c (Fin.last (n + 3)).castSucc) ∧
      g ⊆ c (Fin.last n).castSucc.castSucc.castSucc.castSucc) ∧ c (Fin.last (n + 4)) = H A (fun i => c i.castSucc.castSucc.castSucc.castSucc.castSucc) (c (Fin.last (n + 3)).castSucc) g)
      (.or (D1.pos (by prove_s1)) (.ex (.and (D1.pos (by prove_s1)) ?_))) fun A c => imp_iff_not_or
    exact S1.closed₃ (P := fun A c x y z => z = H A c x y) hH (fun i => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) (Fin.last (n + 3)).castSucc.castSucc (Fin.last (n + 5)) (Fin.last (n + 4)).castSucc
  have hf' := hf.comp_init.comp_init
  refine S1.congr (.ex (P := fun A (c : Fin (n + 1) → A) t => (∀ p, p ∈ t → ∀ u, u ∈ p → ∀ a, a ∈ u → ∀ b, b ∈ u → p = SetModel.opair a b →
      ∃ g, (IsFn g a ∧ g ⊆ t) ∧ b = H A (Fin.init c) a g) ∧ SetModel.opair (f A (Fin.init c)) (c (Fin.last n)) ∈ t) (.and ?_ (D1.pos (by prove_s1)))) fun A c => ?_
  · exact S1.closed₁ (P := fun A c t => ∀ p, p ∈ t → ∀ u, u ∈ p → ∀ a, a ∈ u → ∀ b, b ∈ u → p = SetModel.opair a b → ∃ g, (IsFn g a ∧ g ⊆ t) ∧ b = H A c a g)
      h1 (fun i => i.castSucc.castSucc) (Fin.last (n + 1))
  · rw [← recRel_iff (hH.dt₂ A _)]
    refine exists_congr fun t => and_congr_left fun _ => ⟨fun h p hp u hu a ha b hb hpe => ?_, fun h a b hab => ?_⟩
    · obtain ⟨g, h1, h2, h3⟩ := h a b (hpe ▸ hp); exact ⟨g, ⟨h1, h2⟩, h3⟩
    · obtain ⟨g, ⟨h1, h2⟩, h3⟩ := h _ hab (SetModel.upair a b) (by simp [SetModel.opair]) a (by simp) b (by simp) rfl; exact ⟨g, h1, h2, h3⟩

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.recV ?_ ?_)

theorem S1T.tc (hf : S1T f) : S1T fun A c => tc (f A c) := by unfold SetModel.tc; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.tc ?_)

theorem S1T.recU {H : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A} (hH : S1T fun A (c : Fin (n + 2) → A) => H A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))))
    (hf : S1T f) : S1T fun A c => recU (H A c) (f A c) := by
  have h1 : S1T fun A (c : Fin (n + 3) → A) => SetModel.bigU (c (Fin.last n).castSucc.castSucc) (SetModel.app (c (Fin.last (n + 1)).castSucc)) := by prove_s1
  have h2 := hH.closed₂ (fun i => i.castSucc.castSucc.castSucc) (S1T.var (Fin.last n).castSucc.castSucc) h1
  have h3 := hH.closed₂ (fun i => i.castSucc.castSucc.castSucc) (S1T.var (Fin.last (n + 2))) h1
  unfold SetModel.recU
  refine .bigU hf ?_
  refine .recV ?_ (.var _)
  have h4 : S1T fun A (c : Fin (n + 3) → A) => SetModel.bigU (c (Fin.last (n + 1)).castSucc) (SetModel.app (c (Fin.last (n + 2)))) := by prove_s1
  have h5 := hH.closed₂ (fun i => i.castSucc.castSucc.castSucc) (S1T.var (Fin.last (n + 1)).castSucc) h4
  prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.recU ?_ ?_)

theorem S1T.recT {H : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A} (hH : S1T fun A (c : Fin (n + 2) → A) => H A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))))
    (hf : S1T f) : S1T fun A c => recT (H A c) (f A c) := hH.closed₂ (fun i => i) hf (hH.recU hf)

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.recT ?_ ?_)

/-! ### Finite sequences and satisfaction -/

/-- The set of the finite sequences of elements of `M` is the only set of finite sequences of elements of `M` that contains `∅` and is closed under the extension by one term. -/
theorem eq_FinSeq_iff {V : Type u} [L.Structure V] [IsZF V] {M w : V} : w = SetModel.FinSeq M ↔
    (∀ s, s ∈ w → ∃ n, n ∈ (SetModel.omega : V) ∧ IsFunc s n M) ∧ ∅ ∈ w ∧ ∀ s, s ∈ w → ∀ x, x ∈ M → SetModel.snoc s x ∈ w := by
  constructor
  · rintro rfl; exact ⟨fun s hs => mem_FinSeq.1 hs, empty_mem_FinSeq M, fun s hs x hx => snoc_mem_FinSeq hs hx⟩
  · rintro ⟨h1, h2, h3⟩
    refine SetModel.ext fun s => ⟨fun hs => mem_FinSeq.2 (h1 s hs), fun hs => ?_⟩
    obtain ⟨m, hm, hs⟩ := mem_FinSeq.1 hs
    refine omega_induction (P := fun m => ∀ s, IsFunc s m M → s ∈ w) (by prove_def) (fun s hs => ?_) (fun k _ ih s hs => ?_) hm s hs
    · rwa [show s = ∅ from eq_empty_iff.2 fun p hp => let ⟨a, _, ha, _⟩ := mem_prod.1 (hs.1 p hp); notMem_empty a ha]
    · have hs' : ∀ i, i ∈ k → SetModel.app s i ∈ M := fun i hi => hs.app_mem (mem_succ.2 (.inl hi))
      have hk := hs.app_mem (mem_succ.2 (.inr rfl))
      have ht : IsFunc (lam k fun i => SetModel.app s i) k M := (isFn_lam k).isFunc fun i hi => by rw [app_lam hi]; exact hs' i hi
      have h := h3 _ (ih _ ht) _ hk
      rwa [show SetModel.snoc (lam k fun i => SetModel.app s i) (SetModel.app s k) = s from ?_] at h
      refine IsFunc.ext (isFunc_snoc ht hk) hs fun i hi => ?_
      rcases mem_succ.1 hi with hi | rfl
      · rw [app_snoc_of_mem ht hk hi, app_lam hi]
      · exact app_snoc_last ht hk

theorem S1T.FinSeq (hf : S1T f) : S1T fun A c => FinSeq (f A c) := by
  have hf1 := hf.comp_init
  refine .of_graph (P := fun A c w => (∀ s, s ∈ w → ∃ n, n ∈ (SetModel.omega : A) ∧ IsFunc s n (f A c)) ∧ ∅ ∈ w ∧ ∀ s, s ∈ w → ∀ x, x ∈ f A c → SetModel.snoc s x ∈ w) ?_ fun A c w => eq_FinSeq_iff
  have hf2 := hf1.comp_init
  have hf3 := hf2.comp_init
  prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.FinSeq ?_)

theorem D1.satStep (hf : S1T f) (hg : S1T g) (hh : S1T h) {k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hk : S1T k) : D1 fun A c => SatStep (f A c) (g A c) (h A c) (k A c) := by
  have hf1 := hf.comp_init
  have hg1 := hg.comp_init
  have hh1 := hh.comp_init
  have hk1 := hk.comp_init
  have hg2 := hg1.comp_init
  have hh2 := hh1.comp_init
  have hk2 := hk1.comp_init
  refine D1.congr (P := fun A c =>
    (∃ i, i ∈ SetModel.tc (g A c) ∧ ∃ j, j ∈ SetModel.tc (g A c) ∧ g A c = SetModel.opair ∅ (SetModel.opair i j) ∧ SetModel.app (k A c) i = SetModel.app (k A c) j) ∨
    (∃ i, i ∈ SetModel.tc (g A c) ∧ ∃ j, j ∈ SetModel.tc (g A c) ∧ g A c = SetModel.opair (SetModel.succ ∅) (SetModel.opair i j) ∧ SetModel.app (k A c) i ∈ SetModel.app (k A c) j) ∨
    (∃ a, a ∈ SetModel.tc (g A c) ∧ ∃ b, b ∈ SetModel.tc (g A c) ∧ g A c = SetModel.opair (SetModel.succ (SetModel.succ ∅)) (SetModel.opair a b) ∧ (k A c ∈ SetModel.app (h A c) a → k A c ∈ SetModel.app (h A c) b)) ∨
    ∃ a, a ∈ SetModel.tc (g A c) ∧ g A c = SetModel.opair (SetModel.succ (SetModel.succ (SetModel.succ ∅))) a ∧ ∀ x, x ∈ f A c → SetModel.snoc (k A c) x ∈ SetModel.app (h A c) a)
    (by prove_s1) fun A c => ?_
  have h1 : ∀ {t : A} {Q : A → A → Prop}, (∃ i j, g A c = SetModel.opair t (SetModel.opair i j) ∧ Q i j) ↔ ∃ i, i ∈ SetModel.tc (g A c) ∧ ∃ j, j ∈ SetModel.tc (g A c) ∧ g A c = SetModel.opair t (SetModel.opair i j) ∧ Q i j :=
    fun {t Q} => ⟨fun ⟨i, j, h, hQ⟩ => ⟨i, h ▸ mem_tc_opair_left, j, h ▸ mem_tc_opair_right, h, hQ⟩, fun ⟨i, _, j, _, h, hQ⟩ => ⟨i, j, h, hQ⟩⟩
  have h2 : ∀ {t : A} {Q : A → Prop}, (∃ a, g A c = SetModel.opair t a ∧ Q a) ↔ ∃ a, a ∈ SetModel.tc (g A c) ∧ g A c = SetModel.opair t a ∧ Q a :=
    fun {t Q} => ⟨fun ⟨i, h, hQ⟩ => ⟨i, h ▸ mem_tc_opair, h, hQ⟩, fun ⟨i, _, h, hQ⟩ => ⟨i, h, hQ⟩⟩
  rw [SatStep, h1, h1, h1, h2]

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine D1.satStep ?_ ?_ ?_ ?_)

theorem S1T.Sat (hf : S1T f) (hg : S1T g) : S1T fun A c => Sat (f A c) (g A c) := by
  have hf1 := hf.comp_init.comp_init
  have hf2 := hf1.comp_init
  unfold SetModel.Sat; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.Sat ?_ ?_)

/-! ### The hierarchies -/

/-- The set of the hereditarily finite sets is the only transitive set that contains `∅`, contains `x ∪ {y}` with `x` and `y`, and whose elements are covered by finite sequences. -/
theorem eq_Vs_omega_iff {V : Type u} [L.Structure V] [IsZF V] {v : V} : v = SetModel.Vs SetModel.omega ↔
    IsTrans v ∧ ∅ ∈ v ∧ (∀ x, x ∈ v → ∀ y, y ∈ v → x ∪ SetModel.upair y y ∈ v) ∧ ∀ x, x ∈ v → ∃ s, s ∈ SetModel.FinSeq v ∧ ∀ y, y ∈ x → ∃ i, i ∈ SetModel.dom s ∧ y = SetModel.app s i := by
  constructor
  · rintro rfl
    refine ⟨isTrans_Vs isOrd_omega, ord_mem_Vs isLim_omega empty_mem_omega, fun x hx y hy => union_mem_Vs isLim_omega hx (upair_mem_Vs isLim_omega hy hy), fun x hx => ?_⟩
    obtain ⟨k, hk, hx⟩ := mem_Vs'.1 hx
    refine fins_induction (P := fun x => ∃ s, s ∈ SetModel.FinSeq (SetModel.Vs (SetModel.omega : V)) ∧ ∀ y, y ∈ x → ∃ i, i ∈ SetModel.dom s ∧ y = SetModel.app s i)
      ⟨∅, empty_mem_FinSeq _, fun y hy => (notMem_empty y hy).elim⟩ (fun x y _ hy ih => ?_) (fins_of_subset (Vs_mem_fins hk) hx)
    obtain ⟨s, hs, h⟩ := ih
    obtain ⟨m, hm, hs'⟩ := mem_FinSeq.1 hs
    refine ⟨SetModel.snoc s y, snoc_mem_FinSeq hs hy, fun z hz => ?_⟩
    rw [(isFunc_snoc hs' hy).dom_eq]
    rcases mem_union.1 hz with hz | hz
    · obtain ⟨i, hi, rfl⟩ := h z hz
      rw [hs'.dom_eq] at hi
      exact ⟨i, mem_succ.2 (.inl hi), (app_snoc_of_mem hs' hy hi).symm⟩
    · obtain rfl : z = y := by simpa using hz
      exact ⟨m, mem_succ.2 (.inr rfl), (app_snoc_last hs' hy).symm⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · refine mem_induction (P := fun x => x ∈ v → x ∈ SetModel.Vs (SetModel.omega : V)) (by prove_def) (fun x ih hx => ?_) x hx
      obtain ⟨s, hs, h⟩ := h4 x hx
      obtain ⟨m, hm, hs⟩ := mem_FinSeq.1 hs
      have h5 : x ∈ fins v := fins_of_subset (ran_mem_fins hm hs) fun y hy => by
        obtain ⟨i, hi, rfl⟩ := h y hy
        exact mem_ran.2 ⟨i, hs.opair_app_mem (hs.dom_eq ▸ hi)⟩
      exact mem_Vs_omega_of_fins (mem_fins_of_subset h5 fun y hy => ih y hy (h1 x hx y hy))
    · refine mem_induction (P := fun x => x ∈ SetModel.Vs (SetModel.omega : V) → x ∈ v) (by prove_def) (fun x ih hx => ?_) x hx
      obtain ⟨k, hk, hxk⟩ := mem_Vs'.1 hx
      have h5 : x ∈ fins v := mem_fins_of_subset (fins_of_subset (Vs_mem_fins hk) hxk) fun y hy => ih y hy (isTrans_Vs isOrd_omega x hx y hy)
      exact fins_induction (P := fun x => x ∈ v) h2 (fun s y _ hy hs => h3 s hs y hy) h5

theorem S1T.Vs_omega : S1T fun A (_ : Fin n → A) => (Vs SetModel.omega : A) :=
  .of_graph (P := fun A _ v => IsTrans v ∧ ∅ ∈ v ∧ (∀ x, x ∈ v → ∀ y, y ∈ v → x ∪ SetModel.upair y y ∈ v) ∧ ∀ x, x ∈ v → ∃ s, s ∈ SetModel.FinSeq v ∧ ∀ y, y ∈ x → ∃ i, i ∈ SetModel.dom s ∧ y = SetModel.app s i)
    (by prove_s1) fun A c v => eq_Vs_omega_iff

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible exact S1T.Vs_omega)

theorem S1T.PDef (hf : S1T f) : S1T fun A c => PDef (f A c) := by
  have hf1 := hf.comp_init
  have hf2 := hf1.comp_init
  have hf3 := hf2.comp_init
  have hf4 := hf3.comp_init
  have hf5 := hf4.comp_init
  refine .of_graph (P := fun A c w => (∀ y, y ∈ w → y ⊆ f A c ∧ ∃ d, d ∈ SetModel.Vs (SetModel.omega : A) ∧ ∃ s, s ∈ SetModel.FinSeq (f A c) ∧ ∀ x, x ∈ f A c → (x ∈ y ↔ SetModel.snoc s x ∈ SetModel.Sat (f A c) d)) ∧
    ∀ d, d ∈ SetModel.Vs (SetModel.omega : A) → ∀ s, s ∈ SetModel.FinSeq (f A c) → ∃ y, y ∈ w ∧ y ⊆ f A c ∧ ∀ x, x ∈ f A c → (x ∈ y ↔ SetModel.snoc s x ∈ SetModel.Sat (f A c) d)) (by prove_s1) fun A c w => ?_
  constructor
  · rintro rfl
    refine ⟨fun y hy => mem_PDef.1 hy, fun d hd s hs => ?_⟩
    have h : ∀ x, x ∈ SetModel.sep (f A c) (fun x => SetModel.snoc s x ∈ SetModel.Sat (f A c) d) ↔ x ∈ f A c ∧ SetModel.snoc s x ∈ SetModel.Sat (f A c) d := fun x => mem_sep
    have h' : SetModel.sep (f A c) (fun x => SetModel.snoc s x ∈ SetModel.Sat (f A c) d) ⊆ f A c := fun x hx => ((h x).1 hx).1
    exact ⟨_, mem_PDef.2 ⟨h', d, hd, s, hs, fun x hx => (h x).trans (and_iff_right hx)⟩, h', fun x hx => (h x).trans (and_iff_right hx)⟩
  · rintro ⟨h1, h2⟩
    refine SetModel.ext fun y => ⟨fun hy => mem_PDef.2 (h1 y hy), fun hy => ?_⟩
    obtain ⟨hy, d, hd, s, hs, h3⟩ := mem_PDef.1 hy
    obtain ⟨y', hy', h4, h5⟩ := h2 d hd s hs
    rwa [show y = y' from SetModel.ext fun x => ⟨fun hx => (h5 x (hy x hx)).2 ((h3 x (hy x hx)).1 hx), fun hx => (h3 x (h4 x hx)).2 ((h5 x (h4 x hx)).1 hx)⟩]

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.PDef ?_)

/-- One `Σ₁` formula defines the hierarchy `Lv X α` in all models of ZF. -/
theorem S1T.Lv (hf : S1T f) (hg : S1T g) : S1T fun A c => Lv (f A c) (g A c) := by
  have hf1 := hf.comp_init.comp_init
  unfold SetModel.Lv; prove_s1

macro_rules | `(tactic| s1_step) => `(tactic| with_reducible refine S1T.Lv ?_ ?_)

end Terms

/-! ### Truth in a set -/

theorem rIn_ex {V : Type u} [L.Structure V] {N : V} {φ : L.BoundedFormula Empty (n + 1)} {c : Fin n → V} : RIn N (∃' φ) c ↔ ∃ x, x ∈ N ∧ RIn N φ (Fin.snoc c x) := by
  change ((∀ x, x ∈ N → RIn N φ (Fin.snoc c x) → False) → False) ↔ _
  constructor
  · exact fun h => by_contra fun h' => h fun x hx hφ => h' ⟨x, hx, hφ⟩
  · rintro ⟨x, hx, hφ⟩ h; exact h x hx hφ

/-- A `Δ₀` formula has the same truth value in a transitive set and in the universe. -/
theorem rIn_iff_of_delta0 {V : Type u} [L.Structure V] {N : V} (hN : IsTrans N) {φ : L.BoundedFormula Empty n} (hφ : IsDelta0 φ) {c : Fin n → V} (hc : ∀ i, c i ∈ N) :
    RIn N φ c ↔ φ.Realize Empty.elim c :=
  (rIn_iff φ fun i => ⟨c i, hc i⟩).trans ((setEmb hN).realize_delta0 hφ fun i => ⟨c i, hc i⟩).symm

/-- A `Σ₁` relation is given by a formula with these two properties. If the formula is true in a transitive set, then the relation holds; the set need not be a model of ZF.
If the relation holds, then the formula is true in all transitive sets that contain some witness. -/
theorem S1.exists_rIn {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : S1 P) : ∃ φ : L.BoundedFormula Empty n, IsSigma1 φ ∧ (∀ A c, P A c ↔ φ.Realize Empty.elim c) ∧
    (∀ (A : ZModel.{u}) (N : A) (c : Fin n → A), IsTrans N → (∀ i, c i ∈ N) → RIn N φ c → P A c) ∧
    ∀ (A : ZModel.{u}) (c : Fin n → A), P A c → ∃ t, ∀ N, IsTrans N → (∀ i, c i ∈ N) → t ∈ N → RIn N φ c := by
  obtain ⟨Q, ⟨φ, hφ, hQ⟩, h⟩ := h.exists_d0
  have h1 : ∀ (A : ZModel.{u}) (c : Fin n → A) (t : A), Q A c t ↔ φ.Realize Empty.elim (Fin.snoc c t) := fun A c t => by simpa using hQ A (Fin.snoc c t)
  have h2 : ∀ (A : ZModel.{u}) (N : A) (c : Fin n → A) (t : A), IsTrans N → (∀ i, c i ∈ N) → t ∈ N → (RIn N φ (Fin.snoc c t) ↔ Q A c t) := fun A N c t hN hc ht =>
    (rIn_iff_of_delta0 hN hφ (Fin.lastCases (by simpa using ht) fun i => by simpa using hc i)).trans (h1 A c t).symm
  refine ⟨∃' φ, .ex (.delta0 hφ), fun A c => ?_, fun A N c hN hc h3 => ?_, fun A c h3 => ?_⟩
  · rw [h, BoundedFormula.realize_ex]; exact exists_congr (h1 A c)
  · obtain ⟨t, ht, h4⟩ := rIn_ex.1 h3
    exact (h A c).2 ⟨t, (h2 A N c t hN hc ht).1 h4⟩
  · obtain ⟨t, ht⟩ := (h A c).1 h3
    exact ⟨t, fun N hN hc htN => rIn_ex.2 ⟨t, htN, (h2 A N c t hN hc htN).2 ht⟩⟩

/-- Truth of a formula in a set is given by one `Δ₀` formula in all models. -/
theorem D0.rIn : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) {m : ℕ} {f : ∀ A : ZModel.{u}, (Fin m → A) → A} {t : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A}, Vr f → (∀ i, Vr (t i)) →
    D0 fun A c => RIn (f A c) φ fun i => t i A c
  | n, φ, m, f, t, hf, ht => by
    have hv : ∀ {n m : ℕ} (s : L.Term (Empty ⊕ Fin n)) {t : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A}, (∀ i, Vr (t i)) → Vr fun A c => tv s fun i => t i A c := fun s t ht => by
      cases s with
      | var x =>
        cases x with
        | inl e => exact e.elim
        | inr i => exact ht i
      | func f _ => exact f.elim
    induction φ generalizing m with
    | falsum => exact ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩
    | equal s s' => exact .eq (hv s ht) (hv s' ht)
    | rel r ts =>
      cases r
      exact .mem (hv (ts 0) ht) (hv (ts 1) ht)
    | imp φ ψ ih₁ ih₂ => exact .imp (ih₁ _ _ _ hf ht) (ih₂ _ _ _ hf ht)
    | all φ ih =>
      refine .ball (P := fun A c x => RIn (f A c) φ (Fin.snoc (fun i => t i A c) x)) hf ?_
      refine (ih _ _ (Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A) (fun i A c => t i A (Fin.init c)) fun A c => c (Fin.last m)) hf.init
        (Fin.lastCases (by simpa using ⟨Fin.last m, fun _ _ => rfl⟩) fun i => by simpa using (ht i).init)).congr fun A c => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- Truth of a formula in a set, for `Σ₁` functions. -/
theorem D1.rIn {m : ℕ} (φ : L.BoundedFormula Empty m) {f : ∀ A : ZModel.{u}, (Fin n → A) → A} {t : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : S1T f) (ht : ∀ i, S1T (t i)) :
    D1 fun A c => RIn (f A c) φ fun i => t i A c :=
  ((D1.of_d0 (D0.rIn φ (m := m + 1) (f := fun _ c => c (Fin.last m)) (t := fun i _ c => c i.castSucc) ⟨_, fun _ _ => rfl⟩ fun _ => ⟨_, fun _ _ => rfl⟩)).comp
    (θ := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin n → A) → A) t f) (Fin.lastCases (by simpa using hf) fun i => by simpa using ht i)).congr fun A c => by simp

/-! ### Π₁ and Σ₂ relations -/

/-- One `Π₁` formula defines the predicate in all models. -/
def P1 (P : ∀ A : ZModel.{u}, (Fin n → A) → Prop) : Prop :=
  ∃ φ : L.BoundedFormula Empty n, IsPi1 φ ∧ ∀ (A : ZModel.{u}) (c : Fin n → A), P A c ↔ φ.Realize Empty.elim c

/-- One `Σ₂` formula defines the predicate in all models. -/
def S2 (P : ∀ A : ZModel.{u}, (Fin n → A) → Prop) : Prop :=
  ∃ φ : L.BoundedFormula Empty n, IsSigma2 φ ∧ ∀ (A : ZModel.{u}) (c : Fin n → A), P A c ↔ φ.Realize Empty.elim c

section Classes

variable {P Q : ∀ A : ZModel.{u}, (Fin n → A) → Prop}

theorem D0.p1 (h : D0 P) : P1 P := let ⟨φ, hφ, h⟩ := h; ⟨φ, .delta0 hφ, h⟩

theorem P1.congr (h : P1 P) (h1 : ∀ A c, Q A c ↔ P A c) : P1 Q := let ⟨φ, hφ, h⟩ := h; ⟨φ, hφ, fun A c => (h1 A c).trans (h A c)⟩

theorem P1.all {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (h : P1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : P1 fun A c => ∀ x, P A c x := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨∀' φ, hφ.all, fun A c => ?_⟩
  rw [BoundedFormula.realize_all]
  exact forall_congr' fun x => by rw [← h]; simp

theorem P1.s2 (h : P1 P) : S2 P := let ⟨φ, hφ, h⟩ := h; ⟨φ, .pi1 hφ, h⟩

theorem S2.congr (h : S2 P) (h1 : ∀ A c, Q A c ↔ P A c) : S2 Q := let ⟨φ, hφ, h⟩ := h; ⟨φ, hφ, fun A c => (h1 A c).trans (h A c)⟩

theorem S2.ex {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (h : S2 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : S2 fun A c => ∃ x, P A c x := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨∃' φ, hφ.ex, fun A c => ?_⟩
  rw [BoundedFormula.realize_ex]
  exact exists_congr fun x => by rw [← h]; simp

theorem S2.up (h : S2 P) : UP P := let ⟨φ, _, h⟩ := h; ⟨φ, h⟩

end Classes

/-! ### Levels of the cumulative hierarchy -/

/-- The bounded part of the definition of `v = V_γ`: `r` is the function `β ↦ V_β` on `γ`, as far as the set `z` tells. -/
def VsSeq {V : Type u} [L.Structure V] [IsZF V] (γ v r z : V) : Prop :=
  IsFunc r γ v ∧ (∀ x, x ∈ v → ∀ y, y ∈ x → y ∈ v) ∧ (∀ x, x ∈ v → ∃ β, β ∈ γ ∧ x ∈ app r β) ∧
    (∀ β, β ∈ γ → ∀ y, y ∈ v → y ∈ app r β → ∃ δ, δ ∈ β ∧ ∀ x, x ∈ y → x ∈ app r δ) ∧
    ∀ β, β ∈ γ → ∀ δ, δ ∈ β → (∀ x, x ∈ z → x ∈ app r δ) → z ∈ app r β

theorem D0.vsSeq {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) (hg : Vr g) (hh : Vr h) (hk : Vr k) : D0 fun A c => VsSeq (f A c) (g A c) (h A c) (k A c) := by
  have v : ∀ {m : ℕ} (i : Fin m), Vr fun (A : ZModel.{u}) (c : Fin m → A) => c i := fun i => ⟨i, fun _ _ => rfl⟩
  have hv : Vr fun (A : ZModel.{u}) (c : Fin (n + 1) → A) => c (Fin.last n) := v _
  refine .and (.isFunc hh hf hg) (.and ?_ (.and ?_ (.and ?_ ?_)))
  · exact .ball hg (.ball (v _) (.mem (v _) hg.init.init))
  · exact .ball hg (.bex hf.init (.memApp hh.init.init (v _) (v (Fin.last n).castSucc)))
  · exact .ball hf (.ball hg.init (.imp (.memApp hh.init.init (v (Fin.last n).castSucc) (v (Fin.last (n + 1)))) (.bex (v (Fin.last n).castSucc)
      (.ball (v (Fin.last (n + 1)).castSucc) (.memApp hh.init.init.init.init (v (Fin.last (n + 2)).castSucc) (v (Fin.last (n + 3))))))))
  · exact .ball hf (.ball (v _) (.imp (.ball hk.init.init (.memApp hh.init.init.init (v (Fin.last (n + 1)).castSucc) (v (Fin.last (n + 2))))) (.memApp hh.init.init (v (Fin.last n).castSucc) hk.init.init)))

theorem eq_Vs_iff {V : Type u} [L.Structure V] [IsZF V] {γ v : V} (hγ : IsLim γ) : v = Vs γ ↔ ∃ r, ∀ z, VsSeq γ v r z := by
  constructor
  · rintro rfl
    have hr : IsFunc (lam γ Vs) γ (Vs γ) := (isFn_lam γ).isFunc fun β hβ => by rw [app_lam hβ]; exact Vs_mem_Vs hγ hβ
    refine ⟨lam γ Vs, fun z => ⟨hr, isTrans_Vs hγ.1, fun x hx => ?_, fun β hβ y _ hy => ?_, fun β hβ δ hδ h => ?_⟩⟩
    · obtain ⟨β, hβ, h⟩ := mem_Vs'.1 hx
      refine ⟨succ β, hγ.2.2 β hβ, ?_⟩
      rw [app_lam (hγ.2.2 β hβ)]
      exact mem_Vs'.2 ⟨β, mem_succ.2 (.inr rfl), h⟩
    · rw [app_lam hβ] at hy
      obtain ⟨δ, hδ, h⟩ := mem_Vs'.1 hy
      exact ⟨δ, hδ, fun x hx => by rw [app_lam (hγ.1.trans hδ hβ)]; exact h x hx⟩
    · rw [app_lam hβ]
      exact mem_Vs'.2 ⟨δ, hδ, fun x hx => by have := h x hx; rwa [app_lam (hγ.1.trans hδ hβ)] at this⟩
  · rintro ⟨r, h⟩
    obtain ⟨h1, h2, h3, h4, -⟩ := h ∅
    have h5 := fun z => (h z).2.2.2.2
    have key : ∀ β, IsOrd β → β ∈ γ → app r β = Vs β := fun β hβ => by
      refine IsOrd.induction (P := fun β => β ∈ γ → app r β = Vs β) (fun β _ ih hβ => SetModel.ext fun y => ?_) hβ
      rw [mem_Vs']
      constructor
      · intro hy
        obtain ⟨δ, hδ, h⟩ := h4 β hβ y (h2 _ (h1.app_mem hβ) y hy) hy
        exact ⟨δ, hδ, by rw [← ih δ hδ (hγ.1.trans hδ hβ)]; exact h⟩
      · rintro ⟨δ, hδ, h⟩
        exact h5 y β hβ δ hδ (by rw [ih δ hδ (hγ.1.trans hδ hβ)]; exact h)
    refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨β, hβ, hx⟩ := h3 x hx
      rw [key β (hγ.1.mem hβ) hβ] at hx
      exact Vs_mono (hγ.1.mem hβ) hγ.1 (hγ.1.1 β hβ) x hx
    · obtain ⟨β, hβ, hx⟩ := mem_Vs'.1 hx
      have h6 := hγ.2.2 β hβ
      refine h2 _ (h1.app_mem h6) x ?_
      rw [key _ (hγ.1.mem h6) h6]
      exact mem_Vs'.2 ⟨β, mem_succ.2 (.inr rfl), hx⟩

theorem D0.isLim {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) : D0 fun A c => IsLim (f A c) := by
  have v : ∀ {m : ℕ} (i : Fin m), Vr fun (A : ZModel.{u}) (c : Fin m → A) => c i := fun i => ⟨i, fun _ _ => rfl⟩
  refine (D0.and (.and (.ball (P := fun A c y => ∀ z, z ∈ y → z ∈ f A c) hf (.ball (v _) (.mem (v _) hf.init.init)))
    (.ball (P := fun A c y => ∀ z, z ∈ y → ∀ w, w ∈ z → w ∈ y) hf (.ball (v _) (.ball (v _) (.mem (v _) (v (Fin.last n).castSucc.castSucc)))))) (.and
    (.bex (P := fun A c β => β = β) hf (.eq (v _) (v _))) (.ball (P := fun A c β => ∃ σ, σ ∈ f A c ∧ σ = succ β) hf (.bex hf.init (.isSucc (v _) (v (Fin.last n).castSucc)))))).congr fun A c => ?_
  refine and_congr Iff.rfl (and_congr (by simp) (forall₂_congr fun β _ => ⟨fun h => ⟨_, h, rfl⟩, ?_⟩))
  rintro ⟨_, h, rfl⟩; exact h

/-- One `Σ₂` formula defines the relation `v = V_γ` for limit ordinals `γ`. -/
theorem S2.eq_Vs {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) (hg : Vr g) : S2 fun A c => IsLim (f A c) ∧ g A c = Vs (f A c) := by
  refine S2.congr (P := fun A c => ∃ r, ∀ z, IsLim (f A c) ∧ VsSeq (f A c) (g A c) r z) (.ex (P1.s2 (.all (D0.p1 (.and (.isLim hf.init.init)
    (.vsSeq hf.init.init hg.init.init ⟨(Fin.last n).castSucc, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))) fun A c => ?_
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨r, hr⟩ := (eq_Vs_iff h1).1 h2
    exact ⟨r, fun z => ⟨h1, hr z⟩⟩
  · rintro ⟨r, hr⟩
    exact ⟨(hr ∅).1, (eq_Vs_iff (hr ∅).1).2 ⟨r, fun z => (hr z).2⟩⟩

end SetModel
