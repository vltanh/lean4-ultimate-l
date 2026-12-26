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
    D1 fun A c => R A (f A c) (g A c) (h A c) := by
  refine D1.inst (P := fun A c x => R A x (g A c) (h A c)) hf ?_
  refine D1.inst (P := fun A c x => R A (c (Fin.last n)) x (h A (Fin.init c))) hg.comp_init ?_
  refine D1.inst (P := fun A c x => R A (c (Fin.last n).castSucc) (c (Fin.last (n + 1))) x) hh.comp_init.comp_init (.of_d0 ?_)
  exact (hR.rename ![(Fin.last n).castSucc.castSucc, (Fin.last (n + 1)).castSucc, Fin.last (n + 2)]).congr fun _ _ => Iff.rfl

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

end Terms

end SetModel
