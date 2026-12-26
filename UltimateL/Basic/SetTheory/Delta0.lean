module

public import UltimateL.Basic.SetTheory.LevyAbsoluteness
public import UltimateL.Basic.SetTheory.Uniform

/-!
# Predicates given by formulas of the Lévy hierarchy

`D0 P`, `S1 P` and `P2 P` say that one `Δ₀`, `Σ₁` or `Π₂` formula defines the predicate `P` in all models of ZF. The tactic
`prove_d0` proves goals `D0 P` for predicates that are written with bounded quantifiers whose bounds are variables.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {n : ℕ}

/-- One `Δ₀` formula defines the predicate in all models. -/
def D0 (P : ∀ A : ZModel.{u}, (Fin n → A) → Prop) : Prop :=
  ∃ φ : L.BoundedFormula Empty n, IsDelta0 φ ∧ ∀ (A : ZModel.{u}) (c : Fin n → A), P A c ↔ φ.Realize Empty.elim c

/-- One `Σ₁` formula defines the predicate in all models. -/
def S1 (P : ∀ A : ZModel.{u}, (Fin n → A) → Prop) : Prop :=
  ∃ φ : L.BoundedFormula Empty n, IsSigma1 φ ∧ ∀ (A : ZModel.{u}) (c : Fin n → A), P A c ↔ φ.Realize Empty.elim c

/-- One `Π₂` formula defines the predicate in all models. -/
def P2 (P : ∀ A : ZModel.{u}, (Fin n → A) → Prop) : Prop :=
  ∃ φ : L.BoundedFormula Empty n, IsPi2 φ ∧ ∀ (A : ZModel.{u}) (c : Fin n → A), P A c ↔ φ.Realize Empty.elim c

/-- The function is one of the variables. -/
def Vr (f : ∀ A : ZModel.{u}, (Fin n → A) → A) : Prop := ∃ i, ∀ A c, f A c = c i

namespace D0

variable {P Q : ∀ A : ZModel.{u}, (Fin n → A) → Prop} {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem congr (h : D0 P) (h1 : ∀ A c, Q A c ↔ P A c) : D0 Q :=
  let ⟨φ, hφ, h⟩ := h; ⟨φ, hφ, fun A c => (h1 A c).trans (h A c)⟩

theorem imp (h : D0 P) (h' : D0 Q) : D0 fun A c => P A c → Q A c := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨φ.imp ψ, hφ.imp hψ, fun A c => (imp_congr (h A c) (h' A c)).trans BoundedFormula.realize_imp.symm⟩

theorem not (h : D0 P) : D0 fun A c => ¬ P A c := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ.imp ⊥, hφ.imp .falsum, fun A c => (not_congr (h A c)).trans Iff.rfl⟩

theorem and (h : D0 P) (h' : D0 Q) : D0 fun A c => P A c ∧ Q A c := (h.imp h'.not).not.congr fun _ _ => by tauto

theorem or (h : D0 P) (h' : D0 Q) : D0 fun A c => P A c ∨ Q A c := (h.not.imp h').congr fun _ _ => by tauto

theorem iff (h : D0 P) (h' : D0 Q) : D0 fun A c => P A c ↔ Q A c := ((h.imp h').and (h'.imp h)).congr fun _ _ => by tauto

theorem eq (hf : Vr f) (hg : Vr g) : D0 fun A c => f A c = g A c := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  exact ⟨(Term.var (Sum.inr i)) =' (Term.var (Sum.inr j)), .equal _ _, fun A c => by beta_reduce; rw [hi, hj]; simp⟩

theorem mem (hf : Vr f) (hg : Vr g) : D0 fun A c => f A c ∈ g A c := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  exact ⟨(Term.var (Sum.inr i)) ∈' (Term.var (Sum.inr j)), .mem _ _, fun A c => by beta_reduce; rw [hi, hj]; simp⟩

theorem ball {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : Vr f)
    (h : D0 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : D0 fun A c => ∀ x, x ∈ f A c → P A c x := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨_, hφ.ball i, fun A c => ?_⟩
  rw [BoundedFormula.realize_all]
  refine forall_congr' fun x => ?_
  rw [BoundedFormula.realize_imp, ← h, hi]
  simp

theorem bex {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} (hf : Vr f)
    (h : D0 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : D0 fun A c => ∃ x, x ∈ f A c ∧ P A c x :=
  (D0.ball (P := fun A c x => ¬ P A c x) hf h.not).not.congr fun _ _ => by simp

end D0

theorem Vr.init {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) : Vr fun A (c : Fin (n + 1) → A) => f A (Fin.init c) :=
  let ⟨i, hi⟩ := hf; ⟨i.castSucc, fun A _ => hi A _⟩

namespace D0

variable {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem subset (hf : Vr f) (hg : Vr g) : D0 fun A c => ∀ x, x ∈ f A c → x ∈ g A c :=
  .ball hf (.mem ⟨_, fun _ _ => rfl⟩ hg.init)

theorem isUpair (hf : Vr f) (hg : Vr g) (hh : Vr h) : D0 fun A c => f A c = upair (g A c) (h A c) := by
  refine (D0.and (D0.and (.mem hg hf) (.mem hh hf)) (.ball (P := fun A c x => x = g A c ∨ x = h A c) hf
    (.or (.eq ⟨_, fun _ _ => rfl⟩ hg.init) (.eq ⟨_, fun _ _ => rfl⟩ hh.init)))).congr fun A c => ?_
  constructor
  · intro e; rw [e]; simp
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine SetModel.ext fun x => ⟨fun hx => mem_upair.2 (h3 x hx), fun hx => ?_⟩
    rcases mem_upair.1 hx with rfl | rfl <;> assumption

theorem isOpair (hf : Vr f) (hg : Vr g) (hh : Vr h) : D0 fun A c => f A c = opair (g A c) (h A c) := by
  refine (D0.bex (P := fun A c a => a = upair (g A c) (g A c) ∧ ∃ b, b ∈ f A c ∧ b = upair (g A c) (h A c) ∧
    f A c = upair a b) hf (.and (.isUpair ⟨_, fun _ _ => rfl⟩ hg.init hg.init) (.bex hf.init (.and
      (.isUpair ⟨_, fun _ _ => rfl⟩ hg.init.init hh.init.init)
      (.isUpair hf.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))).congr fun A c => ?_
  constructor
  · intro e
    exact ⟨_, by rw [e, opair]; simp, rfl, _, by rw [e, opair]; simp, rfl, e⟩
  · rintro ⟨a, -, rfl, b, -, rfl, e⟩
    exact e

theorem opairMem (hf : Vr f) (hg : Vr g) (hh : Vr h) : D0 fun A c => opair (g A c) (h A c) ∈ f A c :=
  (D0.bex (P := fun A c p => p = opair (g A c) (h A c)) hf (.isOpair ⟨_, fun _ _ => rfl⟩ hg.init hh.init)).congr
    fun _ _ => by simp

theorem memApp (hf : Vr f) (hg : Vr g) (hh : Vr h) : D0 fun A c => h A c ∈ app (f A c) (g A c) := by
  refine (D0.bex (P := fun A c p => ∃ a, a ∈ p ∧ ∃ y, y ∈ a ∧ p = opair (g A c) y ∧ h A c ∈ y) hf
    (.bex ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.and (.isOpair ⟨_, fun _ _ => rfl⟩ hg.init.init.init
      ⟨_, fun _ _ => rfl⟩) (.mem hh.init.init.init ⟨_, fun _ _ => rfl⟩))))).congr fun A c => ?_
  rw [mem_app]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact ⟨_, h1, upair (g A c) y, by rw [opair]; simp, y, by simp, rfl, h2⟩
  · rintro ⟨p, h1, a, -, y, -, rfl, h2⟩
    exact ⟨y, h1, h2⟩

theorem isFunc (hf : Vr f) (hg : Vr g) (hh : Vr h) : D0 fun A c => IsFunc (f A c) (g A c) (h A c) := by
  refine (D0.and (.ball (P := fun A c p => ∃ a, a ∈ g A c ∧ ∃ b, b ∈ h A c ∧ p = opair a b) hf
    (.bex hg.init (.bex hh.init.init (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))
    (.ball (P := fun A c a => ∃ b, b ∈ h A c ∧ opair a b ∈ f A c ∧ ∀ b', b' ∈ h A c → opair a b' ∈ f A c → b' = b) hg
      (.bex hh.init (.and (.opairMem hf.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.ball hh.init.init
        (.imp (.opairMem hf.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
          (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))).congr fun A c => ?_
  constructor
  · intro H
    refine ⟨fun p hp => ?_, fun a ha => ⟨_, H.app_mem ha, H.opair_app_mem ha, fun b' _ hb' => (H.opair_mem_iff ha).1 hb'⟩⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (H.1 p hp)
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨h1, h2⟩
    have h3 : ∀ p, p ∈ f A c → p ∈ prod (g A c) (h A c) := fun p hp => by
      obtain ⟨a, ha, b, hb, rfl⟩ := h1 p hp
      exact opair_mem_prod.2 ⟨ha, hb⟩
    refine ⟨h3, fun a ha => ?_⟩
    obtain ⟨b, -, hb, hb'⟩ := h2 a ha
    exact ⟨b, hb, fun b' hb₁ => hb' b' (opair_mem_prod.1 (h3 _ hb₁)).2 hb₁⟩

/-- `x` is the successor of `y`. -/
theorem isSucc (hf : Vr f) (hg : Vr g) : D0 fun A c => f A c = succ (g A c) := by
  refine (D0.and (D0.and (.mem hg hf) (.ball (P := fun A c x => x ∈ f A c) hg (.mem ⟨_, fun _ _ => rfl⟩ hf.init)))
    (.ball (P := fun A c x => x ∈ g A c ∨ x = g A c) hf
      (.or (.mem ⟨_, fun _ _ => rfl⟩ hg.init) (.eq ⟨_, fun _ _ => rfl⟩ hg.init)))).congr fun A c => ?_
  constructor
  · intro e; rw [e]
    exact ⟨⟨by simp, fun x hx => mem_succ.2 (.inl hx)⟩, fun x hx => mem_succ.1 hx⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine SetModel.ext fun x => ⟨fun hx => mem_succ.2 (h3 x hx), fun hx => ?_⟩
    rcases mem_succ.1 hx with hx | rfl
    · exact h2 x hx
    · exact h1

/-- `f` is a limit ordinal. -/
theorem isLim (hf : Vr f) : D0 fun A c => IsLim (f A c) := by
  have v : ∀ {m : ℕ} (i : Fin m), Vr fun (A : ZModel.{u}) (c : Fin m → A) => c i := fun i => ⟨i, fun _ _ => rfl⟩
  refine (D0.and (.and (.ball (P := fun A c y => ∀ z, z ∈ y → z ∈ f A c) hf (.ball (v _) (.mem (v _) hf.init.init)))
    (.ball (P := fun A c y => ∀ z, z ∈ y → ∀ w, w ∈ z → w ∈ y) hf (.ball (v _) (.ball (v _) (.mem (v _) (v (Fin.last n).castSucc.castSucc)))))) (.and
    (.bex (P := fun A c β => β = β) hf (.eq (v _) (v _))) (.ball (P := fun A c β => ∃ σ, σ ∈ f A c ∧ σ = succ β) hf (.bex hf.init (.isSucc (v _) (v (Fin.last n).castSucc)))))).congr fun A c => ?_
  refine and_congr Iff.rfl (and_congr (by simp) (forall₂_congr fun β _ => ⟨fun h => ⟨_, h, rfl⟩, ?_⟩))
  rintro ⟨_, h, rfl⟩; exact h

theorem isEmpty (hf : Vr f) : D0 fun A c => ∀ x, x ∉ f A c :=
  (D0.ball (P := fun _ _ _ => False) hf ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩).congr fun _ _ => Iff.rfl

theorem isOmega (hf : Vr f) : D0 fun A c => f A c = omega := by
  refine (D0.and (D0.and (.bex (P := fun A c e => ∀ x, x ∉ e) hf (.isEmpty ⟨_, fun _ _ => rfl⟩))
    (.ball (P := fun A c k => ∃ m, m ∈ f A c ∧ m = succ k) hf (.bex hf.init
      (.isSucc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))
    (.ball (P := fun A c k => (∀ x, x ∉ k) ∨ ∃ m, m ∈ f A c ∧ m ∈ k ∧ k = succ m) hf (.or (.isEmpty ⟨_, fun _ _ => rfl⟩)
      (.bex hf.init (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
        (.isSucc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))).congr fun A c => ?_
  constructor
  · intro e; rw [e]
    refine ⟨⟨⟨∅, empty_mem_omega, notMem_empty⟩, fun k hk => ⟨_, succ_mem_omega hk, rfl⟩⟩, fun k hk => ?_⟩
    refine omega_induction (P := fun k => (∀ x, x ∉ k) ∨ ∃ m, m ∈ (omega : A) ∧ m ∈ k ∧ k = succ m) (by prove_def)
      (.inl notMem_empty) (fun k hk _ => .inr ⟨k, hk, by simp, rfl⟩) hk
  · rintro ⟨⟨⟨e, he, he'⟩, h1⟩, h2⟩
    obtain rfl : e = ∅ := SetModel.ext fun x => iff_of_false (he' x) (notMem_empty x)
    refine SetModel.ext fun k => ⟨fun hk => ?_, fun hk => omega_induction (P := fun k => k ∈ f A c) (by prove_def) he
      (fun k _ ih => let ⟨m, hm, e⟩ := h1 k ih; e ▸ hm) hk⟩
    refine mem_induction (P := fun k => k ∈ f A c → k ∈ (omega : A)) (by prove_def) (fun k ih hk => ?_) k hk
    rcases h2 k hk with h | ⟨m, hm, hmk, rfl⟩
    · rw [show k = ∅ from SetModel.ext fun x => iff_of_false (h x) (notMem_empty x)]; exact empty_mem_omega
    · exact succ_mem_omega (ih m hmk hm)

end D0

/-- One step of `prove_d0`. -/
macro "d0_step" : tactic => `(tactic| first
  | exact ⟨_, fun _ _ => rfl⟩
  | refine D0.ball ?_ ?_
  | refine D0.bex ?_ ?_
  | refine D0.isOmega ?_
  | refine D0.isOpair ?_ ?_ ?_
  | refine D0.isUpair ?_ ?_ ?_
  | refine D0.isFunc ?_ ?_ ?_
  | refine D0.opairMem ?_ ?_ ?_
  | refine D0.memApp ?_ ?_ ?_
  | refine D0.mem ?_ ?_
  | refine D0.eq ?_ ?_
  | refine D0.and ?_ ?_
  | refine D0.or ?_ ?_
  | refine D0.not ?_
  | refine D0.iff ?_ ?_
  | refine D0.imp ?_ ?_)

/-- Proves goals `D0 P` for predicates with quantifiers that are bounded by variables. -/
macro "prove_d0" : tactic => `(tactic| repeat' d0_step)

/-- Predicates with bounded quantifiers are absolute for end embeddings. -/
theorem D0.endEmb {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : D0 P) {W U : Type u} [L.Structure W] [L.Structure U]
    [IsZF W] [IsZF U] (e : EndEmb W U) (c : Fin n → W) : P ⟨U⟩ (fun i => e (c i)) ↔ P ⟨W⟩ c := by
  obtain ⟨φ, hφ, h1⟩ := h
  obtain ⟨ψ, hψ, h2⟩ := D0.not ⟨φ, hφ, h1⟩
  have h3 : P ⟨W⟩ c → P ⟨U⟩ fun i => e (c i) := fun h => (h1 _ _).2 (e.realize_sigma1 (.delta0 hφ) c ((h1 _ _).1 h))
  have h4 : ¬ P ⟨W⟩ c → ¬ P ⟨U⟩ fun i => e (c i) := fun h => (h2 _ _).2 (e.realize_sigma1 (.delta0 hψ) c ((h2 _ _).1 h))
  exact ⟨fun h => by_contra fun h' => h4 h' h, h3⟩

theorem S1.of_d0 {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : D0 P) : S1 P :=
  let ⟨φ, hφ, h⟩ := h; ⟨φ, .delta0 hφ, h⟩

theorem S1.ex {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (h : S1 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : S1 fun A c => ∃ x, P A c x := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨∃' φ, hφ.ex, fun A c => ?_⟩
  rw [BoundedFormula.realize_ex]
  exact exists_congr fun x => by rw [← h]; simp

theorem P2.of_s1 {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : S1 P) : P2 P :=
  let ⟨φ, hφ, h⟩ := h; ⟨φ, .sigma1 hφ, h⟩

theorem P2.all {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (h : P2 fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : P2 fun A c => ∀ x, P A c x := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨∀' φ, hφ.all, fun A c => ?_⟩
  rw [BoundedFormula.realize_all]
  exact forall_congr' fun x => by rw [← h]; simp

end SetModel
