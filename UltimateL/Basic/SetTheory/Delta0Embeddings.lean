module

public import UltimateL.Basic.SetTheory.Delta0
public import UltimateL.Basic.SetTheory.WoodinEmbeddings

/-!
# Bounded formulas and embeddings

Elementary embeddings between transitive sets preserve the predicates that are given by bounded formulas in the universe (`SetEmb.d0_iff`).
The tactic `prove_d0` is extended to functions with a given domain and to values of functions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {n : ℕ}

namespace D0

variable {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem isFn (hf : Vr f) (hg : Vr g) : D0 fun A c => IsFn (f A c) (g A c) := by
  refine (D0.and (.ball (P := fun A c p => ∃ a, a ∈ g A c ∧ ∃ t, t ∈ p ∧ ∃ b, b ∈ t ∧ p = opair a b) hf
    (.bex hg.init (.bex ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))
    (.ball (P := fun A c a => ∃ p, p ∈ f A c ∧ ∃ t, t ∈ p ∧ ∃ b, b ∈ t ∧ p = opair a b ∧
      ∀ p', p' ∈ f A c → ∀ t', t' ∈ p' → ∀ b', b' ∈ t' → p' = opair a b' → b' = b) hg
      (.bex hf.init (.bex ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.and (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
        (.ball hf.init.init.init.init (.ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩
          (.imp (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))))))).congr
      fun A c => ?_
  have ho : ∀ {a b : A}, ∃ t, t ∈ opair a b ∧ b ∈ t := fun {a b} => ⟨upair a b, by rw [opair]; simp, by simp⟩
  constructor
  · intro H
    refine ⟨fun p hp => ?_, fun a ha => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := H.mem_iff.1 hp
      obtain ⟨t, ht, hb⟩ := ho (a := a) (b := app (f A c) a)
      exact ⟨a, ha, t, ht, _, hb, rfl⟩
    · obtain ⟨t, ht, hb⟩ := ho (a := a) (b := app (f A c) a)
      refine ⟨_, H.opair_app_mem ha, t, ht, _, hb, rfl, ?_⟩
      rintro p' hp' t' - b' - rfl
      exact (H.opair_mem_iff ha).1 hp'
  · rintro ⟨h1, h2⟩
    refine isFn_of (fun p hp => ?_) fun a ha => ?_
    · obtain ⟨a, ha, -, -, b, -, e⟩ := h1 p hp
      exact ⟨a, b, ha, e⟩
    · obtain ⟨p, hp, -, -, b, -, rfl, h3⟩ := h2 a ha
      refine ⟨b, hp, fun b' hb' => ?_⟩
      obtain ⟨t, ht, hb⟩ := ho (a := a) (b := b')
      exact h3 _ hb' t ht b' hb rfl

theorem eqApp (hf : Vr f) (hg : Vr g) (hh : Vr h) : D0 fun A c => h A c = app (f A c) (g A c) := by
  refine (D0.and (.ball (P := fun A c w => w ∈ app (f A c) (g A c)) hh (.memApp hf.init hg.init ⟨_, fun _ _ => rfl⟩))
    (.ball (P := fun A c p => ∀ t, t ∈ p → ∀ y, y ∈ t → p = opair (g A c) y → ∀ w, w ∈ y → w ∈ h A c) hf
      (.ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩ (.imp (.isOpair ⟨_, fun _ _ => rfl⟩ hg.init.init.init ⟨_, fun _ _ => rfl⟩)
        (.ball ⟨_, fun _ _ => rfl⟩ (.mem ⟨_, fun _ _ => rfl⟩ hh.init.init.init.init))))))).congr fun A c => ?_
  constructor
  · intro e
    refine ⟨fun w hw => e ▸ hw, ?_⟩
    rintro p hp t - y - rfl w hw
    rw [e]; exact mem_app.2 ⟨y, hp, hw⟩
  · rintro ⟨h1, h2⟩
    refine SetModel.ext fun w => ⟨h1 w, fun hw => ?_⟩
    obtain ⟨y, hy, hw⟩ := mem_app.1 hw
    exact h2 _ hy (upair (g A c) y) (by rw [opair]; simp) y (by simp) rfl w hw

theorem appMemApp (hf : Vr f) (hg : Vr g) (hh : Vr h) (hk : Vr k) : D0 fun A c => app (f A c) (g A c) ∈ app (h A c) (k A c) := by
  refine (D0.bex (P := fun A c p => ∃ t, t ∈ p ∧ ∃ y, y ∈ t ∧ p = opair (k A c) y ∧ ∃ w, w ∈ y ∧ w = app (f A c) (g A c)) hh
    (.bex ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.and (.isOpair ⟨_, fun _ _ => rfl⟩ hk.init.init.init ⟨_, fun _ _ => rfl⟩)
      (.bex ⟨_, fun _ _ => rfl⟩ (.eqApp hf.init.init.init.init hg.init.init.init.init ⟨_, fun _ _ => rfl⟩)))))).congr fun A c => ?_
  rw [mem_app]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact ⟨_, h1, upair (k A c) y, by rw [opair]; simp, y, by simp, rfl, _, h2, rfl⟩
  · rintro ⟨p, h1, t, -, y, -, rfl, w, h2, rfl⟩
    exact ⟨y, h1, h2⟩

theorem up {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : D0 P) : UP.{u} P := let ⟨φ, _, h⟩ := h; ⟨φ, h⟩

end D0

macro_rules | `(tactic| d0_step) => `(tactic| refine D0.eqApp ?_ ?_ ?_)
macro_rules | `(tactic| d0_step) => `(tactic| refine D0.appMemApp ?_ ?_ ?_ ?_)
macro_rules | `(tactic| d0_step) => `(tactic| refine D0.isFn ?_ ?_)

/-- An elementary embedding between transitive sets preserves bounded formulas. -/
theorem SetEmb.d0_iff {V : Type u} [L.Structure V] [IsZFC V] {j M N : V} (h : SetEmb j M N) (hM : IsTrans M) (hN : IsTrans N)
    {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hP : D0 P) (c : Fin n → V) (hc : ∀ i, c i ∈ M) :
    P ⟨V⟩ (fun i => app j (c i)) ↔ P ⟨V⟩ c := by
  obtain ⟨φ, hφ, h1⟩ := hP
  refine (h1 ⟨V⟩ _).trans (Iff.trans ?_ (h1 ⟨V⟩ c).symm)
  have h2 := (setEmb hM).realize_delta0 hφ fun i => ⟨c i, hc i⟩
  have h3 := (setEmb hN).realize_delta0 hφ fun i => h.emb ⟨c i, hc i⟩
  have h4 := h.emb.map_boundedFormula φ Empty.elim fun i => ⟨c i, hc i⟩
  rw [show (h.emb ∘ (Empty.elim : Empty → setSub M)) = Empty.elim from funext fun e => e.elim] at h4
  exact h3.trans (h4.trans h2.symm)

end SetModel
