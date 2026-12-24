module

public import UltimateL.Basic.Determinacy.Stretching

/-!
# Bounded formulas about types

The heights `α` in the construction of Martin and Steel are levels of a model `M`. The types that occur are those of tuples `⟨g, α, D, Γ⟩` in the first levels above `α`,
and those of tuples `⟨g, ∅, D, Γ⟩` in `α`. This file shows that equal types have the same consequences:

* `tu g x D Γ`: the tuple; `nx₂ M α`, `nx₃ M α`: the second and third level of `M` above `α`.
* `Ty M D Γ K g α w`: the height `α` is large enough, and `w` is the type of `⟨g, α, D, Γ⟩` in the third level above `α`.
* `TyW`, `ElaW`, `Tp₂W`, `NewW`, `Ela₀W`, `Tp₀W`, `LowW`: bounded formulas about these types.

## References

* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Sections 3 and 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-- One step of `prove_dl`. -/
macro "dl_step" : tactic => `(tactic| first
  | exact ⟨_, fun _ _ => rfl⟩
  | with_reducible refine D0.lvD ?_ ?_ ?_ ?_
  | with_reducible refine D0.nxW ?_ ?_ ?_ ?_ ?_
  | with_reducible refine D0.tpW ?_ ?_ ?_ ?_ ?_ ?_ ?_
  | with_reducible refine D0.elW ?_ ?_ ?_ ?_ ?_ ?_ ?_
  | with_reducible refine D0.glW ?_ ?_ ?_ ?_
  | with_reducible refine D0.isEmpty ?_
  | with_reducible refine D0.eqApp ?_ ?_ ?_
  | with_reducible refine D0.isOpair ?_ ?_ ?_
  | with_reducible refine D0.isFunc ?_ ?_ ?_
  | with_reducible refine D0.ball ?_ ?_
  | with_reducible refine D0.bex ?_ ?_
  | with_reducible refine D0.mem ?_ ?_
  | with_reducible refine D0.eq ?_ ?_
  | with_reducible refine D0.and ?_ ?_
  | with_reducible refine D0.imp ?_ ?_)

/-- Proves goals `D0 P` for predicates that are written with bounded quantifiers and the bounded formulas about levels and types. -/
macro "prove_dl" : tactic => `(tactic| repeat' dl_step)

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-! ### Tuples -/

/-- The tuple `⟨g, x, D, Γ⟩`. -/
noncomputable def tu (g x D Γ : V) : V := nst ![g, x, D, Γ]

theorem tu_eq (g x D Γ : V) : tu g x D Γ = opair g (opair x (opair D (opair Γ ∅))) := rfl

@[defn] protected theorem DT.tu {f₀ f₁ f₂ f₃ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => tu (f₀ c) (f₁ c) (f₂ c) (f₃ c) := by
  simp only [tu_eq]; prove_def

/-- The set `a` is the tuple `⟨g, x, D, Γ⟩`; the quantifiers are bounded by a level `L`. -/
def TuW (L a g x D Γ : V) : Prop := ∃ e, e ∈ L ∧ (∀ z, z ∉ e) ∧ ∃ a₁, a₁ ∈ L ∧ a₁ = opair Γ e ∧ ∃ a₂, a₂ ∈ L ∧ a₂ = opair D a₁ ∧ ∃ a₃, a₃ ∈ L ∧ a₃ = opair x a₂ ∧
  a = opair g a₃

theorem D0.tuW {f₀ f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅) :
    D0 fun A c => TuW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  obtain ⟨i₀, h₀⟩ := h₀; obtain ⟨i₁, h₁⟩ := h₁; obtain ⟨i₂, h₂⟩ := h₂; obtain ⟨i₃, h₃⟩ := h₃; obtain ⟨i₄, h₄⟩ := h₄; obtain ⟨i₅, h₅⟩ := h₅
  simp only [h₀, h₁, h₂, h₃, h₄, h₅, SetModel.TuW]
  prove_dl

macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.tuW ?_ ?_ ?_ ?_ ?_ ?_)

theorem tuW_iff {M L a g x D Γ : V} (hL : IsLvl M L) (hx : x ∈ L) (hD : D ∈ L) (hΓ : Γ ∈ L) : TuW L a g x D Γ ↔ a = tu g x D Γ := by
  have h0 := hL.empty_mem
  have h1 := hL.opair_mem hΓ h0
  have h2 := hL.opair_mem hD h1
  constructor
  · rintro ⟨e, -, he, _, -, rfl, _, -, rfl, _, -, rfl, rfl⟩
    rw [eq_empty_iff.2 he, tu_eq]
  · exact fun h => ⟨∅, h0, notMem_empty, _, h1, rfl, _, h2, rfl, _, hL.opair_mem hx h2, rfl, h⟩

theorem IsLvl.tu_mem {M L g x D Γ : V} (hL : IsLvl M L) (hg : g ∈ L) (hx : x ∈ L) (hD : D ∈ L) (hΓ : Γ ∈ L) : tu g x D Γ ∈ L :=
  hL.opair_mem hg (hL.opair_mem hx (hL.opair_mem hD (hL.opair_mem hΓ hL.empty_mem)))

/-! ### The bounded formulas -/

/-- `w` is the type of `⟨g, x, D, Γ⟩` in `b`, with parameters in `K`. -/
def TypW (o W L D Γ K b g x w : V) : Prop := ∃ a, a ∈ L ∧ TuW L a g x D Γ ∧ TpW o W L K b a w

theorem D0.typW {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅) (h₆ : Vr f₆) (h₇ : Vr f₇) (h₈ : Vr f₈) (h₉ : Vr f₉) :
    D0 fun A c => TypW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) (f₈ A c) (f₉ A c) := by
  obtain ⟨i₀, h₀⟩ := h₀; obtain ⟨i₁, h₁⟩ := h₁; obtain ⟨i₂, h₂⟩ := h₂; obtain ⟨i₃, h₃⟩ := h₃; obtain ⟨i₄, h₄⟩ := h₄; obtain ⟨i₅, h₅⟩ := h₅; obtain ⟨i₆, h₆⟩ := h₆; obtain ⟨i₇, h₇⟩ := h₇; obtain ⟨i₈, h₈⟩ := h₈; obtain ⟨i₉, h₉⟩ := h₉
  simp only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, SetModel.TypW]
  prove_dl

macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.typW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)

/-- The height `α` is large enough for `g`. -/
def HgtW (o W L D Γ g α : V) : Prop := LvD o W L α ∧ D ∈ α ∧ Γ ∈ α ∧ g ∈ α

theorem D0.hgtW {f₀ f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅) (h₆ : Vr f₆) :
    D0 fun A c => HgtW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  obtain ⟨i₀, h₀⟩ := h₀; obtain ⟨i₁, h₁⟩ := h₁; obtain ⟨i₂, h₂⟩ := h₂; obtain ⟨i₃, h₃⟩ := h₃; obtain ⟨i₄, h₄⟩ := h₄; obtain ⟨i₅, h₅⟩ := h₅; obtain ⟨i₆, h₆⟩ := h₆
  simp only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, SetModel.HgtW]
  prove_dl

macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.hgtW ?_ ?_ ?_ ?_ ?_ ?_ ?_)

/-- The bounded form of `Ty`. -/
def TyW (o W L D Γ K g α w : V) : Prop := HgtW o W L D Γ g α ∧ ∃ b₁, b₁ ∈ L ∧ NxW o W L α b₁ ∧ ∃ b₂, b₂ ∈ L ∧ NxW o W L b₁ b₂ ∧ ∃ b₃, b₃ ∈ L ∧ NxW o W L b₂ b₃ ∧
  TypW o W L D Γ K b₃ g α w

theorem D0.tyW {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅) (h₆ : Vr f₆) (h₇ : Vr f₇) (h₈ : Vr f₈) :
    D0 fun A c => TyW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) (f₈ A c) := by
  obtain ⟨i₀, h₀⟩ := h₀; obtain ⟨i₁, h₁⟩ := h₁; obtain ⟨i₂, h₂⟩ := h₂; obtain ⟨i₃, h₃⟩ := h₃; obtain ⟨i₄, h₄⟩ := h₄; obtain ⟨i₅, h₅⟩ := h₅; obtain ⟨i₆, h₆⟩ := h₆; obtain ⟨i₇, h₇⟩ := h₇; obtain ⟨i₈, h₈⟩ := h₈
  simp only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, SetModel.TyW]
  prove_dl

macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.tyW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)

/-- `K` is elastic for `⟨g, α, D, Γ⟩` in the second level above `α`. -/
def ElaW (o W L D Γ K g α : V) : Prop := ∃ b₁, b₁ ∈ L ∧ NxW o W L α b₁ ∧ ∃ b₂, b₂ ∈ L ∧ NxW o W L b₁ b₂ ∧ ∃ a, a ∈ L ∧ TuW L a g α D Γ ∧ ElW o W D L K b₂ a

theorem D0.elaW {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅) (h₆ : Vr f₆) (h₇ : Vr f₇) :
    D0 fun A c => ElaW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) := by
  obtain ⟨i₀, h₀⟩ := h₀; obtain ⟨i₁, h₁⟩ := h₁; obtain ⟨i₂, h₂⟩ := h₂; obtain ⟨i₃, h₃⟩ := h₃; obtain ⟨i₄, h₄⟩ := h₄; obtain ⟨i₅, h₅⟩ := h₅; obtain ⟨i₆, h₆⟩ := h₆; obtain ⟨i₇, h₇⟩ := h₇
  simp only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, SetModel.ElaW]
  prove_dl

macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.elaW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)

/-- `z` belongs to the type of `⟨g, α, D, Γ⟩` in the second level above `α`. -/
def Tp₂W (o W L D Γ K g α z : V) : Prop := ∃ b₁, b₁ ∈ L ∧ NxW o W L α b₁ ∧ ∃ b₂, b₂ ∈ L ∧ NxW o W L b₁ b₂ ∧ ∃ w, w ∈ L ∧ TypW o W L D Γ K b₂ g α w ∧ z ∈ w

theorem D0.tp₂W {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅) (h₆ : Vr f₆) (h₇ : Vr f₇) (h₈ : Vr f₈) :
    D0 fun A c => Tp₂W (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) (f₈ A c) := by
  obtain ⟨i₀, h₀⟩ := h₀; obtain ⟨i₁, h₁⟩ := h₁; obtain ⟨i₂, h₂⟩ := h₂; obtain ⟨i₃, h₃⟩ := h₃; obtain ⟨i₄, h₄⟩ := h₄; obtain ⟨i₅, h₅⟩ := h₅; obtain ⟨i₆, h₆⟩ := h₆; obtain ⟨i₇, h₇⟩ := h₇; obtain ⟨i₈, h₈⟩ := h₈
  simp only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, SetModel.Tp₂W]
  prove_dl

macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.tp₂W ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)

/-- `⟨s, ⟨f, g⟩⟩ ∈ Γ`. -/
def GmW (Γ s f g : V) : Prop := ∃ z, z ∈ Γ ∧ ∃ t, t ∈ z ∧ ∃ y, y ∈ t ∧ z = opair s y ∧ y = opair f g

theorem D0.gmW {f₀ f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) :
    D0 fun A c => GmW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) := by
  obtain ⟨i₀, h₀⟩ := h₀; obtain ⟨i₁, h₁⟩ := h₁; obtain ⟨i₂, h₂⟩ := h₂; obtain ⟨i₃, h₃⟩ := h₃
  simp only [h₀, h₁, h₂, h₃, SetModel.GmW]
  prove_dl

macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.gmW ?_ ?_ ?_ ?_)

/-- `w` is the type of a tuple `⟨f, α, D, Γ⟩` with `⟨s, ⟨f, g⟩⟩ ∈ Γ`, in the first level above `α`. -/
def NewW (o W L D Γ K g α s w : V) : Prop := ∃ b₁, b₁ ∈ L ∧ NxW o W L α b₁ ∧ ∃ f, f ∈ L ∧ GmW Γ s f g ∧ TypW o W L D Γ K b₁ f α w

theorem D0.newW {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅) (h₆ : Vr f₆) (h₇ : Vr f₇) (h₈ : Vr f₈) (h₉ : Vr f₉) :
    D0 fun A c => NewW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) (f₈ A c) (f₉ A c) := by
  obtain ⟨i₀, h₀⟩ := h₀; obtain ⟨i₁, h₁⟩ := h₁; obtain ⟨i₂, h₂⟩ := h₂; obtain ⟨i₃, h₃⟩ := h₃; obtain ⟨i₄, h₄⟩ := h₄; obtain ⟨i₅, h₅⟩ := h₅; obtain ⟨i₆, h₆⟩ := h₆; obtain ⟨i₇, h₇⟩ := h₇; obtain ⟨i₈, h₈⟩ := h₈; obtain ⟨i₉, h₉⟩ := h₉
  simp only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, SetModel.NewW]
  prove_dl

macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.newW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)

/-- `K` is elastic for `⟨f, ∅, D, Γ⟩` in `α`. -/
def Ela₀W (o W L D Γ K f α : V) : Prop := ∃ e, e ∈ L ∧ (∀ z, z ∉ e) ∧ ∃ a, a ∈ L ∧ TuW L a f e D Γ ∧ ElW o W D L K α a

theorem D0.ela₀W {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅) (h₆ : Vr f₆) (h₇ : Vr f₇) :
    D0 fun A c => Ela₀W (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) := by
  obtain ⟨i₀, h₀⟩ := h₀; obtain ⟨i₁, h₁⟩ := h₁; obtain ⟨i₂, h₂⟩ := h₂; obtain ⟨i₃, h₃⟩ := h₃; obtain ⟨i₄, h₄⟩ := h₄; obtain ⟨i₅, h₅⟩ := h₅; obtain ⟨i₆, h₆⟩ := h₆; obtain ⟨i₇, h₇⟩ := h₇
  simp only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, SetModel.Ela₀W]
  prove_dl

macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.ela₀W ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)

/-- `z` belongs to the type of `⟨f, ∅, D, Γ⟩` in `α`. -/
def Tp₀W (o W L D Γ K f α z : V) : Prop := ∃ e, e ∈ L ∧ (∀ z, z ∉ e) ∧ ∃ w, w ∈ L ∧ TypW o W L D Γ K α f e w ∧ z ∈ w

theorem D0.tp₀W {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅) (h₆ : Vr f₆) (h₇ : Vr f₇) (h₈ : Vr f₈) :
    D0 fun A c => Tp₀W (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) (f₈ A c) := by
  obtain ⟨i₀, h₀⟩ := h₀; obtain ⟨i₁, h₁⟩ := h₁; obtain ⟨i₂, h₂⟩ := h₂; obtain ⟨i₃, h₃⟩ := h₃; obtain ⟨i₄, h₄⟩ := h₄; obtain ⟨i₅, h₅⟩ := h₅; obtain ⟨i₆, h₆⟩ := h₆; obtain ⟨i₇, h₇⟩ := h₇; obtain ⟨i₈, h₈⟩ := h₈
  simp only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, SetModel.Tp₀W]
  prove_dl

macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.tp₀W ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)

/-- `w` is the type of `⟨g, β, D, Γ⟩` in the third level above `β`, for some height `β ∈ L`. -/
def LowW (o W L D Γ K g w : V) : Prop := ∃ β, β ∈ L ∧ TyW o W L D Γ K g β w

theorem D0.lowW {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅) (h₆ : Vr f₆) (h₇ : Vr f₇) :
    D0 fun A c => LowW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) := by
  obtain ⟨i₀, h₀⟩ := h₀; obtain ⟨i₁, h₁⟩ := h₁; obtain ⟨i₂, h₂⟩ := h₂; obtain ⟨i₃, h₃⟩ := h₃; obtain ⟨i₄, h₄⟩ := h₄; obtain ⟨i₅, h₅⟩ := h₅; obtain ⟨i₆, h₆⟩ := h₆; obtain ⟨i₇, h₇⟩ := h₇
  simp only [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, SetModel.LowW]
  prove_dl

macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.lowW ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)

/-! ### The meaning of the formulas -/

/-- The second level of `M` above `α`. -/
noncomputable def nx₂ (M α : V) : V := nx M (nx M α)

/-- The third level of `M` above `α`. -/
noncomputable def nx₃ (M α : V) : V := nx M (nx₂ M α)

@[defn] protected theorem DT.nx₂ {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => nx₂ (f c) (g c) := by unfold SetModel.nx₂; prove_def

@[defn] protected theorem DT.nx₃ {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => nx₃ (f c) (g c) := by unfold SetModel.nx₃; prove_def

/-- `α` is a level of `M` that contains `D`, `Γ` and `g`. -/
def Hgt (M D Γ g α : V) : Prop := IsLvl M α ∧ D ∈ α ∧ Γ ∈ α ∧ g ∈ α

@[defn] protected theorem DP.hgt {f₀ f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => Hgt (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.Hgt; prove_def

/-- The height `α` is large enough, and `w` is the type of `⟨g, α, D, Γ⟩` in the third level above `α`. -/
def Ty (M D Γ K g α w : V) : Prop := Hgt M D Γ g α ∧ w = Tp K (nx₃ M α) (tu g α D Γ)

@[defn] protected theorem DP.ty {f₀ f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) : DP fun c => Ty (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.Ty; prove_def

theorem gmW_iff {Γ s f g : V} : GmW Γ s f g ↔ opair s (opair f g) ∈ Γ := by
  constructor
  · rintro ⟨z, hz, t, -, y, -, rfl, rfl⟩; exact hz
  · exact fun h => ⟨_, h, upair s (opair f g), by simp [opair], _, by simp, rfl, rfl⟩

section

variable {M L : V} (hM : IsMdl M) (hL : IsLvl M L)

include hM hL

theorem nxW_iff_nx {α b : V} (hα : α ∈ L) (hb : b ∈ L) : NxW omega (Vs omega) L α b ↔ b = nx M α :=
  (nxW_iff_of_mem hM.trans hL hb).trans (nxW_iff hM (hM.trans _ hL.mem _ hα))

theorem exists_nxW_iff {α : V} (hα : α ∈ L) {P : V → Prop} : (∃ b, b ∈ L ∧ NxW omega (Vs omega) L α b ∧ P b) ↔ nx M α ∈ L ∧ P (nx M α) := by
  constructor
  · rintro ⟨b, hb, h1, h2⟩
    obtain rfl := (nxW_iff_nx hM hL hα hb).1 h1
    exact ⟨hb, h2⟩
  · exact fun ⟨h1, h2⟩ => ⟨_, h1, (nxW_iff_nx hM hL hα h1).2 rfl, h2⟩

theorem hgtW_iff {D Γ g α : V} : HgtW omega (Vs omega) L D Γ g α ↔ α ∈ L ∧ Hgt M D Γ g α := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨IsLvl.mem h1, (IsLvl.iff_of_mem hM.trans hL (IsLvl.mem h1)).2 h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(IsLvl.iff_of_mem hM.trans hL h1).1 h2, h3⟩

omit hM in
theorem exists_tuW_iff {g x D Γ : V} (hg : g ∈ L) (hx : x ∈ L) (hD : D ∈ L) (hΓ : Γ ∈ L) {P : V → Prop} : (∃ a, a ∈ L ∧ TuW L a g x D Γ ∧ P a) ↔ P (tu g x D Γ) := by
  constructor
  · rintro ⟨a, -, h1, h2⟩
    obtain rfl := (tuW_iff hL hx hD hΓ).1 h1
    exact h2
  · exact fun h => ⟨_, hL.tu_mem hg hx hD hΓ, (tuW_iff hL hx hD hΓ).2 rfl, h⟩

theorem typW_iff {D Γ K b g x w : V} (hb : IsLvl M b) (hbL : b ∈ L) (hK : K ⊆ b) (hg : g ∈ b) (hx : x ∈ b) (hD : D ∈ b) (hΓ : Γ ∈ b) :
    TypW omega (Vs omega) L D Γ K b g x w ↔ w = Tp K b (tu g x D Γ) := by
  have h1 := hL.trans _ hbL
  rw [TypW, exists_tuW_iff hL (h1 _ hg) (h1 _ hx) (h1 _ hD) (h1 _ hΓ)]
  exact tpW_iff ((IsLvl.iff_of_mem hM.trans hL hbL).1 hb) hK (hb.tu_mem hg hx hD hΓ)

end

theorem Hgt.lvl {M D Γ g α : V} (h : Hgt M D Γ g α) : IsLvl M α := h.1

section

variable {M D Γ g α : V} (hM : IsMdl M)

include hM

theorem isLvl_nx₂ (hα : α ∈ M) : IsLvl M (nx₂ M α) := hM.isLvl_nx (hM.nx_mem hα)

theorem isLvl_nx₃ (hα : α ∈ M) : IsLvl M (nx₃ M α) := hM.isLvl_nx (isLvl_nx₂ hM hα).mem

theorem nx_mem_nx₂ (hα : α ∈ M) : nx M α ∈ nx₂ M α := hM.mem_nx (hM.nx_mem hα)

theorem nx₂_mem_nx₃ (hα : α ∈ M) : nx₂ M α ∈ nx₃ M α := hM.mem_nx (isLvl_nx₂ hM hα).mem

theorem nx_sub (hα : IsLvl M α) : α ⊆ nx M α := (hM.isLvl_nx hα.mem).trans _ (hM.mem_nx hα.mem)

theorem nx_sub_nx₂ (hα : α ∈ M) : nx M α ⊆ nx₂ M α := (isLvl_nx₂ hM hα).trans _ (nx_mem_nx₂ hM hα)

theorem nx₂_sub_nx₃ (hα : α ∈ M) : nx₂ M α ⊆ nx₃ M α := (isLvl_nx₃ hM hα).trans _ (nx₂_mem_nx₃ hM hα)

theorem elaW_iff {L K : V} (hL : IsLvl M L) (hD : GL M D) (h : Hgt M D Γ g α) (hαL : nx₂ M α ∈ L) :
    ElaW omega (Vs omega) L D Γ K g α ↔ Elastic D K (nx₂ M α) (tu g α D Γ) := by
  have hαM := h.1.mem
  have h2 := isLvl_nx₂ hM hαM
  have h1 := hL.trans _ hαL _ (nx_mem_nx₂ hM hαM)
  have h0 := hL.trans _ h1 _ (hM.mem_nx hαM)
  have h3 := hL.trans _ h0
  have h4 : ∀ {x}, x ∈ α → x ∈ nx₂ M α := fun hx => nx_sub_nx₂ hM hαM _ (nx_sub hM h.1 _ hx)
  rw [ElaW, exists_nxW_iff hM hL h0, exists_nxW_iff hM hL h1, exists_tuW_iff hL (h3 _ h.2.2.2) h0 (h3 _ h.2.1) (h3 _ h.2.2.1), and_iff_right h1]
  refine (and_iff_right hαL).trans ?_
  exact elW_iff hM hD hL h2 hαL (h4 h.2.1) (h2.tu_mem (h4 h.2.2.2) (nx_sub_nx₂ hM hαM _ (hM.mem_nx hαM)) (h4 h.2.1) (h4 h.2.2.1))

theorem tp₂W_iff {L K z : V} (hL : IsLvl M L) (h : Hgt M D Γ g α) (hK : K ∈ α) (hαL : nx₂ M α ∈ L) :
    Tp₂W omega (Vs omega) L D Γ K g α z ↔ z ∈ Tp K (nx₂ M α) (tu g α D Γ) := by
  have hαM := h.1.mem
  have h2 := isLvl_nx₂ hM hαM
  have h1 := hL.trans _ hαL _ (nx_mem_nx₂ hM hαM)
  have h0 := hL.trans _ h1 _ (hM.mem_nx hαM)
  have h4 : ∀ {x}, x ∈ α → x ∈ nx₂ M α := fun hx => nx_sub_nx₂ hM hαM _ (nx_sub hM h.1 _ hx)
  have hK' : K ⊆ nx₂ M α := h2.trans _ (h4 hK)
  have h6 := h2.tu_mem (h4 h.2.2.2) (nx_sub_nx₂ hM hαM _ (hM.mem_nx hαM)) (h4 h.2.1) (h4 h.2.2.1)
  have h5 : ∀ {w}, TypW omega (Vs omega) L D Γ K (nx₂ M α) g α w ↔ w = Tp K (nx₂ M α) (tu g α D Γ) :=
    typW_iff hM hL h2 hαL hK' (h4 h.2.2.2) (nx_sub_nx₂ hM hαM _ (hM.mem_nx hαM)) (h4 h.2.1) (h4 h.2.2.1)
  rw [Tp₂W, exists_nxW_iff hM hL h0, exists_nxW_iff hM hL h1, and_iff_right h1]
  refine (and_iff_right hαL).trans ?_
  constructor
  · rintro ⟨w, -, h6, h7⟩; exact h5.1 h6 ▸ h7
  · exact fun h7 => ⟨_, hL.full _ (hL.trans _ h0 _ hK) _ (Tp_mem hM h2 hK' (hM.trans _ hαM _ hK) h6) (Tp_subset _ _ _), h5.2 rfl, h7⟩

theorem newW_iff {K s w : V} (h : Hgt M D Γ g α) (hK : K ∈ α) :
    NewW omega (Vs omega) (nx₂ M α) D Γ K g α s w ↔ ∃ f, opair s (opair f g) ∈ Γ ∧ w = Tp K (nx M α) (tu f α D Γ) := by
  have hαM := h.1.mem
  have hL := isLvl_nx₂ hM hαM
  have h1 := hM.isLvl_nx hαM
  have h2 := nx_mem_nx₂ hM hαM
  have h3 := hM.mem_nx hαM
  have h5 := nx_sub hM h.1
  rw [NewW, exists_nxW_iff hM hL (hL.trans _ h2 _ h3), and_iff_right h2]
  constructor
  · rintro ⟨f, -, h6, h7⟩
    have h6 := gmW_iff.1 h6
    exact ⟨f, h6, (typW_iff hM hL h1 h2 (h1.trans _ (h5 _ hK)) (h5 _ (h.1.trans _ (h.1.trans _ (h.1.trans _ (h.1.trans _ (h.1.trans _ h.2.2.1 _ h6) _
      (show upair s (opair f g) ∈ opair s (opair f g) by simp [opair])) (opair f g) (by simp)) (upair f f) (by simp [opair])) f (by simp))) h3 (h5 _ h.2.1) (h5 _ h.2.2.1)).1 h7⟩
  · rintro ⟨f, h6, h7⟩
    have h8 : f ∈ α := h.1.trans _ (h.1.trans _ (h.1.trans _ (h.1.trans _ (h.1.trans _ h.2.2.1 _ h6) _
      (show upair s (opair f g) ∈ opair s (opair f g) by simp [opair])) (opair f g) (by simp)) (upair f f) (by simp [opair])) f (by simp)
    exact ⟨f, hL.trans _ h2 _ (h5 _ h8), gmW_iff.2 h6, (typW_iff hM hL h1 h2 (h1.trans _ (h5 _ hK)) (h5 _ h8) h3 (h5 _ h.2.1) (h5 _ h.2.2.1)).2 h7⟩

omit hM in
theorem exists_empty_iff {L : V} (h0 : ∅ ∈ L) {P : V → Prop} : (∃ e, e ∈ L ∧ (∀ z, z ∉ e) ∧ P e) ↔ P ∅ := by
  constructor
  · rintro ⟨e, -, h1, h2⟩
    obtain rfl := eq_empty_iff.2 h1
    exact h2
  · exact fun h => ⟨∅, h0, notMem_empty, h⟩

theorem ela₀W_iff {L K : V} (hL : IsLvl M L) (hD : GL M D) (h : Hgt M D Γ g α) (hαL : α ∈ L) :
    Ela₀W omega (Vs omega) L D Γ K g α ↔ Elastic D K α (tu g ∅ D Γ) := by
  have h3 := hL.trans _ hαL
  rw [Ela₀W, exists_empty_iff hL.empty_mem, exists_tuW_iff hL (h3 _ h.2.2.2) hL.empty_mem (h3 _ h.2.1) (h3 _ h.2.2.1)]
  exact elW_iff hM hD hL h.1 hαL h.2.1 (h.1.tu_mem h.2.2.2 h.1.empty_mem h.2.1 h.2.2.1)

theorem tp₀W_iff {L K z : V} (hL : IsLvl M L) (h : Hgt M D Γ g α) (hK : K ∈ α) (hαL : α ∈ L) :
    Tp₀W omega (Vs omega) L D Γ K g α z ↔ z ∈ Tp K α (tu g ∅ D Γ) := by
  have h5 : ∀ {w}, TypW omega (Vs omega) L D Γ K α g ∅ w ↔ w = Tp K α (tu g ∅ D Γ) := typW_iff hM hL h.1 hαL (h.1.trans _ hK) h.2.2.2 h.1.empty_mem h.2.1 h.2.2.1
  rw [Tp₀W, exists_empty_iff hL.empty_mem]
  constructor
  · rintro ⟨w, -, h6, h7⟩; exact h5.1 h6 ▸ h7
  · exact fun h7 => ⟨_, hL.full _ (hL.trans _ hαL _ hK) _ (Tp_mem hM h.1 (h.1.trans _ hK) (hM.trans _ h.1.mem _ hK) (h.1.tu_mem h.2.2.2 h.1.empty_mem h.2.1 h.2.2.1)) (Tp_subset _ _ _),
      h5.2 rfl, h7⟩

theorem tyW_iff {L K w : V} (hL : IsLvl M L) (hK : K ∈ D) : TyW omega (Vs omega) L D Γ K g α w ↔ nx₃ M α ∈ L ∧ Ty M D Γ K g α w := by
  rw [TyW, hgtW_iff hM hL]
  constructor
  · rintro ⟨⟨h0, h⟩, h1⟩
    have hαM := h.1.mem
    obtain ⟨h1, h2⟩ := (exists_nxW_iff hM hL h0).1 h1
    obtain ⟨h2, h3⟩ := (exists_nxW_iff hM hL h1).1 h2
    obtain ⟨h3, h4⟩ := (exists_nxW_iff hM hL h2).1 h3
    have h5 := isLvl_nx₃ hM hαM
    have h6 : ∀ {x}, x ∈ α → x ∈ nx₃ M α := fun hx => nx₂_sub_nx₃ hM hαM _ (nx_sub_nx₂ hM hαM _ (nx_sub hM h.1 _ hx))
    exact ⟨h3, h, (typW_iff hM hL h5 h3 (fun x hx => h6 (h.1.trans _ (h.1.trans _ h.2.1 _ hK) _ hx)) (h6 h.2.2.2)
      (nx₂_sub_nx₃ hM hαM _ (nx_sub_nx₂ hM hαM _ (hM.mem_nx hαM))) (h6 h.2.1) (h6 h.2.2.1)).1 h4⟩
  · rintro ⟨h3, h, h4⟩
    have hαM := h.1.mem
    have h2 := hL.trans _ h3 _ (nx₂_mem_nx₃ hM hαM)
    have h1 := hL.trans _ h2 _ (nx_mem_nx₂ hM hαM)
    have h0 := hL.trans _ h1 _ (hM.mem_nx hαM)
    have h5 := isLvl_nx₃ hM hαM
    have h6 : ∀ {x}, x ∈ α → x ∈ nx₃ M α := fun hx => nx₂_sub_nx₃ hM hαM _ (nx_sub_nx₂ hM hαM _ (nx_sub hM h.1 _ hx))
    refine ⟨⟨h0, h⟩, (exists_nxW_iff hM hL h0).2 ⟨h1, (exists_nxW_iff hM hL h1).2 ⟨h2, (exists_nxW_iff hM hL h2).2 ⟨h3, ?_⟩⟩⟩⟩
    exact (typW_iff hM hL h5 h3 (fun x hx => h6 (h.1.trans _ (h.1.trans _ h.2.1 _ hK) _ hx)) (h6 h.2.2.2)
      (nx₂_sub_nx₃ hM hαM _ (nx_sub_nx₂ hM hαM _ (hM.mem_nx hαM))) (h6 h.2.1) (h6 h.2.2.1)).2 h4

theorem lowW_iff {L K w : V} (hL : IsLvl M L) (hK : K ∈ D) : LowW omega (Vs omega) L D Γ K g w ↔ ∃ β, nx₃ M β ∈ L ∧ Ty M D Γ K g β w := by
  simp only [LowW, tyW_iff hM hL hK]
  refine exists_congr fun β => and_iff_right_of_imp fun h => ?_
  have hβ := h.2.1.1.mem
  exact hL.trans _ h.1 _ (nx₂_sub_nx₃ hM hβ _ (nx_sub_nx₂ hM hβ _ (hM.mem_nx hβ)))

end

/-! ### Consequences of equal types -/

section

variable {M D Γ g α M' D' Γ' g' α' K : V} (hM : IsMdl M) (hM' : IsMdl M')

include hM hM'

/-- If the types over `K'` in the third levels are equal, then the types over `K ∈ K'` in the second levels are equal, and one is elastic if and only if the other one is. -/
theorem Ty.elastic_iff {K' w : V} (hD : GL M D) (hD' : GL M' D') (hK' : IsLvl D K') (hKD' : K' ∈ D') (hK : K ∈ K') (h : Ty M D Γ K' g α w) (h' : Ty M' D' Γ' K' g' α' w) :
    (Elastic D K (nx₂ M α) (tu g α D Γ) ↔ Elastic D' K (nx₂ M' α') (tu g' α' D' Γ')) ∧ Tp K (nx₂ M α) (tu g α D Γ) = Tp K (nx₂ M' α') (tu g' α' D' Γ') := by
  have hα := h.1.1.mem
  have hα' := h'.1.1.mem
  have hQ := isLvl_nx₃ hM hα
  have hQ' := isLvl_nx₃ hM' hα'
  have s : ∀ {x}, x ∈ α → x ∈ nx₃ M α := fun hx => nx₂_sub_nx₃ hM hα _ (nx_sub_nx₂ hM hα _ (nx_sub hM h.1.1 _ hx))
  have s' : ∀ {x}, x ∈ α' → x ∈ nx₃ M' α' := fun hx => nx₂_sub_nx₃ hM' hα' _ (nx_sub_nx₂ hM' hα' _ (nx_sub hM' h'.1.1 _ hx))
  have hKα := h.1.1.trans _ h.1.2.1 _ hK'.mem
  have hKα' := h'.1.1.trans _ h'.1.2.1 _ hKD'
  have ht := hQ.tu_mem (s h.1.2.2.2) (nx₂_sub_nx₃ hM hα _ (nx_sub_nx₂ hM hα _ (hM.mem_nx hα))) (s h.1.2.1) (s h.1.2.2.1)
  have ht' := hQ'.tu_mem (s' h'.1.2.2.2) (nx₂_sub_nx₃ hM' hα' _ (nx_sub_nx₂ hM' hα' _ (hM'.mem_nx hα'))) (s' h'.1.2.1) (s' h'.1.2.2.1)
  have key := fun {N k : ℕ} {P : ∀ A : ZModel.{u}, (Fin N → A) → Prop} (hP : D0 P) (gm : Fin N → Option (Fin k ⊕ Fin 4)) (x : Fin k → V) (hx : ∀ i, x i ∈ K') =>
    Tp_iff (V := V) hP gm (K := K') (x := x) (e := ![g, α, D, Γ]) (e' := ![g', α', D', Γ']) (h.2.symm.trans h'.2) hK'.isPar hx hQ.trans hQ'.trans
      (fun x hx => s (h.1.1.trans _ hKα _ hx)) (fun x hx => s' (h'.1.1.trans _ hKα' _ hx)) ht ht'
  constructor
  · have h1 := key (P := fun _ c => ElaW (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)) (by prove_dl)
      ![some (.inl 0), some (.inl 1), none, some (.inr 2), some (.inr 3), some (.inl 2), some (.inr 0), some (.inr 1)] ![omega, Vs omega, K]
      (forall_vecCons hK'.nat (forall_vecCons hK'.codes (forall_vecCons hK forall_vecEmpty)))
    change ElaW omega (Vs omega) (nx₃ M α) D Γ K g α ↔ ElaW omega (Vs omega) (nx₃ M' α') D' Γ' K g' α' at h1
    rwa [elaW_iff hM hQ hD h.1 (nx₂_mem_nx₃ hM hα), elaW_iff hM' hQ' hD' h'.1 (nx₂_mem_nx₃ hM' hα')] at h1
  · have h2 : ∀ z, z ∈ K → (z ∈ Tp K (nx₂ M α) (tu g α D Γ) ↔ z ∈ Tp K (nx₂ M' α') (tu g' α' D' Γ')) := fun z hz => by
      have h1 := key (P := fun _ c => Tp₂W (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)) (by prove_dl)
        ![some (.inl 0), some (.inl 1), none, some (.inr 2), some (.inr 3), some (.inl 2), some (.inr 0), some (.inr 1), some (.inl 3)] ![omega, Vs omega, K, z]
        (forall_vecCons hK'.nat (forall_vecCons hK'.codes (forall_vecCons hK (forall_vecCons (hK'.trans _ hK _ hz) forall_vecEmpty))))
      change Tp₂W omega (Vs omega) (nx₃ M α) D Γ K g α z ↔ Tp₂W omega (Vs omega) (nx₃ M' α') D' Γ' K g' α' z at h1
      rwa [tp₂W_iff hM hQ h.1 (h.1.1.trans _ hKα _ hK) (nx₂_mem_nx₃ hM hα), tp₂W_iff hM' hQ' h'.1 (h'.1.1.trans _ hKα' _ hK) (nx₂_mem_nx₃ hM' hα')] at h1
    exact SetModel.ext fun z => ⟨fun hz => (h2 z (Tp_subset _ _ _ z hz)).1 hz, fun hz => (h2 z (Tp_subset _ _ _ z hz)).2 hz⟩

/-- The types over `C` in the second levels decide which types occur in the first levels, for `f` with `⟨s, ⟨f, g⟩⟩ ∈ Γ`. -/
theorem Hgt.new_iff {s u : V} (hC : IsLvl D K) (hCD' : K ∈ D') (h : Hgt M D Γ g α) (h' : Hgt M' D' Γ' g' α')
    (hT : Tp K (nx₂ M α) (tu g α D Γ) = Tp K (nx₂ M' α') (tu g' α' D' Γ')) {T : V} (hTK : T ∈ K) (hs : s ∈ K) (hu : u ∈ K) :
    (∃ f, opair s (opair f g) ∈ Γ ∧ u = Tp T (nx M α) (tu f α D Γ)) ↔ ∃ f, opair s (opair f g') ∈ Γ' ∧ u = Tp T (nx M' α') (tu f α' D' Γ') := by
  have hα := h.1.mem
  have hα' := h'.1.mem
  have hQ := isLvl_nx₂ hM hα
  have hQ' := isLvl_nx₂ hM' hα'
  have s₁ : ∀ {x}, x ∈ α → x ∈ nx₂ M α := fun hx => nx_sub_nx₂ hM hα _ (nx_sub hM h.1 _ hx)
  have s₁' : ∀ {x}, x ∈ α' → x ∈ nx₂ M' α' := fun hx => nx_sub_nx₂ hM' hα' _ (nx_sub hM' h'.1 _ hx)
  have hKα := h.1.trans _ h.2.1 _ hC.mem
  have hKα' := h'.1.trans _ h'.2.1 _ hCD'
  have h1 := Tp_iff (V := V) (P := fun _ c => NewW (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9)) (by prove_dl)
    ![some (.inl 0), some (.inl 1), none, some (.inr 2), some (.inr 3), some (.inl 2), some (.inr 0), some (.inr 1), some (.inl 3), some (.inl 4)]
    (x := ![omega, Vs omega, T, s, u]) (e := ![g, α, D, Γ]) (e' := ![g', α', D', Γ']) hT hC.isPar
    (forall_vecCons hC.nat (forall_vecCons hC.codes (forall_vecCons hTK (forall_vecCons hs (forall_vecCons hu forall_vecEmpty))))) hQ.trans hQ'.trans
    (fun x hx => s₁ (h.1.trans _ hKα _ hx)) (fun x hx => s₁' (h'.1.trans _ hKα' _ hx))
    (hQ.tu_mem (s₁ h.2.2.2) (nx_sub_nx₂ hM hα _ (hM.mem_nx hα)) (s₁ h.2.1) (s₁ h.2.2.1))
    (hQ'.tu_mem (s₁' h'.2.2.2) (nx_sub_nx₂ hM' hα' _ (hM'.mem_nx hα')) (s₁' h'.2.1) (s₁' h'.2.2.1))
  change NewW omega (Vs omega) (nx₂ M α) D Γ T g α s u ↔ NewW omega (Vs omega) (nx₂ M' α') D' Γ' T g' α' s u at h1
  rwa [newW_iff hM h (h.1.trans _ hKα _ hTK), newW_iff hM' h' (h'.1.trans _ hKα' _ hTK)] at h1

/-- The types in the first levels decide the elasticity and the types in `α`, without `α` in the tuple. -/
theorem Hgt.elastic₀_iff {T : V} (hD : GL M D) (hD' : GL M' D') (hK : IsLvl D K) (hKD' : K ∈ D') (h : Hgt M D Γ g α) (h' : Hgt M' D' Γ' g' α')
    (hT : Tp K (nx M α) (tu g α D Γ) = Tp K (nx M' α') (tu g' α' D' Γ')) (hTK : T ∈ K) :
    (Elastic D T α (tu g ∅ D Γ) ↔ Elastic D' T α' (tu g' ∅ D' Γ')) ∧ Tp T α (tu g ∅ D Γ) = Tp T α' (tu g' ∅ D' Γ') := by
  have hα := h.1.mem
  have hα' := h'.1.mem
  have hQ := hM.isLvl_nx hα
  have hQ' := hM'.isLvl_nx hα'
  have s₁ := nx_sub hM h.1
  have s₁' := nx_sub hM' h'.1
  have hKα := h.1.trans _ h.2.1 _ hK.mem
  have hKα' := h'.1.trans _ h'.2.1 _ hKD'
  have ht := hQ.tu_mem (s₁ _ h.2.2.2) (hM.mem_nx hα) (s₁ _ h.2.1) (s₁ _ h.2.2.1)
  have ht' := hQ'.tu_mem (s₁' _ h'.2.2.2) (hM'.mem_nx hα') (s₁' _ h'.2.1) (s₁' _ h'.2.2.1)
  have key := fun {N k : ℕ} {P : ∀ A : ZModel.{u}, (Fin N → A) → Prop} (hP : D0 P) (gm : Fin N → Option (Fin k ⊕ Fin 4)) (x : Fin k → V) (hx : ∀ i, x i ∈ K) =>
    Tp_iff (V := V) hP gm (K := K) (x := x) (e := ![g, α, D, Γ]) (e' := ![g', α', D', Γ']) hT hK.isPar hx hQ.trans hQ'.trans
      (fun x hx => s₁ _ (h.1.trans _ hKα _ hx)) (fun x hx => s₁' _ (h'.1.trans _ hKα' _ hx)) ht ht'
  constructor
  · have h1 := key (P := fun _ c => Ela₀W (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)) (by prove_dl)
      ![some (.inl 0), some (.inl 1), none, some (.inr 2), some (.inr 3), some (.inl 2), some (.inr 0), some (.inr 1)] ![omega, Vs omega, T]
      (forall_vecCons hK.nat (forall_vecCons hK.codes (forall_vecCons hTK forall_vecEmpty)))
    change Ela₀W omega (Vs omega) (nx M α) D Γ T g α ↔ Ela₀W omega (Vs omega) (nx M' α') D' Γ' T g' α' at h1
    rwa [ela₀W_iff hM hQ hD h (hM.mem_nx hα), ela₀W_iff hM' hQ' hD' h' (hM'.mem_nx hα')] at h1
  · have h2 : ∀ z, z ∈ T → (z ∈ Tp T α (tu g ∅ D Γ) ↔ z ∈ Tp T α' (tu g' ∅ D' Γ')) := fun z hz => by
      have h1 := key (P := fun _ c => Tp₀W (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)) (by prove_dl)
        ![some (.inl 0), some (.inl 1), none, some (.inr 2), some (.inr 3), some (.inl 2), some (.inr 0), some (.inr 1), some (.inl 3)] ![omega, Vs omega, T, z]
        (forall_vecCons hK.nat (forall_vecCons hK.codes (forall_vecCons hTK (forall_vecCons (hK.trans _ hTK _ hz) forall_vecEmpty))))
      change Tp₀W omega (Vs omega) (nx M α) D Γ T g α z ↔ Tp₀W omega (Vs omega) (nx M' α') D' Γ' T g' α' z at h1
      rwa [tp₀W_iff hM hQ h (h.1.trans _ hKα _ hTK) (hM.mem_nx hα), tp₀W_iff hM' hQ' h' (h'.1.trans _ hKα' _ hTK) (hM'.mem_nx hα')] at h1
    exact SetModel.ext fun z => ⟨fun hz => (h2 z (Tp_subset _ _ _ z hz)).1 hz, fun hz => (h2 z (Tp_subset _ _ _ z hz)).2 hz⟩

/-- The types in two levels `α`, `α'` decide which types `⟨g, β, D, Γ⟩` has for the lower heights `β`. -/
theorem Hgt.low_iff {C w : V} (hC : IsLvl D C) (hCD' : C ∈ D') (h : Hgt M D Γ g α) (h' : Hgt M' D' Γ' g' α')
    (hT : Tp C α (tu g ∅ D Γ) = Tp C α' (tu g' ∅ D' Γ')) (hK : K ∈ C) (hw : w ∈ C) (hKD : K ∈ D) (hKD' : K ∈ D') :
    (∃ β, nx₃ M β ∈ α ∧ Ty M D Γ K g β w) ↔ ∃ β, nx₃ M' β ∈ α' ∧ Ty M' D' Γ' K g' β w := by
  have h1 := Tp_iff (V := V) (P := fun _ c => LowW (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)) (by prove_dl)
    ![some (.inl 0), some (.inl 1), none, some (.inr 2), some (.inr 3), some (.inl 2), some (.inr 0), some (.inl 3)]
    (x := ![omega, Vs omega, K, w]) (e := ![g, ∅, D, Γ]) (e' := ![g', ∅, D', Γ']) hT hC.isPar
    (forall_vecCons hC.nat (forall_vecCons hC.codes (forall_vecCons hK (forall_vecCons hw forall_vecEmpty)))) h.1.trans h'.1.trans
    (h.1.trans _ (h.1.trans _ h.2.1 _ hC.mem)) (h'.1.trans _ (h'.1.trans _ h'.2.1 _ hCD')) (h.1.tu_mem h.2.2.2 h.1.empty_mem h.2.1 h.2.2.1)
    (h'.1.tu_mem h'.2.2.2 h'.1.empty_mem h'.2.1 h'.2.2.1)
  change LowW omega (Vs omega) α D Γ K g w ↔ LowW omega (Vs omega) α' D' Γ' K g' w at h1
  rwa [lowW_iff hM h.1 hKD, lowW_iff hM' h'.1 hKD'] at h1

end

/-- **Indiscernible heights.** If `c` and `c'` have the same type over `R` in the next levels, then they agree about elasticity and types for tuples from `R`. -/
theorem indisc_iff {M D Γ g c c' R T : V} (hM : IsMdl M) (hD : GL M D) (hR : IsLvl M R) (h : Hgt M D Γ g c) (h' : Hgt M D Γ g c')
    (hT : Tp R (nx M c) (nst ![c]) = Tp R (nx M c') (nst ![c'])) (hRc : R ∈ c) (hRc' : R ∈ c') (hDR : D ∈ R) (hΓ : Γ ∈ R) (hg : g ∈ R) (hTD : T ∈ D) :
    (Elastic D T c (tu g ∅ D Γ) ↔ Elastic D T c' (tu g ∅ D Γ)) ∧ Tp T c (tu g ∅ D Γ) = Tp T c' (tu g ∅ D Γ) := by
  have hc := h.1.mem
  have hc' := h'.1.mem
  have hQ := hM.isLvl_nx hc
  have hQ' := hM.isLvl_nx hc'
  have s₁ := nx_sub hM h.1
  have s₁' := nx_sub hM h'.1
  have hTR := hR.trans _ hDR _ hTD
  have ht : ∀ {b : V}, IsLvl M b → c ∈ b → nst ![c] ∈ b := fun hb h => hb.opair_mem h hb.empty_mem
  have ht' : ∀ {b : V}, IsLvl M b → c' ∈ b → nst ![c'] ∈ b := fun hb h => hb.opair_mem h hb.empty_mem
  have key := fun {N k : ℕ} {P : ∀ A : ZModel.{u}, (Fin N → A) → Prop} (hP : D0 P) (gm : Fin N → Option (Fin k ⊕ Fin 1)) (x : Fin k → V) (hx : ∀ i, x i ∈ R) =>
    Tp_iff (V := V) hP gm (K := R) (x := x) (e := ![c]) (e' := ![c']) hT hR.isPar hx hQ.trans hQ'.trans
      (fun x hx => s₁ _ (h.1.trans _ hRc _ hx)) (fun x hx => s₁' _ (h'.1.trans _ hRc' _ hx)) (ht hQ (hM.mem_nx hc)) (ht' hQ' (hM.mem_nx hc'))
  constructor
  · have h1 := key (P := fun _ c => Ela₀W (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7)) (by prove_dl)
      ![some (.inl 0), some (.inl 1), none, some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inr 0)] ![omega, Vs omega, D, Γ, T, g]
      (forall_vecCons hR.nat (forall_vecCons hR.codes (forall_vecCons hDR (forall_vecCons hΓ (forall_vecCons hTR (forall_vecCons hg forall_vecEmpty))))))
    change Ela₀W omega (Vs omega) (nx M c) D Γ T g c ↔ Ela₀W omega (Vs omega) (nx M c') D Γ T g c' at h1
    rwa [ela₀W_iff hM hQ hD h (hM.mem_nx hc), ela₀W_iff hM hQ' hD h' (hM.mem_nx hc')] at h1
  · have h2 : ∀ z, z ∈ T → (z ∈ Tp T c (tu g ∅ D Γ) ↔ z ∈ Tp T c' (tu g ∅ D Γ)) := fun z hz => by
      have h1 := key (P := fun _ c => Tp₀W (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)) (by prove_dl)
        ![some (.inl 0), some (.inl 1), none, some (.inl 2), some (.inl 3), some (.inl 4), some (.inl 5), some (.inr 0), some (.inl 6)]
        ![omega, Vs omega, D, Γ, T, g, z] (forall_vecCons hR.nat (forall_vecCons hR.codes (forall_vecCons hDR (forall_vecCons hΓ (forall_vecCons hTR
          (forall_vecCons hg (forall_vecCons (hR.trans _ hTR _ hz) forall_vecEmpty)))))))
      change Tp₀W omega (Vs omega) (nx M c) D Γ T g c z ↔ Tp₀W omega (Vs omega) (nx M c') D Γ T g c' z at h1
      rwa [tp₀W_iff hM hQ h (h.1.trans _ hRc _ hTR) (hM.mem_nx hc), tp₀W_iff hM hQ' h' (h'.1.trans _ hRc' _ hTR) (hM.mem_nx hc')] at h1
    exact SetModel.ext fun z => ⟨fun hz => (h2 z (Tp_subset _ _ _ z hz)).1 hz, fun hz => (h2 z (Tp_subset _ _ _ z hz)).2 hz⟩

end SetModel
