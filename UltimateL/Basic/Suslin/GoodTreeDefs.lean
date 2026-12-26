module

public import UltimateL.Basic.Suslin.SuslinTrees
public import UltimateL.Basic.Reflection.CompareTrees

/-!
# Good trees

Let `T` be a tree on `ω × κ` and `U = p[T]` its projection. The structure `IsGT e κ T Ξ` collects the properties of `U` as a universal set for a class of sets of reals with the scale property: the
relations that are used are the sections of `U` at the numbers `e 0`, …, `e 4`.

* `x ≤ₙ y` is `LeN (num (e 0)) U n x y`, that is, `⟨e₀, n, x, y⟩ ∈ U`, and `x <ₙ y` is `LeN (num (e 1)) U n x y`.
* (G1) `κ` is an infinite ordinal, and `T` is a tree on `ω × κ`.
* (G2) `IsGTNorms`: the relations `≤ₙ` and `<ₙ` are those of a scale on `U`, whose first norm maps `U` onto `κ`.
* (G3) `IsGTCodes`: for `x ∈ U` the sections of `U` at `⟨e₂, x⟩` and at `⟨e₃, x⟩` are the set `InC` of the codes `⟨n, z, z'⟩` with `x ≤₀ z`, `x ≤₀ z'` and `⟨e₀, 0, x, z⟩ ≤ₙ ⟨e₀, 0, x, z'⟩`,
  and its complement.
* (G4) `IsGTList`: `Ξ x` is a sequence of reals of countable length, and `⟨e₄, x, u, z⟩ ∈ U` if and only if `u` codes an ordinal `β` below the length and `z` is the member `β` of the sequence.
* (G5) `IsGTUniv`: every projection of a tree on `ω × κ` is a section of `U`.
* (G6) `κ` is regular and uncountable.

`Last κ T` says that every Suslin set of reals is the projection of a tree on `ω × κ`, and that the complement of `p[T]` is not Suslin.

## References

* J. R. Steel, *The derived model theorem*.
* Y. N. Moschovakis, *Descriptive set theory*, Sections 4B, 6C and 7D.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The relation number `n` in the section of `U` at `a`: `⟨a, n, x, y⟩ ∈ U`. -/
def LeN (a U n x y : V) : Prop := mk a (mk n (jn x y)) ∈ U

@[defn] protected theorem DP.leN {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => LeN (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.LeN; prove_def

/-- The sequence `φ` is a scale on `U`, its first norm maps `U` onto `κ`, and its norms give the relations `LeN a U m` and `LeN b U m`. A real outside of `U` is above all members of `U`. -/
structure IsGTNorms (a b κ U φ : V) : Prop where
  semi : IsSemiscale φ U
  lsc : ∀ s x m, m ∈ (omega : V) → IsFunc s omega U → x ∈ Rl V → ConvR s x → (∀ m, m ∈ (omega : V) → EvConst (app φ m) s) →
    ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → app (app φ m) x ⊆ app (app φ m) (app s i)
  onto : ∀ β, β ∈ κ ↔ ∃ x, x ∈ U ∧ app (app φ ∅) x = β
  le : ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (LeN a U m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app φ m) x ⊆ app (app φ m) y))
  lt : ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (LeN b U m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app φ m) x ∈ app (app φ m) y))

theorem isGTNorms_iff {a b κ U φ : V} : IsGTNorms a b κ U φ ↔ IsSemiscale φ U ∧
    (∀ s x m, m ∈ (omega : V) → IsFunc s omega U → x ∈ Rl V → ConvR s x → (∀ m, m ∈ (omega : V) → EvConst (app φ m) s) →
      ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → app (app φ m) x ⊆ app (app φ m) (app s i)) ∧
    (∀ β, β ∈ κ ↔ ∃ x, x ∈ U ∧ app (app φ ∅) x = β) ∧
    (∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (LeN a U m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app φ m) x ⊆ app (app φ m) y))) ∧
    ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (LeN b U m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app φ m) x ∈ app (app φ m) y)) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

@[defn] protected theorem DP.isGTNorms {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => IsGTNorms (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by simp only [isGTNorms_iff]; prove_def

/-- The real `v` is a code `⟨n, z, z'⟩` with `x ≤₀ z`, `x ≤₀ z'` and `⟨a, 0, x, z⟩ ≤ₙ ⟨a, 0, x, z'⟩`, for the relations in the section of `U` at `a`. -/
def InC (a U x v : V) : Prop := ∃ m z z', m ∈ (omega : V) ∧ z ∈ Rl V ∧ z' ∈ Rl V ∧ v = mk m (jn z z') ∧ LeN a U ∅ x z ∧ LeN a U ∅ x z' ∧
  LeN a U m (mk a (mk ∅ (jn x z))) (mk a (mk ∅ (jn x z')))

@[defn] protected theorem DP.inC {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => InC (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.InC; prove_def

/-- For `x ∈ U` the sections of `U` at `⟨c, x⟩` and `⟨c', x⟩` are the set `InC a U x` and its complement. -/
def IsGTCodes (a c c' U : V) : Prop := ∀ x v, x ∈ U → v ∈ Rl V → (mk c (jn x v) ∈ U ↔ InC a U x v) ∧ (mk c' (jn x v) ∈ U ↔ ¬ InC a U x v)

@[defn] protected theorem DP.isGTCodes {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => IsGTCodes (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.IsGTCodes; prove_def

/-- For each real `x`, `Ξ x` is a sequence of reals of countable length, and `⟨r, x, u, z⟩ ∈ U` if and only if `u` codes an ordinal `β` below the length and `z` is the member `β`. -/
structure IsGTList (r U Ξ : V) : Prop where
  isOrd : ∀ x, x ∈ Rl V → IsOrd (dom (app Ξ x))
  ctbl : ∀ x, x ∈ Rl V → dom (app Ξ x) ≼ᶜ omega
  isFunc : ∀ x, x ∈ Rl V → IsFunc (app Ξ x) (dom (app Ξ x)) (Rl V)
  mem_iff : ∀ x u z, x ∈ Rl V → u ∈ Rl V → z ∈ Rl V → (tp4 r x u z ∈ U ↔ ∃ β, β ∈ dom (app Ξ x) ∧ OrdCode u β ∧ z = app (app Ξ x) β)

theorem isGTList_iff {r U Ξ : V} : IsGTList r U Ξ ↔ (∀ x, x ∈ Rl V → IsOrd (dom (app Ξ x))) ∧ (∀ x, x ∈ Rl V → dom (app Ξ x) ≼ᶜ omega) ∧
    (∀ x, x ∈ Rl V → IsFunc (app Ξ x) (dom (app Ξ x)) (Rl V)) ∧
    ∀ x u z, x ∈ Rl V → u ∈ Rl V → z ∈ Rl V → (tp4 r x u z ∈ U ↔ ∃ β, β ∈ dom (app Ξ x) ∧ OrdCode u β ∧ z = app (app Ξ x) β) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

@[defn] protected theorem DP.isGTList {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DP fun c => IsGTList (f₁ c) (f₂ c) (f₃ c) := by
  simp only [isGTList_iff]; prove_def

/-- Every projection of a tree on `ω × κ` is a section of `U`. -/
def IsGTUniv (κ U : V) : Prop := ∀ E, IsSus κ E → ∃ i w, i ∈ (omega : V) ∧ w ∈ Rl V ∧ ∀ y, y ∈ Rl V → (y ∈ E ↔ mk i (jn w y) ∈ U)

@[defn] protected theorem DP.isGTUniv {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsGTUniv (f c) (g c) := by unfold SetModel.IsGTUniv; prove_def

/-- `T` is a good tree on `ω × κ`, for the numbers `e` of the sections and the lists `Ξ`. -/
structure IsGT (e : Fin 5 → ℕ) (κ T Ξ : V) : Prop where
  ord : IsOrd κ
  inf : omega ⊆ κ
  tree : IsTreeOn T κ
  norms : ∃ φ, IsGTNorms (num (e 0)) (num (e 1)) κ (proj T κ) φ
  codes : IsGTCodes (num (e 0)) (num (e 2)) (num (e 3)) (proj T κ)
  list : IsGTList (num (e 4)) (proj T κ) Ξ
  univ : IsGTUniv κ (proj T κ)
  reg : IsReg κ
  unc : omega ∈ κ

theorem isGT_iff {e : Fin 5 → ℕ} {κ T Ξ : V} : IsGT e κ T Ξ ↔ IsOrd κ ∧ omega ⊆ κ ∧ IsTreeOn T κ ∧ (∃ φ, IsGTNorms (num (e 0)) (num (e 1)) κ (proj T κ) φ) ∧
    IsGTCodes (num (e 0)) (num (e 2)) (num (e 3)) (proj T κ) ∧ IsGTList (num (e 4)) (proj T κ) Ξ ∧ IsGTUniv κ (proj T κ) ∧ IsReg κ ∧ omega ∈ κ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

@[defn] protected theorem DP.isGT {e : Fin 5 → ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => IsGT e (f c) (g c) (h c) := by
  simp only [isGT_iff]; prove_def

/-- Every Suslin set of reals is the projection of a tree on `ω × κ`, and the complement of the projection of `T` is not Suslin. -/
def Last (κ T : V) : Prop := (∀ E, IsSuslin E → IsSus κ E) ∧ ¬ IsSuslin (Rl V \ proj T κ)

@[defn] protected theorem DP.last {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => Last (f c) (g c) := by unfold SetModel.Last; prove_def

end Defs

section Uniform

variable {n : ℕ} {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.leN (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => LeN (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.LeN; prove_up

@[defnu] protected theorem UP.isGTNorms (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => IsGTNorms (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by simp only [isGTNorms_iff]; prove_up

@[defnu] protected theorem UP.inC (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UP fun A c => InC (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold SetModel.InC; prove_up

@[defnu] protected theorem UP.isGTCodes (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UP fun A c => IsGTCodes (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold SetModel.IsGTCodes; prove_up

@[defnu] protected theorem UP.isGTList (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UP fun A c => IsGTList (f₁ A c) (f₂ A c) (f₃ A c) := by
  simp only [isGTList_iff, LeC, IsInj]; prove_up

@[defnu] protected theorem UP.isGTUniv (h₁ : UT f₁) (h₂ : UT f₂) : UP fun A c => IsGTUniv (f₁ A c) (f₂ A c) := by unfold SetModel.IsGTUniv; prove_up

@[defnu] protected theorem UP.isGT {e : Fin 5 → ℕ} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UP fun A c => IsGT e (f₁ A c) (f₂ A c) (f₃ A c) := by
  simp only [isGT_iff, IsReg, IsTreeOn]; prove_up

@[defnu] protected theorem UP.last (h₁ : UT f₁) (h₂ : UT f₂) : UP fun A c => Last (f₁ A c) (f₂ A c) := by unfold SetModel.Last; prove_up

end Uniform

end SetModel
