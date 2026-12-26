module

public import UltimateL.Basic.SetTheory.UniformTerms

/-!
# Partition cardinals: definitions

* `IsClub l C`: `C` is a closed unbounded subset of the limit ordinal `l`.
* `Inc ζ C h`: the function `h : ζ × ω → C` is strictly increasing for the lexicographic order of `ζ × ω`. `bs S h` is the function of the block suprema,
  `w ↦ ⋃_n h(w, n)` for `w ∈ S`.
* `Hom l ζ`: every set of functions from `ζ` to `l` has a homogeneous club, for the functions of block type.
* `IsPC l`: `l` is an uncountable regular cardinal with `Hom l ζ` for all `ζ ∈ l`.

All of them are defined by the same formulas in all models of ZF.

## References

* A. S. Kechris, E. M. Kleinberg, Y. N. Moschovakis, W. H. Woodin, *The axiom of determinacy, strong partition properties and nonsingular measures*, Cabal Seminar 77–79 (1981).
* P. B. Larson, *Extensions of the axiom of determinacy*, Chapter 5.
-/

@[expose] public section

namespace SetModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `C` is closed and unbounded in the limit ordinal `l`. -/
def IsClub (l C : V) : Prop := C ⊆ l ∧ (∀ α, α ∈ l → ∃ β, β ∈ C ∧ α ∈ β) ∧
  ∀ α, α ∈ l → (∃ β, β ∈ α) → (∀ β, β ∈ α → ∃ γ, γ ∈ C ∧ γ ∈ α ∧ β ∈ γ) → α ∈ C

omit [IsZF V] in
@[defn] protected theorem DP.isClub {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsClub (f c) (g c) := by
  unfold SetModel.IsClub; prove_def

/-- The function `h : ζ × ω → C` is strictly increasing for the lexicographic order. -/
def Inc (ζ C h : V) : Prop := IsFunc h (prod ζ omega) C ∧ ∀ ξ n ξ' n', ξ ∈ ζ → n ∈ (omega : V) → ξ' ∈ ζ → n' ∈ (omega : V) →
  ξ ∈ ξ' ∨ (ξ = ξ' ∧ n ∈ n') → app h (opair ξ n) ∈ app h (opair ξ' n')

@[defn] protected theorem DP.inc {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => Inc (f c) (g c) (h c) := by
  unfold SetModel.Inc; prove_def

/-- The block suprema of `h : S × ω → l`: the function `w ↦ ⋃_n h(w, n)` on `S`. -/
noncomputable def bs (S h : V) : V := lam S fun w => bigU omega fun n => app h (opair w n)

@[defn] protected theorem DT.bs {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => bs (f c) (g c) := by unfold SetModel.bs; prove_def

/-- The partition relation `l → (l)^ζ` for functions of block type: for every set `A` of functions from `ζ` to `l` there is a club `C` such that the functions `bs ζ h` with
`h : ζ × ω → C` strictly increasing are all in `A`, or all outside `A`. -/
def Hom (l ζ : V) : Prop := ∀ A, A ⊆ funcs ζ l → ∃ C, IsClub l C ∧ ((∀ h, Inc ζ C h → bs ζ h ∈ A) ∨ ∀ h, Inc ζ C h → bs ζ h ∉ A)

@[defn] protected theorem DP.hom {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => Hom (f c) (g c) := by unfold SetModel.Hom; prove_def

/-- `l` is a partition cardinal: an uncountable regular cardinal with the partition relation `Hom l ζ` for all `ζ ∈ l`. -/
def IsPC (l : V) : Prop := IsReg l ∧ omega ∈ l ∧ IsCard l ∧ ∀ ζ, ζ ∈ l → Hom l ζ

@[defn] protected theorem DP.isPC {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsPC (f c) := by unfold SetModel.IsPC; prove_def

end Defs

/-! ### Uniform definitions -/

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isClub (hf : UT f) (hg : UT g) : UP fun A c => IsClub (f A c) (g A c) := by unfold SetModel.IsClub; prove_up

@[defnu] protected theorem UP.inc (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => Inc (f A c) (g A c) (h A c) := by unfold SetModel.Inc; prove_up

@[defnu] protected theorem UT.bs (hf : UT f) (hg : UT g) : UT fun A c => bs (f A c) (g A c) := by unfold SetModel.bs; prove_up

@[defnu] protected theorem UP.hom (hf : UT f) (hg : UT g) : UP fun A c => Hom (f A c) (g A c) := by unfold SetModel.Hom; prove_up

@[defnu] protected theorem UP.isPC (hf : UT f) : UP fun A c => IsPC (f A c) := by unfold SetModel.IsPC IsReg IsLim IsCard LeC IsInj; prove_up

end Uniform

end SetModel
