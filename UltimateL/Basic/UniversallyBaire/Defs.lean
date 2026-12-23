module

public import UltimateL.Basic.UniversallyBaire.Trees

/-!
# Universally Baire sets of reals

A set of reals `A` is universally Baire when for every topological space `(X, τ)` and every continuous `f : X → ℝ` the
preimage of `A` has the property of Baire (`IsUB`). The set of all of them is `uBs V`. The space `ℝ` is `ω^ω` with the product
topology, whose open sets are given by `IsOpenR`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- `τ` is a topology on `X`. -/
def IsTop (X τ : V) : Prop :=
  (∀ U, U ∈ τ → U ⊆ X) ∧ X ∈ τ ∧ (∀ U W, U ∈ τ → W ∈ τ → U ∩ W ∈ τ) ∧ ∀ S, S ⊆ τ → sUnion S ∈ τ

@[defn] protected theorem DP.isTop {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsTop (f c) (g c) := by
  unfold SetModel.IsTop; prove_def

/-- `O` is an open set of reals: with each `x` it contains all reals that agree with `x` on some `n`. -/
def IsOpenR (O : V) : Prop := O ⊆ Rl V ∧ ∀ x, x ∈ O → ∃ n, n ∈ (omega : V) ∧ ∀ y, y ∈ Rl V → rst y n = rst x n → y ∈ O

@[defn] protected theorem DP.isOpenR {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsOpenR (f c) := by
  unfold SetModel.IsOpenR; prove_def

/-- The preimage of `A` under the function `f` with domain `X`. -/
noncomputable def pre (X f A : V) : V := sep X fun x => app f x ∈ A

@[defn] protected theorem DT.pre {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => pre (f c) (g c) (h c) := by unfold SetModel.pre; prove_def

theorem mem_pre {X f A x : V} : x ∈ pre X f A ↔ x ∈ X ∧ app f x ∈ A := by rw [pre, mem_sep]

/-- `f` is a continuous function from the space `(X, τ)` to the reals. -/
def IsContR (X τ f : V) : Prop := IsFunc f X (Rl V) ∧ ∀ O, IsOpenR O → pre X f O ∈ τ

@[defn] protected theorem DP.isContR {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsContR (f c) (g c) (h c) := by unfold SetModel.IsContR; prove_def

/-- `N` is nowhere dense in the space with the topology `τ`: every nonempty open set has a nonempty open subset that is
disjoint from `N`. -/
def IsNwd (τ N : V) : Prop :=
  ∀ U, U ∈ τ → (∃ x, x ∈ U) → ∃ W, W ∈ τ ∧ (∃ x, x ∈ W) ∧ W ⊆ U ∧ ∀ x, x ∈ W → x ∉ N

omit [IsZFC V] in
@[defn] protected theorem DP.isNwd {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsNwd (f c) (g c) := by
  unfold SetModel.IsNwd; prove_def

/-- The set `B` has the property of Baire in the space `(X, τ)`: for some open `U`, the symmetric difference of `B` and `U` is
covered by countably many nowhere dense sets. -/
def HasBP (X τ B : V) : Prop :=
  ∃ U, U ∈ τ ∧ ∃ N, IsFn N omega ∧ (∀ k, k ∈ (omega : V) → IsNwd τ (app N k)) ∧
    ∀ x, x ∈ X → (∀ k, k ∈ (omega : V) → x ∉ app N k) → (x ∈ B ↔ x ∈ U)

@[defn] protected theorem DP.hasBP {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => HasBP (f c) (g c) (h c) := by unfold SetModel.HasBP; prove_def

/-- **Definition 3.1** (`def:UB`). `A` is a universally Baire set of reals: its preimage under every continuous function from a topological space has the property of
Baire. -/
def IsUB (A : V) : Prop :=
  A ⊆ Rl V ∧ ∀ X τ f, IsTop X τ → IsContR X τ f → HasBP X τ (pre X f A)

@[defn] protected theorem DP.isUB {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsUB (f c) := by
  unfold SetModel.IsUB; prove_def

variable (V) in
/-- The set of the universally Baire sets of reals. -/
noncomputable def uBs : V := sep (power (Rl V)) IsUB

@[defn] protected theorem DT.uBs : DT fun _ : Fin n → V => uBs V := .const _

theorem mem_uBs {A : V} : A ∈ uBs V ↔ IsUB A := by
  rw [uBs, mem_sep, mem_power]
  exact and_iff_right_of_imp fun h => h.1

end SetModel
