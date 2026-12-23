module

public import UltimateL.Basic.SetTheory.Cardinals
public import UltimateL.Basic.SetTheory.Elementary

/-!
# Normal measures and supercompact cardinals

`IsNormalMeasure U δ X` says that `U` is a `δ`-complete, fine and normal ultrafilter on `Pk δ X`, the
set of subsets of `X` of size less than `δ`. A cardinal `δ` is supercompact when for every ordinal
`lam ≥ δ` there is such a `U` on `Pk δ lam`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZ V] {n : ℕ}

/-- The set of subsets of `X` of size less than `δ`. -/
noncomputable def Pk (δ X : V) : V := sep (power X) fun s => SizeLt s δ

@[defn] protected theorem DT.Pk {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => Pk (f c) (g c) := by unfold SetModel.Pk; prove_def

@[simp] theorem mem_Pk {δ X s : V} : s ∈ Pk δ X ↔ s ⊆ X ∧ SizeLt s δ := by
  rw [Pk, mem_sep, mem_power]

/-- `U` is a `δ`-complete fine normal ultrafilter on `Pk δ X`. -/
structure IsNormalMeasure (U δ X : V) : Prop where
  subset : ∀ A, A ∈ U → A ⊆ Pk δ X
  empty_notMem : ∅ ∉ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ Pk δ X → B ∈ U
  ultra : ∀ A, A ⊆ Pk δ X → A ∈ U ∨ Pk δ X \ A ∈ U
  complete : ∀ α f, α ∈ δ → IsFunc f α U → sep (Pk δ X) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ∈ U
  fine : ∀ x, x ∈ X → sep (Pk δ X) (fun s => x ∈ s) ∈ U
  normal : ∀ f, IsFunc f (Pk δ X) X → sep (Pk δ X) (fun s => app f s ∈ s) ∈ U →
    ∃ x, sep (Pk δ X) (fun s => app f s = x) ∈ U

theorem isNormalMeasure_iff {U δ X : V} : IsNormalMeasure U δ X ↔ (∀ A, A ∈ U → A ⊆ Pk δ X) ∧
    ∅ ∉ U ∧ (∀ A, ∀ B, A ∈ U → A ⊆ B → B ⊆ Pk δ X → B ∈ U) ∧
    (∀ A, A ⊆ Pk δ X → A ∈ U ∨ Pk δ X \ A ∈ U) ∧
    (∀ α, ∀ f, α ∈ δ → IsFunc f α U → sep (Pk δ X) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ∈ U) ∧
    (∀ x, x ∈ X → sep (Pk δ X) (fun s => x ∈ s) ∈ U) ∧
    ∀ f, IsFunc f (Pk δ X) X → sep (Pk δ X) (fun s => app f s ∈ s) ∈ U →
      ∃ x, sep (Pk δ X) (fun s => app f s = x) ∈ U :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

@[defn] protected theorem DP.isNormalMeasure {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IsNormalMeasure (f c) (g c) (h c) :=
  DP.congr (by prove_def) fun _ => isNormalMeasure_iff

@[defn2] protected theorem DP2.isNormalMeasure {W : Type*} [L.Structure W] [IsZ W]
    {f g h : (Fin n → V) → V} {f' g' h' : (Fin n → W) → W} (hf : DT2 f f') (hg : DT2 g g')
    (hh : DT2 h h') : DP2 (fun c => IsNormalMeasure (f c) (g c) (h c))
      fun c => IsNormalMeasure (f' c) (g' c) (h' c) :=
  DP2.congr (by prove_same) (fun _ => isNormalMeasure_iff) fun _ => isNormalMeasure_iff

/-- `δ` is a supercompact cardinal. -/
def IsSupercompact (δ : V) : Prop :=
  IsOrd δ ∧ omega ∈ δ ∧ ∀ l, IsOrd l → δ ⊆ l → ∃ U, IsNormalMeasure U δ l

@[defn] protected theorem DP.isSupercompact {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsSupercompact (f c) := by unfold IsSupercompact; prove_def

end SetModel
