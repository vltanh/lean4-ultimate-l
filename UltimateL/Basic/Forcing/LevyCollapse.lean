module

public import UltimateL.Basic.Forcing.Extension
public import UltimateL.Basic.SetTheory.Stationary

/-!
# The Levy collapse

`levyCol δ` is the forcing notion `Col(ω, <δ)`, which makes every ordinal below `δ` countable: its conditions are the finite partial
functions `p` on `δ × ω` with `p(α, n) ∈ α`, ordered by reverse inclusion.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The set of the conditions of `Col(ω, <δ)`. -/
noncomputable def colP (δ : V) : V := sep (fins (prod (prod δ omega) δ)) fun p =>
  (∀ z β γ, opair z β ∈ p → opair z γ ∈ p → β = γ) ∧ ∀ α n β, opair (opair α n) β ∈ p → β ∈ α

@[defn] protected theorem DT.colP {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => colP (f c) := by unfold SetModel.colP; prove_def

theorem mem_colP {δ p : V} : p ∈ colP δ ↔ p ∈ fins (prod (prod δ omega) δ) ∧
    (∀ z β γ, opair z β ∈ p → opair z γ ∈ p → β = γ) ∧ ∀ α n β, opair (opair α n) β ∈ p → β ∈ α := by
  rw [colP, mem_sep]

/-- The order of `Col(ω, <δ)`. -/
noncomputable def colR (δ : V) : V := sep (prod (colP δ) (colP δ)) fun z => ∃ q p, z = opair q p ∧ p ⊆ q

@[defn] protected theorem DT.colR {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => colR (f c) := by unfold SetModel.colR; prove_def

theorem le_colR {δ q p : V} : Le (colP δ) (colR δ) q p ↔ q ∈ colP δ ∧ p ∈ colP δ ∧ p ⊆ q := by
  unfold Le
  refine and_congr_right fun hq => and_congr_right fun hp => ?_
  rw [colR, mem_sep, opair_mem_prod]
  constructor
  · rintro ⟨-, q', p', h, h'⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    exact h'
  · exact fun h => ⟨⟨hq, hp⟩, q, p, rfl, h⟩

/-- The Levy collapse `Col(ω, <δ)`. -/
noncomputable def levyCol (δ : V) : ForcingNotion V where
  P := colP δ
  R := colR δ
  isPoset := ⟨⟨∅, mem_colP.2 ⟨empty_mem_fins _, fun _ _ _ h => (notMem_empty _ h).elim,
      fun _ _ _ h => (notMem_empty _ h).elim⟩⟩,
    fun p hp => le_colR.2 ⟨hp, hp, Subset.refl _⟩, fun p q r h h' => by
      obtain ⟨h1, -, h2⟩ := le_colR.1 h
      obtain ⟨-, h3, h4⟩ := le_colR.1 h'
      exact le_colR.2 ⟨h1, h3, fun x hx => h2 x (h4 x hx)⟩⟩

end SetModel
