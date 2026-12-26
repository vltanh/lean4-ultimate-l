module

public import UltimateL.Basic.Determinacy.AxiomOfDeterminacy
public import UltimateL.Basic.Determinacy.RealFormulas
public import UltimateL.Basic.UniversallyBaire.SuslinSets

/-!
# Uniformization by scales

A set `C` of reals codes a sequence of relations `a ≤_n b` (`ScLe C n a b`): the real `⟨n, a, b⟩ = mk n (jn a b)` is in `C`. `ScaleOn C E` says that these relations are prewellorders of `E` that
form a scale. In every model of ZF with dependent choice for the reals, the set `UnS C` of the reals `jn y z` in `E` for which `z` is minimal in the order of the scale uniformizes `E`
(`ScaleOn.unif`).

## References

* Y. N. Moschovakis, *Descriptive set theory*, Sections 4B and 4E.
* A. S. Kechris and Y. N. Moschovakis, *Notes on the theory of scales*, Cabal Seminar 76–77.
-/

@[expose] public section

namespace SetModel

universe u v

section Scale

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Scales -/

/-- The relation `a ≤_m b` with the code `C`. -/
def ScLe (C m a b : V) : Prop := mk m (jn a b) ∈ C

/-- The sequence `a` of reals converges to `x`. -/
def ConvR (a x : V) : Prop := ∀ k, k ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → app (app a i) k = app x k

@[defn] protected theorem DP.scLe {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => ScLe (f c) (g c) (h c) (k c) := by
  unfold SetModel.ScLe; prove_def

@[defn] protected theorem DP.convR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => ConvR (f c) (g c) := by unfold SetModel.ConvR; prove_def

/-- `C` codes a scale on the set `E` of reals: the relations `≤_m` are prewellorders of `E`, and if a sequence in `E` converges to `x` and its members are eventually equivalent for each `≤_m`,
then `x ∈ E`, and `x ≤_m a_i` for all large `i`. -/
structure ScaleOn (C E : V) : Prop where
  sub_code : C ⊆ Rl V
  sub : E ⊆ Rl V
  field : ∀ m a b, m ∈ (omega : V) → a ∈ Rl V → b ∈ Rl V → ScLe C m a b → a ∈ E ∧ b ∈ E
  trans : ∀ m a b c, m ∈ (omega : V) → a ∈ E → b ∈ E → c ∈ E → ScLe C m a b → ScLe C m b c → ScLe C m a c
  total : ∀ m a b, m ∈ (omega : V) → a ∈ E → b ∈ E → ScLe C m a b ∨ ScLe C m b a
  least : ∀ m X, m ∈ (omega : V) → X ⊆ E → (∃ a, a ∈ X) → ∃ a, a ∈ X ∧ ∀ b, b ∈ X → ScLe C m a b
  lim : ∀ a x, IsFunc a omega E → x ∈ Rl V → ConvR a x →
    (∀ m, m ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → N ⊆ i → N ⊆ j → ScLe C m (app a i) (app a j)) →
    x ∈ E ∧ ∀ m, m ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → ScLe C m x (app a i)

theorem scaleOn_iff {C E : V} : ScaleOn C E ↔ C ⊆ Rl V ∧ E ⊆ Rl V ∧
    (∀ m a b, m ∈ (omega : V) → a ∈ Rl V → b ∈ Rl V → ScLe C m a b → a ∈ E ∧ b ∈ E) ∧
    (∀ m a b c, m ∈ (omega : V) → a ∈ E → b ∈ E → c ∈ E → ScLe C m a b → ScLe C m b c → ScLe C m a c) ∧
    (∀ m a b, m ∈ (omega : V) → a ∈ E → b ∈ E → ScLe C m a b ∨ ScLe C m b a) ∧
    (∀ m X, m ∈ (omega : V) → X ⊆ E → (∃ a, a ∈ X) → ∃ a, a ∈ X ∧ ∀ b, b ∈ X → ScLe C m a b) ∧
    ∀ a x, IsFunc a omega E → x ∈ Rl V → ConvR a x →
      (∀ m, m ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → N ⊆ i → N ⊆ j → ScLe C m (app a i) (app a j)) →
      x ∈ E ∧ ∀ m, m ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → ScLe C m x (app a i) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

@[defn] protected theorem DP.scaleOn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => ScaleOn (f c) (g c) :=
  DP.congr (by prove_def) fun _ => scaleOn_iff

/-! ### The order of the sections -/

/-- The reals `z'` and `z` are equivalent below `m` in the section at `y`: `jn y z'` and `jn y z` are equivalent for `≤_i`, and `z' (i) = z (i)`, for all `i < m`. -/
def ScEq (C y m z' z : V) : Prop := ∀ i, i ∈ m → (ScLe C i (jn y z') (jn y z) ∧ ScLe C i (jn y z) (jn y z')) ∧ app z' i = app z i

/-- `z'` is below `z` in the section at `y`, and they differ first at `m`. -/
def ScLtAt (C y m z' z : V) : Prop := ScEq C y m z' z ∧ ScLe C m (jn y z') (jn y z) ∧ (ScLe C m (jn y z) (jn y z') → app z' m ∈ app z m)

/-- The order of the section at `y`: at the first `m` where `z'` and `z` differ, `jn y z' <_m jn y z`, or these are equivalent for `≤_m` and `z' (m) < z (m)`. -/
def ScLt (C y z' z : V) : Prop := ∃ m, m ∈ (omega : V) ∧ ScLtAt C y m z' z

/-- The set of the reals `jn y z` in the field of the scale such that `z` is minimal in the order of the section at `y`. -/
noncomputable def UnS (C : V) : V := sep (Rl V) fun v => ScLe C ∅ v v ∧ ∀ z', z' ∈ Rl V → ScLe C ∅ (jn (evn v) z') (jn (evn v) z') → ¬ ScLt C (evn v) z' (odd v)

section Def

variable {f g h k l : (Fin n → V) → V}

@[defn] protected theorem DP.scEq (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hl : DT l) : DP fun c => ScEq (f c) (g c) (h c) (k c) (l c) := by
  unfold SetModel.ScEq; prove_def

@[defn] protected theorem DP.scLtAt (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hl : DT l) : DP fun c => ScLtAt (f c) (g c) (h c) (k c) (l c) := by
  unfold SetModel.ScLtAt; prove_def

@[defn] protected theorem DP.scLt (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => ScLt (f c) (g c) (h c) (k c) := by unfold SetModel.ScLt; prove_def

@[defn] protected theorem DT.unS (hf : DT f) : DT fun c => UnS (f c) := by unfold SetModel.UnS; prove_def

end Def

theorem unS_subset {C : V} : UnS C ⊆ Rl V := fun _ h => ((mem_sep).1 h).1

theorem jn_mem_unS {C y z : V} (hy : y ∈ Rl V) (hz : z ∈ Rl V) : jn y z ∈ UnS C ↔
    ScLe C ∅ (jn y z) (jn y z) ∧ ∀ z', z' ∈ Rl V → ScLe C ∅ (jn y z') (jn y z') → ¬ ScLt C y z' z := by
  rw [UnS, mem_sep, evn_jn hy hz, odd_jn hy hz, and_iff_right (jn_mem hy hz)]

end Scale

end SetModel
