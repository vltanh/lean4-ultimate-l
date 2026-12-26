module

public import UltimateL.Basic.Determinacy.ScaleUniformization
public import UltimateL.Basic.Reflection.SymmetricLevel
public import UltimateL.Basic.SetTheory.LeastLevel
public import UltimateL.Basic.StationaryTower.HullPair
public import UltimateL.Basic.UniversallyBaire.BelowLimit
public import UltimateL.Basic.UniversallyBaire.MissedSets

/-!
# The statement of the hull theorem

Let `N` be a countable model of ZFC, `μ` an inaccessible cardinal of `N`, and `δ` an increasing sequence of Woodin cardinals below `μ` with the supremum `l`. Let `T` be a tree on `ω × κ` in `V_μ`
such that the set of the countable sets that are missed by `T` is stationary for some `ρ < l`, and such that the relations and the codes of scales that are given by the projection of `T` are as for a
good tree (`HullHyp`). The hull theorem says that then the hierarchy over `T`, its cone ultrapower `S`, and the reals of a symmetric extension of `V_μ` by `Col(ω, <l)` has no level that satisfies the
properties `Ctr` of a counterexample to reflection.

* `HullHyp e l κ T κ' S x₀ ρ` is the list of the hypotheses on the trees, as a property of one model.
* `UP.hullHyp`: one formula defines this property in all models of ZF.
* `HullStatement` is the statement of the hull theorem.
* `HullCore` is the statement for one pair of hulls `P` and a model `Q` of `Ctr` with the reals of the collapse of `P.Y`, over the collapses of the trees.

## References

* J. R. Steel, *The derived model theorem*, Section 6.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-- The properties of the trees `T` and `S` in a model of ZFC in which `l` is the supremum of a sequence of Woodin cardinals. -/
structure HullHyp {A : Type u} [L.Structure A] [IsZF A] (e : Fin 5 → ℕ) (l κ T κ' S x₀ ρ : A) : Prop where
  ord : IsOrd κ
  tree : IsTreeOn T κ
  ord' : IsOrd κ'
  tree' : IsTreeOn S κ'
  real : x₀ ∈ Rl A
  lim : IsLim ρ
  mem : ρ ∈ l
  stat : IsStat (missP T κ ρ)
  sup : sUnion (missP T κ ρ) = Vs (succ ρ)
  norms : ∃ κ₁ φ, IsOrd κ₁ ∧ IsGTNorms (num (e 0)) (num (e 1)) κ₁ (proj T κ) φ
  codes : IsGTCodes (num (e 0)) (num (e 2)) (num (e 3)) (proj T κ)
  scale : ∀ x, x ∈ proj T κ → ScaleOn (gsc (num (e 2)) (proj T κ) x) (sep (Rl A) fun z => LeN (num (e 0)) (proj T κ) ∅ x z)
  compl : ∀ x, x ∈ proj T κ → CmBelow l (sctT (num (e 2)) x T κ) (sctT (num (e 3)) x T κ) κ

theorem hullHyp_iff {A : Type u} [L.Structure A] [IsZF A] {e : Fin 5 → ℕ} {l κ T κ' S x₀ ρ : A} : HullHyp e l κ T κ' S x₀ ρ ↔ IsOrd κ ∧ IsTreeOn T κ ∧ IsOrd κ' ∧ IsTreeOn S κ' ∧
    x₀ ∈ Rl A ∧ IsLim ρ ∧ ρ ∈ l ∧ IsStat (missP T κ ρ) ∧ sUnion (missP T κ ρ) = Vs (succ ρ) ∧ (∃ κ₁ φ, IsOrd κ₁ ∧ IsGTNorms (num (e 0)) (num (e 1)) κ₁ (proj T κ) φ) ∧
    IsGTCodes (num (e 0)) (num (e 2)) (num (e 3)) (proj T κ) ∧
    (∀ x, x ∈ proj T κ → ScaleOn (gsc (num (e 2)) (proj T κ) x) (sep (Rl A) fun z => LeN (num (e 0)) (proj T κ) ∅ x z)) ∧
    ∀ x, x ∈ proj T κ → CmBelow l (sctT (num (e 2)) x T κ) (sctT (num (e 3)) x T κ) κ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩⟩

/-- One formula defines `HullHyp` in all models of ZF. -/
theorem UP.hullHyp (e : Fin 5 → ℕ) : UP.{u} fun _ (c : Fin 7 → _) => HullHyp e (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
  simp only [hullHyp_iff, IsStat, IsLim, CmBelow]
  prove_up

/-- **The statement of the hull theorem.** Let `μ` be an inaccessible cardinal of a countable model `N` of ZFC, and let `δ` be a strictly increasing sequence, with the supremum `l`, of cardinals with
strong embeddings. If the trees `T` and `S` satisfy `HullHyp` in `V_μ`, then no symmetric extension of `V_μ` by `Col(ω, <l)` has a level of the hierarchy over `T`, `S` and its reals with the
properties `Ctr`. -/
def HullStatement : Prop := ∀ (N : Type u) [L.Structure N] [IsZFC N] [Countable N] (μ : N), IsInacc μ → ∀ [IsZF (setSub (Vs μ))] (e : Fin 5 → ℕ) (ψ : RF 1)
  (δ l κ T κ' S x₀ ρ γ : setSub (Vs μ)), (∀ n, n ∈ (omega : N) → HasStrongEmb (app (δ : N) n)) → (∀ n, n ∈ (omega : N) → app (δ : N) n ∈ app (δ : N) (succ n)) →
  (∀ ξ, ξ ∈ (l : N) ↔ ∃ n, n ∈ (omega : N) ∧ ξ ∈ app (δ : N) n) → HullHyp e l κ T κ' S x₀ ρ →
  ∀ H : Generic (levyCol l), ¬ SymCtr e ψ (H.chkEmb κ) (H.chkEmb T) (H.chkEmb κ') (H.chkEmb S) (H.chkEmb x₀) (symR (H.chkEmb l) (H.chkEmb (symD l)) H.gen) (H.chkEmb γ)

/-- **The statement for one pair of hulls.** Let the trees satisfy `HullHyp` in the hull `X`, and let the trace of `X` on `V_{ρ+1}` be missed by `T`. There is no transitive model `Q` of `Ctr` for the
images of the trees under the collapse of `X`, whose reals are the reals of the collapse of `Y`, and whose ordinals belong to the collapse of `Y`. -/
def HullCore : Prop := ∀ (A N : Type u) [L.Structure A] [L.Structure N] [IsZFC A] [IsZFC N] [Countable N] (i : EndEmb A N) (δ l : A) (P : HullPair i δ l),
  (∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) → ∀ (e : Fin 5 → ℕ) (ψ : RF 1) (κ T κ' S x₀ ρ : P.X), HullHyp e P.lX κ T κ' S x₀ ρ →
  P.tr (Vs (succ (ρ : A))) ∈ missP (T : A) κ ρ →
  ∀ (Q : Type u) [L.Structure Q] [IsZF Q] (q : EndEmb Q N) (κ₁ T₁ κ₁' S₁ x₁ : Q), Ctr e ψ κ₁ T₁ κ₁' S₁ x₁ →
  q κ₁ = P.cX κ → q T₁ = P.cX T → q κ₁' = P.cX κ' → q S₁ = P.cX S → q x₁ = P.cX x₀ →
  (∀ y, y ∈ Rl N → ((∃ r, y = q r) ↔ ∃ r : P.Y, y = P.cY r)) → (∀ α : Q, IsOrd α → ∃ β : P.Y, P.cY β = q α) → False

end SetModel
