module

public import UltimateL.Basic.Forcing.ExtensionZFC
public import UltimateL.Basic.SetTheory.Cardinals

/-!
# Directed-closed forcing and the box modality

* `DirClosed κ P R`: every directed set of fewer than `κ` conditions of `(P, R)` has a lower bound.
* `Box κ φ a`: every condition of every `κ`-directed-closed forcing notion forces `φ` of the canonical
  names of the parameters `a`. It is a definable predicate of `κ` and `a` over any model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

section Definitions

variable {V : Type u} [L.Structure V] [IsZ V]

/-- `D` is a directed set of conditions of `(P, R)`. -/
def IsDirected (P R D : V) : Prop :=
  (∃ p, p ∈ D) ∧ D ⊆ P ∧ ∀ p q, p ∈ D → q ∈ D → ∃ r, r ∈ D ∧ Le P R r p ∧ Le P R r q

/-- Every directed set of fewer than `κ` conditions has a lower bound. -/
def DirClosed (κ P R : V) : Prop :=
  ∀ D, IsDirected P R D → SizeLt D κ → ∃ q, q ∈ P ∧ ∀ p, p ∈ D → Le P R q p

end Definitions

variable {V : Type u} [L.Structure V] [IsZT V] {n : ℕ}

@[defn] protected theorem DP.dirClosed {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => DirClosed (f c) (g c) (h c) := by
  unfold DirClosed IsDirected; prove_def

/-- The box modality: `φ(a)` holds in every extension by a `κ`-directed-closed forcing notion. -/
def Box (κ : V) (φ : L.BoundedFormula Empty n) (a : Fin n → V) : Prop :=
  ∀ P R, IsPoset P R → DirClosed κ P R → ∀ p, p ∈ P → Forces P R φ p fun i => chk (a i)

theorem DP.box (φ : L.BoundedFormula Empty n) {m : ℕ} {f : (Fin m → V) → V}
    {a : Fin n → (Fin m → V) → V} (hf : DT f) (ha : ∀ i, DT (a i)) :
    DP fun c => Box (f c) φ fun i => a i c := by
  refine DP.all (DP.all (DP.imp (by prove_def) (DP.imp (by prove_def) (DP.all (DP.imp (by prove_def)
    (DP.forces φ (v := fun i c => chk (a i (Fin.init (Fin.init (Fin.init c))))) (by prove_def)
      (by prove_def) (by prove_def) fun i => ?_))))))
  have := ha i
  prove_def

/-- The box modality in terms of generic extensions, for a countable model. -/
theorem box_iff [Countable V] {κ : V} {φ : L.BoundedFormula Empty n} {a : Fin n → V} :
    Box κ φ a ↔ ∀ ℙ : ForcingNotion V, DirClosed κ ℙ.P ℙ.R → ∀ G : Generic ℙ,
      φ.Realize Empty.elim fun i => G.val (chk (a i)) := by
  constructor
  · intro h ℙ hℙ G
    obtain ⟨p, hp⟩ := G.exists_mem
    exact (G.realize_iff φ _).2 ⟨p, hp, h ℙ.P ℙ.R ℙ.isPoset hℙ p (G.mem_P hp)⟩
  · intro h P R hP hc p hp
    by_contra hcon
    have : ∃ q, Le P R q p ∧ Forces P R ∼φ q fun i => chk (a i) := by
      by_contra h'
      push Not at h'
      refine hcon (.of_dense hP hp fun q hq => ?_)
      obtain ⟨r, hr, h1 | h1⟩ := exists_decides hP φ (fun i => chk (a i)) hq.1
      · exact ⟨r, hr, h1⟩
      · exact (h' r (hP.trans hr hq) h1).elim
    obtain ⟨q, hq, h1⟩ := this
    obtain ⟨G, hG⟩ := exists_generic ⟨P, R, hP⟩ hq.1
    have h2 := (G.realize_iff ∼φ _).2 ⟨q, hG, h1⟩
    exact h2 (h ⟨P, R, hP⟩ hc G)

end SetModel
