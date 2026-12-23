module

public import UltimateL.Section2.Theorem2_1
public import UltimateL.Basic.UniversallyBaire.Preservation
public import UltimateL.Basic.UniversallyBaire.Pi2

/-!
# The image of the universally Baire sets under the tower embedding

Section 3 of the paper, the first inclusion of Tower Sealing. For a supercompact cardinal `δ`, a generic filter `J` on the full
or the countable tower at `δ` and the associated embedding `j : V → M ⊆ V[J]`, each element of `j(Γ^∞)` is a universally Baire set
of `V[J]` (`image_uBs_subset`). The set `Γ^∞` of the universally Baire sets of reals is `uBs V`, and `j(Γ^∞)` is
`π (j (uBs V))`, for the collapse `π` of the generic ultrapower.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A uniformly definable predicate is preserved by the embedding in an ultrapower. -/
theorem up_j_iff {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : UP.{u} P) (J : TowerUF V) (v : Fin n → V) :
    P ⟨J.Ult⟩ (fun i => J.j (v i)) ↔ P ⟨V⟩ v := by
  obtain ⟨φ, h⟩ := h
  exact (h ⟨J.Ult⟩ _).trans ((J.realize_j φ v).trans (h ⟨V⟩ v).symm)

/-- An `ω₁`-directed-closed forcing notion adds no reals. -/
theorem noNewReals_of_dirClosed {ℙ : ForcingNotion V} {κ : V} (hκ : IsOmega1 κ) (hℙ : DirClosed κ ℙ.P ℙ.R) (G : Generic ℙ) :
    G.NoNewReals := fun x hx => by
  obtain ⟨x₀, -, h⟩ := G.exists_eq_chk (I := omega) (Y := omega) hκ.smallCard hℙ (hκ.sizeLt_iff.2 (.refl _))
    (f := x) (by change IsFunc x (G.chkEmb omega) (G.chkEmb omega); rwa [G.chkEmb.map_omega])
  exact ⟨x₀, h⟩

/-- In every extension by an `ω₁`-directed-closed forcing notion, the universally Baire sets of `V` are universally Baire. -/
theorem box_isUB [Countable V] {φ : L.BoundedFormula Empty 1}
    (hφ : ∀ (A : ZModel.{u}) (a : A), φ.Realize Empty.elim ![a] ↔ ∀ y, y ∈ a → IsUB y) {κ : V} (hκ : IsOmega1 κ) :
    Box κ φ ![uBs V] := fun P R hP hc p hp => by
  let ℙ : ForcingNotion V := ⟨P, R, hP⟩
  refine (forces_iff (ℙ := ℙ)).2 ⟨hp, fun G _ => ?_⟩
  rw [show (fun i => G.val (chk ((![uBs V] : Fin 1 → V) i))) = ![G.chkEmb (uBs V)] from by
    funext i; fin_cases i; rfl]
  refine (hφ ⟨G.Ext⟩ _).2 fun y hy => ?_
  obtain ⟨A, hA, rfl⟩ := G.chkEmb.mem_map.1 hy
  exact (mem_uBs.1 hA).chkEmb (noNewReals_of_dirClosed hκ hc G)

/-- **Theorem 3.4** (`thm:sealing`), the first inclusion. For a supercompact cardinal `δ` and both towers, `j(Γ^∞) ⊆ Γ^∞` of `V[J]`. As the paper
remarks (Remark 3.5), this inclusion does not use the Woodin cardinals.

Departure from the paper: the `Π₂` formula does not have `ℝ` as a parameter (`exists_pi2_isUB`). -/
theorem image_uBs_subset [Countable V] {δ : V} (hδ : IsSupercompact δ) {ℙ : ForcingNotion V} (hℙ : IsTower δ ℙ) (J : Generic ℙ)
    {π : (J.uf hℙ).Ult → J.Ext} (hπ : J.IsCollapse hℙ π) : π ((J.uf hℙ).j (uBs V)) ⊆ uBs J.Ext := fun y hy => by
  obtain ⟨φ, hφ, h⟩ := exists_pi2_isUB.{u}
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
  have h1 : IsOmega1 ((J.uf hℙ).j κ) :=
    (up_j_iff (P := fun _ c => IsOmega1 (c 0)) (by prove_up) (J.uf hℙ) ![κ]).2 hκ
  have h2 : Box ((J.uf hℙ).j κ) φ ![(J.uf hℙ).j (uBs V)] := by
    have h3 := (box_map (elemOf (J.uf hℙ).j fun n ψ v => (J.uf hℙ).realize_j ψ v) φ κ ![uBs V]).2 (box_isUB h hκ)
    rwa [show (fun i => elemOf (J.uf hℙ).j (fun n ψ v => (J.uf hℙ).realize_j ψ v) ((![uBs V] : Fin 1 → V) i)) =
      ![(J.uf hℙ).j (uBs V)] from by funext i; fin_cases i; rfl] at h3
  exact mem_uBs.2 ((h ⟨J.Ext⟩ _).1 ((theorem2_1 hδ hφ hℙ J hπ _).1 _ h1 h2) y hy)

end UltimateL
