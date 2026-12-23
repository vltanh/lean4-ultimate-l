module

public import UltimateL.Section3.Sealing
public import UltimateL.External.Steel.GenericEmbedding
public import UltimateL.External.Larson.Agreement
public import UltimateL.External.Woodin.Sealing

/-!
# Sealing in the universe

Section 3 of the paper. With a supercompact cardinal and a proper class of Woodin cardinals, the universally Baire sets are the sets of
reals of `L(ℝ, Γ^∞)` (`theorem3_7`). The theorem has three hypotheses: Steel's Corollary 4.6, the filter `H` of the proof, and
Woodin's Weak Sealing Theorem.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u v

/-- `Γ` is the set of the sets of reals of `L(R, Γ)`, where `R` is taken as the set of the reals. -/
def SealedAt {V : Type u} [L.Structure V] [IsZFC V] (R Γ : V) : Prop := ∀ A, A ∈ Γ ↔ InL (opair R Γ) A ∧ A ⊆ R

theorem sealed_iff {V : Type u} [L.Structure V] [IsZFC V] : Sealed V ↔ SealedAt (Rl V) (uBs V) :=
  forall_congr' fun A => by rw [mem_uBs]

theorem UP.sealed : UP.{u} fun A (_ : Fin 0 → A) => Sealed A := by
  unfold Sealed InL; prove_up

/-- The equality `Γ = L(R, Γ) ∩ P(R)` is absolute between transitive models with the same ordinals. -/
theorem sealedAt_iff {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] (e : EndEmb W U)
    (he : ∀ α : U, IsOrd α → ∃ β, e β = α) {R Γ : W} : SealedAt (e R) (e Γ) ↔ SealedAt R Γ := by
  unfold SealedAt
  rw [← e.map_opair]
  constructor
  · intro h A
    have := h (e A)
    rwa [e.mem_iff, e.inL_iff he, e.subset_iff] at this
  · intro h A
    constructor
    · intro hA
      obtain ⟨A, hA', rfl⟩ := e.mem_map.1 hA
      rw [e.inL_iff he, e.subset_iff]; exact (h A).1 hA'
    · rintro ⟨h1, h2⟩
      obtain ⟨A, rfl⟩ := e.exists_of_inL he h1
      rw [e.inL_iff he] at h1
      rw [e.mem_iff]; exact (h A).2 ⟨h1, e.subset_iff.1 h2⟩

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ : V}

/-- The set of the reals of `V[J]` is `j(ℝ)`, for both towers. The paper states this without an argument (see `exists_π_eq_real`). -/
theorem image_Rl (hδ : IsSupercompact δ) {ℙ : ForcingNotion V} (hℙ : IsTower δ ℙ) (J : Generic ℙ)
    {π : (J.uf hℙ).Ult → J.Ext} (hπ : J.IsCollapse hℙ π) : π ((J.uf hℙ).j (Rl V)) = Rl J.Ext := by
  have h1 : (J.uf hℙ).j (Rl V) = Rl _ :=
    (up_j_iff (P := fun _ c => c 0 = Rl _) (by prove_up) (J.uf hℙ) ![Rl V]).2 rfl
  rw [h1]
  refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨a, rfl⟩ := hπ.trans _ _ hx
    exact mem_Rl.2 (hπ.emb.isReal_iff.2 (mem_Rl.1 ((hπ.mem_iff _ _).1 hx)))
  · obtain ⟨a, rfl⟩ := exists_π_eq_real hδ hℙ J hπ (mem_Rl.1 hx)
    exact (hπ.mem_iff _ _).2 (mem_Rl.2 (hπ.emb.isReal_iff.1 (mem_Rl.1 hx)))

/-- **Theorem 3.4** (`thm:sealing`), **Tower Sealing**, for both towers. Let `δ` be a supercompact cardinal, let there be a proper class of
Woodin cardinals, and let `J` be a generic filter on one of the stationary towers at `δ`. Then `j(Γ^∞) = Γ^∞` of `V[J]`. The reverse inclusion
for the countable tower is Steel's Corollary 4.6, a hypothesis.

Departure from the paper: the paper cites Steel's corollary also for the full tower, for which Steel does not state it. The proof for the full tower is
`towerSealing_full`. -/
theorem theorem3_4 (h46 : Steel.Corollary4_6.{u}) (hδ : IsSupercompact δ) (hW : ManyWoodin V) {ℙ : ForcingNotion V}
    (hℙ : IsTower δ ℙ) (J : Generic ℙ) {π : (J.uf hℙ).Ult → J.Ext} (hπ : J.IsCollapse hℙ π) :
    π ((J.uf hℙ).j (uBs V)) = uBs J.Ext := by
  cases hℙ with
  | full h => exact towerSealing_full hδ _ J hπ rfl
  | countable h =>
    exact Subset.antisymm (image_uBs_subset hδ _ J hπ) (h46.of_isCollapse hδ.isWoodin hW h J hπ)

/-- **Theorem 3.7** (`thm:sealing2`). If there are a supercompact cardinal and a proper class of Woodin cardinals, then
`Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)`.

Three results are hypotheses: Steel's Corollary 4.6, which enters through Theorem 3.4, the existence of the filter `H`, which the paper asserts without an
argument, and Woodin's Weak Sealing Theorem, which it cites. The printed theorem also mentions a filter `J` that has no role in the conclusion, and does not say
where `Γ^∞` is computed. It is computed in `V`, as in the last line of the paper's proof. -/
theorem theorem3_7 (h46 : Steel.Corollary4_6.{u}) (hH : Larson.Agreement.{u}) (hWS : Woodin.WeakSealing.{u})
    (hδ : IsSupercompact δ) (hW : ManyWoodin V) : Sealed V := by
  -- a generic filter on the countable tower, and its embedding
  have hl := hδ.isInacc.1.1
  obtain ⟨J, -⟩ := exists_generic (towerQ δ hl) (towerQ δ hl).isPoset.1.choose_spec
  obtain ⟨π, hπ, -⟩ := existsUnique_isCollapse hδ (.countable hl) J
  obtain ⟨H, W₁, _, _, i₁, P, R, K, W₂, _, _, k, E, hHg, hW₁, hP, hK, hW₂, hE, hEt, hEk, hR, hΓ⟩ :=
    hH V δ hδ hW J.carrier J.isGen J.Ext J.chkEmb J.isGenExt
  let E' : EndEmb W₁ W₂ := ⟨E, hE, fun x y h => SetModel.ext fun z => by rw [← hE, ← hE z y, h], hEt⟩
  have hkO : ∀ α : W₂, IsOrd α → ∃ β, hW₂.emb β = α := fun α hα => IsGenExt.exists_eq_of_isOrd hP hK hW₂ hα
  have hEO : ∀ α : W₂, IsOrd α → ∃ β, E' β = α := fun α hα => by
    obtain ⟨β, rfl⟩ := hkO α hα
    obtain ⟨γ, rfl⟩ := J.exists_eq_chk_of_isOrd (hW₂.emb.isOrd_iff.1 hα)
    exact ⟨_, hEk γ⟩
  -- Weak Sealing in `V[H]`, then in `V[J]`
  have h1 := sealed_iff.1 (hWS V δ hδ hW H hHg W₁ i₁ hW₁)
  rw [← sealedAt_iff E' hEO, show E' (Rl W₁) = hW₂.emb (Rl _) from hR, show E' (uBs W₁) = hW₂.emb (uBs _) from hΓ,
    sealedAt_iff hW₂.emb hkO] at h1
  -- Tower Sealing gives the equality in `M`
  rw [← theorem3_4 h46 hδ hW (.countable hl) J hπ, ← image_Rl hδ (.countable hl) J hπ, ← hπ.emb_apply, ← hπ.emb_apply,
    sealedAt_iff hπ.emb hπ.exists_eq_of_isOrd] at h1
  -- elementarity
  have h2 : (J.uf (.countable hl)).j (uBs V) = uBs _ :=
    (up_j_iff (P := fun _ c => c 0 = uBs _) (by prove_up) (J.uf (.countable hl)) ![uBs V]).2 rfl
  have h3 : (J.uf (.countable hl)).j (Rl V) = Rl _ :=
    (up_j_iff (P := fun _ c => c 0 = Rl _) (by prove_up) (J.uf (.countable hl)) ![Rl V]).2 rfl
  rw [h2, h3, ← sealed_iff] at h1
  exact (up_j_iff UP.sealed (J.uf (.countable hl)) ![]).1 h1

/-- **Corollary 3.8** (`cor:UltimateL`). If `V = Ultimate-L`, there is no supercompact cardinal. The hypotheses are those of
Theorem 3.7 and Woodin's Remark 4.4. -/
theorem corollary3_8 (h46 : Steel.Corollary4_6.{u}) (hH : Larson.Agreement.{u}) (hWS : Woodin.WeakSealing.{u})
    (hNS : Woodin.NotSealed.{u}) (hU : IsUltimateL V) : ¬ ∃ δ : V, IsSupercompact δ := fun ⟨_, hδ⟩ =>
  hNS V hU (theorem3_7 h46 hH hWS hδ hU.manyWoodin)

end UltimateL
