module

public import UltimateL.Section3.Sealing
public import UltimateL.External.Steel.GenericEmbedding
public import UltimateL.External.Larson.Agreement
public import UltimateL.Basic.SetTheory.WoodinLimit
public import UltimateL.External.Woodin.ReflectionTheoremProof
public import UltimateL.External.Woodin.WeakSealing

/-!
# Sealing in the universe

Section 3 of the paper. With a supercompact cardinal and a proper class of Woodin cardinals, the universally Baire sets are the sets of
reals of `L(ℝ, Γ^∞)` (`theorem3_7`). So there is no supercompact cardinal if `V = Ultimate-L` (`corollary3_8`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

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
for the countable tower is Steel's Corollary 4.6 (`Steel.corollary4_6`).

Departure from the paper: the paper cites Steel's corollary also for the full tower, for which Steel does not state it. The proof for the full tower is
`towerSealing_full`. -/
theorem theorem3_4 (hδ : IsSupercompact δ) (hW : ManyWoodin V) {ℙ : ForcingNotion V}
    (hℙ : IsTower δ ℙ) (J : Generic ℙ) {π : (J.uf hℙ).Ult → J.Ext} (hπ : J.IsCollapse hℙ π) :
    π ((J.uf hℙ).j (uBs V)) = uBs J.Ext := by
  cases hℙ with
  | full h => exact towerSealing_full hδ _ J hπ rfl
  | countable h =>
    exact (towerSealing_iff hδ _ J hπ).2 fun A hA => Steel.corollary4_6 hδ.isWoodin hW h J hπ hA

/-- **The Weak Sealing Theorem** (Woodin, Theorem 4.9(2); `woodin:weak-sealing`), which the paper cites. Woodin's notes give no proof. The argument is that of
`Woodin.weakSealing_of_towerSealing`, with Theorem 3.4 for the countable tower. -/
theorem weakSealing : Woodin.WeakSealing.{u} := Woodin.weakSealing_of_towerSealing fun _ _ _ _ _ hl hδ hW J _ hπ => theorem3_4 hδ hW (.countable hl) J hπ

/-- **Theorem 3.7** (`thm:sealing2`). If there are a supercompact cardinal and a proper class of Woodin cardinals, then
`Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)`.

The proof is that of the paper, from Woodin's Weak Sealing Theorem (`weakSealing`). The equality in `V` is also `Woodin.sealed_of_towerSealing`, from which `weakSealing` is derived. The filter `H` of the proof, which the paper takes without an argument, is that of `Larson.agreement`.
The printed theorem also mentions a filter `J` that has no role in the conclusion, and does not say where `Γ^∞` is computed. It is computed in `V`, as in the last line of the paper's
proof. -/
theorem theorem3_7 (hδ : IsSupercompact δ) (hW : ManyWoodin V) : Sealed V := by
  -- a generic filter on the countable tower, and its embedding
  have hl := hδ.isInacc.1.1
  obtain ⟨J, -⟩ := exists_generic (towerQ δ hl) (towerQ δ hl).isPoset.1.choose_spec
  obtain ⟨π, hπ, -⟩ := existsUnique_isCollapse hδ (.countable hl) J
  obtain ⟨H, ℍ, K, E, hE, hR, hΓ⟩ := Larson.agreement hδ.isWoodin (fun _ hρ => hδ.exists_isWoodin hρ) hW hl J
  have hKO : ∀ α : K.Ext, IsOrd α → ∃ β, K.chkEmb β = α := fun α hα => K.exists_eq_chk_of_isOrd hα
  have hEO : ∀ α : K.Ext, IsOrd α → ∃ β, E β = α := fun α hα => by
    obtain ⟨β, rfl⟩ := hKO α hα
    obtain ⟨γ, rfl⟩ := J.exists_eq_chk_of_isOrd (K.chkEmb.isOrd_iff.1 hα)
    exact ⟨_, hE γ⟩
  -- Weak Sealing in `V[H]`, then in `V[J]`
  have h1 := Woodin.sealed_iff.1 (weakSealing V δ hδ hW H.carrier H.isGen H.Ext H.chkEmb H.isGenExt)
  rw [← Woodin.sealedAt_iff E hEO, hR, hΓ, Woodin.sealedAt_iff K.chkEmb hKO] at h1
  -- Tower Sealing gives the equality in `M`
  rw [← theorem3_4 hδ hW (.countable hl) J hπ, ← image_Rl hδ (.countable hl) J hπ, ← hπ.emb_apply, ← hπ.emb_apply,
    Woodin.sealedAt_iff hπ.emb hπ.exists_eq_of_isOrd] at h1
  -- elementarity
  have h2 : (J.uf (.countable hl)).j (uBs V) = uBs _ :=
    (up_j_iff (P := fun _ c => c 0 = uBs _) (by prove_up) (J.uf (.countable hl)) ![uBs V]).2 rfl
  have h3 : (J.uf (.countable hl)).j (Rl V) = Rl _ :=
    (up_j_iff (P := fun _ c => c 0 = Rl _) (by prove_up) (J.uf (.countable hl)) ![Rl V]).2 rfl
  rw [h2, h3, ← Woodin.sealed_iff] at h1
  exact (up_j_iff Woodin.UP.sealed (J.uf (.countable hl)) ![]).1 h1

/-- **Corollary 3.8** (`cor:UltimateL`). If `V = Ultimate-L`, there is no supercompact cardinal. The proof is that of the paper, from Theorem 3.7 and
Woodin's Remark 4.4 (`Woodin.notSealed`). -/
theorem corollary3_8 (hU : IsUltimateL V) : ¬ ∃ δ : V, IsSupercompact δ := fun ⟨_, hδ⟩ =>
  Woodin.notSealed V hU (theorem3_7 hδ hU.manyWoodin)

end UltimateL
