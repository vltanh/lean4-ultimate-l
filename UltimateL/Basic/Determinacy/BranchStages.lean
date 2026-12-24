module

public import UltimateL.Basic.Determinacy.Ladders
public import UltimateL.Basic.Determinacy.Iterations
public import UltimateL.Basic.Determinacy.ContinuouslyIllfounded

/-!
# One stage of the iteration along a branch, for the levels of a ladder

* `StrCtx.stage`: the extender of one ultrapower of the construction, applied to a level `q(β)` of the ladder. The levels `q(α)` for `α` below the image of `β` belong to the
  ultrapower, with the hull property.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Sections 2 and 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The properties of the level `Q` of the model `O`, the level `Q'` of its ultrapower, and the level `Qm` of the model `M` that contains the extender. -/
structure StageP (Q Qm W E P K C Q' N v : V) : Prop where
  ult : UltCtx Q W E P K C
  isUlt : IsUlt E P K C Q N v
  mem : W ∈ Qm ∧ E ∈ Qm ∧ P ∈ Qm ∧ K ∈ Qm ∧ C ∈ Qm
  mem' : P ∈ Q
  pairB : prod K K ⊆ K
  lvl : IsLvl N Q'

end ZF

section ZFC

variable [IsZFC V]

/-- **One stage.** The map `e : A → O` gives the levels `q(β)` of `O`; the extender `E` of `M` gives the ultrapower `O'` of `O`. -/
theorem StrCtx.stage {A B D I q O M D₁ W E K C O' v e Qm β α Dm : V} (h : StrCtx O M D₁ W E K C) (hU : IsUlt E (power K ∩ D₁) K C O O' v) (hq : Lad A D I q)
    (hA : IsMdl A) (hD : GL A D) (he : GE A B e O) (he' : PEmb (cmp (ultEmb O K v) e) A A O') (hK : K ∈ app e D) (hβ : β ∈ app e I) (hα : α ∈ app (ultEmb O K v) β)
    (hQm : IsTrans Qm) (hDQ : D₁ ∈ Qm) (hDm : GL (app (cmp (ultEmb O K v) e) D) Dm) :
    α ∈ app (cmp (ultEmb O K v) e) I ∧ StageP (app (app e q) β) Qm W E (power K ∩ D₁) K C (app (app (cmp (ultEmb O K v) e) q) α) (iu K v (app (app e q) β))
      (rst v (prod (Fun (app (app e q) β) K) C)) ∧ ∃ L, HullP (iu K v (app (app e q) β)) (app (app (cmp (ultEmb O K v) e) q) α) Dm L := by
  have hO := h.mdlO
  have hO' := h.isMdl hU
  have hi := h.pEmb hU
  have hqO := hq.map hA hD he.emb hO
  have hqO' := hq.map hA hD he' hO'
  have hcmp : ∀ {x}, x ∈ A → app (cmp (ultEmb O K v) e) x = app (ultEmb O K v) (app e x) := fun hx => app_cmp_of_isFunc he.emb.func hx
  have hIO := he.emb.mem hq.mem.1
  have hβO := hO.trans _ hIO _ hβ
  have hβ' : app (ultEmb O K v) β ∈ app (cmp (ultEmb O K v) e) I := by rw [hcmp hq.mem.1]; exact (hi.mem_iff hβO hIO).2 hβ
  have hα' := hqO'.trans _ hβ' _ hα
  obtain ⟨hQ, hDe, hQM, -, hcl⟩ := hqO.tl β hβ
  have hKQ := hQ.trans _ hDe _ hK
  have hQO := hQ.mem
  -- the image of the level
  have hiQ : iu K v (app (app e q) β) = app (app (cmp (ultEmb O K v) e) q) (app (ultEmb O K v) β) := by
    rw [← app_ultEmb (M := O) hQO, hi.map_app' hO (he.emb.mem hq.mem.2) hβO, hcmp hq.mem.2]
  obtain ⟨h1, L, hL, h2⟩ := hqO'.hl _ hβ' α hα
  have hsub : ∀ {x}, x ∈ D₁ → x ∈ Qm := fun hx => hQm _ hDQ _ hx
  have hW := h.hW
  have hP : power K ∩ D₁ = power K ∩ app (app e q) β := SetModel.ext fun y => by
    rw [mem_inter, mem_inter]
    refine and_congr_right fun hy => ?_
    have hy := mem_power.1 hy
    constructor
    · exact fun h3 => hQ.full _ hKQ _ ((h.agree.2.2 y hy).2 (h.mem_D h3)) hy
    · exact fun h3 => h.hD.1.full _ h.hK.1.mem _ ((h.agree.2.2 y hy).1 (hO.trans _ hQO _ h3)) hy
  refine ⟨hα', ⟨h.ultCtx.of_level hQ hQM hKQ, .of_level h.ultCtx hU hQ (hcl K hK),
    ⟨hsub hW.mem, hsub (h.hD.1.trans _ hW.mem _ h.E_mem), hsub ?_, hsub h.hK.1.mem, hsub h.hC.1.mem⟩, ?_, fun p hp => ?_, ?_⟩, L, ?_⟩
  · exact h.hD.1.pow _ h.hK.1.mem
  · rw [hP]; exact hQ.pow _ hKQ
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hp
    exact h.hK.1.opair_mem ha hb
  · rw [hiQ]; exact h1
  · rw [hiQ]; exact h2 Dm hDm

end ZFC

end SetModel
