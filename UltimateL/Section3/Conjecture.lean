module

public import UltimateL.Section3.Sealing2
public import UltimateL.Basic.SetTheory.InnerMeasures

/-!
# The Ultimate-L Conjecture

The last corollaries of Section 3 of the paper. A weak extender model for the supercompactness of `δ` satisfies that `δ` is supercompact
(`IsWeakExtenderModel.isSupercompact`), so by Corollary 3.8 it does not satisfy `V = Ultimate-L` (`not_isUltimateL_of_weakExtender`). If
ZFC with an extendible cardinal is consistent, the Ultimate-L Conjecture fails (`corollary3_9`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ : V}

/-- The inclusion of a transitive class, as an end embedding. -/
def classEmb (h : ∀ x y, N x → y ∈ x → N y) : EndEmb (classSub N) V where
  toFun x := x
  mem_iff' _ _ := SetModel.coe_mem_coe
  inj := Subtype.val_injective
  exists_eq' x u hu := ⟨⟨u, h x u x.2 hu⟩, rfl⟩

omit [IsZFC V] in
@[simp] theorem classEmb_apply (h : ∀ x y, N x → y ∈ x → N y) (x : classSub N) : classEmb h x = x := rfl

/-- A weak extender model for the supercompactness of `δ` satisfies that `δ` is supercompact. -/
theorem IsWeakExtenderModel.isSupercompact (h : IsWeakExtenderModel N δ) :
    haveI := h.zfc
    IsSupercompact (⟨δ, h.ord δ h.supercompact.1⟩ : classSub N) := by
  have := h.zfc
  have hδ := h.supercompact
  let e := classEmb h.trans
  let d : classSub N := ⟨δ, h.ord δ hδ.1⟩
  have hd : IsOrd d := e.isOrd_iff.1 hδ.1
  have hc : IsCard (e d) := hδ.isCard
  have hω : omega ∈ d := e.mem_iff.1 (by rw [e.map_omega]; exact hδ.2.1)
  -- the ordinals above `δ`
  have key : ∀ l : classSub N, IsOrd l → d ∈ l → ∃ D, IsNormalMeasure D d l := fun l hl hdl => by
    obtain ⟨U, hU, hP, hUN⟩ := h.exists_measure l (e.isOrd_iff.2 hl) (e.mem_iff.2 hdl)
    have hN : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => N (f c) := fun hf => DP.comp₁ h.definable hf
    have hPk : e (Pk d l) = sep (Pk δ l) N := e.eq_of fun u => by
      rw [mem_sep]
      constructor
      · rintro ⟨hu, hu'⟩
        exact ⟨⟨u, hu'⟩, (e.mem_Pk_iff (s := ⟨u, hu'⟩) hl hc).1 hu, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(e.mem_Pk_iff hl hc).2 hw, w.2⟩
    refine ⟨⟨_, hUN⟩, e.isNormalMeasure_trace hl hc hω hU (hPk ▸ hP) fun A => ?_⟩
    rw [← e.mem_iff]
    change (A : V) ∈ sep U N ↔ _
    rw [mem_sep]
    constructor
    · rintro ⟨h1, -⟩
      exact ⟨fun s hs => (e.mem_Pk_iff hl hc).1 (hU.subset _ h1 _ (e.mem_iff.2 hs)), h1⟩
    · rintro ⟨-, h1⟩; exact ⟨h1, A.2⟩
  refine ⟨hd, hω, fun l hl hdl => ?_⟩
  rcases (hd.subset_iff hl).1 hdl with h1 | h1
  · exact key l hl h1
  · subst h1
    obtain ⟨D, hD⟩ := key (succ d) hd.succ (mem_succ.2 (.inr rfl))
    exact hD.proj hω fun z hz => mem_succ.2 (.inl hz)

variable [Countable V]

/-- No weak extender model for the supercompactness of a cardinal satisfies `V = Ultimate-L`. The four results that the proof of
Corollary 3.8 cites are hypotheses. -/
theorem not_isUltimateL_of_weakExtender (h46 : Steel.Corollary4_6.{u}) (hH : Larson.Agreement.{u}) (hWS : Woodin.WeakSealing.{u})
    (hNS : Woodin.NotSealed.{u}) (h : IsWeakExtenderModel N δ) :
    haveI := h.zfc
    ¬ IsUltimateL (classSub N) := by
  have := h.zfc
  have : Countable (classSub N) := inferInstanceAs (Countable {x // N x})
  exact fun hU => corollary3_8 h46 hH hWS hNS hU ⟨_, h.isSupercompact⟩

omit [L.Structure V] [IsZFC V] [Countable V] in
/-- **Corollary 3.9** (`cor:conjecture-fails`). If ZFC with an extendible cardinal is consistent, the Ultimate-L Conjecture
fails. The four results that the proof of Corollary 3.8 cites are hypotheses.

The consistency of the theory is expressed by a countable model. The paper does not state this hypothesis: an inconsistent theory proves
the conclusion of the conjecture. -/
theorem corollary3_9 (h46 : Steel.Corollary4_6.{u}) (hH : Larson.Agreement.{u}) (hWS : Woodin.WeakSealing.{u})
    (hNS : Woodin.NotSealed.{u})
    (hcon : ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W), ∃ κ : W, IsExtendible κ) :
    ¬ UltimateLConjecture.{u} := by
  obtain ⟨W, _, _, _, hκ⟩ := hcon
  intro hC
  obtain ⟨N, δ, h, hU, -⟩ := hC W hκ
  exact not_isUltimateL_of_weakExtender h46 hH hWS hNS h hU

end UltimateL
