module

public import UltimateL.Section3.Sealing2
public import Woodin2019.Section4.DeterminacyRealsTheorem
public import Woodin2019.Section4.StrongSealing
public import Woodin2019.Section5.UltimateLConjecture
public import Woodin2019.Section6.CorrectnessTruth
public import Woodin2019.Section6.OmegaLogic
public import Woodin2019.Section6.UltimateLConjecture

/-!
# Consequences for Woodin's notes

W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic*, Singapore, 2019. The formalization of the notes (the package `Woodin2019`)
proves several of their theorems from the hypothesis that Tower Sealing holds at every supercompact cardinal, `Woodin2019.TowerSealingAtSupercompacts`.
Theorem 3.4 of the paper is this hypothesis (`towerSealingAtSupercompacts`), and so the theorems hold without it. The paper does not state these consequences,
and no result of the paper depends on this module.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL.WoodinNotes

open SetModel Woodin2019

universe u

/-- **Tower Sealing at supercompact cardinals**, the hypothesis of the theorems of the package `Woodin2019`, is Theorem 3.4 of the paper. -/
theorem towerSealingAtSupercompacts : TowerSealingAtSupercompacts.{u} := fun _ _ _ _ _ hδ hW _ hℙ J _ hπ => UltimateL.theorem3_4 hδ hW hℙ J hπ

section Extensions

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V} {ℙ 𝕎 : ForcingNotion V} {n : ℕ}

/-- **Theorem 4.3(1)** of the notes, the Sealing Theorem. If `δ` is supercompact, there is a proper class of Woodin cardinals, and `V_{δ+1}` is
countable in `V[G]`, then `Γ^∞_G = P(ℝ_G) ∩ L(Γ^∞_G, ℝ_G)`. -/
theorem theorem4_3_1 {G : Generic ℙ} (hδ : IsSupercompact δ) (hW : ManyWoodin V) (hG : G.chkEmb (Vs (succ δ)) ≼ᶜ omega) : Sealed G.Ext :=
  Woodin2019.theorem4_3_1 towerSealingAtSupercompacts hδ hW hG

/-- **Theorem 4.3(3)** of the notes: the equality of Theorem 4.3(1) for every generic extension `V[H]` of `V` that contains `V[G]`. -/
theorem theorem4_3_3 {G : Generic ℙ} {H : Generic 𝕎} {E : EndEmb G.Ext H.Ext} (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) (hG : G.chkEmb (Vs (succ δ)) ≼ᶜ omega) : Sealed H.Ext :=
  Woodin2019.theorem4_3_3 towerSealingAtSupercompacts hδ hW hE hG

/-- **Theorem 4.3(4)** of the notes: for generic extensions `V[G] ⊆ V[H]` there is an elementary embedding of `L(Γ^∞_G, ℝ_G)` into `L(Γ^∞_H, ℝ_H)` that
sends each `A ∈ Γ^∞_G` to its interpretation in `V[H]`. -/
theorem theorem4_3_4 {G : Generic ℙ} {H : Generic 𝕎} {E : EndEmb G.Ext H.Ext} (hδ : IsSupercompact δ) (hW : ManyWoodin V)
    (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) (hG : G.chkEmb (Vs (succ δ)) ≼ᶜ omega) : ∃ j, IsSealEmb E j :=
  Woodin2019.theorem4_3_4 towerSealingAtSupercompacts hδ hW hE hG

/-- **Theorem 4.5** of the notes, for ZF and `AD_ℝ`: under the hypotheses of the Sealing Theorem, `L(Γ^∞_G, ℝ_G)` satisfies ZF and `AD_ℝ`. The notes
also claim that `Θ` is regular in this model, which is not part of this statement. -/
theorem theorem4_5_adR (G : Generic ℙ) (hδ : IsSupercompact δ) (hW : ManyWoodin V) (hG : G.chkEmb (Vs (succ δ)) ≼ᶜ omega) :
    classSub (LGam G.Ext) ⊨ ZF ∧ ADR (classSub (LGam G.Ext)) :=
  Woodin2019.theorem4_5_adR towerSealingAtSupercompacts G hδ hW hG

/-- **Theorem 4.9(1)** of the notes: for a `V`-generic filter `G` on `Col(ω, <δ)`, the model `V[G]` weakly seals `Γ^∞`. -/
theorem theorem4_9_1 (hW : ManyWoodin V) (hδ : IsSupercompact δ) (G : Generic (levyCol δ)) : WeaklySeals G.Ext :=
  Woodin2019.theorem4_9_1 towerSealingAtSupercompacts hW hδ G

/-- **Theorem 4.9(3)** of the notes: for a `V`-generic filter `G` on `Col(ω, <δ)` and a generic extension `V[H]` that contains `G`, in which `V_{δ+1}` is
countable, the models `L(Γ^∞_G, ℝ_G)` and `L(Γ^∞_H, ℝ_H)` agree on all formulas about sets in `Γ^∞_G`. -/
theorem theorem4_9_3 (hW : ManyWoodin V) (hδ : IsSupercompact δ) (G : Generic (levyCol δ)) (H : Generic 𝕎) (E : EndEmb G.Ext H.Ext)
    (hE : ∀ x, E (G.chkEmb x) = H.chkEmb x) (hH : H.chkEmb (Vs (succ δ)) ≼ᶜ omega) (φ : L.BoundedFormula Empty n) (A : Fin n → G.Ext)
    (hA : ∀ i, IsUB (A i)) : RC (LGam G.Ext) φ A ↔ RC (LGam H.Ext) φ (fun i => interp E (A i)) :=
  Woodin2019.theorem4_9_3 towerSealingAtSupercompacts hW hδ G H E hE hH φ A hA

/-- **Theorem 4.14** of the notes: if `δ < λ` and `δ` is extendible, there are arbitrarily large measurable Woodin cardinals `κ > λ` at which Tower Sealing holds
in every extension by a forcing notion of `V_λ` that makes `V_{δ+1}` countable. -/
theorem theorem4_14 {lam : V} (hδ : IsExtendible δ) (hlam : IsOrd lam) (h : δ ∈ lam) (α : V) (hα : IsOrd α) :
    ∃ κ, α ∈ κ ∧ (IsMeasurable κ ∧ IsWoodin κ ∧ lam ∈ κ) ∧
      ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs lam → ∀ G : Generic ℙ, G.chkEmb (Vs (succ δ)) ≼ᶜ omega → TowerSealing (G.chkEmb κ) :=
  Woodin2019.theorem4_14 towerSealingAtSupercompacts hδ hlam h α hα

end Extensions

/-! ### Section 5: the Ultimate-L Conjecture -/

/-- **Theorem 5.3** of the notes: the Ultimate-L Conjecture implies that the HOD Hypothesis holds in every model of ZFC with an extendible cardinal. By
Corollary 3.9 of the paper the conjecture fails if there is such a model, so the implication holds for a trivial reason. -/
theorem theorem5_3 (hC : UltimateLConjecture.{u}) (V : Type u) [L.Structure V] [IsZFC V] (hδ : ∃ δ : V, IsExtendible δ) : HODHypothesis V :=
  Woodin2019.theorem5_3 towerSealingAtSupercompacts hC V hδ

/-! ### Section 6 -/

section Models

variable {V : Type u} [L.Structure V] [IsZFC V] {N : V → Prop} {δ κ : V}

/-- An inner model with the `δ`-approximation and the `δ`-cover property does not satisfy `V = Ultimate-L` if there is a supercompact cardinal greater than
`δ`. -/
theorem not_isUltimateLModel (hδκ : δ ∈ κ) (hκ : IsSupercompact κ) : ¬ IsUltimateLModel N δ :=
  Woodin2019.not_isUltimateLModel towerSealingAtSupercompacts hδκ hκ

/-- **Remark 6.47** of the notes: if there is a proper class of extendible cardinals, then there is an inner model of `V = Ultimate-L` as in the remark if and
only if there is one contained in HOD. Both sides are false, by `not_isUltimateLModel`. -/
theorem remark6_47 (h : ∀ α : V, IsOrd α → ∃ κ : V, α ∈ κ ∧ IsExtendible κ) :
    (∃ (N : V → Prop) (δ : V), IsUltimateLModel N δ) ↔ ∃ (N : V → Prop) (δ : V), IsUltimateLModel N δ ∧ ∀ x, N x → HD ∅ x :=
  Woodin2019.remark6_47 towerSealingAtSupercompacts h

omit [L.Structure V] [IsZFC V] in
/-- The version of the Ultimate-L Conjecture in Remark 6.47 of the notes fails if ZFC with a proper class of extendible cardinals is consistent. -/
theorem not_conjecture6_47 (hcon : ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W),
      ∀ α : W, IsOrd α → ∃ κ : W, α ∈ κ ∧ IsExtendible κ) :
    ¬ ∀ (W : Type u) [L.Structure W] [Countable W] [IsZFC W], (∃ κ : W, IsExtendible κ) → ∃ (N : W → Prop) (δ : W), IsUltimateLModel N δ :=
  Woodin2019.not_conjecture6_47 towerSealingAtSupercompacts hcon

/-- **The `Ω`-proof relation of a weak extender model** (before Theorem 6.67 of the notes): if there is a proper class of Woodin cardinals and `N` is a
weak extender model for the supercompactness of `δ` with the `δ`-genericity property, then `T ⊢_Ω φ` in `V` if and only if in `N`, for every theory `T ∈ N`. -/
theorem text6_67_omega_logic (hW : ManyWoodin V) (hN : IsWeakExtenderModel N δ) (hg : HasGenericity N δ) :
    haveI := hN.zfc
    ∀ T φ : classSub N, (T : V) ⊆ Vs (omega : V) → (φ : V) ∈ Vs (omega : V) → (OmegaProves (T : V) (φ : V) ↔ OmegaProves T φ) :=
  Woodin2019.text6_67_omega_logic towerSealingAtSupercompacts hW hN hg

/-- **Remark 6.68** of the notes, for the extensions of the Sealing Theorem: under the hypotheses of `text6_67_omega_logic`, the models `L(Γ^∞, ℝ)` of a generic
extension of `V` and of a generic extension of `N` in which the respective `V_{δ+1}` is countable have the same theory. -/
theorem remark6_68_sealed [Countable V] (hW : ManyWoodin V) (hN : IsWeakExtenderModel N δ) (hg : HasGenericity N δ) {ℙ : ForcingNotion V} (G : Generic ℙ)
    (hG : G.chkEmb (Vs (succ δ)) ≼ᶜ omega) :
    haveI := hN.zfc
    ∀ {ℙ' : ForcingNotion (classSub N)} (H : Generic ℙ') (_ : H.chkEmb (Vs (succ (crD hN.toIsInnerModel hN.supercompact.1))) ≼ᶜ omega)
      (φ : L.Sentence), classSub (LGam G.Ext) ⊨ φ ↔ classSub (LGam H.Ext) ⊨ φ :=
  Woodin2019.remark6_68_sealed towerSealingAtSupercompacts hW hN hg G hG

end Models

end UltimateL.WoodinNotes
