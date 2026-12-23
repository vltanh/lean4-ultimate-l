module

public import UltimateL.Section2.Theorem2_1
public import UltimateL.Section3.Conjecture
public import UltimateL.Basic.Forcing.BoxExtension
public import UltimateL.Basic.StationaryTower.GenericUltrapower

/-!
# The main results

The results of the paper for an arbitrary generic extension `W = V[J]`, given by its defining property `IsGenExt`, and an arbitrary collapse of
the generic ultrapower, given by `IsUltMap`. The sections of the library prove them for the constructed extensions and ultrapowers.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The ultrapower is isomorphic to its collapse. -/
theorem exists_ult_equiv {δ : V} {ℙ : ForcingNotion V} {J : Generic ℙ} {hℙ : IsTower δ ℙ} {W : Type u} [L.Structure W]
    {ρ : (J.uf hℙ).Ult → J.Ext} (hρ : J.IsCollapse hℙ ρ) (e : J.Ext ≃[L] W) {π : V → W}
    (hπ : ∀ f (h : IsFnOn J.carrier f), π f = e (ρ (ucls J hℙ h))) :
    ∃ t : (J.uf hℙ).Ult ≃[L] ultM J.carrier π, ∀ x, (t x : W) = e (ρ x) := by
  have h1 : ∀ x, ∃ f, IsFnOn J.carrier f ∧ e (ρ x) = π f := fun x => by
    obtain ⟨f, hf, rfl⟩ := exists_ucls x
    exact ⟨f, hf, (hπ f hf).symm⟩
  refine ⟨equivOfMem (Equiv.ofBijective (fun x => ⟨e (ρ x), h1 x⟩)
    ⟨fun x y h => hρ.emb.inj (e.injective (congrArg Subtype.val h)), fun ⟨w, f, hf, hw⟩ => ⟨ucls J hℙ hf, Subtype.ext ?_⟩⟩)
    fun x y => ?_, fun x => rfl⟩
  · exact ((hπ f hf).symm.trans hw.symm)
  · rw [← SetModel.coe_mem_coe]; exact (mem_equiv e).trans (hρ.mem_iff x y)

/-- The two stationary towers at a supercompact cardinal, as forcing notions. -/
theorem exists_isTower {δ P : V} (hδ : IsSupercompact δ) (hP : P = condP δ ∨ P = condQ δ) :
    ∃ ℙ : ForcingNotion V, IsTower δ ℙ ∧ ℙ.P = P ∧ ℙ.R = towerRel P := by
  rcases hP with rfl | rfl
  · exact ⟨_, .full hδ.isInacc.1.1, rfl, rfl⟩
  · exact ⟨_, .countable hδ.isInacc.1.1, rfl, rfl⟩

variable [Countable V] {δ P : V} {J : Set V} {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}

/-- **Theorem 2.1** for an arbitrary generic extension and collapse. Let `δ` be supercompact, let `P` be the set of conditions of one of the two
stationary towers at `δ`, let `J` be a `V`-generic filter, and `W = V[J]`.

* The generic ultrapower has a Mostowski collapse `π`, unique on the functions with domain in `J`.
* Its range `M` is a model of ZFC. Let `φ` be a `Π₂` formula and `a ∈ M`. If `M ⊨ □^{ω₁} φ(a)`, then `V[J] ⊨ φ(a)`. For the full tower, `M ⊨ □^δ φ(a)`
  implies `V[J] ⊨ φ(a)`. -/
theorem main_theorem2_1 (hδ : IsSupercompact δ) (hP : P = condP δ ∨ P = condQ δ) (hJ : IsGen P (towerRel P) J)
    (hW : IsGenExt J W i) :
    (∃ π, IsUltMap J i π ∧ ∀ π', IsUltMap J i π' → ∀ f, IsFnOn J f → π' f = π f) ∧
      ∀ π, IsUltMap J i π → ∃ _ : IsZFC (ultM J π), ∀ φ : L.BoundedFormula Empty 1, IsPi2 φ → ∀ a : ultM J π,
        (∀ κ, IsOmega1 κ → BoxExt κ φ ![a] → φ.Realize Empty.elim ![(a : W)]) ∧
          (P = condP δ → ∀ d : ultM J π, (d : W) = i δ → BoxExt d φ ![a] → φ.Realize Empty.elim ![(a : W)]) := by
  obtain ⟨ℙ, hℙ, rfl, hR⟩ := exists_isTower hδ hP
  rw [← hR] at hJ
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hJ.generic) hW
  obtain ⟨ρ₀, hρ₀, huniq⟩ := existsUnique_isCollapse hδ hℙ hJ.generic
  have hall : ∀ π, IsUltMap J i π → ∀ f (h : IsFnOn J f), π f = e (ρ₀ (ucls hJ.generic hℙ h)) := fun π hπ f h => by
    obtain ⟨ρ, hρ, h1⟩ := IsUltMap.exists_isCollapse (J := hJ.generic) (hℙ := hℙ) hπ e he
    rw [h1 f h, huniq ρ hρ]
  classical
  refine ⟨⟨fun f => if h : IsFnOn J f then e (ρ₀ (ucls hJ.generic hℙ h)) else i ∅, ?_, fun π' hπ' f hf => ?_⟩, fun π hπ => ?_⟩
  · exact hρ₀.isUltMap e he fun f h => dite_eq_left h
  · beta_reduce; rw [dite_eq_left hf]; exact hall π' hπ' f hf
  · obtain ⟨t, ht⟩ := exists_ult_equiv (J := hJ.generic) hρ₀ e (hall π hπ)
    have hZ : IsZFC (ultM J π) := IsZFC.of_equiv t
    have hZ' : IsZFC (ultM hJ.generic.carrier π) := hZ
    have : Countable (hJ.generic.uf hℙ).Fnc := inferInstanceAs (Countable {f : V // _})
    have : Countable (hJ.generic.uf hℙ).Ult := (hJ.generic.uf hℙ).cls_surjective.countable
    refine ⟨hZ, fun φ hφ a => ?_⟩
    obtain ⟨a, rfl⟩ := t.surjective a
    obtain ⟨h1, h2⟩ := theorem2_1 hδ hφ hℙ hJ.generic hρ₀ a
    have h3 : φ.Realize Empty.elim ![((t a : ultM J π) : W)] ↔ φ.Realize Empty.elim ![ρ₀ a] := by
      rw [ht, ← realize_equiv e]
      exact iff_of_eq (congrArg _ (funext fun k => by fin_cases k; rfl))
    have h4 : ∀ k, BoxExt (t k) φ ![t a] → Box k φ ![a] := fun k h => by
      have : Countable (ultM hJ.generic.carrier π) := t.symm.injective.countable
      rw [boxExt_iff] at h
      refine (box_equiv t).1 ?_
      rwa [show (fun j => t ((![a] : Fin 1 → _) j)) = ![t a] from funext fun j => by fin_cases j; rfl]
    rw [h3]
    refine ⟨fun κ hκ h => ?_, fun hP' d hd h => ?_⟩
    · obtain ⟨κ, rfl⟩ := t.surjective κ
      exact h1 κ ((UP.map_iff (P := fun _ c => IsOmega1 (c 0)) (by prove_up) t.toElementaryEmbedding ![κ]).1 hκ) (h4 κ h)
    · obtain ⟨d, rfl⟩ := t.surjective d
      refine h2 hP' d (e.injective ?_) (h4 d h)
      rw [← ht, hd]; exact (he δ).symm

omit [Countable V] in
/-- The image of the universally Baire sets under `j`, computed in the constructed extension. -/
theorem isJ_uBs {ℙ : ForcingNotion V} {hℙ : IsTower δ ℙ} (hJ : IsGen ℙ.P ℙ.R J) {ρ : (hJ.generic.uf hℙ).Ult → hJ.generic.Ext}
    (e : hJ.generic.Ext ≃[L] W) {π : V → W} (hπ : ∀ f (h : IsFnOn J f), π f = e (ρ (ucls hJ.generic hℙ h)))
    (h : ρ ((hJ.generic.uf hℙ).j (uBs V)) = uBs _) {a : V} (ha : a ∈ J) : π (lam a fun _ => uBs V) = uBs W := by
  obtain ⟨h1, h2⟩ := ucls_const (J := hJ.generic) (hℙ := hℙ) (x := uBs V) ha
  rw [hπ _ h1, h2, h]
  exact (UP.map_iff (P := fun _ c => c 0 = uBs _) (by prove_up) e.toElementaryEmbedding ![uBs _]).2 rfl

/-- **Tower Sealing for the full tower**, for an arbitrary generic extension and collapse: if `δ` is supercompact and `J` is a generic filter on the
full stationary tower at `δ`, then `j(Γ^∞)` is the set of the universally Baire sets of `V[J]`. -/
theorem main_towerSealing_full (hδ : IsSupercompact δ) (hJ : IsGen (condP δ) (towerRel (condP δ)) J) (hW : IsGenExt J W i)
    {π : V → W} (hπ : IsUltMap J i π) {a : V} (ha : a ∈ J) : π (lam a fun _ => uBs V) = uBs W := by
  let ℙ := towerP δ hδ.isInacc.1.1
  have hℙ : IsTower δ ℙ := .full _
  have hJ' : IsGen ℙ.P ℙ.R J := hJ
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hJ'.generic) hW
  obtain ⟨ρ, hρ, h1⟩ := IsUltMap.exists_isCollapse (J := hJ'.generic) (hℙ := hℙ) hπ e he
  exact isJ_uBs hJ' e h1 (towerSealing_full hδ hℙ hJ'.generic hρ rfl) ha

/-- **Theorem 3.4**, **Tower Sealing**, for an arbitrary generic extension and collapse, and for both towers. If `δ` is supercompact, there is a
proper class of Woodin cardinals and `J` is a generic filter on one of the stationary towers at `δ`, then `j(Γ^∞)` is the set of the universally Baire
sets of `V[J]`. Steel's Corollary 4.6 is a hypothesis. It is used only for the countable tower, for which Steel states it; the paper cites it for both. -/
theorem main_theorem3_4 (h46 : Steel.Corollary4_6.{u}) (hδ : IsSupercompact δ) (hC : ManyWoodin V) (hP : P = condP δ ∨ P = condQ δ)
    (hJ : IsGen P (towerRel P) J) (hW : IsGenExt J W i) {π : V → W} (hπ : IsUltMap J i π) {a : V} (ha : a ∈ J) :
    π (lam a fun _ => uBs V) = uBs W := by
  obtain ⟨ℙ, hℙ, rfl, hR⟩ := exists_isTower hδ hP
  rw [← hR] at hJ
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hJ.generic) hW
  obtain ⟨ρ, hρ, h1⟩ := IsUltMap.exists_isCollapse (J := hJ.generic) (hℙ := hℙ) hπ e he
  exact isJ_uBs hJ e h1 (theorem3_4 h46 hδ hC hℙ hJ.generic hρ) ha

end UltimateL
