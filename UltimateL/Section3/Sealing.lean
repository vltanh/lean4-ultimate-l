module

public import UltimateL.Section3.Inclusion
public import UltimateL.Section3.Closure
public import SetModel.StationaryTower.Ordinals
public import SetModel.UniversallyBaire.ClosedForcing

/-!
# Tower Sealing

Section 3 of the paper. Let `δ` be a supercompact cardinal, `J` a generic filter on the full or the countable tower at `δ`, and
`j : V → M ⊆ V[J]` the associated embedding. The set `j(Γ^∞)` consists of the universally Baire sets of `V[J]` that belong to `M`
(`mem_image_uBs_iff`). For the full tower all sets of reals of `V[J]` belong to `M`, so `j(Γ^∞) = Γ^∞` of `V[J]`
(`towerSealing_full`). For the countable tower the equality is equivalent to the statement that every universally Baire set of `V[J]`
belongs to `M` (`towerSealing_iff`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

instance [Countable V] (J : TowerUF V) : Countable J.Ult :=
  have : Countable J.Fnc := inferInstanceAs (Countable {f : V // ∃ a, a ∈ J.J ∧ IsFn f a})
  J.cls_surjective.countable

variable [Countable V] {δ : V} (hδ : IsSupercompact δ) {ℙ : ForcingNotion V} (hℙ : IsTower δ ℙ) (J : Generic ℙ)
  {π : (J.uf hℙ).Ult → J.Ext} (hπ : J.IsCollapse hℙ π)

include hδ hπ

/-- The generic ultrapower contains the reals of the extension. The paper states that `j(ℝ)` is the set of the reals of `V[J]` without an argument. The proof here
is that of Theorem 2.1, with a self-generic model (`exists_π_eq_of_subset`). -/
theorem exists_π_eq_real {x : J.Ext} (hx : IsFunc x omega omega) : ∃ a, π a = x := by
  obtain ⟨κ, hκ, hP, hR⟩ := exists_condK hδ.isInacc hℙ
  have hω : SizeLt (prod omega omega : V) κ := by
    have hsm : SmallCard κ := hκ.elim (fun h => h ▸ hδ.isInacc.smallCard) fun h => h.smallCard
    exact hsm.2.2 _ _ (hsm.of_countable (.refl _)) (hsm.of_countable (.refl _))
  refine exists_π_eq_of_subset hδ hκ hℙ hP hR J hπ hω fun z hz => ?_
  have h1 : (J.uf hℙ).j (prod omega omega) = prod omega omega :=
    (up_j_iff (P := fun _ c => c 0 = prod omega omega) (by prove_up) (J.uf hℙ) ![prod omega omega]).2 rfl
  rw [h1, ← hπ.emb_apply, hπ.emb.map_prod, hπ.emb.map_omega]
  exact hx.1 z hz

/-- A set of the generic ultrapower whose image is universally Baire is universally Baire in the ultrapower. -/
theorem isUB_of_isUB_image {a : (J.uf hℙ).Ult} (ha : IsUB (π a)) : IsUB a := by
  let e := hπ.emb
  have haR : a ⊆ Rl _ := fun x hx => mem_Rl.2 (e.isReal_iff.1 (mem_Rl.1 (ha.1 _ (e.mem_iff.2 hx))))
  refine ⟨haR, fun X τ f hτ hf => ?_⟩
  by_contra hcon
  obtain ⟨φ, hφ, h⟩ := exists_pi2_noBP.{u}
  have hB := hτ.isBase
  have hC := UBForm.contD_of_isContR hτ hf
  -- the failure of the property of Baire is preserved by closed forcing
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := (J.uf hℙ).Ult)
  let t : (J.uf hℙ).Ult := opair X (opair τ (opair f a))
  have hbox : Box κ φ ![t] := fun P R hP hc p hp => by
    let ℚ : ForcingNotion (J.uf hℙ).Ult := ⟨P, R, hP⟩
    refine (forces_iff (ℙ := ℚ)).2 ⟨hp, fun G _ => ?_⟩
    rw [show (fun i => G.val (chk ((![t] : Fin 1 → (J.uf hℙ).Ult) i))) = ![G.chkEmb t] from by
      funext i; fin_cases i; rfl]
    refine (h ⟨G.Ext⟩ _).2 ?_
    simp only [t]
    rw [G.chkEmb.map_opair, G.chkEmb.map_opair, G.chkEmb.map_opair, noBP_iff]
    rintro ⟨S, N, h1⟩
    obtain ⟨S₀, N₀, h2⟩ := G.exists_baseBP hκ hc hB h1
    exact hcon (hasBP_of_baseBP hτ hf h2)
  have h1 := (h ⟨J.Ext⟩ _).1 ((theorem2_1 hδ hφ hℙ J hπ t).1 κ hκ hbox)
  change NoBP (e t) at h1
  simp only [t] at h1
  rw [e.map_opair, e.map_opair, e.map_opair, noBP_iff] at h1
  refine h1 (ha.exists_baseBP (Y := e (Rl _)) ((d0_isBase.endEmb e ![X, τ]).2 hB) ?_)
  have hD : D0.{u} fun _ (c : Fin 5 → _) => UBForm.ContD (c 0) (c 1) (c 2) (c 3) (c 4) := by
    unfold UBForm.ContD; prove_d0
  have h2 := (hD.endEmb e ![omega, Rl _, X, τ, f]).2 hC
  change UBForm.ContD (e omega) (e (Rl _)) (e X) (e τ) (e f) at h2
  rwa [e.map_omega] at h2

/-- The image `j(Γ^∞)` consists of the universally Baire sets of `V[J]` that belong to `M`. -/
theorem mem_image_uBs_iff {A : J.Ext} : A ∈ π ((J.uf hℙ).j (uBs V)) ↔ IsUB A ∧ ∃ a, π a = A := by
  have h1 : (J.uf hℙ).j (uBs V) = uBs (J.uf hℙ).Ult :=
    (up_j_iff (P := fun _ c => c 0 = uBs _) (by prove_up) (J.uf hℙ) ![uBs V]).2 rfl
  constructor
  · intro h
    exact ⟨mem_uBs.1 (image_uBs_subset hδ hℙ J hπ A h), let ⟨a, h⟩ := hπ.trans _ _ h; ⟨a, h.symm⟩⟩
  · rintro ⟨hA, a, rfl⟩
    rw [hπ.mem_iff, h1]
    exact mem_uBs.2 (isUB_of_isUB_image hδ hℙ J hπ hA)

/-- **Tower Sealing** as a statement about `M`: `j(Γ^∞) = Γ^∞` of `V[J]` if and only if every universally Baire set of `V[J]` belongs
to `M`. -/
theorem towerSealing_iff : π ((J.uf hℙ).j (uBs V)) = uBs J.Ext ↔ ∀ A : J.Ext, IsUB A → ∃ a, π a = A := by
  constructor
  · intro h A hA
    exact ((mem_image_uBs_iff hδ hℙ J hπ).1 (h ▸ mem_uBs.2 hA)).2
  · intro h
    exact SetModel.ext fun A => (mem_image_uBs_iff hδ hℙ J hπ).trans
      ⟨fun h1 => mem_uBs.2 h1.1, fun h1 => ⟨mem_uBs.1 h1, h A (mem_uBs.1 h1)⟩⟩

/-- For the full tower, every set of reals of `V[J]` belongs to `M`. -/
theorem exists_π_eq_of_subset_Rl (hP : ℙ.P = condP δ) {A : J.Ext} (hA : A ⊆ Rl J.Ext) : ∃ a, π a = A := by
  have hi := hδ.isInacc
  have hP' : ℙ.P = condK δ δ := hP.trans (condP_eq hi)
  have hR : ℙ.R = towerRel (condK δ δ) := by
    obtain ⟨κ, -, h1, h2⟩ := exists_condK hi hℙ
    rw [h2, ← h1, hP']
  refine exists_π_eq_of_subset hδ (.inl rfl) hℙ hP' hR J hπ (y := Rl V) ?_ fun x hx => ?_
  · have hw : SizeLt (omega : V) δ := ⟨omega, hi.2.1, .refl _⟩
    exact .mono (leC_of_subset (y := power (prod omega omega)) fun f hf => mem_power.2 (mem_Rl.1 hf).1) (hi.power (hi.smallCard.prod hw hw))
  · have h1 : (J.uf hℙ).j (Rl V) = Rl _ :=
      (up_j_iff (P := fun _ c => c 0 = Rl _) (by prove_up) (J.uf hℙ) ![Rl V]).2 rfl
    obtain ⟨a, rfl⟩ := exists_π_eq_real hδ hℙ J hπ (mem_Rl.1 (hA x hx))
    rw [h1, hπ.mem_iff]
    exact mem_Rl.2 (hπ.emb.isReal_iff.1 (mem_Rl.1 (hA _ hx)))

/-- **Theorem 3.4** (`thm:sealing`), for the full tower. If `δ` is a supercompact cardinal and `J` is a generic filter on the full
stationary tower at `δ`, then `j(Γ^∞) = Γ^∞` of `V[J]`.

Departure from the paper: for the reverse inclusion the paper cites Steel's Corollary 5.6(2), as Corollary 4.6, for both towers, but Steel states and proves it for the countable
tower only. Here `M` contains every set of reals of `V[J]` (`exists_π_eq_of_subset_Rl`), and such a set is universally Baire in `M` if it is so in `V[J]`
(`isUB_of_isUB_image`), by Theorem 2.1 for the `Π₂` formula that says that a preimage of the set does not have the property of Baire. No Woodin cardinal is used. -/
theorem towerSealing_full (hP : ℙ.P = condP δ) : π ((J.uf hℙ).j (uBs V)) = uBs J.Ext :=
  (towerSealing_iff hδ hℙ J hπ).2 fun _ hA => exists_π_eq_of_subset_Rl hδ hℙ J hπ hP hA.1

end UltimateL
