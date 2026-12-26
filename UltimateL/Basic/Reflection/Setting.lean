module

public import UltimateL.Basic.Reflection.Main
public import UltimateL.Basic.Reflection.StationaryMissedSets
public import UltimateL.Basic.Reflection.SymmetricExtension
public import UltimateL.Basic.Reflection.UltrapowerTreeAbsoluteness
public import UltimateL.Basic.Suslin.Captured
public import UltimateL.Basic.Suslin.SuslinDescent

/-!
# The reflection theorem from a good tree

Let `W = L(A, ℝ)` be a transitive submodel of a countable model `V` of ZFC with unboundedly many inaccessible cardinals. Let `W` satisfy AD, and let `T` be a good
tree on `ω × κ` in `W` for the largest Suslin cardinal. The reflection theorem says that a real formula that holds for some set of reals of `W` holds for some set
that is Suslin with its complement (`ReflectsGood SCS`). This file constructs, from a counterexample, the situation that the hull theorem (`hullStatement`) excludes.

1. A counterexample gives a level of the hierarchy over `T`, its cone ultrapower, a real and the reals that satisfies `SymCtr` in `W`. The level is given by an
   inaccessible cardinal of `V`. It satisfies `Ctr`, because all sets of reals of `W` belong to the hierarchy over the ultrapower (`EndEmb.exists_eq_of_last`).
2. A relation `Y` on an ordinal codes the trees, and there is a model `N` with Woodin cardinals below `ω₁` of `W` and `Y ∈ N` (`WoodinModel`). An inaccessible
   cardinal `μ` of `V` is inaccessible in `N`, and `HullHyp` holds in `V_μ` of `N`.
3. The reals of `W` are the reals of a symmetric extension of `V_μ` of `N` by `Col(ω, <l)`, so `SymCtr` holds in the extension.

## Main results

* `EndEmb.ctr`: the properties `Ctr` of a counterexample hold in every sufficiently large transitive submodel of `W` with the same reals.
* `exists_symCtr`: the level of step 1.
* `WoodinModel.exists_hullHyp`: the hypotheses `HullHyp` of the hull theorem hold in submodels of the model with Woodin cardinals.
* `RealLevels.exists_symCtr`: the property `SymCtr` moves from `W` to a symmetric extension.
* `not_symCtr`: no level as in step 1 exists.
* `reflectsGood_SCS`: the reflection theorem.

## References

* J. R. Steel, *The derived model theorem*, Sections 6 and 7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### The properties of a counterexample to reflection -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {T κ E x : V}

/-- The lists of the traces of the types over a good tree for the largest Suslin cardinal capture every set of reals. -/
theorem IsGT.capBy_trS {e : Fin 5 → ℕ} (hG : IsGT e κ T (trS T κ)) (hL : Last κ T) (h : AD V) (hd : DCon (Rl V)) (hE : E ⊆ Rl V) : CapBy (trS T κ) E := by
  obtain ⟨r, hr, h1⟩ := captured_of_not_isSuslin h hd hG.reg hG.unc hG.tree hL.2 hE
  refine ⟨r, hr, fun x hx hrx => ?_⟩
  have h2 : app (trS T κ) x = trL T κ x := app_lam hx
  show ∃ β, β ∈ dom (app (trS T κ) x) ∧ app (app (trS T κ) x) β = trE E x
  rw [h2]
  exact h1 x hx hrx

/-- The ordinal of a good tree is an image of the reals. -/
theorem IsGT.isImR {e : Fin 5 → ℕ} {Ξ : V} (hG : IsGT e κ T Ξ) : IsImR κ := by
  obtain ⟨φ, hφ⟩ := hG.norms
  refine isImR_Rl.of_cover ⟨_, hG.unc⟩ (F := app (app φ ∅)) fun β hβ => ?_
  obtain ⟨x, hx, h⟩ := (hφ.onto β).1 hβ
  exact ⟨x, mem_Rl.2 (mem_proj.1 hx).1, h⟩

/-- For `x` in the projection `U` of a good tree the set `C_x` is Suslin, and so is its complement. -/
theorem IsGT.scs_gsc {e : Fin 5 → ℕ} {Ξ : V} (hG : IsGT e κ T Ξ) (hx : x ∈ proj T κ) : SCS (gsc (num (e 2)) (proj T κ) x) := by
  have hxR : x ∈ Rl V := mem_Rl.2 (mem_proj.1 hx).1
  have h1 : ∀ i, IsSuslin (gsc (num (e i)) (proj T κ) x) := fun i =>
    ⟨_, κ, hG.ord, isTreeOn_sctT (num_mem_omega _) hxR hG.tree, (proj_sctT (num_mem_omega _) hxR).symm⟩
  refine ⟨h1 2, ?_⟩
  rw [show Rl V \ gsc (num (e 2)) (proj T κ) x = gsc (num (e 3)) (proj T κ) x from ext fun v => ?_]
  · exact h1 3
  · rw [mem_sdiff, mem_gsc, mem_gsc]
    refine and_congr_right fun hv => ?_
    obtain ⟨h2, h3⟩ := hG.codes x v hx hv
    rw [h3, ← h2]
    exact ⟨fun h h' => h ⟨hv, h'⟩, fun h h' => h h'.2⟩

theorem mem_Vs_of_subset_Rl {γ B : V} (hγ : IsLim γ) (hω : (omega : V) ∈ γ) (hB : B ⊆ Rl V) : B ∈ Vs γ :=
  isTrans_mem_Vs hγ (fun x hx => mem_power.2 (mem_Rl.1 (hB x hx)).1) (power_mem_Vs hγ (prod_mem_Vs hγ (ord_mem_Vs hγ hω) (ord_mem_Vs hγ hω)))

end Defs

/-- Let `Q` satisfy AD and have an ordinal that is an inaccessible cardinal in a larger model `V` of ZFC. Then for every set `C` of reals of `Q` the least level of
`L(C, ℝ)` that satisfies ZF exists in `Q`, and AD holds in it. -/
theorem levelAD_of_isInacc {Q V : Type u} [L.Structure Q] [L.Structure V] [IsZF Q] [IsZFC V] (j : EndEmb Q V) {μ : Q} (hμ : IsInacc (j μ)) (hAD : AD Q) {C : Q} (hC : C ⊆ Rl Q) :
    LevelAD C := by
  have hl : IsLim (j μ) := hμ.1.1
  have h1 : ∀ {B : Q}, B ⊆ Rl Q → j B ∈ Vs (j μ) := fun {B} hB =>
    mem_Vs_of_subset_Rl hl hμ.smallCard.2.1 fun z hz => by obtain ⟨z, hz', rfl⟩ := j.mem_map.1 hz; exact j.mem_Rl_iff.2 (hB z hz')
  obtain ⟨γ, hγ, hγμ⟩ := hμ.exists_isLst (X := j (opair C (Rl Q))) (by rw [j.map_opair]; exact opair_mem_Vs hl (h1 hC) (h1 (Subset.refl _)))
  obtain ⟨γ, -, rfl⟩ := j.mem_map.1 (show γ ∈ j (succ μ) by rw [j.map_succ]; exact (hγ.1.mem_succ_iff hl.1).2 hγμ)
  exact ⟨γ, j.isLst_iff.1 hγ, fun A _ hA => hAD A hA⟩

/-- **The properties of a counterexample in a submodel.** Let `T` be a good tree on `ω × κ` for the largest Suslin cardinal in a model `W` of AD and DC, and let `ψ`
hold at `x₀` for a set `E` of reals, but for no set of reals that is Suslin with its complement. Then a transitive submodel `Q` with the same reals satisfies `Ctr`,
if it contains `T`, its ultrapower, `E`, and the functions from the degrees to `κ`, if it is `L(A, ℝ)` for a set `A` of reals, and if it has an ordinal that is
inaccessible in a larger model `V` of ZFC. -/
theorem EndEmb.ctr {Q W V : Type u} [L.Structure Q] [L.Structure W] [L.Structure V] [IsZF Q] [IsZF W] [IsZFC V] (q : EndEmb Q W) (j : EndEmb Q V) (hR : q (Rl Q) = Rl W)
    (hAD : AD W) (hDC : DC W) {e : Fin 5 → ℕ} {ψ : RF 1} {κ T κ' S x₀ A E μ : Q} (hG : IsGT e (q κ) (q T) (trS (q T) (q κ))) (hL : Last (q κ) (q T)) (hκ' : q κ' = ulO (q κ))
    (hS : q S = ulT (q κ) (q T)) (hx₀ : x₀ ∈ Rl Q) (hF : ∀ f, f ∈ Fnd (q κ) → ∃ g, q g = f) (hA : A ⊆ Rl Q) (hgen : ∀ x, InL (opair A (Rl Q)) x) (hμ : IsInacc (j μ))
    (hE : E ⊆ Rl Q) (hψ : ψ.Real (q E) ![q x₀]) (hn : ∀ E, SCS E → ¬ ψ.Real E ![q x₀]) : Ctr e ψ κ T κ' S x₀ := by
  have hR' : ∀ x, x ∈ Rl W → ∃ y, q y = x := fun x hx => by rw [← hR] at hx; obtain ⟨y, -, h⟩ := q.mem_map.1 hx; exact ⟨y, h.symm⟩
  have hsub : ∀ {B : Q}, B ⊆ Rl Q → q B ⊆ Rl W := fun hB => hR ▸ q.subset_iff.2 hB
  have hADQ : AD Q := q.ad hR' hAD
  have hκ : IsOrd κ := q.isOrd_iff.1 hG.ord
  have hT : IsTreeOn T κ := q.isTreeOn_iff.1 hG.tree
  have hG' : IsGT e κ T (trS T κ) := q.isGT_of_map hR (by rw [q.map_trS hR hκ hT]; exact hG)
  have hI : IsImR κ := hG'.isImR
  obtain ⟨hu, hu'⟩ := q.map_ulT hR hAD hDC hG'.ord hF
  have hreal : ∀ B, ψ.Real (q B) ![q x₀] ↔ ψ.Real B ![x₀] := fun B => by
    rw [← ψ.real_endEmb q (fun y hy => let ⟨x, h⟩ := hR' y hy; ⟨x, h.symm⟩)]
    refine iff_of_eq (congrArg _ ?_)
    ext i; fin_cases i; rfl
  have hsus : ∀ {B}, IsSuslin B → IsSuslin (q B) := fun {B} ⟨T', α, hα, hT', h⟩ => ⟨q T', q α, q.isOrd_iff.2 hα, q.isTreeOn hT', by rw [h, q.map_proj hR hT' hα]⟩
  have hp : q (proj T κ) = proj (q T) (q κ) := q.map_proj hR hG'.tree hG'.ord
  refine ⟨hADQ, dc_of_inL hA hgen (q.dcon_Rl hR' (hDC _)), ⟨_, hG', fun B hB => ?_⟩, ⟨fun B hB => ?_, fun h => hL.2 ?_⟩, q.inj (hκ'.trans hu.symm), q.inj (hS.trans (hu' T).symm), hx₀,
    ⟨A, hA, hgen⟩, fun x _ => levelAD_of_isInacc j hμ hADQ gsc_subset, ⟨E, hE, (hreal E).1 hψ⟩, fun x hx r hr _ h => hn _ ?_ ((hreal _).2 h)⟩
  · refine (q.cn_iff hR fun z hz => ?_).1 (hG.capBy_trS hL hAD (hDC _) (hsub hB))
    rw [← q.map_trS hR hκ hT, ← q.map_app, ← q.map_dom, q.exists_mem, ← q.map_trE]
    simp only [← q.map_app, q.eq_iff]
  · exact (q.isSus_iff_of_AD hR hAD hG'.ord hI hG'.inf).1 (hL.1 _ (hsus hB))
  · have h1 := hsus h
    rwa [q.map_sdiff, hR, hp] at h1
  · have h1 := (hG'.scs_gsc hx).of_code hr
    refine ⟨hsus h1.1, ?_⟩
    have h2 := hsus h1.2
    rwa [q.map_sdiff, hR] at h2

/-! ### The level -/

theorem InL.of_opair {V : Type u} [L.Structure V] [IsZF V] {X x y : V} (h : InL X (opair x y)) : InL X x ∧ InL X y := by
  have h1 : InL X (upair x y) := h.mem (by simp [opair])
  exact ⟨h1.mem (by simp), h1.mem (by simp)⟩

theorem ord_mem_of_mem_Vs {V : Type u} [L.Structure V] [IsZF V] {α μ : V} (hμ : IsOrd μ) (hα : IsOrd α) (h : α ∈ Vs μ) : α ∈ μ := by rwa [mem_Vs hμ, rk_ord hα] at h

/-- The level of an inaccessible cardinal `μ` of the hierarchy over an element of `V_μ` is a subset of `V_μ`. -/
theorem IsInacc.Lv_subset_Vs {V : Type u} [L.Structure V] [IsZFC V] {μ X : V} (hμ : IsInacc μ) (hX : X ∈ Vs μ) : Lv X μ ⊆ Vs μ := fun x hx => by
  rw [Lv_lim hμ.1.1, mem_bigU] at hx
  obtain ⟨β, hβ, h⟩ := hx
  exact isTrans_Vs hμ.1.1.1 _ (hμ.Lv_mem_Vs hX hβ) _ h

/-- If the inaccessible cardinals are unbounded, then every set belongs to `V_μ` for an inaccessible `μ`. -/
theorem exists_isInacc_mem_Vs {V : Type u} [L.Structure V] [IsZF V] (h : ∀ α : V, IsOrd α → ∃ μ : V, IsInacc μ ∧ α ∈ μ) (x : V) : ∃ μ : V, IsInacc μ ∧ x ∈ Vs μ := by
  obtain ⟨μ, hμ, h1⟩ := h _ (isOrd_rk x)
  exact ⟨μ, hμ, (mem_Vs hμ.1.1.1).2 h1⟩

/-- **A level with the properties of a counterexample.** Let `W = L(A, ℝ)` be a transitive submodel, with all ordinals, of a model `V` of ZFC with unboundedly many
inaccessible cardinals, and let `T` be a good tree on `ω × κ` in `W` for the largest Suslin cardinal. If some real formula that holds for a set of reals of `W` at
`x₀` does not hold there for a set that is Suslin with its complement, then some level of the hierarchy over `T`, its ultrapower, `x₀` and the reals satisfies
`SymCtr` in `W`. -/
theorem exists_symCtr {W V : Type u} [L.Structure W] [L.Structure V] [IsZF W] [Countable W] [IsZFC V] (j : EndEmb W V) (hO : ∀ α : V, IsOrd α → ∃ β, j β = α)
    (hin : ∀ α : V, IsOrd α → ∃ μ : V, IsInacc μ ∧ α ∈ μ) (hAD : AD W) (hDC : DC W) {A : W} (hA : A ⊆ Rl W) (hgen : ∀ x, InL (opair A (Rl W)) x) {e : Fin 5 → ℕ} {κ T : W}
    (hG : IsGT e κ T (trS T κ)) (hL : Last κ T) (h : ¬ ReflectsGood (SCS (V := W))) :
    ∃ (ψ : RF 1) (x₀ γ : W), x₀ ∈ Rl W ∧ SymCtr e ψ κ T (ulO κ) (ulT κ T) x₀ (Rl W) γ := by
  unfold ReflectsGood at h
  push Not at h
  obtain ⟨ψ, x₀, hx₀, ⟨E, hE, hψ⟩, hn⟩ := h
  refine ⟨ψ, x₀, ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, p = opair (opair κ T) (opair (opair (ulO κ) (ulT κ T)) x₀) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = opair p (Rl W) := ⟨_, rfl⟩
  -- `W = L(⟨p, ℝ⟩)`
  have hall : ∀ w : W, InL X w := by
    have hXR : InL X (Rl W) := hX ▸ inL_right _ _
    have h1 : InL X p := hX ▸ inL_left _ _
    rw [hp] at h1
    have h2 := h1.of_opair.2.of_opair.1.of_opair
    obtain ⟨A', hA'⟩ := (InL.emb X).exists_eq_of_last ((InL.emb X).map_Rl_eq fun x hx => ⟨⟨x, hXR.mem hx⟩, rfl⟩) (fun β hβ => InL.exists_ord X hβ) hAD hDC hG hL
      (S := ⟨_, h2.2⟩) (κ₁ := ⟨_, h2.1⟩) rfl rfl hA
    have h3 : InL X A := hA' ▸ A'.2
    exact fun w => InL.trans (InL.opair_mem h3 hXR) (hgen w)
  obtain ⟨β₁, hβ₁, h1⟩ := hall (opair (Fnd κ) (opair A E))
  obtain ⟨β₂, hβ₂, h2⟩ := hgen p
  -- the level
  obtain ⟨μ₀, hμ₀, -⟩ := hin ∅ isOrd_empty
  obtain ⟨μ₀, rfl⟩ := hO μ₀ hμ₀.1.1.1
  obtain ⟨γ, hγ, h3⟩ := exists_isInacc_mem_Vs hin (opair (opair (opair (j β₁) (j β₂)) (j μ₀)) (j X))
  have hlγ : IsLim γ := hγ.1.1
  obtain ⟨γ, rfl⟩ := hO γ hlγ.1
  obtain ⟨h3, hXγ⟩ := mem_of_opair_mem_Vs hlγ h3
  obtain ⟨h3, h4⟩ := mem_of_opair_mem_Vs hlγ h3
  obtain ⟨h3, h5⟩ := mem_of_opair_mem_Vs hlγ h3
  have hγO : IsOrd γ := j.isOrd_iff.1 hlγ.1
  replace h3 : β₁ ∈ γ := j.mem_iff.1 (ord_mem_of_mem_Vs hlγ.1 (j.isOrd_iff.2 hβ₁) h3)
  replace h5 : β₂ ∈ γ := j.mem_iff.1 (ord_mem_of_mem_Vs hlγ.1 (j.isOrd_iff.2 hβ₂) h5)
  replace h4 : μ₀ ∈ γ := j.mem_iff.1 (ord_mem_of_mem_Vs hlγ.1 hμ₀.1.1.1 h4)
  have hzf : IsZFs (Lv X γ) := by rw [← j.isZFs_iff, j.map_Lv]; exact hγ.isZFs_Lv hXγ
  have hT : IsTrans (Lv X γ) := isTrans_Lv _ _
  have hord : ∀ α, α ∈ Lv X γ → IsOrd α → α ∈ γ := fun α hα hαO => j.mem_iff.1 (ord_mem_of_mem_Vs hlγ.1 (j.isOrd_iff.2 hαO)
    (hγ.Lv_subset_Vs hXγ _ (by rw [← j.map_Lv]; exact j.mem_iff.2 hα)))
  have := hzf.isZF
  have hXQ : X ∈ Lv X γ := self_mem_Lv _ _
  have hOQ : ∀ {α}, α ∈ γ → α ∈ Lv X γ := fun hα => ord_subset_Lv X hγO _ hα
  have hctL : ctL κ T (ulO κ) (ulT κ T) x₀ (Rl W) γ = Lv X γ := by rw [hX, hp]; rfl
  refine ⟨γ, hx₀, hγO, by rw [hctL]; exact hzf, by rw [hctL]; exact hord, Subset.refl _, fun _ _ hy => hy, ?_⟩
  rw [hctL]
  -- the elements of the level
  obtain ⟨hpQ, hRQ⟩ := hT.of_opair_mem (hX ▸ hXQ : opair p (Rl W) ∈ Lv X γ)
  obtain ⟨h6, h7⟩ := hT.of_opair_mem (hp ▸ hpQ : opair (opair κ T) (opair (opair (ulO κ) (ulT κ T)) x₀) ∈ Lv X γ)
  obtain ⟨hκQ, hTQ⟩ := hT.of_opair_mem h6
  obtain ⟨h6, hxQ⟩ := hT.of_opair_mem h7
  obtain ⟨hκ'Q, hSQ⟩ := hT.of_opair_mem h6
  obtain ⟨hFQ, h6⟩ := hT.of_opair_mem (Lv_mono (hγO.1 _ h3) _ h1)
  obtain ⟨hAQ, hEQ⟩ := hT.of_opair_mem h6
  let q := setEmb hT
  have hR : q (Rl (setSub (Lv X γ))) = Rl W := q.map_Rl_eq fun x hx => ⟨⟨x, hT _ hRQ _ hx⟩, rfl⟩
  have hsub : ∀ {B : setSub (Lv X γ)}, q B ⊆ Rl W → B ⊆ Rl (setSub (Lv X γ)) := fun hB => q.subset_iff.1 (hR ▸ hB)
  have hX' : (⟨X, hXQ⟩ : setSub (Lv X γ)) = opair ⟨p, hpQ⟩ (Rl _) := q.inj (by rw [q.map_opair, hR]; exact hX)
  have hgenQ : ∀ x : setSub (Lv X γ), InL (opair ⟨A, hAQ⟩ (Rl _)) x := fun x => by
    refine InL.trans (InL.opair_mem ?_ (inL_right _ _)) (hX' ▸ hzf.inL hγO hXQ x)
    refine ⟨⟨β₂, hOQ h5⟩, q.isOrd_iff.1 hβ₂, q.mem_iff.1 ?_⟩
    rw [q.map_Lv, q.map_opair, hR]; exact h2
  have key : Ctr e ψ (⟨κ, hκQ⟩ : setSub (Lv X γ)) ⟨T, hTQ⟩ ⟨ulO κ, hκ'Q⟩ ⟨ulT κ T, hSQ⟩ ⟨x₀, hxQ⟩ :=
    q.ctr (j.comp q) hR hAD hDC (A := ⟨A, hAQ⟩) (E := ⟨E, hEQ⟩) (μ := ⟨μ₀, hOQ h4⟩) hG hL rfl rfl (q.mem_Rl_iff.1 hx₀) (fun f hf => ⟨⟨f, hT _ hFQ _ hf⟩, rfl⟩) (hsub hA) hgenQ hμ₀
      (hsub hE) hψ hn
  refine (iff_of_eq (congrArg _ ?_)).1 ((rIn_iff _ _).2 (((UP.ctr.{u} e ψ).choose_spec ⟨setSub (Lv X γ)⟩ ![⟨κ, hκQ⟩, ⟨T, hTQ⟩, ⟨ulO κ, hκ'Q⟩, ⟨ulT κ T, hSQ⟩, ⟨x₀, hxQ⟩]).1 key))
  ext i; fin_cases i <;> rfl

/-! ### Codes of trees by relations on ordinals -/

section Codes

variable {V : Type u} [L.Structure V] [IsZF V] {P T κ x a : V}

/-- A set that is hereditarily ordinal definable from a parameter belongs to `L(Y)` for some relation `Y` on an ordinal. -/
theorem HD.exists_code (h : HD P a) : ∃ ν Y : V, IsOrd ν ∧ Y ⊆ prod ν ν ∧ InL Y a := by
  obtain ⟨α, hα, h1⟩ := exists_leC_ord_of_isOD h
  obtain ⟨ν, Y, hν, hY, h2⟩ := exists_ord_code hα h1
  obtain ⟨t, ht⟩ := h2 (InL.emb Y) (fun β hβ => InL.exists_ord Y hβ) ⟨⟨Y, inL_self Y⟩, rfl⟩
  exact ⟨ν, Y, hν, hY, ht ▸ t.2⟩

theorem HD.of_mem_prod_FinSeq {β : V} (hβ : IsOrd β) (hκ : IsOrd κ) (h : a ∈ prod (FinSeq β) (FinSeq κ)) : HD P a := by
  obtain ⟨s, t, hs, ht, rfl⟩ := mem_prod.1 h
  have h1 : ∀ {γ : V}, IsOrd γ → ∀ {s}, s ∈ FinSeq γ → HD P s := fun {γ} hγ {s} hs => by
    refine .of_subset (.of_mem_FinSeq (fun x hx => .ord (hγ.mem hx)) hs) fun u hu => ?_
    obtain ⟨n, hn, hf⟩ := mem_FinSeq.1 hs
    obtain ⟨m, ξ, hm, hξ, rfl⟩ := mem_prod.1 (hf.1 u hu)
    exact .opair (.ord (isOrd_omega.mem (isOrd_omega.trans hm hn))) (.ord (hγ.mem hξ))
  exact .opair (h1 hβ hs) (h1 hκ ht)

/-- A tree on `ω × κ` that is ordinal definable from a parameter is hereditarily ordinal definable from it. -/
theorem HD.of_isTreeOn (hκ : IsOrd κ) (hT : IsTreeOn T κ) (h : IsOD P T) : HD P T :=
  .of_subset h fun _ hu => by
    obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := hT.1 _ hu
    exact .of_mem_prod_FinSeq isOrd_omega hκ (opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨n, hn, hs⟩, mem_FinSeq.2 ⟨n, hn, ht⟩⟩)

theorem HD.of_mem_Rl (hx : x ∈ Rl V) (h : IsOD P x) : HD P x := .of_subset_prod isOrd_omega isOrd_omega (mem_Rl.1 hx).1 h

/-- Some relation on an ordinal codes the tuple of two trees, their ordinals and a real. -/
theorem exists_code_trees {κ' S x₀ : V} (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hκ' : IsOrd κ') (hS : IsTreeOn S κ') (hx : x₀ ∈ Rl V) :
    ∃ ν Y : V, IsOrd ν ∧ Y ⊆ prod ν ν ∧ InL Y κ ∧ InL Y T ∧ InL Y κ' ∧ InL Y S ∧ InL Y x₀ := by
  obtain ⟨ν, Y, hν, hY, h⟩ := HD.exists_code (P := opair (opair T S) x₀) (a := opair (opair T S) x₀)
    (.opair (.opair (.of_isTreeOn hκ hT (.of_opair_left (.of_opair_left (.self _)))) (.of_isTreeOn hκ' hS (.of_opair_left (.of_opair_right (.self _)))))
      (.of_mem_Rl hx (.of_opair_right (.self _))))
  exact ⟨ν, Y, hν, hY, InL.ord Y hκ, h.of_opair.1.of_opair.1, InL.ord Y hκ', h.of_opair.1.of_opair.2, h.of_opair.2⟩

end Codes

/-! ### The levels of the model with Woodin cardinals -/

namespace WoodinModel

variable {W : Type u} [L.Structure W] [IsZF W] {h : AD W} {Y l : W} (M : WoodinModel h Y l) {A : Type u} [L.Structure A] [IsZF A] (s : EndEmb A (classSub (InL M.X)))

/-- The levels and the reals of `W` are given by a submodel `A` of the model with Woodin cardinals, if it is closed under subsets and contains the cardinal `l`. -/
theorem realLevels_comp (hl : IsOmega1 l) (hs : s.Full) {l₀ : A} (hl₀ : (s l₀ : M.G.Ext) = M.G.chkEmb l) (hV : ∀ x, x ∈ Vs (s l₀) → ∃ y, s y = x) :
    RealLevels ((InL.emb M.X).comp s) M.G.chkEmb l₀ := by
  have hlr := h.isReg_omega1 hl
  have h1 := M.realLevels hlr.1 ((hl.2 _).2 ⟨isOrd_omega, .refl _⟩) hl₀
  have hll : IsLim l₀ := s.isLim_iff.1 h1.isLim
  refine ⟨⟨hll, s.mem_iff.1 (by rw [s.map_omega]; exact h1.omega_mem), fun ξ hξ => ?_⟩, fun α hα => ?_, fun z hz => ?_⟩
  · obtain ⟨R, hR, h2⟩ := h1.level (s ξ) (s.mem_iff.2 hξ)
    exact ⟨R, hR, by rw [EndEmb.comp_apply, hs.map_Vs (hll.1.mem hξ)]; exact h2⟩
  · have h2 := h1.sizeLt (s α) (s.mem_iff.2 hα)
    rwa [← hs.map_Vs (hll.1.mem hα), hs.sizeLt_iff] at h2
  · obtain ⟨ℚ, k, t, hP, -, h2, h3⟩ := M.exists_isImg hl s hl₀ hV hz
    exact ⟨ℚ, hP, k, t, h2, h3⟩

end WoodinModel

/-- **The hypotheses of the hull theorem in a model with Woodin cardinals.** Let `T` be a good tree on `ω × κ` in a model `W` of AD and DC such that the complement
of its projection is not Suslin, and let `A` be a submodel of the model with Woodin cardinals that is closed under subsets and contains `V_l`, the trees `T` and `S`,
their ordinals and the real `x₀`. Then `HullHyp` holds in `A` for some `ρ < l`. -/
theorem WoodinModel.exists_hullHyp {W : Type u} [L.Structure W] [IsZF W] [Countable W] {h : AD W} {Y l : W} (M : WoodinModel h Y l) {A : Type u} [L.Structure A] [IsZFC A] [Countable A]
    (s : EndEmb A (classSub (InL M.X))) (hl : IsOmega1 l) (hDC : DC W) (hs : s.Full) {l₀ : A} (hl₀ : (s l₀ : M.G.Ext) = M.G.chkEmb l) (hV : ∀ x, x ∈ Vs (s l₀) → ∃ y, s y = x)
    {e : Fin 5 → ℕ} {κ T Ξ κ' S x₀ : W} {κ₀ T₀ κ₀' S₀ y₀ : A} (hG : IsGT e κ T Ξ) (hns : ¬ IsSuslin (Rl W \ proj T κ)) (hκ' : IsOrd κ') (hS : IsTreeOn S κ') (hx₀ : x₀ ∈ Rl W)
    (h1 : (s κ₀ : M.G.Ext) = M.G.chkEmb κ) (h2 : (s T₀ : M.G.Ext) = M.G.chkEmb T) (h3 : (s κ₀' : M.G.Ext) = M.G.chkEmb κ') (h4 : (s S₀ : M.G.Ext) = M.G.chkEmb S)
    (h5 : (s y₀ : M.G.Ext) = M.G.chkEmb x₀) : ∃ ρ, HullHyp e l₀ κ₀ T₀ κ₀' S₀ y₀ ρ := by
  obtain ⟨ρ, hρ, hρl, hst, hsu⟩ := M.exists_isStat_missP hl hDC hG.ord hG.tree hns s h2 h1 hl₀ hV
  have hrl := M.realLevels_comp s hl hs hl₀ hV
  obtain ⟨f, hf⟩ : ∃ f, f = (InL.emb M.X).comp s := ⟨_, rfl⟩
  have hf' : ∀ a, f a = (s a : M.G.Ext) := fun a => by rw [hf]; rfl
  rw [← hf] at hrl
  rw [← hf'] at h1 h2 h3 h4 h5
  obtain ⟨i, hi⟩ : ∃ i, i = M.G.chkEmb := ⟨_, rfl⟩
  rw [← hi] at h1 h2 h3 h4 h5 hrl
  have hκ₀ : IsOrd κ₀ := f.isOrd_iff.1 (h1 ▸ i.isOrd_iff.2 hG.ord)
  have hT₀ : IsTreeOn T₀ κ₀ := f.isTreeOn_iff.1 (by rw [h1, h2]; exact i.isTreeOn hG.tree)
  have hreal : ∀ x, x ∈ Rl A → ∃ z, z ∈ Rl W ∧ i z = f x := fun x hx => hrl.exists_real hx
  have htr : IsTrace f i (proj T₀ κ₀) (proj T κ) := .proj hT₀ hκ₀ h2.symm h1.symm
  obtain ⟨φ, hφ⟩ := hG.norms
  obtain ⟨κ₁, φ₁, hκ₁, hφ₁⟩ := hφ.of_isTrace hreal htr
  have hcd : IsGTCodes (num (e 0)) (num (e 2)) (num (e 3)) (proj T₀ κ₀) := hG.codes.of_isTrace hreal htr
  refine ⟨ρ, hκ₀, hT₀, f.isOrd_iff.1 (h3 ▸ i.isOrd_iff.2 hκ'), f.isTreeOn_iff.1 (by rw [h3, h4]; exact i.isTreeOn hS), f.mem_Rl_iff.1 (h5 ▸ i.mem_Rl_iff.2 hx₀), hρl, hρ, hst, hsu,
    ⟨κ₁, φ₁, hκ₁, hφ₁⟩, hcd, fun x hx => hφ₁.scaleOn hcd (num_mem_omega _) hx, fun x hx => cmBelow_iff.2 fun ℚ hP _ => ?_⟩
  have hxR : x ∈ Rl A := htr.sub _ hx
  obtain ⟨x₁, hx₁, hxe⟩ := hreal x hxR
  have hx₁' : x₁ ∈ proj T κ := (htr.mem_iff x x₁ hxR hxe).1 hx
  have hn : ∀ i, (num (e i) : A) ∈ (omega : A) := fun i => num_mem_omega _
  refine (hrl.toCtblLevels.isCompl hκ₀ (isTreeOn_sctT (hn _) hxR hT₀) (isTreeOn_sctT (hn _) hxR hT₀) (fun v hv hv' => ?_) (fun z hz => ?_) hP).generic
  · rw [SetModel.mem_proj_sctT (hn _) hxR, mem_gsc] at hv hv'
    obtain ⟨h6, h7⟩ := hcd x v hx hv.1
    exact h7.1 hv'.2 (h6.1 hv.2)
  · have h6 : ∀ j, (i z ∈ proj (f (sctT (num (e j)) x T₀ κ₀)) (f κ₀) ↔ SetModel.mk (num (e j)) (jn x₁ z) ∈ proj T κ) := fun j => by
      rw [f.mem_proj_sctT (hn _) hxR (i.mem_Rl_iff.2 hz), ← hxe, h2, h1, f.map_num, ← i.map_num, ← i.map_jn hx₁ hz, ← i.map_mk (num_mem_omega _) (jn_mem hx₁ hz),
        i.mem_proj_iff_of_ord hG.tree (.of_ord hG.ord)]
    rw [h6, h6]
    obtain ⟨h7, h8⟩ := hG.codes x₁ z hx₁' hz
    rw [h7, h8]
    exact em _

theorem EndEmb.map_symR {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (g : EndEmb W U) (l D G : W) : g (symR l D G) = symR (g l) (g D) (g G) := by
  have h1 : ∀ α t : W, vlN (g G ∩ colP (g α)) (g t) = g (vlN (G ∩ colP α) t) := fun α t => by rw [vlN_eq, vlN_eq, g.map_ev, g.map_selN, g.map_inter, g.map_colP]
  refine g.eq_of fun y => ?_
  rw [symR, (mem_sep), g.exists_mem]
  simp only [g.exists_mem, h1]
  constructor
  · rintro ⟨hy, α, hα, t, ht, rfl⟩
    exact ⟨_, (mem_sep).2 ⟨g.mem_Rl_iff.1 hy, α, hα, t, ht, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy, α, hα, t, ht, h2⟩ := (mem_sep).1 hy
    exact ⟨g.mem_Rl_iff.2 hy, α, hα, t, ht, by rw [← h2]⟩

/-- **A symmetric extension with a given level.** Let the reals and the levels below `l` of a model `W` be given by the submodel `A` of the model with Woodin
cardinals. If `SymCtr` holds in `W` for the reals and the trees, then it holds in the extension of `A` by some generic filter on `Col(ω, <l)`, for the reals of the
symmetric extension. -/
theorem RealLevels.exists_symCtr {A W U : Type u} [L.Structure A] [L.Structure W] [L.Structure U] [IsZFC A] [IsZF W] [IsZF U] [Countable A] [Countable U] {f : EndEmb A U} {i : EndEmb W U} {l₀ : A}
    (hrl : RealLevels f i l₀) {l : W} (hl : i l = f l₀) {e : Fin 5 → ℕ} {ψ : RF 1} {κ T κ' S x₀ γ : W} (h : SymCtr e ψ κ T κ' S x₀ (Rl W) γ) {κ₀ T₀ κ₀' S₀ y₀ γ₀ : A}
    (h1 : f κ₀ = i κ) (h2 : f T₀ = i T) (h3 : f κ₀' = i κ') (h4 : f S₀ = i S) (h5 : f y₀ = i x₀) (h6 : f γ₀ = i γ) :
    ∃ H : Generic (levyCol l₀), SymCtr e ψ (H.chkEmb κ₀) (H.chkEmb T₀) (H.chkEmb κ₀') (H.chkEmb S₀) (H.chkEmb y₀) (symR (H.chkEmb l₀) (H.chkEmb (symD l₀)) H.gen) (H.chkEmb γ₀) := by
  obtain ⟨ℍ, K, H, g, -, h7, h8⟩ := hrl.exists_symmetric hl (empty_mem_colP l₀)
  refine ⟨H, g.symCtr_iff.1 ?_⟩
  have h9 : IsImg (K.chkEmb.comp f) H (g H.gen) := fun u => by
    constructor
    · intro hu
      obtain ⟨v, hv, rfl⟩ := g.mem_map.1 hu
      obtain ⟨q, hq, rfl⟩ := H.mem_gen.1 hv
      exact ⟨q, hq, h7 q⟩
    · rintro ⟨q, hq, rfl⟩
      exact g.mem_map.2 ⟨H.chkEmb q, H.mem_gen.2 ⟨q, hq, rfl⟩, (h7 q).symm⟩
  have h10 : g (symR (H.chkEmb l₀) (H.chkEmb (symD l₀)) H.gen) = K.chkEmb (i (Rl W)) := by
    have h11 : g (symR (H.chkEmb l₀) (H.chkEmb (symD l₀)) H.gen) = symR (K.chkEmb.comp f l₀) (K.chkEmb.comp f (symD l₀)) (g H.gen) := by
      rw [g.map_symR, h7, h7]; rfl
    rw [h11]
    refine ext fun y => (h9.mem_symR hrl.isLim.1).trans ((h8 y).symm.trans ?_)
    rw [K.chkEmb.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨i z, i.mem_iff.2 hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := i.mem_map.1 hw
      exact ⟨z, hz, rfl⟩
  rw [h10, h7, h7, h7, h7, h7, h7, h1, h2, h3, h4, h5, h6, K.chkEmb.symCtr_iff, i.symCtr_iff]
  exact h

/-- **There is no level with the properties of a counterexample**, by the hull theorem. Here `W` is a countable transitive submodel, with all ordinals, of a model
`V` of ZFC with unboundedly many inaccessible cardinals, and `T` is a good tree in `W` such that the complement of its projection is not Suslin. -/
theorem not_symCtr {W V : Type u} [L.Structure W] [L.Structure V] [IsZF W] [Countable W] [IsZFC V] (j : EndEmb W V)
    (hO : ∀ α : V, IsOrd α → ∃ β, j β = α) (hin : ∀ α : V, IsOrd α → ∃ μ : V, IsInacc μ ∧ α ∈ μ) (hAD : AD W) (hDC : DC W) {e : Fin 5 → ℕ} {ψ : RF 1} {κ T Ξ κ' S x₀ γ : W} (hG : IsGT e κ T Ξ)
    (hns : ¬ IsSuslin (Rl W \ proj T κ)) (hκ' : IsOrd κ') (hS : IsTreeOn S κ') (hx₀ : x₀ ∈ Rl W) : ¬ SymCtr e ψ κ T κ' S x₀ (Rl W) γ := fun h => by
  obtain ⟨l, hl⟩ := exists_omega1 (V := W)
  obtain ⟨ν, Y, hν, hY, c1, c2, c3, c4, c5⟩ := exists_code_trees hG.ord hG.tree hκ' hS hx₀
  obtain ⟨M⟩ := hAD.exists_woodinModel hν hY hl
  have := M.zfc
  have hω : omega ∈ l := (hl.2 _).2 ⟨isOrd_omega, .refl _⟩
  have hlO : IsOrd l := (hAD.isReg_omega1 hl).1.1
  -- the inaccessible cardinal
  obtain ⟨μ, hμ, h1⟩ := exists_isInacc_mem_Vs hin (j (opair M.ℙ.P (opair (opair κ T) (opair (opair κ' S) (opair x₀ (opair l γ))))))
  obtain ⟨μ, rfl⟩ := hO μ hμ.1.1.1
  have hμl : IsLim μ := j.isLim_iff.1 hμ.1.1
  rw [j.mem_Vs_iff hμl.1] at h1
  obtain ⟨hP, h1⟩ := mem_of_opair_mem_Vs hμl h1
  obtain ⟨h2, h1⟩ := mem_of_opair_mem_Vs hμl h1
  obtain ⟨d1, d2⟩ := mem_of_opair_mem_Vs hμl h2
  obtain ⟨h2, h1⟩ := mem_of_opair_mem_Vs hμl h1
  obtain ⟨d3, d4⟩ := mem_of_opair_mem_Vs hμl h2
  obtain ⟨d5, h1⟩ := mem_of_opair_mem_Vs hμl h1
  obtain ⟨d6, d7⟩ := mem_of_opair_mem_Vs hμl h1
  obtain ⟨i, hi⟩ : ∃ i, i = InL.emb M.X := ⟨_, rfl⟩
  have hi' : ∀ a, i a = (a : M.G.Ext) := fun a => by rw [hi]; rfl
  obtain ⟨μ', hμ'⟩ : ∃ μ' : classSub (InL M.X), (μ' : M.G.Ext) = M.G.chkEmb μ := ⟨⟨_, InL.ord _ (M.G.chkEmb.isOrd_iff.2 hμl.1)⟩, rfl⟩
  have hI : IsInacc μ' := M.isInacc j hμ hP hμ'
  have hIl : IsLim μ' := hI.1.1
  have hZ : IsZFC (setSub (Vs μ')) := hI.isZFC_Vs
  have : Countable (setSub (Vs μ')) := inferInstanceAs (Countable {x // x ∈ setSub (Vs μ')})
  obtain ⟨s, hs⟩ : ∃ s, s = setEmb (isTrans_Vs hIl.1) := ⟨_, rfl⟩
  have hs' : ∀ a, s a = (a : classSub (InL M.X)) := fun a => by rw [hs]; rfl
  have hsF : s.Full := hs ▸ full_setEmb_Vs hIl
  have htr : ∀ {a : W}, InL Y a → a ∈ Vs μ → ∃ a₀ : setSub (Vs μ'), (s a₀ : M.G.Ext) = M.G.chkEmb a := fun {a} ha haμ => by
    have h2 : InL M.X (M.G.chkEmb a) := InL.trans M.Y_mem ((M.G.chkEmb.inL_iff fun α hα => M.G.exists_eq_chk_of_isOrd hα).2 ha)
    obtain ⟨a', ha'⟩ : ∃ a' : classSub (InL M.X), i a' = M.G.chkEmb a := ⟨⟨_, h2⟩, hi' _⟩
    have h3 : a' ∈ Vs μ' := by
      rw [mem_Vs hIl.1, ← i.mem_iff, i.map_rk, ha', hi', hμ', ← M.G.chkEmb.map_rk, M.G.chkEmb.mem_iff]
      exact (mem_Vs hμl.1).1 haμ
    exact ⟨⟨a', h3⟩, by rw [hs', ← hi']; exact ha'⟩
  obtain ⟨κ₀, h1⟩ := htr c1 d1
  obtain ⟨T₀, h2⟩ := htr c2 d2
  obtain ⟨κ₀', h3⟩ := htr c3 d3
  obtain ⟨S₀, h4⟩ := htr c4 d4
  obtain ⟨y₀, h5⟩ := htr c5 d5
  obtain ⟨l₀, h6⟩ := htr (InL.ord Y hlO) d6
  obtain ⟨γ₀, h7⟩ := htr (InL.ord Y h.isOrd) d7
  have hl₀ : IsOrd l₀ := by rw [← s.isOrd_iff, ← i.isOrd_iff, hi', h6, M.G.chkEmb.isOrd_iff]; exact hlO
  have hV : ∀ x, x ∈ Vs (s l₀) → ∃ y, s y = x := fun x hx => by
    rw [← hsF.map_Vs hl₀] at hx
    obtain ⟨y, -, rfl⟩ := s.mem_map.1 hx
    exact ⟨y, rfl⟩
  obtain ⟨ρ, hρ⟩ := M.exists_hullHyp s hl hDC hsF h6 hV hG hns hκ' hS hx₀ h1 h2 h3 h4 h5
  obtain ⟨H, hH'⟩ := (M.realLevels_comp s hl hsF h6 hV).exists_symCtr h6.symm h h1 h2 h3 h4 h5 h7
  -- the sequence of the Woodin cardinals
  obtain ⟨d, hd⟩ : ∃ d : classSub (InL M.X), i d = M.d := ⟨⟨_, M.d_mem⟩, hi' _⟩
  have hW : ∀ n, n ∈ (omega : classSub (InL M.X)) → app d n ∈ s l₀ ∧ IsWoodin (app d n) := fun n hn => by
    obtain ⟨m, hm, hmn⟩ := M.G.chkEmb.exists_omega (i.mem_omega_iff.2 hn)
    obtain ⟨η, hη, h8, h9, h10⟩ := M.woodin m hm
    have h11 : i (app d n) = M.G.chkEmb η := by rw [i.map_app, hd, hmn]; exact h8
    refine ⟨by rw [← i.mem_iff, h11, hi', h6, M.G.chkEmb.mem_iff]; exact hη, ?_⟩
    rw [show app d n = ⟨_, h9⟩ from i.inj (h11.trans (hi' ⟨_, h9⟩).symm)]
    exact h10.isWoodin
  have hδ : ∀ n, n ∈ (omega : classSub (InL M.X)) → app (lam omega (app d)) n = app d n := fun n hn => app_lam hn
  have hδμ : lam omega (app d) ∈ Vs μ' := by
    have h8 : (omega : classSub (InL M.X)) ∈ Vs μ' := ord_mem_Vs hIl hI.smallCard.2.1
    have h9 : s l₀ ∈ Vs μ' := by rw [hs']; exact l₀.2
    refine isTrans_mem_Vs hIl (((isFn_lam _).isFunc fun n hn => ?_ : IsFunc (lam omega (app d)) omega (s l₀)).1) (prod_mem_Vs hIl h8 h9)
    rw [hδ n hn]; exact (hW n hn).1
  refine hullStatement (classSub (InL M.X)) μ' hI e ψ ⟨_, hδμ⟩ l₀ κ₀ T₀ κ₀' S₀ y₀ ρ γ₀ (fun n hn => ?_) (fun n hn => ?_) (fun ξ => ?_) hρ H hH'
  · rw [hδ n hn]; exact (hW n hn).2.hasStrongEmb
  · rw [hδ n hn, hδ _ (succ_mem_omega hn), ← i.mem_iff, i.map_app, i.map_app, i.map_succ, hd]
    exact M.mono _ (i.mem_omega_iff.2 hn)
  · have hωO := isOrd_omega (V := classSub (InL M.X))
    constructor
    · intro hξ
      have h8 : i ξ ∈ M.G.chkEmb l := by rw [← h6, ← hi', i.mem_iff, hs']; exact hξ
      obtain ⟨β, hβ, h9⟩ := M.G.chkEmb.mem_map.1 h8
      obtain ⟨n, hn, h10⟩ := M.cofinal β hβ
      obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
      rw [← h9, ← hd, ← i.map_app, i.mem_iff] at h10
      exact ⟨n, hn', by rw [hδ n hn']; exact h10⟩
    · rintro ⟨n, hn, hξ⟩
      rw [hδ n hn] at hξ
      have h8 := (s.isOrd_iff.2 hl₀).trans hξ (hW n hn).1
      rwa [hs'] at h8

/-- **The reflection theorem**, from a good tree. Let `V` be a countable model of ZFC with unboundedly many inaccessible cardinals, `A` a set of reals, and let `L(A,
ℝ)` satisfy AD and have a good tree for its largest Suslin cardinal. Then every real formula that holds in `L(A, ℝ)` at a real for some set of reals holds there for
a set that is Suslin with its complement. -/
theorem reflectsGood_SCS {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {A : V} (hin : ∀ α : V, IsOrd α → ∃ μ : V, IsInacc μ ∧ α ∈ μ) (hA : A ⊆ Rl V)
    (hAD : AD (classSub (InL (opair A (Rl V))))) (hT : ∃ (e : Fin 5 → ℕ) (κ T : classSub (InL (opair A (Rl V)))), IsGT e κ T (trS T κ) ∧ Last κ T) :
    ReflectsGood (SCS (V := classSub (InL (opair A (Rl V))))) := by
  by_contra h
  obtain ⟨e, κ, T, hG, hL⟩ := hT
  have : Countable (classSub (InL (opair A (Rl V)))) := inferInstanceAs (Countable {x // x ∈ classSub (InL (opair A (Rl V)))})
  have hO : ∀ α : V, IsOrd α → ∃ β, InL.emb (opair A (Rl V)) β = α := fun α hα => InL.exists_ord _ hα
  have hAW : InL.set A ⊆ Rl (classSub (InL (opair A (Rl V)))) := (InL.emb (opair A (Rl V))).subset_iff.1
    (show A ⊆ ((Rl (classSub (InL (opair A (Rl V)))) : classSub (InL (opair A (Rl V)))) : V) by rw [InL.coe_Rl]; exact hA)
  obtain ⟨ψ, x₀, γ, hx₀, h1⟩ := exists_symCtr (InL.emb _) hO hin hAD (InL.dc hA) hAW (InL.forall_set A) hG hL h
  exact not_symCtr (InL.emb _) hO hin hAD (InL.dc hA) hG hL.2 (isOrd_ulO _) (isTreeOn_ulT hG.tree) hx₀ h1

end SetModel
