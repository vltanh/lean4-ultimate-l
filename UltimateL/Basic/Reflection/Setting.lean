module

public import UltimateL.Basic.Reflection.HullStatement
public import UltimateL.Basic.Reflection.PointedCodes
public import UltimateL.Basic.Reflection.StationaryMissedSets
public import UltimateL.Basic.Reflection.SymmetricExtension
public import UltimateL.Basic.Reflection.UltrapowerTreeAbsoluteness
public import UltimateL.Basic.Reflection.WoodinModelTrees
public import UltimateL.Basic.Suslin.Captured
public import UltimateL.Basic.Suslin.SuslinDescent

/-!
# The setting of the reflection theorem

Let `W = L(A, ℝ)` be a transitive submodel of a countable model `V` of ZFC with unboundedly many inaccessible cardinals. Let `W` satisfy AD, and let `T` be a good
tree on `ω × κ` in `W` for the largest Suslin cardinal. The reflection theorem says that a real formula that holds for some set of reals of `W` holds for some set
that is Suslin with its complement (`ReflectsGood SCS`). This file shows what a counterexample gives.

## Main results

* `EndEmb.ctr`: the properties `Ctr` of a counterexample hold in every sufficiently large transitive submodel of `W` with the same reals.
* `exists_symCtr`: there is a level of the hierarchy over `T`, its cone ultrapower, a real `x₀` and the reals that satisfies `SymCtr` in `W`.

## References

* J. R. Steel, *The derived model theorem*, Sections 6 and 7. -/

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

end SetModel
