module

public import UltimateL.Basic.Reflection.CompareTrees
public import UltimateL.Basic.Reflection.HullLevel
public import UltimateL.Basic.Reflection.LevelReduction
public import UltimateL.Basic.Reflection.PointedCodes
public import UltimateL.Basic.Reflection.WoodinModelTrees

/-!
# The hull theorem

Let `N` be a countable model of ZFC and `μ` an inaccessible cardinal of `N` with an increasing sequence of Woodin cardinals below it. If a counterexample to reflection holds in a level of the
hierarchy over a good tree `T`, its cone ultrapower and the reals of a symmetric extension of `V_μ`, and if the countable sets that are missed by `T` are stationary, then two elementary submodels
`X ⊆ Y` of `V_μ` with collapses `cX` and `cY` give a contradiction. The level is a transitive model `Q` over the images of the trees under `cX`, with the reals of the collapse of `Y`.

* `HullPair.exists_eq_of_ctr` and `HullPair.exists_emb_of_ctr`: the sets of reals of `Q` belong to the collapse of `Y`, because they are computed there from the image of the cone ultrapower under
  `cY`, and then `Q` is a transitive submodel of the collapse of `Y`.
* `HullPair.exists_section`: for `x ∈ X`, the sections of the projection of `T` in the collapse of `X` and in `Q` have the same image in the collapse of `Y`.
* `HullPair.exists_scaleOn`: some section of the projection of `T` in the collapse of `Y` codes a scale on the complement of the projection in `Q`, so it does not belong to `Q`
  (`HullPair.ne_of_scaleOn`). `HullPair.levelAD_section`: the least level over this section that satisfies ZF satisfies AD.
* `HullPair.exists_real_section`: a real formula that holds in the collapse of `Y` for a set that is reducible to a section holds in `Q` for such a set.
* `hullCore` and `hullStatement`: the hull theorem.

## References

* J. R. Steel, *The derived model theorem*, Sections 6 and 7.
* D. A. Martin and J. R. Steel, *The tree of a Moschovakis scale is homogeneous*, for the trees and scales on the reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v w

/-! ### Embeddings between submodels -/

/-- If the elements of `W` belong to `M`, as elements of the common outer model `U`, then `W` is a transitive submodel of `M`. -/
theorem EndEmb.exists_lift {W : Type u} {M : Type v} {U : Type w} [L.Structure W] [L.Structure M] [L.Structure U] (e : EndEmb W U) (f : EndEmb M U) (h : ∀ x, ∃ y, f y = e x) :
    ∃ g : EndEmb W M, ∀ x, f (g x) = e x := by
  choose g hg using h
  refine ⟨⟨g, fun x y => ?_, fun x y hxy => ?_, fun x u hu => ?_⟩, hg⟩
  · rw [← f.mem_iff, hg, hg, e.mem_iff]
  · exact e.inj (by rw [← hg, hxy, hg])
  · obtain ⟨w, hw⟩ := e.exists_eq' x (f u) (by rw [← f.mem_iff, hg] at hu; exact hu)
    exact ⟨w, f.inj (hw.trans (hg w).symm)⟩

/-- The axiom of choice implies dependent choice. -/
theorem dc_of_isZFC (V : Type u) [L.Structure V] [IsZFC V] : DC V := fun S R x₀ hx₀ h => by
  obtain ⟨g, hg⟩ := exists_choice S
  let F : V → V := fun x => app g (sep S fun y => opair x y ∈ R)
  have hF : ∀ x, x ∈ S → F x ∈ S ∧ opair x (F x) ∈ R := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact (mem_sep).1 (hg (sep S fun y => opair x y ∈ R) (fun z hz => ((mem_sep).1 hz).1) fun h0 => notMem_empty y (h0 ▸ (mem_sep).2 ⟨hy, hxy⟩))
  let f : V → V := natRec x₀ fun _ x => F x
  have h0 : f ∅ = x₀ := natRec_empty (by prove_def)
  have hs : ∀ n, n ∈ (omega : V) → f (succ n) = F (f n) := fun n hn => natRec_succ (by prove_def) hn
  have hfS : ∀ n, n ∈ (omega : V) → f n ∈ S := fun n hn => omega_induction (P := fun n => f n ∈ S) (.mem (.natRec (by prove_def) (by prove_def) (by prove_def)) (by prove_def)) (by rw [h0]; exact hx₀) (fun k hk ih => by rw [hs k hk]; exact (hF _ ih).1) hn
  refine ⟨lam omega f, (isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact hfS n hn, by rw [app_lam empty_mem_omega, h0], fun n hn => ?_⟩
  rw [app_lam hn, app_lam (succ_mem_omega hn), hs n hn]
  exact (hF _ (hfS n hn)).2

/-! ### Scales and Suslin sets -/

section Scale

variable {V : Type u} [L.Structure V] [IsZF V] {C E : V}

/-- A set of reals on which a set of reals codes a scale is Suslin. -/
theorem ScaleOn.isSuslin (hc : CCRl V) (h : ScaleOn C E) : IsSuslin E := by
  obtain ⟨ψ, hψ, h2⟩ := exists_fn_of_unique (R := fun m g => (∃ α, IsNm E g α) ∧ ∀ x y, x ∈ E → y ∈ E → (ScLe C m x y ↔ app g x ⊆ app g y)) (omega : V)
    (fun m hm => by
      obtain ⟨g, α, hg, h1⟩ := exists_norm (R := ScLe C m) (h.total m · · hm) (h.trans m · · · hm) (h.least m · hm)
      exact ⟨g, ⟨α, hg⟩, h1⟩)
    fun m _ g g' ⟨⟨α, hg⟩, h1⟩ ⟨⟨α', hg'⟩, h1'⟩ => (hg.unique hg' fun x y hx hy => by rw [← h1 x y hx hy, h1' x y hx hy]).1
  have h3 : ∀ {m x}, m ∈ (omega : V) → x ∈ E → IsOrd (app (app ψ m) x) := fun hm hx => by
    obtain ⟨⟨α, hg⟩, -⟩ := h2 _ hm
    exact hg.isOrd_app hx
  refine IsSemiscale.isSuslin hc (ψ := ψ) ⟨h.sub, fun m hm => ?_, fun m x hm hx => h3 hm hx, fun s x hs hx hc hv => (h.lim s x hs hx hc fun m hm => ?_).1⟩
  · obtain ⟨⟨α, hg⟩, -⟩ := h2 m hm
    exact hg.2.1.isFn
  · obtain ⟨N, hN, h4⟩ := hv m hm
    exact ⟨N, hN, fun i j hi hj hNi hNj => ((h2 m hm).2 _ _ (hs.app_mem hi) (hs.app_mem hj)).2 (by rw [h4 i hi hNi, h4 j hj hNj]; exact Subset.refl _)⟩

end Scale

/-! ### The two collapses -/

namespace HullPair

variable {A N : Type u} [L.Structure A] [L.Structure N] [IsZF A] [IsZF N] {i : EndEmb A N} {δ l : A} (P : HullPair i δ l)

include P in
theorem countable [Countable N] : Countable P.X ∧ Countable P.Y :=
  ⟨(i.inj.comp Subtype.val_injective).countable, (i.inj.comp Subtype.val_injective).countable⟩

/-- The map from the collapse of `X` to the collapse of `Y` sends the image of a tree into the image of the same tree. -/
theorem exists_map (α : P.X) : ∃ F : N, IsFunc F (P.cX α) (P.cY (P.j α)) ∧ ∀ S : P.X, IsTreeOn S α → ∀ s t, opair s t ∈ P.cX S → opair s (cmp F t) ∈ P.cY (P.j S) := by
  let ι : N := repl (P.x ∩ i (α : A)) fun ξ => opair (col P.x ξ) (col P.y ξ)
  have hι : ∀ ξ : P.X, ξ ∈ α → app ι (P.cX ξ) = P.cY (P.j ξ) := fun ξ hξ => by
    refine app_eq_of ((mem_repl).2 ⟨i (ξ : A), mem_inter.2 ⟨P.mem_x.2 ξ.2, i.mem_iff.2 (Sub.coe_mem.2 hξ)⟩, rfl⟩) fun c hc => ?_
    obtain ⟨u, hu, h1⟩ := (mem_repl).1 hc
    obtain ⟨h2, h3⟩ := mem_inter.1 hu
    obtain ⟨a, rfl⟩ := P.of_mem_x u h2
    obtain ⟨h4, rfl⟩ := opair_inj.1 h1
    have h5 : ξ = ⟨a, P.mem_x.1 h2⟩ := P.cX.inj h4
    subst h5; rfl
  have hF : IsFunc (lam (P.cX α) fun ξ => app ι ξ) (P.cX α) (P.cY (P.j α)) := (isFn_lam _).isFunc fun ξ hξ => by
    rw [app_lam hξ]
    obtain ⟨ξ, hξ', rfl⟩ := P.cX.mem_map.1 hξ
    rw [hι ξ hξ', P.cY.mem_iff]
    exact (UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) P.j ![ξ, α]).2 hξ'
  refine ⟨_, hF, fun S hS s t hst => ?_⟩
  obtain ⟨p, hp, h1⟩ := P.cX.mem_map.1 hst
  obtain ⟨s, t, rfl, rfl, rfl⟩ := P.cX.opair_eq h1.symm
  obtain ⟨m, hm, hs, ht⟩ := hS.exists_of_mem hp
  have hj : ∀ {f k : P.X}, P.j (app f k) = app (P.j f) (P.j k) := fun {f k} => UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) P.j ![f, k]
  have hfs : IsFunc (P.cY (P.j s)) (P.cX m) omega := by
    rw [← P.cY_j_nat hm, ← P.cY.map_omega, P.cY.isFunc_iff]
    exact (UP.map_iff (P := fun _ c => IsFunc (c 0) (c 1) omega) (by prove_up) P.j ![s, m]).2 hs
  have hft : IsFunc (P.cY (P.j t)) (P.cX m) (P.cY (P.j α)) := by
    rw [← P.cY_j_nat hm, P.cY.isFunc_iff]
    exact (UP.map_iff (P := fun _ c => IsFunc (c 0) (c 1) (c 2)) (by prove_up) P.j ![t, m, α]).2 ht
  have hk : ∀ k, k ∈ P.cX m → ∃ k' : P.X, k' ∈ m ∧ k = P.cX k' ∧ P.cX k' = P.cY (P.j k') := fun k hk => by
    obtain ⟨k, hk', rfl⟩ := P.cX.mem_map.1 hk
    exact ⟨k, hk', rfl, (P.cY_j_nat (mem_omega_subset hm k hk')).symm⟩
  have hs' : IsFunc (P.cX s) (P.cX m) omega := by rw [← P.cX.map_omega]; exact P.cX.isFunc_iff.2 hs
  have ht' : IsFunc (P.cX t) (P.cX m) (P.cX α) := P.cX.isFunc_iff.2 ht
  have e1 : P.cX s = P.cY (P.j s) := hs'.ext hfs fun k hkn => by
    obtain ⟨k', hk', rfl, h5⟩ := hk k hkn
    rw [← P.cX.map_app, ← P.cY_j_nat (hs.app_mem hk'), h5, ← P.cY.map_app, hj]
  have e2 : cmp (lam (P.cX α) fun ξ => app ι ξ) (P.cX t) = P.cY (P.j t) := (isFunc_cmp_of ht' hF).ext hft fun k hkn => by
    rw [app_cmp_of_isFunc ht' hkn, app_lam (ht'.app_mem hkn)]
    obtain ⟨k', hk', rfl, h5⟩ := hk k hkn
    rw [← P.cX.map_app, hι _ (ht.app_mem hk'), h5, ← P.cY.map_app, hj]
  rw [e1, e2, ← P.cY.map_opair, P.cY.mem_iff]
  exact (UP.map_iff (P := fun _ c => opair (c 0) (c 1) ∈ c 2) (by prove_up) P.j ![s, t, S]).2 hp

/-! ### The inner model is contained in the collapse of `Y` -/

section Inner

variable {Q : Type u} [L.Structure Q] [IsZF Q] (q : EndEmb Q N) (hqR : ∀ y, y ∈ Rl N → ((∃ r, y = q r) ↔ ∃ r : P.Y, y = P.cY r))
  (hqO : ∀ α : Q, IsOrd α → ∃ β : P.Y, P.cY β = q α)

include hqR in
theorem map_Rl_eq : q (Rl Q) = P.cY (Rl P.Y) := SetModel.ext fun y => by
  rw [q.mem_map, P.cY.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨r', h⟩ := (hqR (q r) (q.mem_Rl_iff.2 hr)).1 ⟨r, rfl⟩
    exact ⟨r', P.cY.mem_Rl_iff.1 (h ▸ q.mem_Rl_iff.2 hr), h⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨r', h⟩ := (hqR (P.cY r) (P.cY.mem_Rl_iff.2 hr)).2 ⟨r, rfl⟩
    exact ⟨r', q.mem_Rl_iff.1 (h ▸ P.cY.mem_Rl_iff.2 hr), h⟩

include hqR hqO in
/-- **Every set of reals of the model of `Ctr` belongs to the collapse of `Y`**: it is computed there from the image of the cone ultrapower of the tree. -/
theorem exists_eq_of_ctr [Countable N] {e : Fin 5 → ℕ} {ψ : RF 1} {κ₁ T₁ κ₁' S₁ x₁ : Q} (hc : Ctr e ψ κ₁ T₁ κ₁' S₁ x₁) {κ' S : P.X} (hκ' : IsOrd κ') (hS : IsTreeOn S κ')
    (h1 : q κ₁' = P.cX κ') (h2 : q S₁ = P.cX S) {E : Q} (hE : E ⊆ Rl Q) : ∃ E' : P.Y, P.cY E' = q E := by
  obtain ⟨Ξ, hG, hcap⟩ := hc.gt
  obtain ⟨F, hF, hFT⟩ := P.exists_map κ'
  rw [hc.ulO] at h1
  rw [hc.ulT] at h2
  have hn := q.not_clash_ulT hG hc.ad hc.dc
  rw [h1, h2, ← P.cX.map_num, P.cX.clash_iff (num_mem_omega _) (.of_ord hκ') (.of_ord hκ')] at hn
  have hn' : ¬ Clash (num (e 4)) (P.j S) (P.j κ') (P.j S) (P.j κ') := fun h =>
    hn ((UP.map_iff (P := fun _ c => Clash (num (e 4)) (c 0) (c 1) (c 0) (c 1)) (by prove_up) P.j ![S, κ']).1 h)
  exact exists_eq_of_captured q P.cY (P.map_Rl_eq q hqR) hqO hc.ad hc.dc hG (P.isTreeOn_j hS) (P.isOrd_j hκ') hn' (h1 ▸ hF) (h2 ▸ hFT S hS) hE (hcap E hE)

include hqR hqO in
/-- The model of `Ctr` is a transitive submodel of the collapse of `Y`, with the same reals. -/
theorem exists_emb_of_ctr [Countable N] {e : Fin 5 → ℕ} {ψ : RF 1} {κ₁ T₁ κ₁' S₁ x₁ : Q} (hc : Ctr e ψ κ₁ T₁ κ₁' S₁ x₁) {κ' S : P.X} (hκ' : IsOrd κ') (hS : IsTreeOn S κ')
    (h1 : q κ₁' = P.cX κ') (h2 : q S₁ = P.cX S) : ∃ d : EndEmb Q P.Y, (∀ x, P.cY (d x) = q x) ∧ d (Rl Q) = Rl P.Y := by
  have hR := P.map_Rl_eq q hqR
  obtain ⟨A₁, hA₁, hL⟩ := hc.gen
  obtain ⟨A', hA'⟩ := P.exists_eq_of_ctr q hqR hqO hc hκ' hS h1 h2 hA₁
  obtain ⟨d, hd⟩ := q.exists_lift P.cY fun x => by
    obtain ⟨α, hα, hx⟩ := hL x
    obtain ⟨β, hβ⟩ := hqO α hα
    refine (P.cY.exists_eq' (Lv (opair A' (Rl P.Y)) β) (q x) ?_).imp fun _ h => h.symm
    rw [P.cY.map_Lv, P.cY.map_opair, hA', hβ, ← hR, ← q.map_opair, ← q.map_Lv]
    exact q.mem_iff.2 hx
  exact ⟨d, hd, P.cY.inj (by rw [hd, hR])⟩

end Inner

/-! ### The sections of the projection -/

section Sections

variable {A N : Type u} [L.Structure A] [L.Structure N] [IsZFC A] [IsZFC N] [Countable N] {i : EndEmb A N} {δ l : A} (P : HullPair i δ l) {e : Fin 5 → ℕ} {κ T κ' S x₀ ρ : P.X}

/-- The section trees of the two codes complement each other for the towers at the ordinals of the sequence. -/
theorem isCompl_sctT (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) (hX : HullHyp e P.lX κ T κ' S x₀ ρ) {x : P.X} (hx : x ∈ proj T κ) (n : P.X) (hn : n ∈ (omega : P.X)) :
    IsCompl (towerQ (app P.δX n) (P.limX hn)) (gsc (num (e 2)) (proj T κ) x) (sctT (num (e 2)) x T κ) (sctT (num (e 3)) x T κ) κ := by
  have := P.countable.1
  have hxR := (mem_proj.1 hx).1
  have hxR : x ∈ Rl P.X := mem_Rl.2 hxR
  refine ⟨hX.ord, isTreeOn_sctT (num_mem_omega _) hxR hX.tree, isTreeOn_sctT (num_mem_omega _) hxR hX.tree, proj_sctT (num_mem_omega _) hxR, ?_,
    cmBelow_iff.1 (hX.compl x hx) _ (P.towerQ_mem hinc hn).1 (P.towerQ_mem hinc hn).2⟩
  rw [proj_sctT (num_mem_omega _) hxR]
  refine SetModel.ext fun z => ?_
  rw [mem_sdiff, mem_gsc, mem_gsc]
  refine and_congr_right fun hz => ?_
  have h := hX.codes x z hx hz
  rw [h.2, ← h.1]
  exact ⟨fun h h' => h h'.2, fun h h' => h ⟨hz, h'⟩⟩

variable {Q : Type u} [L.Structure Q] [IsZF Q] {q : EndEmb Q N} (hqR : ∀ y, y ∈ Rl N → ((∃ r, y = q r) ↔ ∃ r : P.Y, y = P.cY r)) {κ₁ T₁ : Q} (hκ : q κ₁ = P.cX κ)
  (hT : q T₁ = P.cX T) (hκ₁ : IsOrd κ₁) (hT₁ : IsTreeOn T₁ κ₁) {d : EndEmb Q P.Y} (hd : ∀ x, P.cY (d x) = q x) (hdR : d (Rl Q) = Rl P.Y)

include hqR hκ hT hκ₁ hT₁ hd hdR in
/-- **The sections of the projection are the same in the two models.** For each real `x ∈ X` in the projection of `T`, the image of the section at `x` in the collapse of `Y` is the image of a section
of the projection in `Q`. -/
theorem exists_section (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) (hX : HullHyp e P.lX κ T κ' S x₀ ρ) {x : P.X} (hx : x ∈ proj T κ) :
    ∃ r, r ∈ proj T₁ κ₁ ∧ d r = P.j x ∧ d (gsc (num (e 2)) (proj T₁ κ₁) r) = P.j (gsc (num (e 2)) (proj T κ) x) := by
  have hxR : x ∈ Rl P.X := mem_Rl.2 (mem_proj.1 hx).1
  have h1 := P.cY_j_real hxR
  obtain ⟨r, hr⟩ := (hqR (P.cX x) (P.cX.mem_Rl_iff.2 hxR)).2 ⟨P.j x, h1.symm⟩
  have hrU : r ∈ proj T₁ κ₁ := by
    rw [← q.mem_proj_iff_of_ord hT₁ (.of_ord hκ₁), ← hr, hκ, hT, P.cX.mem_proj_iff_of_ord hX.tree (.of_ord hX.ord)]; exact hx
  have hrR : r ∈ Rl Q := mem_Rl.2 (mem_proj.1 hrU).1
  refine ⟨r, hrU, P.cY.inj (by rw [hd, h1, hr]), ?_⟩
  have h2 : P.j (gsc (num (e 2)) (proj T κ) x) ⊆ Rl P.Y :=
    (UP.map_iff (P := fun _ c => c 0 ⊆ Rl _) (by prove_up) P.j ![gsc (num (e 2)) (proj T κ) x]).2 fun _ h => (mem_gsc.1 h).1
  have h3 : ∀ z, z ∈ Rl Q → (d z ∈ P.j (gsc (num (e 2)) (proj T κ) x) ↔ z ∈ gsc (num (e 2)) (proj T₁ κ₁) r) := fun z hz => by
    rw [P.mem_j_iff (P.isCompl_sctT hinc hX hx) (d.mem_Rl_iff.2 hz), P.cX.mem_proj_sctT (num_mem_omega _) hxR (P.cY.mem_Rl_iff.2 (d.mem_Rl_iff.2 hz)), hd, hr, P.cX.map_num, ← hκ, ← hT,
      ← q.map_num, ← q.map_jn hrR hz, ← q.map_mk (num_mem_omega _) (jn_mem hrR hz), q.mem_proj_iff_of_ord hT₁ (.of_ord hκ₁), mem_gsc, and_iff_right hz]
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨z, hz', rfl⟩ := d.mem_map.1 hz
    exact (h3 z (mem_gsc.1 hz').1).2 hz'
  · obtain ⟨z, hz', rfl⟩ := d.mem_map.1 (hdR ▸ h2 z hz)
    exact d.mem_iff.2 ((h3 z hz').1 hz)

omit [Countable N] in
include hκ hT hκ₁ hT₁ hd in
/-- The projection of the tree in `Q` is contained in its projection in the collapse of `Y`. -/
theorem map_proj_subset (hX : HullHyp e P.lX κ T κ' S x₀ ρ) : d (proj T₁ κ₁) ⊆ proj (P.j T) (P.j κ) := fun z hz => by
  obtain ⟨z, hz', rfl⟩ := d.mem_map.1 hz
  rw [← P.cY.mem_proj_iff_of_ord (P.isTreeOn_j hX.tree) (.of_ord (P.isOrd_j hX.ord)), hd]
  refine P.proj_subset hX.tree _ ?_
  rw [← hκ, ← hT]
  exact (q.mem_proj_iff_of_ord hT₁ (.of_ord hκ₁)).2 hz'

omit [Countable N] in
include hκ hT hd hdR in
/-- The tree has a section in the collapse of `Y` that codes a scale on the complement of the projection of the tree in `Q`. -/
theorem exists_scaleOn (hX : HullHyp e P.lX κ T κ' S x₀ ρ) (htr : P.tr (Vs (succ (ρ : A))) ∈ missP (T : A) κ ρ) {Ξ : Q} (hG : IsGT e κ₁ T₁ Ξ) :
    ∃ x, x ∈ proj (P.j T) (P.j κ) ∧ ScaleOn (gsc (num (e 2)) (proj (P.j T) (P.j κ)) x) (Rl P.Y \ d (proj T₁ κ₁)) := by
  have hY : HullHyp e (P.j P.lX) (P.j κ) (P.j T) (P.j κ') (P.j S) (P.j x₀) (P.j ρ) := (UP.map_iff (UP.hullHyp e) P.j ![P.lX, κ, T, κ', S, x₀, ρ]).2 hX
  have hsub := P.map_proj_subset hκ hT hG.ord hG.tree hd hX
  have h0 := empty_mem_omega (V := P.Y)
  obtain ⟨κ₂, φ, hκ₂, hφ⟩ := hY.norms
  obtain ⟨φ₁, hφ₁⟩ := hG.norms
  obtain ⟨z₀, hz₀, hz₁, hz₂⟩ := P.exists_mem_proj hX.tree hX.ord hX.lim hX.mem htr
  have hz₃ : z₀ ∈ proj (P.j T) (P.j κ) \ d (proj T₁ κ₁) := by
    refine mem_sdiff.2 ⟨(P.cY.mem_proj_iff_of_ord (P.isTreeOn_j hX.tree) (.of_ord (P.isOrd_j hX.ord))).1 hz₁, fun h => hz₂ ?_⟩
    obtain ⟨z, hz, rfl⟩ := d.mem_map.1 h
    rw [hd, ← hκ, ← hT]
    exact (q.mem_proj_iff_of_ord hG.tree (.of_ord hG.ord)).2 hz
  obtain ⟨x, hx, hmin⟩ := exists_min_app (e := app φ ∅) hz₃
  obtain ⟨hxU, hxd⟩ := mem_sdiff.1 hx
  have hU : ∀ {z}, z ∈ proj (P.j T) (P.j κ) → z ∈ Rl P.Y := fun h => mem_Rl.2 (mem_proj.1 h).1
  have hord : ∀ {z}, z ∈ proj (P.j T) (P.j κ) → IsOrd (app (app φ ∅) z) := fun {z} h => hκ₂.mem ((hφ.onto _).2 ⟨z, h, rfl⟩)
  refine ⟨x, hxU, ?_⟩
  have h1 : Rl P.Y \ d (proj T₁ κ₁) = sep (Rl P.Y) fun z => LeN (num (e 0)) (proj (P.j T) (P.j κ)) ∅ x z := SetModel.ext fun z => by
    rw [mem_sdiff, mem_sep]
    refine and_congr_right fun hz => ?_
    rw [hφ.le ∅ x z h0 (hU hxU) hz, and_iff_right hxU]
    constructor
    · intro h
      by_cases hzU : z ∈ proj (P.j T) (P.j κ)
      · exact .inr (((hord hzU).mem_or_subset (hord hxU)).resolve_left (hmin z (mem_sdiff.2 ⟨hzU, h⟩)))
      · exact .inl hzU
    · intro h hzd
      have hzU := hsub z hzd
      obtain ⟨z, hz', rfl⟩ := d.mem_map.1 hzd
      obtain ⟨x, hx', rfl⟩ := d.mem_map.1 (hdR.symm ▸ hU hxU : x ∈ d (Rl Q))
      have hzR : z ∈ Rl Q := d.mem_Rl_iff.1 hz
      have h2 : LeN (num (e 1)) (proj T₁ κ₁) ∅ z x := (hφ₁.lt ∅ z x empty_mem_omega hzR hx').2 ⟨hz', .inl fun h => hxd (d.mem_iff.2 h)⟩
      have h3 := hsub _ (d.mem_iff.2 h2)
      rw [d.map_mk (num_mem_omega _) (mk_mem empty_mem_omega (jn_mem hzR hx')), d.map_mk empty_mem_omega (jn_mem hzR hx'), d.map_jn hzR hx', d.map_num, d.map_empty] at h3
      have h4 := ((hφ.lt ∅ _ _ h0 hz (hU hxU)).1 h3).2.resolve_left (not_not_intro hxU)
      exact mem_irrefl _ (h.resolve_left (not_not_intro hzU) _ h4)
  rw [h1]
  exact hY.scale x hxU

omit [IsZFC A] [IsZFC N] [Countable N] in
/-- A set of reals that codes a scale on a set without a Suslin representation in `Q` does not belong to `Q`. -/
theorem ne_of_scaleOn {A : Type u} [L.Structure A] [IsZF A] {d : EndEmb Q A} (hdR : d (Rl Q) = Rl A) (h : AD Q) {E : Q} (hs : ¬ IsSuslin E) {C : A} (hC : ScaleOn C (d E))
    (C' : Q) : d C' ≠ C := by
  rintro rfl
  have h1 : ∀ {B : Q}, d B ⊆ Rl A → IsTrace d (EndEmb.id A) B (d B) := fun {B} hB => ⟨d.subset_iff.1 (hdR ▸ hB), hB, fun x z _ hz => by
    have hz : z = d x := hz
    rw [hz, d.mem_iff]⟩
  exact hs ((ScaleOn.of_isTrace (fun x hx => ⟨d x, d.mem_Rl_iff.2 hx, rfl⟩) (h1 hC.sub_code) (h1 hC.sub) hC).isSuslin h.ccRl)

include hqR hκ hT hκ₁ hT₁ hd hdR in
/-- If the least levels over the sections of the tree in `Q` satisfy AD, then the least levels over the sections of the tree in the collapse of `Y` satisfy AD. -/
theorem levelAD_section (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) (hX : HullHyp e P.lX κ T κ' S x₀ ρ)
    (hlev : ∀ x, x ∈ proj T₁ κ₁ → LevelAD (gsc (num (e 2)) (proj T₁ κ₁) x)) {x : P.Y} (hx : x ∈ proj (P.j T) (P.j κ)) : LevelAD (gsc (num (e 2)) (proj (P.j T) (P.j κ)) x) := by
  refine (UP.map_iff (P := fun _ c => ∀ x, x ∈ proj (c 0) (c 1) → LevelAD (gsc (num (e 2)) (proj (c 0) (c 1)) x)) (by prove_up) P.j ![T, κ]).2 (fun x hx => ?_) x hx
  obtain ⟨r, hr, -, h⟩ := P.exists_section hqR hκ hT hκ₁ hT₁ hd hdR hinc hX hx
  have h1 := d.levelAD (fun y hy => (d.exists_eq' (Rl Q) y (hdR.symm ▸ hy)).imp fun _ h => h.symm) (hlev r hr)
  rw [h] at h1
  exact (UP.map_iff (P := fun _ c => LevelAD (c 0)) (by prove_up) P.j ![gsc (num (e 2)) (proj T κ) x]).1 h1

include hqR hκ hT hκ₁ hT₁ hd hdR in
/-- If the formula `ψ` holds in the collapse of `Y` for a set that is reducible to a section of the tree, then it holds in `Q` for such a set. -/
theorem exists_real_section (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) (hX : HullHyp e P.lX κ T κ' S x₀ ρ) (ψ : RF 1) {x₁ : Q} (hx₁ : d x₁ = P.j x₀) {x r : P.Y}
    (hx : x ∈ proj (P.j T) (P.j κ)) (hr : r ∈ Rl P.Y) (hc : IsCts (lam (Rl P.Y) (cf (odd r)))) (hψ : ψ.Real (rd (gsc (num (e 2)) (proj (P.j T) (P.j κ)) x) r) ![P.j x₀]) :
    ∃ x, x ∈ proj T₁ κ₁ ∧ ∃ r, r ∈ Rl Q ∧ IsCts (lam (Rl Q) (cf (odd r))) ∧ ψ.Real (rd (gsc (num (e 2)) (proj T₁ κ₁) x) r) ![x₁] := by
  have hv : ∀ {W : Type u} (y : W), (fun _ : Fin 1 => y) = ![y] := fun y => by ext i; fin_cases i; rfl
  have hup : UP.{u} fun _ (c : Fin 4 → _) => c 2 ∈ Rl _ ∧ IsCts (lam (Rl _) (cf (odd (c 2)))) ∧ ψ.Real (rd (c 1) (c 2)) fun _ => c 3 :=
    .and (by prove_up) (.and (by unfold IsCts; prove_up) (UP.real ψ (by prove_up) fun _ => .var 3))
  have hup' : UP.{u} fun _ (c : Fin 3 → _) => ∃ x, x ∈ proj (c 0) (c 1) ∧ ∃ r, r ∈ Rl _ ∧ IsCts (lam (Rl _) (cf (odd r))) ∧ ψ.Real (rd (gsc (num (e 2)) (proj (c 0) (c 1)) x) r) fun _ => c 2 :=
    .ex (.and (by prove_up) (.ex (.and (by prove_up) (.and (by unfold IsCts; prove_up) (UP.real ψ (by prove_up) fun _ => .var 2)))))
  obtain ⟨x, hx, r, hr, hc, hψ⟩ := (UP.map_iff hup' P.j ![T, κ, x₀]).1 ⟨x, hx, r, hr, hc, by rw [hv]; exact hψ⟩
  obtain ⟨hr, hc, hψ⟩ := (UP.map_iff hup P.j ![x, gsc (num (e 2)) (proj T κ) x, r, x₀]).2 ⟨hr, hc, hψ⟩
  obtain ⟨x', hx', -, h⟩ := P.exists_section hqR hκ hT hκ₁ hT₁ hd hdR hinc hX hx
  obtain ⟨r', hr', hrr⟩ := d.mem_map.1 (hdR.symm ▸ hr)
  have hrr : P.j r = d r' := hrr
  refine ⟨x', hx', r', hr', ?_, ?_⟩
  · rw [← d.isCts_cf_iff hdR, d.map_odd, ← hrr]; exact hc
  · rw [← hv, ← RF.real_endEmb d (fun y hy => d.exists_eq' (Rl Q) y (hdR.symm ▸ hy)), d.map_rd hdR, h, ← hrr, hx₁]; exact hψ

end Sections

end HullPair

/-! ### The hull theorem -/

/-- **The hull theorem for one pair of hulls**: the collapse of `X` has no counterexample to reflection over the reals of the collapse of `Y`. -/
theorem hullCore : HullCore.{u} := by
  intro A N _ _ _ _ _ i δ l P hinc e ψ κ T κ' S x₀ ρ hX htr Q _ _ q κ₁ T₁ κ₁' S₁ x₁ hc hκ hT hκ' hS hx hqR hqO
  obtain ⟨d, hd, hdR⟩ := P.exists_emb_of_ctr q hqR hqO hc hX.ord' hX.tree' hκ' hS
  obtain ⟨Ξ, hG, -⟩ := hc.gt
  obtain ⟨x, hxU, hsc⟩ := P.exists_scaleOn hκ hT hd hdR hX htr hG
  have hsd : Rl P.Y \ d (proj T₁ κ₁) = d (Rl Q \ proj T₁ κ₁) := by rw [d.map_sdiff, hdR]
  have hne := HullPair.ne_of_scaleOn hdR hc.ad hc.last.2 (hsd ▸ hsc)
  have hlev := P.levelAD_section hqR hκ hT hG.ord hG.tree hd hdR hinc hX hc.lev hxU
  obtain ⟨E, hE, hψ⟩ := hc.ex
  obtain ⟨r, hr, hcts, hEr⟩ := exists_rd_of_levelAD d hdR hc.ad (dc_of_isZFC P.Y) hG hc.last hsc hlev hne hE
  have hx₁ : d x₁ = P.j x₀ := P.cY.inj (by rw [hd, hx, P.cY_j_real hX.real])
  have hψ' : ψ.Real (d E) ![P.j x₀] := by
    have h := (RF.real_endEmb d (fun y hy => d.exists_eq' (Rl Q) y (hdR.symm ▸ hy)) ψ ![x₁]).2 hψ
    rwa [show (fun j => d (![x₁] j)) = ![P.j x₀] from by funext j; fin_cases j; exact hx₁] at h
  rw [hEr] at hψ'
  obtain ⟨x', hx', r', hr', hc', h⟩ := P.exists_real_section hqR hκ hT hG.ord hG.tree hd hdR hinc hX ψ hx₁ hxU hr hcts hψ'
  exact hc.not_rd x' hx' r' hr' hc' h

/-- **The hull theorem.** -/
theorem hullStatement : HullStatement.{u} := hullStatement_of_core hullCore

end SetModel
