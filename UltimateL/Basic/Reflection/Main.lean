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
/-- **Step 1**: the model of `Ctr` is a transitive submodel of the collapse of `Y`, with the same reals. -/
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

end HullPair

end SetModel
