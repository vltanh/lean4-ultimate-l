module

public import UltimateL.Basic.StationaryTower.HullOrdinals
public import UltimateL.Basic.UniversallyBaire.BelowLimit
public import UltimateL.Basic.UniversallyBaire.MissedNames

/-!
# Universally Baire semiscales

Let `V` be a countable model of ZFC with arbitrarily large Woodin cardinals. Every universally Baire set `B` carries a semiscale whose relations `ψ_n(x) ≤ ψ_n(y)` are coded by a universally Baire set
of reals (`IsUB.exists_semiscale`).

The semiscale is given by the ordinal system of a homogeneity system of a tree that projects to the complement of `B` (`UniversallyBaire/HomogeneousRanks`). Let `R` be the set of the reals
that satisfy `RankLe` for this system. For a given ordinal `η`, the system can be chosen such that `R` has complementing trees for all posets in `V_η` (`IsUB.exists_semiscale_below`): take
Woodin cardinals `η < δ < δ' < δ''`, and measures that are closed under intersections of families indexed by the elements of a level `V_κ`, `δ < κ < δ'`. If no such trees exist, then the sets
missed by the property `RankLe` or by its negation (`missN`) are stationary, and so they form a condition of the countable tower at `δ`. Then there are a hull pair for `δ` and a real of the
submodel `Y` at which `RankLe` has different truth values for the system of `X` and for the one of `Y` (`HullPair.exists_real_of_missN`). This contradicts `HullPair.rankLe_iff`.

Every set `R` of reals that is not universally Baire fails to have complementing trees for the posets of some level `V_η`. A bound for these ordinals `η` (`exists_lim_bound`) gives one set `R` for
all posets.

The hull pairs belong to a model `V_μ` with `μ` inaccessible.

* `EndEmb.Full.isHomSys`: a homogeneity system that belongs to `V_μ` is one in the model `V_μ`.
* `EndEmb.Full.isCompl`: complementing trees in the model `V_μ` complement each other in the universe.

## References

* J. R. Steel, *The derived model theorem*, Section 4.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Models that contain all the subsets of their elements -/

section Full

variable {A V : Type u} [L.Structure A] [L.Structure V] [IsZF A] [IsZF V] {e : EndEmb A V} (he : e.Full)

include he

theorem EndEmb.Full.exists_real {x : V} (hx : IsFunc x omega omega) : ∃ y : A, IsFunc y omega omega ∧ x = e y :=
  he.exists_func (x := omega) (y := omega) (by rwa [e.map_omega])

theorem EndEmb.Full.map_Rl : e (Rl A) = Rl V := e.eq_of fun u => by
  rw [mem_Rl]
  exact ⟨fun h => let ⟨y, hy, h1⟩ := he.exists_real h; ⟨y, mem_Rl.2 hy, h1⟩, fun ⟨y, hy, h1⟩ => h1 ▸ e.isReal_iff.2 (mem_Rl.1 hy)⟩

/-- The projection of a set of pairs is the same in the two models. -/
theorem EndEmb.Full.mem_proj_iff {T Y x : A} : e x ∈ proj (e T) (e Y) ↔ x ∈ proj T Y := by
  rw [mem_proj, mem_proj, e.isReal_iff]
  refine and_congr_right fun _ => ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ⟨e y, ?_, fun n hn => ?_⟩⟩
  · obtain ⟨y, hy', rfl⟩ := he.exists_func (x := omega) (y := Y) (by rwa [e.map_omega])
    refine ⟨y, hy', fun n hn => ?_⟩
    have h1 := h (e n) (e.mem_omega_iff.2 hn)
    rwa [← e.map_rst, ← e.map_rst, ← e.map_opair, e.mem_iff] at h1
  · rw [← e.map_omega]; exact e.isFunc_iff.2 hy
  · obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    rw [← e.map_rst, ← e.map_rst, ← e.map_opair, e.mem_iff]; exact h n hn'

theorem EndEmb.Full.isCM {κ Z U : A} (hκ : IsOrd κ) (h : IsCM (e κ) (e Z) (e U)) : IsCM κ Z U where
  sub C hC := e.subset_iff.1 (h.sub _ (e.mem_iff.2 hC))
  up C D hC hCD hD := e.mem_iff.1 (h.up _ _ (e.mem_iff.2 hC) (e.subset_iff.2 hCD) (e.subset_iff.2 hD))
  inter I F hI hF := by
    have h1 := h.inter (e I) (e F) (by rw [← he.map_Vs hκ]; exact e.mem_iff.2 hI) (e.forall_mem.2 fun i hi => by rw [← e.map_app]; exact e.mem_iff.2 (hF i hi))
    rwa [← e.map_sep (P := fun y => ∀ i, i ∈ I → y ∈ app F i) fun y _ => by rw [e.forall_mem]; simp only [← e.map_app, e.mem_iff], e.mem_iff] at h1
  union I F hI hF hU := by
    obtain ⟨i, hi, h1⟩ := h.union (e I) (e F) (by rw [← he.map_Vs hκ]; exact e.mem_iff.2 hI) (e.forall_mem.2 fun i hi => by rw [← e.map_app]; exact e.subset_iff.2 (hF i hi)) (by
      rw [← e.map_sep (P := fun y => ∃ i, i ∈ I ∧ y ∈ app F i) fun y _ => by rw [e.exists_mem]; simp only [← e.map_app, e.mem_iff] ]
      exact e.mem_iff.2 hU)
    obtain ⟨i, hi', rfl⟩ := e.mem_map.1 hi
    exact ⟨i, hi', by rwa [← e.map_app, e.mem_iff] at h1⟩

theorem EndEmb.Full.cc {h : A} (hc : CC (e h)) : CC h := fun B hB => by
  obtain ⟨t, ht, m, hm, h1⟩ := hc (e B) fun n hn => by
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    rw [← e.map_app, ← e.map_app]; exact e.mem_iff.2 (hB n hn')
  obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
  -- the thread is a subset of an element of the smaller model
  obtain ⟨t, rfl⟩ := he (bigU omega fun n => sUnion (app B n)) t fun z hz => by
    obtain ⟨k, b, hk, -, rfl⟩ := mem_prod.1 (ht.1 z hz)
    obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
    obtain ⟨N, hN, h2, h3⟩ := exists_omega_max hm' hk'
    have h4 := h1 (e N) (e.mem_omega_iff.2 hN) (e.subset_iff.2 h2)
    rw [← e.map_app] at h4
    obtain ⟨r, hr, h5⟩ := e.mem_map.1 h4
    have h6 : opair (e k) b ∈ rst t (e N) := opair_mem_rst.2 ⟨hz, e.mem_iff.2 h3⟩
    rw [h5] at h6
    obtain ⟨w, hw, h7⟩ := e.mem_map.1 h6
    rw [h7, e.mem_iff, mem_bigU]
    exact ⟨N, hN, mem_sUnion.2 ⟨r, hr, hw⟩⟩
  refine ⟨t, e.isFn_iff.1 (by rwa [e.map_omega]), m, hm', fun n hn hmn => ?_⟩
  have h2 := h1 (e n) (e.mem_omega_iff.2 hn) (e.subset_iff.2 hmn)
  rwa [← e.map_rst, ← e.map_app, e.mem_iff] at h2

/-- A homogeneity system that belongs to the smaller model is one in the smaller model. -/
theorem EndEmb.Full.isHomSys {κ Z Y T μ : A} (hκ : IsOrd κ) (h : IsHomSys (e κ) (e Z) omega (e Y) (e T) (e μ)) : IsHomSys κ Z omega Y T μ := by
  have hs' : ∀ {s : A}, s ∈ FinSeq (omega : A) → e s ∈ FinSeq (omega : V) := fun hs => by rw [← e.map_omega, ← e.map_FinSeq]; exact e.mem_iff.2 hs
  refine ⟨fun s w hsw => ?_, fun s w k hsw hk => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs k hk X hX => ?_, fun x hx ⟨y, hy, h1⟩ => ?_⟩
  · obtain ⟨k, hk, h1, h2⟩ := h.tree (e s) (e w) (by rw [← e.map_opair]; exact e.mem_iff.2 hsw)
    obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
    exact ⟨k, hk', e.isFunc_iff.1 (by rwa [e.map_omega]), e.isFunc_iff.1 h2⟩
  · have h1 := h.restr (e s) (e w) (e k) (by rw [← e.map_opair]; exact e.mem_iff.2 hsw) (e.mem_omega_iff.2 hk)
    rwa [← e.map_rst, ← e.map_rst, ← e.map_opair, e.mem_iff] at h1
  · exact he.isCM hκ (by rw [e.map_app]; exact h.cm _ (hs' hs))
  · have h1 := h.large _ (hs' hs)
    rwa [← e.map_sep (P := fun w => opair s w ∈ T) fun w _ => by rw [← e.map_opair, e.mem_iff], ← e.map_app, e.mem_iff] at h1
  · have h1 := h.coh _ (hs' hs) (e k) (by rw [← e.map_dom]; exact e.mem_iff.2 hk) (e X) (by rw [← e.map_rst, ← e.map_app]; exact e.mem_iff.2 hX)
    rwa [← e.map_sep (P := fun w => rst w k ∈ X) fun w _ => by rw [← e.map_rst, e.mem_iff], ← e.map_app, e.mem_iff] at h1
  · refine he.cc ?_
    rw [e.map_lam (F' := fun k => app (e μ) (rst (e x) k)) fun k _ => by rw [e.map_app, e.map_rst], e.map_omega]
    refine h.cc (e x) (e.isReal_iff.2 hx) ⟨e y, by rw [← e.map_omega]; exact e.isFunc_iff.2 hy, fun k hk => ?_⟩
    obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
    rw [← e.map_rst, ← e.map_rst, ← e.map_opair, e.mem_iff]; exact h1 k hk'

end Full

/-- **Complementing trees of the smaller model** complement each other in the larger model, for the same poset. -/
theorem EndEmb.Full.isCompl {A V : Type u} [L.Structure A] [L.Structure V] [IsZF A] [IsZFC V] [Countable V] {e : EndEmb A V} (he : e.Full) {ℙ : ForcingNotion A} {B S₀ S₁ α : A}
    (hB : B ⊆ Rl A) (h : IsCompl ℙ B S₀ S₁ α) : IsCompl (e.mapF ℙ) (e B) (e S₀) (e S₁) (e α) := by
  have hα := WellOrderable.of_ord h.isOrd
  refine IsCompl.of_forall (by rw [← he.map_Rl]; exact e.subset_iff.2 hB) (e.isOrd_iff.2 h.isOrd) (e.isTreeOn h.tree₀) (e.isTreeOn h.tree₁) (fun x hx => ?_) (fun x hx => ?_) fun K x hx => ?_
  · obtain ⟨x, -, rfl⟩ := he.exists_real (mem_proj.1 hx).1
    rw [he.mem_proj_iff, h.proj₀] at hx
    exact e.mem_iff.2 hx
  · obtain ⟨x, -, rfl⟩ := he.exists_real (mem_proj.1 hx).1
    rw [he.mem_proj_iff, h.proj₁, mem_sdiff] at hx
    exact fun h1 => hx.2 (e.mem_iff.1 h1)
  · obtain ⟨E, hE⟩ := K.exists_pullEmb e
    obtain ⟨y, rfl⟩ := K.exists_eq_pull he hE (a := prod omega omega) (x := x) (by rw [e.map_prod, e.map_omega, K.chkEmb.map_prod, K.chkEmb.map_omega]; exact hx.1)
    let k := K.pull e
    have hα' := WellOrderable.of_ord (k.chkEmb.isOrd_iff.2 h.isOrd)
    rw [← hE, ← hE, ← hE, E.mem_proj_iff_of_ord (k.chkEmb.isTreeOn h.tree₀) hα', E.mem_proj_iff_of_ord (k.chkEmb.isTreeOn h.tree₁) hα', h.generic k, mem_sdiff,
      and_iff_right (mem_Rl.2 (E.isReal_iff.1 hx))]
    exact (em _).symm

/-! ### Missed names and hull pairs -/

section Uniform

variable {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem isHomSys_iff {V : Type u} [L.Structure V] [IsZF V] {κ Z M Y T μ : V} : IsHomSys κ Z M Y T μ ↔
    (∀ s u, opair s u ∈ T → ∃ k, k ∈ (omega : V) ∧ IsFunc s k M ∧ IsFunc u k Y) ∧ (∀ s u k, opair s u ∈ T → k ∈ (omega : V) → opair (rst s k) (rst u k) ∈ T) ∧
      (∀ s, s ∈ FinSeq M → IsCM κ Z (app μ s)) ∧ (∀ s, s ∈ FinSeq M → sep Z (fun u => opair s u ∈ T) ∈ app μ s) ∧
      (∀ s, s ∈ FinSeq M → ∀ k, k ∈ dom s → ∀ X, X ∈ app μ (rst s k) → sep Z (fun u => rst u k ∈ X) ∈ app μ s) ∧
      ∀ x, IsFunc x omega M → (∃ y, IsFunc y omega Y ∧ ∀ k, k ∈ (omega : V) → opair (rst x k) (rst y k) ∈ T) → CC (lam omega fun k => app μ (rst x k)) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

@[defnu] protected theorem UP.isHomSys (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UP fun A c => IsHomSys (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by simp only [isHomSys_iff]; prove_up

end Uniform

namespace HullPair

variable {A V : Type u} [L.Structure A] [L.Structure V] [IsZF A] [IsZF V] {i : EndEmb A V} {δ l : A} (P : HullPair i δ l) {φ : L.BoundedFormula Empty 2}

/-- If the trace of `X` on `V_{ρ+1}` is missed by the property `φ` with the parameter `c ∈ X`, then there is a real `z` of `Y` at which `φ` fails in `Y`, and `φ` holds at this real in a generic
extension of `X`. -/
theorem exists_real_of_missN {c ρ : P.X} (hρ : IsLim ρ) (hρl : ρ ∈ P.lX) (h : P.tr (Vs (succ (ρ : A))) ∈ missN φ (c : A) ρ) :
    ∃ z : P.Y, z ∈ Rl P.Y ∧ ¬ HoldsAt φ z (P.j c) ∧ ∃ (ℙ : ForcingNotion P.X) (G : Generic ℙ) (e : EndEmb G.Ext V) (y : G.Ext), (∀ w, e (G.chkEmb w) = P.cX w) ∧ e y = P.cY z ∧
      HoldsAt φ y (G.chkEmb c) := by
  have hρA : IsLim (ρ : A) := (UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) (Sub.inc P.X) ![ρ]).2 hρ
  have hsρ := P.isLim_l.2.2 _ (Sub.coe_mem.2 hρl)
  let v : P.Y := ⟨P.tr (Vs (succ (ρ : A))), P.tr_mem _ (Sub.Vs_mem (Sub.succ_mem ρ.2)) (Vs_mem_Vs P.isLim_l hsρ)⟩
  obtain ⟨-, -, h1⟩ := mem_missN.1 h
  obtain ⟨P₀, R, τ, s, z, h2⟩ := (UP.map_iff (P := fun _ d => ∃ P R τ s y, NameSpace.IsMissN φ (d 0) (d 1) (d 2) P R τ s y) (by prove_up) (Sub.inc P.Y) ![P.j c, P.j ρ, v]).1 h1
  have h3 : NameSpace.IsMissN φ (c : A) ρ v P₀ R τ s z :=
    (UP.map_iff (P := fun _ d => NameSpace.IsMissN φ (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7)) (by prove_up) (Sub.inc P.Y) ![P.j c, P.j ρ, v, P₀, R, τ, s, z]).2 h2
  have hvX : ∀ {a : A}, a ∈ (v : A) → a ∈ P.X := fun h => (P.mem_tr.1 h).2
  -- the poset, the name and the first condition are elements of `X`
  let Q : P.X := ⟨P₀, hvX h3.P_mem.1⟩
  let S : P.X := ⟨R, hvX h3.R_mem.1⟩
  let t : P.X := ⟨τ, hvX h3.τ_mem⟩
  let p₀ : P.X := ⟨app (s : A) ∅, hvX (h3.func.app_mem empty_mem_omega)⟩
  let ℙ : ForcingNotion P.X := ⟨Q, S, (UP.map_iff (P := fun _ c => IsPoset (c 0) (c 1)) (by prove_up) (Sub.inc P.X) ![Q, S]).1 h3.poset⟩
  obtain ⟨G, e, hechk, hG, key⟩ := P.exists_generic_of_seq (ℙ := ℙ) (t := t) (z := z) hρA h3.P_mem.2 h3.coh h3.func h3.desc h3.meets h3.dec (mem_Rl.1 h3.fail.1)
  have hfc : NameSpace.FcN φ ℙ.P ℙ.R t c p₀ :=
    (UP.map_iff (P := fun _ d => NameSpace.FcN φ (d 0) (d 1) (d 2) (d 3) (d 4)) (by prove_up) (Sub.inc P.X) ![Q, S, t, c, p₀]).1 h3.forces
  refine ⟨z, h2.fail.1, h2.fail.2, ℙ, G, e, _, hechk, key, (NameSpace.holdsAt_rdn_iff G).2 ⟨p₀, hG p₀ rfl, hfc⟩⟩

end HullPair

/-- The set `R` has trees that complement each other for all posets in `V_η`. -/
def TreesBelow {V : Type u} [L.Structure V] [IsZF V] (R η : V) : Prop :=
  ∃ S₀ S₁ α, (IsOrd α ∧ IsTreeOn S₀ α ∧ IsTreeOn S₁ α ∧ proj S₀ α = R ∧ proj S₁ α = Rl V \ R) ∧ CmBelow η S₀ S₁ α

theorem UP.treesBelow : UP.{u} fun _ (c : Fin 2 → _) => TreesBelow (c 0) (c 1) := by unfold TreesBelow CmBelow; prove_up

@[defn] protected theorem DP.treesBelow {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => TreesBelow (f c) (g c) :=
  DP.comp₂ (UP.treesBelow.dp ⟨V⟩) hf hg

section Main

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V]

/-- **The sets missed by the comparison of the ranks are not stationary.** In the model `V_μ`, let `δ` be a Woodin cardinal and `(l, j)` the ordinal system of a homogeneity system whose measures
are closed under intersections of families that are indexed by elements of `V_κ`, `δ < κ`. For limit ordinals `ρ < δ`, the sets missed by the property `RankLe l j`, or by its negation, are not
stationary with union `V_{ρ+1}`. -/
theorem not_isStat_missN_rankLe {μ : V} (hμ : IsInacc μ) [IsZFC (setSub (Vs μ))] {δ κ Z Y T ν χ ρ : setSub (Vs μ)} (hδ : HasStrongEmb (δ : V)) (h : IsHomSys κ Z omega Y T ν)
    (hκ : IsLim κ) (hδκ : δ ∈ κ) (hZ : ∀ w k, w ∈ Z → k ∈ (omega : setSub (Vs μ)) → rst w k ∈ Z) (hχ : SmallCard χ) (hZχ : SizeLt Z χ) (hκχ : SizeLt (Vs κ) χ) (hρ : IsLim ρ) (hρδ : ρ ∈ δ)
    {φ : L.BoundedFormula Empty 2} (hφ : (∀ (A : ZModel.{u}) (v c : A), HoldsAt φ v c ↔ RankLe (pfst c) (psnd c) v) ∨
      ∀ (A : ZModel.{u}) (v c : A), HoldsAt φ v c ↔ ¬ RankLe (pfst c) (psnd c) v) :
    ¬ (IsStat (missN φ (opair (olF Z χ ν) (ojF Z χ ν)) ρ) ∧ sUnion (missN φ (opair (olF Z χ ν) (ojF Z χ ν)) ρ) = Vs (succ ρ)) := fun ⟨hst, hU⟩ => by
  have hμl := hμ.isLim
  have : Countable (setSub (Vs μ)) := inferInstanceAs (Countable {x // x ∈ setSub (Vs μ)})
  let e := setEmb (isTrans_Vs hμl.1)
  have he : e.Full := full_setEmb_Vs hμl
  have hδl := hδ.1.isLim
  -- the missed sets form a condition
  have hb : ((missN φ (opair (olF Z χ ν) (ojF Z χ ν)) ρ : setSub (Vs μ)) : V) ∈ condQ (δ : V) := by
    refine mem_condQ.2 ⟨?_, he.isStat_iff.2 hst, (e.forall_mem (P := fun x => x ≼ᶜ omega)).2 fun x hx => ?_⟩
    · have h6 : (Vs (succ (ρ : V))) ∈ Vs (δ : V) := Vs_mem_Vs hδl (hδl.2.2 _ (SetModel.coe_mem_coe.2 hρδ))
      refine isTrans_mem_Vs hδl (fun x hx => ?_) (power_mem_Vs hδl h6)
      obtain ⟨x, hx', rfl⟩ := e.mem_map.1 (show x ∈ e (missN φ (opair (olF Z χ ν) (ojF Z χ ν)) ρ) from hx)
      rw [mem_power, show Vs (succ (ρ : V)) = e (Vs (succ ρ)) by rw [he.map_Vs hρ.1.succ, e.map_succ]; rfl]
      exact e.subset_iff.2 (mem_missN.1 hx').1
    · rw [← e.map_omega]; exact he.leC_iff.2 (mem_missN.1 hx).2.1
  obtain ⟨P, -, hP, hPb⟩ := exists_hullPair_const hμ (c₀ := opair (opair (opair κ Z) (opair Y T)) (opair (opair ν χ) ρ)) hδ hb
  have hfst : ∀ {x}, x ∈ P.X → pfst x ∈ P.X := fun {x} hx => UT.mem_sub (f := fun _ c => pfst (c 0)) (by prove_up) P.X ![x] fun i => by fin_cases i; exact hx
  have hsnd : ∀ {x}, x ∈ P.X → psnd x ∈ P.X := fun {x} hx => UT.mem_sub (f := fun _ c => psnd (c 0)) (by prove_up) P.X ![x] fun i => by fin_cases i; exact hx
  have q1 := hfst (hfst (hfst hP))
  have q2 := hsnd (hfst (hfst hP))
  have q3 := hfst (hsnd (hfst hP))
  have q4 := hsnd (hsnd (hfst hP))
  have q5 := hfst (hfst (hsnd hP))
  have q6 := hsnd (hfst (hsnd hP))
  have q7 := hsnd (hsnd hP)
  simp only [pfst_opair, psnd_opair] at q1 q2 q3 q4 q5 q6 q7
  rw [hU] at hPb
  lift κ to P.X using q1
  lift Z to P.X using q2
  lift Y to P.X using q3
  lift T to P.X using q4
  lift ν to P.X using q5
  lift χ to P.X using q6
  lift ρ to P.X using q7
  let j := Sub.inc P.X
  have hc : ((opair (olF Z χ ν) (ojF Z χ ν) : P.X) : setSub (Vs μ)) = opair (olF (Z : setSub (Vs μ)) χ ν) (ojF (Z : setSub (Vs μ)) χ ν) :=
    UT.map_eq (f := fun _ c => opair (olF (c 0) (c 1) (c 2)) (ojF (c 0) (c 1) (c 2))) (by prove_up) j ![Z, χ, ν]
  rw [← hc] at hPb
  obtain ⟨z, hz, h1, ℙ, G, E, y, hE, hy, h2⟩ := P.exists_real_of_missN ((UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) j ![ρ]).1 hρ) (Sub.coe_mem.1 hρδ) hPb
  -- the comparison of the ranks in `X` and in `Y`
  obtain ⟨n, hn⟩ : ∃ n : P.X, n ∈ (omega : P.X) := ⟨∅, empty_mem_omega⟩
  have key := P.rankLe_iff (κ := κ) (Z := Z) (χ := χ) (Y := Y) (T := T) (μ := ν)
    ((UP.map_iff (P := fun _ c => IsHomSys (c 0) (c 1) omega (c 2) (c 3) (c 4)) (by prove_up) j ![κ, Z, Y, T, ν]).1 h) hn (app_lam (P.mem_omega_X.1 hn))
    ((UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) j ![κ]).1 hκ) (Sub.coe_mem.1 hδκ)
    ((UP.map_iff (P := fun A c => ∀ w k, w ∈ c 0 → k ∈ (omega : A) → rst w k ∈ c 0) (by prove_up) j ![Z]).1 hZ)
    ((UP.map_iff (P := fun _ c => SmallCard (c 0)) (by unfold SmallCard IsReg SizeLt; prove_up) j ![χ]).1 hχ)
    ((UP.map_iff (P := fun _ c => SizeLt (c 0) (c 1)) (by unfold SizeLt; prove_up) j ![Z, χ]).1 hZχ)
    ((UP.map_iff (P := fun _ c => SizeLt (Vs (c 0)) (c 1)) (by unfold SizeLt; prove_up) j ![κ, χ]).1 hκχ) hz
  have h3 : RankLe (pfst (P.j (opair (olF Z χ ν) (ojF Z χ ν)))) (psnd (P.j (opair (olF Z χ ν) (ojF Z χ ν)))) z ↔ RankLe (P.cY (P.j (olF Z χ ν))) (P.cY (P.j (ojF Z χ ν))) (P.cY z) := by
    rw [show P.j (opair (olF Z χ ν) (ojF Z χ ν)) = opair (P.j (olF Z χ ν)) (P.j (ojF Z χ ν)) from UT.map_eq (f := fun _ c => opair (c 0) (c 1)) (by prove_up) P.j ![_, _],
      pfst_opair, psnd_opair, P.cY.rankLe_iff]
  have h4 : RankLe (pfst (G.chkEmb (opair (olF Z χ ν) (ojF Z χ ν)))) (psnd (G.chkEmb (opair (olF Z χ ν) (ojF Z χ ν)))) y ↔ RankLe (P.cX (olF Z χ ν)) (P.cX (ojF Z χ ν)) (P.cY z) := by
    rw [G.chkEmb.map_opair, pfst_opair, psnd_opair, ← E.rankLe_iff, hE, hE, hy]
  rcases hφ with hφ | hφ
  · rw [hφ ⟨P.Y⟩, h3, key] at h1
    rw [hφ ⟨G.Ext⟩, h4] at h2
    exact h1 h2
  · rw [hφ ⟨P.Y⟩, h3, key, not_not] at h1
    rw [hφ ⟨G.Ext⟩, h4] at h2
    exact h2 h1

/-- **A semiscale for the posets below `η`.** For every ordinal `η`, a universally Baire set `B` carries a semiscale whose relations are coded by a set `R` of reals that has complementing trees for
all posets in `V_η`. -/
theorem IsUB.exists_semiscale_below (hW : ManyWoodin V) {B η : V} (hB : IsUB B) (hη : IsOrd η) : ∃ R, R ⊆ Rl V ∧
    (∃ ψ, IsSemiscale ψ B ∧ ∀ n x y, n ∈ (omega : V) → x ∈ B → y ∈ B → (jn (cstR n) (jn x y) ∈ R ↔ app (app ψ n) x ⊆ app (app ψ n) y)) ∧
      ∃ S₀ S₁ α, ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs η → ℙ.R ∈ Vs η → IsCompl ℙ R S₀ S₁ α := by
  -- the cardinals `η < ρ < δ < κ < δ' < δ''`, and `μ` above the homogeneity system
  obtain ⟨δ, hηδ, hδ⟩ := hW η hη
  obtain ⟨δ', hδδ, hδ'⟩ := hW δ hδ.1.isLim.1
  obtain ⟨δ'', hδδ', hδ''⟩ := hW δ' hδ'.1.isLim.1
  obtain ⟨ρ, hρδ, hηρ, hρ⟩ := hδ.hasStrongEmb.exists_isReg hηδ
  obtain ⟨κ, hκδ, hδκ, hκ⟩ := hδ'.hasStrongEmb.exists_isReg hδδ
  have hω : omega ∈ κ := hκ.1.1.trans hδ.1.2.1 hδκ
  obtain ⟨Y, T, ν, -, h, hT, -⟩ := hB.exists_isHomSys hδ''.hasStrongEmb hδ'.hasStrongEmb hδδ' hκ.1 hω hκδ
  obtain ⟨μ, hμo, hμ⟩ := hW (rk (opair (opair Y T) (opair ν κ))) (isOrd_rk _)
  have hμl := hμ.1.isLim
  have hop : ∀ {a b : V}, opair a b ∈ Vs μ → a ∈ Vs μ ∧ b ∈ Vs μ := fun {a b} hab => by
    have h1 := isTrans_Vs hμl.1 _ hab (upair a b) (by simp [opair])
    exact ⟨isTrans_Vs hμl.1 _ h1 a (by simp), isTrans_Vs hμl.1 _ h1 b (by simp)⟩
  obtain ⟨h1, h2⟩ := hop ((mem_Vs hμl.1).2 hμo)
  have hYμ := (hop h1).1
  have hTμ := (hop h1).2
  have hνμ := (hop h2).1
  have hκμ := (hop h2).2
  -- the model `V_μ`
  have : IsZFC (setSub (Vs μ)) := hμ.1.isZFC_Vs
  have : Countable (setSub (Vs μ)) := inferInstanceAs (Countable {x // x ∈ setSub (Vs μ)})
  let e := setEmb (isTrans_Vs hμl.1)
  have he : e.Full := full_setEmb_Vs hμl
  obtain ⟨Y, rfl⟩ : ∃ x, e x = Y := ⟨⟨Y, hYμ⟩, rfl⟩
  obtain ⟨T, rfl⟩ : ∃ x, e x = T := ⟨⟨T, hTμ⟩, rfl⟩
  obtain ⟨ν, rfl⟩ : ∃ x, e x = ν := ⟨⟨ν, hνμ⟩, rfl⟩
  obtain ⟨κ, rfl⟩ : ∃ x, e x = κ := ⟨⟨κ, hκμ⟩, rfl⟩
  obtain ⟨δ, hδκ', rfl⟩ := e.mem_map.1 hδκ
  obtain ⟨ρ, hρδ', rfl⟩ := e.mem_map.1 hρδ
  have hκl := e.isLim_iff.1 hκ.1
  have hρl := e.isLim_iff.1 hρ.1
  have hωA : (omega : setSub (Vs μ)) ∈ κ := e.mem_iff.1 (by rwa [e.map_omega])
  have hA : IsHomSys κ (FinSeq Y) omega Y T ν := he.isHomSys hκl.1 (by rwa [e.map_FinSeq])
  have hZ : ∀ w k, w ∈ FinSeq Y → k ∈ (omega : setSub (Vs μ)) → rst w k ∈ FinSeq Y := fun _ _ hw hk => rst_mem_FinSeq_of_mem_omega hw hk
  obtain ⟨χ, hχ, hYχ, hκχ⟩ := exists_smallCard_above (FinSeq Y) (Vs κ)
  let l := olF (FinSeq Y) χ ν
  let j := ojF (FinSeq Y) χ ν
  have hlj : IsOrdSys l j := hA.isOrdSys hκl hωA hZ hχ.isOrd
  -- complementing trees in `V_μ`
  obtain ⟨φ, hφ⟩ := exists_holdsAt.{u} (Z := fun _ v c => RankLe (pfst c) (psnd c) v) (by prove_up)
  obtain ⟨S₀, S₁, α, hS⟩ := exists_isCompl_holdsAt (c := opair l j) hρl
    (not_isStat_missN_rankLe hμ.1 hδ.hasStrongEmb hA hκl hδκ' hZ hχ hYχ hκχ hρl hρδ' (φ := φ) (.inl hφ))
    (not_isStat_missN_rankLe hμ.1 hδ.hasStrongEmb hA hκl hδκ' hZ hχ hYχ hκχ hρl hρδ' (φ := ∼φ) (.inr fun A v c => holdsAt_not.trans (not_congr (hφ A v c))))
  have hR : e (sep (Rl (setSub (Vs μ))) fun y => HoldsAt φ y (opair l j)) = sep (Rl V) (RankLe (e l) (e j)) := by
    rw [e.map_sep (P' := RankLe (e l) (e j)) fun v _ => ?_, he.map_Rl]
    have h3 := hφ ⟨setSub (Vs μ)⟩ v (opair l j)
    rw [pfst_opair, psnd_opair] at h3
    exact e.rankLe_iff.trans h3.symm
  -- the reals with tails are the elements of `B`
  have hBt : ∀ x, IsFunc x omega omega → (HasOTail (e l) (e j) x ↔ x ∈ B) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := he.exists_real hx
    rw [e.hasOTail_iff hy, hA.hasOTail_iff hκl hωA hZ hχ hYχ hκχ hy, ← he.mem_proj_iff, hT, mem_sdiff, and_iff_right (mem_Rl.2 hx), not_not]
  have hlj' := e.isOrdSys_iff.2 hlj
  refine ⟨sep (Rl V) (RankLe (e l) (e j)), fun v hv => ((mem_sep).1 hv).1, ⟨_, hlj'.isSemiscale hB.1 hBt, fun n x y hn hx hy => mem_rankLe_iff hB.1 hBt hn hx hy⟩, e S₀, e S₁, e α, fun ℚ hP hQ => ?_⟩
  have hsub : ∀ {x}, x ∈ Vs η → ∃ y, y ∈ Vs ρ ∧ x = e y := fun {x} hx => e.mem_map.1 (by
    rw [he.map_Vs hρl.1]; exact Vs_mono hη hρ.1.1 (hρ.1.1.1 _ hηρ) x hx)
  obtain ⟨P, hPρ, hPe⟩ := hsub hP
  obtain ⟨R, hRρ, hRe⟩ := hsub hQ
  obtain ⟨P₀, R₀, hPR⟩ := ℚ
  obtain rfl : P₀ = e P := hPe
  obtain rfl : R₀ = e R := hRe
  rw [← hR]
  exact he.isCompl (ℙ := ⟨P, R, e.isPoset_iff.1 hPR⟩) (fun v hv => ((mem_sep).1 hv).1) (hS ⟨P, R, e.isPoset_iff.1 hPR⟩ hPρ hRρ)

theorem TreesBelow.of_isCompl {R Λ η S₀ S₁ α : V} (hΛ : IsLim Λ) (hη : η ∈ Λ) (h : ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs Λ → ℙ.R ∈ Vs Λ → IsCompl ℙ R S₀ S₁ α) : TreesBelow R η := by
  have h0 : (∅ : V) ∈ Vs Λ := ord_mem_Vs hΛ (empty_mem_lim hΛ)
  have h1 := opair_mem_Vs hΛ h0 h0
  have h2 : IsCompl (oneF V) R S₀ S₁ α := h (oneF V) (upair_mem_Vs hΛ h0 h0) (upair_mem_Vs hΛ h1 h1)
  have h3 := Vs_mono (hΛ.1.mem hη) hΛ.1 (hΛ.1.1 _ hη)
  exact ⟨S₀, S₁, α, ⟨h2.isOrd, h2.tree₀, h2.tree₁, h2.proj₀, h2.proj₁⟩, cmBelow_iff.2 fun ℙ hP hR => (h ℙ (h3 _ hP) (h3 _ hR)).generic⟩

theorem isUB_of_treesBelow {R : V} (hR : R ⊆ Rl V) (h : ∀ η, IsOrd η → TreesBelow R η) : IsUB R := isUB_of_isCompl hR fun ℙ => by
  have hη : IsOrd (rk ℙ.P ∪ rk ℙ.R) := (isOrd_rk _).union (isOrd_rk _)
  have hm : ∀ {x : V}, rk x ⊆ rk ℙ.P ∪ rk ℙ.R → x ∈ Vs (succ (rk ℙ.P ∪ rk ℙ.R)) := fun {x} hx => (mem_Vs hη.succ).2 (((isOrd_rk x).mem_succ_iff hη).2 hx)
  obtain ⟨S₀, S₁, α, ⟨hα, hS₀, hS₁, hp₀, hp₁⟩, h1⟩ := h _ hη.succ
  exact ⟨S₀, S₁, α, hα, hS₀, hS₁, hp₀, hp₁, cmBelow_iff.1 h1 ℙ (hm fun z hz => mem_union.2 (.inl hz)) (hm fun z hz => mem_union.2 (.inr hz))⟩

omit [Countable V] in
/-- Let `Q` be a definable relation. There is a limit ordinal `Λ` such that for every `R ∈ X`, if `Q R η` holds for some ordinal `η`, then it holds for some `η < Λ`. -/
theorem exists_lim_bound {Q : V → V → Prop} (X : V) (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by prove_def) :
    ∃ Λ : V, IsLim Λ ∧ ∀ R, R ∈ X → (∃ η, IsOrd η ∧ Q R η) → ∃ η, η ∈ Λ ∧ Q R η := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  let D : V := sep X fun R => ∃ η, IsOrd η ∧ Q R η
  have hD : ∀ R, R ∈ D ↔ R ∈ X ∧ ∃ η, IsOrd η ∧ Q R η := fun R => mem_sep
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun R η => IsOrd η ∧ Q R η) D fun R hR => ((hD R).1 hR).2
  have hθ : IsOrd (bigU D fun R => succ (app g R)) := isOrd_sUnion fun a ha => by
    obtain ⟨R, hR, rfl⟩ := (mem_repl).1 ha
    exact (hg R hR).1.succ
  obtain ⟨Λ, hΛ, hθΛ, -⟩ := exists_add_omega hθ
  refine ⟨Λ, hΛ, fun R hR h => ?_⟩
  have h1 := (hD R).2 ⟨hR, h⟩
  have h2 : app g R ∈ succ (app g R) := mem_succ.2 (.inr rfl)
  have h3 : app g R ∈ bigU D fun R => succ (app g R) := (mem_bigU).2 ⟨R, h1, h2⟩
  exact ⟨app g R, hΛ.1.trans h3 hθΛ, (hg R h1).2⟩

/-- **Every universally Baire set carries a universally Baire semiscale**, if there are arbitrarily large Woodin cardinals: there are a semiscale `ψ` on `B` and a universally Baire set `R` that codes
the relations `ψ_n(x) ≤ ψ_n(y)`. -/
theorem IsUB.exists_semiscale (hW : ManyWoodin V) {B : V} (hB : IsUB B) : ∃ R : V, IsUB R ∧ ∃ ψ, IsSemiscale ψ B ∧
    ∀ n x y, n ∈ (omega : V) → x ∈ B → y ∈ B → (jn (cstR n) (jn x y) ∈ R ↔ app (app ψ n) x ⊆ app (app ψ n) y) := by
  obtain ⟨Λ, hΛ, h1⟩ := exists_lim_bound (Q := fun R η => ¬ TreesBelow R η) (power (Rl V))
  obtain ⟨R, hR, hψ, S₀, S₁, α, hS⟩ := hB.exists_semiscale_below hW hΛ.1
  refine ⟨R, isUB_of_treesBelow hR fun η hη => ?_, hψ⟩
  by_contra h2
  obtain ⟨ζ, hζ, h3⟩ := h1 R (mem_power.2 hR) ⟨η, hη, h2⟩
  exact h3 (.of_isCompl hΛ hζ hS)

end Main

end SetModel
