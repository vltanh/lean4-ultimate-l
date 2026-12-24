module

public import UltimateL.Basic.Forcing.BoxExtension
public import UltimateL.Basic.SetTheory.ConstructibleCodes
public import UltimateL.Basic.StationaryTower.ImageOfTrees
public import UltimateL.Basic.StationaryTower.SymmetricExtension
public import UltimateL.Basic.UniversallyBaire.Agreement
public import UltimateL.Basic.UniversallyBaire.CollapseReduction
public import UltimateL.Basic.UniversallyBaire.GenericPoints
public import UltimateL.External.Woodin.Sealing

/-!
# Weak Sealing from Tower Sealing

Let `δ` be a supercompact cardinal, and let there be a proper class of Woodin cardinals. If `j(Γ^∞) = Γ^∞` of `V[J]` for the generic filters `J` on the countable tower at `δ` (Tower Sealing),
then `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)` in `V` (`sealed_of_towerSealing`) and in the extensions of `V` by `Col(ω, <δ)` (`weakSealing_of_towerSealing`). The second statement is clause (2) of Theorem 4.9
in W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic*, Singapore, 2019, where it is stated without proof.

**The argument in `V`.** Suppose that some set of reals of `L(ℝ, Γ^∞)` is not universally Baire.

1. One such set `B₁` is defined from `ℝ`, `Γ^∞`, a finite sequence `A` of universally Baire sets and elements of `V_ω` (`exists_inBad`).
2. By supercompactness there are an inaccessible `κ < δ` and a name `τ` of a real for `Col(ω, <κ)` such that the preimage of `B₁` in the space of filters does not have the property of Baire
   (`IsSupercompact.exists_failBP`).
3. Choose trees for the sets of `A` whose projections complement each other in the extensions by `Col(ω, <δ)`. Let `Φ` be the statement, about an extension by `Col(ω, <δ)`, that the real of `τ` belongs to the set defined as in 1 from
   the projections of these trees. The conditions of `Col(ω, <κ)` that force `Φ`, together with the restrictions `q ↾ κ` of the conditions `q` of `Col(ω, <δ)` that force `¬Φ`, are dense (`hdense`). A
   condition `s` of the first kind is incompatible with a restriction `q ↾ κ` of the second kind: if `r` extended both, `r ∪ q` would force `Φ` and `¬Φ` (`hinc`). The conditions of the first kind
   give an open set `O` of filters.
4. Since `O` does not witness the property of Baire, the filters `g` for which `τ_g ∈ B₁` is not equivalent to `g ∈ O` are not covered by countably many nowhere dense sets. The countable subsets of `V_κ`
   over which such a filter is generic form a stationary set (`isStat_genSet`), which is a condition of the countable tower.
5. Let `J` contain this condition. There is such a filter `g` for `j(B₁)` and `j(O)` for which `H₀ = {s : j(s) ∈ g}` is a generic filter on `Col(ω, <κ)`, and the real of `j(τ)` and `g` is `τ_{H₀}`
   (`exists_filter`).
6. For each condition `q` of `Col(ω, <δ)` with `q ↾ κ ∈ H₀` there is a generic filter `H ∋ q` that extends `H₀` such that `V[H]` has the reals and the universally Baire sets of `V[J]`
   (`exists_levyCol_phi`). So the image under `j` of a set of `A` is the projection of its tree in `V[J]`. The ultrapower and `V[J]` have the same ordinals and the same reals, and by Tower Sealing
   `j(Γ^∞)` is `Γ^∞` of `V[J]`. Hence `j(B₁)` is defined in `V[J]` as in 1 from these projections, and `τ_{H₀} ∈ j(B₁)` if and only if `Φ` holds in `V[H]` (`exists_levyCol_phi_iff`).
7. A condition of `H₀` is of one of the two kinds of 3. If it forces `Φ`, then `τ_{H₀} ∈ j(B₁)` and `g ∈ j(O)`. If it is `q ↾ κ` for a `q` that forces `¬Φ`, then `τ_{H₀} ∉ j(B₁)`, and `g ∉ j(O)`, because
   `j(q ↾ κ) ∈ g` is incompatible with the conditions that give `j(O)`. Both cases contradict the choice of `g`.

Apart from Tower Sealing, the argument uses more than a Woodin limit of Woodin cardinals only in step 2. The proper class of Woodin cardinals is used in step 2 and for the universally Baire sets in step 6.

**The argument in `V[H]`.** By elementarity and Tower Sealing the equality holds in `V[J]`, so it holds in the extensions of `V` by `Col(ω, <δ)` with the reals and the universally Baire sets of
such a `V[J]`. Every condition belongs to a generic filter with this property, so no condition forces the negation.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL.Woodin

open SetModel NameSpace

universe u v

variable {V : Type u} [L.Structure V] [IsZFC V]

/-! ### The base of the coding -/

/-- A set whose complement is open has the property of Baire. -/
theorem hasBP_of_compl {X τ C : V} (hτ : IsTop X τ) (h : X \ C ∈ τ) : HasBP X τ C := by
  let U : V := sUnion (sep τ fun U => U ⊆ C)
  have hU : U ∈ τ := hτ.2.2.2 _ fun W hW => ((mem_sep).1 hW).1
  have hm : ∀ x, x ∈ U ↔ ∃ W, (W ∈ τ ∧ W ⊆ C) ∧ x ∈ W := fun x => by
    simp only [U]; rw [mem_sUnion]; exact exists_congr fun W => and_congr_left fun _ => mem_sep
  have hN : ∀ {k}, k ∈ (omega : V) → app (lam omega fun _ => C \ U) k = C \ U := fun hk => app_lam hk
  refine ⟨U, hU, lam omega fun _ => C \ U, isFn_lam _, fun k hk W hW ⟨x, hx⟩ => ?_, fun x hx h1 => ⟨fun hxC => ?_, fun hxU => ?_⟩⟩
  · rw [hN hk]
    by_cases h2 : ∃ y, y ∈ W ∩ (X \ C)
    · exact ⟨_, hτ.2.2.1 _ _ hW h, h2, fun z hz => (mem_inter.1 hz).1, fun z hz hz' => (mem_sdiff.1 (mem_inter.1 hz).2).2 (mem_sdiff.1 hz').1⟩
    · refine ⟨W, hW, ⟨x, hx⟩, Subset.refl _, fun z hz hz' => (mem_sdiff.1 hz').2 ((hm z).2 ⟨W, ⟨hW, fun w hw => ?_⟩, hz⟩)⟩
      by_contra hwC
      exact h2 ⟨w, mem_inter.2 ⟨hw, mem_sdiff.2 ⟨hτ.1 W hW w hw, hwC⟩⟩⟩
  · by_contra hxU
    exact h1 ∅ empty_mem_omega (by rw [hN empty_mem_omega]; exact mem_sdiff.2 ⟨hxC, hxU⟩)
  · obtain ⟨W, ⟨-, hWC⟩, hxW⟩ := (hm x).1 hxU
    exact hWC x hxW

theorem isUB_of_isOpenR_compl {C : V} (hC : C ⊆ Rl V) (h : IsOpenR (Rl V \ C)) : IsUB C := by
  refine ⟨hC, fun X τ f hτ hf => hasBP_of_compl hτ ?_⟩
  rw [show X \ pre X f C = pre X f (Rl V \ C) from SetModel.ext fun x => by
    rw [mem_sdiff, mem_pre, mem_pre, mem_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hf.1.app_mem h1, fun h3 => h2 ⟨h1, h3⟩⟩, fun ⟨h1, _, h3⟩ => ⟨h1, fun h4 => h3 h4.2⟩⟩]
  exact hf.2 _ h

theorem isCodeBase_uBs : IsCodeBase (Rl V) (uBs V) where
  sub A hA := (mem_uBs.1 hA).1
  univ := mem_uBs.2 (isUB_of_isOpenR_compl (Subset.refl _) ⟨fun x hx => (mem_sdiff.1 hx).1, fun x hx => ((mem_sdiff.1 hx).2 (mem_sdiff.1 hx).1).elim⟩)
  sing x hx := mem_uBs.2 (isUB_of_isOpenR_compl (fun z hz => (mem_upair.1 hz).elim (· ▸ hx) (· ▸ hx)) ⟨fun y hy => (mem_sdiff.1 hy).1, fun y hy => by
    obtain ⟨hyR, hyx⟩ := mem_sdiff.1 hy
    have hyF := mem_Rl.1 hyR
    have hxF := mem_Rl.1 hx
    obtain ⟨n, hn, h1⟩ : ∃ n, n ∈ (omega : V) ∧ app y n ≠ app x n := by
      by_contra hcon
      push Not at hcon
      exact hyx (by rw [hyF.isFn.ext hxF.isFn hcon]; simp)
    refine ⟨succ n, succ_mem_omega hn, fun z hz hzn => mem_sdiff.2 ⟨hz, fun h2 => h1 ?_⟩⟩
    obtain rfl := (mem_upair.1 h2).elim id id
    have h3 := mem_omega_subset (succ_mem_omega hn)
    have h4 : n ∈ succ n := by simp
    rw [← hyF.app_rst h3 h4, ← hzn, hxF.app_rst h3 h4]⟩)
  fin x hx z hz := by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_Rl.1 hx).1 z hz)
    exact opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega ha) (ord_mem_Vs isLim_omega hb)

/-- A universally Baire set belongs to `L(ℝ, Γ^∞)`. -/
theorem inL_of_isUB {A : V} (hA : IsUB A) : InL (opair (Rl V) (uBs V)) A := by
  refine ⟨∅, isOrd_empty, ?_⟩
  rw [Lv_eq, mem_union]
  refine .inl (mem_tc.2 (.inr ⟨opair (Rl V) (uBs V), by simp, mem_tc.2 (.inr ⟨upair (Rl V) (uBs V), by simp [opair], mem_tc.2 (.inr ⟨uBs V, by simp, ?_⟩)⟩)⟩))
  exact mem_tc.2 (.inl (mem_uBs.2 hA))

/-! ### The counterexample in an extension -/

section

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The projections of the trees of `Tr i = ⟨⟨T₀, α⟩, T₁⟩`, for `i ∈ N`. -/
noncomputable def ext (Tr N : V) : V := lam N fun i => proj (pfst (pfst (app Tr i))) (psnd (pfst (app Tr i)))

@[defn] protected theorem DT.ext {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => ext (f c) (g c) := by unfold Woodin.ext; prove_def

/-- The real of the name `τ` and the filter `g ∩ P` belongs to the counterexample with the parameters `Tr`, `N`, `c`, `m`. -/
def Phi (Tr N c m τ g P : V) : Prop := InBad (Rl V) (uBs V) (ext Tr N) c m (rdn τ (g ∩ P))

theorem UP.phi : UP.{u} fun _ (c : Fin 7 → _) => Phi (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
  unfold Phi InBad IsLow BadS Woodin.ext; prove_up

end

theorem DP.isCompl [Countable V] (ℙ : ForcingNotion V) : DP fun c : Fin 4 → V => IsCompl ℙ (c 0) (c 1) (c 2) (c 3) := by
  have hU : UP.{u} fun M (c : Fin 3 → M) => proj (c 0) (c 2) = Rl M \ proj (c 1) (c 2) := by prove_up
  have h1 : DP fun c : Fin 4 → V => ∀ p, p ∈ ℙ.P → p ∈ ℙ.P ∧ ∀ H : Generic ℙ, p ∈ H → proj (H.val (chk (c 1))) (H.val (chk (c 3))) = Rl H.Ext \ proj (H.val (chk (c 2))) (H.val (chk (c 3))) := by
    have h2 := hU.forced ℙ
    refine DP.all (DP.imp (by prove_def) ?_)
    have a0 : DT fun c : Fin 5 → V => c (Fin.last 4) := by prove_def
    have a1 : ∀ i : Fin 4, DT fun c : Fin 5 → V => chk (c i.castSucc) := fun i => by prove_def
    exact h2.subst (t := ![fun c => c (Fin.last _), fun c => chk (c 1), fun c => chk (c 2), fun c => chk (c 3)]) fun i => by
      fin_cases i; exacts [a0, a1 1, a1 2, a1 3]
  have h3 : DP fun c : Fin 4 → V => (IsOrd (c 3) ∧ IsTreeOn (c 1) (c 3) ∧ IsTreeOn (c 2) (c 3) ∧ proj (c 1) (c 3) = c 0 ∧ proj (c 2) (c 3) = Rl V \ c 0) := by prove_def
  refine (h3.and h1).congr fun c => ⟨fun h => ⟨⟨h.isOrd, h.tree₀, h.tree₁, h.proj₀, h.proj₁⟩, fun p hp => ⟨hp, fun H _ => h.generic H⟩⟩, fun ⟨⟨a, b, c, d, e⟩, h⟩ => ⟨a, b, c, d, e, fun G => ?_⟩⟩
  obtain ⟨p, hp⟩ := G.exists_mem
  exact (h p (G.mem_P hp)).2 G hp

/-! ### Comparison of `V[J]` with an extension by the collapse -/

section Compare

variable {X Y U : Type u} [L.Structure X] [L.Structure Y] [L.Structure U] [IsZFC X] [IsZFC Y] [IsZFC U] {i : EndEmb V X} {j : EndEmb V Y} {a : EndEmb X U} {b : EndEmb Y U}

/-- Extensions with the same `ω`-sequences of elements of `V` have the same projections of trees of `V`. -/
theorem map_proj_subset (h : EndEmb.Carries i a b) (hab : ∀ v, a (i v) = b (j v)) {T α : V} (hT : IsTreeOn T α) :
    a (proj (i T) (i α)) ⊆ b (proj (j T) (j α)) := fun z hz => by
  obtain ⟨x, hx, rfl⟩ := a.mem_map.1 hz
  obtain ⟨x', h1, -⟩ := h.exists_real (mem_proj.1 hx).1
  rw [← h1, b.mem_iff, ← b.mem_proj_iff (j.isTreeOn hT), h1, ← hab, ← hab]
  exact (a.mem_proj_iff (i.isTreeOn hT)).2 hx

theorem app_map_ext (i : EndEmb V X) {Tr N k : V} (hk : k ∈ N) : app (ext (i Tr) (i N)) (i k) = proj (i (pfst (pfst (app Tr k)))) (i (psnd (pfst (app Tr k)))) := by
  rw [show app (ext (i Tr) (i N)) (i k) = _ from app_lam (i.mem_iff.2 hk)]; simp

theorem map_ext_eq (h : EndEmb.Carries i a b) (h' : EndEmb.Carries j b a) (hab : ∀ v, a (i v) = b (j v)) {Tr N : V}
    (hT : ∀ k, k ∈ N → IsTreeOn (pfst (pfst (app Tr k))) (psnd (pfst (app Tr k)))) : a (ext (i Tr) (i N)) = b (ext (j Tr) (j N)) := by
  have h1 : IsFn (a (ext (i Tr) (i N))) (a (i N)) := a.isFn_iff.2 (isFn_lam _)
  have h2 : IsFn (b (ext (j Tr) (j N))) (a (i N)) := by rw [hab]; exact b.isFn_iff.2 (isFn_lam _)
  refine h1.ext h2 fun k' hk' => ?_
  obtain ⟨k, hk, rfl⟩ := (a.comp i).mem_map.1 hk'
  rw [a.comp_apply, ← a.map_app, app_map_ext i hk, hab, ← b.map_app, app_map_ext j hk]
  exact SetModel.ext fun z => ⟨map_proj_subset h hab (hT k hk) z, map_proj_subset h' (fun v => (hab v).symm) (hT k hk) z⟩

end Compare

variable {δ κ : V} {hl : IsLim δ}

/-- **Comparison of `V[J]` with an extension by `Col(ω, <δ)`.** Let `H₀ ∈ V[J]` be generic for `Col(ω, <κ)`, and let `q ∈ Col(ω, <δ)` with `q ↾ κ ∈ H₀`. There is a generic filter `H ∋ q` on `Col(ω, <δ)`
such that the real given by `H ↾ κ` belongs to the counterexample in `V[H]` if and only if the real given by `H₀` belongs to the counterexample in `V[J]`. If two trees complement each other in the
extensions by `Col(ω, <δ)`, every real of `V[J]` is in the projection of one of them. -/
theorem exists_levyCol_phi [Countable V] (hδ : IsSupercompact δ) (hW : ManyWoodin V) (J : Generic (towerQ δ hl)) (hκ : κ ∈ δ) (H₀ : Generic (levyCol κ)) {s₀ : J.Ext}
    (hs₀ : ∀ x, x ∈ s₀ ↔ ∃ q, q ∈ H₀ ∧ x = J.chkEmb q) {Tr N c m τ q : V} (hm : m ∈ (omega : V))
    (hT : ∀ k, k ∈ N → IsTreeOn (pfst (pfst (app Tr k))) (psnd (pfst (app Tr k)))) (hq : q ∈ colP δ) (hqκ : q ∩ colS κ ∈ H₀) :
    ∃ H : Generic (levyCol δ), q ∈ H ∧
      (Phi (H.chkEmb Tr) (H.chkEmb N) (H.chkEmb c) (H.chkEmb m) (H.chkEmb τ) H.gen (H.chkEmb (colP κ)) ↔
        InBad (Rl J.Ext) (uBs J.Ext) (ext (J.chkEmb Tr) (J.chkEmb N)) (J.chkEmb c) (J.chkEmb m) (rdn (J.chkEmb τ) s₀)) ∧
      ∀ {A T₀ T₁ α}, IsCompl (levyCol δ) A T₀ T₁ α → ∀ x, x ∈ Rl J.Ext → x ∈ proj (J.chkEmb T₀) (J.chkEmb α) ∨ x ∈ proj (J.chkEmb T₁) (J.chkEmb α) := by
  have hS := hδ.isWoodin.hasStrongEmb
  have hsup : ∀ ρ, ρ ∈ δ → ∃ η, η ∈ δ ∧ ρ ∈ η ∧ HasStrongEmb η := fun ρ hρ => let ⟨η, h1, h2, h3⟩ := hδ.exists_isWoodin hρ; ⟨η, h1, h2, h3.hasStrongEmb⟩
  obtain ⟨ℍ, K, H, E, hqH, hsub, hE, h1, h2⟩ := (J.caught hS hsup).exists_symmetric_of hδ.isInacc (Generic.isOmega1_chk hS J)
    (fun a ha => let ⟨b, hb⟩ := J.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩) hκ H₀ hs₀ hq hqκ
  have hJ : EndEmb.Carries J.chkEmb K.chkEmb E := h1
  have hH : EndEmb.Carries H.chkEmb E K.chkEmb := fun y hy hv => let ⟨y', h⟩ := h2 y hy hv; ⟨y', h.symm⟩
  have hKO : ∀ α : K.Ext, IsOrd α → ∃ β, K.chkEmb β = α := fun α hα => K.exists_eq_chk_of_isOrd hα
  have hEO : ∀ α : K.Ext, IsOrd α → ∃ β, E β = α := fun α hα => by
    obtain ⟨β, rfl⟩ := hKO α hα
    obtain ⟨γ, rfl⟩ := J.exists_eq_chk_of_isOrd (K.chkEmb.isOrd_iff.1 hα)
    exact ⟨_, hE γ⟩
  have hR : E (Rl H.Ext) = K.chkEmb (Rl J.Ext) := SetModel.ext fun z => ⟨EndEmb.map_Rl_subset hH z, EndEmb.map_Rl_subset hJ z⟩
  have hκδ : colP κ ⊆ colP δ := colP_mono (hl.1.1 κ hκ)
  -- the filter
  have hf : E (H.gen ∩ H.chkEmb (colP κ)) = K.chkEmb s₀ := SetModel.ext fun z => by
    rw [E.mem_map, K.chkEmb.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
      obtain ⟨p, hp, rfl⟩ := H.chkEmb.mem_map.1 hx2
      exact ⟨_, (hs₀ _).2 ⟨p, H₀.mem_of_subset H hsub hp (H.chk_mem_gen.1 hx1), rfl⟩, hE p⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp, rfl⟩ := (hs₀ x).1 hx
      exact ⟨H.chkEmb p, mem_inter.2 ⟨H.chk_mem_gen.2 (hsub p hp), H.chkEmb.mem_iff.2 (H₀.mem_P hp)⟩, (hE p).symm⟩
  refine ⟨H, hqH, ?_, fun {A T₀ T₁ α} hT' x hx => ?_⟩
  · unfold Phi
    rw [← E.inBad_iff hEO (H.chkEmb.mem_omega_iff.2 hm), ← K.chkEmb.inBad_iff hKO (J.chkEmb.mem_omega_iff.2 hm), hR, H.map_uBs_eq J hW hE hH hJ,
      map_ext_eq hH hJ hE hT, hE, hE, E.map_rdn, hf, hE, ← K.chkEmb.map_rdn]
  · obtain ⟨x', h3, h4⟩ := hJ.exists_real (mem_Rl.1 hx)
    have key : ∀ {T}, IsTreeOn T α → (x' ∈ proj (H.chkEmb T) (H.chkEmb α) ↔ x ∈ proj (J.chkEmb T) (J.chkEmb α)) := fun hT => by
      rw [← E.mem_proj_iff (H.chkEmb.isTreeOn hT), ← K.chkEmb.mem_proj_iff (J.chkEmb.isTreeOn hT), hE, hE, h3]
    rw [← key hT'.tree₀, ← key hT'.tree₁, hT'.generic H, mem_sdiff, mem_Rl]
    exact (em _).elim .inr fun h5 => .inl ⟨h4, h5⟩

/-! ### The generic filter of `V[J]` -/

/-- An upward closed set of pairwise compatible conditions that meets every dense set of `V` is a generic filter. -/
theorem exists_generic_of_compat {ℙ : ForcingNotion V} {G : Set V} (hG : ∀ p, p ∈ G → p ∈ ℙ.P) (hup : ∀ p q, p ∈ G → Le ℙ.P ℙ.R p q → q ∈ G)
    (hc : ∀ p q, p ∈ G → q ∈ G → ∃ r, Le ℙ.P ℙ.R r p ∧ Le ℙ.P ℙ.R r q) (hm : ∀ D : V, (∀ p, p ∈ ℙ.P → ∃ d, d ∈ D ∧ Le ℙ.P ℙ.R d p) → ∃ d, d ∈ D ∧ d ∈ G) :
    ∃ H : Generic ℙ, ∀ p, p ∈ H ↔ p ∈ G := by
  refine ⟨⟨G, hG _, hup _ _, fun {p q} hp hq => ?_, hm⟩, fun p => Iff.rfl⟩
  have hD : ∀ r, r ∈ sep ℙ.P (fun r => (Le ℙ.P ℙ.R r p ∧ Le ℙ.P ℙ.R r q) ∨ (∀ t, Le ℙ.P ℙ.R t r → ¬ Le ℙ.P ℙ.R t p) ∨ ∀ t, Le ℙ.P ℙ.R t r → ¬ Le ℙ.P ℙ.R t q) ↔
      r ∈ ℙ.P ∧ ((Le ℙ.P ℙ.R r p ∧ Le ℙ.P ℙ.R r q) ∨ (∀ t, Le ℙ.P ℙ.R t r → ¬ Le ℙ.P ℙ.R t p) ∨ ∀ t, Le ℙ.P ℙ.R t r → ¬ Le ℙ.P ℙ.R t q) := fun r => mem_sep
  obtain ⟨d, hd, hdG⟩ := hm _ fun r hr => by
    by_cases h1 : ∃ t, Le ℙ.P ℙ.R t r ∧ Le ℙ.P ℙ.R t p
    · obtain ⟨t, htr, htp⟩ := h1
      by_cases h2 : ∃ w, Le ℙ.P ℙ.R w t ∧ Le ℙ.P ℙ.R w q
      · obtain ⟨w, hwt, hwq⟩ := h2
        exact ⟨w, (hD w).2 ⟨hwt.1, .inl ⟨ℙ.isPoset.trans hwt htp, hwq⟩⟩, ℙ.isPoset.trans hwt htr⟩
      · exact ⟨t, (hD t).2 ⟨htr.1, .inr (.inr fun w h3 h4 => h2 ⟨w, h3, h4⟩)⟩, htr⟩
    · exact ⟨r, (hD r).2 ⟨hr, .inr (.inl fun w h3 h4 => h1 ⟨w, h3, h4⟩)⟩, ℙ.isPoset.refl hr⟩
  rcases ((hD d).1 hd).2 with h1 | h1 | h1
  · exact ⟨d, hdG, h1⟩
  · obtain ⟨t, h2, h3⟩ := hc d p hdG hp; exact (h1 t h2 h3).elim
  · obtain ⟨t, h2, h3⟩ := hc d q hdG hq; exact (h1 t h2 h3).elim

theorem colP_subset_Vs (h : IsInacc κ) : colP κ ⊆ Vs κ := fun p hp => by
  have hκ : IsLim κ := h.1.1
  refine fins_subset_Vs hκ p (fins_mono (fun z hz => ?_) p (mem_colP.1 hp).1)
  obtain ⟨w, β, hw, hβ, rfl⟩ := mem_prod.1 hz
  obtain ⟨α, k, hα, hk, rfl⟩ := mem_prod.1 hw
  exact opair_mem_Vs hκ (opair_mem_Vs hκ (ord_mem_Vs hκ hα) (ord_mem_Vs hκ (hκ.1.1 _ h.2.1 k hk))) (ord_mem_Vs hκ hβ)

/-- Let `κ` be inaccessible, let `a` be the element of the ultrapower whose image is `j''V_κ`, and `g` a filter on `j(Col(ω, <κ))` that is generic over `a`. Then the conditions `s` with `j(s) ∈ g` form a generic
filter on `Col(ω, <κ)`. -/
theorem exists_generic_of_cGen (hκ : IsInacc κ) (J : Generic (towerQ δ hl)) {π : (J.uf (.countable hl)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hl) π) {a g : (J.uf (.countable hl)).Ult}
    (ha : ∀ z, z ∈ π a ↔ ∃ y, y ∈ Vs κ ∧ z = π ((J.uf (.countable hl)).j y)) (hg : IsFilt ((J.uf (.countable hl)).j (colP κ)) ((J.uf (.countable hl)).j (colR κ)) g)
    (hgen : CGen ((J.uf (.countable hl)).j (colP κ)) ((J.uf (.countable hl)).j (colR κ)) a g) :
    ∃ H : Generic (levyCol κ), ∀ s, s ∈ H ↔ s ∈ colP κ ∧ (J.uf (.countable hl)).j s ∈ g := by
  set j := (J.uf (.countable hl)).j with hj
  have hl' : IsLim κ := hκ.1.1
  have hjm : ∀ x y : V, j x ∈ j y ↔ x ∈ y := fun x y => up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) (J.uf (.countable hl)) ![x, y]
  refine exists_generic_of_compat (ℙ := levyCol κ) (G := {s | s ∈ colP κ ∧ j s ∈ g}) (fun p hp => hp.1) (fun p q hp hpq => ⟨hpq.2.1, ?_⟩) (fun p q hp hq => ?_) fun D hD => ?_
  · exact hg.2.2.1 _ _ hp.2 ((up_j_iff (P := fun _ c => Le (c 0) (c 1) (c 2) (c 3)) (by unfold Le; prove_up) (J.uf (.countable hl)) ![colP κ, colR κ, p, q]).2 hpq)
  · obtain ⟨r, -, h1, h2⟩ := hg.2.2.2 _ _ hp.2 hq.2
    exact (up_j_iff (P := fun _ c => ∃ r, Le (c 0) (c 1) r (c 2) ∧ Le (c 0) (c 1) r (c 3)) (by unfold Le; prove_up) (J.uf (.countable hl)) ![colP κ, colR κ, p, q]).1 ⟨r, h1, h2⟩
  · obtain ⟨γ, hγ, h1⟩ := hκ.exists_closure_point (Q := fun q _ => q ∈ D) (by prove_def)
    have hγκ : γ ⊆ κ := hl'.1.1 γ hγ
    have hE : D ∩ colP γ ∈ Vs κ := hκ.smallCard.mem_Vs (SmallCard.subset (fun z hz => (mem_inter.1 hz).2) (hκ.sizeLt_colP hγ)) fun z hz => colP_subset_Vs hκ z (colP_mono hγκ z (mem_inter.1 hz).2)
    have hEP : D ∩ colP γ ⊆ colP κ := fun z hz => colP_mono hγκ z (mem_inter.1 hz).2
    have hEd : ∀ q, q ∈ colP κ → ∃ d, d ∈ D ∩ colP γ ∧ ∃ r, Le (colP κ) (colR κ) r q ∧ Le (colP κ) (colR κ) r d := fun q hq => by
      have h2 := inter_colS_mem hq γ
      obtain ⟨d, hd, hdq⟩ := hD _ (colP_mono hγκ _ h2)
      obtain ⟨e, he, h3, h4⟩ := h1 _ h2 ∅ empty_mem_omega ⟨d, hdq.1, (le_colR.1 hdq).2.2, hd⟩
      have h5 := union_mem_colP (hl'.1.mem hγ) hγκ he (Subset.refl _) hq h3
      exact ⟨e, mem_inter.2 ⟨h4, he⟩, e ∪ q, le_colR.2 ⟨h5, hq, fun z hz => mem_union.2 (.inr hz)⟩, le_colR.2 ⟨h5, colP_mono hγκ _ he, fun z hz => mem_union.2 (.inl hz)⟩⟩
    obtain ⟨d', h2, h3, h4⟩ := hgen (j (D ∩ colP γ)) ((hπ.mem_iff _ _).1 ((ha _).2 ⟨_, hE, rfl⟩))
      ((up_j_iff (P := fun _ c => c 0 ⊆ c 1) (by prove_up) (J.uf (.countable hl)) ![D ∩ colP γ, colP κ]).2 hEP)
      ((up_j_iff (P := fun _ c => ∀ q, q ∈ c 1 → ∃ d, d ∈ c 0 ∧ ∃ r, Le (c 1) (c 2) r q ∧ Le (c 1) (c 2) r d) (by unfold Le; prove_up) (J.uf (.countable hl)) ![D ∩ colP γ, colP κ, colR κ]).2 hEd)
    obtain ⟨d, -, h5⟩ := (ha _).1 ((hπ.mem_iff _ _).2 h3)
    rw [← hπ.emb_apply, ← hπ.emb_apply, hπ.emb.eq_iff] at h5
    subst h5
    have h6 := (hjm _ _).1 h2
    exact ⟨d, (mem_inter.1 h6).1, hEP d h6, h4⟩

/-- For a filter `g` of the ultrapower that gives a real, and a generic filter `H = {s : j(s) ∈ g}`, the real of `j(τ)` and `g` is the real of `τ` and `H`. -/
theorem π_rdn_eq {ℙ : ForcingNotion V} (J : Generic (towerQ δ hl)) {π : (J.uf (.countable hl)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hl) π) {g : (J.uf (.countable hl)).Ult} {τ : V}
    (hg : g ∈ spc ((J.uf (.countable hl)).j ℙ.P) ((J.uf (.countable hl)).j ℙ.R) ((J.uf (.countable hl)).j τ)) (H : Generic ℙ)
    (hH : ∀ s, s ∈ H ↔ s ∈ ℙ.P ∧ (J.uf (.countable hl)).j s ∈ g) {s₀ : J.Ext} (hs₀ : ∀ x, x ∈ s₀ ↔ ∃ q, q ∈ H ∧ x = J.chkEmb q) :
    π (rdn ((J.uf (.countable hl)).j τ) g) = rdn (J.chkEmb τ) s₀ := by
  set j := (J.uf (.countable hl)).j with hj
  obtain ⟨hgF, hgR⟩ := mem_spc.1 hg
  have hjm : ∀ x y : V, j x ∈ j y ↔ x ∈ y := fun x y => up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) (J.uf (.countable hl)) ![x, y]
  have hjp : ∀ x y : V, j (opair x y) = opair (j x) (j y) := fun x y => (up_j_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_up) (J.uf (.countable hl)) ![opair x y, x, y]).2 rfl
  have h1 : IsFunc (π (rdn (j τ) g)) omega omega := hπ.emb.isReal_iff.2 hgR
  have hjO : ∀ {k : V}, k ∈ (omega : V) → j k ∈ (omega : (J.uf (.countable hl)).Ult) := fun {k} hk => (up_j_iff (P := fun _ c => c 0 ∈ omega) (by prove_up) (J.uf (.countable hl)) ![k]).2 hk
  have hOex : ∀ {n}, n ∈ (omega : J.Ext) → ∃ k, k ∈ (omega : V) ∧ n = J.chkEmb k := fun hn => J.chkEmb.exists_omega hn
  -- a condition of `H` below a condition with a value of `τ`
  have h2 : ∀ {k m q : V}, k ∈ (omega : V) → m ∈ (omega : V) → q ∈ H → opair q (opair k m) ∈ τ → opair (J.chkEmb k) (J.chkEmb m) ∈ π (rdn (j τ) g) := fun {k m q} hk hm hq h => by
    rw [← hπ.j_omega hk, ← hπ.j_omega hm, ← hπ.emb_apply, ← hπ.emb_apply, ← hπ.emb_apply, ← hπ.emb.map_opair, hπ.emb.mem_iff]
    exact opair_mem_rdn.2 ⟨⟨hjO hk, hjO hm⟩, j q, ((hH q).1 hq).2, by rw [← hjp, ← hjp]; exact (hjm _ _).2 h⟩
  have h3 : ∀ k, k ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ ∃ q, q ∈ H ∧ opair q (opair k m) ∈ τ := fun k hk => by
    obtain ⟨q, hq, h4⟩ := H.meets' (D := fun q => (∃ m, m ∈ (omega : V) ∧ ∃ q', Le ℙ.P ℙ.R q q' ∧ opair q' (opair k m) ∈ τ) ∨
        ∀ r m q', m ∈ (omega : V) → Le ℙ.P ℙ.R r q → Le ℙ.P ℙ.R r q' → opair q' (opair k m) ∉ τ) (by prove_def) fun p hp => by
      by_cases h4 : ∃ r m q', m ∈ (omega : V) ∧ Le ℙ.P ℙ.R r p ∧ Le ℙ.P ℙ.R r q' ∧ opair q' (opair k m) ∈ τ
      · obtain ⟨r, m, q', hm, h5, h6, h7⟩ := h4
        exact ⟨r, h5, .inl ⟨m, hm, q', h6, h7⟩⟩
      · exact ⟨p, ℙ.isPoset.refl hp, .inr fun r m q' hm h5 h6 h7 => h4 ⟨r, m, q', hm, h5, h6, h7⟩⟩
    rcases h4 with ⟨m, hm, q', h5, h6⟩ | h4
    · exact ⟨m, hm, q', H.up hq h5, h6⟩
    · exfalso
      obtain ⟨⟨-, hm⟩, q', hq', h5⟩ := opair_mem_rdn.1 (hgR.opair_app_mem (hjO hk))
      obtain ⟨r, -, h6, h7⟩ := hgF.2.2.2 _ _ ((hH q).1 hq).2 hq'
      exact (up_j_iff (P := fun A c => ∀ r m q' : A, m ∈ (omega : A) → Le (c 0) (c 1) r (c 2) → Le (c 0) (c 1) r q' → opair q' (opair (c 3) m) ∉ c 4) (by unfold Le; prove_up) (J.uf (.countable hl)) ![ℙ.P, ℙ.R, q, k, τ]).2
        h4 r _ q' hm h6 h7 h5
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨k', m', hk', hm', rfl⟩ := mem_prod.1 (h1.1 z hz)
    obtain ⟨k, hk, rfl⟩ := hOex hk'
    obtain ⟨m, hm, q, hq, h4⟩ := h3 k hk
    obtain ⟨b, -, hb⟩ := h1.2 _ hk'
    have h5 := (hb _ hz).trans (hb _ (h2 hk hm hq h4)).symm
    rw [h5]
    exact opair_mem_rdn.2 ⟨⟨hk', h5 ▸ hm'⟩, _, (hs₀ _).2 ⟨q, hq, rfl⟩, by rw [← J.chkEmb.map_opair, ← J.chkEmb.map_opair, J.chkEmb.mem_iff]; exact h4⟩
  · obtain ⟨k', m', hk', hm', rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨-, q', hq', h4⟩ := opair_mem_rdn.1 hz
    obtain ⟨k, hk, rfl⟩ := hOex hk'
    obtain ⟨m, hm, rfl⟩ := hOex hm'
    obtain ⟨q, hq, rfl⟩ := (hs₀ _).1 hq'
    rw [← J.chkEmb.map_opair, ← J.chkEmb.map_opair, J.chkEmb.mem_iff] at h4
    exact h2 hk hm hq h4

/-- Let `T` be a set of filters on `Col(ω, <κ)` such that the countable sets over which an element of `T` is generic form a stationary set. For some generic filter `J` on the countable tower there
is `g ∈ j(T)` such that the conditions `s` with `j(s) ∈ g` form a generic filter `H₀ ∈ V[J]`. -/
theorem exists_filter [Countable V] (hS : HasStrongEmb δ) (hl : IsLim δ) (hκ : IsInacc κ) (hκδ : κ ∈ δ) {τ T : V} (hT : T ⊆ spc (colP κ) (colR κ) τ) (hs : IsStat (genSet κ T))
    (hU : sUnion (genSet κ T) = Vs κ) : ∃ (J : Generic (towerQ δ hl)) (π : (J.uf (.countable hl)).Ult → J.Ext) (_ : J.IsCollapse (.countable hl) π) (g : (J.uf (.countable hl)).Ult)
      (H₀ : Generic (levyCol κ)) (s₀ : J.Ext), g ∈ (J.uf (.countable hl)).j T ∧ (∀ s, s ∈ H₀ ↔ s ∈ colP κ ∧ (J.uf (.countable hl)).j s ∈ g) ∧ (∀ x, x ∈ s₀ ↔ ∃ q, q ∈ H₀ ∧ x = J.chkEmb q) ∧
      IsFilt ((J.uf (.countable hl)).j (colP κ)) ((J.uf (.countable hl)).j (colR κ)) g ∧ π (rdn ((J.uf (.countable hl)).j τ) g) = rdn (J.chkEmb τ) s₀ := by
  have hSδ : genSet κ T ∈ condQ δ := mem_condQ.2 ⟨isTrans_mem_Vs hl (fun c hc => mem_power.2 (mem_genSet.1 hc).1) (power_mem_Vs hl (Vs_mem_Vs hl hκδ)), hs, fun x hx => (mem_genSet.1 hx).2.1⟩
  obtain ⟨J, hSJ⟩ := exists_generic (towerQ δ hl) hSδ
  obtain ⟨π, hπ⟩ := Generic.exists_isCollapse hl hS J
  obtain ⟨a, haS, ha⟩ := hπ.exists_image hSJ
  rw [hU] at ha
  obtain ⟨g, hgT, hgC⟩ := (up_j_iff (P := fun _ c => ∀ x, x ∈ c 0 → ∃ g, g ∈ c 1 ∧ CGen (c 2) (c 3) x g) (by unfold CGen Le; prove_up) (J.uf (.countable hl)) ![genSet κ T, T, colP κ, colR κ]).2
    (fun x hx => (mem_genSet.1 hx).2.2) a haS
  have hg : g ∈ spc ((J.uf (.countable hl)).j (colP κ)) ((J.uf (.countable hl)).j (colR κ)) ((J.uf (.countable hl)).j τ) :=
    (up_j_iff (P := fun _ c => c 0 ⊆ spc (c 1) (c 2) (c 3)) (by prove_up) (J.uf (.countable hl)) ![T, colP κ, colR κ, τ]).2 hT g hgT
  have hgF := (mem_spc.1 hg).1
  obtain ⟨H₀, hH₀⟩ := exists_generic_of_cGen hκ J hπ ha hgF hgC
  obtain ⟨cm, -, hcm⟩ := hπ.exists_jmap (colP κ)
  have hs₀ : ∀ x, x ∈ sep (J.chkEmb (colP κ)) (fun x => app cm x ∈ π g) ↔ ∃ q, q ∈ H₀ ∧ x = J.chkEmb q := fun x => by
    rw [mem_sep, J.chkEmb.mem_map]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, h⟩
      rw [hcm q hq, hπ.mem_iff] at h
      exact ⟨q, (hH₀ q).2 ⟨hq, h⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨h1, h2⟩ := (hH₀ q).1 hq
      exact ⟨⟨q, h1, rfl⟩, by rw [hcm q h1, hπ.mem_iff]; exact h2⟩
  exact ⟨J, π, hπ, g, H₀, _, hgT, hH₀, hs₀, hgF, π_rdn_eq (ℙ := levyCol κ) J hπ hg H₀ hH₀ hs₀⟩

/-- Membership in the image of the counterexample is membership in the counterexample of `V[J]`, by Tower Sealing. -/
theorem mem_j_iff_inBad (hS : HasStrongEmb δ) {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hl) π)
    (hTS : π ((J.uf (.countable hl)).j (uBs V)) = uBs J.Ext) {A c m B₁ : V} (hc : c ∈ Vs (omega : V)) (hm : m ∈ (omega : V)) (hB₁ : ∀ y, y ∈ B₁ ↔ InBad (Rl V) (uBs V) A c m y)
    (y : (J.uf (.countable hl)).Ult) : y ∈ (J.uf (.countable hl)).j B₁ ↔ InBad (Rl J.Ext) (uBs J.Ext) (π ((J.uf (.countable hl)).j A)) (J.chkEmb c) (J.chkEmb m) (π y) := by
  have hU : UP.{u} fun _ (d : Fin 6 → _) => ∀ y, y ∈ d 0 ↔ InBad (d 1) (d 2) (d 3) (d 4) (d 5) y := by prove_up
  have hO : UP.{u} fun M (d : Fin 1 → M) => d 0 ∈ (omega : M) := by prove_up
  have h5 := (up_j_iff hU (J.uf (.countable hl)) ![B₁, Rl V, uBs V, A, c, m]).2 hB₁ y
  have hjm := (up_j_iff hO (J.uf (.countable hl)) ![m]).2 hm
  refine h5.trans ((hπ.emb.inBad_iff hπ.exists_eq_of_isOrd hjm).symm.trans ?_)
  rw [← hTS, ← hπ.j_Rl hS, ← hπ.j_Vs_omega hc, ← hπ.j_omega hm]
  exact Iff.rfl

/-- Let `B₁` be the counterexample with the parameters `A`, `c`, `m`, and `Tr` trees for `A`. The real of `j(τ)` and `g` belongs to `j(B₁)` if and only if the corresponding statement is true in
an extension by a generic filter on `Col(ω, <δ)` that contains a given condition `q` with `q ↾ κ ∈ H₀`. -/
theorem exists_levyCol_phi_iff [Countable V] (hδ : IsSupercompact δ) (hW : ManyWoodin V) {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hl) π)
    (hTS : π ((J.uf (.countable hl)).j (uBs V)) = uBs J.Ext) (hκ : κ ∈ δ) {H₀ : Generic (levyCol κ)} {s₀ : J.Ext} (hs₀ : ∀ x, x ∈ s₀ ↔ ∃ q, q ∈ H₀ ∧ x = J.chkEmb q)
    {A N c m τ Tr B₁ : V} (hN : N ∈ (omega : V)) (hA : IsFunc A N (uBs V)) (hc : c ∈ Vs (omega : V)) (hm : m ∈ (omega : V)) (hB₁ : ∀ y, y ∈ B₁ ↔ InBad (Rl V) (uBs V) A c m y)
    (hTr : ∀ i, i ∈ N → IsCompl (levyCol δ) (app A i) (pfst (pfst (app Tr i))) (psnd (app Tr i)) (psnd (pfst (app Tr i)))) {y : (J.uf (.countable hl)).Ult} (hy : π y = rdn (J.chkEmb τ) s₀)
    {q : V} (hq : q ∈ colP δ) (hqH : q ∩ colS κ ∈ H₀) : ∃ H : Generic (levyCol δ), q ∈ H ∧
      (Phi (H.chkEmb Tr) (H.chkEmb N) (H.chkEmb c) (H.chkEmb m) (H.chkEmb τ) H.gen (H.chkEmb (colP κ)) ↔ y ∈ (J.uf (.countable hl)).j B₁) := by
  have hS : HasStrongEmb δ := hδ.isWoodin.hasStrongEmb
  obtain ⟨H, hqH, h1, h2⟩ := exists_levyCol_phi hδ hW J hκ H₀ hs₀ (c := c) (m := m) (τ := τ) hm (fun k hk => (hTr k hk).tree₀) hq hqH
  refine ⟨H, hqH, h1.trans ?_⟩
  have h3 : π ((J.uf (.countable hl)).j A) = ext (J.chkEmb Tr) (J.chkEmb N) := hπ.j_fin hN hA (isFn_lam _) fun i hi => by
    have h4 := hTr i hi
    rw [hπ.j_eq_proj (hπ.j_Rl hS) h4.tree₀ h4.tree₁ h4.proj₀ h4.proj₁ (h2 h4), app_map_ext J.chkEmb hi]
  rw [mem_j_iff_inBad hS hπ hTS hc hm hB₁, h3, hy]

/-! ### Sealing in the universe -/

/-- **Sealing in the universe from Tower Sealing.** Let `δ` be supercompact, let there be a proper class of Woodin cardinals, and let `j(Γ^∞) = Γ^∞` of `V[J]` for each generic filter `J` on
the countable tower at `δ`. Then `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)`. -/
theorem sealed_of_towerSealing [Countable V] (hδ : IsSupercompact δ) (hW : ManyWoodin V) (hl : IsLim δ)
    (hTS : ∀ (J : Generic (towerQ δ hl)) (π : (J.uf (.countable hl)).Ult → J.Ext), J.IsCollapse (.countable hl) π → π ((J.uf (.countable hl)).j (uBs V)) = uBs J.Ext) : Sealed V := by
  intro B
  refine ⟨fun hB => ⟨inL_of_isUB hB, hB.1⟩, fun ⟨hB, hBR⟩ => ?_⟩
  by_contra hBU
  -- the least counterexample, with a code
  obtain ⟨N, hN, A, c, m, hA, hc, hm, hB'⟩ := exists_inBad isCodeBase_uBs hB hBR fun h => hBU (mem_uBs.1 h)
  have hmR : ∀ y, InBad (Rl V) (uBs V) A c m y → y ∈ Rl V := fun y ⟨θ, ζ, h1, h2⟩ => h1.2.1.2.1 y h2
  let B₁ : V := sep (Rl V) fun y => InBad (Rl V) (uBs V) A c m y
  have hB₁ : ∀ y, y ∈ B₁ ↔ InBad (Rl V) (uBs V) A c m y := fun y => (mem_sep).trans (and_iff_right_of_imp (hmR y))
  obtain ⟨hB₁R, hB₁U⟩ := hB' B₁ hB₁
  obtain ⟨κ, τ, hκδ, hκ, hτ, hF⟩ := hδ.exists_failBP hW hB₁R fun h => hB₁U (mem_uBs.2 h)
  have hlκ : IsLim κ := hκ.1.1
  have hκδ' : κ ⊆ δ := hl.1.1 κ hκδ
  have hPκ : colP κ ⊆ colP δ := colP_mono hκδ'
  -- trees for the parameters
  obtain ⟨Tr, -, hTr⟩ := exists_fn (R := fun i t => IsCompl (levyCol δ) (app A i) (pfst (pfst t)) (psnd t) (psnd (pfst t))) N (fun i hi => by
    obtain ⟨T₀, T₁, α, h⟩ := (mem_uBs.1 (hA.app_mem hi)).exists_isCompl (levyCol δ)
    exact ⟨opair (opair T₀ α) T₁, by simpa using h⟩) (by
    have a0 : DT fun c : Fin 2 → V => app A (c 0) := by prove_def
    have a1 : DT fun c : Fin 2 → V => pfst (pfst (c 1)) := by prove_def
    have a2 : DT fun c : Fin 2 → V => psnd (c 1) := by prove_def
    have a3 : DT fun c : Fin 2 → V => psnd (pfst (c 1)) := by prove_def
    exact (DP.isCompl (levyCol δ)).subst (t := ![fun c => app A (c 0), fun c => pfst (pfst (c 1)), fun c => psnd (c 1), fun c => psnd (pfst (c 1))]) fun i => by
      fin_cases i; exacts [a0, a1, a2, a3])
  -- the statement that the real of `τ` belongs to the counterexample, in extensions by `Col(ω, <δ)`
  let v : Fin 7 → V := ![chk Tr, chk N, chk c, chk m, chk τ, genN (colP δ), chk (colP κ)]
  let Φ : Generic (levyCol δ) → Prop := fun H => Phi (H.chkEmb Tr) (H.chkEmb N) (H.chkEmb c) (H.chkEmb m) (H.chkEmb τ) H.gen (H.chkEmb (colP κ))
  have hv : ∀ {n : ℕ} (i : Fin 7), DT fun _ : Fin n → V => v i := fun i => .const _
  have hdef : ∀ {Q : ∀ M : ZModel.{u}, (Fin 7 → M) → Prop}, UP.{u} Q → DP fun c : Fin 1 → V => c 0 ∈ colP δ ∧ ∀ H : Generic (levyCol δ), c 0 ∈ H → Q ⟨H.Ext⟩ fun i => H.val (v i) := fun hQ =>
    (hQ.forced (levyCol δ)).subst (t := Fin.cons (fun c => c 0) fun i _ => v i) fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact .var 0
      · exact .const _
  let Fp : V → Prop := fun s => s ∈ colP δ ∧ ∀ H : Generic (levyCol δ), s ∈ H → Φ H
  let Fn : V → Prop := fun s => s ∈ colP δ ∧ ∀ H : Generic (levyCol δ), s ∈ H → ¬ Φ H
  have hFp : DP fun c : Fin 1 → V => Fp (c 0) := hdef UP.phi
  have hFn : DP fun c : Fin 1 → V => Fn (c 0) := hdef UP.phi.not
  have hFn' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => Fn (f c) := fun hf => DP.comp₁ hFn hf
  let O : V := sep (colP κ) Fp
  let O' : V := sep (colP κ) fun s => ∃ q, q ∈ colP δ ∧ q ∩ colS κ = s ∧ Fn q
  have hO : ∀ s, s ∈ O ↔ s ∈ colP κ ∧ Fp s := fun s => mem_sep hFp
  have hO' : ∀ s, s ∈ O' ↔ s ∈ colP κ ∧ ∃ q, q ∈ colP δ ∧ q ∩ colS κ = s ∧ Fn q := fun s => mem_sep (by prove_def)
  have hdense : ∀ p, p ∈ colP κ → ∃ s, (s ∈ O ∨ s ∈ O') ∧ Le (colP κ) (colR κ) s p := fun p hp => by
    by_cases h1 : p ∈ O
    · exact ⟨p, .inl h1, (levyCol κ).isPoset.refl hp⟩
    · have h2 : ∃ H : Generic (levyCol δ), p ∈ H ∧ ¬ Φ H := by
        by_contra h3
        push Not at h3
        exact h1 ((hO p).2 ⟨hp, hPκ p hp, h3⟩)
      obtain ⟨H, hpH, hH⟩ := h2
      obtain ⟨q, hq, h3⟩ := UP.phi.not.exists_forced H v hH
      obtain ⟨r, hr, hrp, hrq⟩ := H.dir hpH hq
      have hrδ : r ∈ colP δ := H.mem_P hr
      refine ⟨r ∩ colS κ, .inr ((hO' _).2 ⟨inter_colS_mem hrδ κ, r, hrδ, rfl, hrδ, fun K hK => h3 K (K.up hK hrq)⟩), le_colR.2 ⟨inter_colS_mem hrδ κ, hp, fun z hz => ?_⟩⟩
      exact mem_inter.2 ⟨(le_colR.1 hrp).2.2 z hz, colP_subset hp hz⟩
  have hinc : ∀ s, s ∈ O → ∀ s', s' ∈ O' → ¬ ∃ r, Le (colP κ) (colR κ) r s ∧ Le (colP κ) (colR κ) r s' := fun s hs s' hs' ⟨r, h1, h2⟩ => by
    obtain ⟨-, hsF⟩ := (hO s).1 hs
    obtain ⟨-, q, hq, h3, h4⟩ := (hO' s').1 hs'
    obtain ⟨hr, -, hsr⟩ := le_colR.1 h1
    have h5 := union_mem_colP hlκ.1 hκδ' hr (Subset.refl _) hq (h3 ▸ (le_colR.1 h2).2.2)
    obtain ⟨H, hH⟩ := exists_generic (levyCol δ) h5
    exact h4.2 H (H.up hH (le_colR.2 ⟨h5, hq, fun z hz => mem_union.2 (.inr hz)⟩))
      (hsF.2 H (H.up hH (le_colR.2 ⟨h5, hsF.1, fun z hz => mem_union.2 (.inl (hsr z hz))⟩)))
  -- the filters for which the open set of `O` is wrong
  let U₀ : V := sep (spc (colP κ) (colR κ) τ) fun g => ∃ s, s ∈ g ∧ s ∈ O
  have hU₀ : ∀ g, g ∈ U₀ ↔ g ∈ spc (colP κ) (colR κ) τ ∧ ∃ s, s ∈ g ∧ s ∈ O := fun g => mem_sep
  let T : V := sep (spc (colP κ) (colR κ) τ) fun g => ¬ (rdn τ g ∈ B₁ ↔ ∃ s, s ∈ g ∧ s ∈ O)
  have hT : ∀ g, g ∈ T ↔ g ∈ spc (colP κ) (colR κ) τ ∧ ¬ (rdn τ g ∈ B₁ ↔ ∃ s, s ∈ g ∧ s ∈ O) := fun g => mem_sep
  obtain ⟨hSs, hSU⟩ := isStat_genSet hκ (τ := τ) (T := T) (fun g hg => ((hT g).1 hg).1) fun N' hN' => by
    by_contra hcon
    push Not at hcon
    refine hF ⟨U₀, N', mem_opn.2 ⟨fun g hg => ((hU₀ g).1 hg).1, fun g hg => ?_⟩, hN', fun g hg hgN => ?_⟩
    · obtain ⟨-, s, hs, hsO⟩ := (hU₀ g).1 hg
      exact ⟨s, hs, fun h hh hsh => (hU₀ h).2 ⟨hh, s, hsh, hsO⟩⟩
    · by_contra h1
      obtain ⟨k, hk, h2⟩ := hcon g ((hT g).2 ⟨hg, fun h => h1 (h.trans ⟨fun h3 => (hU₀ g).2 ⟨hg, h3⟩, fun h3 => ((hU₀ g).1 h3).2⟩)⟩)
      exact hgN k hk h2
  -- a generic filter `J` on the tower, `g ∈ j(T)`, and the generic filter `H₀ = {s : j(s) ∈ g}`
  obtain ⟨J, π, hπ, g, H₀, s₀, hgT, hH₀, hs₀, hgF, hreal⟩ := exists_filter hδ.isWoodin.hasStrongEmb hl hκ hκδ (fun g hg => ((hT g).1 hg).1) hSs hSU
  have hg : ¬ (rdn ((J.uf (.countable hl)).j τ) g ∈ (J.uf (.countable hl)).j B₁ ↔ ∃ s, s ∈ g ∧ s ∈ (J.uf (.countable hl)).j O) :=
    (up_j_iff (P := fun _ c => ∀ g, g ∈ c 0 → ¬ (rdn (c 1) g ∈ c 2 ↔ ∃ s, s ∈ g ∧ s ∈ c 3)) (by prove_up) (J.uf (.countable hl)) ![T, τ, B₁, O]).2 (fun g hg => ((hT g).1 hg).2) g hgT
  have key : ∀ q, q ∈ colP δ → q ∩ colS κ ∈ H₀ → ∃ H : Generic (levyCol δ), q ∈ H ∧ (Φ H ↔ rdn ((J.uf (.countable hl)).j τ) g ∈ (J.uf (.countable hl)).j B₁) := fun q hq hqH =>
    exists_levyCol_phi_iff hδ hW hπ (hTS J π hπ) hκδ hs₀ hN hA hc hm hB₁ hTr hreal hq hqH
  -- the filter `H₀` decides the statement
  obtain ⟨t, htH, ht⟩ := H₀.meets' (D := fun s => s ∈ O ∨ s ∈ O') (by prove_def) fun p hp => let ⟨s, h1, h2⟩ := hdense p hp; ⟨s, h2, h1⟩
  obtain ⟨htκ, htg⟩ := (hH₀ t).1 htH
  have hjmem : ∀ x y : V, x ∈ y → (J.uf (.countable hl)).j x ∈ (J.uf (.countable hl)).j y := fun x y h => (up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) (J.uf (.countable hl)) ![x, y]).2 h
  rcases ht with ht | ht
  · obtain ⟨-, h6⟩ := (hO t).1 ht
    obtain ⟨H, htH', h7⟩ := key t h6.1 (by rwa [show t ∩ colS κ = t from SetModel.ext fun z => ⟨fun hz => (mem_inter.1 hz).1, fun hz => mem_inter.2 ⟨hz, colP_subset htκ hz⟩⟩])
    exact hg ⟨fun _ => ⟨(J.uf (.countable hl)).j t, htg, hjmem _ _ ht⟩, fun _ => h7.1 (h6.2 H htH')⟩
  · obtain ⟨-, q, hq, h6, h8⟩ := (hO' t).1 ht
    obtain ⟨H, hqH, h7⟩ := key q hq (h6 ▸ htH)
    refine hg ⟨fun h => (h8.2 H hqH (h7.2 h)).elim, fun ⟨s, hs, hsO⟩ => ?_⟩
    obtain ⟨r, -, h9, h10⟩ := hgF.2.2.2 _ _ hs htg
    exact ((up_j_iff (P := fun _ c => ∀ s, s ∈ c 0 → ∀ s', s' ∈ c 1 → ¬ ∃ r, Le (c 2) (c 3) r s ∧ Le (c 2) (c 3) r s') (by unfold Le; prove_up) (J.uf (.countable hl)) ![O, O', colP κ, colR κ]).2
      hinc s hsO _ (hjmem _ _ ht) ⟨r, h9, h10⟩).elim

/-! ### Sealing in extensions -/

/-- `Γ` is the set of the sets of reals of `L(R, Γ)`, where `R` is taken as the set of the reals. -/
def SealedAt {V : Type u} [L.Structure V] [IsZF V] (R Γ : V) : Prop := ∀ A, A ∈ Γ ↔ InL (opair R Γ) A ∧ A ⊆ R

theorem sealed_iff {V : Type u} [L.Structure V] [IsZF V] : Sealed V ↔ SealedAt (Rl V) (uBs V) :=
  forall_congr' fun A => by rw [mem_uBs]

theorem UP.sealed : UP.{u} fun A (_ : Fin 0 → A) => Sealed A := by
  unfold Sealed InL; prove_up

/-- The equality `Γ = L(R, Γ) ∩ P(R)` is absolute between transitive models with the same ordinals. -/
theorem sealedAt_iff {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)
    (he : ∀ α : U, IsOrd α → ∃ β, e β = α) {R Γ : W} : SealedAt (e R) (e Γ) ↔ SealedAt R Γ := by
  unfold SealedAt
  rw [← e.map_opair]
  constructor
  · intro h A
    have := h (e A)
    rwa [e.mem_iff, e.inL_iff he, e.subset_iff] at this
  · intro h A
    constructor
    · intro hA
      obtain ⟨A, hA', rfl⟩ := e.mem_map.1 hA
      rw [e.inL_iff he, e.subset_iff]; exact (h A).1 hA'
    · rintro ⟨h1, h2⟩
      obtain ⟨A, rfl⟩ := e.exists_of_inL he h1
      rw [e.inL_iff he] at h1
      rw [e.mem_iff]; exact (h A).2 ⟨h1, e.subset_iff.1 h2⟩

/-- **The Weak Sealing Theorem** (Woodin, Theorem 4.9(2)), from Tower Sealing for the countable tower. -/
theorem weakSealing_of_towerSealing (hTS : ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (δ : V) (hl : IsLim δ), IsSupercompact δ → ManyWoodin V →
    ∀ (J : Generic (towerQ δ hl)) (π : (J.uf (.countable hl)).Ult → J.Ext), J.IsCollapse (.countable hl) π → π ((J.uf (.countable hl)).j (uBs V)) = uBs J.Ext) : WeakSealing.{u} := by
  intro V _ _ _ δ hδ hW G hG W _ _ i hi
  have hl : IsLim δ := hδ.isInacc.1.1
  have hS : HasStrongEmb δ := hδ.isWoodin.hasStrongEmb
  have hsup : ∀ ρ, ρ ∈ δ → ∃ η, η ∈ δ ∧ ρ ∈ η ∧ HasStrongEmb η := fun ρ hρ => let ⟨η, h1, h2, h3⟩ := hδ.exists_isWoodin hρ; ⟨η, h1, h2, h3.hasStrongEmb⟩
  have hV : Sealed V := sealed_of_towerSealing hδ hW hl fun J π hπ => hTS V δ hl hδ hW J π hπ
  have key : ∀ G : Generic (levyCol δ), Sealed G.Ext := fun G => by
    by_contra h
    -- a condition that forces the negation, and an extension by the tower that contains it
    obtain ⟨q, hq, h1⟩ := UP.sealed.not.exists_forced G ![] h
    obtain ⟨J, -⟩ := exists_generic (towerQ δ hl) (towerQ δ hl).isPoset.1.choose_spec
    obtain ⟨π, hπ⟩ := Generic.exists_isCollapse hl hS J
    obtain ⟨ℍ, K, H, E, hqH, hE, h2, h3⟩ := J.exists_levyCol hS hsup (G.mem_P hq)
    refine h1 H hqH ?_
    have hJ : EndEmb.Carries J.chkEmb K.chkEmb E := h2
    have hH : EndEmb.Carries H.chkEmb E K.chkEmb := h3
    have hKO : ∀ α : K.Ext, IsOrd α → ∃ β, K.chkEmb β = α := fun α hα => K.exists_eq_chk_of_isOrd hα
    have hEO : ∀ α : K.Ext, IsOrd α → ∃ β, E β = α := fun α hα => by
      obtain ⟨β, rfl⟩ := hKO α hα
      obtain ⟨γ, rfl⟩ := J.exists_eq_chk_of_isOrd (K.chkEmb.isOrd_iff.1 hα)
      exact ⟨_, hE γ⟩
    have hR : E (Rl H.Ext) = K.chkEmb (Rl J.Ext) := SetModel.ext fun z => ⟨EndEmb.map_Rl_subset hH z, EndEmb.map_Rl_subset hJ z⟩
    -- elementarity gives the equality in the ultrapower, and Tower Sealing in `V[J]`
    have h4 := sealed_iff.1 ((up_j_iff UP.sealed (J.uf (.countable hl)) ![]).2 hV)
    have h5 : (J.uf (.countable hl)).j (uBs V) = uBs _ := (up_j_iff (P := fun M c => c 0 = uBs M) (by prove_up) (J.uf (.countable hl)) ![uBs V]).2 rfl
    have h6 : (J.uf (.countable hl)).j (Rl V) = Rl _ := (up_j_iff (P := fun M c => c 0 = Rl M) (by prove_up) (J.uf (.countable hl)) ![Rl V]).2 rfl
    rw [← h5, ← h6, ← sealedAt_iff hπ.emb hπ.exists_eq_of_isOrd, hπ.emb_apply, hπ.emb_apply, hπ.j_Rl hS, hTS V δ hl hδ hW J π hπ] at h4
    -- the reals and the universally Baire sets of `V[J]` and `V[H]` are the same
    rw [← sealedAt_iff K.chkEmb hKO, ← hR, ← H.map_uBs_eq J hW hE hH hJ, sealedAt_iff E hEO] at h4
    exact sealed_iff.2 h4
  have hG' : IsGen (levyCol δ).P (levyCol δ).R G := hG
  obtain ⟨e, -⟩ := IsGenExt.exists_equiv (G := hG'.generic) hi
  obtain ⟨φ, hφ⟩ := UP.sealed.{u}
  have h1 := (realize_equiv e φ (![] : Fin 0 → _)).2 ((hφ ⟨hG'.generic.Ext⟩ ![]).1 (key hG'.generic))
  exact (hφ ⟨W⟩ fun k => e (![] k)).2 h1

end UltimateL.Woodin
