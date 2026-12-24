module

public import UltimateL.Basic.SetTheory.ConstructibleCodes
public import UltimateL.Basic.StationaryTower.ImageOfTrees
public import UltimateL.Basic.StationaryTower.SymmetricExtension
public import UltimateL.Basic.UniversallyBaire.Agreement
public import UltimateL.Basic.UniversallyBaire.CollapseReduction
public import UltimateL.Basic.UniversallyBaire.GenericPoints
public import UltimateL.External.Woodin.Defs

/-!
# Weak Sealing from Tower Sealing
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL.Woodin

open SetModel NameSpace

universe u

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

theorem isBase_uBs : IsBase (Rl V) (uBs V) where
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

/-- The projections of the trees of `Tr i = ⟨⟨T₀, α⟩, T₁⟩`, for `i ∈ N`. -/
noncomputable def ext (Tr N : V) : V := lam N fun i => proj (pfst (pfst (app Tr i))) (psnd (pfst (app Tr i)))

@[defn] protected theorem DT.ext {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => ext (f c) (g c) := by unfold Woodin.ext; prove_def

/-- The real of the name `τ` and the filter `g ∩ P` belongs to the counterexample with the parameters `Tr`, `N`, `c`, `m`. -/
def Phi (Tr N c m τ g P : V) : Prop := InBad (Rl V) (uBs V) (ext Tr N) c m (rdn τ (g ∩ P))

theorem UP.phi : UP.{u} fun _ (c : Fin 7 → _) => Phi (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
  unfold Phi InBad IsLow BadS Woodin.ext; prove_up

theorem DP.isCompl [Countable V] (ℙ : ForcingNotion V) (A : V) : DP fun c : Fin 3 → V => IsCompl ℙ A (c 0) (c 1) (c 2) := by
  have hU : UP.{u} fun M (c : Fin 3 → M) => proj (c 0) (c 2) = Rl M \ proj (c 1) (c 2) := by prove_up
  have h1 : DP fun c : Fin 3 → V => ∀ p, p ∈ ℙ.P → p ∈ ℙ.P ∧ ∀ H : Generic ℙ, p ∈ H → proj (H.val (chk (c 0))) (H.val (chk (c 2))) = Rl H.Ext \ proj (H.val (chk (c 1))) (H.val (chk (c 2))) := by
    have h2 := hU.forced ℙ
    refine DP.all (DP.imp (by prove_def) ?_)
    have a0 : DT fun c : Fin 4 → V => c (Fin.last 3) := by prove_def
    have a1 : ∀ i : Fin 3, DT fun c : Fin 4 → V => chk (c i.castSucc) := fun i => by prove_def
    exact h2.subst (t := ![fun c => c (Fin.last _), fun c => chk (c 0), fun c => chk (c 1), fun c => chk (c 2)]) fun i => by
      fin_cases i; exacts [a0, a1 0, a1 1, a1 2]
  have h3 : DP fun c : Fin 3 → V => (IsOrd (c 2) ∧ IsTreeOn (c 0) (c 2) ∧ IsTreeOn (c 1) (c 2) ∧ proj (c 0) (c 2) = A ∧ proj (c 1) (c 2) = Rl V \ A) := by prove_def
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

theorem map_ext_eq (h : EndEmb.Carries i a b) (h' : EndEmb.Carries j b a) (hab : ∀ v, a (i v) = b (j v)) {Tr N : V}
    (hT : ∀ k, k ∈ N → IsTreeOn (pfst (pfst (app Tr k))) (psnd (pfst (app Tr k)))) : a (ext (i Tr) (i N)) = b (ext (j Tr) (j N)) := by
  have h1 : IsFn (a (ext (i Tr) (i N))) (a (i N)) := a.isFn_iff.2 (isFn_lam _)
  have h2 : IsFn (b (ext (j Tr) (j N))) (a (i N)) := by rw [hab]; exact b.isFn_iff.2 (isFn_lam _)
  refine h1.ext h2 fun k' hk' => ?_
  obtain ⟨k, hk, rfl⟩ := (a.comp i).mem_map.1 hk'
  have h3 : app (ext (i Tr) (i N)) (i k) = proj (i (pfst (pfst (app Tr k)))) (i (psnd (pfst (app Tr k)))) := by
    rw [show app (ext (i Tr) (i N)) (i k) = _ from app_lam (i.mem_iff.2 hk)]; simp
  have h4 : app (ext (j Tr) (j N)) (j k) = proj (j (pfst (pfst (app Tr k)))) (j (psnd (pfst (app Tr k)))) := by
    rw [show app (ext (j Tr) (j N)) (j k) = _ from app_lam (j.mem_iff.2 hk)]; simp
  rw [a.comp_apply, ← a.map_app, h3, hab, ← b.map_app, h4]
  exact SetModel.ext fun z => ⟨map_proj_subset h hab (hT k hk) z, map_proj_subset h' (fun v => (hab v).symm) (hT k hk) z⟩

end Compare

variable {δ κ : V} {hl : IsLim δ}

/-- **Comparison of `V[J]` with an extension by `Col(ω, <δ)`.** Let `H₀ ∈ V[J]` be generic for `Col(ω, <κ)`, and let `q ∈ Col(ω, <δ)` with `q ↾ κ ∈ H₀`. There is a generic filter `H ∋ q` on `Col(ω, <δ)`
such that the real given by `H ↾ κ` belongs to the counterexample in `V[H]` if and only if the real given by `H₀` belongs to the counterexample in `V[J]`. -/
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

end UltimateL.Woodin
