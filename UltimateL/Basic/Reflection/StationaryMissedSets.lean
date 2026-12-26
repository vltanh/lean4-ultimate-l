module

public import UltimateL.Basic.Reflection.PrikryTrees
public import UltimateL.Basic.Reflection.WoodinModelTrees
public import UltimateL.Basic.UniversallyBaire.MissedSets

/-!
# Stationary sets of missed sets in the model with infinitely many Woodin cardinals

Let `V` be a countable model of ZF, AD and DC, `l` its first uncountable ordinal, `M` a `WoodinModel` over `V`, and `T` a tree of `V` on `ω × κ` whose projection has a complement that is not Suslin.
Let `N` be a countable model of ZFC that is an initial segment of the model `M`, contains `T`, and has the same sets of rank below `l` as `M`. For example `N` is the model `M` itself, or its level at
an inaccessible cardinal. Then for some limit ordinal `ρ < l` the set `missP T κ ρ` of the missed sets of `T` in `N` is stationary (`WoodinModel.exists_isStat_missP`).

Otherwise there is a tree `S` of `N` with `p[S] ∩ p[T] = ∅` that contains all reals outside `p[T]` of the extensions of `N` by posets in `V_l` (`exists_complTree_sup`). Each real of `V` belongs to
such an extension (`WoodinModel.exists_isImg`). So the reals of `V` in `p[S]` are the reals of `V` outside `p[T]`. The tree `S` belongs to the extension of `V` by a Prikry forcing, and hence the
complement of `p[T]` is Suslin in `V` (`isSuslin_of_prikry`).

## References

* J. R. Steel, *The derived model theorem*.
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-- A set of reals of `V` is Suslin if it is the trace on `V` of the projection of a tree in an extension by the Prikry forcing for the `Y`-degrees. -/
theorem isSuslin_of_prikP {V : Type u} [L.Structure V] [IsZF V] [Countable V] {h : AD V} {Y : V} (hDC : DC V) {ℙ : ForcingNotion V} (hP : ℙ = prikP h Y) (G : Generic ℙ)
    {S : G.Ext} {θ B : V} (hθ : IsOrd θ) (hB : B ⊆ Rl V) (hS : IsTreeOn S (G.chkEmb θ)) (h1 : ∀ x, x ∈ Rl V → (x ∈ B ↔ G.chkEmb x ∈ proj S (G.chkEmb θ))) : IsSuslin B := by
  subst hP
  exact isSuslin_of_prikry (hμ := h.isUltOn_μD Y) hDC (h.ctblCompl (h.isUltOn_μD Y)) G hθ hB hS h1

namespace WoodinModel

variable {V : Type u} [L.Structure V] [IsZF V] {h : AD V} {Y l : V} (M : WoodinModel h Y l)

include M in
/-- The limit ordinals are cofinal in `l`. -/
theorem exists_isLim {ξ : V} (hξ : ξ ∈ l) : ∃ ρ, ρ ∈ l ∧ IsLim ρ ∧ ξ ∈ ρ := by
  obtain ⟨n, hn, h1⟩ := M.cofinal ξ hξ
  obtain ⟨n, hn, rfl⟩ := M.G.chkEmb.exists_omega hn
  obtain ⟨η, hη, h2, h3, h4⟩ := M.woodin n (M.G.chkEmb.mem_omega_iff.1 hn)
  rw [h2] at h1
  have h5 : IsLim (InL.emb M.X ⟨_, h3⟩) := (InL.emb M.X).isLim_iff.2 h4.1.isLim
  exact ⟨η, hη, M.G.chkEmb.isLim_iff.1 h5, M.G.chkEmb.mem_iff.1 h1⟩

include M in
theorem isLim (hl : IsOmega1 l) : IsLim l := by
  refine ⟨hl.1, ⟨∅, (hl.2 _).2 ⟨isOrd_empty, leC_of_subset fun z hz => (notMem_empty z hz).elim⟩⟩, fun ξ hξ => ?_⟩
  obtain ⟨ρ, hρ, h1, h2⟩ := M.exists_isLim hξ
  exact hl.1.1 _ hρ _ (h1.2.2 _ h2)

/-- Each real of `V` belongs to an extension of the model by a forcing notion in `V_l`. The model can be replaced by an initial segment that has the same sets of rank below `l`. -/
theorem exists_isImg (hl : IsOmega1 l) {N : Type u} [L.Structure N] [IsZF N] (f : EndEmb N (classSub (InL M.X))) {l' : N} (hl' : (f l' : M.G.Ext) = M.G.chkEmb l)
    (hV : ∀ x, x ∈ Vs (f l') → ∃ y, f y = x) {x : V} (hx : x ∈ Rl V) :
    ∃ (ℚ : ForcingNotion N) (k : Generic ℚ) (s : V), ℚ.P ∈ Vs l' ∧ ℚ.R ∈ Vs l' ∧ IsImg ((InL.emb M.X).comp f) k (M.G.chkEmb s) ∧
      InExt ((InL.emb M.X).comp f) (M.G.chkEmb s) (M.G.chkEmb x) := by
  obtain ⟨j, hj⟩ : ∃ j : EndEmb (classSub (InL M.X)) M.G.Ext, j = InL.emb M.X := ⟨_, rfl⟩
  have hj' : ∀ z, j z = (z : M.G.Ext) := fun z => by rw [hj]; rfl
  rw [← hj]
  obtain ⟨e, he⟩ : ∃ e : EndEmb N M.G.Ext, e = j.comp f := ⟨_, rfl⟩
  have he' : ∀ z, e z = j (f z) := fun z => by rw [he]; rfl
  rw [← he]
  rw [← hj'] at hl'
  have hlim := M.isLim hl
  obtain ⟨ν, ro, en, s, hν, h1, hro, hen, h2, h3, h4⟩ := M.generic x hx
  obtain ⟨ν₁, hν₁⟩ : ∃ a, j a = M.G.chkEmb ν := ⟨⟨_, InL.ord _ (M.G.chkEmb.isOrd_iff.2 (hlim.1.mem hν))⟩, hj' _⟩
  obtain ⟨ro₁, hro₁⟩ : ∃ a, j a = M.G.chkEmb ro := ⟨⟨_, hro⟩, hj' _⟩
  obtain ⟨en₁, hen₁⟩ : ∃ a, j a = M.G.chkEmb en := ⟨⟨_, hen⟩, hj' _⟩
  have hl₁ : IsLim (f l') := j.isLim_iff.1 (by rw [hl']; exact M.G.chkEmb.isLim_iff.2 hlim)
  have hl₂ : IsLim l' := f.isLim_iff.1 hl₁
  have hν₂ : ν₁ ∈ Vs (f l') := ord_mem_Vs hl₁ (j.mem_iff.1 (by rw [hν₁, hl']; exact M.G.chkEmb.mem_iff.2 hν))
  have hω : (omega : classSub (InL M.X)) ∈ Vs (f l') :=
    ord_mem_Vs hl₁ (j.mem_iff.1 (by rw [hl', j.map_omega, ← M.G.chkEmb.map_omega]; exact M.G.chkEmb.mem_iff.2 ((hl.2 _).2 ⟨isOrd_omega, .refl _⟩)))
  -- the forcing notion and the name, restricted to sets in `V_l`, belong to `N`
  obtain ⟨P, hP⟩ := hV _ hν₂
  have h5 := prod_mem_Vs hl₁ hν₂ hν₂
  have h6 := prod_mem_Vs hl₁ (prod_mem_Vs hl₁ hω hω) hν₂
  obtain ⟨R, hR⟩ := hV (sep (prod ν₁ ν₁) fun z => z ∈ ro₁) (isTrans_mem_Vs hl₁ (fun z hz => ((mem_sep).1 hz).1) h5)
  obtain ⟨t, ht⟩ := hV (sep (prod (prod omega omega) ν₁) fun z => z ∈ en₁) (isTrans_mem_Vs hl₁ (fun z hz => ((mem_sep).1 hz).1) h6)
  have hPe : e P = M.G.chkEmb ν := by rw [he', hP, hν₁]
  have hPV : P ∈ Vs l' := (f.mem_Vs_iff hl₂.1).1 (hP ▸ hν₂)
  have hRV : R ∈ Vs l' := (f.mem_Vs_iff hl₂.1).1 (hR ▸ isTrans_mem_Vs hl₁ (fun z hz => ((mem_sep).1 hz).1) h5)
  have hRe : ∀ a b, opair a b ∈ e R ↔ (a ∈ M.G.chkEmb ν ∧ b ∈ M.G.chkEmb ν) ∧ opair a b ∈ M.G.chkEmb ro := fun a b => by
    rw [he', hR, j.map_sep (P' := fun z => z ∈ j ro₁) fun w _ => j.mem_iff, mem_sep, j.map_prod, opair_mem_prod, hν₁, hro₁]
  have hte : ∀ a b, opair a b ∈ e t ↔ (a ∈ prod (omega : M.G.Ext) omega ∧ b ∈ M.G.chkEmb ν) ∧ opair a b ∈ M.G.chkEmb en := fun a b => by
    rw [he', ht, j.map_sep (P' := fun z => z ∈ j en₁) fun w _ => j.mem_iff, mem_sep, j.map_prod, j.map_prod, j.map_omega, opair_mem_prod, hν₁, hen₁]
  have hLe : ∀ a b, Le (M.G.chkEmb ν) (e R) a b ↔ Le (M.G.chkEmb ν) (M.G.chkEmb ro) a b := fun a b => by
    unfold Le; rw [hRe]; tauto
  have h7 : IsPoset P R := e.isPoset_iff.1 (by
    have h8 := M.G.chkEmb.isPoset_iff.2 h1
    unfold IsPoset at h8 ⊢
    simp only [hPe, hLe]; exact h8)
  obtain ⟨k, hk⟩ := (e.genIn_iff (ℚ := ⟨P, R, h7⟩) (s := M.G.chkEmb s)).1 (by
    obtain ⟨h8, h9, h10, h11⟩ := h3
    change GenIn (e P) (e R) (e (power P)) _
    unfold GenIn
    simp only [hPe, hLe]
    refine ⟨h8, h9, h10, fun D hD hd => h11 D ?_ hd⟩
    obtain ⟨D, hD₀, rfl⟩ := e.mem_map.1 hD
    exact (mem_sep).2 ⟨mem_power.2 (by rw [← hPe, e.subset_iff]; exact mem_power.1 hD₀), by rw [he', hj']; exact (f D).2⟩)
  refine ⟨⟨P, R, h7⟩, k, s, hPV, hRV, hk, selN t, ?_⟩
  -- the real is the value of the name
  rw [e.map_selN]
  refine ext fun u => ?_
  rw [mem_ev_selN]
  have hx' := mem_Rl.1 hx
  constructor
  · intro hu
    obtain ⟨u, hu₀, rfl⟩ := M.G.chkEmb.mem_map.1 hu
    obtain ⟨n, m, hn, hm, rfl⟩ := mem_prod.1 (hx'.1 u hu₀)
    obtain ⟨ξ, hξ, h8⟩ := (h4 n m hn hm).1 ((hx'.opair_mem_iff hn).1 hu₀).symm
    refine ⟨M.G.chkEmb ξ, M.G.chkEmb.mem_iff.2 hξ, (hte _ _).2 ⟨⟨?_, M.G.chkEmb.mem_iff.2 (h2 _ hξ)⟩, ?_⟩⟩
    · rw [M.G.chkEmb.map_opair, opair_mem_prod]
      exact ⟨M.G.chkEmb.mem_omega_iff.2 hn, M.G.chkEmb.mem_omega_iff.2 hm⟩
    · rw [← M.G.chkEmb.map_opair, M.G.chkEmb.mem_iff]; exact h8
  · rintro ⟨p, hp, h8⟩
    obtain ⟨⟨h9, -⟩, h10⟩ := (hte _ _).1 h8
    obtain ⟨ξ, hξ, rfl⟩ := M.G.chkEmb.mem_map.1 hp
    obtain ⟨n, m, hn, hm, rfl⟩ := mem_prod.1 h9
    obtain ⟨n, hn', rfl⟩ := M.G.chkEmb.exists_omega hn
    obtain ⟨m, hm', rfl⟩ := M.G.chkEmb.exists_omega hm
    rw [← M.G.chkEmb.map_opair, ← M.G.chkEmb.map_opair, M.G.chkEmb.mem_iff] at h10
    rw [← M.G.chkEmb.map_opair, M.G.chkEmb.mem_iff, ← (h4 n m hn' hm').2 ⟨ξ, hξ, h10⟩]
    exact hx'.opair_app_mem hn'

/-- **Stationary sets of missed sets.** Let `T` be a tree of `V` on `ω × κ` that belongs to the model, such that the complement of `p[T]` is not Suslin in `V`. Then for some limit ordinal `ρ < l`
the set of the countable subsets of `V_{ρ+1}` missed by `T` is stationary in the model, and in each initial segment `N` of the model that satisfies ZFC and has the same sets of rank below `l`. -/
theorem exists_isStat_missP [Countable V] (hl : IsOmega1 l) (hDC : DC V) {T κ : V} (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hs : ¬ IsSuslin (Rl V \ proj T κ))
    {N : Type u} [L.Structure N] [IsZFC N] [Countable N] (f : EndEmb N (classSub (InL M.X))) {T' κ' l' : N} (hT' : (f T' : M.G.Ext) = M.G.chkEmb T)
    (hκ' : (f κ' : M.G.Ext) = M.G.chkEmb κ) (hl' : (f l' : M.G.Ext) = M.G.chkEmb l) (hV : ∀ x, x ∈ Vs (f l') → ∃ y, f y = x) :
    ∃ ρ, ρ ∈ l' ∧ IsLim ρ ∧ IsStat (missP T' κ' ρ) ∧ sUnion (missP T' κ' ρ) = Vs (succ ρ) := by
  by_contra hcon
  obtain ⟨e, he⟩ : ∃ e : EndEmb N M.G.Ext, e = (InL.emb M.X).comp f := ⟨_, rfl⟩
  have he' : ∀ z, e z = (f z : M.G.Ext) := fun z => by rw [he]; rfl
  have h0 := fun x (hx : x ∈ Rl V) => M.exists_isImg hl f hl' hV hx
  rw [← he] at h0
  rw [← he'] at hT' hκ' hl'
  have hlim := M.isLim hl
  have hκ₁ : IsOrd κ' := e.isOrd_iff.1 (by rw [hκ']; exact M.G.chkEmb.isOrd_iff.2 hκ)
  have hT₁ : IsTreeOn T' κ' := e.isTreeOn_iff.1 (by rw [hT', hκ']; exact M.G.chkEmb.isTreeOn hT)
  obtain ⟨S, β, hβ, hS, hd, h1⟩ := exists_complTree_sup (T := T') (α := κ') (l := l') (e.isLim_iff.1 (by rw [hl']; exact M.G.chkEmb.isLim_iff.2 hlim)) (fun ξ hξ => by
    obtain ⟨ξ₀, hξ₀, h2⟩ := M.G.chkEmb.mem_map.1 (hl' ▸ e.mem_iff.2 hξ : e ξ ∈ M.G.chkEmb l)
    obtain ⟨ρ₀, hρ₀, h3, h4⟩ := M.exists_isLim hξ₀
    obtain ⟨ρ, hρ, h5⟩ := e.mem_map.1 (hl' ▸ M.G.chkEmb.mem_iff.2 hρ₀ : M.G.chkEmb ρ₀ ∈ e l')
    exact ⟨ρ, hρ, by rw [← e.isLim_iff, ← h5, M.G.chkEmb.isLim_iff]; exact h3, by rw [← e.mem_iff, ← h5, h2, M.G.chkEmb.mem_iff]; exact h4⟩)
    fun ρ hρ h2 h3 => hcon ⟨ρ, hρ, h2, h3⟩
  obtain ⟨θ, hθ⟩ := M.G.exists_eq_chk_of_isOrd (e.isOrd_iff.2 hβ)
  have hθ' : IsOrd θ := M.G.chkEmb.isOrd_iff.1 (hθ ▸ e.isOrd_iff.2 hβ)
  refine hs (isSuslin_of_prikP hDC M.prikry M.G (S := e S) hθ' (fun x hx => (mem_sdiff.1 hx).1) (by rw [hθ]; exact e.isTreeOn hS) fun x hx => ?_)
  have h2 : M.G.chkEmb x ∈ proj (e T') (e κ') ↔ x ∈ proj T κ := by rw [hT', hκ']; exact M.G.chkEmb.mem_proj_iff_of_ord hT (.of_ord hκ)
  rw [mem_sdiff, and_iff_right hx, ← h2, hθ]
  constructor
  · intro h3
    obtain ⟨ℚ, k, s, hP, hR, hk, h4⟩ := h0 x hx
    obtain ⟨y, hy⟩ := hk.inExt_iff.1 h4
    have h5 : ∀ {S α : N}, IsTreeOn S α → IsOrd α → (M.G.chkEmb x ∈ proj (e S) (e α) ↔ y ∈ proj (k.chkEmb S) (k.chkEmb α)) := fun h6 h7 => by
      rw [hy, ← hk.emb_chk, ← hk.emb_chk]
      exact hk.emb.mem_proj_iff_of_ord (k.chkEmb.isTreeOn h6) (.of_ord (k.chkEmb.isOrd_iff.2 h7))
    rw [h5 hT₁ hκ₁] at h3
    exact (h5 hS hβ).2 (h1 ℚ hP hR k y (hk.emb.mem_Rl_iff.1 (hy ▸ M.G.chkEmb.mem_Rl_iff.2 hx)) h3)
  · intro h3 h4
    obtain ⟨z, hz⟩ := (e.disjoint_proj_of_ord hS hT₁ (.of_ord hβ) (.of_ord hκ₁)).1 ⟨_, h3, h4⟩
    exact hd z hz

end WoodinModel

end SetModel
