module

public import UltimateL.Basic.Determinacy.KunenMeasures
public import UltimateL.Basic.Reflection.CompareTrees
public import UltimateL.Basic.Suslin.GoodTreeDefs

/-!
# The ultrapower of a tree by the cone measure

Let `T` be a tree on `ω × l`, `l` an ordinal. The functions from the reals to `l` that are constant on degrees, modulo the cones, are represented by ordinals: `app c f` is the ordinal of `f`, where `c`
is the rank function (`IsUltRk l c`). The ultrapower `ulT l T` is a tree on `ω × ulO l`: the pair of `s` and `⟨app c F₀, …, app c Fₙ₋₁⟩` belongs to `ulT l T` if
`(s, ⟨F₀(x), …, Fₙ₋₁(x)⟩) ∈ T` for a cone of reals `x`.

* `isTreeOn_ulT`: this is a tree.
* `AD.proj_ulT`: under AD and dependent choice, `ulT l T` has the same projection as `T`.
* `AD.clash_ulT_iff`: hence `ulT l T` clashes with itself only if `T` does (`Clash`, the comparison of the reals that are accepted by a tree).
* `IsGT.not_clash`, `IsGT.not_clash_ulT`: a good tree, and its ultrapower, do not clash with themselves. This passes to all outer models by `EndEmb.clash_iff`.

## References

* A. S. Kechris, *AD and projective ordinals*, Section 5.
* J. R. Steel, *The derived model theorem*, Section 7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The least ordinal above all the ordinals of functions from the reals to `l` that are constant on degrees. -/
noncomputable def ulO (l : V) : V := lst fun γ => ∃ c, IsUltRk l c ∧ ∀ g, g ∈ Fnd l → app c g ∈ γ

@[defn] protected theorem DT.ulO {f : (Fin n → V) → V} (hf : DT f) : DT fun c => ulO (f c) := by unfold SetModel.ulO; prove_def

/-- The finite sequence of the values at `x` of the members of the finite sequence `H` of functions. -/
noncomputable def evS (H x : V) : V := lam (dom H) fun i => app (app H i) x

@[defn] protected theorem DT.evS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => evS (f c) (g c) := by unfold SetModel.evS; prove_def

/-- The finite sequence `H` of functions represents the finite sequence `v` of ordinals, for the rank function `c`. -/
def Reps (c H v : V) : Prop := dom H = dom v ∧ ∀ i, i ∈ dom v → app v i = app c (app H i)

@[defn] protected theorem DP.reps {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => Reps (f c) (g c) (h c) := by
  unfold SetModel.Reps; prove_def

/-- **The ultrapower of the tree `T` on `ω × l` by the cone measure.** -/
noncomputable def ulT (l T : V) : V := sep (prod (FinSeq omega) (FinSeq (ulO l))) fun z => dom (pfst z) = dom (psnd z) ∧
  ∃ c H, IsUltRk l c ∧ H ∈ FinSeq (Fnd l) ∧ Reps c H (psnd z) ∧ Cn Dg fun x => opair (pfst z) (evS H x) ∈ T

@[defn] protected theorem DT.ulT {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => ulT (f c) (g c) := by unfold SetModel.ulT; prove_def

section Uniform

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.ulO (hf : UT f) : UT fun A c => ulO (f A c) := by unfold SetModel.ulO; prove_up

@[defnu] protected theorem UT.evS (hf : UT f) (hg : UT g) : UT fun A c => evS (f A c) (g A c) := by unfold SetModel.evS; prove_up

@[defnu] protected theorem UP.reps (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => Reps (f A c) (g A c) (h A c) := by unfold SetModel.Reps; prove_up

@[defnu] protected theorem UT.ulT (hf : UT f) (hg : UT g) : UT fun A c => ulT (f A c) (g A c) := by unfold SetModel.ulT; prove_up

end Uniform

variable {l T c H x s v i k : V}

theorem isOrd_ulO (l : V) : IsOrd (ulO l) := isOrd_lst _

theorem opair_mem_ulT : opair s v ∈ ulT l T ↔ (s ∈ FinSeq (omega : V) ∧ v ∈ FinSeq (ulO l)) ∧ dom s = dom v ∧
    ∃ c H, IsUltRk l c ∧ H ∈ FinSeq (Fnd l) ∧ Reps c H v ∧ Cn Dg fun x => opair s (evS H x) ∈ T := by
  rw [ulT, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

theorem app_evS (hi : i ∈ dom H) : app (evS H x) i = app (app H i) x := app_lam hi

/-- The values of functions into `l` form a finite sequence of elements of `l`. -/
theorem isFunc_evS (hH : IsFunc H k (Fnd l)) (hx : x ∈ Rl V) : IsFunc (evS H x) k l := by
  have h := hH.dom_eq
  exact h ▸ (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact (mem_Fnd.1 (hH.app_mem (h ▸ hi))).1.app_mem hx

theorem rst_evS (hH : IsFunc H k (Fnd l)) (hx : x ∈ Rl V) {m : V} (hm : m ⊆ k) : rst (evS H x) m = evS (rst H m) x :=
  ((isFunc_evS hH hx).rst hm).ext (isFunc_evS (hH.rst hm) hx) fun i hi => by
    rw [(isFunc_evS hH hx).app_rst hm hi, app_evS (hH.dom_eq.symm ▸ hm i hi), app_evS ((hH.rst hm).dom_eq.symm ▸ hi), hH.app_rst hm hi]

/-- **The ultrapower of a tree is a tree.** -/
theorem isTreeOn_ulT (hT : IsTreeOn T l) : IsTreeOn (ulT l T) (ulO l) := by
  refine ⟨fun z hz => ?_, fun s v m h hm => ?_⟩
  · obtain ⟨s, v, hs, hv, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨-, h1, -⟩ := opair_mem_ulT.1 hz
    exact ⟨dom s, (mem_FinSeq_dom hs).1, s, v, (mem_FinSeq_dom hs).2, h1 ▸ (mem_FinSeq_dom hv).2, rfl⟩
  · obtain ⟨⟨hs, hv⟩, h1, c, H, hc, hH, ⟨h2, h3⟩, h4⟩ := opair_mem_ulT.1 h
    obtain ⟨hk, hv'⟩ := mem_FinSeq_dom hv
    have hs' := (mem_FinSeq_dom hs).2
    have hH' := (mem_FinSeq_dom hH).2
    rw [h1] at hs'
    rw [h2] at hH'
    rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hk) with h5 | h5
    · have h5 := (isOrd_of_mem_omega hk).1 m h5
      refine opair_mem_ulT.2 ⟨⟨mem_FinSeq.2 ⟨m, hm, hs'.rst h5⟩, mem_FinSeq.2 ⟨m, hm, hv'.rst h5⟩⟩, by rw [(hs'.rst h5).dom_eq, (hv'.rst h5).dom_eq], c, rst H m, hc,
        mem_FinSeq.2 ⟨m, hm, hH'.rst h5⟩, ⟨by rw [(hH'.rst h5).dom_eq, (hv'.rst h5).dom_eq], fun i hi => ?_⟩, h4.mono fun x hx h6 => ?_⟩
      · rw [(hv'.rst h5).dom_eq] at hi
        rw [hv'.app_rst h5 hi, hH'.app_rst h5 hi]; exact h3 i (h5 i hi)
      · rw [← rst_evS hH' hx h5]; exact hT.2 _ _ _ h6 hm
    · have h6 : ∀ {f Y : V}, IsFunc f (dom v) Y → rst f m = f := fun {f Y} hf => SetModel.ext fun p => by
        rw [mem_rst_iff]
        exact and_iff_left_of_imp fun hp => let ⟨a, b, ha, _, h⟩ := mem_prod.1 (hf.1 p hp); ⟨a, h5 a ha, b, h⟩
      rw [h6 hs', h6 hv']; exact h

end Defs

/-! ### The projection -/

section Proj

variable {V : Type u} [L.Structure V] [IsZF V] {l T c H x s v i k a : V}

theorem ulO_spec (h : ∃ c, IsUltRk l c) (hl : IsOrd l) : ∃ c, IsUltRk l c ∧ ∀ g, g ∈ Fnd l → app c g ∈ ulO l := by
  obtain ⟨c, hc⟩ := h
  have hO : IsOrd (sUnion (repl (Fnd l) fun g => succ (app c g))) := isOrd_sUnion fun α hα => by
    obtain ⟨g, hg, rfl⟩ := (mem_repl).1 hα
    exact (hc.isOrd_app hl hg).succ
  exact (lst_spec (P := fun γ => ∃ c, IsUltRk l c ∧ ∀ g, g ∈ Fnd l → app c g ∈ γ) hO
    ⟨c, hc, fun g hg => mem_sUnion.2 ⟨_, mem_repl_of_mem hg, mem_succ.2 (.inr rfl)⟩⟩ (by prove_def)).2.1

/-- The constant function. -/
theorem const_mem_Fnd (hi : i ∈ l) : lam (Rl V) (fun _ => i) ∈ Fnd l :=
  mem_Fnd.2 ⟨(isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact hi, fun x hx y hy _ _ => by rw [app_lam hx, app_lam hy]⟩

/-- **The ultrapower by the cone measure has the same projection**, under AD and dependent choice. -/
theorem AD.proj_ulT (h : AD V) (hDC : DC V) (hl : IsOrd l) (T : V) : proj (ulT l T) (ulO l) = proj T l := by
  obtain ⟨c, hc, hcO⟩ := ulO_spec (exists_isUltRk h (hDC _)) hl
  have hu : ∀ {c'}, IsUltRk l c' → c' = c := fun hc' => hc'.unique h (hDC _) hc
  refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨hx, b, hb, h1⟩ := mem_proj.1 hx
    have hbk : ∀ {k}, k ∈ (omega : V) → dom (rst b k) = k := fun hk => (hb.rst (mem_omega_subset hk)).dom_eq
    obtain ⟨F, hF, h2⟩ := (hDC (prod omega (Fnd l))).exists_omega (P := fun i g => app b i = app c g) fun i hi => by
      obtain ⟨-, -, c', H, hc', hH, ⟨h2, h3⟩, -⟩ := opair_mem_ulT.1 (h1 _ (succ_mem_omega hi))
      rw [hu hc', hbk (succ_mem_omega hi)] at h3
      rw [hbk (succ_mem_omega hi)] at h2
      have hi' : i ∈ succ i := mem_succ.2 (.inr rfl)
      exact ⟨app H i, (mem_FinSeq_dom hH).2.app_mem (h2 ▸ hi'), by rw [← h3 i hi', hb.app_rst (mem_omega_subset (succ_mem_omega hi)) hi']⟩
    have h3 : ∀ k, k ∈ (omega : V) → Cn Dg fun z => opair (rst x k) (evS (rst F k) z) ∈ T := fun k hk => by
      have hk' := mem_omega_subset hk
      obtain ⟨-, -, c', H, hc', hH, ⟨h3, h4⟩, h5⟩ := opair_mem_ulT.1 (h1 k hk)
      rw [hu hc', hbk hk] at h4
      rw [hbk hk] at h3
      have hH' := h3 ▸ (mem_FinSeq_dom hH).2
      have h6 : Cn Dg fun z => ∀ i, i ∈ (omega : V) → i ∈ k → app (app H i) z = app (app F i) z := Cn.all h isDegree_Dg fun i hi => by
        by_cases hik : i ∈ k
        · have h7 := h4 i hik
          rw [hb.app_rst hk' hik, h2 i hi] at h7
          exact ((hc.app_eq_iff h hl (hF.app_mem hi) (hH'.app_mem hik)).1 h7).mono fun z _ h8 _ => h8.symm
        · exact .of_forall fun z _ h7 => (hik h7).elim
      refine (h5.and isDegree_Dg h6).mono fun z hz ⟨h7, h8⟩ => ?_
      have h9 : evS H z = evS (rst F k) z := (isFunc_evS hH' hz).ext (isFunc_evS (hF.rst hk') hz) fun i hi => by
        rw [app_evS (hH'.dom_eq.symm ▸ hi), app_evS ((hF.rst hk').dom_eq.symm ▸ hi), hF.app_rst hk' hi, h8 i (hk' i hi) hi]
      rwa [h9] at h7
    obtain ⟨z, hz, h4⟩ := (Cn.all h isDegree_Dg h3).exists isDegree_Dg
    refine mem_proj.2 ⟨hx, evS F z, isFunc_evS hF hz, fun k hk => ?_⟩
    rw [rst_evS hF hz (mem_omega_subset hk)]; exact h4 k hk
  · obtain ⟨hx, b, hb, h1⟩ := mem_proj.1 hx
    have hF : IsFunc (lam omega fun i => lam (Rl V) fun _ => app b i) omega (Fnd l) := (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact const_mem_Fnd (hb.app_mem hi)
    have hv : IsFunc (lam omega fun i => app c (lam (Rl V) fun _ => app b i)) omega (ulO l) := (isFn_lam _).isFunc fun i hi => by
      rw [app_lam hi]; exact hcO _ (const_mem_Fnd (hb.app_mem hi))
    refine mem_proj.2 ⟨hx, _, hv, fun k hk => ?_⟩
    have hk' := mem_omega_subset hk
    refine opair_mem_ulT.2 ⟨⟨mem_FinSeq.2 ⟨k, hk, hx.rst hk'⟩, mem_FinSeq.2 ⟨k, hk, hv.rst hk'⟩⟩, by rw [(hx.rst hk').dom_eq, (hv.rst hk').dom_eq], c, _, hc,
      mem_FinSeq.2 ⟨k, hk, hF.rst hk'⟩, ⟨by rw [(hF.rst hk').dom_eq, (hv.rst hk').dom_eq], fun i hi => ?_⟩, .of_forall fun z hz => ?_⟩
    · rw [(hv.rst hk').dom_eq] at hi
      rw [hv.app_rst hk' hi, hF.app_rst hk' hi, app_lam (hk' i hi), app_lam (hk' i hi)]
    · have h2 : evS (lam omega fun i => lam (Rl V) fun _ => app b i) z = b := (isFunc_evS hF hz).ext hb fun i hi => by
        rw [app_evS (hF.dom_eq.symm ▸ hi), app_lam hi, app_lam hz]
      rw [← rst_evS hF hz hk', h2]
      exact h1 k hk

/-- **The ultrapower of a tree clashes with itself only if the tree does.** -/
theorem AD.clash_ulT_iff (h : AD V) (hDC : DC V) (hl : IsOrd l) : Clash a (ulT l T) (ulO l) (ulT l T) (ulO l) ↔ Clash a T l T l := by
  rw [clash_iff, clash_iff, h.proj_ulT hDC hl]

/-- **A good tree does not clash with itself**, because the accepted reals are members of a list. -/
theorem IsGT.not_clash {e : Fin 5 → ℕ} {Ξ : V} (h : IsGT e l T Ξ) : ¬ Clash (num (e 4)) T l T l :=
  not_clash_of_seq (Ξ := Ξ) fun x u z hx hu hz h1 => let ⟨β, _, h2⟩ := (h.list.mem_iff x u z hx hu hz).1 h1; ⟨β, h2⟩

/-- **The ultrapower of a good tree does not clash with itself.** -/
theorem IsGT.not_clash_ulT {e : Fin 5 → ℕ} {Ξ : V} (h : IsGT e l T Ξ) (hAD : AD V) (hDC : DC V) : ¬ Clash (num (e 4)) (ulT l T) (ulO l) (ulT l T) (ulO l) := by
  rw [hAD.clash_ulT_iff hDC h.ord]; exact h.not_clash

end Proj

/-- The ultrapower of a good tree does not clash with itself in any outer model. -/
theorem EndEmb.not_clash_ulT {W : Type u} {M : Type v} [L.Structure W] [L.Structure M] [IsZF W] [IsZF M] (i : EndEmb W M) {e : Fin 5 → ℕ} {κ T Ξ : W} (h : IsGT e κ T Ξ)
    (hAD : AD W) (hDC : DC W) : ¬ Clash (num (e 4)) (i (ulT κ T)) (i (ulO κ)) (i (ulT κ T)) (i (ulO κ)) := by
  rw [← i.map_num, i.clash_iff (num_mem_omega _) (.of_ord (isOrd_ulO κ)) (.of_ord (isOrd_ulO κ))]
  exact h.not_clash_ulT hAD hDC

end SetModel
