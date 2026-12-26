module

public import UltimateL.Basic.Determinacy.Games
public import UltimateL.Basic.UniversallyBaire.InitialTrees
public import UltimateL.Basic.Forcing.SmallForcing
public import UltimateL.Basic.SetTheory.Hessenberg

/-!
# Homogeneous trees and small forcing

Let `T` be a tree on `ω × Y`, for an ordinal `Y`, with a homogeneity system `μ` of ultrafilters on a set `Z` that are closed under intersections of families that are
indexed by elements of `V_δ` (`IsHomSys`), and let `ℙ ∈ V_δ`.

* `IsHomSys.isCompl`: there are trees that `ℙ`-complement the projection of `T`. The first tree is `T`. The second one searches for a real `x` and functions `h_n` on
  `Z` with `h_{n+1}(u) ∈ h_n(u ↾ n)` for almost all `u` with respect to `μ_{x ↾ (n+1)}`. If `x` is a real of a `ℙ`-generic extension that is not in the projection of `T`,
  then the sections of `T` at `x` have a rank function, and it agrees on large sets with functions of the ground model (`Generic.exists_mem_agree_on`).
* `IsCompl.symm`: complementing trees for `A` in reverse order complement `ℝ ∖ A`.
* `IsCompl.hasBP`: complementing trees for the forcing notion of the open sets of one space give the property of Baire of the preimages of `A` under the continuous
  functions on this space.

## References

* D. A. Martin and R. M. Solovay, *A basis theorem for Σ¹₃ sets of reals*, Ann. of Math. 89 (1969).
* J. R. Steel, *The derived model theorem*, Section 1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-! ### Trees on a larger set -/

theorem IsTreeOn.mono {T Y Y' : V} (hT : IsTreeOn T Y) (h : Y ⊆ Y') : IsTreeOn T Y' :=
  ⟨fun z hz => by
    obtain ⟨n, hn, s, t, hs, ht, hz⟩ := hT.1 z hz
    exact ⟨n, hn, s, t, hs, ht.isFn.isFunc fun a ha => h _ (ht.app_mem ha), hz⟩, hT.2⟩

/-- The projection of a tree on `ω × Y` does not change when `Y` is replaced by a larger set. -/
theorem IsTreeOn.proj_eq {T Y Y' : V} (hT : IsTreeOn T Y) (h : Y ⊆ Y') : proj T Y' = proj T Y := ext fun x => by
  rw [mem_proj, mem_proj]
  refine and_congr_right fun _ => exists_congr fun y => ⟨fun ⟨hy, h1⟩ => ⟨hy.isFn.isFunc fun k hk => ?_, h1⟩, fun ⟨hy, h1⟩ =>
    ⟨hy.isFn.isFunc fun k hk => h _ (hy.app_mem hk), h1⟩⟩
  have hk' := succ_mem_omega hk
  obtain ⟨n, hn, -, h2⟩ := hT.exists_of_mem (h1 _ hk')
  have h3 := mem_omega_subset hk'
  have hks : k ∈ succ k := mem_succ.2 (.inr rfl)
  rw [← hy.app_rst h3 hks]
  exact h2.app_mem (h2.dom_eq ▸ (hy.rst h3).dom_eq.symm ▸ hks)

/-- A homogeneity system depends only on the pairs in the tree. -/
theorem IsHomSys.congr {κ Z M Y T T' μ : V} (h : IsHomSys κ Z M Y T μ) (hT : ∀ s u, opair s u ∈ T' ↔ opair s u ∈ T) : IsHomSys κ Z M Y T' μ := by
  constructor
  · simpa only [hT] using h.tree
  · simpa only [hT] using h.restr
  · exact h.cm
  · intro s hs
    have h1 := h.large s hs
    rwa [show sep Z (fun u => opair s u ∈ T) = sep Z fun u => opair s u ∈ T' from ext fun u => by rw [mem_sep, mem_sep, hT] ] at h1
  · exact h.coh
  · simpa only [hT] using h.cc

theorem IsHomSys.isTreeOn {κ Z Y T μ : V} (h : IsHomSys κ Z omega Y T μ) (hT : ∀ z, z ∈ T → ∃ s u, z = opair s u) : IsTreeOn T Y :=
  ⟨fun z hz => by
    obtain ⟨s, u, rfl⟩ := hT z hz
    obtain ⟨k, hk, hs, hu⟩ := h.tree s u hz
    exact ⟨k, hk, s, u, hs, hu, rfl⟩, h.restr⟩

/-! ### The tree of the functions that decrease on large sets -/

/-- The condition of the tree that searches for a real `x` and functions `h_n = π(y(n))` on `Z` with `h_{n+1}(u) ∈ h_n(u ↾ n)` for almost all `u` with respect to
`μ_{x ↾ (n+1)}`. -/
def CondD (Z μ π k s t : V) : Prop := ∀ n, n ∈ k →
  sep Z (fun u => app (app π (app t (succ n))) u ∈ app (app π (app t n)) (rst u n)) ∈ app μ (rst s (succ n))

@[defn] protected theorem DP.condD {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => CondD (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold CondD; prove_def

/-- The projection of the tree of the decreasing functions is disjoint from the projection of `T`. -/
theorem IsHomSys.not_mem_projM {κ Z Y T μ π α x : V} (h : IsHomSys κ Z omega Y T μ) (hx : x ∈ proj (iniTree α (CondD Z μ π)) α) : x ∉ proj T Y := by
  intro hxT
  obtain ⟨hxf, b, hb, hbT⟩ := mem_proj.1 hxT
  obtain ⟨y, hy, h1⟩ := exists_of_mem_proj_iniTree (by prove_def) hx
  -- the functions decrease on a large set
  have key : ∀ n, n ∈ (omega : V) → sep Z (fun u => app (app π (app y (succ n))) u ∈ app (app π (app y n)) (rst u n)) ∈ app μ (rst x (succ n)) := fun n hn => by
    have hn' := succ_mem_omega hn
    have h2 := h1 _ hn' n (by simp)
    have h3 := mem_omega_subset (succ_mem_omega hn')
    rwa [hy.app_rst h3 (mem_succ.2 (.inr rfl) : succ n ∈ succ (succ n)), hy.app_rst h3 (mem_succ.2 (.inl (mem_succ.2 (.inr rfl))) : n ∈ succ (succ n)), rst_rst fun z hz => mem_succ.2 (.inl hz)] at h2
  obtain ⟨t, ht, m, hm, h2⟩ := h.cc x hxf ⟨b, hb, hbT⟩ (lam omega fun n => sep Z fun u => ∀ i, i ∈ n → n = succ i →
      app (app π (app y (succ i))) u ∈ app (app π (app y i)) (rst u i)) fun n hn => by
    rw [app_lam hn, app_lam hn]
    have hs := hxf.rst_mem_FinSeq hn
    have hc := h.cm _ hs
    rcases omega_cases hn with rfl | ⟨i, hi, rfl⟩
    · exact hc.up _ _ (h.large _ hs) (fun u hu => (mem_sep).2 ⟨((mem_sep).1 hu).1, fun i hi => (notMem_empty i hi).elim⟩) fun u hu => ((mem_sep).1 hu).1
    · refine hc.up _ _ (key i hi) (fun u hu => ?_) fun u hu => ((mem_sep).1 hu).1
      obtain ⟨hu, h3⟩ := (mem_sep).1 hu
      exact (mem_sep).2 ⟨hu, fun j _ hj => by obtain rfl := succ_inj hj; exact h3⟩
  refine not_descending_from (F := fun n => app (app π (app y n)) (rst t n)) (by prove_def) hm fun n hn hmn => ?_
  have h3 := h2 _ (succ_mem_omega hn) fun z hz => mem_succ.2 (.inl (hmn z hz))
  rw [app_lam (succ_mem_omega hn)] at h3
  have h4 := ((mem_sep).1 h3).2 n (by simp) rfl
  rwa [rst_rst fun z hz => mem_succ.2 (.inl hz)] at h4

end ZF

section ZFC

variable [IsZFC V]

/-! ### Functions of small extensions on large sets -/

/-- **Agreement with functions of the ground model.** A function of `V[G]` on `Y` with values in `V` agrees with a function of `V` on a set of the ultrafilter `U` on `Y`,
when `U` is closed under intersections of families that are indexed by elements of `V_κ`, and `ℙ ∈ V_κ`. -/
theorem Generic.exists_mem_agree_on {ℙ : ForcingNotion V} (G : Generic ℙ) {κ Y U : V} (hκ : IsLim κ) (hP : ℙ.P ∈ Vs κ) (hU : IsCM κ Y U) {f : G.Ext}
    (hf : ∀ u, u ∈ Y → ∃ v, app f (G.chkEmb u) = G.chkEmb v) :
    ∃ Z f', Z ∈ U ∧ ∀ u, u ∈ Z → app f (G.chkEmb u) = G.chkEmb (app f' u) := by
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := G.exists_decides f
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => (hQ.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  have h0 : ∅ ∈ Vs κ := isTrans_mem_Vs hκ (fun z hz => (notMem_empty z hz).elim) hP
  let Yp : V → V := fun p => sep Y fun u => ∃ v, Q p u v
  have hYp : ∀ p u, u ∈ Yp p ↔ u ∈ Y ∧ ∃ v, Q p u v := fun p u => mem_sep
  have hYpd : DT fun c : Fin 1 → V => Yp (c 0) := by prove_def
  have hYpd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => Yp (f c) := fun hf => hYpd.subst (t := ![_]) fun i => by fin_cases i; exact hf
  obtain ⟨p, hp, h1⟩ := G.meets' (D := fun p => Yp p ∈ U ∨ ∃ u, u ∈ Y ∧ ∀ r, Le ℙ.P ℙ.R r p → ¬ ∃ v, Q r u v) (by prove_def) fun q hq => by
    by_cases h : ∃ u, u ∈ Y ∧ ∀ r, Le ℙ.P ℙ.R r q → ¬ ∃ v, Q r u v
    · exact ⟨q, ℙ.isPoset.refl hq, .inr h⟩
    · push Not at h
      let I : V := sep ℙ.P fun r => Le ℙ.P ℙ.R r q
      have hI : ∀ r, r ∈ I ↔ r ∈ ℙ.P ∧ Le ℙ.P ℙ.R r q := fun r => mem_sep
      have hIF : ∀ r, r ∈ I → app (lam I Yp) r = Yp r := fun r hr => app_lam hr
      obtain ⟨r, hr, h1⟩ := hU.union I (lam I Yp) (isTrans_mem_Vs hκ (fun r hr => ((hI r).1 hr).1) hP) (fun r hr u hu => by
        rw [hIF r hr] at hu; exact ((hYp r u).1 hu).1) (hU.up _ _ (hU.self_mem h0) (fun u hu => (mem_sep).2 ⟨hu, by
          obtain ⟨r, hr, h1⟩ := h u hu
          exact ⟨r, (hI r).2 ⟨hr.1, hr⟩, by rw [hIF r ((hI r).2 ⟨hr.1, hr⟩)]; exact (hYp r u).2 ⟨hu, h1⟩⟩⟩) fun u hu => ((mem_sep).1 hu).1)
      rw [hIF r hr] at h1
      exact ⟨r, ((hI r).1 hr).2, .inl h1⟩
  have h2 : Yp p ∈ U := h1.resolve_right fun ⟨u, hu, h2⟩ => by
    obtain ⟨v, hv⟩ := hf u hu
    obtain ⟨r, hr, h3⟩ := (hQ1 u v).2 hv
    obtain ⟨t, -, h4, h5⟩ := G.dir hr hp
    exact h2 t h5 ⟨v, hQ2 _ _ _ _ h3 h4⟩
  obtain ⟨f', -, hf'⟩ := exists_fn (R := fun u v => Q p u v) (Yp p) fun u hu => ((hYp p u).1 hu).2
  exact ⟨_, f', h2, fun u hu => (hQ1 _ _).1 ⟨p, hp, hf' u hu⟩⟩

/-- For two sets there is a `SmallCard` that is larger than the sizes of both. -/
theorem exists_smallCard_above (a b : V) : ∃ χ, SmallCard χ ∧ SizeLt a χ ∧ SizeLt b χ := by
  obtain ⟨χ, hχ, h⟩ := exists_succCard (A := a ∪ b ∪ omega) (leC_of_subset fun z hz => mem_union.2 (.inr hz))
  obtain ⟨β, hβ, h1, h2⟩ := exists_card (a ∪ b ∪ omega)
  have h3 : β ∈ χ := (h β).2 ⟨hβ.1, h2⟩
  exact ⟨χ, hχ, ⟨β, h3, (leC_of_subset fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))).trans h1⟩,
    β, h3, (leC_of_subset fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz)))).trans h1⟩

/-- **The second tree in a small extension.** A real of `V[G]` that is not in the projection of `T` is in the projection of the tree of the decreasing functions. -/
theorem IsHomSys.mem_proj_chk {ℙ : ForcingNotion V} (G : Generic ℙ) {κ Z Y T μ χ π ρ α : V} (h : IsHomSys κ Z omega Y T μ) (hκ : IsLim κ) (hω : omega ∈ κ)
    (hP : ℙ.P ∈ Vs κ) (hχ : SmallCard χ) (hZχ : SizeLt Z χ) (hPχ : SizeLt ℙ.P χ)
    (hρ : ∀ z, z ∈ funcs Z χ → app ρ z ∈ α ∧ app π (app ρ z) = z) {x : G.Ext} (hx : IsFunc x omega omega) (hxT : x ∉ proj (G.chkEmb T) (G.chkEmb Y)) :
    x ∈ proj (G.chkEmb (iniTree α (CondD Z μ π))) (G.chkEmb α) := by
  let i := G.chkEmb
  have hχ' := G.smallCard_chk hχ hPχ
  -- the ranks in the sections of the tree
  let B : G.Ext := lam omega fun n => sep (i Z) fun u => opair (rst x n) u ∈ i T
  have hB : ∀ n, n ∈ (omega : G.Ext) → ∀ u, u ∈ app B n ↔ u ∈ i Z ∧ opair (rst x n) u ∈ i T := fun n hn u => by
    rw [show app B n = _ from app_lam hn, mem_sep]
  have hTf : ∀ n u, n ∈ (omega : G.Ext) → opair (rst x n) u ∈ i T → IsFunc u n (i Y) := fun n u hn hu => by
    obtain ⟨s, u, hsu, h1, rfl⟩ := i.opair_mem.1 hu
    obtain ⟨k, hk, hs, hu⟩ := h.tree s u hsu
    have h2 := (hx.rst (mem_omega_subset hn)).dom_eq
    rw [h1, ((i.isFunc_iff.2 hs)).dom_eq] at h2
    rw [← h2]; exact i.isFunc_iff.2 hu
  have hnt : ¬ Thr B := by
    rintro ⟨t, ht, m, hm, h1⟩
    have h2 : ∀ n, n ∈ (omega : G.Ext) → opair (rst x n) (rst t n) ∈ i T := fun n hn => by
      obtain ⟨N, hN, hmN, hnN⟩ := exists_omega_max hm hn
      have hnN' := (isOrd_of_mem_omega hN).1 n hnN
      obtain ⟨s, u, hsu, h3, h4⟩ := i.opair_mem.1 ((hB N hN _).1 (h1 N hN hmN)).2
      obtain ⟨n₀, hn₀, rfl⟩ := i.exists_omega hn
      rw [← rst_rst hnN', ← rst_rst hnN' (f := t), h3, h4, ← i.map_rst, ← i.map_rst, ← i.map_opair, i.mem_iff]
      exact h.restr _ _ _ hsu hn₀
    refine hxT (mem_proj.2 ⟨hx, t, ht.isFunc fun k hk => ?_, h2⟩)
    have hk' := succ_mem_omega hk
    rw [← ht.app_rst (mem_omega_subset hk') (by simp : k ∈ succ k)]
    exact (hTf _ _ hk' (h2 _ hk')).app_mem (by simp)
  obtain ⟨c, -, hc, hc'⟩ := exists_rank (Y := i Z) hnt
  have hS : SizeLt (prod omega (i Z)) (i χ) := by
    refine SmallCard.prod hχ' hχ'.omega_lt ?_
    obtain ⟨β, hβ, h1⟩ := hZχ
    exact ⟨i β, i.mem_iff.2 hβ, i.leC h1⟩
  have hrk : ∀ n u, n ∈ (omega : G.Ext) → u ∈ Z → rk (app c (opair n (i u))) ∈ i χ := fun n u hn hu =>
    (mem_Vs hχ'.isOrd).1 (rank_mem_Vs hχ' hS hc _ (opair_mem_prod.2 ⟨hn, i.mem_iff.2 hu⟩))
  have hχ0 : ∅ ∈ χ := hχ.isOrd.trans empty_mem_omega hχ.2.1
  -- functions of the ground model
  obtain ⟨Φ, -, hΦ⟩ := exists_fn (R := fun n f => f ∈ i (funcs Z χ) ∧ ∃ W, W ∈ app (i μ) (rst x n) ∧ ∀ u, u ∈ W → app f u = rk (app c (opair n u))) omega fun n hn => by
    obtain ⟨n₀, hn₀, rfl⟩ := i.exists_omega hn
    obtain ⟨s, hs, h1⟩ := i.exists_fin_func hn₀ (Y := omega) (t := rst x (i n₀)) (by rw [i.map_omega]; exact hx.rst (mem_omega_subset hn))
    have hU := h.cm s (mem_FinSeq.2 ⟨n₀, hn₀, hs⟩)
    obtain ⟨W, f', hW, h2⟩ := G.exists_mem_agree_on hκ hP hU (f := lam (i Z) fun u => rk (app c (opair (i n₀) u))) fun u hu => by
      rw [app_lam (i.mem_iff.2 hu)]
      obtain ⟨v, -, h3⟩ := i.mem_map.1 (hrk _ u hn hu)
      exact ⟨v, h3⟩
    have h3 : ∀ u, u ∈ W → rk (app c (opair (i n₀) (i u))) = i (app f' u) := fun u hu => by
      rw [← h2 u hu, app_lam (i.mem_iff.2 (hU.sub _ hW u hu))]
    obtain ⟨φ, hφ, h4⟩ := exists_fn (R := fun u v => v ∈ χ ∧ (u ∈ W → v = app f' u)) Z fun u hu => by
      by_cases hu' : u ∈ W
      · refine ⟨app f' u, ?_, fun _ => rfl⟩
        have h5 := hrk _ u hn hu
        rwa [h3 u hu', i.mem_iff] at h5
      · exact ⟨∅, hχ0, fun h => (hu' h).elim⟩
    refine ⟨i φ, i.mem_iff.2 (mem_funcs.2 (hφ.isFunc fun u hu => (h4 u hu).1)), i W, ?_, i.forall_mem.2 fun u hu => ?_⟩
    · rw [h1, ← i.map_app]; exact i.mem_iff.2 hW
    · rw [← i.map_app, (h4 u (hU.sub _ hW u hu)).2 hu, h3 u hu]
  have hρ' : ∀ z, z ∈ i (funcs Z χ) → app (i ρ) z ∈ i α ∧ app (i π) (app (i ρ) z) = z := i.forall_mem.2 fun z hz => by
    rw [← i.map_app, ← i.map_app, i.mem_iff, i.eq_iff]; exact hρ z hz
  let y : G.Ext := lam omega fun n => app (i ρ) (app Φ n)
  have hy : IsFunc y omega (i α) := (isFn_lam _).isFunc fun n hn => by rw [show app y n = _ from app_lam hn]; exact (hρ' _ (hΦ n hn).1).1
  refine i.mem_proj_iniTree (by prove_def) hx hy fun k s t hk hs ht hsx hty n hn => ?_
  have hk' := succ_mem_omega (i.mem_omega_iff.2 hk)
  have hkO := isOrd_of_mem_omega hk
  have hnω := mem_omega_subset hk n hn
  have hnω' := i.mem_omega_iff.2 hnω
  have hsk := mem_omega_subset hk'
  rw [i.map_succ] at hsx hty
  have hv : ∀ l, l ∈ succ k → i (app π (app t l)) = app Φ (i l) := fun l hl => by
    have hl' : i l ∈ succ (i k) := by rw [← i.map_succ]; exact i.mem_iff.2 hl
    rw [i.map_app, i.map_app, hty, hy.app_rst hsk hl', show app y (i l) = _ from app_lam (hsk _ hl'), (hρ' _ (hΦ _ (hsk _ hl')).1).2]
  have hn1 : n ∈ succ k := mem_succ.2 (.inl hn)
  have hn2 : succ n ∈ succ k := ((isOrd_of_mem_omega (succ_mem_omega hnω)).mem_succ_iff hkO).2 (succ_subset_of_mem hk hn)
  have hrs : ∀ l, l ∈ succ k → rst x (i l) = i (rst s l) := fun l hl => by
    have hl' : i l ⊆ succ (i k) := by rw [← i.map_succ]; exact i.subset_iff.2 (hkO.succ.1 l hl)
    rw [i.map_rst, hsx, rst_rst hl']
  -- the two large sets
  obtain ⟨-, W₁, hW₁, h1⟩ := hΦ _ hnω'
  obtain ⟨-, W₂, hW₂, h2⟩ := hΦ _ (i.mem_omega_iff.2 (succ_mem_omega hnω))
  rw [hrs _ hn1, ← i.map_app] at hW₁
  rw [hrs _ hn2, ← i.map_app] at hW₂
  obtain ⟨W₁, hW₁', rfl⟩ := i.mem_map.1 hW₁
  obtain ⟨W₂, hW₂', rfl⟩ := i.mem_map.1 hW₂
  have hsF : ∀ l, l ∈ succ k → rst s l ∈ FinSeq omega := fun l hl =>
    mem_FinSeq.2 ⟨l, isOrd_omega.trans hl (succ_mem_omega hk), hs.rst (hkO.succ.1 l hl)⟩
  have hd : dom (rst s (succ n)) = succ n := (hs.rst (hkO.succ.1 _ hn2)).dom_eq
  have hnn : n ⊆ succ n := fun z hz => mem_succ.2 (.inl hz)
  have hU := h.cm _ (hsF _ hn2)
  have h3 := h.coh _ (hsF _ hn2) n (by rw [hd]; simp) W₁ (by rwa [rst_rst hnn])
  refine hU.up _ _ (hU.inter_mem hκ hω (hU.inter_mem hκ hω hW₂' h3) (h.large _ (hsF _ hn2))) (fun u hu => ?_) fun u hu => ((mem_sep).1 hu).1
  obtain ⟨hu, huT⟩ := mem_inter.1 hu
  obtain ⟨huW₂, hu⟩ := mem_inter.1 hu
  obtain ⟨huZ, huW₁⟩ := (mem_sep).1 hu
  have huT := ((mem_sep).1 huT).2
  refine (mem_sep).2 ⟨huZ, ?_⟩
  have h4 := h2 _ (i.mem_iff.2 huW₂)
  have h5 := h1 _ (i.mem_iff.2 huW₁)
  rw [← i.mem_iff, i.map_app _ u, i.map_app _ (rst u n), hv _ hn1, hv _ hn2, h4, h5]
  have huT' : opair (rst x (i (succ n))) (i u) ∈ i T := by rw [hrs _ hn2, ← i.map_opair]; exact i.mem_iff.2 huT
  have hrT : opair (rst x (i n)) (i (rst u n)) ∈ i T := by
    have h6 := h.restr _ _ n huT hnω
    rw [rst_rst hnn] at h6
    rw [hrs _ hn1, ← i.map_opair]; exact i.mem_iff.2 h6
  have hrZ : rst u n ∈ Z := (h.cm _ (hsF _ hn1)).sub _ hW₁' _ huW₁
  have hω2 := i.mem_omega_iff.2 (succ_mem_omega hnω)
  have h7 := hc' (i n) hnω' (i (rst u n)) (i u) ((hB _ hnω' _).2 ⟨i.mem_iff.2 hrZ, hrT⟩) (by rw [← i.map_succ]; exact (hB _ hω2 _).2 ⟨i.mem_iff.2 huZ, huT'⟩)
    (i.mem_iff.2 hrZ) (i.mem_iff.2 huZ) (hTf _ _ hnω' hrT).isFn (by rw [← i.map_succ]; exact (hTf _ _ hω2 huT').isFn) (i.subset_iff.2 rst_subset)
  rw [← i.map_succ] at h7
  exact rk_mem h7

/-- **Homogeneous trees and small forcing** (Martin and Solovay). The projection of a tree with a homogeneity system for `δ` has complementing trees for every forcing notion
in `V_δ`. -/
theorem IsHomSys.isCompl [Countable V] {ℙ : ForcingNotion V} {δ Z Y T μ : V} (hδ : IsLim δ) (hω : omega ∈ δ) (hP : ℙ.P ∈ Vs δ) (hY : IsOrd Y)
    (h : IsHomSys δ Z omega Y T μ) : ∃ T₀ T₁ α, IsCompl ℙ (proj T Y) T₀ T₁ α := by
  -- the pairs in `T`
  obtain ⟨T', hT', hT⟩ : ∃ T', (∀ s u, opair s u ∈ T' ↔ opair s u ∈ T) ∧ ∀ z, z ∈ T' → ∃ s u, z = opair s u :=
    ⟨sep T fun z => ∃ s u, z = opair s u, fun s u => (mem_sep).trans (and_iff_left ⟨s, u, rfl⟩), fun z hz => ((mem_sep).1 hz).2⟩
  have hpr : proj T Y = proj T' Y := ext fun x => by simp only [mem_proj, IsBranch, hT']
  rw [hpr]
  replace h := h.congr hT'
  clear hT' hpr
  obtain ⟨χ, hχ, hZχ, hPχ⟩ := exists_smallCard_above Z ℙ.P
  obtain ⟨α, π, hα, hπ, hran, -⟩ := exists_ordinal_enum (funcs Z χ)
  obtain ⟨ρ, -, hρ⟩ := exists_fn (R := fun z ξ => ξ ∈ α ∧ app π ξ = z) (funcs Z χ) fun z hz => by
    obtain ⟨ξ, hξ⟩ := mem_ran.1 (hran ▸ hz)
    obtain ⟨ξ', hξ', h1⟩ := hπ.mem_iff.1 hξ
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    exact ⟨ξ, hξ', rfl⟩
  have hTY := h.isTreeOn hT
  have hYα : Y ⊆ α ∪ Y := fun z hz => mem_union.2 (.inr hz)
  refine ⟨T', iniTree (α ∪ Y) (CondD Z μ π), α ∪ Y, IsCompl.of_forall (fun x hx => mem_Rl.2 (mem_proj.1 hx).1) (hα.union hY) (hTY.mono hYα) (isTreeOn_iniTree (by prove_def))
    (fun x hx => hTY.proj_eq hYα ▸ hx) (fun x hx => h.not_mem_projM hx) fun G x hx => ?_⟩
  by_cases hxT : x ∈ proj (G.chkEmb T') (G.chkEmb Y)
  · refine .inl ?_
    rwa [(G.chkEmb.isTreeOn hTY).proj_eq (G.chkEmb.subset_iff.2 hYα)]
  · exact .inr (h.mem_proj_chk G hδ hω hP hχ hZχ hPχ (fun z hz => ⟨mem_union.2 (.inl (hρ z hz).1), (hρ z hz).2⟩) hx hxT)

/-! ### Complementing trees -/

theorem IsCompl.symm {ℙ : ForcingNotion V} {A T₀ T₁ α : V} (h : IsCompl ℙ A T₀ T₁ α) : IsCompl ℙ (Rl V \ A) T₁ T₀ α := by
  have h1 : ∀ {W : Type u} [L.Structure W] [IsZF W] {B X : W}, B ⊆ X → X \ (X \ B) = B := fun {W} _ _ {B X} hB => ext fun z => by
    rw [mem_sdiff, mem_sdiff]
    exact ⟨fun ⟨h2, h3⟩ => by_contra fun h4 => h3 ⟨h2, h4⟩, fun h2 => ⟨hB z h2, fun h3 => h3.2 h2⟩⟩
  refine ⟨h.isOrd, h.tree₁, h.tree₀, h.proj₁, ?_, fun G => ?_⟩
  · rw [h.proj₀, h1]; exact fun x hx => mem_Rl.2 (mem_proj.1 (h.proj₀ ▸ hx)).1
  · rw [h.generic G, h1]; exact fun x hx => mem_Rl.2 (mem_proj.1 hx).1

/-- Every set has the property of Baire in the empty space. -/
theorem hasBP_of_empty {X τ B : V} (hτ : IsTop X τ) (hX : ¬ ∃ x, x ∈ X) : HasBP X τ B :=
  ⟨X, hτ.2.1, lam omega fun _ => ∅, isFn_lam _, fun k hk => by
    rw [show app (lam omega fun _ => (∅ : V)) k = ∅ from app_lam hk]
    exact fun U hU hU' => ⟨U, hU, hU', Subset.refl _, fun x _ => notMem_empty x⟩, fun x hx => (hX ⟨x, hx⟩).elim⟩

open OpenForcing in
/-- **The property of Baire in one space.** If there are complementing trees for `A` and the forcing notion of the nonempty open sets of a space, then the preimage of `A` under
every continuous function on this space has the property of Baire. -/
theorem IsCompl.hasBP [Countable V] {X τ f A T₀ T₁ α : V} {hτ : IsTop X τ} {hX : ∃ x, x ∈ X} (hT : IsCompl (opF hτ hX) A T₀ T₁ α) (hf : IsContR X τ f) :
    HasBP X τ (pre X f A) := by
  let ℙ := opF hτ hX
  obtain ⟨F₀, hF₀, hF₀a, hF₀b, hF₀c⟩ := exists_forcesBranch hτ hX f T₀ α
  obtain ⟨F₁, hF₁, hF₁a, hF₁b, hF₁c⟩ := exists_forcesBranch hτ hX f T₁ α
  obtain ⟨D, hD, hDa, hDb, hDc⟩ := exists_forcesRst ℙ
  have hF₀' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => F₀ (f c) (g c) := fun hf hg => DP.comp₂ hF₀ hf hg
  have hF₁' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => F₁ (f c) (g c) := fun hf hg => DP.comp₂ hF₁ hf hg
  have hD' : ∀ {n : ℕ} {f g h k : (Fin n → V) → V}, DT f → DT g → DT h → DT k → DP fun c => D (f c) (g c) (h c) (k c) :=
    fun hf hg hh hk => hD.subst (t := ![_, _, _, _]) fun i => by fin_cases i <;> assumption
  -- a maximal disjoint family of open sets that decide the tree
  let S : V := sep ℙ.P fun U => ∃ σ, F₀ U σ ∨ F₁ U σ
  have hS : ∀ U, U ∈ S ↔ U ∈ ℙ.P ∧ ∃ σ, F₀ U σ ∨ F₁ U σ := fun U => mem_sep
  have hSd : ∀ W, W ∈ ℙ.P → ∃ U, Le ℙ.P ℙ.R U W ∧ U ∈ S := fun W hW => by
    obtain ⟨H, hH⟩ := exists_generic ℙ hW
    have h1 : gR H f ∈ proj (H.chkEmb T₀) (H.chkEmb α) ∨ gR H f ∈ proj (H.chkEmb T₁) (H.chkEmb α) := by
      by_cases h : gR H f ∈ proj (H.chkEmb T₁) (H.chkEmb α)
      · exact .inr h
      · exact .inl (hT.generic H ▸ mem_sdiff.2 ⟨mem_Rl.2 (isFunc_gR H hf), h⟩)
    obtain ⟨σ, U, hU, h2⟩ : ∃ σ U, U ∈ H ∧ (F₀ U σ ∨ F₁ U σ) := by
      rcases h1 with h1 | h1
      · obtain ⟨-, y, hy⟩ := mem_proj.1 h1
        obtain ⟨σ, rfl⟩ := H.val_surjective y
        obtain ⟨U, hU, h2⟩ := hF₀b H σ hy
        exact ⟨σ, U, hU, .inl h2⟩
      · obtain ⟨-, y, hy⟩ := mem_proj.1 h1
        obtain ⟨σ, rfl⟩ := H.val_surjective y
        obtain ⟨U, hU, h2⟩ := hF₁b H σ hy
        exact ⟨σ, U, hU, .inr h2⟩
    obtain ⟨Z, -, h3, h4⟩ := H.dir hH hU
    exact ⟨Z, h3, (hS _).2 ⟨h3.1, σ, h2.imp (hF₀c _ _ _ · h4) (hF₁c _ _ _ · h4)⟩⟩
  obtain ⟨M, hMS, hMd, hMm⟩ := exists_max_disjoint S fun U hU => (mem_opF.1 ((hS U).1 hU).1).2
  have hMP : ∀ U, U ∈ M → U ∈ τ ∧ ∃ x, x ∈ U := fun U hU => mem_opF.1 ((hS U).1 (hMS U hU)).1
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun U σ => F₀ U σ ∨ F₁ U σ) M fun U hU => ((hS U).1 (hMS U hU)).2
  -- the open sets that decide the restriction to `n`
  let E : V → V → V → Prop := fun n W U => W ⊆ U ∧ (∃ s, ∀ z, z ∈ W → rst (app f z) n = s) ∧ ∃ t, D W (app g U) n t
  have hE : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => E (f c) (g c) (h c) := fun h1 h2 h3 => by
    simp only [E]; prove_def
  let O : V → V := fun n => sUnion (sep τ fun W => ∃ U, U ∈ M ∧ E n W U)
  have hO : ∀ n x, x ∈ O n ↔ ∃ W, (W ∈ τ ∧ ∃ U, U ∈ M ∧ E n W U) ∧ x ∈ W := fun n x => by
    simp only [O]; rw [mem_sUnion]; exact exists_congr fun W => and_congr_left fun _ => mem_sep
  have hOd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => O (f c) := fun h1 => by simp only [O]; prove_def
  let N : V := lam omega fun n => X \ O n
  have hN : ∀ n, n ∈ (omega : V) → app N n = X \ O n := fun n hn => app_lam hn
  let Q : V := sUnion (sep M fun U => F₀ U (app g U))
  have hQ : ∀ x, x ∈ Q ↔ ∃ U, (U ∈ M ∧ F₀ U (app g U)) ∧ x ∈ U := fun x => by
    simp only [Q]; rw [mem_sUnion]; exact exists_congr fun W => and_congr_left fun _ => mem_sep
  refine ⟨Q, hτ.2.2.2 _ fun U hU => (hMP U ((mem_sep).1 hU).1).1, N, isFn_lam _, fun n hn W hW ⟨x, hx⟩ => ?_, fun x hx hxN => ?_⟩
  · -- the complement of `O n` is nowhere dense
    have hWP : W ∈ ℙ.P := mem_opF.2 ⟨hW, x, hx⟩
    obtain ⟨U', hU', hU'S⟩ := hSd W hWP
    obtain ⟨U, hU, x₁, hx₁, hx₁'⟩ := hMm U' hU'S
    have hI : U' ∩ U ∈ τ := hτ.2.2.1 _ _ (mem_opF.1 hU'.1).1 (hMP U hU).1
    obtain ⟨Z, hZ, hxZ, hZI, hZc⟩ := exists_const_rst hτ hf hI (mem_inter.2 ⟨hx₁, hx₁'⟩) hn
    have hZP : Z ∈ ℙ.P := mem_opF.2 ⟨hZ, x₁, hxZ⟩
    obtain ⟨H, hH⟩ := exists_generic ℙ hZP
    have hZU : Le ℙ.P ℙ.R Z U := le_opF.2 ⟨hZP, mem_opF.2 (hMP U hU), fun z hz => (mem_inter.1 (hZI z hz)).2⟩
    have hUH : U ∈ H := H.up hH hZU
    have hn' := H.chkEmb.mem_omega_iff.2 hn
    have h1 : IsFunc (H.val (app g U)) omega (H.chkEmb α) := (hg U hU).elim (fun h => (hF₀a _ _ h H hUH).1)
      fun h => (hF₁a _ _ h H hUH).1
    obtain ⟨t, -, ht⟩ := H.chkEmb.exists_fin_func hn (h1.rst (mem_omega_subset hn'))
    obtain ⟨Z₁, hZ₁, h2⟩ := hDb H _ _ _ ht
    obtain ⟨Z₂, -, h3, h4⟩ := H.dir hH hZ₁
    obtain ⟨h5, x₂, hx₂⟩ := mem_opF.1 h3.1
    have h6 : Z₂ ⊆ Z := (le_opF.1 h3).2.2
    refine ⟨Z₂, h5, ⟨x₂, hx₂⟩, fun z hz => (le_opF.1 hU').2.2 z (mem_inter.1 (hZI z (h6 z hz))).1, fun z hz hz' => ?_⟩
    rw [hN n hn, mem_sdiff] at hz'
    exact hz'.2 ((hO _ _).2 ⟨Z₂, ⟨h5, U, hU, fun z hz => (mem_inter.1 (hZI z (h6 z hz))).2,
      ⟨_, fun z hz => hZc z (h6 z hz)⟩, t, hDc _ _ _ _ _ h2 h4⟩, hz⟩)
  · -- outside these sets, membership in `A` is membership in `Q`
    have h1 : ∀ n, n ∈ (omega : V) → ∃ W, (W ∈ τ ∧ ∃ U, U ∈ M ∧ E n W U) ∧ x ∈ W := fun n hn => by
      by_contra h
      exact hxN n hn (by rw [hN n hn]; exact mem_sdiff.2 ⟨hx, fun h' => h ((hO _ _).1 h')⟩)
    obtain ⟨W₀, ⟨-, U, hU, hWU, -⟩, hxW₀⟩ := h1 ∅ empty_mem_omega
    have hxU := hWU x hxW₀
    have h2 : ∀ n, n ∈ (omega : V) → ∃ W, (W ∈ τ ∧ x ∈ W) ∧ W ⊆ U ∧ (∀ z, z ∈ W → rst (app f z) n = rst (app f x) n) ∧
        ∃ t, D W (app g U) n t := fun n hn => by
      obtain ⟨W, ⟨hW, U₁, hU₁, h2, ⟨s, h3⟩, h4⟩, hxW⟩ := h1 n hn
      obtain rfl := hMd U₁ U x hU₁ hU (h2 x hxW) hxU
      exact ⟨W, ⟨hW, hxW⟩, h2, fun z hz => (h3 z hz).trans (h3 x hxW).symm, h4⟩
    have hUτ := (hMP U hU).1
    have h3 : ∀ {T}, IsTreeOn T α → (∀ H : Generic ℙ, U ∈ H → IsBranch (H.chkEmb T) (H.chkEmb α) (gR H f)
        (H.val (app g U))) → app f x ∈ proj T α := fun hT' hB =>
      mem_proj_of_decided hf hUτ hB hx (D := fun W n t => D W (app g U) n t) (by prove_def)
        (fun W n t h H hH => hDa _ _ _ _ h H hH) h2
    have h4 : F₀ U (app g U) → app f x ∈ A := fun h => hT.proj₀ ▸ h3 hT.tree₀ (hF₀a _ _ h)
    rw [mem_pre, and_iff_right hx, hQ]
    refine ⟨fun h5 => ⟨U, ⟨hU, (hg U hU).resolve_right fun h6 => ?_⟩, hxU⟩, fun ⟨U₁, ⟨hU₁, h5⟩, hxU₁⟩ => ?_⟩
    · have h7 := h3 hT.tree₁ (hF₁a _ _ h6)
      rw [hT.proj₁] at h7
      exact (mem_sdiff.1 h7).2 h5
    · obtain rfl := hMd U₁ U x hU₁ hU hxU₁ hxU
      exact h4 h5

end ZFC

end SetModel
