module

public import UltimateL.Basic.Determinacy.Games
public import UltimateL.Basic.Determinacy.Interleaving
public import UltimateL.Basic.UniversallyBaire.MartinSolovay
public import UltimateL.Basic.UniversallyBaire.BranchMeasures
public import UltimateL.Basic.UniversallyBaire.Agreement
public import UltimateL.Basic.UniversallyBaire.Closure
public import UltimateL.Basic.UniversallyBaire.GenericPoints
public import UltimateL.Basic.Forcing.GenericExtension

/-!
# Real quantifiers and universally Baire sets

If there are arbitrarily large Woodin cardinals, the universally Baire sets are closed under projections: for a universally Baire set `B` and a closed relation, given by
a set `R` of pairs of finite sequences, the set of the reals `x` with `R (x ↾ n) (z ↾ n)` for all `n`, for some `z ∈ B`, is universally Baire (`IsUB.exists_closed`).

* `exists_trivial_ext`: a model is a generic extension of itself.
* `isUB_of_systems`: the theorem of Martin and Solovay for sets of `V`: a set of reals that is defined by countable systems of arbitrarily complete measures is universally Baire.
* `zp u t`, `pshM κ u U`: the sequence of the pairs `⟨u k, t k⟩`, and the image of a measure `U` under `t ↦ zp u t`.

## References

* J. R. Steel, *The derived model theorem*, Sections 1 and 2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### Countable systems of measures for sets of `V` -/

/-- A set `A` of reals is defined by a sequence `σ` of elements of `c` and a set `E` of pairs of a number and a finite sequence: `x ∈ A` when some `e` with
`(e n, x ↾ n) ∈ E` for all `n` gives a countably complete sequence `⟨σ (e n)⟩`. -/
def SysP (A c : V) : Prop := ∃ σ E : V, IsFunc σ omega c ∧ E ⊆ prod omega (fins (prod omega omega)) ∧ ∀ x, IsFunc x omega omega → (x ∈ A ↔ ∃ e, IsFunc e omega omega ∧
  CC (lam omega fun n => app σ (app e n)) ∧ ∀ n, n ∈ (omega : V) → opair (app e n) (rst x n) ∈ E)

theorem UP.sysP : UP.{u} fun _ (c : Fin 2 → _) => SysP (c 0) (c 1) := by unfold SysP CC Thr; prove_up

theorem UP.isUB₁ : UP.{u} fun _ (c : Fin 1 → _) => IsUB (c 0) := by unfold IsUB HasBP IsNwd IsContR IsOpenR IsTop SetModel.pre; prove_up

/-! ### Images of measures -/

/-- The sequence of the pairs `⟨u k, t k⟩` for `k` in the domain of `u`. -/
noncomputable def zp (u t : V) : V := lam (dom u) fun k => opair (app u k) (app t k)

@[defn] protected theorem DT.zp {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => zp (f c) (g c) := by unfold SetModel.zp; prove_def

/-- The image of the measure `U` on `V_κ` under `t ↦ zp u t`. -/
noncomputable def pshM (κ u U : V) : V := sep (power (Vs κ)) fun X => sep (Vs κ) (fun t => zp u t ∈ X) ∈ U

@[defn] protected theorem DT.pshM {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => pshM (f c) (g c) (h c) := by
  unfold SetModel.pshM; prove_def

theorem mem_pshM {κ u U X : V} : X ∈ pshM κ u U ↔ X ⊆ Vs κ ∧ sep (Vs κ) (fun t => zp u t ∈ X) ∈ U := by rw [pshM, mem_sep, mem_power]

theorem zp_mem_Vs {κ u t : V} (hκ : IsLim κ) (hu : u ∈ Vs κ) (ht : t ∈ Vs κ) : zp u t ∈ Vs κ := by
  have h1 : ∀ {f : V}, f ∈ Vs κ → power (sUnion (sUnion (sUnion f))) ∈ Vs κ := fun hf => power_mem_Vs hκ (sUnion_mem_Vs hκ (sUnion_mem_Vs hκ (sUnion_mem_Vs hκ hf)))
  have h2 : ∀ {f k : V}, app f k ∈ power (sUnion (sUnion (sUnion f))) := fun {f k} => mem_power.2 fun z hz => by
    obtain ⟨y, hy, hz⟩ := mem_app.1 hz
    exact mem_sUnion.2 ⟨y, mem_sUnion_sUnion_right hy, hz⟩
  have h3 : IsFunc (zp u t) (dom u) (prod (power (sUnion (sUnion (sUnion u)))) (power (sUnion (sUnion (sUnion t))))) :=
    (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact opair_mem_prod.2 ⟨h2, h2⟩
  have h4 : dom u ⊆ sUnion (sUnion u) := fun k hk => by
    obtain ⟨b, hb⟩ := mem_dom.1 hk
    exact mem_sUnion.2 ⟨upair k k, mem_sUnion.2 ⟨_, hb, mem_upair.2 (.inl rfl)⟩, by simp⟩
  exact isTrans_mem_Vs hκ h3.1 (prod_mem_Vs hκ (isTrans_mem_Vs hκ h4 (sUnion_mem_Vs hκ (sUnion_mem_Vs hκ hu))) (prod_mem_Vs hκ (h1 hu) (h1 ht)))

theorem isCM_pshM {κ u U : V} (hκ : IsLim κ) (hu : u ∈ Vs κ) (hU : IsCM κ (Vs κ) U) : IsCM κ (Vs κ) (pshM κ u U) where
  sub Z hZ := (mem_pshM.1 hZ).1
  up Z Z' hZ h h' := mem_pshM.2 ⟨h', hU.up _ _ (mem_pshM.1 hZ).2 (fun t ht => (mem_sep).2 ⟨((mem_sep).1 ht).1, h _ ((mem_sep).1 ht).2⟩) fun t ht => ((mem_sep).1 ht).1⟩
  inter I F hI hF := by
    refine mem_pshM.2 ⟨fun y hy => ((mem_sep).1 hy).1, ?_⟩
    have h1 := hU.inter I (lam I fun i => sep (Vs κ) fun t => zp u t ∈ app F i) hI fun i hi => by rw [app_lam hi]; exact (mem_pshM.1 (hF i hi)).2
    refine hU.up _ _ h1 (fun t ht => ?_) fun t ht => ((mem_sep).1 ht).1
    obtain ⟨h2, h3⟩ := (mem_sep).1 ht
    refine (mem_sep).2 ⟨h2, (mem_sep).2 ⟨zp_mem_Vs hκ hu h2, fun i hi => ?_⟩⟩
    have h4 := h3 i hi
    rw [app_lam hi] at h4
    exact ((mem_sep).1 h4).2
  union I F hI hF h := by
    obtain ⟨i, hi, h1⟩ := hU.union I (lam I fun i => sep (Vs κ) fun t => zp u t ∈ app F i) hI (fun i hi => by rw [app_lam hi]; exact fun t ht => ((mem_sep).1 ht).1)
      (hU.up _ _ (mem_pshM.1 h).2 (fun t ht => by
        obtain ⟨h2, h3⟩ := (mem_sep).1 ht
        obtain ⟨-, i, hi, h4⟩ := (mem_sep).1 h3
        exact (mem_sep).2 ⟨h2, i, hi, by rw [app_lam hi]; exact (mem_sep).2 ⟨h2, h4⟩⟩) fun t ht => ((mem_sep).1 ht).1)
    rw [app_lam hi] at h1
    exact ⟨i, hi, mem_pshM.2 ⟨hF i hi, h1⟩⟩

/-! ### Projections -/

theorem zp_rst {z g n : V} (hz : IsFunc z omega omega) (hn : n ∈ (omega : V)) :
    zp (rst z n) (rst g n) = rst (lam omega fun k => opair (app z k) (app (rst g n) k)) n := by
  have hd : dom (rst z n) = n := (hz.rst (mem_omega_subset hn)).dom_eq
  rw [rst_lam (by prove_def) (mem_omega_subset hn), zp, hd]
  exact (isFn_lam _).ext (isFn_lam _) fun k hk => by rw [app_lam hk, app_lam hk, hz.app_rst (mem_omega_subset hn) hk]

/-! ### Pairs of reals and quantifiers over the reals -/

/-- The even part of a real: `k ↦ w(2k)`. -/
noncomputable def evn (w : V) : V := lam omega fun k => app w (dbl k)

/-- The odd part of a real: `k ↦ w(2k + 1)`. -/
noncomputable def odd (w : V) : V := lam omega fun k => app w (succ (dbl k))

@[defn] protected theorem DT.evn {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => evn (f c) := by unfold SetModel.evn; prove_def
@[defn] protected theorem DT.odd {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => odd (f c) := by unfold SetModel.odd; prove_def

theorem isFunc_evn {w M : V} (hw : IsFunc w omega M) : IsFunc (evn w) omega M := (isFn_lam _).isFunc fun k hk => by
  rw [app_lam hk]; exact hw.app_mem (dbl_mem hk)

theorem isFunc_odd {w M : V} (hw : IsFunc w omega M) : IsFunc (odd w) omega M := (isFn_lam _).isFunc fun k hk => by
  rw [app_lam hk]; exact hw.app_mem (succ_mem_omega (dbl_mem hk))

end ZF

section ZFC

variable [IsZFC V]

/-- A countable model is a generic extension of itself. -/
theorem exists_trivial_ext [Countable V] : ∃ (ℙ : ForcingNotion V) (G : Generic ℙ) (e : G.Ext ≃[L] V), ∀ x, e (G.chkEmb x) = x := by
  let ℙ : ForcingNotion V := ⟨upair ∅ ∅, prod (upair ∅ ∅) (upair ∅ ∅), ⟨⟨∅, by simp⟩, fun p hp => ⟨hp, hp, opair_mem_prod.2 ⟨hp, hp⟩⟩,
    fun p q r h1 h2 => ⟨h1.1, h2.2.1, opair_mem_prod.2 ⟨h1.1, h2.2.1⟩⟩⟩⟩
  have h0 : (∅ : V) ∈ ℙ.P := show (∅ : V) ∈ upair (∅ : V) ∅ by simp
  obtain ⟨G, hG⟩ := exists_generic ℙ h0
  obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := G) (W := V) (i := id) ⟨fun _ _ => Iff.rfl, fun _ w _ => ⟨w, rfl⟩, upair ∅ ∅, fun w => by
    constructor
    · intro hw
      rw [mem_upair, or_self] at hw
      exact ⟨∅, hG, hw⟩
    · rintro ⟨p, hp, rfl⟩
      exact G.mem_P hp, fun N _ hN _ _ w => hN w⟩
  exact ⟨ℙ, G, e, he⟩

/-- **Countable systems of measures define universally Baire sets** (Martin and Solovay), for sets of `V`. -/
theorem isUB_of_systems [Countable V] {A : V} (hA : A ⊆ Rl V) (h : ∀ a : V, ∃ κ, IsLim κ ∧ omega ∈ κ ∧ a ∈ Vs κ ∧ SysP A (cms κ (Vs κ))) : IsUB A := by
  obtain ⟨ℙ, G, e, he⟩ := exists_trivial_ext (V := V)
  let e' : G.Ext ↪ₑ[L] V := e.toElementaryEmbedding
  have hs : e' (e.symm A) = A := e.apply_symm_apply A
  have h1 : IsUB (e.symm A) := by
    refine G.isUB_of_measures ?_ fun a => ?_
    · have h2 := (UP.map_iff (P := fun _ (c : Fin 1 → _) => c 0 ⊆ Rl _) (by prove_up) e' ![e.symm A]).1 (by
        change e' (e.symm A) ⊆ Rl V; rw [hs]; exact hA)
      exact h2
    · obtain ⟨κ, h1, h2, h3, h4⟩ := h a
      refine ⟨κ, h1, h2, h3, ?_⟩
      exact (UP.sysP.map_iff e' ![e.symm A, G.chkEmb (cms κ (Vs κ))]).1 (by
        change SysP (e' (e.symm A)) (e' (G.chkEmb (cms κ (Vs κ)))); rw [hs]; exact (he (cms κ (Vs κ))).symm ▸ h4)
  have h2 := (UP.isUB₁.map_iff e' ![e.symm A]).2 h1
  change IsUB (e' (e.symm A)) at h2
  rwa [hs] at h2

theorem FinSeq_omega_leC : FinSeq (omega : V) ≼ᶜ omega := by
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  have hs := hω₁.smallCard
  have hω : SizeLt (omega : V) ω₁ := SmallCard.of_countable hs (.refl _)
  refine (leC_of_subset fun s hs => ?_).trans (hω₁.sizeLt_iff.1 (fins_sizeLt hs (SmallCard.prod hs hω hω)))
  obtain ⟨k, hk, h1⟩ := mem_FinSeq.1 hs
  refine fins_mono (fun z hz => ?_) _ (h1.mem_fins hk)
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
  exact opair_mem_prod.2 ⟨mem_omega_subset hk _ ha, hb⟩

/-- **Projections of universally Baire sets.** Suppose that there are arbitrarily large Woodin cardinals, `B` is universally Baire, and `R` is a set of pairs of finite
sequences. The set of the reals `x` such that some `z ∈ B` has `(x ↾ n, z ↾ n) ∈ R` for all `n` is universally Baire. -/
theorem IsUB.exists_closed [Countable V] (hW : ManyWoodin V) {B : V} (hB : IsUB B) (R : V) :
    IsUB (sep (Rl V) fun x => ∃ z, z ∈ B ∧ ∀ n, n ∈ (omega : V) → opair (rst x n) (rst z n) ∈ R) := by
  by_cases hBe : ∀ x, x ∉ B
  · rw [show (sep (Rl V) fun x => ∃ z, z ∈ B ∧ ∀ n, n ∈ (omega : V) → opair (rst x n) (rst z n) ∈ R) = ∅ from
      eq_empty_iff.2 fun x hx => let ⟨z, hz, _⟩ := ((mem_sep).1 hx).2; hBe z hz]
    exact isUB_empty
  refine isUB_of_systems (fun x hx => ((mem_sep).1 hx).1) fun a => ?_
  obtain ⟨δ, haδ, hδW⟩ := hW (rk a) (isOrd_rk a)
  obtain ⟨κ, T, hκa, -, hκ, hω, hT, hTB, h1⟩ := exists_tree_measures hδW.hasStrongEmb hB haδ
  obtain ⟨σ, hσ, h1⟩ := h1.resolve_left hBe
  refine ⟨κ, hκ, hω, (mem_Vs hκ.1).2 hκa, ?_⟩
  have hfs : ∀ {x k : V}, IsFunc x omega omega → k ∈ (omega : V) → rst x k ∈ FinSeq (omega : V) := fun hx hk => mem_FinSeq.2 ⟨_, hk, hx.rst (mem_omega_subset hk)⟩
  have hfsκ : ∀ {s : V}, s ∈ FinSeq (omega : V) → s ∈ Vs κ := fun hs => by
    obtain ⟨k, hk, h⟩ := mem_FinSeq.1 hs
    exact isTrans_mem_Vs hκ h.1 (prod_mem_Vs hκ (ord_mem_Vs hκ (hκ.1.trans hk hω)) (ord_mem_Vs hκ hω))
  -- the enumeration of the pairs of a measure and a finite sequence
  obtain ⟨D, hD, hDm, hDs⟩ : ∃ D : V, IsFn D omega ∧ (∀ i, i ∈ (omega : V) → pfst (app D i) ∈ (omega : V) ∧ psnd (app D i) ∈ FinSeq (omega : V)) ∧
      ∀ m s, m ∈ (omega : V) → s ∈ FinSeq (omega : V) → ∃ i, i ∈ (omega : V) ∧ app D i = opair m s := by
    obtain ⟨D, hD, h2, h3⟩ := exists_enum_omega (opair ∅ ∅) ((prod_leC (.refl (omega : V)) FinSeq_omega_leC).trans omega_prod_leC)
    refine ⟨D, hD, fun i hi => ?_, fun m s hm hs => h3 _ (opair_mem_prod.2 ⟨hm, hs⟩)⟩
    rcases h2 i hi with h | h
    · obtain ⟨m, s, hm, hs, h⟩ := mem_prod.1 h
      rw [h, pfst_opair, psnd_opair]; exact ⟨hm, hs⟩
    · rw [h, pfst_opair, psnd_opair]; exact ⟨empty_mem_omega, empty_mem_FinSeq _⟩
  obtain ⟨σ', hσ', hσ'a⟩ : ∃ σ' : V, IsFunc σ' omega (cms κ (Vs κ)) ∧ ∀ i, i ∈ (omega : V) → app σ' i = pshM κ (psnd (app D i)) (app σ (pfst (app D i))) :=
    ⟨lam omega fun i => pshM κ (psnd (app D i)) (app σ (pfst (app D i))), (isFn_lam _).isFunc fun i hi => by
      rw [app_lam hi]; exact mem_cms.2 (isCM_pshM hκ (hfsκ (hDm i hi).2) (mem_cms.1 (hσ.app_mem (hDm i hi).1))), fun i hi => app_lam hi⟩
  obtain ⟨E, hE⟩ : ∃ E : V, ∀ i s, opair i s ∈ E ↔ (i ∈ (omega : V) ∧ s ∈ fins (prod (omega : V) omega)) ∧ dom (psnd (app D i)) = dom s ∧
      (∀ k, k ∈ succ (dom s) → opair (rst s k) (rst (psnd (app D i)) k) ∈ R) ∧ sep (Vs κ) (fun t => opair (psnd (app D i)) t ∈ T) ∈ app σ (pfst (app D i)) :=
    ⟨sep (prod omega (fins (prod omega omega))) fun p => dom (psnd (app D (pfst p))) = dom (psnd p) ∧
      (∀ k, k ∈ succ (dom (psnd p)) → opair (rst (psnd p) k) (rst (psnd (app D (pfst p))) k) ∈ R) ∧
        sep (Vs κ) (fun t => opair (psnd (app D (pfst p))) t ∈ T) ∈ app σ (pfst (app D (pfst p))), fun i s => by
      rw [mem_sep, opair_mem_prod]; simp only [pfst_opair, psnd_opair]⟩
  refine ⟨σ', sep E fun p => p ∈ prod omega (fins (prod omega omega)), hσ', fun p hp => ((mem_sep).1 hp).2, fun x hx => ?_⟩
  have hE' : ∀ i s, opair i s ∈ sep E (fun p => p ∈ prod omega (fins (prod omega omega))) ↔ opair i s ∈ E := fun i s => by
    rw [mem_sep, opair_mem_prod]; exact and_iff_left_of_imp fun h => ((hE i s).1 h).1
  simp only [hE']
  have hdx : ∀ {y n : V}, IsFunc y omega omega → n ∈ (omega : V) → dom (rst y n) = n := fun hy hn => (hy.rst (mem_omega_subset hn)).dom_eq
  rw [mem_sep, mem_Rl, and_iff_right hx]
  constructor
  · rintro ⟨z, hz, hR⟩
    have hzr := mem_Rl.1 (hB.1 z hz)
    obtain ⟨e, he, hcc, hZ⟩ := h1 z hz
    obtain ⟨e', he', he'D⟩ := exists_fn (R := fun n i => i ∈ (omega : V) ∧ app D i = opair (app e n) (rst z n)) omega fun n hn => hDs _ _ (he.app_mem hn) (hfs hzr hn)
    refine ⟨e', he'.isFunc fun n hn => (he'D n hn).1, fun B' hB' => ?_, fun n hn => ?_⟩
    · obtain ⟨g, hg, m, hm, h2⟩ := hcc (lam omega fun n => sep (Vs κ) fun t => zp (rst z n) t ∈ app B' n) fun n hn => by
        have h3 := hB' n hn
        rw [app_lam hn, hσ'a _ (he'D n hn).1, (he'D n hn).2, pfst_opair, psnd_opair] at h3
        rw [app_lam hn, app_lam hn]; exact (mem_pshM.1 h3).2
      refine ⟨lam omega fun k => opair (app z k) (app g k), isFn_lam _, m, hm, fun n hn hmn => ?_⟩
      have h3 := h2 n hn hmn
      rw [app_lam hn] at h3
      have h4 := ((mem_sep).1 h3).2
      have h5 : rst (lam omega fun k => opair (app z k) (app (rst g n) k)) n = rst (lam omega fun k => opair (app z k) (app g k)) n := by
        rw [rst_lam (by prove_def) (mem_omega_subset hn), rst_lam (by prove_def) (mem_omega_subset hn)]
        exact (isFn_lam _).ext (isFn_lam _) fun k hk => by rw [app_lam hk, app_lam hk, hg.app_rst (mem_omega_subset hn) hk]
      rwa [zp_rst hzr hn, h5] at h4
    · obtain ⟨hi, hi'⟩ := he'D n hn
      obtain ⟨Z, hZ1, hZ2⟩ := hZ n hn
      have hU := mem_cms.1 (hσ.app_mem (he.app_mem hn))
      rw [hE, hi', pfst_opair, psnd_opair, hdx hx hn, hdx hzr hn]
      refine ⟨⟨hi, ?_⟩, rfl, fun k hk => ?_, hU.up _ _ hZ1 (fun t ht => (mem_sep).2 ⟨hU.sub _ hZ1 t ht, hZ2 t ht⟩) fun t ht => ((mem_sep).1 ht).1⟩
      · refine fins_mono (fun w hw => ?_) _ ((hx.rst (mem_omega_subset hn)).mem_fins hn)
        obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hw
        exact opair_mem_prod.2 ⟨mem_omega_subset hn _ ha, hb⟩
      · have hkn : k ⊆ n := (mem_succ.1 hk).elim (fun h => (isOrd_of_mem_omega hn).1 k h) fun h => h ▸ Subset.refl _
        rw [rst_rst hkn, rst_rst hkn]
        exact hR k (mem_omega_subset (succ_mem_omega hn) _ hk)
  · rintro ⟨e', he', hcc, h2⟩
    have h3 := fun n hn => (hE _ _).1 (h2 n hn)
    obtain ⟨y, hy, m, hm, h4⟩ := hcc (lam omega fun n => sep (Vs κ) fun w => ∃ t, t ∈ Vs κ ∧ opair (psnd (app D (app e' n))) t ∈ T ∧ w = zp (psnd (app D (app e' n))) t) fun n hn => by
      have hi := he'.app_mem hn
      rw [app_lam hn, app_lam hn, hσ'a _ hi]
      have hU := mem_cms.1 (hσ.app_mem (hDm _ hi).1)
      refine mem_pshM.2 ⟨fun w hw => ((mem_sep).1 hw).1, hU.up _ _ (h3 n hn).2.2.2 (fun t ht => ?_) fun t ht => ((mem_sep).1 ht).1⟩
      obtain ⟨ht, ht'⟩ := (mem_sep).1 ht
      exact (mem_sep).2 ⟨ht, (mem_sep).2 ⟨zp_mem_Vs hκ (hfsκ (hDm _ hi).2) ht, t, ht, ht', rfl⟩⟩
    -- the two coordinates of the thread
    have h5 : ∀ n, n ∈ (omega : V) → m ⊆ n → ∃ s t, IsFunc s n omega ∧ IsFunc t n δ ∧ opair s t ∈ T ∧ (∀ k, k ∈ n → app y k = opair (app s k) (app t k)) ∧
        ∀ k, k ∈ succ n → opair (rst x k) (rst s k) ∈ R := fun n hn hmn => by
      have h6 := h4 n hn hmn
      rw [app_lam hn] at h6
      obtain ⟨-, t, -, htT, h7⟩ := (mem_sep).1 h6
      obtain ⟨n', hn', hs, ht⟩ := hT.exists_of_mem htT
      obtain ⟨-, h8, h9, -⟩ := h3 n hn
      rw [hdx hx hn] at h8 h9
      have h10 : n' = n := hs.dom_eq.symm.trans h8
      rw [h10] at hs ht
      refine ⟨_, t, hs, ht, htT, fun k hk => ?_, fun k hk => ?_⟩
      · rw [← hy.app_rst (mem_omega_subset hn) hk, h7, zp, app_lam (by rw [h8]; exact hk)]
      · have h11 := h9 k hk
        rwa [rst_rst ((mem_succ.1 hk).elim (fun h => (isOrd_of_mem_omega hn).1 k h) fun h => h ▸ Subset.refl _)] at h11
    have hz : IsFunc (lam omega fun k => pfst (app y k)) omega (omega : V) := (isFn_lam _).isFunc fun k hk => by
      obtain ⟨n, hn, hmn, hkn⟩ := exists_omega_max hm hk
      obtain ⟨s, t, hs, -, -, h6, -⟩ := h5 n hn hmn
      rw [app_lam hk, h6 k hkn, pfst_opair]; exact hs.app_mem hkn
    have hg : IsFunc (lam omega fun k => psnd (app y k)) omega δ := (isFn_lam _).isFunc fun k hk => by
      obtain ⟨n, hn, hmn, hkn⟩ := exists_omega_max hm hk
      obtain ⟨s, t, -, ht, -, h6, -⟩ := h5 n hn hmn
      rw [app_lam hk, h6 k hkn, psnd_opair]; exact ht.app_mem hkn
    have h6 : ∀ n, n ∈ (omega : V) → opair (rst (lam omega fun k => pfst (app y k)) n) (rst (lam omega fun k => psnd (app y k)) n) ∈ T ∧
        opair (rst x n) (rst (lam omega fun k => pfst (app y k)) n) ∈ R := fun n hn => by
      obtain ⟨N, hN, hmN, hnN⟩ := exists_omega_max hm hn
      obtain ⟨s, t, hs, ht, htT, h7, h8⟩ := h5 N hN hmN
      have hNω := mem_omega_subset hN
      have hs' : rst (lam omega fun k => pfst (app y k)) N = s := (hz.rst hNω).ext hs fun k hk => by
        rw [hz.app_rst hNω hk, app_lam (hNω _ hk), h7 k hk, pfst_opair]
      have ht' : rst (lam omega fun k => psnd (app y k)) N = t := (hg.rst hNω).ext ht fun k hk => by
        rw [hg.app_rst hNω hk, app_lam (hNω _ hk), h7 k hk, psnd_opair]
      have hnN' := (isOrd_of_mem_omega hN).1 n hnN
      rw [← rst_rst (f := lam omega fun k => pfst (app y k)) hnN', ← rst_rst (f := lam omega fun k => psnd (app y k)) hnN', hs', ht']
      exact ⟨hT.2 _ _ n htT hn, h8 n (mem_succ.2 (.inl hnN))⟩
    exact ⟨_, hTB _ (mem_proj.2 ⟨hz, _, hg, fun n hn => (h6 n hn).1⟩), fun n hn => (h6 n hn).2⟩

/-- A pair of reals is given by one real. -/
theorem exists_pairR {x z : V} (hx : IsFunc x omega omega) (hz : IsFunc z omega omega) : ∃ w, IsFunc w omega (omega : V) ∧ evn w = x ∧ odd w = z := by
  obtain ⟨q, hq⟩ := exists_interleave (fun k => app x k) (fun k => app z k) (by prove_def) (by prove_def)
  have h1 : ∀ k, k ∈ (omega : V) → app (lam omega fun m => app q m) (dbl k) = app x k := fun k hk => by rw [app_lam (dbl_mem hk), (hq k hk).1]
  have h2 : ∀ k, k ∈ (omega : V) → app (lam omega fun m => app q m) (succ (dbl k)) = app z k := fun k hk => by
    rw [app_lam (succ_mem_omega (dbl_mem hk)), (hq k hk).2]
  refine ⟨lam omega fun m => app q m, (isFn_lam _).isFunc fun m hm => ?_, (isFn_lam _).ext hx.isFn fun k hk => by rw [app_lam hk, h1 k hk],
    (isFn_lam _).ext hz.isFn fun k hk => by rw [app_lam hk, h2 k hk]⟩
  obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hm
  · rw [h1 k hk]; exact hx.app_mem hk
  · rw [h2 k hk]; exact hz.app_mem hk

/-- **The projection of a universally Baire set along a real coordinate is universally Baire**, if there are arbitrarily large Woodin cardinals. -/
theorem IsUB.exists_real [Countable V] (hW : ManyWoodin V) {B : V} (hB : IsUB B) : IsUB (sep (Rl V) fun x => ∃ w, w ∈ B ∧ evn w = x) := by
  obtain ⟨R, hR⟩ : ∃ R : V, ∀ s t, s ∈ FinSeq (omega : V) → t ∈ FinSeq (omega : V) → (opair s t ∈ R ↔ ∀ k, k ∈ dom s → dbl k ∈ dom t → app t (dbl k) = app s k) :=
    ⟨sep (prod (FinSeq omega) (FinSeq omega)) fun p => ∀ k, k ∈ dom (pfst p) → dbl k ∈ dom (psnd p) → app (psnd p) (dbl k) = app (pfst p) k, fun s t hs ht => by
      rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair, and_iff_right ⟨hs, ht⟩]⟩
  have h := hB.exists_closed hW R
  rwa [show (sep (Rl V) fun x => ∃ z, z ∈ B ∧ ∀ n, n ∈ (omega : V) → opair (rst x n) (rst z n) ∈ R) = sep (Rl V) fun x => ∃ w, w ∈ B ∧ evn w = x from
    SetModel.ext fun x => by
      rw [mem_sep, mem_sep]
      refine and_congr_right fun hx => exists_congr fun w => and_congr_right fun hw => ?_
      have hx := mem_Rl.1 hx
      have hw := mem_Rl.1 (hB.1 w hw)
      have hd : ∀ {y n : V}, IsFunc y omega omega → n ∈ (omega : V) → dom (rst y n) = n := fun hy hn => (hy.rst (mem_omega_subset hn)).dom_eq
      constructor
      · intro h1
        refine (isFn_lam _).ext hx.isFn fun k hk => ?_
        obtain ⟨n, hn, hkn, h2⟩ := exists_omega_max (succ_mem_omega hk) (dbl_mem hk)
        have hk' : k ∈ n := hkn _ (mem_succ.2 (.inr rfl))
        have h3 := (hR _ _ (hx.rst_mem_FinSeq hn) (hw.rst_mem_FinSeq hn)).1 (h1 n hn) k (by rwa [hd hx hn]) (by rwa [hd hw hn])
        rw [hw.app_rst (mem_omega_subset hn) h2, hx.app_rst (mem_omega_subset hn) hk'] at h3
        rw [app_lam hk, h3]
      · rintro rfl n hn
        refine (hR _ _ (hx.rst_mem_FinSeq hn) (hw.rst_mem_FinSeq hn)).2 fun k hk h2 => ?_
        rw [hd hx hn] at hk
        rw [hd hw hn] at h2
        rw [hw.app_rst (mem_omega_subset hn) h2, hx.app_rst (mem_omega_subset hn) hk, evn, app_lam (mem_omega_subset hn _ hk)] ] at h

/-- The dual of `IsUB.exists_real`: a universal quantifier over the reals. -/
theorem IsUB.forall_real [Countable V] (hW : ManyWoodin V) {B : V} (hB : IsUB B) :
    IsUB (sep (Rl V) fun x => ∀ w, IsFunc w omega omega → evn w = x → w ∈ B) := by
  have h := (hB.compl.exists_real hW).compl
  rwa [show Rl V \ (sep (Rl V) fun x => ∃ w, w ∈ Rl V \ B ∧ evn w = x) = sep (Rl V) fun x => ∀ w, IsFunc w omega omega → evn w = x → w ∈ B from
    SetModel.ext fun x => by
      rw [mem_sdiff, mem_sep, mem_sep]
      refine and_congr_right fun hx => ?_
      constructor
      · intro h1 w hw he
        by_contra h2
        exact h1 ⟨hx, w, mem_sdiff.2 ⟨mem_Rl.2 hw, h2⟩, he⟩
      · rintro h1 ⟨-, w, hw, he⟩
        exact (mem_sdiff.1 hw).2 (h1 w (mem_Rl.1 (mem_sdiff.1 hw).1) he)] at h

end ZFC

end SetModel
