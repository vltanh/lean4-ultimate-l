module

public import UltimateL.Basic.HODWoodin.DegreeModels

/-!
# Determinacy in the models of the degrees

`V` is a model of ZF and AD, and `H_d` is the model of the sets that are hereditarily ordinal definable from `Y` and an element of the `Y`-degree `d` (`HY Y d`). A family is a
definable function `d ↦ A_d` on the degrees.

* `AD.least_family`: either for a cone no element of `K_{q ⌢ d}` is related to `d`, or the first related element `leastK Y q Q d` is a family of related elements for a cone. So a
  statement about all elements of these models for a cone is proved by refuting a family of counterexamples. `AD.least_ord_family` is the version for ordinals.
* `AD.cone_det`: the games in a family of sets `A_d ∈ H_d` are determined in `H_d`, for a cone.
* `AD.cone_choice`: if for a cone some real of `H_d` is in `A_d`, then there is one continuous function that sends every element of `d` into `A_d`, for a cone.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 5, for the theorem of Kechris and Solovay on determinacy in the models of
  the ordinal definable sets.
-/

@[expose] public section

namespace SetModel

universe u v

section

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Least counterexamples -/

/-- The first element of the model `K_{q ⌢ d}` with the property `Q d`. -/
noncomputable def leastK (Y q : V) (Q : V → V → Prop) (d : V) : V := pick (opair Y (snoc q d)) fun z => HD (opair Y (snoc q d)) z ∧ Q d z

@[defn] protected theorem DT.leastK {f g h : (Fin n → V) → V} {Q : (Fin n → V) → V → V → Prop} (hf : DT f) (hg : DT g) (hh : DT h)
    (hQ : DP fun c : Fin (n + 2) → V => Q (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) :
    DT fun c => leastK (f c) (g c) (Q c) (h c) := by
  have hQ' := @DP.closed₂ _ _ _ Q hQ
  unfold SetModel.leastK; prove_def

@[defnu] protected theorem UT.leastK {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} {Q : ∀ A : ZModel.{u}, (Fin n → A) → A → A → Prop} (hf : UT f) (hg : UT g) (hh : UT h)
    (hQ : UP fun A (c : Fin (n + 2) → A) => Q A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) :
    UT fun A c => leastK (f A c) (g A c) (Q A c) (h A c) := by
  unfold SetModel.leastK
  refine .pick (by prove_up) (.and (by prove_up) ?_)
  have h1 := UP.subst hQ (t := Fin.snoc (Fin.snoc (fun i A (c : Fin (n + 1) → A) => c i.castSucc) fun A c => h A (Fin.init c)) fun A c => c (Fin.last n))
    (Fin.lastCases (by simpa using .var _) (Fin.lastCases (by simpa using hh.comp_init) fun i => by simpa using .var _))
  refine h1.congr fun A c => ?_
  simp [Fin.init_def]

variable {Y : V}

/-- **Least counterexamples.** For a cone no element of `K_{q ⌢ d}` has the property `Q d`, or for a cone the first one is an element with this property. -/
theorem AD.least_family (h : AD V) (q : V) {Q : V → V → Prop} (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by prove_def) :
    Cn (DY Y) (fun x => ∀ z, HD (opair Y (snoc q (dgr Y x))) z → ¬ Q (dgr Y x) z) ∨
      Cn (DY Y) fun x => HD (opair Y (snoc q (dgr Y x))) (leastK Y q Q (dgr Y x)) ∧ Q (dgr Y x) (leastK Y q Q (dgr Y x)) := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  rcases Cn.dich_dgr (Y := Y) h (P := fun d => ∃ z, HD (opair Y (snoc q d)) z ∧ Q d z) with h1 | h1
  · refine .inr (h1.mono fun x _ ⟨z, hz, h2⟩ => ?_)
    exact (pick_spec (P := opair Y (snoc q (dgr Y x))) (𝒜 := fun z => HD (opair Y (snoc q (dgr Y x))) z ∧ Q (dgr Y x) z) ⟨z, hz.isOD, hz, h2⟩).1
  · exact .inl (h1.mono fun x _ h2 z hz h3 => h2 ⟨z, hz, h3⟩)

/-- Least counterexamples for ordinals. -/
theorem AD.least_ord_family (h : AD V) {Q : V → V → Prop} (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by prove_def) :
    Cn (DY Y) (fun x => ∀ α, IsOrd α → ¬ Q (dgr Y x) α) ∨
      Cn (DY Y) fun x => IsOrd (lst (Q (dgr Y x))) ∧ Q (dgr Y x) (lst (Q (dgr Y x))) ∧ ∀ β, β ∈ lst (Q (dgr Y x)) → ¬ Q (dgr Y x) β := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  rcases Cn.dich_dgr (Y := Y) h (P := fun d => ∃ α, IsOrd α ∧ Q d α) with h1 | h1
  · exact .inr (h1.mono fun x _ ⟨α, hα, h2⟩ => lst_spec (P := Q (dgr Y x)) hα h2)
  · exact .inl (h1.mono fun x _ h2 α hα h3 => h2 ⟨α, hα, h3⟩)

/-! ### Functions from plays -/

theorem rst_eq_iff {x y k : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hk : k ∈ (omega : V)) : rst x k = rst y k ↔ ∀ i, i ∈ k → app x i = app y i := by
  have h1 := mem_omega_subset hk
  constructor
  · intro h i hi
    rw [← (mem_Rl.1 hx).app_rst h1 hi, h, (mem_Rl.1 hy).app_rst h1 hi]
  · exact fun h => ((mem_Rl.1 hx).rst h1).ext ((mem_Rl.1 hy).rst h1) fun i hi => by rw [(mem_Rl.1 hx).app_rst h1 hi, (mem_Rl.1 hy).app_rst h1 hi, h i hi]

/-- A contraction that wins the game gives the determinacy of the game. -/
theorem CDet.of_contr {A : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (h : IsContr (lam (Rl V) F)) (h' : ∀ y, y ∈ Rl V → jn (F y) y ∈ A) : CDet A := by
  obtain ⟨c, hc, h1⟩ := exists_code_cts h.isCts
  exact .inl ⟨c, hc, by rwa [lam_cf_eq h.isCts h1], fun y hy => by rw [h1 y hy, app_lam hy hF]; exact h' y hy⟩

/-- A continuous function that wins the game for the second player gives the determinacy of the game. -/
theorem CDet.of_cts {A : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (h : IsCts (lam (Rl V) F)) (h' : ∀ x, x ∈ Rl V → jn x (F x) ∉ A) : CDet A := by
  obtain ⟨c, hc, h1⟩ := exists_code_cts h
  exact .inr ⟨c, hc, by rwa [lam_cf_eq h h1], fun x hx => by rw [h1 x hx, app_lam hx hF]; exact h' x hx⟩

/-- The first half of a contraction at a pair of reals is a contraction in the second component of the pair. -/
theorem IsContr.evn_jn {s x : V} (h : IsContr (lam (Rl V) (cf s))) (hs : s ∈ Rl V) (hx : x ∈ Rl V) : IsContr (lam (Rl V) fun y => evn (cf s (jn x y))) := by
  have hm : ∀ {y}, y ∈ Rl V → evn (cf s (jn x y)) ∈ Rl V := fun hy => evn_mem (cf_mem hs (jn_mem hx hy))
  refine ⟨(isFn_lam _).isFunc fun y hy => by rw [app_lam hy]; exact hm hy, fun y z k hy hz hk hyz => ?_⟩
  have hd := dbl_mem hk
  have h1 : rst (jn x y) (dbl k) = rst (jn x z) (dbl k) := (rst_eq_iff (jn_mem hx hy) (jn_mem hx hz) hd).2 fun i hi => by
    obtain ⟨j, hj, rfl | rfl⟩ := dbl_cases (mem_omega_subset hd i hi)
    · rw [app_jn_dbl hx hy hj, app_jn_dbl hx hz hj]
    · rw [app_jn_succ_dbl hx hy hj, app_jn_succ_dbl hx hz hj]
      exact (rst_eq_iff hy hz hk).1 hyz j (mem_of_dbl_mem hj hk ((isOrd_of_mem_omega hd).trans (mem_succ.2 (.inr rfl)) hi))
  have h2 := h.2 _ _ _ (jn_mem hx hy) (jn_mem hx hz) hd h1
  rw [app_lam (jn_mem hx hy), app_lam (jn_mem hx hz), rst_eq_iff (cf_mem hs (jn_mem hx hy)) (cf_mem hs (jn_mem hx hz)) (succ_mem_omega hd)] at h2
  rw [app_lam hy, app_lam hz, rst_eq_iff (hm hy) (hm hz) (succ_mem_omega hk)]
  intro i hi
  have hi' := mem_omega_subset (succ_mem_omega hk) i hi
  rw [app_evn hi', app_evn hi']
  refine h2 _ ?_
  rcases mem_succ.1 hi with h3 | rfl
  · exact mem_succ.2 (.inl ((isOrd_of_mem_omega hd).trans (mem_succ.2 (.inr rfl)) (dbl_lt hk i h3)))
  · exact mem_succ.2 (.inr rfl)

end

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

/-- A code of a contraction is a code of a contraction in an inner model. -/
theorem isContr_cf {s : W} (hs : s ∈ Rl W) (h : IsContr (lam (Rl U) (cf (e s)))) : IsContr (lam (Rl W) (cf s)) := by
  refine ⟨(isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact cf_mem hs hx, fun x y k hx hy hk hxy => ?_⟩
  have h1 := h.2 (e x) (e y) (e k) (e.mem_Rl_iff.2 hx) (e.mem_Rl_iff.2 hy) (e.mem_omega_iff.2 hk) (by rw [← e.map_rst, ← e.map_rst, hxy])
  rw [app_lam (e.mem_Rl_iff.2 hx), app_lam (e.mem_Rl_iff.2 hy), ← e.map_cf, ← e.map_cf, ← e.map_succ, ← e.map_rst, ← e.map_rst, e.eq_iff] at h1
  rw [app_lam hx, app_lam hy, h1]

/-- A code of a continuous function is a code of a continuous function in an inner model. -/
theorem isCts_cf {s : W} (hs : s ∈ Rl W) (h : IsCts (lam (Rl U) (cf (e s)))) : IsCts (lam (Rl W) (cf s)) := by
  refine isCts_of_digits (fun x hx => cf_mem hs hx) fun x hx k hk => ?_
  obtain ⟨n, hn, h1⟩ := h.exists_digits (e.mem_Rl_iff.2 hx) (e.mem_omega_iff.2 hk)
  obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
  refine ⟨n, hn', fun y hy hyx => ?_⟩
  have h2 := h1 (e y) (e.mem_Rl_iff.2 hy) (by rw [← e.map_rst, ← e.map_rst, hyx])
  rwa [app_lam (e.mem_Rl_iff.2 hy), app_lam (e.mem_Rl_iff.2 hx), ← e.map_cf, ← e.map_cf, ← e.map_app, ← e.map_app, e.eq_iff] at h2

end EndEmb

/-! ### Determinacy on a cone -/

section

variable {V : Type u} [L.Structure V] [IsZF V] {Y : V}

/-- **Determinacy in the models of the degrees.** For a family of sets `A_d ∈ H_d`, the game with the payoff `A_d` is determined in `H_d`, for a cone. -/
theorem AD.cone_det (h : AD V) {A : V → V} (hA' : Cn (DY Y) fun x => HY Y (dgr Y x) (A (dgr Y x))) (hA : DT fun c : Fin 1 → V => A (c 0) := by prove_def) :
    Cn (DY Y) fun x => relP (HY Y (dgr Y x)) (fun _ c => CDet (c 0)) ![A (dgr Y x)] := by
  have hAd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => A (f c) := fun hf => hA.subst (t := fun _ => _) fun _ => hf
  have hm : ∀ w, w ∈ sep (Rl V) (fun w => jn (evn (evn w)) (odd (odd w)) ∈ A (dgr Y w)) ↔ w ∈ Rl V ∧ jn (evn (evn w)) (odd (odd w)) ∈ A (dgr Y w) := fun w => mem_sep
  have hD := isDegree_DY Y
  rcases h.codes (A := sep (Rl V) fun w => jn (evn (evn w)) (odd (odd w)) ∈ A (dgr Y w)) fun w hw => ((hm w).1 hw).1 with ⟨s, hs, h1, h2⟩ | ⟨s, hs, h1, h2⟩
  · refine (hA'.and hD (cn_cone hs)).mono fun x hx ⟨h3, hsx⟩ => ?_
    have hsH : HY Y (dgr Y x) s := (mem_Rd.1 ((mem_Rd_dgr hx).2 ⟨hs, hsx⟩)).2
    have hxH : HY Y (dgr Y x) x := (mem_Rd.1 ((mem_Rd_dgr hx).2 ⟨hx, .refl Y x⟩)).2
    refine ⟨fun i => by fin_cases i; exact h3, ?_⟩
    let e := HY.emb Y (dgr Y x)
    have hs' : (⟨s, hsH⟩ : classSub (HY Y (dgr Y x))) ∈ Rl _ := (e.mem_Rl_iff (x := ⟨s, hsH⟩)).1 hs
    have hx' : (⟨x, hxH⟩ : classSub (HY Y (dgr Y x))) ∈ Rl _ := (e.mem_Rl_iff (x := ⟨x, hxH⟩)).1 hx
    refine CDet.of_contr (F := fun y => evn (cf ⟨s, hsH⟩ (jn ⟨x, hxH⟩ y))) (by prove_def) ((e.isContr_cf hs' h1).evn_jn hs' hx') fun y hy => ?_
    have hyR : (y : V) ∈ Rl V := e.mem_Rl_iff.2 hy
    have hyD : DY Y y x := ((mem_Rd_dgr hx).1 (mem_Rd.2 ⟨hyR, y.2⟩)).2
    have hv := jn_mem hx hyR
    have hc := cf_mem hs hv
    have h4 := ((hm _).1 (h2 _ hv)).2
    have h5 : dgr Y (jn (cf s (jn x y)) (jn x y)) = dgr Y x := dgr_eq ((hsx.cf ((DY.refl Y x).jn hyD)).jn ((DY.refl Y x).jn hyD)) (by
      have h6 := (DY.refl Y (jn (cf s (jn x y)) (jn x y))).odd.evn
      rwa [odd_jn hc hv, evn_jn hx hyR] at h6)
    rw [h5, evn_jn hc hv, odd_jn hc hv, odd_jn hx hyR] at h4
    refine e.mem_iff.1 ?_
    rw [e.map_jn_all, e.map_evn, e.map_cf, e.map_jn_all]
    exact h4
  · refine (hA'.and hD (cn_cone hs)).mono fun x hx ⟨h3, hsx⟩ => ?_
    have hsH : HY Y (dgr Y x) s := (mem_Rd.1 ((mem_Rd_dgr hx).2 ⟨hs, hsx⟩)).2
    have hxH : HY Y (dgr Y x) x := (mem_Rd.1 ((mem_Rd_dgr hx).2 ⟨hx, .refl Y x⟩)).2
    refine ⟨fun i => by fin_cases i; exact h3, ?_⟩
    let e := HY.emb Y (dgr Y x)
    have hs' : (⟨s, hsH⟩ : classSub (HY Y (dgr Y x))) ∈ Rl _ := (e.mem_Rl_iff (x := ⟨s, hsH⟩)).1 hs
    have hx' : (⟨x, hxH⟩ : classSub (HY Y (dgr Y x))) ∈ Rl _ := (e.mem_Rl_iff (x := ⟨x, hxH⟩)).1 hx
    have h6 : IsCts (lam (Rl (classSub (HY Y (dgr Y x)))) fun a => odd (cf ⟨s, hsH⟩ (jn a ⟨x, hxH⟩))) := by
      have h7 := isCts_odd.comp ((e.isCts_cf hs' h1).comp (isCts_jn_left hx'))
      rwa [lam_congr (F' := fun a => odd (cf ⟨s, hsH⟩ (jn a ⟨x, hxH⟩))) fun a ha => by
        rw [app_lam ha, app_lam ha, app_lam (jn_mem ha hx'), app_lam (cf_mem hs' (jn_mem ha hx'))]] at h7
    refine CDet.of_cts (F := fun a => odd (cf ⟨s, hsH⟩ (jn a ⟨x, hxH⟩))) (by prove_def) h6 fun y hy h8 => ?_
    have hyR : (y : V) ∈ Rl V := e.mem_Rl_iff.2 hy
    have hyD : DY Y y x := ((mem_Rd_dgr hx).1 (mem_Rd.2 ⟨hyR, y.2⟩)).2
    have hv := jn_mem hyR hx
    have hc := cf_mem hs hv
    have h5 : dgr Y (jn (jn y x) (cf s (jn y x))) = dgr Y x := dgr_eq ((hyD.jn (DY.refl Y x)).jn (hsx.cf (hyD.jn (DY.refl Y x)))) (by
      have h6 := (DY.refl Y (jn (jn y x) (cf s (jn y x)))).evn.odd
      rwa [evn_jn hv hc, odd_jn hyR hx] at h6)
    refine h2 _ hv ((hm _).2 ⟨jn_mem hv hc, ?_⟩)
    rw [h5, evn_jn hv hc, odd_jn hv hc, evn_jn hyR hx]
    have h9 := e.mem_iff.2 h8
    rw [e.map_jn_all, e.map_odd, e.map_cf, e.map_jn_all] at h9
    exact h9

/-- **Uniform choice of a real.** If for a cone the set `A_d` has an element that is a real of `H_d`, then one continuous function sends every element of `d` to an element of `A_d`, for a
cone. -/
theorem AD.cone_choice (h : AD V) {A : V → V} (hA' : Cn (DY Y) fun x => ∃ a, a ∈ A (dgr Y x) ∧ a ∈ Rl V ∧ DY Y a x)
    (hA : DT fun c : Fin 1 → V => A (c 0) := by prove_def) : ∃ r, r ∈ Rl V ∧ IsCts (lam (Rl V) (cf r)) ∧ Cn (DY Y) fun x => ∀ y, y ∈ dgr Y x → cf r y ∈ A (dgr Y x) := by
  have hAd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => A (f c) := fun hf => hA.subst (t := fun _ => _) fun _ => hf
  have hm : ∀ w, w ∈ sep (Rl V) (fun w => evn (evn w) ∈ A (dgr Y w)) ↔ w ∈ Rl V ∧ evn (evn w) ∈ A (dgr Y w) := fun w => mem_sep
  have hD := isDegree_DY Y
  rcases h.codes (A := sep (Rl V) fun w => evn (evn w) ∈ A (dgr Y w)) fun w hw => ((hm w).1 hw).1 with ⟨s, hs, h1, h2⟩ | ⟨s, hs, -, h2⟩
  · have h3 : IsCts (lam (Rl V) fun v => evn (cf s v)) := by
      have h4 := isCts_evn.comp h1.isCts
      rwa [lam_congr (F' := fun v => evn (cf s v)) fun v hv => by rw [app_lam hv, app_lam (cf_mem hs hv)]] at h4
    obtain ⟨r, hr, h4⟩ := exists_code_cts h3
    refine ⟨r, hr, by rwa [lam_cf_eq h3 h4], (cn_cone hs).mono fun x hx hsx y hy => ?_⟩
    obtain ⟨hyR, hyx, hxy⟩ := mem_dgr.1 hy
    have hc := cf_mem hs hyR
    have h5 := ((hm _).1 (h2 y hyR)).2
    have h6 : dgr Y (jn (cf s y) y) = dgr Y x := dgr_eq ((hsx.cf hyx).jn hyx) (by
      have h7 := (DY.refl Y (jn (cf s y) y)).odd
      rw [odd_jn hc hyR] at h7
      exact hxy.trans h7)
    rw [h6, evn_jn hc hyR] at h5
    rw [h4 y hyR, app_lam hyR]
    exact h5
  · obtain ⟨x, hx, ⟨a, ha, haR, hax⟩, hsx⟩ := Cn.exists hD (hA'.and hD (cn_cone hs))
    have hv := jn_mem haR hx
    have hc := cf_mem hs hv
    refine (h2 _ hv ((hm _).2 ⟨jn_mem hv hc, ?_⟩)).elim
    have h5 : dgr Y (jn (jn a x) (cf s (jn a x))) = dgr Y x := dgr_eq ((hax.jn (DY.refl Y x)).jn (hsx.cf (hax.jn (DY.refl Y x)))) (by
      have h6 := (DY.refl Y (jn (jn a x) (cf s (jn a x)))).evn.odd
      rwa [evn_jn hv hc, odd_jn haR hx] at h6)
    rwa [h5, evn_jn hv hc, evn_jn haR hx]

end

end SetModel
