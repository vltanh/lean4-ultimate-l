module

public import UltimateL.Basic.Determinacy.AxiomOfDeterminacy

/-!
# The cone measure

The degree `Dg x y`: the real `x` belongs to the closure of `{y}` under the halves of a real, the pairs of reals and the application of codes of functions. The numbers list this closure
(`tvD y t`). `Dg` is a notion of degree in the sense of `IsDegree` (`isDegree_Dg`), it has a definition without parameters, and a real has only countably many predecessors (`Dg.countable`).

`Cn D P` says that the property `P` holds on a cone `{z : D r z}` of the notion of degree `D`. Under AD, one of `P` and its negation holds on a cone if `P` is invariant (`Cn.dich`, Martin), and
countably many properties that hold on a cone hold together on a cone (`Cn.all`).

* `IsDegree.exists_bound`: a sequence of reals has an upper bound.
* `AD.cn_const_omega`, `AD.cn_const_Rl`: an invariant function with values in `ω` or in the reals is constant on a cone.
* `AD.not_omega1_leC`: under AD, there is no sequence of distinct reals of length `ω₁`.

## References

* D. A. Martin, *The axiom of determinateness and reduction principles in the analytical hierarchy*, 1968.
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The components of a code of a pair of numbers -/

/-- The first component of the pair of numbers with the code `k`. -/
noncomputable def prl (k : V) : V := lst fun m => ∃ i, i ∈ (omega : V) ∧ m ∈ (omega : V) ∧ k = pr m i

@[defn] protected theorem DT.prl {f : (Fin n → V) → V} (hf : DT f) : DT fun c => prl (f c) := by unfold SetModel.prl; prove_def

/-- The second component of the pair of numbers with the code `k`. -/
noncomputable def prr (k : V) : V := lst fun i => ∃ m, m ∈ (omega : V) ∧ i ∈ (omega : V) ∧ k = pr m i

@[defn] protected theorem DT.prr {f : (Fin n → V) → V} (hf : DT f) : DT fun c => prr (f c) := by unfold SetModel.prr; prove_def

theorem prl_pr {m i : V} (hm : m ∈ (omega : V)) (hi : i ∈ (omega : V)) : prl (pr m i) = m := by
  obtain ⟨-, ⟨i', hi', hm', h⟩, -⟩ := lst_spec (P := fun m' => ∃ i', i' ∈ (omega : V) ∧ m' ∈ (omega : V) ∧ pr m i = pr m' i') (isOrd_of_mem_omega hm) ⟨i, hi, hm, rfl⟩
  exact (pr_inj hm hi hm' hi' h).1.symm

theorem prr_pr {m i : V} (hm : m ∈ (omega : V)) (hi : i ∈ (omega : V)) : prr (pr m i) = i := by
  obtain ⟨-, ⟨m', hm', hi', h⟩, -⟩ := lst_spec (P := fun i' => ∃ m', m' ∈ (omega : V) ∧ i' ∈ (omega : V) ∧ pr m i = pr m' i') (isOrd_of_mem_omega hi) ⟨m, hm, hi, rfl⟩
  exact (pr_inj hm hi hm' hi' h).2.symm

/-! ### The closure of a real -/

open Classical in
/-- The operations that define the degree: the halves of `a`, the pair of `a` and `b`, and the value at `b` of the function with the code `a`. -/
noncomputable def opnD (j a b : V) : V := if j = ∅ then evn a else if j = succ ∅ then odd a else if j = succ (succ ∅) then jn a b else cf a b

open Classical in
@[defn] protected theorem DT.opnD {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => opnD (f c) (g c) (h c) := by
  unfold SetModel.opnD; prove_def

theorem opnD_zero (a b : V) : opnD ∅ a b = evn a := ite_eq_left rfl

theorem opnD_one (a b : V) : opnD (succ ∅) a b = odd a := by rw [opnD, ite_eq_right (succ_ne_empty _), ite_eq_left rfl]

theorem opnD_two (a b : V) : opnD (succ (succ ∅)) a b = jn a b := by
  rw [opnD, ite_eq_right (succ_ne_empty _), ite_eq_right fun h => succ_ne_empty _ (succ_inj h), ite_eq_left rfl]

theorem opnD_three (a b : V) : opnD (succ (succ (succ ∅))) a b = cf a b := by
  rw [opnD, ite_eq_right (succ_ne_empty _), ite_eq_right fun h => succ_ne_empty _ (succ_inj h), ite_eq_right fun h => succ_ne_empty _ (succ_inj (succ_inj h))]

theorem opnD_mem {j a b : V} (ha : a ∈ Rl V) (hb : b ∈ Rl V) : opnD j a b ∈ Rl V := by
  unfold opnD
  split
  · exact evn_mem ha
  split
  · exact odd_mem ha
  split
  · exact jn_mem ha hb
  · exact cf_mem ha hb

/-- `t` is the code of a triple of numbers. -/
def IsTri (t : V) : Prop := ∃ j, j ∈ (omega : V) ∧ ∃ m, m ∈ (omega : V) ∧ ∃ i, i ∈ (omega : V) ∧ t = pr j (pr m i)

@[defn] protected theorem DP.isTri {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsTri (f c) := by unfold SetModel.IsTri; prove_def

open Classical in
/-- The member with the number `t` of the closure of `{y}` under the operations `opnD`. -/
noncomputable def tvD (y t : V) : V :=
  recV (fun t g => if IsTri t then opnD (prl t) (app g (prl (prr t))) (app g (prr (prr t))) else y) t

open Classical in
@[defn] protected theorem DT.tvD {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => tvD (f c) (g c) := by unfold SetModel.tvD; prove_def

theorem tvD_pr (y : V) {j m i : V} (hj : j ∈ (omega : V)) (hm : m ∈ (omega : V)) (hi : i ∈ (omega : V)) :
    tvD y (pr j (pr m i)) = opnD j (tvD y m) (tvD y i) := by
  classical
  have hp := pr_mem hm hi
  have ho := (isOrd_of_mem_omega (pr_mem hj hp)).1 _ (mem_pr hj hp).2
  rw [tvD, recV_eq, ite_eq_left ⟨j, hj, m, hm, i, hi, rfl⟩, prl_pr hj hp, prr_pr hj hp, prl_pr hm hi, prr_pr hm hi, app_lam (ho _ (mem_pr hm hi).1), app_lam (ho _ (mem_pr hm hi).2)]
  rfl

theorem tvD_of_not (y : V) {t : V} (h : ¬ IsTri t) : tvD y t = y := by
  classical
  rw [tvD, recV_eq, ite_eq_right h]

theorem not_isTri_empty : ¬ IsTri (∅ : V) := fun ⟨_, hj, _, hm, _, hi, h⟩ => pr_ne hj (pr_mem hm hi) h.symm

theorem tvD_empty (y : V) : tvD y ∅ = y := tvD_of_not y not_isTri_empty

/-- Induction along the list of the closure of a real. -/
theorem tvD_induction {P : V → Prop} (h0 : ∀ t, t ∈ (omega : V) → ¬ IsTri t → P t)
    (h1 : ∀ j m i, j ∈ (omega : V) → m ∈ (omega : V) → i ∈ (omega : V) → P m → P i → P (pr j (pr m i))) {t : V} (ht : t ∈ (omega : V))
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : P t := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  refine IsOrd.induction (P := fun t => t ∈ (omega : V) → P t) (fun t _ ih ht => ?_) (isOrd_of_mem_omega ht) (by prove_def) ht
  by_cases h : IsTri t
  · obtain ⟨j, hj, m, hm, i, hi, rfl⟩ := h
    have hp := pr_mem hm hi
    have ho := (isOrd_of_mem_omega ht).1 _ (mem_pr hj hp).2
    exact h1 j m i hj hm hi (ih m (ho _ (mem_pr hm hi).1) hm) (ih i (ho _ (mem_pr hm hi).2) hi)
  · exact h0 t ht h

theorem tvD_mem {y t : V} (hy : y ∈ Rl V) (ht : t ∈ (omega : V)) : tvD y t ∈ Rl V :=
  tvD_induction (P := fun t => tvD y t ∈ Rl V) (fun t _ h => by rwa [tvD_of_not y h])
    (fun j m i hj hm hi h1 h2 => by rw [tvD_pr y hj hm hi]; exact opnD_mem h1 h2) ht

/-! ### The degree -/

/-- The real `x` is computed from `y`: it is in the closure of `{y}` under the operations `opnD`. -/
def Dg (x y : V) : Prop := ∃ t, t ∈ (omega : V) ∧ x = tvD y t

@[defn] protected theorem DP.dg {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => Dg (f c) (g c) := by unfold SetModel.Dg; prove_def

theorem Dg.refl (y : V) : Dg y y := ⟨∅, empty_mem_omega, (tvD_empty y).symm⟩

theorem Dg.mem {x y : V} (h : Dg x y) (hy : y ∈ Rl V) : x ∈ Rl V := by
  obtain ⟨t, ht, rfl⟩ := h
  exact tvD_mem hy ht

theorem Dg.opnD {j a b y : V} (hj : j ∈ (omega : V)) (ha : Dg a y) (hb : Dg b y) : Dg (opnD j a b) y := by
  obtain ⟨m, hm, rfl⟩ := ha
  obtain ⟨i, hi, rfl⟩ := hb
  exact ⟨pr j (pr m i), pr_mem hj (pr_mem hm hi), (tvD_pr y hj hm hi).symm⟩

theorem Dg.evn {a y : V} (h : Dg a y) : Dg (evn a) y := by rw [← opnD_zero a a]; exact h.opnD empty_mem_omega h

theorem Dg.odd {a y : V} (h : Dg a y) : Dg (odd a) y := by rw [← opnD_one a a]; exact h.opnD (succ_mem_omega empty_mem_omega) h

theorem Dg.jn {a b y : V} (ha : Dg a y) (hb : Dg b y) : Dg (jn a b) y := by
  rw [← opnD_two]; exact ha.opnD (succ_mem_omega (succ_mem_omega empty_mem_omega)) hb

theorem Dg.cf {a b y : V} (ha : Dg a y) (hb : Dg b y) : Dg (cf a b) y := by
  rw [← opnD_three]; exact ha.opnD (succ_mem_omega (succ_mem_omega (succ_mem_omega empty_mem_omega))) hb

theorem Dg.trans {x y z : V} (h : Dg x y) (h' : Dg y z) : Dg x z := by
  obtain ⟨t, ht, rfl⟩ := h
  exact tvD_induction (P := fun t => Dg (tvD y t) z) (fun t _ h => by rwa [tvD_of_not y h])
    (fun j m i hj hm hi h1 h2 => by rw [tvD_pr y hj hm hi]; exact h1.opnD hj h2) ht

/-- A real has only countably many predecessors. -/
theorem Dg.countable (y : V) : sep (Rl V) (fun x => Dg x y) ≼ᶜ omega :=
  leC_of_surj_ord isOrd_omega (F := fun t => tvD y t) fun x hx => by
    obtain ⟨-, t, ht, rfl⟩ := (mem_sep).1 hx
    exact ⟨t, ht, rfl⟩

/-- Two plays that follow a strategy of the first player are equal if the opponent plays the same real. -/
theorem Follows.eq_of_odd {σ w w' : V} (h : Follows σ evs w) (h' : Follows σ evs w') (hw : w ∈ Rl V) (hw' : w' ∈ Rl V) (ho : odd w = odd w') : w = w' :=
  (mem_Rl.1 hw).eq_of_rst (mem_Rl.1 hw') fun N hN => h.rst_eq h' (mem_Rl.1 hw) (mem_Rl.1 hw') hN fun m hm hmE => by
    obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases (mem_omega_subset hN m hm)
    · exact (hmE (dbl_mem_evs hk)).elim
    · rw [← app_odd hk, ho, app_odd hk]

/-- Two plays that follow a strategy of the second player are equal if the opponent plays the same real. -/
theorem Follows.eq_of_evn {σ w w' : V} (h : Follows σ (omega \ evs) w) (h' : Follows σ (omega \ evs) w') (hw : w ∈ Rl V) (hw' : w' ∈ Rl V) (he : evn w = evn w') : w = w' :=
  (mem_Rl.1 hw).eq_of_rst (mem_Rl.1 hw') fun N hN => h.rst_eq h' (mem_Rl.1 hw) (mem_Rl.1 hw') hN fun m hm hmE => by
    obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases (mem_omega_subset hN m hm)
    · rw [← app_evn hk, he, app_evn hk]
    · exact (hmE (mem_sdiff.2 ⟨mem_omega_subset hN _ hm, succ_dbl_notMem_evs hk⟩)).elim

/-- **`Dg` is a notion of degree.** -/
theorem isDegree_Dg : IsDegree (Dg : V → V → Prop) where
  trans _ _ _ h h' := h.trans h'
  even w _ := (Dg.refl w).evn
  odd' w _ := (Dg.refl w).odd
  first σ hσ := by
    obtain ⟨f, hf, h1⟩ := exists_isContr_of_strategy hσ fun n hn => mem_evs_iff hn
    obtain ⟨r, hr, h2⟩ := exists_code_cts hf.isCts
    refine ⟨r, hr, fun w hw h3 h4 => ?_⟩
    obtain ⟨w', hw', h5, h6, h7⟩ := h1 _ (odd_mem hw)
    obtain rfl := h3.eq_of_odd h5 hw (mem_Rl.2 hw') (Eq.symm h6)
    have h8 : evn w = cf r (odd w) := by rw [h2 _ (odd_mem hw)]; exact h7
    have h9 := (h4.cf (Dg.refl _)).jn (Dg.refl (odd w))
    rwa [← h8, jn_evn_odd hw] at h9
  second σ hσ := by
    obtain ⟨f, hf, h1⟩ := exists_isCts_of_strategy isHalf_dbl isHalf_succ_dbl (E := omega \ evs) hσ (fun k hk h => (mem_sdiff.1 h).2 (dbl_mem_evs hk))
      fun n hn h => by
        by_contra hcon
        exact h (mem_sdiff.2 ⟨hn, fun h1 => hcon ((mem_evs_iff hn).1 h1)⟩)
    obtain ⟨r, hr, h2⟩ := exists_code_cts hf
    refine ⟨r, hr, fun w hw h3 h4 => ?_⟩
    obtain ⟨w', hw', h5, h6, h7⟩ := h1 _ (evn_mem hw)
    obtain rfl := h3.eq_of_evn h5 hw (mem_Rl.2 hw') (Eq.symm h6)
    have h8 : odd w = cf r (evn w) := by rw [h2 _ (evn_mem hw)]; exact h7
    have h9 := (Dg.refl (evn w)).jn (h4.cf (Dg.refl _))
    rwa [← h8, jn_evn_odd hw] at h9

/-! ### Uniform definitions of the degree -/

section Uniform

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.prl (hf : UT f) : UT fun A c => prl (f A c) := by unfold SetModel.prl; prove_up

@[defnu] protected theorem UT.prr (hf : UT f) : UT fun A c => prr (f A c) := by unfold SetModel.prr; prove_up

open Classical in
@[defnu] protected theorem UT.opnD (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => opnD (f A c) (g A c) (h A c) := by unfold SetModel.opnD; prove_up

open Classical in
@[defnu] protected theorem UT.tvD (hf : UT f) (hg : UT g) : UT fun A c => tvD (f A c) (g A c) := by unfold SetModel.tvD; prove_up

@[defnu] protected theorem UP.dg (hf : UT f) (hg : UT g) : UP fun A c => Dg (f A c) (g A c) := by unfold SetModel.Dg; prove_up

end Uniform

/-! ### Absoluteness of the degree -/

theorem jn_of_not {x y : V} (h : ¬ (x ∈ Rl V ∧ y ∈ Rl V)) : jn x y = ∅ := eq_empty_iff.2 fun z hz => by
  rw [jn, mem_sUnion] at hz
  obtain ⟨w, hw, -⟩ := hz
  obtain ⟨h1, rfl, rfl⟩ := (mem_sep).1 hw
  exact h ⟨evn_mem h1, odd_mem h1⟩

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

/-- The pair of two sets is absolute, whether or not they are reals. -/
theorem map_jn_all (x y : W) : e (jn x y) = jn (e x) (e y) := by
  by_cases h : x ∈ Rl W ∧ y ∈ Rl W
  · exact e.map_jn h.1 h.2
  · rw [jn_of_not h, jn_of_not (by rwa [e.mem_Rl_iff, e.mem_Rl_iff]), e.map_empty]

theorem map_opnD (j a b : W) : e (opnD j a b) = opnD (e j) (e a) (e b) := by
  have h : ∀ k : W, e j = e k ↔ j = k := fun k => e.eq_iff
  have h0 := h ∅
  have h1 := h (succ ∅)
  have h2 := h (succ (succ ∅))
  rw [e.map_empty] at h0
  rw [e.map_succ, e.map_empty] at h1
  rw [e.map_succ, e.map_succ, e.map_empty] at h2
  unfold opnD
  by_cases h3 : j = ∅
  · rw [ite_eq_left h3, ite_eq_left (h0.2 h3), e.map_evn]
  rw [ite_eq_right h3, ite_eq_right (mt h0.1 h3)]
  by_cases h4 : j = succ ∅
  · rw [ite_eq_left h4, ite_eq_left (h1.2 h4), e.map_odd]
  rw [ite_eq_right h4, ite_eq_right (mt h1.1 h4)]
  by_cases h5 : j = succ (succ ∅)
  · rw [ite_eq_left h5, ite_eq_left (h2.2 h5), e.map_jn_all]
  · rw [ite_eq_right h5, ite_eq_right (mt h2.1 h5), e.map_cf]

theorem isTri_iff {t : W} : IsTri (e t) ↔ IsTri t := by
  constructor
  · rintro ⟨j', hj, m', hm, i', hi, h⟩
    obtain ⟨j, hj', rfl⟩ := e.exists_omega hj
    obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
    obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
    rw [← e.map_pr, ← e.map_pr, e.eq_iff] at h
    exact ⟨j, hj', m, hm', i, hi', h⟩
  · rintro ⟨j, hj, m, hm, i, hi, rfl⟩
    exact ⟨e j, e.mem_omega_iff.2 hj, e m, e.mem_omega_iff.2 hm, e i, e.mem_omega_iff.2 hi, by rw [e.map_pr, e.map_pr]⟩

theorem map_prl (k : W) : e (prl k) = prl (e k) := by
  refine e.map_lst (fun m => ⟨?_, ?_⟩) fun u hu => ?_
  · rintro ⟨i', hi, hm, h⟩
    obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
    exact ⟨i, hi', e.mem_omega_iff.1 hm, by rwa [← e.map_pr, e.eq_iff] at h⟩
  · rintro ⟨i, hi, hm, h⟩
    exact ⟨e i, e.mem_omega_iff.2 hi, e.mem_omega_iff.2 hm, by rw [h, e.map_pr]⟩
  · obtain ⟨-, -, hu, -⟩ := hu
    obtain ⟨w, -, h⟩ := e.exists_omega hu
    exact ⟨w, h⟩

theorem map_prr (k : W) : e (prr k) = prr (e k) := by
  refine e.map_lst (fun i => ⟨?_, ?_⟩) fun u hu => ?_
  · rintro ⟨m', hm, hi, h⟩
    obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
    exact ⟨m, hm', e.mem_omega_iff.1 hi, by rwa [← e.map_pr, e.eq_iff] at h⟩
  · rintro ⟨m, hm, hi, h⟩
    exact ⟨e m, e.mem_omega_iff.2 hm, e.mem_omega_iff.2 hi, by rw [h, e.map_pr]⟩
  · obtain ⟨-, -, hu, -⟩ := hu
    obtain ⟨w, -, h⟩ := e.exists_omega hu
    exact ⟨w, h⟩

/-- **The list of the closure of a real is absolute.** -/
theorem map_tvD (y t : W) : e (tvD y t) = tvD (e y) (e t) := by
  classical
  refine e.map_recV (fun t g _ => ?_) t
  by_cases h : IsTri t
  · rw [ite_eq_left h, ite_eq_left (e.isTri_iff.2 h), e.map_opnD, e.map_app, e.map_app]; simp only [e.map_prl, e.map_prr]
  · rw [ite_eq_right h, ite_eq_right (mt e.isTri_iff.1 h)]

/-- **The degree is absolute.** -/
theorem dg_iff {x y : W} : Dg (e x) (e y) ↔ Dg x y := by
  constructor
  · rintro ⟨t', ht, h⟩
    obtain ⟨t, ht', rfl⟩ := e.exists_omega ht
    exact ⟨t, ht', by rwa [← e.map_tvD, e.eq_iff] at h⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨e t, e.mem_omega_iff.2 ht, e.map_tvD y t⟩

end EndEmb

end SetModel
