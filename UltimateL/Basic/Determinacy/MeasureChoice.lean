module

public import UltimateL.Basic.UniversallyBaire.BranchMeasures
public import UltimateL.Basic.Determinacy.Games

/-!
# Projections of measures and enumerations

* `isCM_pr`, `IsCM.compl_mem`, `IsCM.exists_mem`, `IsCM.exists_const`: principal ultrafilters, complements, and functions with few values.
* `CC.exists_projects`: in a countably complete sequence of ultrafilters, from some point on each one projects to the preceding one.
* `exists_enum_inf`: a countable set has an enumeration of length `ω` that takes each value arbitrarily late.
* `mem_proj_of_thr`: a function whose restrictions of large length belong to the sections of a tree is a branch.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {κ Y U : V}

section ZF

variable [IsZF V]

theorem isCM_pr {a : V} (ha : a ∈ Y) : IsCM κ Y (sep (power Y) fun X => a ∈ X) where
  sub Z hZ := mem_power.1 ((mem_sep).1 hZ).1
  up Z Z' hZ h1 h2 := (mem_sep).2 ⟨mem_power.2 h2, h1 a ((mem_sep).1 hZ).2⟩
  inter I F _ h := (mem_sep).2 ⟨mem_power.2 fun y hy => ((mem_sep).1 hy).1, (mem_sep).2 ⟨ha, fun i hi => ((mem_sep).1 (h i hi)).2⟩⟩
  union I F _ h1 h2 := by
    obtain ⟨-, i, hi, h3⟩ := (mem_sep).1 ((mem_sep).1 h2).2
    exact ⟨i, hi, (mem_sep).2 ⟨mem_power.2 (h1 i hi), h3⟩⟩

theorem IsCM.exists_mem (hU : IsCM κ Y U) (h0 : ∅ ∈ Vs κ) {Z : V} (hZ : Z ∈ U) : ∃ z, z ∈ Z := by
  by_contra h
  push Not at h
  obtain ⟨i, hi, -⟩ := hU.union ∅ ∅ h0 (fun i hi => (notMem_empty i hi).elim) (by
    rwa [show sep Y (fun y => ∃ i, i ∈ (∅ : V) ∧ y ∈ app ∅ i) = Z from SetModel.ext fun y =>
      ⟨fun hy => by obtain ⟨-, i, hi, -⟩ := (mem_sep).1 hy; exact (notMem_empty i hi).elim, fun hy => (h y hy).elim⟩])
  exact notMem_empty i hi

/-- A function on a set of an ultrafilter whose values belong to a small set is constant on a smaller set of the ultrafilter. -/
theorem IsCM.exists_const (hU : IsCM κ Y U) {I X F : V} (hI : I ∈ Vs κ) (hX : X ∈ U) (hF : IsFunc F X I) :
    ∃ d, d ∈ I ∧ ∃ X', X' ∈ U ∧ ∀ f, f ∈ X' → f ∈ X ∧ d = app F f := by
  have hXY := hU.sub X hX
  have h1 : ∀ d, d ∈ I → app (lam I fun d => sep X fun f => d = app F f) d = sep X fun f => d = app F f := fun d hd => app_lam hd
  obtain ⟨d, hd, h2⟩ := hU.union I (lam I fun d => sep X fun f => d = app F f) hI (fun d hd f hf => by
    rw [h1 d hd] at hf; exact hXY f ((mem_sep).1 hf).1) (hU.up _ _ hX (fun f hf => (mem_sep).2 ⟨hXY f hf, _, hF.app_mem hf, by
      rw [h1 _ (hF.app_mem hf)]; exact (mem_sep).2 ⟨hf, rfl⟩⟩) fun f hf => ((mem_sep).1 hf).1)
  rw [h1 d hd] at h2
  exact ⟨d, hd, _, h2, fun f hf => (mem_sep).1 hf⟩

theorem IsCM.compl_mem (hU : IsCM κ Y U) (hκ : IsLim κ) (hω : omega ∈ κ) {Z : V} (hZY : Z ⊆ Y) (hZ : Z ∉ U) : Y \ Z ∈ U := by
  classical
  have h0 := empty_mem_omega (V := V)
  have h2 : succ (succ (∅ : V)) ∈ Vs κ := ord_mem_Vs hκ (hκ.1.trans (succ_mem_omega (succ_mem_omega h0)) hω)
  have hY := hU.self_mem (ord_mem_Vs hκ (hκ.1.trans h0 hω))
  have hD : DT fun c : Fin 1 → V => if c 0 ∈ Z then (∅ : V) else succ ∅ := DT.ite (by prove_def) (by prove_def) (by prove_def)
  have h3 : ∀ y, y ∈ Y → app (lam Y fun y => if y ∈ Z then (∅ : V) else succ ∅) y = if y ∈ Z then (∅ : V) else succ ∅ := fun y hy => app_lam hy hD
  obtain ⟨d, hd, X, hX, h1⟩ := hU.exists_const (F := lam Y fun y => if y ∈ Z then (∅ : V) else succ ∅) h2 hY ((isFn_lam Y hD).isFunc fun y hy => by
    rw [h3 y hy]; split_ifs <;> simp)
  by_cases hd0 : d = ∅
  · refine (hZ (hU.up _ _ hX (fun y hy => ?_) hZY)).elim
    obtain ⟨hyY, e⟩ := h1 y hy
    rw [h3 y hyY, hd0] at e
    by_contra hyZ
    rw [ite_eq_right hyZ] at e
    exact succ_ne_empty _ e.symm
  · refine hU.up _ _ hX (fun y hy => ?_) fun y hy => (mem_sdiff.1 hy).1
    obtain ⟨hyY, e⟩ := h1 y hy
    rw [h3 y hyY] at e
    exact mem_sdiff.2 ⟨hyY, fun hyZ => hd0 (by rw [e, ite_eq_left hyZ])⟩

/-- A countable set has an enumeration that takes each value arbitrarily late. -/
theorem exists_enum_inf {W : V} (hW : W ≼ᶜ omega) : ∃ D, IsFn D omega ∧ ∀ v, v ∈ W → ∀ N, N ∈ (omega : V) → ∃ k, k ∈ (omega : V) ∧ N ⊆ k ∧ app D k = v := by
  obtain ⟨q, -, -, hq⟩ := exists_enum_omega ∅ ((prod_leC hW (.refl omega)).trans omega_prod_leC)
  refine ⟨lam omega fun k => pfst (app q k), isFn_lam _, fun v hv N hN => ?_⟩
  -- the elements of `N` do not enumerate all pairs `(v, i)`
  have h1 : ∀ i₀, i₀ ∈ (omega : V) → ∃ i, i ∈ (omega : V) ∧ i₀ ⊆ i ∧ ∀ k, k ∈ N → app q k ≠ opair v i := by
    refine omega_induction (P := fun N => ∀ i₀, i₀ ∈ (omega : V) → ∃ i, i ∈ (omega : V) ∧ i₀ ⊆ i ∧ ∀ k, k ∈ N → app q k ≠ opair v i) (by prove_def)
      (fun i₀ h => ⟨i₀, h, Subset.refl _, fun k hk => (notMem_empty k hk).elim⟩) (fun N hN ih i₀ h => ?_) hN
    obtain ⟨i, hi, h2, h3⟩ := ih i₀ h
    by_cases h4 : app q N = opair v i
    · obtain ⟨i', hi', h5, h6⟩ := ih _ (succ_mem_omega hi)
      refine ⟨i', hi', fun z hz => h5 z (mem_succ.2 (.inl (h2 z hz))), fun k hk e => ?_⟩
      rcases mem_succ.1 hk with hk | rfl
      · exact h6 k hk e
      · obtain ⟨-, rfl⟩ := opair_inj.1 (h4.symm.trans e)
        exact mem_irrefl i (h5 i (mem_succ.2 (.inr rfl)))
    · refine ⟨i, hi, h2, fun k hk => ?_⟩
      rcases mem_succ.1 hk with hk | rfl
      · exact h3 k hk
      · exact h4
  obtain ⟨i, hi, -, h2⟩ := h1 ∅ empty_mem_omega
  obtain ⟨k, hk, h3⟩ := hq _ (opair_mem_prod.2 ⟨hv, hi⟩)
  refine ⟨k, hk, ?_, by rw [app_lam hk, h3, pfst_opair]⟩
  exact ((isOrd_of_mem_omega hk).mem_or_subset (isOrd_of_mem_omega hN)).resolve_left fun h4 => h2 k h4 h3

/-- A function whose restrictions of large length belong to the sections of a tree is a branch. -/
theorem mem_proj_of_thr {T δ x B : V} (hT : IsTreeOn T δ) (hx : IsFunc x omega omega) (hB : ∀ n, n ∈ (omega : V) → ∀ t, t ∈ app B n → opair (rst x n) t ∈ T)
    (h : Thr B) : x ∈ proj T δ := by
  obtain ⟨t, ht, m, hm, h1⟩ := h
  have hb : ∀ n, n ∈ (omega : V) → ∃ p, p ∈ (omega : V) ∧ m ⊆ p ∧ n ⊆ p := fun n hn =>
    ⟨m ∪ n, isOrd_omega.union_mem hm hn, fun z hz => mem_union.2 (.inl hz), fun z hz => mem_union.2 (.inr hz)⟩
  have h2 : ∀ p, p ∈ (omega : V) → m ⊆ p → opair (rst x p) (rst t p) ∈ T := fun p hp hmp => hB p hp _ (h1 p hp hmp)
  refine mem_proj.2 ⟨hx, t, ht.isFunc fun k hk => ?_, fun n hn => ?_⟩
  · obtain ⟨p, hp, hmp, hkp⟩ := hb _ (succ_mem_omega hk)
    have hkp' : k ∈ p := hkp k (by simp)
    obtain ⟨q, -, -, h3⟩ := hT.exists_of_mem (h2 p hp hmp)
    have h4 : q = p := h3.dom_eq.symm.trans (IsFunc.dom_eq (ht.rst (mem_omega_subset hp)))
    rw [← ht.app_rst (mem_omega_subset hp) hkp']
    exact h3.app_mem (h4 ▸ hkp')
  · obtain ⟨p, hp, hmp, hnp⟩ := hb n hn
    have h3 := hT.2 _ _ n (h2 p hp hmp) hn
    rwa [rst_rst hnp, rst_rst hnp] at h3

end ZF

section ZFC

variable [IsZFC V]

/-- **From some point on, the ultrafilters of a countably complete sequence project to each other.** -/
theorem CC.exists_projects {h : V} (hcc : CC h) (hκ : IsLim κ) (hω : omega ∈ κ) (hcm : ∀ n, n ∈ (omega : V) → IsCM κ Y (app h n)) :
    ∃ N, N ∈ (omega : V) ∧ ∀ n, n ∈ (omega : V) → N ⊆ n → ∀ X, X ∈ app h n → sep Y (fun t => rst t n ∈ X) ∈ app h (succ n) := by
  by_contra hcon
  push Not at hcon
  have h0 : (∅ : V) ∈ Vs κ := ord_mem_Vs hκ (hκ.1.trans empty_mem_omega hω)
  obtain ⟨S, -, hS⟩ := exists_fn (R := fun n X => X ∈ app h n ∧ ((∃ X', X' ∈ app h n ∧ sep Y (fun t => rst t n ∈ X') ∉ app h (succ n)) →
    sep Y (fun t => rst t n ∈ X) ∉ app h (succ n))) (omega : V) fun n hn => by
      by_cases h1 : ∃ X', X' ∈ app h n ∧ sep Y (fun t => rst t n ∈ X') ∉ app h (succ n)
      · exact h1.imp fun X hX => ⟨hX.1, fun _ => hX.2⟩
      · exact ⟨Y, (hcm n hn).self_mem h0, fun h2 => (h1 h2).elim⟩
  obtain ⟨B, -, hB⟩ := exists_fn (R := fun m B => B ∈ app h m ∧ B ⊆ app S m ∧ ∀ n, n ∈ (omega : V) → m = succ n →
    (∃ X', X' ∈ app h n ∧ sep Y (fun t => rst t n ∈ X') ∉ app h (succ n)) → ∀ t, t ∈ B → rst t n ∉ app S n) (omega : V) fun m hm => by
      by_cases h1 : ∃ n, n ∈ (omega : V) ∧ m = succ n ∧ ∃ X', X' ∈ app h n ∧ sep Y (fun t => rst t n ∈ X') ∉ app h (succ n)
      · obtain ⟨n, hn, rfl, h1⟩ := h1
        refine ⟨app S (succ n) ∩ (Y \ sep Y fun t => rst t n ∈ app S n), (hcm _ hm).inter_mem hκ hω (hS _ hm).1 ((hcm _ hm).compl_mem hκ hω (fun z hz => ((mem_sep).1 hz).1) ((hS n hn).2 h1)),
          fun t ht => (mem_inter.1 ht).1, fun n' hn' e _ t ht h2 => ?_⟩
        obtain rfl := succ_inj e
        obtain ⟨h3, h4⟩ := mem_sdiff.1 (mem_inter.1 ht).2
        exact h4 ((mem_sep).2 ⟨h3, h2⟩)
      · exact ⟨app S m, (hS m hm).1, Subset.refl _, fun n hn e h2 => (h1 ⟨n, hn, e, h2⟩).elim⟩
  obtain ⟨t, -, m, hm, h1⟩ := hcc B fun n hn => (hB n hn).1
  obtain ⟨n, hn, hmn, X, hX, hX'⟩ := hcon m hm
  have h2 := h1 _ (succ_mem_omega hn) fun z hz => mem_succ.2 (.inl (hmn z hz))
  have h3 := (hB _ (succ_mem_omega hn)).2.2 n hn rfl ⟨X, hX, hX'⟩ _ h2
  rw [rst_rst fun z hz => mem_succ.2 (.inl hz)] at h3
  exact h3 ((hB n hn).2.1 _ (h1 n hn hmn))

end ZFC

end SetModel
