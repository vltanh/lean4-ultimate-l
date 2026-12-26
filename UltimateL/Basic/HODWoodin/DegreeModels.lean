module

public import UltimateL.Basic.Determinacy.ConeMeasure
public import UltimateL.Basic.Determinacy.FlipSets
public import UltimateL.Basic.OrdinalDefinability.HOD
public import UltimateL.Basic.SetTheory.InnerMeasures

/-!
# Degrees of ordinal definability and their models

Fix a set `Y` in a model `V` of ZF. The real `z` is computed from the real `x` when it is ordinal definable from `Y` and `x` (`DY Y z x`). This is a notion of degree
(`isDegree_DY`), so under AD the cone theorem applies to it.

* `dgr Y x` is the degree of `x`, `𝔻 Y` the set of the degrees, and `μD Y` the filter of the sets of degrees that contain a cone. Under AD it is an ultrafilter
  (`AD.isUltOn_μD`), and `Cn.ball` is its closure under countable families.
* `HY Y d` is the class of the sets that are hereditarily ordinal definable from `Y` and an element of the degree `d`. It is a model of ZFC (`isZFC_HY`) that depends only on `d`
  (`HY_dgr`), its reals are `Rd Y d` (`coe_Rl_HY`), and `relT (HY Y d)`, `relP (HY Y d)` turn its notions into notions of `V`.
* For a finite sequence `p` of degrees, `HM (opair Y p)` is the model `K_p`. If `p = q ⌢ d`, then `K_p ⊆ H_d` for a cone (`cn_K_sub_H`).
* `ordC z m`: the ordinals with a code `z`. Every countable ordinal has a code (`exists_ordC`).
* Under AD a set that injects into the reals and into an ordinal is countable (`AD.countable_of_leC_ord`), `ω₁` is regular (`AD.isReg_omega1`) and inaccessible in the models of the
  hereditarily ordinal definable sets (`AD.isInacc_omega1`), and the reals of `H_d` are countable (`AD.countable_Rd`).
* `ThD Y d` is the ordinal `Θ_d`, the cardinal successor of the set of the reals in `H_d` (`smallCard_sR`, `coe_mem_ThD`). Under AD it is countable (`AD.ThD_mem_omega1`), and each
  countable ordinal is below `Θ_d` for a cone (`cn_mem_ThD`).
* `srj Y d α` maps the reals of `H_d` onto the nonempty ordinal `α ∈ Θ_d` (`srj_mem`, `srj_surj`). The sequence of these functions belongs to `H_d` (`HY.srjD`), and it is defined
  from `Y` and `d` without the choice of a real.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Sections 3 and 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The notion of degree -/

/-- The set `z` is ordinal definable from `Y` and `x`. -/
def DY (Y z x : V) : Prop := IsOD (opair Y x) z

@[defn] protected theorem DP.dY {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => DY (f c) (g c) (h c) := by
  unfold SetModel.DY; prove_def

@[defnu] protected theorem UP.dY {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => DY (f A c) (g A c) (h A c) := by unfold SetModel.DY; prove_up

section Degree

variable {Y x y z a b d : V}

theorem DY.refl (Y x : V) : DY Y x x := .of_opair_right (.self x)

theorem DY.base (Y x : V) : DY Y Y x := .of_opair_left (.self Y)

theorem DY.isOD_opair (h : DY Y x y) : IsOD (opair Y y) (opair Y x) := (DY.base Y y).opair h

theorem DY.trans (h : DY Y x y) (h' : DY Y y z) : DY Y x z := h'.isOD_opair.trans h

theorem DY.cf (ha : DY Y a x) (hb : DY Y b x) : DY Y (cf a b) x := IsOD.op₂ (F := fun _ a b => SetModel.cf a b) (by prove_up) ha hb

theorem DY.jn (ha : DY Y a x) (hb : DY Y b x) : DY Y (jn a b) x := IsOD.op₂ (F := fun _ a b => SetModel.jn a b) (by prove_up) ha hb

theorem DY.evn (ha : DY Y a x) : DY Y (evn a) x := IsOD.op₁ (F := fun _ a => SetModel.evn a) (by prove_up) ha

theorem DY.odd (ha : DY Y a x) : DY Y (odd a) x := IsOD.op₁ (F := fun _ a => SetModel.odd a) (by prove_up) ha

/-- **Ordinal definability from `Y` and a real is a notion of degree.** -/
theorem isDegree_DY (Y : V) : IsDegree (DY Y) where
  trans _ _ _ h h' := h.trans h'
  even w _ := (DY.refl Y w).evn
  odd' w _ := (DY.refl Y w).odd
  first σ hσ := by
    obtain ⟨f, hf, h1⟩ := exists_isContr_of_strategy hσ fun n hn => mem_evs_iff hn
    obtain ⟨r, hr, h2⟩ := exists_code_cts hf.isCts
    refine ⟨r, hr, fun w hw h3 h4 => ?_⟩
    obtain ⟨w', hw', h5, h6, h7⟩ := h1 _ (odd_mem hw)
    obtain rfl := h3.eq_of_odd h5 hw (mem_Rl.2 hw') (Eq.symm h6)
    have h8 : SetModel.evn w = SetModel.cf r (SetModel.odd w) := by rw [h2 _ (odd_mem hw)]; exact h7
    have h9 := (h4.cf (DY.refl Y _)).jn (DY.refl Y (SetModel.odd w))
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
    have h8 : SetModel.odd w = SetModel.cf r (SetModel.evn w) := by rw [h2 _ (evn_mem hw)]; exact h7
    have h9 := (DY.refl Y (SetModel.evn w)).jn (h4.cf (DY.refl Y _))
    rwa [← h8, jn_evn_odd hw] at h9

/-- The `Y`-degree of the real `x`. -/
noncomputable def dgr (Y x : V) : V := sep (Rl V) fun z => DY Y z x ∧ DY Y x z

@[defn] protected theorem DT.dgr {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => dgr (f c) (g c) := by
  unfold SetModel.dgr; prove_def

@[defnu] protected theorem UT.dgr {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => dgr (f A c) (g A c) := by
  unfold SetModel.dgr; prove_up

/-- The set of the `Y`-degrees. -/
noncomputable def 𝔻 (Y : V) : V := repl (Rl V) (dgr Y)

@[defn] protected theorem DT.𝔻 {f : (Fin n → V) → V} (hf : DT f) : DT fun c => 𝔻 (f c) := by unfold SetModel.𝔻; prove_def

@[defnu] protected theorem UT.𝔻 {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => 𝔻 (f A c) := by
  unfold SetModel.𝔻; prove_up

theorem mem_dgr : z ∈ dgr Y x ↔ z ∈ Rl V ∧ DY Y z x ∧ DY Y x z := mem_sep

theorem mem_dgr_self (hx : x ∈ Rl V) : x ∈ dgr Y x := mem_dgr.2 ⟨hx, .refl Y x, .refl Y x⟩

theorem mem_𝔻 : d ∈ 𝔻 Y ↔ ∃ x, x ∈ Rl V ∧ d = dgr Y x := mem_repl

theorem dgr_mem (hx : x ∈ Rl V) : dgr Y x ∈ 𝔻 Y := mem_𝔻.2 ⟨x, hx, rfl⟩

theorem dgr_eq (h : DY Y x y) (h' : DY Y y x) : dgr Y x = dgr Y y := ext fun z => by
  rw [mem_dgr, mem_dgr]
  exact and_congr_right fun _ => ⟨fun h1 => ⟨h1.1.trans h, h'.trans h1.2⟩, fun h1 => ⟨h1.1.trans h', h.trans h1.2⟩⟩

theorem dgr_eq_of_mem (h : z ∈ dgr Y x) : dgr Y z = dgr Y x := dgr_eq (mem_dgr.1 h).2.1 (mem_dgr.1 h).2.2

theorem dgr_eq_of_mem_𝔻 (hd : d ∈ 𝔻 Y) (hx : x ∈ d) : x ∈ Rl V ∧ dgr Y x = d := by
  obtain ⟨y, -, rfl⟩ := mem_𝔻.1 hd
  exact ⟨(mem_dgr.1 hx).1, dgr_eq_of_mem hx⟩

theorem exists_mem_of_mem_𝔻 (hd : d ∈ 𝔻 Y) : ∃ x, x ∈ Rl V ∧ x ∈ d ∧ dgr Y x = d := by
  obtain ⟨y, hy, rfl⟩ := mem_𝔻.1 hd
  exact ⟨y, hy, mem_dgr_self hy, rfl⟩

/-- A property of the degree of a real is invariant. -/
theorem dgr_invariant (P : V → Prop) : ∀ x y, x ∈ Rl V → y ∈ Rl V → DY Y x y → DY Y y x → P (dgr Y x) → P (dgr Y y) :=
  fun _ _ _ _ h h' h1 => dgr_eq h h' ▸ h1

/-! ### The cone ultrafilter -/

/-- The cone ultrafilter on the `Y`-degrees: the sets of degrees that contain the degrees of all reals in a cone. -/
noncomputable def μD (Y : V) : V := sep (power (𝔻 Y)) fun U => Cn (DY Y) fun x => dgr Y x ∈ U

@[defn] protected theorem DT.μD {f : (Fin n → V) → V} (hf : DT f) : DT fun c => μD (f c) := by unfold SetModel.μD; prove_def

@[defnu] protected theorem UT.μD {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => μD (f A c) := by
  unfold SetModel.μD; prove_up

theorem mem_μD {U : V} : U ∈ μD Y ↔ U ⊆ 𝔻 Y ∧ Cn (DY Y) fun x => dgr Y x ∈ U := by rw [μD, mem_sep, mem_power]

/-- The set of the degrees with a property that holds on a cone. -/
theorem sep_mem_μD {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : sep (𝔻 Y) P ∈ μD Y ↔ Cn (DY Y) fun x => P (dgr Y x) := by
  have h0 : sep (𝔻 Y) P ⊆ 𝔻 Y := fun z hz => ((mem_sep hP).1 hz).1
  rw [mem_μD, and_iff_right h0]
  exact ⟨fun h => h.mono fun z _ h1 => ((mem_sep hP).1 h1).2, fun h => h.mono fun z hz h1 => (mem_sep hP).2 ⟨dgr_mem hz, h1⟩⟩

theorem Cn.dich_dgr (h : AD V) {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    Cn (DY Y) (fun x => P (dgr Y x)) ∨ Cn (DY Y) fun x => ¬ P (dgr Y x) := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  exact Cn.dich h (isDegree_DY Y) (P := fun x => P (dgr Y x)) (dgr_invariant P)

/-- **The cone filter is an ultrafilter** on the degrees, under AD. -/
theorem AD.isUltOn_μD (h : AD V) (Y : V) : IsUltOn (𝔻 Y) (μD Y) where
  sub Z hZ := (mem_μD.1 hZ).1
  up Z Z' hZ hZZ' hZ' := mem_μD.2 ⟨hZ', (mem_μD.1 hZ).2.mono fun _ _ h1 => hZZ' _ h1⟩
  inter Z Z' hZ hZ' := mem_μD.2 ⟨fun z hz => (mem_μD.1 hZ).1 z (mem_inter.1 hz).1, ((mem_μD.1 hZ).2.and (isDegree_DY Y) (mem_μD.1 hZ').2).mono fun _ _ h1 => mem_inter.2 h1⟩
  dich Z hZ := (Cn.dich_dgr h (P := fun d => d ∈ Z)).imp (fun h1 => mem_μD.2 ⟨hZ, h1⟩) fun h1 =>
    mem_μD.2 ⟨fun z hz => (mem_sdiff.1 hz).1, h1.mono fun x hx h2 => mem_sdiff.2 ⟨dgr_mem hx, h2⟩⟩
  ne h1 := not_Cn_false (isDegree_DY Y) ((mem_μD.1 h1).2.mono fun _ _ h2 => notMem_empty _ h2)

end Degree

/-- A family of properties that hold on a cone, indexed by a countable set, holds on a cone, under AD. -/
theorem Cn.ball (h : AD V) {D : V → V → Prop} (hD : IsDegree D) {I : V} (hI : I ≼ᶜ omega) {P : V → V → Prop} (hP : ∀ i, i ∈ I → Cn D (P i))
    (hd : DP fun c : Fin 2 → V => D (c 0) (c 1) := by prove_def) (hp : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    Cn D fun z => ∀ i, i ∈ I → P i z := by
  have hp' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hp hf hg
  obtain ⟨f, hf, hinj⟩ := hI
  have h1 := Cn.all h hD (P := fun k z => ∀ i, i ∈ I → app f i = k → P i z) (fun k hk => ?_) hd
  · exact h1.mono fun z _ h1 i hi => h1 _ (hf.app_mem hi) i hi rfl
  · by_cases h2 : ∃ i, i ∈ I ∧ app f i = k
    · obtain ⟨i, hi, h2⟩ := h2
      exact (hP i hi).mono fun z _ h3 j hj h4 => hinj i j hi hj (h2.trans h4.symm) ▸ h3
    · exact .of_forall fun z _ i hi h3 => (h2 ⟨i, hi, h3⟩).elim

/-! ### The model of a degree -/

/-- The set `z` belongs to the model `H_d` of the degree `d`: it is hereditarily ordinal definable from `Y` and an element of `d`. If `d` is not a
degree, `H_d` stands for the class of the sets that are hereditarily ordinal definable from `Y`. -/
def HY (Y d z : V) : Prop := (d ∈ 𝔻 Y ∧ ∃ x, x ∈ d ∧ HD (opair Y x) z) ∨ (d ∉ 𝔻 Y ∧ HD Y z)

@[defn] protected theorem DP.hY {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => HY (f c) (g c) (h c) := by
  unfold SetModel.HY; prove_def

@[defnu] protected theorem UP.hY {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => HY (f A c) (g A c) (h A c) := by unfold SetModel.HY; prove_up

section Model

variable {P Y x y z a b d p q : V}

theorem DY.hD (h : DY Y x y) (h' : HD (SetModel.opair Y x) z) : HD (SetModel.opair Y y) z := .trans h.isOD_opair h'

theorem HY_dgr (hx : x ∈ Rl V) : HY Y (dgr Y x) = HD (opair Y x) := funext fun z => propext <| by
  rw [HY, and_iff_right (dgr_mem hx), or_iff_left fun h => h.1 (dgr_mem hx)]
  exact ⟨fun ⟨y, hy, h⟩ => (mem_dgr.1 hy).2.1.hD h, fun h => ⟨x, mem_dgr_self hx, h⟩⟩

theorem HY_eq (hd : d ∈ 𝔻 Y) (hx : x ∈ d) : HY Y d = HD (opair Y x) := by
  obtain ⟨h1, h2⟩ := dgr_eq_of_mem_𝔻 hd hx
  rw [← h2, HY_dgr h1]

theorem exists_HY_eq (Y d : V) : ∃ P, HY Y d = HD P := by
  by_cases hd : d ∈ 𝔻 Y
  · obtain ⟨x, -, hx, -⟩ := exists_mem_of_mem_𝔻 hd
    exact ⟨_, HY_eq hd hx⟩
  · exact ⟨Y, funext fun z => propext (by rw [HY, or_iff_right fun h => hd h.1, and_iff_right hd])⟩

/-- **The model of a degree is a model of ZFC.** -/
instance isZFC_HY (Y d : V) : IsZFC (classSub (HY Y d)) := by
  obtain ⟨P, h⟩ := exists_HY_eq Y d
  rw [h]
  infer_instance

/-- A real belongs to the class of the hereditarily ordinal definable sets as soon as it is ordinal definable. -/
theorem HD.real_iff (hz : z ∈ Rl V) : HD P z ↔ IsOD P z := ⟨HD.isOD, HD.of_subset_prod isOrd_omega isOrd_omega (mem_Rl.1 hz).1⟩

/-- The set of the reals of the model `H_d`. -/
noncomputable def Rd (Y d : V) : V := sep (Rl V) (HY Y d)

@[defn] protected theorem DT.Rd {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => Rd (f c) (g c) := by
  unfold SetModel.Rd; prove_def

@[defnu] protected theorem UT.Rd {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => Rd (f A c) (g A c) := by
  unfold SetModel.Rd; prove_up

theorem mem_Rd : z ∈ Rd Y d ↔ z ∈ Rl V ∧ HY Y d z := mem_sep

theorem mem_Rd_dgr (hx : x ∈ Rl V) : z ∈ Rd Y (dgr Y x) ↔ z ∈ Rl V ∧ DY Y z x := by
  rw [mem_Rd, HY_dgr hx]
  exact and_congr_right fun hz => HD.real_iff hz

theorem Rd_subset (Y d : V) : Rd Y d ⊆ Rl V := fun _ hz => (mem_Rd.1 hz).1

/-- The elements of the degree `d` are reals of `H_d`. -/
theorem subset_Rd (hd : d ∈ 𝔻 Y) : d ⊆ Rd Y d := fun x hx => by
  obtain ⟨h1, h2⟩ := dgr_eq_of_mem_𝔻 hd hx
  rw [← h2, mem_Rd_dgr h1]
  exact ⟨h1, .refl Y x⟩

/-- A subset of `H_d` that is ordinal definable from `Y` and an element of `d` belongs to `H_d`. -/
theorem HY.of_subset (hx : x ∈ Rl V) (h : IsOD (opair Y x) z) (h' : ∀ u, u ∈ z → HY Y (dgr Y x) u) : HY Y (dgr Y x) z := by
  rw [HY_dgr hx] at h' ⊢
  exact HD.of_subset h h'

/-- The degree is ordinal definable from its elements. -/
theorem isOD_dgr (Y x : V) : IsOD (opair Y x) (dgr Y x) := IsOD.op₂ (F := fun _ Y x => dgr Y x) (by prove_up) (DY.base Y x) (DY.refl Y x)

theorem HY.degree (hd : d ∈ 𝔻 Y) : HY Y d d := by
  obtain ⟨x, hx, -, rfl⟩ := exists_mem_of_mem_𝔻 hd
  exact .of_subset hx (isOD_dgr Y x) fun u hu => (mem_Rd.1 (subset_Rd hd u hu)).2

theorem HY.Rd (hd : d ∈ 𝔻 Y) : HY Y d (Rd Y d) := by
  obtain ⟨x, hx, -, rfl⟩ := exists_mem_of_mem_𝔻 hd
  exact .of_subset hx (IsOD.op₂ (F := fun _ Y d => SetModel.Rd Y d) (by prove_up) (DY.base Y x) (isOD_dgr Y x)) fun u hu => (mem_Rd.1 hu).2

/-- `Y` is a relation on an ordinal. -/
def IsRelOn (Y : V) : Prop := ∃ ν, IsOrd ν ∧ Y ⊆ prod ν ν

theorem IsRelOn.hD (hY : IsRelOn Y) (h : IsOD P Y) : HD P Y := let ⟨_, hν, h1⟩ := hY; .of_subset_prod hν hν h1 h

theorem IsRelOn.hY (hY : IsRelOn Y) (d : V) : HY Y d Y := by
  by_cases hd : d ∈ 𝔻 Y
  · obtain ⟨x, -, hx, -⟩ := exists_mem_of_mem_𝔻 hd
    rw [HY_eq hd hx]; exact hY.hD (DY.base Y x)
  · exact .inr ⟨hd, hY.hD (.self Y)⟩

/-- The reals of a transitive model of ZF are the reals that belong to the model. -/
theorem coe_Rl_classSub {N : V → Prop} [IsZF (classSub N)] (htr : ∀ x y, N x → y ∈ x → N y) (hN : DP fun c : Fin 1 → V => N (c 0) := by prove_def) :
    ((Rl (classSub N) : classSub N) : V) = sep (Rl V) N := SetModel.ext fun z => by
  have h1 : ∀ w : classSub N, (w : V) ∈ Rl V ↔ w ∈ Rl (classSub N) := fun w => (classEmb htr).mem_Rl_iff (x := w)
  rw [mem_sep hN]
  constructor
  · intro hz
    have h := htr _ _ (Rl (classSub N)).2 hz
    exact ⟨(h1 ⟨z, h⟩).2 (SetModel.coe_mem_coe.1 hz), h⟩
  · rintro ⟨hz, h⟩
    exact SetModel.coe_mem_coe.2 ((h1 ⟨z, h⟩).1 hz)

/-- The power set of a transitive model of ZF consists of the subsets that belong to the model. -/
theorem coe_power_classSub {N : V → Prop} [IsZF (classSub N)] (htr : ∀ x y, N x → y ∈ x → N y) (a : classSub N)
    (hN : DP fun c : Fin 1 → V => N (c 0) := by prove_def) : ((power a : classSub N) : V) = sep (power (a : V)) N := SetModel.ext fun x => by
  have hco : ∀ {x y : classSub N}, (x : V) ∈ (y : V) ↔ x ∈ y := SetModel.coe_mem_coe
  have key : ∀ x : classSub N, (x : V) ∈ ((power a : classSub N) : V) ↔ (x : V) ⊆ (a : V) := fun x =>
    (hco.trans mem_power).trans ((classEmb htr).subset_iff (x := x) (y := a)).symm
  rw [mem_sep hN, mem_power]
  constructor
  · intro hx
    have h := htr _ _ (power a).2 hx
    exact ⟨(key ⟨x, h⟩).1 hx, h⟩
  · exact fun ⟨hx, h⟩ => (key ⟨x, h⟩).2 hx

theorem HM.coe_Rl (P : V) : ((Rl (HM P) : HM P) : V) = sep (Rl V) (HD P) := coe_Rl_classSub fun _ _ h hy => h.mem hy

theorem HY.mem (h : HY Y d z) (hu : a ∈ z) : HY Y d a := by
  obtain ⟨P, h1⟩ := exists_HY_eq Y d
  rw [h1] at h ⊢
  exact h.mem hu

theorem HY.ord (Y d : V) {α : V} (hα : IsOrd α) : HY Y d α := by
  obtain ⟨P, h1⟩ := exists_HY_eq Y d
  rw [h1]
  exact .ord hα

/-- The inclusion of `H_d`. -/
def HY.emb (Y d : V) : EndEmb (classSub (HY Y d)) V := classEmb fun _ _ h hy => h.mem hy

@[simp] theorem HY.emb_apply (Y d : V) (x : classSub (HY Y d)) : HY.emb Y d x = x := rfl

theorem coe_Rl_HY (Y d : V) : ((Rl (classSub (HY Y d)) : classSub (HY Y d)) : V) = Rd Y d := coe_Rl_classSub fun _ _ h hy => h.mem hy

/-! ### The models of finite sequences of degrees -/

/-- A finite sequence of degrees is ordinal definable from `Y` and any real above a certain real. -/
theorem exists_real_of_mem_FinSeq (hq : q ∈ FinSeq (𝔻 Y)) : ∃ u, u ∈ Rl V ∧ IsOD (opair Y u) q := by
  refine FinSeq_induction (Q := fun q => ∃ u, u ∈ Rl V ∧ IsOD (opair Y u) q) ⟨_, cstR_mem empty_mem_omega, .empty⟩ (fun s d hd ih => ?_) hq
  obtain ⟨u, hu, h⟩ := ih
  obtain ⟨v, hv, rfl⟩ := mem_𝔻.1 hd
  have h1 : DY Y u (jn u v) := by have h2 := (DY.refl Y (jn u v)).evn; rwa [evn_jn hu hv] at h2
  have h2 : DY Y v (jn u v) := by have h2 := (DY.refl Y (jn u v)).odd; rwa [odd_jn hu hv] at h2
  exact ⟨jn u v, jn_mem hu hv, IsOD.op₂ (F := fun _ s x => snoc s x) (by prove_up) (h1.isOD_opair.trans h) (h2.isOD_opair.trans (isOD_dgr Y v))⟩

/-- The sequence `q ⌢ d` is ordinal definable from `Y` and an element of the degree `d`, for a cone. -/
theorem cn_isOD_snoc (hq : q ∈ FinSeq (𝔻 Y)) : Cn (DY Y) fun x => IsOD (opair Y x) q ∧ IsOD (opair Y x) (snoc q (dgr Y x)) := by
  obtain ⟨u, hu, h⟩ := exists_real_of_mem_FinSeq hq
  refine ⟨u, hu, fun x _ hux => ?_⟩
  have h1 := hux.isOD_opair.trans h
  exact ⟨h1, IsOD.op₂ (F := fun _ s x => snoc s x) (by prove_up) h1 (isOD_dgr Y x)⟩

/-- **The model `K_p` for `p = q ⌢ d` is contained in `H_d`**, for a cone. -/
theorem cn_K_sub_H (hq : q ∈ FinSeq (𝔻 Y)) : Cn (DY Y) fun x => ∀ z, HD (opair Y (snoc q (dgr Y x))) z → HY Y (dgr Y x) z :=
  (cn_isOD_snoc hq).mono fun x hx h z hz => by
    rw [HY_dgr hx]
    exact .trans ((DY.base Y x).opair h.2) hz

end Model

/-! ### Notions of the model of a degree -/

theorem relT_congr {k : ℕ} {N N' : V → Prop} [IsZF (classSub N)] [IsZF (classSub N')] (h : N = N') (F : ∀ A : ZModel.{u}, (Fin k → A) → A) (c : Fin k → V) :
    relT N F c = relT N' F c := by subst h; rfl

omit [IsZF V] in
theorem relP_congr {k : ℕ} {N N' : V → Prop} [IsZF (classSub N)] [IsZF (classSub N')] (h : N = N') (Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop) (c : Fin k → V) :
    relP N Φ c ↔ relP N' Φ c := by subst h; rfl

section RelHY

variable {k : ℕ} {F : ∀ A : ZModel.{u}, (Fin k → A) → A} {Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop}

@[defnu] theorem UT.relT_HY {p q : ∀ A : ZModel.{u}, (Fin n → A) → A} {w : ∀ A : ZModel.{u}, (Fin n → A) → Fin k → A} (hF : UT F) (hp : UT p) (hq : UT q)
    (hw : ∀ i, UT fun A c => w A c i) : UT fun A c => SetModel.relT (HY (p A c) (q A c)) F (w A c) := by
  have h := UT.relT (N := fun _ P x => HY (pfst P) (psnd P) x) (by prove_up) hF (hp.opair hq) (w := fun i A c => w A c i) hw
  have h1 : (fun (A : ZModel.{u}) (c : Fin n → A) => SetModel.relT (HY (p A c) (q A c)) F (w A c)) =
      fun (A : ZModel.{u}) (c : Fin n → A) => SetModel.relT (HY (pfst (opair (p A c) (q A c))) (psnd (opair (p A c) (q A c)))) F fun i => w A c i :=
    funext fun A => funext fun c => relT_congr (by rw [pfst_opair, psnd_opair]) F _
  exact h1 ▸ h

@[defnu] theorem UP.relP_HY {p q : ∀ A : ZModel.{u}, (Fin n → A) → A} {w : ∀ A : ZModel.{u}, (Fin n → A) → Fin k → A} (hΦ : UP Φ) (hp : UT p) (hq : UT q)
    (hw : ∀ i, UT fun A c => w A c i) : UP fun A c => SetModel.relP (HY (p A c) (q A c)) Φ (w A c) :=
  (UP.relP (N := fun _ P x => HY (pfst P) (psnd P) x) (by prove_up) hΦ (hp.opair hq) (w := fun i A c => w A c i) hw).congr
    fun A c => relP_congr (by rw [pfst_opair, psnd_opair]) Φ _

@[defn] theorem DT.relT_HY {p q : (Fin n → V) → V} {w : (Fin n → V) → Fin k → V} (hF : UT F) (hp : DT p) (hq : DT q) (hw : ∀ i, DT fun c => w c i) :
    DT fun c => SetModel.relT (HY (p c) (q c)) F (w c) :=
  ((UT.relT_HY (p := fun _ c => c 0) (q := fun _ c => c 1) (w := fun _ (c : Fin (k + 2) → _) i => c i.succ.succ) hF (.var 0) (.var 1) fun i => .var i.succ.succ).dt ⟨V⟩).subst
    (t := Fin.cons p (Fin.cons q fun i c => w c i)) (Fin.cases hp (Fin.cases hq hw))

@[defn] theorem DP.relP_HY {p q : (Fin n → V) → V} {w : (Fin n → V) → Fin k → V} (hΦ : UP Φ) (hp : DT p) (hq : DT q) (hw : ∀ i, DT fun c => w c i) :
    DP fun c => SetModel.relP (HY (p c) (q c)) Φ (w c) :=
  ((UP.relP_HY (p := fun _ c => c 0) (q := fun _ c => c 1) (w := fun _ (c : Fin (k + 2) → _) i => c i.succ.succ) hΦ (.var 0) (.var 1) fun i => .var i.succ.succ).dp ⟨V⟩).subst
    (t := Fin.cons p (Fin.cons q fun i c => w c i)) (Fin.cases hp (Fin.cases hq hw))

end RelHY

/-! ### Codes of countable ordinals -/

/-- The field of the relation on `ω` with the code `z`. -/
noncomputable def fldC (z : V) : V := sep omega fun m => app z (pr m m) = ∅

/-- The relation on `ω` with the code `z`. -/
noncomputable def relC (z : V) : V := sep (prod (fldC z) (fldC z)) fun p => pfst p ≠ psnd p ∧ app z (pr (pfst p) (psnd p)) = ∅

/-- The rank of the number `m` for the relation with the code `z`. -/
noncomputable def ordC (z m : V) : V := app (wrk (relC z) (fldC z)) m

@[defn] protected theorem DT.ordC {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => ordC (f c) (g c) := by
  unfold SetModel.ordC SetModel.relC SetModel.fldC; prove_def

@[defnu] protected theorem UT.ordC {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => ordC (f A c) (g A c) := by
  unfold SetModel.ordC SetModel.relC SetModel.fldC; prove_up

/-- **Every countable ordinal has a code.** -/
theorem exists_ordC {β : V} (hβ : IsOrd β) (h : β ≼ᶜ omega) : ∃ z, z ∈ Rl V ∧ ∀ α, α ∈ β → ∃ m, m ∈ (omega : V) ∧ ordC z m = α := by
  classical
  obtain ⟨i, hi, hinj⟩ := h
  obtain ⟨z, hz, h1⟩ := exists_fn_of_unique (R := fun j v => ((∃ α γ, α ∈ β ∧ γ ∈ β ∧ α ⊆ γ ∧ j = pr (app i α) (app i γ)) ∧ v = ∅) ∨
    ((¬ ∃ α γ, α ∈ β ∧ γ ∈ β ∧ α ⊆ γ ∧ j = pr (app i α) (app i γ)) ∧ v = succ ∅)) (omega : V) (fun j _ => by
      by_cases h : ∃ α γ, α ∈ β ∧ γ ∈ β ∧ α ⊆ γ ∧ j = pr (app i α) (app i γ)
      · exact ⟨_, .inl ⟨h, rfl⟩⟩
      · exact ⟨_, .inr ⟨h, rfl⟩⟩) fun j _ v w hv hw => by
        rcases hv with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;> rcases hw with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
        exacts [rfl, (h3 h2).elim, (h2 h3).elim, rfl]
  have hzR : z ∈ Rl V := mem_Rl.2 (hz.isFunc fun j hj => by
    rcases h1 j hj with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
    exacts [empty_mem_omega, succ_mem_omega empty_mem_omega])
  have h2 : ∀ {m k}, m ∈ (omega : V) → k ∈ (omega : V) → (app z (pr m k) = ∅ ↔ ∃ α γ, α ∈ β ∧ γ ∈ β ∧ α ⊆ γ ∧ m = app i α ∧ k = app i γ) := fun {m k} hm hk => by
    constructor
    · intro h2
      rcases h1 _ (pr_mem hm hk) with ⟨⟨α, γ, hα, hγ, h3, h4⟩, -⟩ | ⟨-, h3⟩
      · obtain ⟨h5, h6⟩ := pr_inj hm hk (hi.app_mem hα) (hi.app_mem hγ) h4
        exact ⟨α, γ, hα, hγ, h3, h5, h6⟩
      · exact (succ_ne_empty _ (h3.symm.trans h2)).elim
    · rintro ⟨α, γ, hα, hγ, h3, rfl, rfl⟩
      rcases h1 _ (pr_mem hm hk) with ⟨-, h4⟩ | ⟨h4, -⟩
      · exact h4
      · exact (h4 ⟨α, γ, hα, hγ, h3, rfl⟩).elim
  have hF : ∀ {m}, m ∈ fldC z ↔ ∃ α, α ∈ β ∧ m = app i α := fun {m} => by
    rw [fldC, mem_sep]
    constructor
    · rintro ⟨hm, h3⟩
      obtain ⟨α, -, hα, -, -, h4, -⟩ := (h2 hm hm).1 h3
      exact ⟨α, hα, h4⟩
    · rintro ⟨α, hα, rfl⟩
      exact ⟨hi.app_mem hα, (h2 (hi.app_mem hα) (hi.app_mem hα)).2 ⟨α, α, hα, hα, Subset.refl _, rfl, rfl⟩⟩
  have hR : ∀ {α γ}, α ∈ β → γ ∈ β → (opair (app i α) (app i γ) ∈ relC z ↔ α ∈ γ) := fun {α γ} hα hγ => by
    rw [relC, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, and_iff_right ⟨hF.2 ⟨α, hα, rfl⟩, hF.2 ⟨γ, hγ, rfl⟩⟩, h2 (hi.app_mem hα) (hi.app_mem hγ)]
    constructor
    · rintro ⟨h3, α', γ', hα', hγ', h4, h5, h6⟩
      obtain rfl := hinj _ _ hα hα' h5
      obtain rfl := hinj _ _ hγ hγ' h6
      exact (((hβ.mem hα).subset_iff (hβ.mem hγ)).1 h4).resolve_right fun h7 => h3 (by rw [h7])
    · exact fun h3 => ⟨fun h4 => mem_irrefl γ (hinj _ _ hα hγ h4 ▸ h3), α, γ, hα, hγ, (hβ.mem hγ).1 α h3, rfl, rfl⟩
  have hW : IsWellOn (relC z) (fldC z) := by
    refine ⟨fun a ha b hb c hc hab hbc => ?_, fun a ha b hb => ?_, fun B hB ⟨b, hb⟩ => ?_⟩
    · obtain ⟨a, ha', rfl⟩ := hF.1 ha
      obtain ⟨b, hb', rfl⟩ := hF.1 hb
      obtain ⟨c, hc', rfl⟩ := hF.1 hc
      exact (hR ha' hc').2 ((hβ.mem hc').trans ((hR ha' hb').1 hab) ((hR hb' hc').1 hbc))
    · obtain ⟨a, ha', rfl⟩ := hF.1 ha
      obtain ⟨b, hb', rfl⟩ := hF.1 hb
      rw [hR ha' hb', hR hb' ha']
      exact ((hβ.mem ha').trichotomy (hβ.mem hb')).imp_right (.imp_left (congrArg _))
    · obtain ⟨α, hα, rfl⟩ := hF.1 (hB b hb)
      obtain ⟨γ, hγ, ⟨h3, h4⟩, h5⟩ := (hβ.mem hα).exists_least (P := fun γ => γ ∈ β ∧ app i γ ∈ B) ⟨hα, hb⟩
      refine ⟨_, h4, fun b hb h6 => ?_⟩
      obtain ⟨α', hα', rfl⟩ := hF.1 (hB b hb)
      exact h5 α' ((hR hα' h3).1 h6) ⟨hα', hb⟩
  -- the inverse of the injection is the rank function
  obtain ⟨c, hc, h3⟩ := exists_fn_of_unique (R := fun m α => α ∈ β ∧ m = app i α) (fldC z) (fun m hm => hF.1 hm) fun m _ α γ h3 h4 =>
    hinj α γ h3.1 h4.1 (h3.2.symm.trans h4.2)
  have h4 : ∀ α, α ∈ β → app c (app i α) = α := fun α hα => by
    obtain ⟨h5, h6⟩ := h3 _ (hF.2 ⟨α, hα, rfl⟩)
    exact (hinj _ _ hα h5 h6).symm
  have h5 : c = wrk (relC z) (fldC z) := hW.eq_wrk ⟨hc, fun m hm => by
    obtain ⟨α, hα, rfl⟩ := hF.1 hm
    refine ext fun γ => ?_
    rw [h4 α hα, mem_repl]
    constructor
    · intro hγ
      have h6 := hβ.trans hγ hα
      exact ⟨app i γ, (mem_sep).2 ⟨hF.2 ⟨γ, h6, rfl⟩, (hR h6 hα).2 hγ⟩, (h4 γ h6).symm⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨h6, h7⟩ := (mem_sep).1 hm
      obtain ⟨γ, hγ, rfl⟩ := hF.1 h6
      rw [h4 γ hγ]; exact (hR hγ hα).1 h7⟩
  exact ⟨z, hzR, fun α hα => ⟨app i α, hi.app_mem hα, by rw [ordC, ← h5, h4 α hα]⟩⟩

/-! ### Countability under AD -/

section Countable

variable {P S α β κ : V}

/-- A set of ordinal definable sets injects into an ordinal. -/
theorem exists_leC_ord_of_isOD (h : ∀ x, x ∈ S → IsOD P x) : ∃ α, IsOrd α ∧ S ≼ᶜ α := by
  obtain ⟨α, f, hα, hf, hr, -⟩ := exists_enum_of_pick S (G := fun x => pick P fun z => z ∈ x) fun x hx h0 => by
    obtain ⟨y, hy⟩ := nonempty_iff.1 h0
    exact (pick_spec (P := P) (𝒜 := fun z => z ∈ x) ⟨y, h y (hx y hy), hy⟩).1
  refine ⟨α, hα, leC_of_surj_ord hα (F := app f) fun y hy => ?_⟩
  rw [← hr, mem_ran] at hy
  obtain ⟨ξ, hξ⟩ := hy
  have h1 := (opair_mem_prod.1 (hf.1 _ hξ)).1
  exact ⟨ξ, h1, ((hf.opair_mem_iff h1).1 hξ).symm⟩

/-- A set that injects into an ordinal is in bijection with an ordinal. -/
theorem exists_ord_of_leC_ord (hα : IsOrd α) (h : S ≼ᶜ α) : ∃ β, IsOrd β ∧ S ≼ᶜ β ∧ β ≼ᶜ S := by
  obtain ⟨i, hi, hinj⟩ := h
  have hA : ∀ a, a ∈ repl S (app i) → IsOrd a := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := (mem_repl).1 ha
    exact hα.mem (hi.app_mem hx)
  have hm : ∀ {x}, x ∈ S → app i x ∈ repl S (app i) := fun hx => mem_repl_of_mem hx
  have h1 : ∀ x y, x ∈ S → y ∈ S → col (repl S (app i)) (app i x) = col (repl S (app i)) (app i y) → x = y := fun x y hx hy h =>
    hinj x y hx hy ((isExt_of_isOrd hA).col_inj (hm hx) (hm hy) h)
  refine ⟨col (repl S (app i)) (repl S (app i)), isOrd_otp hA, leC_of (F := fun x => col (repl S (app i)) (app i x)) (fun x hx => col_mem_col (hm hx) (hm hx)) h1,
    leC_of_bij (F := fun x => col (repl S (app i)) (app i x)) (fun b hb => ?_) h1⟩
  obtain ⟨y, hy, -, rfl⟩ := mem_col.1 hb
  obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hy
  exact ⟨x, hx, rfl⟩

/-- **Under AD a set that injects into the reals and into an ordinal is countable.** -/
theorem AD.countable_of_leC_ord (h : AD V) (hS : S ≼ᶜ Rl V) (hα : IsOrd α) (hSα : S ≼ᶜ α) : S ≼ᶜ omega := by
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
  obtain ⟨β, hβ, h1, h2⟩ := exists_ord_of_leC_ord hα hSα
  rcases hβ.mem_or_subset hκ.1 with h3 | h3
  · exact h1.trans ((hκ.2 β).1 h3).2
  · exact (h.not_omega1_leC hκ ((leC_of_subset h3).trans (h2.trans hS))).elim

/-- **The first uncountable ordinal is regular** under AD. -/
theorem AD.isReg_omega1 (h : AD V) (hκ : IsOmega1 κ) : IsReg κ := by
  refine ⟨⟨hκ.1, ⟨_, (hκ.2 omega).2 ⟨isOrd_omega, .refl _⟩⟩, fun β hβ => ?_⟩, fun α hα f hf => ?_⟩
  · obtain ⟨h1, h2⟩ := (hκ.2 β).1 hβ
    exact (hκ.2 _).2 ⟨h1.succ, succ_leC_omega h2⟩
  · obtain ⟨-, i, hi, hinj⟩ := (hκ.2 α).1 hα
    have hf' : ∀ ξ, ξ ∈ α → IsOrd (app f ξ) := fun ξ hξ => hκ.1.mem (hf.app_mem hξ)
    obtain ⟨g, -, h1⟩ := h.exists_seq (P := fun k z => ∀ ξ, ξ ∈ α → app i ξ = k → ∀ γ, γ ∈ app f ξ → ∃ m, m ∈ (omega : V) ∧ ordC z m = γ) fun k _ => by
      by_cases h1 : ∃ ξ, ξ ∈ α ∧ app i ξ = k
      · obtain ⟨ξ, hξ, rfl⟩ := h1
        obtain ⟨z, hz, h1⟩ := exists_ordC (hf' ξ hξ) ((hκ.2 _).1 (hf.app_mem hξ)).2
        exact ⟨z, hz, fun ξ' hξ' h2 => by rwa [hinj _ _ hξ' hξ h2]⟩
      · exact ⟨_, cstR_mem empty_mem_omega, fun ξ hξ h2 => (h1 ⟨ξ, hξ, h2⟩).elim⟩
    obtain ⟨p, -, hp⟩ := exists_enum_pairs (V := V)
    have hm : ∀ {z}, z ∈ bigU α (app f) ↔ ∃ ξ, ξ ∈ α ∧ z ∈ app f ξ := fun {z} => mem_bigU
    have hO : IsOrd (bigU α (app f)) := isOrd_sUnion fun β hβ => by
      obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hβ
      exact hf' ξ hξ
    have h2 : bigU α (app f) ≼ᶜ omega := leC_of_surj_ord isOrd_omega (F := fun k => ordC (app g (pfst (app p k))) (psnd (app p k))) fun γ hγ => by
      obtain ⟨ξ, hξ, h2⟩ := hm.1 hγ
      obtain ⟨m, hm, h3⟩ := h1 _ (hi.app_mem hξ) ξ hξ rfl γ h2
      obtain ⟨k, hk, h4⟩ := hp _ (opair_mem_prod.2 ⟨hi.app_mem hξ, hm⟩)
      exact ⟨k, hk, by rw [h4, pfst_opair, psnd_opair, h3]⟩
    exact ⟨succ (bigU α (app f)), (hκ.2 _).2 ⟨hO.succ, succ_leC_omega h2⟩, fun ξ hξ => ((hf' ξ hξ).mem_succ_iff hO).2 fun z hz => hm.2 ⟨ξ, hξ, hz⟩⟩

/-- The set of numbers `s` as a real: the digit `k` is `0` if `k ∈ s` and `1` if not. -/
theorem power_omega_leC_Rl : power (omega : V) ≼ᶜ Rl V := by
  classical
  have h1 : ∀ s k : V, k ∈ (omega : V) → app (lam omega fun k => if k ∈ s then (∅ : V) else succ ∅) k = if k ∈ s then (∅ : V) else succ ∅ := fun s k hk => app_lam hk
  have h2 : ∀ s t, s ⊆ (omega : V) → (lam omega fun k => if k ∈ s then (∅ : V) else succ ∅) = (lam omega fun k => if k ∈ t then (∅ : V) else succ ∅) → s ⊆ t := fun s t hs h k hk => by
    have h3 := h1 s k (hs k hk)
    rw [h, h1 t k (hs k hk), ite_eq_left hk] at h3
    by_contra h4
    rw [ite_eq_right h4] at h3
    exact succ_ne_empty _ h3
  refine leC_of (F := fun s => lam omega fun k => if k ∈ s then (∅ : V) else succ ∅) (fun s _ => mem_Rl.2 ((isFn_lam _).isFunc fun k hk => ?_))
    fun s t hs ht h => Subset.antisymm (h2 s t (mem_power.1 hs) h) (h2 t s (mem_power.1 ht) h.symm)
  rw [h1 s k hk]
  split
  exacts [empty_mem_omega, succ_mem_omega empty_mem_omega]

/-- **A countable set has only countably many hereditarily ordinal definable subsets**, under AD. -/
theorem AD.countable_HD_power (h : AD V) (hα : α ≼ᶜ omega) (P : V) : sep (power α) (HD P) ≼ᶜ omega := by
  obtain ⟨β, hβ, h1⟩ := exists_leC_ord_of_isOD (P := P) (S := sep (power α) (HD P)) fun x hx => ((mem_sep).1 hx).2.isOD
  exact h.countable_of_leC_ord ((leC_of_subset fun x hx => ((mem_sep).1 hx).1).trans ((power_leC hα).trans power_omega_leC_Rl)) hβ h1

/-- No set maps onto its power set. -/
theorem not_power_leC (x : V) : ¬ power x ≼ᶜ x := by
  rintro ⟨f, hf, hinj⟩
  have h1 : ∀ z, z ∈ sep x (fun z => ∃ s, s ∈ power x ∧ app f s = z ∧ z ∉ s) ↔ z ∈ x ∧ ∃ s, s ∈ power x ∧ app f s = z ∧ z ∉ s := fun z => mem_sep
  have h2 : sep x (fun z => ∃ s, s ∈ power x ∧ app f s = z ∧ z ∉ s) ∈ power x := mem_power.2 fun z hz => ((h1 z).1 hz).1
  by_cases h3 : app f (sep x fun z => ∃ s, s ∈ power x ∧ app f s = z ∧ z ∉ s) ∈ sep x fun z => ∃ s, s ∈ power x ∧ app f s = z ∧ z ∉ s
  · obtain ⟨-, s, hs, h4, h5⟩ := (h1 _).1 h3
    rw [hinj _ _ hs h2 h4] at h5
    exact h5 h3
  · exact h3 ((h1 _).2 ⟨hf.app_mem h2, _, h2, rfl, h3⟩)

/-- **The first uncountable ordinal is inaccessible in the hereditarily ordinal definable sets**, under AD. -/
theorem AD.isInacc_omega1 (h : AD V) (hκ : IsOmega1 κ) (P : V) : IsInacc (⟨κ, .ord hκ.1⟩ : HM P) := by
  have hco : ∀ {x y : HM P}, (x : V) ∈ (y : V) ↔ x ∈ y := SetModel.coe_mem_coe
  have hr := h.isReg_omega1 hκ
  have hω : (omega : V) ∈ κ := (hκ.2 omega).2 ⟨isOrd_omega, .refl _⟩
  refine ⟨⟨((HM.emb P).isLim_iff (x := ⟨κ, .ord hκ.1⟩)).1 hr.1, fun α hα f hf => ?_⟩, ?_, fun α hα => ?_⟩
  · have hf' : IsFunc (HM.emb P f) (HM.emb P α) (HM.emb P ⟨κ, .ord hκ.1⟩) := (HM.emb P).isFunc_iff.2 hf
    obtain ⟨β, hβ, h1⟩ := hr.2 α (hco.2 hα) f hf'
    exact ⟨⟨β, .ord (hκ.1.mem hβ)⟩, hco.1 hβ, fun ξ hξ => (HM.emb P).mem_iff.1 (by rw [EndEmb.map_app]; exact h1 ξ (hco.2 hξ))⟩
  · refine (HM.emb P).mem_iff.1 ?_
    rw [EndEmb.map_omega]; exact hω
  · obtain ⟨c, hc, h1, h2⟩ := exists_card (power α)
    rcases ((HM.emb P).isOrd_iff.2 hc.1).mem_or_subset hκ.1 with h3 | h3
    · exact ⟨c, hco.1 h3, h1⟩
    · have h4 : ((power α : HM P) : V) ⊆ sep (power (α : V)) (HD P) := by
        rw [coe_power_classSub fun _ _ h hy => HD.mem h hy]; exact Subset.refl _
      have h5 : κ ≼ᶜ omega := (leC_of_subset h3).trans (((HM.emb P).leC h2).trans ((leC_of_subset h4).trans (h.countable_HD_power ((hκ.2 _).1 (hco.2 hα)).2 P)))
      exact (mem_irrefl κ ((hκ.2 κ).2 ⟨hκ.1, h5⟩)).elim

/-- **The reals of `H_d` are countable** under AD. -/
theorem AD.countable_Rd (h : AD V) (Y d : V) : Rd Y d ≼ᶜ omega := by
  obtain ⟨P, h1⟩ := exists_HY_eq Y d
  obtain ⟨α, hα, h2⟩ := exists_leC_ord_of_isOD (P := P) (S := Rd Y d) fun x hx => HD.isOD (h1 ▸ (mem_Rd.1 hx).2)
  exact h.countable_of_leC_ord (leC_of_subset (Rd_subset Y d)) hα h2

theorem AD.isInacc_omega1_HY (h : AD V) (hκ : IsOmega1 κ) (Y d : V) : IsInacc (⟨κ, .ord Y d hκ.1⟩ : classSub (HY Y d)) := by
  obtain ⟨P, h1⟩ := exists_HY_eq Y d
  have key : ∀ (N : V → Prop) (_ : IsZF (classSub N)) (_ : N = HD P) (h2 : N κ), IsInacc (⟨κ, h2⟩ : classSub N) := by
    rintro N _ rfl h2
    exact h.isInacc_omega1 hκ P
  exact key _ inferInstance h1 _

end Countable

/-! ### The cardinal successor of the reals of the model -/

/-- The set of the ordinals that inject into the reals. -/
noncomputable def sR (V : Type u) [L.Structure V] [IsZF V] : V := lst fun θ => ∀ α, α ∈ θ ↔ IsOrd α ∧ α ≼ᶜ Rl V

@[defn] protected theorem DT.sR : DT fun _ : Fin n → V => sR V := by unfold SetModel.sR; prove_def

@[defnu] protected theorem UT.sR : UT fun A (_ : Fin n → A) => sR A := by unfold SetModel.sR; prove_up

theorem mem_sR {α : V} : α ∈ sR V ↔ IsOrd α ∧ α ≼ᶜ Rl V := by
  obtain ⟨κ, hκ, h⟩ := exists_hartogs (Rl V)
  exact (lst_spec (P := fun θ => ∀ α, α ∈ θ ↔ IsOrd α ∧ α ≼ᶜ Rl V) hκ.1 h).2.1 α

theorem isOrd_sR : IsOrd (sR V) := isOrd_lst _

theorem omega_leC_Rl : (omega : V) ≼ᶜ Rl V := leC_of (F := cstR) (fun _ hk => cstR_mem hk) fun a b _ _ h => by
  rw [← app_cstR (n := a) empty_mem_omega, h, app_cstR empty_mem_omega]

/-- In a model of ZFC the cardinal successor of the set of the reals is an uncountable regular cardinal. -/
theorem smallCard_sR {W : Type u} [L.Structure W] [IsZFC W] : SmallCard (sR W) := by
  obtain ⟨μ, hμ, h⟩ := exists_succCard (V := W) omega_leC_Rl
  rwa [show sR W = μ from ext fun α => mem_sR.trans (h α).symm]

/-- The cardinal successor of the set of the reals is below each inaccessible cardinal. -/
theorem IsInacc.sR_mem {κ : V} (hκ : IsInacc κ) : sR V ∈ κ := by
  have h1 : SizeLt (Rl V) κ := .mono (leC_of_subset (y := SetModel.power (prod omega omega)) fun x hx => mem_power.2 (mem_Rl.1 hx).1)
    (hκ.power (hκ.smallCard.prod hκ.smallCard.omega_lt hκ.smallCard.omega_lt))
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨e, he, h2⟩ := hκ.2.2 c hc
  refine (isOrd_sR.mem_or_subset hκ.1.1.1).resolve_right fun h3 => ?_
  exact not_power_leC c (h2.trans ((mem_sR.1 (h3 e he)).2.trans h1))

section Theta

variable {Y d α β κ x y : V}

/-- The ordinal `Θ_d`: the cardinal successor of the set of the reals in the model `H_d`. -/
noncomputable def ThD (Y d : V) : V := relT (HY Y d) (fun A (_ : Fin 0 → A) => sR A) ![]

@[defn] protected theorem DT.ThD {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => ThD (f c) (g c) :=
  .relT_HY .sR hf hg fun i => i.elim0

@[defnu] protected theorem UT.ThD {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => ThD (f A c) (g A c) :=
  .relT_HY .sR hf hg fun i => i.elim0

theorem ThD_eq (Y d : V) : ThD Y d = (sR (classSub (HY Y d)) : classSub (HY Y d)) := relT_of fun i => i.elim0

theorem isOrd_ThD (Y d : V) : IsOrd (ThD Y d) := by rw [ThD_eq]; exact (HY.emb Y d).isOrd_iff.2 isOrd_sR

theorem HY.ThD (Y d : V) : HY Y d (ThD Y d) := .ord Y d (isOrd_ThD Y d)

theorem coe_mem_ThD (α : classSub (HY Y d)) : (α : V) ∈ ThD Y d ↔ IsOrd α ∧ α ≼ᶜ Rl (classSub (HY Y d)) := by
  rw [ThD_eq, SetModel.coe_mem_coe, mem_sR]

/-- **`Θ_d` is countable** under AD. -/
theorem AD.ThD_mem_omega1 (h : AD V) (hκ : IsOmega1 κ) (Y d : V) : ThD Y d ∈ κ := by
  rw [ThD_eq]
  exact SetModel.coe_mem_coe.2 (h.isInacc_omega1_HY hκ Y d).sR_mem

/-- **Every countable ordinal is below `Θ_d`** for a cone. -/
theorem cn_mem_ThD (hβ : IsOrd β) (hβω : β ≼ᶜ omega) (Y : V) : Cn (DY Y) fun x => β ∈ ThD Y (dgr Y x) := by
  obtain ⟨z, hz, h⟩ := exists_ordC hβ hβω
  refine ⟨z, hz, fun x hx hzx => ?_⟩
  have hβH := HY.ord Y (dgr Y x) hβ
  refine (coe_mem_ThD ⟨β, hβH⟩).2 ⟨((HY.emb Y _).isOrd_iff (x := ⟨β, hβH⟩)).1 hβ, LeC.trans ?_ omega_leC_Rl⟩
  -- the function that the code gives
  have h1 : ∀ m, m ∈ sep (omega : V) (fun m => ordC z m ∈ β) ↔ m ∈ (omega : V) ∧ ordC z m ∈ β := fun m => mem_sep
  have h2 : HY Y (dgr Y x) (lam (sep omega fun m => ordC z m ∈ β) (ordC z)) := by
    refine .of_subset hx (IsOD.op₂ (F := fun _ z β => lam (sep omega fun m => ordC z m ∈ β) (ordC z)) (by prove_up) hzx (.ord hβ)) fun u hu => ?_
    obtain ⟨m, hm, rfl⟩ := (mem_lam).1 hu
    obtain ⟨h2, h3⟩ := (h1 m).1 hm
    rw [HY_dgr hx]
    exact (HD.ord (isOrd_of_mem_omega h2)).opair (HD.ord (hβ.mem h3))
  refine leC_of_surj_ord isOrd_omega (F := app ⟨_, h2⟩) fun α hα => ?_
  obtain ⟨m, hm, h3⟩ := h α (SetModel.coe_mem_coe.2 hα)
  obtain ⟨m', hm', rfl⟩ := (HY.emb Y (dgr Y x)).exists_omega hm
  refine ⟨m', hm', (HY.emb Y (dgr Y x)).eq_iff.1 ?_⟩
  rw [EndEmb.map_app]
  exact (app_lam ((h1 _).2 ⟨hm, h3 ▸ SetModel.coe_mem_coe.2 hα⟩)).trans h3

/-! ### A definable sequence of surjections -/

/-- `g` is a function from `a` onto `b`. -/
def IsOnto (g a b : V) : Prop := IsFunc g a b ∧ ∀ y, y ∈ b → ∃ x, x ∈ a ∧ app g x = y

@[defn] protected theorem DP.isOnto {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => IsOnto (f c) (g c) (h c) := by
  unfold SetModel.IsOnto; prove_def

@[defnu] protected theorem UP.isOnto {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) :
    UP fun A c => IsOnto (f A c) (g A c) (h A c) := by unfold SetModel.IsOnto; prove_up

/-- A nonempty set that injects into `a` is an image of `a`. -/
theorem exists_isOnto_of_leC {a b : V} (h : b ≼ᶜ a) (h0 : b ≠ ∅) : ∃ g, IsOnto g a b := by
  obtain ⟨i, hi, hinj⟩ := h
  obtain ⟨b₀, hb₀⟩ := nonempty_iff.1 h0
  obtain ⟨g, hg, h1⟩ := exists_fn_of_unique (R := fun x y => (y ∈ b ∧ app i y = x) ∨ (¬ ∃ y, y ∈ b ∧ app i y = x) ∧ y = b₀) a (fun x _ => by
    by_cases h : ∃ y, y ∈ b ∧ app i y = x
    · obtain ⟨y, h⟩ := h; exact ⟨y, .inl h⟩
    · exact ⟨b₀, .inr ⟨h, rfl⟩⟩) fun x _ y z hy hz => by
      rcases hy with hy | ⟨hy, rfl⟩ <;> rcases hz with hz | ⟨hz, rfl⟩
      exacts [hinj _ _ hy.1 hz.1 (hy.2.trans hz.2.symm), (hz ⟨_, hy⟩).elim, (hy ⟨_, hz⟩).elim, rfl]
  refine ⟨g, hg.isFunc fun x hx => ?_, fun y hy => ⟨app i y, hi.app_mem hy, ?_⟩⟩
  · rcases h1 x hx with h2 | ⟨-, h2⟩
    · exact h2.1
    · rwa [h2]
  · rcases h1 _ (hi.app_mem hy) with h2 | ⟨h2, -⟩
    · exact hinj _ _ h2.1 hy h2.2
    · exact (h2 ⟨y, hy, rfl⟩).elim

open Classical in
/-- The value at the ordinal `α` and the real `y` of the sequence of surjections of the model `H_d`: the first half of `y` is an element `b` of `d`, and the value is the one at the
second half of `y` of the first function in `H_d` from `ℝ_d` onto `α`, in the order of the definitions from `Y` and `b`. -/
noncomputable def srj (Y d α y : V) : V :=
  if evn y ∈ d ∧ α ≠ ∅ then app (pick (opair Y (evn y)) fun g => HY Y d g ∧ IsOnto g (Rd Y d) α) (odd y) else ∅

open Classical in
@[defn] protected theorem DT.srj {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DT fun c => srj (f c) (g c) (h c) (k c) := by unfold SetModel.srj; prove_def

open Classical in
@[defnu] protected theorem UT.srj {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) :
    UT fun A c => srj (f A c) (g A c) (h A c) (k A c) := by unfold SetModel.srj; prove_up

theorem Rd_jn (hd : d ∈ 𝔻 Y) (hx : x ∈ Rd Y d) (hy : y ∈ Rd Y d) : jn x y ∈ Rd Y d := by
  obtain ⟨z, hz, -, rfl⟩ := exists_mem_of_mem_𝔻 hd
  rw [mem_Rd_dgr hz] at hx hy ⊢
  exact ⟨jn_mem hx.1 hy.1, hx.2.jn hy.2⟩

theorem Rd_odd (hd : d ∈ 𝔻 Y) (hx : x ∈ Rd Y d) : odd x ∈ Rd Y d := by
  obtain ⟨z, hz, -, rfl⟩ := exists_mem_of_mem_𝔻 hd
  rw [mem_Rd_dgr hz] at hx ⊢
  exact ⟨odd_mem hx.1, hx.2.odd⟩

theorem srj_pick (hd : d ∈ 𝔻 Y) (hα : α ∈ ThD Y d) (h0 : α ≠ ∅) (hx : x ∈ d) :
    IsOnto (pick (opair Y x) fun g => HY Y d g ∧ IsOnto g (Rd Y d) α) (Rd Y d) α := by
  have h1 := HY.ord Y d ((isOrd_ThD Y d).mem hα)
  have h2 : (⟨α, h1⟩ : classSub (HY Y d)) ≠ ∅ := fun h3 => h0 (by
    have h4 := (HY.emb Y d).map_empty
    rw [← h3] at h4; exact h4)
  obtain ⟨g, hg, hg'⟩ := exists_isOnto_of_leC ((coe_mem_ThD ⟨α, h1⟩).1 hα).2 h2
  have h3 : IsOnto (g : V) (Rd Y d) α := by
    have h4 : IsFunc (HY.emb Y d g) (HY.emb Y d (Rl _)) (HY.emb Y d ⟨α, h1⟩) := (HY.emb Y d).isFunc_iff.2 hg
    refine ⟨by rw [← coe_Rl_HY]; exact h4, fun β hβ => ?_⟩
    obtain ⟨z, hz, h5⟩ := hg' ⟨β, h1.mem hβ⟩ (SetModel.coe_mem_coe.1 hβ)
    refine ⟨z, by rw [← coe_Rl_HY]; exact SetModel.coe_mem_coe.2 hz, ?_⟩
    have h6 := (HY.emb Y d).map_app g z
    rw [h5] at h6; exact h6.symm
  exact (pick_spec (P := opair Y x) (𝒜 := fun g => HY Y d g ∧ IsOnto g (Rd Y d) α) ⟨g, HD.isOD (HY_eq hd hx ▸ g.2), g.2, h3⟩).1.2

/-- The values of `srj` at `α` are elements of `α`. -/
theorem srj_mem (hd : d ∈ 𝔻 Y) (hα : α ∈ ThD Y d) (h0 : α ≠ ∅) (hy : y ∈ Rd Y d) : srj Y d α y ∈ α := by
  classical
  unfold srj
  split
  case isTrue h => exact (srj_pick hd hα h0 h.1).1.app_mem (Rd_odd hd hy)
  case isFalse h =>
    have h1 := (isOrd_ThD Y d).mem hα
    exact (isOrd_empty.mem_or_subset h1).resolve_right fun h2 => h0 (eq_empty_iff.2 fun z hz => notMem_empty z (h2 z hz))

/-- **Every nonempty ordinal below `Θ_d` is the image of the reals of `H_d` under `srj`.** -/
theorem srj_surj (hd : d ∈ 𝔻 Y) (hα : α ∈ ThD Y d) (hβ : β ∈ α) : ∃ y, y ∈ Rd Y d ∧ srj Y d α y = β := by
  classical
  have h0 : α ≠ ∅ := nonempty_iff.2 ⟨β, hβ⟩
  obtain ⟨x, hx, hxd, -⟩ := exists_mem_of_mem_𝔻 hd
  obtain ⟨z, hz, h1⟩ := (srj_pick hd hα h0 hxd).2 β hβ
  have hz' := Rd_subset Y d z hz
  refine ⟨jn x z, Rd_jn hd (subset_Rd hd x hxd) hz, ?_⟩
  rw [srj, evn_jn hx hz', odd_jn hx hz', ite_eq_left ⟨hxd, h0⟩, h1]

/-- The sequence of the surjections as a function on `Θ_d × ℝ_d`. -/
noncomputable def srjD (Y d : V) : V := lam (prod (ThD Y d) (Rd Y d)) fun p => srj Y d (pfst p) (psnd p)

@[defn] protected theorem DT.srjD {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => srjD (f c) (g c) := by
  unfold SetModel.srjD; prove_def

@[defnu] protected theorem UT.srjD {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => srjD (f A c) (g A c) := by
  unfold SetModel.srjD; prove_up

theorem app_srjD (hα : α ∈ ThD Y d) (hy : y ∈ Rd Y d) : app (srjD Y d) (opair α y) = srj Y d α y := by
  rw [srjD, app_lam (opair_mem_prod.2 ⟨hα, hy⟩), pfst_opair, psnd_opair]

theorem HY.opair {a b : V} (ha : HY Y d a) (hb : HY Y d b) : HY Y d (opair a b) := by
  obtain ⟨P, h1⟩ := exists_HY_eq Y d
  rw [h1] at ha hb ⊢
  exact HD.opair ha hb

/-- **The sequence of the surjections belongs to `H_d`.** -/
theorem HY.srjD (hd : d ∈ 𝔻 Y) : HY Y d (srjD Y d) := by
  obtain ⟨x, hx, -, rfl⟩ := exists_mem_of_mem_𝔻 hd
  refine .of_subset hx (IsOD.op₂ (F := fun _ Y d => SetModel.srjD Y d) (by prove_up) (DY.base Y x) (isOD_dgr Y x)) fun u hu => ?_
  obtain ⟨p, hp, rfl⟩ := (mem_lam).1 hu
  obtain ⟨α, y, hα, hy, rfl⟩ := mem_prod.1 hp
  have h1 := (isOrd_ThD Y _).mem hα
  have hy' := (mem_Rd.1 hy).2
  rw [pfst_opair, psnd_opair]
  refine ((HY.ord Y _ h1).opair hy').opair (HY.ord Y _ ?_)
  by_cases h0 : α = ∅
  · classical
    rw [srj, ite_eq_right fun h => h.2 h0]; exact isOrd_empty
  · exact h1.mem (srj_mem hd hα h0 hy)

end Theta

end SetModel
