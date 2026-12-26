module

public import UltimateL.Basic.Determinacy.ConeMeasure
public import UltimateL.Basic.Determinacy.FlipSets
public import UltimateL.Basic.OrdinalDefinability.HOD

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

end SetModel
