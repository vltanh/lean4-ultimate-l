module

public import UltimateL.Basic.StationaryTower.HullPair
public import UltimateL.Basic.StationaryTower.SmallTowers
public import UltimateL.Basic.UniversallyBaire.HomogeneousRanks

/-!
# The ordinals of a hull

Let `P` be a hull pair (`HullPair`) for a sequence `δ` with a term `δ_n = l`, for example a constant sequence. So `Y` is the set of the values `F(X ∩ w)` with `F ∈ X` and `w ∈ X ∩ V_l`, and
the conditions `a ∈ X` of the countable tower at `l` with `X ∩ ⋃a ∈ a` form a generic filter over the collapse of `X`.

* `exists_hullPair_const`: hull pairs for one Woodin cardinal exist in the model `V_μ`, with `μ` inaccessible.
* `HullPair.ov_mem_ov_iff`: the relation between the values `g(X ∩ w)` and `g'(X ∩ w')` is decided by the generic filter.
* `HullPair.exists_rank_fn`: the generic extension of the collapse of `X` has a function that gives the ordinals of the collapse of `Y` from the functions of `X` that represent them.

Let `U ∈ X` be an ultrafilter on `Z` that is closed under intersections of families that are indexed by elements of `V_κ`, with `κ > l`. A function `h ∈ Y` and a function `f ∈ X` are *similar*
(`HullPair.Sim`) if they have the same values at the points `u ∈ X` of a set of `U`, after the collapses.

* `HullPair.exists_sim`: every function of `X` from `Z` to an ordinal is similar to a function of `Y`.
* `HullPair.exists_sim_of_le`: a function of `Y` that is bounded by a function similar to one of `X` is similar to a function of `X`.
* `HullPair.Sim.mem_iff`, `HullPair.Sim.ur_eq`: similar functions have the same order modulo the ultrafilters, and represent the same ordinal in the two ultrapowers.
* `HullPair.cY_jj_eq`: the maps between the ultrapowers in `Y` and in `X` agree on the ordinals of the ultrapower in `X`.
* `HullPair.olF_subset`, `HullPair.rankLe_iff`: for a homogeneity system `μ ∈ X`, the ordinals and the maps of the system in `Y` extend those in `X`, and the comparison `RankLe` of the ranks has the
  same truth value for the two systems at every real of the collapse of `Y`.

## References

* J. R. Steel, *The derived model theorem*, Section 4.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Hull pairs for one cardinal -/

section Exists

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V]

/-- Let `η` be a Woodin cardinal (`IsWoodin.hasStrongEmb`) and `b` a condition of the countable tower at `η`. There is a countable elementary submodel `X` of `V_Λ`, with a given element `c₀`, such that
`X ∩ ⋃ b ∈ b` and `X` captures all the predense sets of the tower in it. -/
theorem HasStrongEmb.exists_isElem_capturesAll {η Λ g c b c₀ : V} (hη : HasStrongEmb η) (hΛ : IsLim Λ) (hηΛ : η ∈ Λ) (hB : IsAlg (Vs Λ) g c) (hb : b ∈ condQ η) (hc : c₀ ∈ Vs Λ) :
    ∃ X, IsElem (Vs Λ) g c X ∧ c₀ ∈ X ∧ X ≼ᶜ omega ∧ X ∩ sUnion b ∈ b ∧ CapturesAll (condQ η) X := by
  have hηO : IsOrd η := hη.1.1.1.1
  have hT := isTrans_Vs hηO
  obtain ⟨q, hq, hqb, hqU, hqc⟩ := hη.exists_capturesAll hΛ hηΛ hb
  obtain ⟨-, hqst, hqω⟩ := mem_condQ.1 hq
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  obtain ⟨X, hX, hcX, hXω, hXq⟩ := hqst.exists_isElem hB hω₁.smallCard (fun x hx => hω₁.sizeLt_iff.2 (hqω x hx))
    (by rw [hqU]; exact Vs_mono hηO.succ hΛ.1 (hΛ.1.1 _ (hΛ.2.2 _ hηΛ))) (S := upair c₀ c₀) (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hc) ⟨c₀, by simp⟩
    (fins_leC_omega (singleton_mem_fins (X := upair c₀ c₀) (by simp)))
  rw [hω₁.sizeLt_iff] at hXω
  have hsub : ∀ a, a ∈ condQ η → sUnion a ⊆ sUnion q := fun a ha z hz => by
    rw [hqU]
    exact Vs_mono hηO hηO.succ (fun w hw => mem_succ.2 (.inl hw)) z (hT _ (sUnion_mem_Vs hη.1.1.1 (mem_condQ.1 ha).1) z hz)
  have htr : ∀ a, a ∈ condQ η → X ∩ sUnion q ∩ sUnion a = X ∩ sUnion a := fun a ha => SetModel.ext fun z => by
    simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hsub a ha z h.2⟩, h.2⟩⟩
  refine ⟨X, hX, hcX _ (by simp), hXω, htr b hb ▸ hqb.2 _ hXq, fun D hD hDp => ?_⟩
  have h1 : D ∈ sUnion q := by
    rw [hqU, Vs_succ hηO]; exact mem_power.2 fun z hz => (mem_condQ.1 (hDp.1 z hz)).1
  obtain ⟨a, haD, haX, ha⟩ := hqc _ hXq D (mem_inter.2 ⟨hD, h1⟩) hDp
  exact ⟨a, haD, (mem_inter.1 haX).1, htr a (hDp.1 a haD) ▸ ha⟩

/-- **Hull pairs for one cardinal.** Let `δ` be a Woodin cardinal (`IsWoodin.hasStrongEmb`) below an inaccessible cardinal `μ`, and `b` a condition of the countable tower at `δ`. There is a hull pair of
submodels of `V_μ` for the constant sequence `δ`, with a given parameter `c₀` in `X`, such that `b` belongs to the filter. -/
theorem exists_hullPair_const {μ : V} (hμ : IsInacc μ) [IsZF (setSub (Vs μ))] {δ b c₀ : setSub (Vs μ)} (hδ : HasStrongEmb (δ : V)) (hb : (b : V) ∈ condQ (δ : V)) :
    ∃ P : HullPair (setEmb (isTrans_Vs hμ.isLim.1)) (lam omega fun _ => δ) δ, b ∈ P.X ∧ c₀ ∈ P.X ∧ P.tr (sUnion b) ∈ b := by
  have hμl := hμ.isLim
  have hl := hδ.1.isLim
  let e := setEmb (isTrans_Vs hμl.1)
  have happ : ∀ n, n ∈ (omega : V) → app ((lam omega fun _ => δ : setSub (Vs μ)) : V) n = δ := fun n hn => by
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    have h1 := e.map_app (lam omega fun _ => δ) n
    rw [app_lam hn'] at h1
    exact h1.symm
  obtain ⟨Λ, hΛ, hμΛ, -⟩ := exists_add_omega hμl.1
  obtain ⟨g, hg⟩ := exists_isAlg hΛ
  have hB := hg ∅ (ord_mem_Vs hΛ (empty_mem_lim hΛ))
  have hδμ : (δ : V) ∈ μ := by have h := (mem_Vs hμl.1).1 δ.2; rwa [rk_ord hl.1] at h
  obtain ⟨X, hX, hpX, hXω, hXb, hcap⟩ := hδ.exists_isElem_capturesAll hΛ (hΛ.1.trans hδμ hμΛ) hB hb (hullPair_param_mem hμl hΛ hμΛ (lam omega fun _ => δ) δ b c₀)
  have h0 := empty_mem_omega (V := V)
  exact exists_hullPair_of hμ hΛ hB hX hXω hpX hXb (fun n hn => by rwa [happ n hn]) (fun n hn => by rwa [happ n hn])
    (fun n hn => by rw [happ n hn, happ _ (succ_mem_omega hn)]; exact Subset.refl _) hl hδ.1.smallCard.2.1
    fun ξ => ⟨fun h => ⟨_, h0, by rwa [happ _ h0]⟩, fun ⟨n, hn, h⟩ => by rwa [happ n hn] at h⟩

end Exists

/-! ### Functions on the countable subsets of a set -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {l χ w w' g g' v q : V}

/-- The set of the countable subsets of `w`. -/
noncomputable def cbs (w : V) : V := sep (power w) fun v => v ≼ᶜ omega

@[defn] protected theorem DT.cbs {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cbs (f c) := by unfold SetModel.cbs; prove_def

@[defnu] protected theorem UT.cbs {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => cbs (f A c) := by unfold SetModel.cbs; prove_up

theorem mem_cbs : v ∈ cbs w ↔ v ⊆ w ∧ v ≼ᶜ omega := by rw [cbs, mem_sep, mem_power]

theorem cbs_mem_Vs (hl : IsLim l) (hw : w ∈ Vs l) : cbs w ∈ Vs l := isTrans_mem_Vs hl (fun _ hv => mem_power.2 (mem_cbs.1 hv).1) (power_mem_Vs hl hw)

/-- The set of the pairs `⟨g, w⟩` with `w ∈ V_l` and a function `g` from the countable subsets of `w` to `χ`. -/
noncomputable def cbF (χ l : V) : V := sep (prod (power (prod (Vs l) χ)) (Vs l)) fun q => IsFunc (pfst q) (cbs (psnd q)) χ

@[defn] protected theorem DT.cbF {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => cbF (f c) (g c) := by unfold SetModel.cbF; prove_def

@[defnu] protected theorem UT.cbF {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => cbF (f A c) (g A c) := by
  unfold SetModel.cbF; prove_up

theorem opair_mem_cbF (hl : IsLim l) : opair g w ∈ cbF χ l ↔ w ∈ Vs l ∧ IsFunc g (cbs w) χ := by
  rw [cbF, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, mem_power]
  refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun z hz => ?_, h.1⟩, h.2⟩⟩
  obtain ⟨v, β, hv, hβ, rfl⟩ := mem_prod.1 (h.2.1 z hz)
  exact opair_mem_prod.2 ⟨isTrans_mem_Vs hl (mem_cbs.1 hv).1 h.1, hβ⟩

theorem mem_cbF (hl : IsLim l) : q ∈ cbF χ l ↔ q = opair (pfst q) (psnd q) ∧ psnd q ∈ Vs l ∧ IsFunc (pfst q) (cbs (psnd q)) χ := by
  constructor
  · intro h
    obtain ⟨g, w, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 h).1
    rw [pfst_opair, psnd_opair]
    exact ⟨rfl, (opair_mem_cbF hl).1 h⟩
  · rintro ⟨h, h'⟩
    rw [h]; exact (opair_mem_cbF hl).2 h'

/-- The set of the countable `v ⊆ w ∪ w'` with `g(v ∩ w) ∈ g'(v ∩ w')`, for `q = ⟨g, w⟩` and `q' = ⟨g', w'⟩`. -/
noncomputable def cbE (q q' : V) : V := sep (cbs (psnd q ∪ psnd q')) fun v => app (pfst q) (v ∩ psnd q) ∈ app (pfst q') (v ∩ psnd q')

@[defn] protected theorem DT.cbE {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => cbE (f c) (g c) := by unfold SetModel.cbE; prove_def

@[defnu] protected theorem UT.cbE {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => cbE (f A c) (g A c) := by
  unfold SetModel.cbE; prove_up

theorem mem_cbE {q' : V} : v ∈ cbE q q' ↔ (v ⊆ psnd q ∪ psnd q' ∧ v ≼ᶜ omega) ∧ app (pfst q) (v ∩ psnd q) ∈ app (pfst q') (v ∩ psnd q') := by
  rw [cbE, mem_sep, mem_cbs]

@[defnu] protected theorem UP.isCM {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => IsCM (f A c) (g A c) (h A c) := by
  simp only [isCM_iff]; prove_up

end Defs

/-- **The function that is computed by a relation.** Let `S` and `R` be a set and a relation of a transitive class, and `O` a function such that `R(x, y)` is equivalent to `O(x) ∈ O(y)` for `x`, `y` in
`S`, and such that each element of `O(x)` is a value of `O`. Then the restriction of `O` to `S` belongs to the class. -/
theorem EndEmb.exists_fn_of_rel {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {S : W} {R : W → W → Prop} (hR : DP fun c : Fin 2 → W => R (c 0) (c 1)) {O : U}
    (h : ∀ x y, x ∈ S → y ∈ S → (R x y ↔ app O (e x) ∈ app O (e y))) (h' : ∀ x, x ∈ S → ∀ t, t ∈ app O (e x) → ∃ y, y ∈ S ∧ t = app O (e y)) :
    ∃ c, ∀ x, x ∈ S → e (app c x) = app O (e x) := by
  obtain ⟨c, hc⟩ := exists_collapse (S := S) hR fun B hB ⟨x₀, hx₀⟩ => by
    by_contra hcon
    push Not at hcon
    have key : ∀ z u : U, u ∈ e B → app O u ≠ z := fun z => by
      refine mem_induction (P := fun z => ∀ u, u ∈ e B → app O u ≠ z) (by prove_def) (fun z ih u hu h1 => ?_) z
      obtain ⟨x, hx, rfl⟩ := e.mem_map.1 hu
      obtain ⟨y, hy, hyx⟩ := hcon x hx
      exact ih _ (h1 ▸ (h y x (hB y hy) (hB x hx)).1 hyx) _ (e.mem_iff.2 hy) rfl
    exact key _ _ (e.mem_iff.2 hx₀) rfl
  refine ⟨c, fun x hx => ?_⟩
  have key : ∀ z u : U, u ∈ e S → app O u = z → app (e c) u = z := fun z => by
    refine mem_induction (P := fun z => ∀ u, u ∈ e S → app O u = z → app (e c) u = z) (by prove_def) (fun z ih u hu h1 => ?_) z
    obtain ⟨x, hx, rfl⟩ := e.mem_map.1 hu
    have h2 : ∀ {y}, y ∈ S → app O (e y) ∈ z → e (app c y) = app O (e y) := fun {y} hy hyz => by
      rw [e.map_app]; exact ih _ hyz _ (e.mem_iff.2 hy) rfl
    rw [← e.map_app]
    refine e.eq_of fun t => ?_
    constructor
    · intro ht
      obtain ⟨y, hy, rfl⟩ := h' x hx t (h1 ▸ ht)
      exact ⟨app c y, (hc x hx _).2 ⟨y, hy, (h y x hy hx).2 (h1 ▸ ht), rfl⟩, (h2 hy ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨y, hy, hyx, rfl⟩ := (hc x hx _).1 ht
      have h3 := h1 ▸ (h y x hy hx).1 hyx
      rwa [h2 hy h3]
  rw [e.map_app]
  exact key _ _ (e.mem_iff.2 hx) rfl

namespace HullPair

variable {A V : Type u} [L.Structure A] [L.Structure V]

section ZF

variable [IsZF A] [IsZF V] {i : EndEmb A V} {δ l : A} (P : HullPair i δ l)

theorem tr_mem_cbs (w : A) : P.tr w ∈ cbs w := mem_cbs.2 ⟨P.tr_subset w, P.ctbl_tr w⟩

/-- The value of the function `g` at the trace of `X` on `w`, for `q = ⟨g, w⟩`. -/
noncomputable def ov (q : A) : A := app (pfst q) (P.tr (psnd q))

variable {P} in
theorem ov_mem {q : A} (hq : q ∈ P.X) (hq' : psnd q ∈ Vs l) : P.ov q ∈ P.Y := by
  have h1 : pfst q ∈ P.X := UT.mem_sub (f := fun _ c => pfst (c 0)) (by prove_up) P.X ![q] fun k => by fin_cases k; exact hq
  have h2 : psnd q ∈ P.X := UT.mem_sub (f := fun _ c => psnd (c 0)) (by prove_up) P.X ![q] fun k => by fin_cases k; exact hq
  exact Sub.app_mem (P.le h1) (P.tr_mem _ h2 hq')

/-- **(4)** The value of `q` is an element of the value of `q'` if and only if `cbE q q'` has the union `w ∪ w'` and belongs to the generic filter. -/
theorem ov_mem_ov_iff {n q q' : A} (hn : n ∈ (omega : A)) (hq : q ∈ P.X) (hq' : q' ∈ P.X) (hw : psnd q ∈ Vs (app δ n)) (hw' : psnd q' ∈ Vs (app δ n)) :
    P.ov q ∈ P.ov q' ↔ P.InG n (cbE q q') ∧ sUnion (cbE q q') = psnd q ∪ psnd q' := by
  have hl := P.lim n hn
  have h1 : P.tr (psnd q ∪ psnd q') ∈ cbE q q' ↔ P.ov q ∈ P.ov q' := by
    rw [mem_cbE, P.tr_inter fun z hz => mem_union.2 (.inl hz), P.tr_inter fun z hz => mem_union.2 (.inr hz), and_iff_right ⟨P.tr_subset _, P.ctbl_tr _⟩]; rfl
  have hX : cbE q q' ∈ P.X := UT.mem_sub (f := fun _ c => cbE (c 0) (c 1)) (by prove_up) P.X ![q, q'] fun k => by fin_cases k <;> assumption
  have hU : psnd q ∪ psnd q' ∈ P.X := UT.mem_sub (f := fun _ c => psnd (c 0) ∪ psnd (c 1)) (by prove_up) P.X ![q, q'] fun k => by fin_cases k <;> assumption
  rw [← h1]
  constructor
  · intro h
    have h2 := P.sUnion_eq hX hU (fun v hv => (mem_cbE.1 hv).1.1) h
    exact ⟨.of hX (isTrans_mem_Vs hl (fun v hv => mem_power.2 (mem_cbE.1 hv).1.1) (power_mem_Vs hl (union_mem_Vs hl hw hw'))) (fun v hv => (mem_cbE.1 hv).1.2) (by rwa [h2]), h2⟩
  · rintro ⟨h, h2⟩
    rw [← h2]; exact h.2.2

/-- Every element of `Y` in the ordinal `χ` is the value of a function of `X` to `χ`. -/
theorem exists_ov_eq {χ β : A} (hχX : χ ∈ P.X) (hχ : ∅ ∈ χ) (hβ : β ∈ P.Y) (hβχ : β ∈ χ) : ∃ q, q ∈ P.X ∧ q ∈ cbF χ l ∧ P.ov q = β := by
  obtain ⟨F, w, hF, hw, hwl, rfl⟩ := P.rep β hβ
  let g : A := lam (cbs w) fun v => sep (app F v) fun _ => app F v ∈ χ
  have hg : g ∈ P.X := UT.mem_sub (f := fun _ c => lam (cbs (c 0)) fun v => sep (app (c 1) v) fun _ => app (c 1) v ∈ c 2) (by prove_up) P.X ![w, F, χ] fun k => by
    fin_cases k <;> assumption
  have hgv : ∀ v, v ∈ cbs w → app g v = sep (app F v) fun _ => app F v ∈ χ := fun v hv => app_lam hv
  have h1 : ∀ v, app F v ∈ χ → (sep (app F v) fun _ => app F v ∈ χ) = app F v := fun v hv => ext fun z => by rw [mem_sep]; exact and_iff_left hv
  refine ⟨opair g w, UT.mem_sub (f := fun _ c => opair (c 0) (c 1)) (by prove_up) P.X ![g, w] fun k => by fin_cases k <;> assumption,
    (opair_mem_cbF P.isLim_l).2 ⟨hwl, (isFn_lam _).isFunc fun v hv => ?_⟩, ?_⟩
  · rw [app_lam hv]
    by_cases h : app F v ∈ χ
    · rwa [h1 v h]
    · rwa [show (sep (app F v) fun _ => app F v ∈ χ) = ∅ from eq_empty_iff.2 fun z hz => h ((mem_sep).1 hz).2]
  · rw [ov, pfst_opair, psnd_opair, hgv _ (P.tr_mem_cbs w), h1 _ hβχ]

/-! ### The ordinals of `Y` in the generic extension -/

/-- The extension of the collapse of `X` by a generic filter, as a transitive class. -/
noncomputable def extE {n : P.X} (hn : n ∈ (omega : P.X)) : EndEmb (P.gen hn).Ext V := Generic.evEmb P.cX (P.cX_mem_g hn)

theorem extE_chk {n : P.X} (hn : n ∈ (omega : P.X)) (z : P.X) : P.extE hn ((P.gen hn).chkEmb z) = P.cX z := Generic.evEmb_chk P.cX (P.cX_mem_g hn) z

theorem mem_cbF_X {χ q : P.X} : q ∈ cbF χ P.lX ↔ (q : A) ∈ cbF (χ : A) l :=
  (UP.map_iff (P := fun _ c => c 2 ∈ cbF (c 0) (c 1)) (by prove_up) (Sub.inc P.X) ![χ, P.lX, q]).symm

/-- **The rank function.** If `δ_n = l`, then the extension of the collapse of `X` by the filter at `δ_n` has a function that computes the ordinals of the collapse of `Y` from the functions of `X` that
represent them. -/
theorem exists_rank_fn {n : P.X} (hn : n ∈ (omega : P.X)) (hnl : app δ (n : A) = l) {χ : P.X} (hχ : IsOrd χ) (hχ0 : ∅ ∈ χ) :
    ∃ c : (P.gen hn).Ext, ∀ q : P.X, q ∈ cbF χ P.lX → P.extE hn (app c ((P.gen hn).chkEmb q)) = col P.y (i (P.ov q)) := by
  let G := P.gen hn
  let e := P.extE hn
  have hechk : ∀ z, e (G.chkEmb z) = P.cX z := P.extE_chk hn
  have hl := P.isLim_l
  have hlX := P.isLim_lX
  have hχA : IsOrd (χ : A) := (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (Sub.inc P.X) ![χ]).2 hχ
  have hχ0A : (∅ : A) ∈ (χ : A) := (UP.map_iff (P := fun _ c => ∅ ∈ c 0) (by prove_up) (Sub.inc P.X) ![χ]).2 hχ0
  let S : P.X := cbF χ P.lX
  have hS : ∀ {q : P.X}, q ∈ S ↔ (q : A) ∈ cbF (χ : A) l := P.mem_cbF_X
  have hSw : ∀ {q : P.X}, q ∈ S → psnd (q : A) ∈ Vs l := fun hq => ((mem_cbF hl).1 (hS.1 hq)).2.1
  -- the relation in the extension
  let T : P.X := sep (prod (prod S S) (condQ (app P.δX n))) fun z => psnd z = cbE (pfst (pfst z)) (psnd (pfst z)) ∧ sUnion (psnd z) = psnd (pfst (pfst z)) ∪ psnd (psnd (pfst z))
  have hT : ∀ q q' a, opair (opair q q') a ∈ T ↔ ((q ∈ S ∧ q' ∈ S) ∧ a ∈ condQ (app P.δX n)) ∧ a = cbE q q' ∧ sUnion a = psnd q ∪ psnd q' := fun q q' a => by
    rw [show T = sep _ _ from rfl, mem_sep, opair_mem_prod, opair_mem_prod]; simp only [pfst_opair, psnd_opair]
  let R : G.Ext → G.Ext → Prop := fun x y => ∃ a, a ∈ G.gen ∧ opair (opair x y) a ∈ G.chkEmb T
  have hRd : DP fun c : Fin 2 → G.Ext => R (c 0) (c 1) := by prove_def
  have hR : ∀ {q q' : P.X}, q ∈ S → q' ∈ S → (R (G.chkEmb q) (G.chkEmb q') ↔ P.ov q ∈ P.ov q') := fun {q q'} hq hq' => by
    have h1 : ((cbE q q' : P.X) : A) = cbE (q : A) q' := UT.map_eq (f := fun _ c => cbE (c 0) (c 1)) (by prove_up) (Sub.inc P.X) ![q, q']
    have h2 : sUnion (cbE q q') = psnd q ∪ psnd q' ↔ sUnion (cbE (q : A) q') = psnd (q : A) ∪ psnd (q' : A) :=
      (UP.map_iff (P := fun _ c => sUnion (cbE (c 0) (c 1)) = psnd (c 0) ∪ psnd (c 1)) (by prove_up) (Sub.inc P.X) ![q, q']).symm
    rw [P.ov_mem_ov_iff (P.mem_omega_X.1 hn) q.2 q'.2 (hnl.symm ▸ hSw hq) (hnl.symm ▸ hSw hq'), ← h2, ← h1]
    constructor
    · rintro ⟨a, ha, h3⟩
      rw [← G.chkEmb.map_opair] at h3
      obtain ⟨z, a, h4, h5, rfl⟩ := G.chkEmb.opair_mem.1 h3
      obtain rfl := G.chkEmb.inj h5
      obtain ⟨-, rfl, h6⟩ := (hT _ _ _).1 h4
      exact ⟨(P.mem_gen _).1 (G.chk_mem_gen.1 ha), h6⟩
    · rintro ⟨h3, h4⟩
      have h5 : cbE q q' ∈ G := (P.mem_gen _).2 h3
      refine ⟨G.chkEmb (cbE q q'), G.chk_mem_gen.2 h5, ?_⟩
      rw [← G.chkEmb.map_opair, ← G.chkEmb.map_opair, G.chkEmb.mem_iff, hT]
      exact ⟨⟨⟨hq, hq'⟩, G.mem_P h5⟩, rfl, h4⟩
  -- the ordinals, as a function in `V`
  let O : V := repl (P.x ∩ i (S : A)) fun u => opair (col P.x u) (col P.y (app (pfst u) (P.x ∩ psnd u)))
  have hO : ∀ {q : P.X}, q ∈ S → app O (P.cX q) = col P.y (i (P.ov q)) := fun {q} hq => by
    have h1 : i (P.ov q) = app (pfst (i (q : A))) (P.x ∩ psnd (i (q : A))) := by rw [ov, i.map_app, P.map_tr, i.map_pfst, i.map_psnd]
    refine app_eq_of ((mem_repl).2 ⟨i (q : A), mem_inter.2 ⟨P.mem_x.2 q.2, i.mem_iff.2 (Sub.coe_mem.2 hq)⟩, by rw [h1]; rfl⟩) fun c hc => ?_
    obtain ⟨u, hu, h2⟩ := (mem_repl).1 hc
    obtain ⟨h3, h4⟩ := mem_inter.1 hu
    obtain ⟨a, rfl⟩ := P.of_mem_x u h3
    obtain ⟨h5, rfl⟩ := opair_inj.1 h2
    have h6 : q = ⟨a, P.mem_x.1 h3⟩ := P.cX.inj h5
    subst h6; rw [h1]
  have hmO : ∀ {q q' : P.X}, q ∈ S → q' ∈ S → (R (G.chkEmb q) (G.chkEmb q') ↔ app O (P.cX q) ∈ app O (P.cX q')) := fun {q q'} hq hq' => by
    rw [hR hq hq', hO hq, hO hq']
    have h1 := P.cY.mem_iff (x := ⟨_, ov_mem q.2 (hSw hq)⟩) (y := ⟨_, ov_mem q'.2 (hSw hq')⟩)
    rw [← Sub.coe_mem] at h1
    exact h1.symm
  suffices h : ∃ c, ∀ x, x ∈ G.chkEmb S → e (app c x) = app O (e x) by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, fun q hq => (hc _ (G.chkEmb.mem_iff.2 hq)).trans (by rw [hechk]; exact hO hq)⟩
  refine e.exists_fn_of_rel hRd (fun x y hx hy => ?_) fun x hx t ht => ?_
  · obtain ⟨q, hq, rfl⟩ := G.chkEmb.mem_map.1 hx
    obtain ⟨q', hq', rfl⟩ := G.chkEmb.mem_map.1 hy
    rw [hechk, hechk]; exact hmO hq hq'
  · obtain ⟨q, hq, rfl⟩ := G.chkEmb.mem_map.1 hx
    rw [hechk, hO hq] at ht
    obtain ⟨β, hβ, rfl⟩ := P.cY.mem_map.1 (show t ∈ P.cY ⟨_, ov_mem q.2 (hSw hq)⟩ from ht)
    have h2 : (β : A) ∈ P.ov q := Sub.coe_mem.2 hβ
    have h3 := (mem_cbF hl).1 (hS.1 hq)
    obtain ⟨q', hq'X, hq', h4⟩ := P.exists_ov_eq χ.2 hχ0A β.2 (hχA.trans h2 (h3.2.2.app_mem (P.tr_mem_cbs _)))
    have hq'S : (⟨q', hq'X⟩ : P.X) ∈ S := hS.2 hq'
    refine ⟨_, G.chkEmb.mem_iff.2 hq'S, ?_⟩
    rw [hechk, hO hq'S]
    exact (congrArg (fun a => col P.y (i a)) h4).symm

theorem coe_app_X (a b : P.X) : ((app a b : P.X) : A) = app (a : A) b := UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) (Sub.inc P.X) ![a, b]

theorem coe_app_Y (a b : P.Y) : ((app a b : P.Y) : A) = app (a : A) b := UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) (Sub.inc P.Y) ![a, b]

theorem lX_eq {n : P.X} (hnl : app δ (n : A) = l) : app P.δX n = P.lX := Subtype.ext ((P.coe_app_δX n).trans hnl)

theorem isLim_j {κ : P.X} (hκ : IsLim κ) : IsLim (P.j κ) := (UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) P.j ![κ]).2 hκ

theorem omega_mem_j {κ : P.X} (hκ : omega ∈ κ) : omega ∈ P.j κ := (UP.map_iff (P := fun _ c => omega ∈ c 0) (by prove_up) P.j ![κ]).2 hκ

/-- The functions `h ∈ Y` and `f ∈ X` have the same value at `U`-almost all points, after the collapses. -/
def Sim (U : P.X) (h : P.Y) (f : P.X) : Prop := ∃ D, D ∈ U ∧ ∀ u, u ∈ D → P.cY (app h (P.j u)) = P.cX (app f u)

/-- A set of the image of an ultrafilter of `X`, which is closed under intersections of families that are indexed by elements of `V_κ`, `κ > l`, contains the image of the points of a set of the
ultrafilter. -/
theorem exists_subset_of_mem_j {κ Z U : P.X} (hκ : IsLim κ) (hlκ : P.lX ∈ κ) (hU : IsCM κ Z U) {B : P.Y} (hB : B ∈ P.j U) : ∃ C, C ∈ U ∧ ∀ u, u ∈ C → P.j u ∈ B := by
  obtain ⟨F, w, hF, hw, hwl, hBF⟩ := P.rep B B.2
  let F' : P.X := ⟨F, hF⟩
  let w' : P.X := ⟨w, hw⟩
  have hw' : w' ∈ Vs P.lX := (UP.map_iff (P := fun _ c => c 0 ∈ Vs (c 1)) (by prove_up) (Sub.inc P.X) ![w', P.lX]).1 hwl
  let I : P.X := sep (cbs w') fun v => app F' v ∈ U
  have hI : ∀ v, v ∈ I ↔ v ∈ cbs w' ∧ app F' v ∈ U := fun v => mem_sep
  have hIκ : I ∈ Vs κ := isTrans_mem_Vs hκ (fun v hv => ((hI v).1 hv).1) (Vs_mono P.isLim_lX.1 hκ.1 (hκ.1.1 _ hlκ) _ (cbs_mem_Vs P.isLim_lX hw'))
  refine ⟨_, hU.inter I F' hIκ fun v hv => ((hI v).1 hv).2, fun u hu => ?_⟩
  have h1 : ∀ v, v ∈ cbs w' → app F' v ∈ U → u ∈ app F' v := fun v hv hv' => ((mem_sep).1 hu).2 v ((hI v).2 ⟨hv, hv'⟩)
  have h2 := (UP.map_iff (P := fun _ c => ∀ v, v ∈ cbs (c 0) → app (c 1) v ∈ c 2 → c 3 ∈ app (c 1) v) (by prove_up) (Sub.inc P.X) ![w', F', U, u]).2 h1
  have h3 : app F (P.tr w) ∈ (U : A) := hBF ▸ Sub.coe_mem.2 hB
  have h4 : (u : A) ∈ app F (P.tr w) := h2 _ (P.tr_mem_cbs w) h3
  exact Sub.coe_mem.1 (show (u : A) ∈ (B : A) from hBF.symm ▸ h4)

end ZF

section ZFC

variable [IsZFC A] [IsZF V] {i : EndEmb A V} {δ l : A} (P : HullPair i δ l) {n κ Z χ U : P.X}

theorem omega_mem_of_lX_mem (hκ : IsLim κ) (hlκ : P.lX ∈ κ) : omega ∈ κ :=
  hκ.1.trans ((UP.map_iff (P := fun _ c => omega ∈ c 0) (by prove_up) (Sub.inc P.X) ![P.lX]).1 P.omega_mem_l) hlκ

theorem condQ_mem_Vs (hκ : IsLim κ) (hlκ : P.lX ∈ κ) (hnl : app δ (n : A) = l) : condQ (app P.δX n) ∈ Vs κ := by
  rw [P.lX_eq hnl]; exact isTrans_mem_Vs hκ (fun a ha => (mem_condQ.1 ha).1) (Vs_mem_Vs hκ hlκ)

/-- **(a)** For every function `f` of `X` from `Z` to the ordinal `χ` there is a function of `Y` that has the same values at almost all points. -/
theorem exists_sim (hn : n ∈ (omega : P.X)) (hnl : app δ (n : A) = l) (hκ : IsLim κ) (hlκ : P.lX ∈ κ) (hU : IsCM κ Z U) (hχ : IsOrd χ) (hχ0 : ∅ ∈ χ) {f : P.X} (hf : f ∈ funcs Z χ) :
    ∃ h, h ∈ funcs (P.j Z) (P.j χ) ∧ P.Sim U h f := by
  let G := P.gen hn
  let e := P.extE hn
  have hechk : ∀ z, e (G.chkEmb z) = P.cX z := P.extE_chk hn
  have hlX := P.isLim_lX
  have hχA : (∅ : A) ∈ (χ : A) := (UP.map_iff (P := fun _ c => ∅ ∈ c 0) (by prove_up) (Sub.inc P.X) ![χ]).2 hχ0
  have hκV : Vs P.lX ∈ Vs κ := Vs_mem_Vs hκ hlκ
  have hf' := mem_funcs.1 hf
  obtain ⟨c, hc⟩ := P.exists_rank_fn hn hnl hχ hχ0
  let S : P.X := cbF χ P.lX
  -- pairs that represent the values of `f`
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun x y => y ∈ G.chkEmb S ∧ app c y = app (G.chkEmb f) x) (G.chkEmb Z) fun x hx => by
    obtain ⟨u, hu, rfl⟩ := G.chkEmb.mem_map.1 hx
    have h1 := hf'.app_mem hu
    obtain ⟨β, hβ, h2⟩ := P.cY.mem_map.1 (P.cX_subset_cY χ hχ _ (P.cX.mem_iff.2 h1))
    obtain ⟨q, hqX, hq, h3⟩ := P.exists_ov_eq χ.2 hχA β.2 (Sub.coe_mem.2 hβ)
    have hqS : (⟨q, hqX⟩ : P.X) ∈ S := P.mem_cbF_X.2 hq
    refine ⟨G.chkEmb ⟨q, hqX⟩, G.chkEmb.mem_iff.2 hqS, e.inj ?_⟩
    rw [← G.chkEmb.map_app, hechk, h2]
    exact (hc _ hqS).trans (congrArg (fun a => col P.y (i a)) h3)
  obtain ⟨D, F', hD, hF'⟩ := G.exists_mem_agree_on hκ (P.condQ_mem_Vs hκ hlκ hnl) hU (f := F) fun u hu => by
    obtain ⟨h1, -⟩ := hF _ (G.chkEmb.mem_iff.2 hu)
    obtain ⟨q, -, h2⟩ := G.chkEmb.mem_map.1 h1
    exact ⟨q, h2⟩
  have hD' : ∀ u, u ∈ D → app F' u ∈ S ∧ col P.y (i (P.ov (app F' u : P.X))) = P.cX (app f u) := fun u hu => by
    obtain ⟨h1, h2⟩ := hF _ (G.chkEmb.mem_iff.2 (hU.sub D hD u hu))
    rw [hF' u hu, G.chkEmb.mem_iff] at h1
    rw [hF' u hu, ← G.chkEmb.map_app] at h2
    exact ⟨h1, by rw [← hc _ h1, ← hechk]; exact congrArg e h2⟩
  -- one set `w` for almost all points
  have h3 : ∀ u, u ∈ D → app (lam D fun u => psnd (app F' u)) u = psnd (app F' u) := fun u hu => app_lam hu
  obtain ⟨w, hw, E, hE, hEw⟩ := hU.exists_const (F := lam D fun u => psnd (app F' u)) hκV hD ((isFn_lam _).isFunc fun u hu => by
    rw [h3 u hu]; exact ((mem_cbF hlX).1 (hD' u hu).1).2.1)
  have hE1 : ∀ u, u ∈ E → psnd (app F' u) = w ∧ IsFunc (pfst (app F' u)) (cbs w) χ := fun u hu => by
    obtain ⟨h4, h5⟩ := hEw u hu
    rw [h3 u h4] at h5
    have h6 := ((mem_cbF hlX).1 (hD' u h4).1).2.2
    exact ⟨h5.symm, h5 ▸ h6⟩
  have hE2 : ∀ u, u ∈ (E : A) → psnd (app (F' : A) u) = w ∧ IsFunc (pfst (app (F' : A) u)) (cbs (w : A)) χ :=
    (UP.map_iff (P := fun _ c => ∀ u, u ∈ c 0 → psnd (app (c 1) u) = c 2 ∧ IsFunc (pfst (app (c 1) u)) (cbs (c 2)) (c 3)) (by prove_up) (Sub.inc P.X) ![E, F', w, χ]).2 hE1
  have hwl : (w : A) ∈ Vs l := (UP.map_iff (P := fun _ c => c 0 ∈ Vs (c 1)) (by prove_up) (Sub.inc P.X) ![w, P.lX]).2 hw
  -- the function
  let k : A := lam (cbs (w : A)) fun v => lam (Z : A) fun u => sep (app (pfst (app (F' : A) u)) v) fun _ => u ∈ (E : A)
  have hk : k ∈ P.X := UT.mem_sub (f := fun _ c => lam (cbs (c 0)) fun v => lam (c 1) fun u => sep (app (pfst (app (c 2) u)) v) fun _ => u ∈ c 3) (by prove_up) P.X
    ![w, Z, F', E] fun k => by fin_cases k <;> exact Subtype.property _
  let h : A := app k (P.tr w)
  have hh : h = lam (Z : A) fun u => sep (app (pfst (app (F' : A) u)) (P.tr w)) fun _ => u ∈ (E : A) := app_lam (P.tr_mem_cbs w)
  have hhE : ∀ u, u ∈ (Z : A) → u ∈ (E : A) → app h u = app (pfst (app (F' : A) u)) (P.tr w) := fun u hu hu' => by
    rw [hh, app_lam hu]; exact ext fun z => by rw [mem_sep]; exact and_iff_left hu'
  have hhf : h ∈ funcs (Z : A) χ := by
    rw [mem_funcs, hh]
    refine (isFn_lam _).isFunc fun u hu => ?_
    by_cases hu' : u ∈ (E : A)
    · have h4 := hhE u hu hu'
      rw [hh] at h4
      rw [h4]; exact (hE2 u hu').2.app_mem (P.tr_mem_cbs w)
    · rw [app_lam hu, show (sep (app (pfst (app (F' : A) u)) (P.tr w)) fun _ => u ∈ (E : A)) = ∅ from eq_empty_iff.2 fun z hz => hu' ((mem_sep).1 hz).2]
      exact hχA
  refine ⟨⟨h, Sub.app_mem (P.le hk) (P.tr_mem _ w.2 hwl)⟩, (UP.map_iff (P := fun _ c => c 0 ∈ funcs (c 1) (c 2)) (by prove_up) (Sub.inc P.Y) ![⟨h, _⟩, P.j Z, P.j χ]).1 hhf, E, hE, fun u hu => ?_⟩
  obtain ⟨h4, -⟩ := hEw u hu
  have h5 : app h (u : A) = P.ov (app F' u : P.X) := by
    rw [hhE _ (Sub.coe_mem.2 (hU.sub D hD u h4)) (Sub.coe_mem.2 hu), ov, P.coe_app_X, (hE2 _ (Sub.coe_mem.2 hu)).1]
  rw [← (hD' u h4).2, ← h5]
  exact congrArg (fun a => col P.y (i a)) (P.coe_app_Y _ _)

/-- **(b)** A function of `Y` that is bounded at every point by a function that is similar to a function of `X` is similar to a function of `X`. -/
theorem exists_sim_of_le (hn : n ∈ (omega : P.X)) (hnl : app δ (n : A) = l) (hκ : IsLim κ) (hlκ : P.lX ∈ κ) (hU : IsCM κ Z U) (hχ : IsOrd χ) (hχ0 : ∅ ∈ χ) {h h₀ : P.Y} {f₀ : P.X}
    (hh : h ∈ funcs (P.j Z) (P.j χ)) (hf₀ : f₀ ∈ funcs Z χ) (hs : P.Sim U h₀ f₀) (hle : ∀ u, u ∈ P.j Z → app h u ⊆ app h₀ u) : ∃ f, f ∈ funcs Z χ ∧ P.Sim U h f := by
  let G := P.gen hn
  let e := P.extE hn
  have hechk : ∀ z, e (G.chkEmb z) = P.cX z := P.extE_chk hn
  have hlX := P.isLim_lX
  have hχA : (∅ : A) ∈ (χ : A) := (UP.map_iff (P := fun _ c => ∅ ∈ c 0) (by prove_up) (Sub.inc P.X) ![χ]).2 hχ0
  have hχY : IsOrd (P.j χ) := P.isOrd_j hχ
  have hf₀' := mem_funcs.1 hf₀
  have hh' := mem_funcs.1 hh
  obtain ⟨D₀, hD₀, hD₀'⟩ := hs
  obtain ⟨F, w, hF, hw, hwl, hhF⟩ := P.rep h h.2
  obtain ⟨c, hc⟩ := P.exists_rank_fn hn hnl hχ hχ0
  -- the pairs that represent the values of `h`
  let q : A := lam (Z : A) fun u => opair (lam (cbs w) fun v => sep (app (app F v) u) fun _ => app (app F v) u ∈ (χ : A)) w
  have hq : q ∈ P.X := UT.mem_sub (f := fun _ c => lam (c 0) fun u => opair (lam (cbs (c 1)) fun v => sep (app (app (c 2) v) u) fun _ => app (app (c 2) v) u ∈ c 3) (c 1)) (by prove_up)
    P.X ![Z, w, F, χ] fun k => by
      fin_cases k
      · exact Subtype.property _
      · exact hw
      · exact hF
      · exact Subtype.property _
  let q' : P.X := ⟨q, hq⟩
  have hqS : ∀ u, u ∈ (Z : A) → app q u ∈ cbF (χ : A) l := fun u hu => by
    rw [show app q u = _ from app_lam hu, opair_mem_cbF P.isLim_l]
    refine ⟨hwl, (isFn_lam _).isFunc fun v hv => ?_⟩
    rw [app_lam hv]
    by_cases h1 : app (app F v) u ∈ (χ : A)
    · rwa [show (sep (app (app F v) u) fun _ => app (app F v) u ∈ (χ : A)) = app (app F v) u from ext fun z => by rw [mem_sep]; exact and_iff_left h1]
    · rwa [show (sep (app (app F v) u) fun _ => app (app F v) u ∈ (χ : A)) = ∅ from eq_empty_iff.2 fun z hz => h1 ((mem_sep).1 hz).2]
  have hqX : ∀ u, u ∈ Z → app q' u ∈ cbF χ P.lX := fun u hu => P.mem_cbF_X.2 (by rw [P.coe_app_X]; exact hqS _ (Sub.coe_mem.2 hu))
  have hqv : ∀ u, u ∈ Z → P.ov (app q' u : P.X) = (app h (P.j u) : P.Y) := fun u hu => by
    have hu' := Sub.coe_mem.2 hu
    have h1 : app (app F (P.tr w)) (u : A) ∈ (χ : A) := by
      have h2 := Sub.coe_mem.2 (hh'.app_mem ((UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) P.j ![u, Z]).2 hu))
      rwa [P.coe_app_Y, hhF] at h2
    rw [P.coe_app_X, show app (q' : A) (u : A) = _ from app_lam hu', ov, pfst_opair, psnd_opair, app_lam (P.tr_mem_cbs w), P.coe_app_Y, hhF]
    exact ext fun z => by rw [mem_sep]; exact and_iff_left h1
  -- the values belong to `X`
  let K : G.Ext := lam (G.chkEmb Z) fun x => sep (app c (app (G.chkEmb q') x)) fun _ => x ∈ G.chkEmb D₀
  have hK : ∀ u, u ∈ Z → ∃ ξ, ξ ∈ χ ∧ app K (G.chkEmb u) = G.chkEmb ξ ∧ (u ∈ D₀ → P.cY (app h (P.j u)) = P.cX ξ) := fun u hu => by
    have h1 : app K (G.chkEmb u) = sep (app c (G.chkEmb (app q' u))) fun _ => G.chkEmb u ∈ G.chkEmb D₀ := by
      rw [show app K (G.chkEmb u) = _ from app_lam (G.chkEmb.mem_iff.2 hu), G.chkEmb.map_app]
    by_cases hu' : u ∈ D₀
    · have h2 : app K (G.chkEmb u) = app c (G.chkEmb (app q' u)) := by
        rw [h1]; exact ext fun z => by rw [mem_sep]; exact and_iff_left (G.chkEmb.mem_iff.2 hu')
      have h3 : e (app K (G.chkEmb u)) = P.cY (app h (P.j u)) := by
        rw [h2]; exact (hc _ (hqX u hu)).trans (congrArg (fun a => col P.y (i a)) (hqv u hu))
      have hju : P.j u ∈ P.j Z := (UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) P.j ![u, Z]).2 hu
      have h4 : P.cY (app h (P.j u)) ⊆ P.cX (app f₀ u) := by rw [← hD₀' u hu', P.cY.subset_iff]; exact hle _ hju
      have h5 := hf₀'.app_mem hu
      obtain ⟨ξ, hξ, h6⟩ : ∃ ξ, ξ ∈ χ ∧ P.cY (app h (P.j u)) = P.cX ξ := by
        rcases ((P.cY.isOrd_iff.2 (hχY.mem (hh'.app_mem hju))).subset_iff (P.cX.isOrd_iff.2 (hχ.mem h5))).1 h4 with h6 | h6
        · obtain ⟨ξ, hξ, h7⟩ := P.cX.mem_map.1 h6
          exact ⟨ξ, hχ.trans hξ h5, h7⟩
        · exact ⟨_, h5, h6⟩
      exact ⟨ξ, hξ, e.inj (by rw [h3, h6, hechk]), fun _ => h6⟩
    · refine ⟨∅, hχ0, ?_, fun h => (hu' h).elim⟩
      rw [h1, G.chkEmb.map_empty]
      exact eq_empty_iff.2 fun z hz => hu' (G.chkEmb.mem_iff.1 ((mem_sep).1 hz).2)
  obtain ⟨D, f', hD, hf'⟩ := G.exists_mem_agree_on hκ (P.condQ_mem_Vs hκ hlκ hnl) hU (f := K) fun u hu => let ⟨ξ, _, h1, _⟩ := hK u hu; ⟨ξ, h1⟩
  have hf1 : ∀ u, u ∈ Z → app (lam Z fun u => sep (app f' u) fun _ => app f' u ∈ χ) u = sep (app f' u) fun _ => app f' u ∈ χ := fun u hu => app_lam hu
  refine ⟨lam Z fun u => sep (app f' u) fun _ => app f' u ∈ χ, mem_funcs.2 ((isFn_lam _).isFunc fun u hu => ?_), D ∩ D₀, hU.inter_mem hκ (P.omega_mem_of_lX_mem hκ hlκ) hD hD₀, fun u hu => ?_⟩
  · rw [app_lam hu]
    by_cases h1 : app f' u ∈ χ
    · rwa [show (sep (app f' u) fun _ => app f' u ∈ χ) = app f' u from ext fun z => by rw [mem_sep]; exact and_iff_left h1]
    · rwa [show (sep (app f' u) fun _ => app f' u ∈ χ) = ∅ from eq_empty_iff.2 fun z hz => h1 ((mem_sep).1 hz).2]
  · obtain ⟨huD, huD₀⟩ := mem_inter.1 hu
    have huZ := hU.sub D hD u huD
    obtain ⟨ξ, hξ, h1, h2⟩ := hK u huZ
    have h3 : app f' u = ξ := G.chkEmb.inj ((hf' u huD).symm.trans h1)
    rw [h2 huD₀, hf1 u huZ, h3]
    exact congrArg P.cX (ext fun z => by rw [mem_sep]; exact (and_iff_left hξ).symm)

theorem isCM_j (hU : IsCM κ Z U) : IsCM (P.j κ) (P.j Z) (P.j U) := (UP.map_iff (P := fun _ c => IsCM (c 0) (c 1) (c 2)) (by prove_up) P.j ![κ, Z, U]).2 hU

/-- **(c)** The order of two functions of `Y` modulo the image of `U` is the order of similar functions of `X` modulo `U`. -/
theorem Sim.mem_iff (hκ : IsLim κ) (hlκ : P.lX ∈ κ) (hU : IsCM κ Z U) {h h' : P.Y} {f f' : P.X} (hs : P.Sim U h f) (hs' : P.Sim U h' f') :
    sep (P.j Z) (fun u => app h u ∈ app h' u) ∈ P.j U ↔ sep Z (fun u => app f u ∈ app f' u) ∈ U := by
  obtain ⟨D, hD, h1⟩ := hs
  obtain ⟨D', hD', h2⟩ := hs'
  have hω := P.omega_mem_of_lX_mem hκ hlκ
  have hDD := hU.inter_mem hκ hω hD hD'
  have key : ∀ u, u ∈ D ∩ D' → (app h (P.j u) ∈ app h' (P.j u) ↔ app f u ∈ app f' u) := fun u hu => by
    obtain ⟨h3, h4⟩ := mem_inter.1 hu
    rw [← P.cY.mem_iff, h1 u h3, h2 u h4, P.cX.mem_iff]
  constructor
  · intro h3
    obtain ⟨C, hC, h4⟩ := P.exists_subset_of_mem_j hκ hlκ hU h3
    refine hU.up _ _ (hU.inter_mem hκ hω hC hDD) (fun u hu => ?_) fun u hu => ((mem_sep).1 hu).1
    obtain ⟨h5, h6⟩ := mem_inter.1 hu
    exact (mem_sep).2 ⟨hU.sub C hC u h5, (key u h6).1 ((mem_sep).1 (h4 u h5)).2⟩
  · intro h3
    by_contra hcon
    have h4 := (P.isCM_j hU).compl_mem (P.isLim_j hκ) (P.omega_mem_j hω) (fun u hu => ((mem_sep).1 hu).1) hcon
    obtain ⟨C, hC, h5⟩ := P.exists_subset_of_mem_j hκ hlκ hU h4
    obtain ⟨u, hu⟩ := hU.exists_mem (ord_mem_Vs hκ (empty_mem_lim hκ)) (hU.inter_mem hκ hω (hU.inter_mem hκ hω hC hDD) h3)
    obtain ⟨h6, h7⟩ := mem_inter.1 hu
    obtain ⟨h8, h9⟩ := mem_inter.1 h6
    obtain ⟨h10, h11⟩ := mem_sdiff.1 (h5 u h8)
    exact h11 ((mem_sep).2 ⟨h10, (key u h9).2 ((mem_sep).1 h7).2⟩)

/-- **Similar functions represent the same ordinal**, after the collapses. -/
theorem Sim.ur_eq (hn : n ∈ (omega : P.X)) (hnl : app δ (n : A) = l) (hκ : IsLim κ) (hlκ : P.lX ∈ κ) (hU : IsCM κ Z U) (hχ : IsOrd χ) (hχ0 : ∅ ∈ χ) {h : P.Y} {f : P.X}
    (hh : h ∈ funcs (P.j Z) (P.j χ)) (hf : f ∈ funcs Z χ) (hs : P.Sim U h f) : P.cY (ur (P.j Z) (P.j χ) (P.j U) h) = P.cX (ur Z χ U f) := by
  have hω := P.omega_mem_of_lX_mem hκ hlκ
  have hu := hU.isUlp hκ hω hχ
  have hu' := (P.isCM_j hU).isUlp (P.isLim_j hκ) (P.omega_mem_j hω) (P.isOrd_j hχ)
  have hmem : ∀ {h h' : P.Y} {f f' : P.X}, h ∈ funcs (P.j Z) (P.j χ) → h' ∈ funcs (P.j Z) (P.j χ) → f ∈ funcs Z χ → f' ∈ funcs Z χ → P.Sim U h f → P.Sim U h' f' →
      (ur (P.j Z) (P.j χ) (P.j U) h ∈ ur (P.j Z) (P.j χ) (P.j U) h' ↔ ur Z χ U f ∈ ur Z χ U f') := fun hh hh' hf hf' hs hs' => by
    rw [hu'.ur_mem_iff hh hh', hu.ur_mem_iff hf hf']; exact Sim.mem_iff P hκ hlκ hU hs hs'
  -- the statement in `V`, for the induction
  let r : A := lam (funcs (Z : A) χ) (ur (Z : A) χ U)
  have hfX : ∀ f : P.X, f ∈ funcs Z χ ↔ (f : A) ∈ funcs (Z : A) χ := fun f => (UP.map_iff (P := fun _ c => c 0 ∈ funcs (c 1) (c 2)) (by prove_up) (Sub.inc P.X) ![f, Z, χ]).symm
  have hhY : ∀ h : P.Y, h ∈ funcs (P.j Z) (P.j χ) ↔ (h : A) ∈ funcs (Z : A) χ := fun h =>
    (UP.map_iff (P := fun _ c => c 0 ∈ funcs (c 1) (c 2)) (by prove_up) (Sub.inc P.Y) ![h, P.j Z, P.j χ]).symm
  have hrX : ∀ f : P.X, f ∈ funcs Z χ → P.cX (ur Z χ U f) = col P.x (app (i r) (i (f : A))) := fun f hf => by
    have h1 : ((ur Z χ U f : P.X) : A) = ur (Z : A) χ U f := UT.map_eq (f := fun _ c => ur (c 0) (c 1) (c 2) (c 3)) (by prove_up) (Sub.inc P.X) ![Z, χ, U, f]
    rw [← i.map_app, show app r (f : A) = _ from app_lam ((hfX f).1 hf), ← h1]; rfl
  have hrY : ∀ h : P.Y, h ∈ funcs (P.j Z) (P.j χ) → P.cY (ur (P.j Z) (P.j χ) (P.j U) h) = col P.y (app (i r) (i (h : A))) := fun h hh => by
    have h1 : ((ur (P.j Z) (P.j χ) (P.j U) h : P.Y) : A) = ur (Z : A) χ U h := UT.map_eq (f := fun _ c => ur (c 0) (c 1) (c 2) (c 3)) (by prove_up) (Sub.inc P.Y) ![P.j Z, P.j χ, P.j U, h]
    rw [← i.map_app, show app r (h : A) = _ from app_lam ((hhY h).1 hh), ← h1]; rfl
  let Q : V → Prop := fun z => ∀ a, a ∈ P.x → ∀ b, b ∈ P.y → a ∈ i (funcs (Z : A) χ) → b ∈ i (funcs (Z : A) χ) →
    (∃ D, D ∈ P.x ∧ D ∈ i (U : A) ∧ ∀ u, u ∈ P.x → u ∈ D → col P.y (app b u) = col P.x (app a u)) → col P.x (app (i r) a) = z → col P.y (app (i r) b) = z
  have hQ : ∀ z, Q z ↔ ∀ (f : P.X) (h : P.Y), f ∈ funcs Z χ → h ∈ funcs (P.j Z) (P.j χ) → P.Sim U h f → P.cX (ur Z χ U f) = z → P.cY (ur (P.j Z) (P.j χ) (P.j U) h) = z := fun z => by
    have hv : ∀ (f u : P.X) (h : P.Y), col P.y (app (i (h : A)) (i (u : A))) = P.cY (app h (P.j u)) ∧ col P.x (app (i (f : A)) (i (u : A))) = P.cX (app f u) := fun f u h =>
      ⟨by rw [P.cY_apply, P.coe_app_Y, i.map_app, P.coe_j], by rw [P.cX_apply, P.coe_app_X, i.map_app]⟩
    constructor
    · intro h1 f h hf hh ⟨D, hD, hD'⟩ hz
      rw [hrY h hh]
      refine h1 _ (P.mem_x.2 f.2) _ (P.mem_y.2 h.2) (i.mem_iff.2 ((hfX f).1 hf)) (i.mem_iff.2 ((hhY h).1 hh)) ⟨i (D : A), P.mem_x.2 D.2, i.mem_iff.2 (Sub.coe_mem.2 hD), fun u hu huD => ?_⟩ (by rw [← hrX f hf]; exact hz)
      obtain ⟨u, rfl⟩ := P.of_mem_x u hu
      have h2 := hD' ⟨u, P.mem_x.1 hu⟩ (Sub.coe_mem.1 (i.mem_iff.1 huD))
      rw [← (hv f ⟨u, P.mem_x.1 hu⟩ h).1, ← (hv f ⟨u, P.mem_x.1 hu⟩ h).2] at h2
      exact h2
    · intro h1 a ha b hb haf hbf ⟨D, hD, hDU, hD'⟩ hz
      obtain ⟨a, rfl⟩ := P.of_mem_x a ha
      obtain ⟨b, rfl⟩ := P.of_mem_y b hb
      obtain ⟨D, rfl⟩ := P.of_mem_x D hD
      have hf := (hfX ⟨a, P.mem_x.1 ha⟩).2 (i.mem_iff.1 haf)
      have hh := (hhY ⟨b, P.mem_y.1 hb⟩).2 (i.mem_iff.1 hbf)
      rw [← hrY ⟨b, P.mem_y.1 hb⟩ hh]
      refine h1 ⟨a, P.mem_x.1 ha⟩ _ hf hh ⟨⟨D, P.mem_x.1 hD⟩, Sub.coe_mem.1 (i.mem_iff.1 hDU), fun u hu => ?_⟩ (by rw [hrX _ hf]; exact hz)
      rw [← (hv ⟨a, P.mem_x.1 ha⟩ u ⟨b, P.mem_y.1 hb⟩).1, ← (hv ⟨a, P.mem_x.1 ha⟩ u ⟨b, P.mem_y.1 hb⟩).2]
      exact hD' _ (P.mem_x.2 u.2) (i.mem_iff.2 (Sub.coe_mem.2 hu))
  have key : ∀ z, Q z := fun z => by
    refine mem_induction (P := Q) (by prove_def) (fun z ih => (hQ z).2 fun f h hf hh hs hz => ?_) z
    replace ih := fun z' hz' => (hQ z').1 (ih z' hz')
    refine SetModel.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨β, hβ, rfl⟩ := P.cY.mem_map.1 ht
      obtain ⟨h₁, hh₁, rfl⟩ := hu'.mem_jO.1 (hu'.isOrd_jO.trans hβ (hu'.ur_mem_jO hh))
      -- the minimum of `h₁` and `h`
      have hm : ∀ u, u ∈ P.j Z → app (lam (P.j Z) fun u => app h₁ u ∩ app h u) u = app h₁ u ∩ app h u := fun u hu => app_lam hu
      have hm1 : ∀ u, u ∈ P.j Z → app h₁ u ⊆ app h u → app h₁ u ∩ app h u = app h₁ u := fun u _ h1 =>
        SetModel.ext fun z => by rw [mem_inter]; exact ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1 z h2⟩⟩
      have hh₂ : (lam (P.j Z) fun u => app h₁ u ∩ app h u) ∈ funcs (P.j Z) (P.j χ) := mem_funcs.2 ((isFn_lam _).isFunc fun u hu => by
        rw [hm u hu]
        rcases (hu'.isOrd_app hh₁ hu).mem_or_subset (hu'.isOrd_app hh hu) with h1 | h1
        · rw [hm1 u hu ((hu'.isOrd_app hh hu).1 _ h1)]; exact (mem_funcs.1 hh₁).app_mem hu
        · rw [show app h₁ u ∩ app h u = app h u from SetModel.ext fun z => by rw [mem_inter]; exact ⟨fun h2 => h2.2, fun h2 => ⟨h1 z h2, h2⟩⟩]
          exact (mem_funcs.1 hh).app_mem hu)
      have h3 : ur (P.j Z) (P.j χ) (P.j U) (lam (P.j Z) fun u => app h₁ u ∩ app h u) = ur (P.j Z) (P.j χ) (P.j U) h₁ :=
        (hu'.ur_eq_iff hh₂ hh₁).2 (hu'.ult.sep_of ((hu'.ur_mem_iff hh₁ hh).1 hβ) (by prove_def) fun u hu => by
          obtain ⟨h4, h5⟩ := (mem_sep).1 hu
          rw [hm u h4, hm1 u h4 ((hu'.isOrd_app hh h4).1 _ h5)])
      obtain ⟨f₂, hf₂, hs₂⟩ := P.exists_sim_of_le hn hnl hκ hlκ hU hχ hχ0 hh₂ hf hs fun u hu => by
        rw [hm u hu]; exact fun z hz => (mem_inter.1 hz).2
      rw [← h3] at hβ ⊢
      have h4 := P.cX.mem_iff.2 ((hmem hh₂ hh hf₂ hf hs₂ hs).1 hβ)
      rw [hz] at h4
      rwa [ih _ h4 f₂ _ hf₂ hh₂ hs₂ rfl]
    · rw [← hz] at ht
      obtain ⟨β, hβ, rfl⟩ := P.cX.mem_map.1 ht
      obtain ⟨f₁, hf₁, rfl⟩ := hu.mem_jO.1 (hu.isOrd_jO.trans hβ (hu.ur_mem_jO hf))
      obtain ⟨h₁, hh₁, hs₁⟩ := P.exists_sim hn hnl hκ hlκ hU hχ hχ0 hf₁
      rw [← ih _ (hz ▸ ht) f₁ h₁ hf₁ hh₁ hs₁ rfl, P.cY.mem_iff]
      exact (hmem hh₁ hh hf₁ hf hs₁ hs).2 hβ
  exact (hQ _).1 (key _) f h hf hh hs rfl

theorem j_jO : P.j (jO Z χ U) = jO (P.j Z) (P.j χ) (P.j U) := UT.map_eq (f := fun _ c => jO (c 0) (c 1) (c 2)) (by prove_up) P.j ![Z, χ, U]

theorem mem_j_iff_mem {a b : P.X} : P.j a ∈ P.j b ↔ a ∈ b := UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) P.j ![a, b]

/-- Every ordinal `α` that is represented by functions of `X` modulo `U` is, after the collapse, represented by functions of `Y` modulo the image of `U`. -/
theorem cX_jO_subset (hn : n ∈ (omega : P.X)) (hnl : app δ (n : A) = l) (hκ : IsLim κ) (hlκ : P.lX ∈ κ) (hU : IsCM κ Z U) (hχ : IsOrd χ) (hχ0 : ∅ ∈ χ) :
    P.cX (jO Z χ U) ⊆ P.cY (P.j (jO Z χ U)) := fun t ht => by
  have hω := P.omega_mem_of_lX_mem hκ hlκ
  obtain ⟨α, hα, rfl⟩ := P.cX.mem_map.1 ht
  obtain ⟨f, hf, rfl⟩ := (hU.isUlp hκ hω hχ).mem_jO.1 hα
  obtain ⟨h, hh, hs⟩ := P.exists_sim hn hnl hκ hlκ hU hχ hχ0 hf
  rw [← Sim.ur_eq P hn hnl hκ hlκ hU hχ hχ0 hh hf hs, P.cY.mem_iff, P.j_jO]
  exact ((P.isCM_j hU).isUlp (P.isLim_j hκ) (P.omega_mem_j hω) (P.isOrd_j hχ)).ur_mem_jO hh

/-- **The maps between the represented ordinals agree.** Let the ultrafilter `U'` project to `U` by the restriction `u ↦ u ↾ k`. If the ordinal `α'` of `Y` and the ordinal `α` of `X`, which is
represented modulo `U`, have the same collapse, then their images under the maps that are given by the restriction have the same collapse. -/
theorem cY_jj_eq (hn : n ∈ (omega : P.X)) (hnl : app δ (n : A) = l) (hκ : IsLim κ) (hlκ : P.lX ∈ κ) (hU : IsCM κ Z U) (hχ : IsOrd χ) (hχ0 : ∅ ∈ χ) {U' k α : P.X} (hU' : IsCM κ Z U')
    (hr : ∀ u, u ∈ Z → rst u k ∈ Z) (hc : ∀ B, B ∈ U → sep Z (fun u => rst u k ∈ B) ∈ U') (hα : α ∈ jO Z χ U) {α' : P.Y} (hα' : P.cY α' = P.cX α) :
    P.cY (jj (P.j Z) (P.j χ) (P.j U) (P.j U') (P.j k) α') = P.cX (jj Z χ U U' k α) := by
  have hω := P.omega_mem_of_lX_mem hκ hlκ
  have hu := hU.isUlp hκ hω hχ
  have hu1 := hU'.isUlp hκ hω hχ
  have hv := (P.isCM_j hU).isUlp (P.isLim_j hκ) (P.omega_mem_j hω) (P.isOrd_j hχ)
  have hv1 := (P.isCM_j hU').isUlp (P.isLim_j hκ) (P.omega_mem_j hω) (P.isOrd_j hχ)
  have hrY : ∀ u, u ∈ P.j Z → rst u (P.j k) ∈ P.j Z := (UP.map_iff (P := fun _ c => ∀ u, u ∈ c 0 → rst u (c 1) ∈ c 0) (by prove_up) P.j ![Z, k]).2 hr
  have hcY : ∀ B, B ∈ P.j U → sep (P.j Z) (fun u => rst u (P.j k) ∈ B) ∈ P.j U' :=
    (UP.map_iff (P := fun _ c => ∀ B, B ∈ c 0 → sep (c 1) (fun u => rst u (c 2) ∈ B) ∈ c 3) (by prove_up) P.j ![U, Z, k, U']).2 hc
  obtain ⟨f, hf, rfl⟩ := hu.mem_jO.1 hα
  obtain ⟨h, hh, hs⟩ := P.exists_sim hn hnl hκ hlκ hU hχ hχ0 hf
  obtain rfl : α' = ur (P.j Z) (P.j χ) (P.j U) h := P.cY.inj (hα'.trans (Sim.ur_eq P hn hnl hκ hlκ hU hχ hχ0 hh hf hs).symm)
  rw [hv.jj_ur hv1 hrY hcY hh, hu.jj_ur hu1 hr hc hf]
  refine Sim.ur_eq P hn hnl hκ hlκ hU' hχ hχ0 (pull_mem hrY hh) (pull_mem hr hf) ?_
  obtain ⟨D, hD, h1⟩ := hs
  refine ⟨_, hc D hD, fun u hu => ?_⟩
  obtain ⟨huZ, huD⟩ := (mem_sep).1 hu
  have h2 : rst (P.j u) (P.j k) = P.j (rst u k) := (UT.map_eq (f := fun _ c => rst (c 0) (c 1)) (by prove_up) P.j ![u, k]).symm
  rw [app_lam (P.mem_j_iff_mem.2 huZ), app_lam huZ, h2]
  exact h1 _ huD

/-! ### The ordinal system of a homogeneity system -/

/-- The inclusion does not move the finite sequences of natural numbers. -/
theorem cY_j_FinSeq {s : P.X} (hs : s ∈ FinSeq (omega : P.X)) : P.cY (P.j s) = P.cX s := by
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  have h1 : IsFunc (P.cX s) (P.cX k) omega := by rw [← P.cX.map_omega, P.cX.isFunc_iff]; exact hs
  have h2 : IsFunc (P.cY (P.j s)) (P.cX k) omega := by
    rw [← P.cY_j_nat hk, ← P.cY.map_omega, P.cY.isFunc_iff]
    exact (UP.map_iff (P := fun _ c => IsFunc (c 0) (c 1) omega) (by prove_up) P.j ![s, k]).2 hs
  refine h2.ext h1 fun m hm => ?_
  obtain ⟨m, hm', rfl⟩ := P.cX.mem_map.1 hm
  have h3 := mem_omega_subset hk m hm'
  rw [← P.cX.map_app, ← P.cY_j_nat h3, ← P.cY_j_nat (hs.app_mem hm'), ← P.cY.map_app]
  exact congrArg _ (UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) P.j ![s, m]).symm

section System

variable {Y T μ : P.X} (h : IsHomSys κ Z omega Y T μ) (hn : n ∈ (omega : P.X)) (hnl : app δ (n : A) = l) (hκ : IsLim κ) (hlκ : P.lX ∈ κ)
  (hZ : ∀ u k, u ∈ Z → k ∈ (omega : P.X) → rst u k ∈ Z) (hχ : SmallCard χ)

include h hn hnl hκ hlκ hZ hχ

/-- **The ordinal systems of `X` and of `Y`.** After the collapses, the ordinals of the homogeneity system in `Y` extend the ones in `X`, and the maps agree on the smaller ordinals. -/
theorem olF_subset : (∀ s, s ∈ FinSeq (omega : V) → app (P.cX (olF Z χ μ)) s ⊆ app (P.cY (P.j (olF Z χ μ))) s) ∧
    ∀ m s α, m ∈ (omega : V) → IsFunc s (succ m) omega → α ∈ app (P.cX (olF Z χ μ)) (rst s m) → app (app (P.cY (P.j (ojF Z χ μ))) s) α = app (app (P.cX (ojF Z χ μ)) s) α := by
  have hχ0 : ∅ ∈ χ := hχ.isOrd.trans empty_mem_omega hχ.2.1
  have hω := P.omega_mem_of_lX_mem hκ hlκ
  have happ : ∀ a b : P.X, P.j (app a b) = app (P.j a) (P.j b) := fun a b => UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) P.j ![a, b]
  have hfin : ∀ s : V, s ∈ FinSeq (omega : V) → ∃ s' : P.X, s' ∈ FinSeq (omega : P.X) ∧ s = P.cX s' ∧ s = P.cY (P.j s') := fun s hs => by
    rw [← P.cX.map_omega, ← P.cX.map_FinSeq] at hs
    obtain ⟨s', hs', rfl⟩ := P.cX.mem_map.1 hs
    exact ⟨s', hs', rfl, (P.cY_j_FinSeq hs').symm⟩
  refine ⟨fun s hs => ?_, fun m s α hm hs hα => ?_⟩
  · obtain ⟨s', hs', rfl, h1⟩ := hfin s hs
    conv_rhs => rw [h1]
    rw [← P.cX.map_app, ← P.cY.map_app, ← happ, app_olF hs']
    exact P.cX_jO_subset hn hnl hκ hlκ (h.cm s' hs') hχ.isOrd hχ0
  · obtain ⟨s', hs', rfl, h1⟩ := hfin s (mem_FinSeq.2 ⟨_, succ_mem_omega hm, hs⟩)
    obtain ⟨m, hm', rfl⟩ := P.exists_nat hm
    rw [← P.cX.map_succ, ← P.cX.map_omega, P.cX.isFunc_iff] at hs
    have h2 := rst_mem_FinSeq_of_mem_omega hs' hm'
    rw [← P.cX.map_rst, ← P.cX.map_app, app_olF h2] at hα
    obtain ⟨α, hα', rfl⟩ := P.cX.mem_map.1 hα
    obtain ⟨α', hα1, hα2⟩ := P.cY.mem_map.1 (P.cX_jO_subset hn hnl hκ hlκ (h.cm _ h2) hχ.isOrd hχ0 _ hα)
    rw [P.j_jO] at hα1
    have hsY : IsFunc (P.j s') (succ (P.j m)) omega := (UP.map_iff (P := fun _ c => IsFunc (c 0) (succ (c 1)) omega) (by prove_up) P.j ![s', m]).2 hs
    have hmY : P.j m ∈ (omega : P.Y) := (UP.map_iff (P := fun _ c => c 0 ∈ omega) (by prove_up) P.j ![m]).2 hm'
    have h3 : P.j (app μ (rst s' m)) = app (P.j μ) (rst (P.j s') (P.j m)) := UT.map_eq (f := fun _ c => app (c 0) (rst (c 1) (c 2))) (by prove_up) P.j ![μ, s', m]
    have h4 : P.j (ojF Z χ μ) = ojF (P.j Z) (P.j χ) (P.j μ) := UT.map_eq (f := fun _ c => ojF (c 0) (c 1) (c 2)) (by prove_up) P.j ![Z, χ, μ]
    rw [show app (app (P.cX (ojF Z χ μ)) (P.cX s')) (P.cX α) = P.cX (app (app (ojF Z χ μ) s') α) by rw [P.cX.map_app, P.cX.map_app], app_ojF hm' hs hα', h1, hα2,
      ← P.cY.map_app, ← P.cY.map_app, h4, app_ojF hmY hsY (by rw [← h3]; exact hα1), ← h3, ← happ]
    exact P.cY_jj_eq hn hnl hκ hlκ (h.cm _ h2) hχ.isOrd hχ0 (h.cm _ hs') (fun u hu => hZ u m hu hm') (h.coh s' hs' m (hs.dom_eq ▸ mem_succ.2 (.inr rfl))) hα' hα2.symm

variable [Countable A] (hZχ : SizeLt Z χ) (hκχ : SizeLt (Vs κ) χ)

include hZχ hκχ

omit hn hnl in
/-- A real of `Y` with a tail of the ordinals of the homogeneity system in `Y` has a tail of the ordinals of the system in `X`. -/
theorem hasOTail_of_Y {x : P.Y} (hx : x ∈ Rl P.Y) (hxt : HasOTail (P.cY (P.j (olF Z χ μ))) (P.cY (P.j (ojF Z χ μ))) (P.cY x)) :
    HasOTail (P.cX (olF Z χ μ)) (P.cX (ojF Z χ μ)) (P.cY x) := by
  have hω := P.omega_mem_of_lX_mem hκ hlκ
  obtain ⟨T₀, α, h1, h2⟩ := h.isCompl_oTree hκ hω hZ hχ hZχ hκχ
  have hB : Rl P.X \ proj T Y = sep (Rl P.X) (HasOTail (olF Z χ μ) (ojF Z χ μ)) := SetModel.ext fun y => by
    rw [mem_sdiff, mem_sep]
    exact and_congr_right fun hy => (h.hasOTail_iff hκ hω hZ hχ hZχ hκχ (mem_Rl.1 hy)).symm
  have h3 : P.j (Rl P.X \ proj T Y) = sep (Rl P.Y) (HasOTail (P.j (olF Z χ μ)) (P.j (ojF Z χ μ))) := by
    rw [hB]; exact UT.map_eq (f := fun A c => sep (Rl A) (HasOTail (c 0) (c 1))) (by prove_up) P.j ![olF Z χ μ, ojF Z χ μ]
  have h4 : x ∈ P.j (Rl P.X \ proj T Y) := by
    rw [h3, mem_sep]; exact ⟨hx, (P.cY.hasOTail_iff (mem_Rl.1 hx)).1 hxt⟩
  have h5 := (P.mem_j_iff (S₀ := oTree (olF Z χ μ) (ojF Z χ μ)) (S₁ := T₀) (α := α) (fun m hm => h2 _ ?_) hx).1 h4
  · rw [(P.cX.isTreeOn (isTreeOn_oTree _ _)).proj_eq (P.cX.subset_iff.2 h1)] at h5
    exact (P.cX.mem_proj_oTree.1 h5).2
  · have h6 := P.isLim_lX
    refine isTrans_mem_Vs hκ (fun a ha => (mem_condQ.1 ha).1) (isTrans_mem_Vs hκ (Vs_mono (P.limX hm).1 h6.1 fun ξ hξ => ?_) (Vs_mem_Vs hκ hlκ))
    rw [← Sub.coe_mem, P.coe_app_δX] at hξ
    exact Sub.coe_mem.1 ((P.sup _).2 ⟨m, P.mem_omega_X.1 hm, hξ⟩)

/-- **The comparison of the ranks in `X` and in `Y`.** For the reals of the collapse of `Y`, the statement `RankLe` has the same truth value for the ordinal system of `X` and for the one of `Y`. -/
theorem rankLe_iff {v : P.Y} (hv : v ∈ Rl P.Y) :
    RankLe (P.cY (P.j (olF Z χ μ))) (P.cY (P.j (ojF Z χ μ))) (P.cY v) ↔ RankLe (P.cX (olF Z χ μ)) (P.cX (ojF Z χ μ)) (P.cY v) := by
  have hω := P.omega_mem_of_lX_mem hκ hlκ
  have h1 := h.isOrdSys hκ hω hZ hχ.isOrd
  have h2 : IsOrdSys (P.j (olF Z χ μ)) (P.j (ojF Z χ μ)) := (UP.map_iff (P := fun _ c => IsOrdSys (c 0) (c 1)) (by prove_up) P.j ![olF Z χ μ, ojF Z χ μ]).2 h1
  obtain ⟨h3, h4⟩ := P.olF_subset h hn hnl hκ hlκ hZ hχ
  refine (P.cX.isOrdSys_iff.2 h1).rankLe_iff_of_le (P.cY.isOrdSys_iff.2 h2) h3 h4 fun x hx hxt => ?_
  rcases hx with rfl | rfl
  · rw [← P.cY.map_odd, ← P.cY.map_evn] at hxt ⊢
    exact P.hasOTail_of_Y h hκ hlκ hZ hχ hZχ hκχ (evn_mem (odd_mem hv)) hxt
  · rw [← P.cY.map_odd, ← P.cY.map_odd] at hxt ⊢
    exact P.hasOTail_of_Y h hκ hlκ hZ hχ hZχ hκχ (odd_mem (odd_mem hv)) hxt

end System

end ZFC

end HullPair

end SetModel
