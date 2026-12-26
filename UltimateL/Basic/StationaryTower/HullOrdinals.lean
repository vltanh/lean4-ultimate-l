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

end ZFC

end HullPair

end SetModel
