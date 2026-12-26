module

public import UltimateL.Basic.HODWoodin.ConeWoodin
public import UltimateL.Basic.HODWoodin.GenericPreservation
public import UltimateL.Basic.Forcing.Quotient

/-!
# A model with infinitely many Woodin cardinals below the first uncountable ordinal

`V` is a model of ZF and AD, `Y` is a relation on an ordinal, and `l` is the first uncountable ordinal of `V`. A `WoodinModel h Y l` is an inner model `N = classSub (InL X)` of ZFC in an extension
`G.Ext` of `V` by the Prikry forcing for the `Y`-degrees, with the following properties.

* `Y` belongs to `N` (`Y_mem`).
* `N` has a sequence `d` of length `ω` that is increasing and cofinal in `l`, and its entries are Woodin cardinals of `N` (`d_mem`, `woodin`, `mono`, `cofinal`). So `l` has cofinality `ω` in `N`.
* The levels of the cumulative hierarchy of `N` below `l` are countable sets of `V` (`level`).
* Each real of `V` is computed from a filter in `V` that is generic over `N`, for a forcing notion of `N` on an ordinal below `l` (`generic`).

`AD.exists_woodinModel`: if `V` is countable, there is such a model for each `Y`. It is constructed from `Y` and the sequence of the codes of the initial segments `RP Y p`, where `p` runs over the initial
segments of the generic sequence of degrees (`IsSeg`). The generic filter contains the condition with the empty stem and the function of `StQ`. So the following holds for each initial segment `p`.

* The set `RP Y p` is the level of `N` of the height `etP Y p` (`StG.mem_RP_iff`): `N` has no new subset of the domain of `bP Y p` by `mem_kP_of_inL`, and `bP Y p` maps this ordinal onto `RP Y p`.
* The ordinal `Θ_d`, for the last entry `d` of `p`, is a Woodin cardinal of `K_p` by `AD.cone_woodin`, hence of `N` (`StG.isWoodinB`). The sequence of these ordinals belongs to `N`
  (`exists_seq_dlP`), since the ordinal is the first value of the collapse of the code.
* A dense set in `N` of the forcing notion of the sets of reals of `H_d` that are ordinal definable from `Y` and `p` belongs to `K_p`. So it meets the filter of each real of `H_d` (`StG.generic`).

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Sections 6 and 7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-- A model `classSub (InL X)` of ZFC in an extension of `V` by the Prikry forcing for the `Y`-degrees, with Woodin cardinals that are cofinal in the ordinal `l` of `V`. -/
structure WoodinModel {V : Type u} [L.Structure V] [IsZF V] (h : AD V) (Y l : V) where
  /-- The forcing notion. -/
  ℙ : ForcingNotion V
  prikry : ℙ = prikP h Y
  /-- The generic filter. -/
  G : Generic ℙ
  /-- The set from which the model is constructed. -/
  X : G.Ext
  /-- The sequence of the Woodin cardinals. -/
  d : G.Ext
  zfc : IsZFC (classSub (InL X))
  Y_mem : InL X (G.chkEmb Y)
  d_mem : InL X d
  woodin : ∀ n, n ∈ (omega : V) → ∃ η, η ∈ l ∧ app d (G.chkEmb n) = G.chkEmb η ∧
    ∃ h : InL X (G.chkEmb η), IsWoodinB (⟨G.chkEmb η, h⟩ : classSub (InL X))
  mono : ∀ n, n ∈ (omega : G.Ext) → app d n ∈ app d (succ n)
  cofinal : ∀ β, β ∈ l → ∃ n, n ∈ (omega : G.Ext) ∧ G.chkEmb β ∈ app d n
  level : ∀ ξ, ξ ∈ l → ∃ η, η ∈ l ∧ ξ ∈ η ∧ ∃ R : V, R ≼ᶜ omega ∧ ∀ u : G.Ext, u ∈ G.chkEmb R ↔ InL X u ∧ rk u ∈ G.chkEmb η
  generic : ∀ z, z ∈ Rl V → ∃ ν ro en h : V, ν ∈ l ∧ IsPoset ν ro ∧ InL X (G.chkEmb ro) ∧ InL X (G.chkEmb en) ∧ h ⊆ ν ∧
    GenIn (G.chkEmb ν) (G.chkEmb ro) (sep (power (G.chkEmb ν)) (InL X)) (G.chkEmb h) ∧
    ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) → (app z n = m ↔ ∃ ξ, ξ ∈ h ∧ opair (opair n m) ξ ∈ en)

/-! ### The initial segments of the generic sequence -/

section Seg

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Y l p q d i s : V} {h : AD V}

/-- `p` is the initial segment with the length `i + 1` of the generic sequence. -/
structure IsSeg (G : Generic (prikP h Y)) (i p : V) : Prop where
  om : i ∈ (omega : V)
  mem : p ∈ FinSeq (𝔻 Y)
  dom_eq : dom p = succ i
  rst_eq : rst (prkSeq G.gen) (G.chkEmb (succ i)) = G.chkEmb p
  app_eq : app (prkSeq G.gen) (G.chkEmb i) = G.chkEmb (lstE p)
  lst_mem : lstE p ∈ 𝔻 Y

theorem exists_isSeg (G : Generic (prikP h Y)) (hi : i ∈ (omega : V)) : ∃ p, IsSeg G i p := by
  obtain ⟨q, d, hq, h1, hd, -, h2, h3⟩ := DegPrikry.exists_segment G hi
  exact ⟨snoc q d, hi, snoc_mem_FinSeq hq hd, by rw [dom_snoc hq hd, h1], h3, by rw [lstE_snoc hq hd, h2], by rwa [lstE_snoc hq hd]⟩

/-- Two consecutive initial segments. -/
theorem IsSeg.exists_succ {G : Generic (prikP h Y)} (hp : IsSeg G i p) : ∃ d, d ∈ 𝔻 Y ∧ app (prkSeq G.gen) (G.chkEmb (succ i)) = G.chkEmb d ∧ IsSeg G (succ i) (snoc p d) := by
  have hi := succ_mem_omega hp.om
  obtain ⟨q, d, hq, h1, hd, h2, h3, h4⟩ := DegPrikry.exists_segment G hi
  obtain rfl : p = q := G.chkEmb.inj (hp.rst_eq.symm.trans h2)
  exact ⟨d, hd, h3, hi, snoc_mem_FinSeq hq hd, by rw [dom_snoc hq hd, h1], h4, by rw [lstE_snoc hq hd, h3], by rwa [lstE_snoc hq hd]⟩

/-- An initial segment is the previous one with one more entry. -/
theorem IsSeg.exists_pred {G : Generic (prikP h Y)} (hp : IsSeg G i p) : ∃ q d, q ∈ FinSeq (𝔻 Y) ∧ d ∈ 𝔻 Y ∧ p = snoc q d ∧
    rst (prkSeq G.gen) (G.chkEmb i) = G.chkEmb q ∧ app (prkSeq G.gen) (G.chkEmb i) = G.chkEmb d := by
  obtain ⟨q, d, hq, h1, hd, h2, h3, h4⟩ := DegPrikry.exists_segment G hp.om
  exact ⟨q, d, hq, hd, G.chkEmb.inj (hp.rst_eq.symm.trans h4), h2, h3⟩

/-! ### The condition -/

/-- The property of the condition from which the model is constructed: `Θ_d` is a Woodin cardinal of `K_p` for `p = s ⌢ d`, it is above the height of the initial segment for `s`, and `d` is in the
values at `s` of the functions `phP` for the initial segments of `s`. -/
def StQ (Y l s d : V) : Prop := relP (HD (opair Y (snoc s d))) (fun _ (c : Fin 1 → _) => IsWoodinB (c 0)) ![ThD Y d] ∧ (s ≠ ∅ → etP Y s ∈ ThD Y d) ∧
  ∀ i, i ∈ dom s → d ∈ app (phP Y l (rst s (succ i))) s

@[defn] protected theorem DP.stQ {f g k m : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) (hm : DT m) : DP fun c => StQ (f c) (g c) (k c) (m c) := by
  unfold StQ
  exact .and (.relP_HD UP.isWoodinB (by prove_def) (by prove_def)) (by prove_def)

theorem isFunc_stQ (h : AD V) (hl : IsOmega1 l) : IsFunc (cnF Y (StQ Y l)) (FinSeq (𝔻 Y)) (μD Y) := by
  have hD := isDegree_DY Y
  refine isFunc_cnF (by prove_def) fun s hs => ?_
  obtain ⟨h1, -⟩ := mem_FinSeq_dom hs
  have h2 : Cn (DY Y) fun x => s ≠ ∅ → etP Y s ∈ ThD Y (dgr Y x) :=
    (cn_mem_ThD (h.etP_spec hl Y s).1.1.1 ((hl.2 _).1 (h.etP_spec hl Y s).2).2 Y).mono fun _ _ h3 _ => h3
  have h3 : Cn (DY Y) fun x => ∀ i, i ∈ dom s → dgr Y x ∈ app (phP Y l (rst s (succ i))) s :=
    .ball h hD (P := fun i x => dgr Y x ∈ app (phP Y l (rst s (succ i))) s) (leC_of_subset (isOrd_omega.1 _ h1)) fun i _ =>
      (mem_μD.1 ((isFunc_phP h hl Y _).app_mem hs)).2
  exact ((h.cone_woodin s hs).and hD (h2.and hD h3)).mono fun x _ h4 => h4

variable {G : Generic (prikP h Y)} (hG : opair ∅ (cnF Y (StQ Y l)) ∈ G) (hl : IsOmega1 l)

include hG in
/-- The property holds for each entry of the generic sequence. -/
theorem stQ_of_mem (hq : rst (prkSeq G.gen) (G.chkEmb i) = G.chkEmb q) (hi : i ∈ (omega : V)) (hd : app (prkSeq G.gen) (G.chkEmb i) = G.chkEmb d) : StQ Y l q d :=
  DegPrikry.of_empty (by prove_def) hG hi hq hd

include hG in
/-- The Woodin cardinals. -/
theorem IsSeg.woodin (hp : IsSeg G i p) : relP (HD (opair Y p)) (fun _ (c : Fin 1 → _) => IsWoodinB (c 0)) ![dlP Y p] := by
  obtain ⟨q, d, hq, hd, rfl, h1, h2⟩ := hp.exists_pred
  rw [dlP, lstE_snoc hq hd]
  exact (stQ_of_mem hG h1 hp.om h2).1

include hG in
/-- The next Woodin cardinal is above the height of an initial segment. -/
theorem IsSeg.etP_mem (hp : IsSeg G i p) (hd : d ∈ 𝔻 Y) (hp' : IsSeg G (succ i) (snoc p d)) : etP Y p ∈ dlP Y (snoc p d) := by
  have h1 := hp'.app_eq
  rw [lstE_snoc hp.mem hd] at h1
  rw [dlP, lstE_snoc hp.mem hd]
  refine (stQ_of_mem hG hp.rst_eq hp'.om h1).2.1 fun h2 => ?_
  have h3 := hp.dom_eq
  rw [h2, dom_empty] at h3
  exact succ_ne_empty _ h3.symm

include hG hl in
/-- The conditions of the preservation theorem are in the generic filter. -/
theorem IsSeg.cond (hp : IsSeg G i p) : opair p (phP Y l p) ∈ G := by
  refine DegPrikry.mem_of_empty hG (succ_mem_omega hp.om) hp.rst_eq (isFunc_phP h hl Y p) (fun s hs hps d hd => ?_) fun s hs => app_phP_of_not hs
  have h1 := ((mem_app_cnF (by prove_def) hs).1 hd).2.2.2 i ((mem_FinSeq_dom hs).2.dom_eq ▸ ?_)
  · rwa [← hp.dom_eq, rst_dom_of_subset hp.mem hs hps] at h1
  · have h2 : i ∈ dom p := hp.dom_eq ▸ mem_succ.2 (.inr rfl)
    exact let ⟨y, hy⟩ := mem_dom.1 h2; mem_dom.2 ⟨y, hps _ hy⟩

end Seg

/-! ### The levels of the inner model -/

section Level

variable {V : Type u} [L.Structure V] [IsZF V] {Y l p i ν : V} {h : AD V} {G : Generic (prikP h Y)}

/-- The hypotheses on `G`, `Y` and `l`. -/
structure StG (G : Generic (prikP h Y)) (l : V) : Prop where
  mem : opair ∅ (cnF Y (StQ Y l)) ∈ G
  om1 : IsOmega1 l
  rel : ∃ ν : V, IsOrd ν ∧ Y ⊆ prod ν ν

variable (hG : StG G l) (hp : IsSeg G i p)

include hG hp

/-- **The levels of the inner model below the height of an initial segment**: a set of the inner model with the rank below `etP Y p` belongs to `RP Y p`. -/
theorem StG.mem_RP {u : G.Ext} (hu : InL (XG Y l G) u) (hr : rk u ∈ G.chkEmb (etP Y p)) : u ∈ G.chkEmb (RP Y p) := by
  obtain ⟨ν, hν, hY⟩ := hG.rel
  have hη := (h.etP_spec hG.om1 Y p).1.1.1
  obtain ⟨h1, -, -, hb, -⟩ := h.thP_spec hG.om1 Y p
  have hbK := (h.isBP hG.om1 Y p).1
  revert hu hr
  refine mem_induction (P := fun u => InL (XG Y l G) u → rk u ∈ G.chkEmb (etP Y p) → u ∈ G.chkEmb (RP Y p)) (by prove_def) (fun u ih hu hr => ?_) u
  have h2 : u ⊆ G.chkEmb (RP Y p) := fun x hx => ih x hx (hu.mem hx) ((G.chkEmb.isOrd_iff.2 hη).trans (rk_mem hx) hr)
  -- the set of the codes of the elements of `u`
  let e := InL.emb (XG Y l G)
  let b' : classSub (InL (XG Y l G)) := ⟨_, inL_bP hG.om1 hp.om hp.mem hp.rst_eq⟩
  let θ' : classSub (InL (XG Y l G)) := ⟨G.chkEmb (thP Y p), InL.ord _ (G.chkEmb.isOrd_iff.2 h1)⟩
  let u' : classSub (InL (XG Y l G)) := ⟨u, hu⟩
  let c' : classSub (InL (XG Y l G)) := sep θ' fun α => app b' α ∈ u'
  have h3 : ∀ {α}, α ∈ (c' : G.Ext) ↔ α ∈ G.chkEmb (thP Y p) ∧ app (G.chkEmb (bP Y p)) α ∈ u := fun {α} => by
    constructor
    · intro hα
      obtain ⟨α, hα, rfl⟩ := e.mem_map.1 (show α ∈ e c' from hα)
      obtain ⟨h4, h5⟩ := (mem_sep (P := fun α => app b' α ∈ u')).1 hα
      refine ⟨e.mem_iff.2 h4, ?_⟩
      have h6 := e.mem_iff.2 h5
      rwa [e.map_app] at h6
    · rintro ⟨h4, h5⟩
      obtain ⟨α, hα, rfl⟩ := e.mem_map.1 (show α ∈ e θ' from h4)
      refine e.mem_iff.2 ((mem_sep (P := fun α => app b' α ∈ u')).2 ⟨hα, e.mem_iff.1 ?_⟩)
      rw [e.map_app]; exact h5
  have h4 := mem_kP_of_inL h hG.om1 hν hY hp.mem (hp.cond hG.mem hG.om1) c'.2 fun α hα => (h3.1 hα).1
  obtain ⟨c, hc, h5⟩ := G.chkEmb.mem_map.1 h4
  obtain ⟨hc1, hc2⟩ := (mem_sep).1 hc
  -- `u` is the image of this set
  have h6 : u = G.chkEmb (repl c (app (bP Y p))) := SetModel.ext fun x => by
    rw [G.chkEmb.mem_map]
    constructor
    · intro hx
      obtain ⟨x, hx', rfl⟩ := G.chkEmb.mem_map.1 (h2 x hx)
      obtain ⟨α, hα, rfl⟩ := hb.2 x hx'
      refine ⟨_, (mem_repl).2 ⟨α, G.chkEmb.mem_iff.1 ?_, rfl⟩, rfl⟩
      rw [← h5]; exact h3.2 ⟨G.chkEmb.mem_iff.2 hα, by rwa [← G.chkEmb.map_app]⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨α, hα, rfl⟩ := (mem_repl).1 hx
      rw [G.chkEmb.map_app]
      exact (h3.1 (h5 ▸ G.chkEmb.mem_iff.2 hα)).2
  rw [h6] at hr ⊢
  rw [← G.chkEmb.map_rk, G.chkEmb.mem_iff] at hr
  refine G.chkEmb.mem_iff.2 ((SetModel.mem_RP hη).2 ⟨hr, ?_⟩)
  let e₁ := HM.emb (opair Y p)
  have h7 : e₁ (repl (⟨c, hc2⟩ : HM (opair Y p)) (app ⟨bP Y p, hbK⟩)) = repl c (app (bP Y p)) := e₁.map_repl fun α _ => e₁.map_app _ _
  exact h7 ▸ (repl (⟨c, hc2⟩ : HM (opair Y p)) (app ⟨bP Y p, hbK⟩)).2

theorem StG.mem_RP_iff {u : G.Ext} : u ∈ G.chkEmb (RP Y p) ↔ InL (XG Y l G) u ∧ rk u ∈ G.chkEmb (etP Y p) := by
  refine ⟨fun hu => ?_, fun hu => hG.mem_RP hp hu.1 hu.2⟩
  obtain ⟨u, hu', rfl⟩ := G.chkEmb.mem_map.1 hu
  refine ⟨(inL_RP hG.om1 hp.om hp.mem hp.rst_eq).mem hu, ?_⟩
  rw [← G.chkEmb.map_rk]
  exact G.chkEmb.mem_iff.2 ((SetModel.mem_RP (h.etP_spec hG.om1 Y p).1.1.1).1 hu').1

/-- **The Woodin cardinals of the inner model.** The ordinal `dlP Y p` is a Woodin cardinal of `K_p`, and the inner model and `K_p` have the same subsets of the elements of `RP Y p`. They are
compared by the model that is constructed from `RP Y p` in `V`. -/
theorem StG.isWoodinB : IsWoodinB (⟨G.chkEmb (dlP Y p), InL.ord _ (G.chkEmb.isOrd_iff.2 (hG.om1.1.mem (h.dlP_mem hG.om1 Y p)))⟩ : classSub (InL (XG Y l G))) := by
  obtain ⟨⟨hη, -, hδ, -⟩, hηl⟩ := h.etP_spec hG.om1 Y p
  have hR := (isTrans_RP (Y := Y) (p := p) hη.1)
  have hRK : HD (opair Y p) (RP Y p) := by
    have h1 : IsOD (opair Y p) (RP Y p) := IsOD.of_UT (f := fun _ (c : Fin 2 → _) => RP (c 0) (c 1)) (by prove_up) (c := ![Y, p]) fun i => by
      fin_cases i; exacts [.of_opair_left (.self Y), .of_opair_right (.self p)]
    exact .of_subset h1 fun x hx => ((SetModel.mem_RP hη.1).1 hx).2
  have h1 : ∀ x, InL (RP Y p) x → HD (opair Y p) x := fun x hx => by
    obtain ⟨y, rfl⟩ := InL.exists_of_emb (HM.emb (opair Y p)) (fun _ hα => HM.exists_ord _ hα) ⟨⟨_, hRK⟩, rfl⟩ hx
    exact y.2
  let e₁ : EndEmb (classSub (InL (RP Y p))) (HM (opair Y p)) := clsEmb h1 fun _ _ hx hy => hx.mem hy
  have h2 : ∀ x : classSub (InL (RP Y p)), InL (XG Y l G) (G.chkEmb x) := fun x =>
    (inL_RP hG.om1 hp.om hp.mem hp.rst_eq).trans ((G.chkEmb.inL_iff fun _ hα => G.exists_eq_chk_of_isOrd hα).2 x.2)
  let e₂ : EndEmb (classSub (InL (RP Y p))) (classSub (InL (XG Y l G))) :=
    { toFun := fun x => ⟨G.chkEmb x, h2 x⟩
      mem_iff' := fun x y => by
        have h3 : (⟨G.chkEmb x, h2 x⟩ : classSub (InL (XG Y l G))) ∈ (⟨G.chkEmb y, h2 y⟩ : classSub (InL (XG Y l G))) ↔ G.chkEmb x ∈ G.chkEmb y := SetModel.coe_mem_coe.symm
        rw [h3, G.chkEmb.mem_iff, SetModel.coe_mem_coe]
      inj := fun x y h3 => Subtype.ext (G.chkEmb.inj (congrArg (fun z : classSub (InL (XG Y l G)) => (z : G.Ext)) h3))
      exists_eq' := fun x u hu => by
        obtain ⟨y, hy, h3⟩ := G.chkEmb.mem_map.1 (SetModel.coe_mem_coe.2 hu)
        exact ⟨⟨y, x.2.mem hy⟩, Subtype.ext h3⟩ }
  have hηM : IsLim (⟨etP Y p, InL.ord _ hη.1⟩ : classSub (InL (RP Y p))) := (InL.emb _).isLim_iff.1 hη
  have hδM : (⟨dlP Y p, InL.ord _ (hη.1.mem hδ)⟩ : classSub (InL (RP Y p))) ∈ (⟨etP Y p, InL.ord _ hη.1⟩ : classSub (InL (RP Y p))) := SetModel.coe_mem_coe.1 hδ
  have h3 : ∀ {w : classSub (InL (RP Y p))}, w ∈ Vs (⟨etP Y p, InL.ord _ hη.1⟩ : classSub (InL (RP Y p))) → rk (w : V) ∈ etP Y p := fun {w} hw =>
    (mem_Vs hη.1).1 (((InL.emb (RP Y p)).mem_Vs_iff hηM.1).2 hw)
  have he₁ : e₁.FullOn (Vs ⟨etP Y p, InL.ord _ hη.1⟩) := fun w hw u hu => by
    have h4 : (u : V) ⊆ w := fun x hx => SetModel.coe_mem_coe.2 (hu ⟨x, u.2.mem hx⟩ (SetModel.coe_mem_coe.1 hx))
    have h5 : (u : V) ∈ RP Y p := (SetModel.mem_RP hη.1).2 ⟨(isOrd_rk _).mem_of_subset_of_mem hη.1 (rk_mono h4) (h3 hw), u.2⟩
    exact ⟨⟨u, (inL_self _).mem h5⟩, rfl⟩
  have he₂ : e₂.FullOn (Vs ⟨etP Y p, InL.ord _ hη.1⟩) := fun w hw u hu => by
    have h4 : (u : G.Ext) ⊆ G.chkEmb w := fun x hx => SetModel.coe_mem_coe.2 (hu ⟨x, u.2.mem hx⟩ (SetModel.coe_mem_coe.1 hx))
    have h5 : rk (u : G.Ext) ∈ G.chkEmb (etP Y p) := (isOrd_rk _).mem_of_subset_of_mem (G.chkEmb.isOrd_iff.2 hη.1) (rk_mono h4) (by
      rw [← G.chkEmb.map_rk]; exact G.chkEmb.mem_iff.2 (h3 hw))
    obtain ⟨u', hu', h6⟩ := G.chkEmb.mem_map.1 (hG.mem_RP hp u.2 h5)
    exact ⟨⟨u', (inL_self _).mem hu'⟩, Subtype.ext h6⟩
  obtain ⟨h4, h5⟩ := hp.woodin hG.mem
  exact (he₂.isWoodinB_iff hηM hδM).2 ((he₁.isWoodinB_iff hηM hδM).1 h5)

omit hG hp in
/-- **The sequence of the Woodin cardinals belongs to the inner model.** The ordinal `dlP Y p` is the value at `∅` of the collapse of the code of the initial segment. -/
theorem exists_seq_dlP (hl : IsOmega1 l) (G : Generic (prikP h Y)) :
    ∃ d : G.Ext, InL (XG Y l G) d ∧ ∀ i p, IsSeg G i p → app d (G.chkEmb i) = G.chkEmb (dlP Y p) := by
  let e := InL.emb (XG Y l G)
  let H : classSub (InL (XG Y l G)) := ⟨_, inL_right (G.chkEmb Y) (hgT (prkSeq G.gen) (G.chkEmb (rlF Y)) (G.chkEmb l))⟩
  have key : ∀ i p, IsSeg G i p → ∀ hi : InL (XG Y l G) (G.chkEmb i), ∃ c, IsClp (scT H ⟨_, hi⟩) c ∧ e c = G.chkEmb (bP Y p) := fun i p hp hi => by
    have h1 : e (scT H ⟨_, hi⟩) = G.chkEmb (rlP Y p) := by
      rw [e.map_scT]
      exact SetModel.ext fun z => mem_scT.trans (mem_hgT hl hp.om hp.mem hp.rst_eq)
    exact e.exists_isClp (h1 ▸ G.chkEmb.isClp (h.isClp_bP hl Y p))
  obtain ⟨d, -, h2⟩ := exists_fn_of_unique (R := fun i y => ∃ c, IsClp (scT H i) c ∧ y = app c ∅) omega (fun j hj => by
    obtain ⟨i, hi, h3⟩ := G.chkEmb.mem_map.1 (show (j : G.Ext) ∈ G.chkEmb omega by rw [G.chkEmb.map_omega, ← e.map_omega]; exact e.mem_iff.2 hj)
    obtain ⟨p, hp⟩ := exists_isSeg G hi
    obtain ⟨c, hc, -⟩ := key i p hp (h3 ▸ j.2)
    exact ⟨_, c, (Subtype.ext h3 : j = ⟨G.chkEmb i, h3 ▸ j.2⟩) ▸ hc, rfl⟩) fun i _ y z ⟨c, hc, h3⟩ ⟨c', hc', h4⟩ => by rw [h3, h4, hc.unique hc']
  refine ⟨d, d.2, fun i p hp => ?_⟩
  have hi : InL (XG Y l G) (G.chkEmb i) := InL.ord _ (G.chkEmb.isOrd_iff.2 (isOrd_of_mem_omega hp.om))
  obtain ⟨c, hc, h3⟩ := key i p hp hi
  obtain ⟨c', hc', h4⟩ := h2 ⟨_, hi⟩ (e.mem_iff.1 (by rw [e.map_omega]; exact G.chkEmb.mem_omega_iff.2 hp.om))
  obtain rfl := hc.unique hc'
  have h5 := e.map_app d ⟨_, hi⟩
  rw [h4, e.map_app, h3, e.map_empty, ← G.chkEmb.map_empty, ← G.chkEmb.map_app, (h.thP_spec hl Y p).2.2.2.2] at h5
  exact h5.symm

end Level

/-! ### The reals -/

section Reals

variable {V : Type u} [L.Structure V] [IsZF V] {Y l p i z : V} {h : AD V} {G : Generic (prikP h Y)}

/-- **Every real is generic over the inner model.** If `z` is a real of `H_d` for the last entry `d` of an initial segment `p`, then the filter of `z` on the forcing notion of the sets of reals of `H_d`
that are ordinal definable from `Y` and `p` is generic over the inner model. -/
theorem StG.generic (hG : StG G l) (hp : IsSeg G i p) (hz : z ∈ Rd Y (lstE p)) : ∃ ν ro en h : V, ν ∈ l ∧ IsPoset ν ro ∧ InL (XG Y l G) (G.chkEmb ro) ∧
    InL (XG Y l G) (G.chkEmb en) ∧ h ⊆ ν ∧ GenIn (G.chkEmb ν) (G.chkEmb ro) (sep (power (G.chkEmb ν)) (InL (XG Y l G))) (G.chkEmb h) ∧
    ∀ n m, n ∈ (omega : V) → m ∈ (omega : V) → (app z n = m ↔ ∃ ξ, ξ ∈ h ∧ opair (opair n m) ξ ∈ en) := by
  obtain ⟨⟨hη, hω, -, hν⟩, hηl⟩ := h.etP_spec hG.om1 Y p
  have hR : IsOD (opair Y p) (Rd Y (lstE p)) := by
    obtain ⟨q, d, hq, hd, rfl, -⟩ := hp.exists_pred
    rw [lstE_snoc hq hd]; exact isOD_Rd_snoc hq hd
  have h0 : Rd Y (lstE p) ≠ ∅ := Rd_ne_empty hp.lst_mem
  let P := opair Y p
  let R := Rd Y (lstE p)
  have hνV : voN P R ∈ Vs (etP Y p) := (mem_Vs hη.1).2 (by rw [rk_ord (isOrd_voN P R)]; exact hν)
  have hωV : (omega : V) ∈ Vs (etP Y p) := (mem_Vs hη.1).2 (by rwa [rk_ord isOrd_omega])
  have hN : ∀ {x : V}, x ∈ Vs (etP Y p) → HD P x → InL (XG Y l G) (G.chkEmb x) := fun hx h1 =>
    (inL_RP hG.om1 hp.om hp.mem hp.rst_eq).mem (G.chkEmb.mem_iff.2 ((SetModel.mem_RP hη.1).2 ⟨(mem_Vs hη.1).1 hx, h1⟩))
  have hs : ∀ {x y : V}, x ⊆ y → y ∈ Vs (etP Y p) → x ∈ Vs (etP Y p) := fun h1 h2 =>
    (mem_Vs hη.1).2 ((isOrd_rk _).mem_of_subset_of_mem hη.1 (rk_mono h1) ((mem_Vs hη.1).1 h2))
  refine ⟨voN P R, voR P R, voE P R, voG P R z, h.nuP_mem hG.om1 Y p, isPoset_vo hR h0, hN (hs (fun w hw => ((mem_sep).1 hw).1) (prod_mem_Vs hη hνV hνV)) (.voR hR),
    hN (hs (fun w hw => ((mem_sep).1 hw).1) (prod_mem_Vs hη (prod_mem_Vs hη hωV hωV) hνV)) (.voE hR), fun ξ hξ => (mem_voG.1 hξ).1, ⟨?_, ?_, ?_, ?_⟩,
    fun n m hn hm => mem_voG_iff hR hz hn hm⟩
  · intro x hx
    exact G.chkEmb.subset_iff.2 (fun ξ hξ => (mem_voG.1 hξ).1) x hx
  · intro x hx y h1
    obtain ⟨ξ, hξ, rfl⟩ := G.chkEmb.mem_map.1 hx
    obtain ⟨η, -, rfl⟩ := G.chkEmb.mem_map.1 h1.2.1
    exact G.chkEmb.mem_iff.2 (voG_up hξ (G.chkEmb.le_iff.1 h1))
  · intro x hx y hy
    obtain ⟨ξ, hξ, rfl⟩ := G.chkEmb.mem_map.1 hx
    obtain ⟨η, hη, rfl⟩ := G.chkEmb.mem_map.1 hy
    obtain ⟨ζ, h1, h2, h3⟩ := voG_dir hξ hη
    exact ⟨_, G.chkEmb.mem_iff.2 h1, G.chkEmb.le_iff.2 h2, G.chkEmb.le_iff.2 h3⟩
  · intro D hD hDd
    obtain ⟨h1, h2⟩ := (mem_sep).1 hD
    have h3 : D ∈ G.chkEmb (RP Y p) := hG.mem_RP hp h2 (by
      refine (isOrd_rk _).mem_of_subset_of_mem (G.chkEmb.isOrd_iff.2 hη.1) (rk_mono (mem_power.1 h1)) ?_
      rw [← G.chkEmb.map_rk]
      exact G.chkEmb.mem_iff.2 ((mem_Vs hη.1).1 hνV))
    obtain ⟨D, hD', rfl⟩ := G.chkEmb.mem_map.1 h3
    obtain ⟨ξ, h4, h5⟩ := voG_meets hR hz ((SetModel.mem_RP hη.1).1 hD').2.isOD fun ξ hξ => by
      obtain ⟨x, hx, h4⟩ := hDd _ (G.chkEmb.mem_iff.2 hξ)
      obtain ⟨x, hx', rfl⟩ := G.chkEmb.mem_map.1 hx
      exact ⟨x, hx', G.chkEmb.le_iff.1 h4⟩
    exact ⟨_, G.chkEmb.mem_iff.2 h4, G.chkEmb.mem_iff.2 h5⟩

end Reals

/-! ### The model -/

section Main

variable {V : Type u} [L.Structure V] [IsZF V] {Y l ν : V}

/-- **A model of ZFC with infinitely many Woodin cardinals below the first uncountable ordinal.** Let `V` be a countable model of ZF and AD, and let `Y` be a relation on an ordinal of `V`. Then an
extension of `V` by the Prikry forcing for the `Y`-degrees has an inner model as in `WoodinModel`. -/
theorem AD.exists_woodinModel [Countable V] (h : AD V) (hν : IsOrd ν) (hY : Y ⊆ prod ν ν) (hl : IsOmega1 l) : Nonempty (WoodinModel h Y l) := by
  obtain ⟨G, hG0⟩ := exists_generic (prikP h Y) (opair_mem_prkP.2 ⟨empty_mem_FinSeq _, isFunc_stQ h hl⟩)
  have hG : StG G l := ⟨hG0, hl, ν, hν, hY⟩
  obtain ⟨d, hd, h1⟩ := exists_seq_dlP hl G
  have hω : ∀ {n : G.Ext}, n ∈ (omega : G.Ext) → ∃ i p, IsSeg G i p ∧ n = G.chkEmb i := fun {n} hn => by
    obtain ⟨i, hi, rfl⟩ := G.chkEmb.mem_map.1 (show n ∈ G.chkEmb omega by rwa [G.chkEmb.map_omega])
    obtain ⟨p, hp⟩ := exists_isSeg G hi
    exact ⟨i, p, hp, rfl⟩
  have h0 : ∃ z, z ∈ Rl V := ⟨_, cstR_mem empty_mem_omega⟩
  have h2 : ∀ β z, β ∈ l → z ∈ Rl V → ∃ i p, IsSeg G i p ∧ β ∈ dlP Y p ∧ z ∈ Rd Y (lstE p) := fun β z hβ hz => by
    obtain ⟨k, hk, h3⟩ := DegPrikry.exists_ThD G (hl.1.mem hβ) ((hl.2 _).1 hβ).2 hz
    obtain ⟨p, hp⟩ := exists_isSeg G hk
    exact ⟨k, p, hp, h3 k _ hk (fun _ h => h) hp.app_eq⟩
  refine ⟨⟨prikP h Y, rfl, G, XG Y l G, d, isZFC_inL (isRelPair_XG hν hY hl.1 G), inL_XG_Y l G, hd, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n hn
    obtain ⟨p, hp⟩ := exists_isSeg G hn
    exact ⟨dlP Y p, h.dlP_mem hl Y p, h1 n p hp, _, hG.isWoodinB hp⟩
  · intro n hn
    obtain ⟨i, p, hp, rfl⟩ := hω hn
    obtain ⟨c, hc, -, hp'⟩ := hp.exists_succ
    rw [← G.chkEmb.map_succ, h1 _ _ hp, h1 _ _ hp', G.chkEmb.mem_iff]
    exact (h.dlP_mem hl Y _ |> hl.1.mem).trans (h.etP_spec hl Y p).1.2.2.1 (hp.etP_mem hG0 hc hp')
  · intro β hβ
    obtain ⟨z, hz⟩ := h0
    obtain ⟨i, p, hp, h3, -⟩ := h2 β z hβ hz
    exact ⟨_, G.chkEmb.mem_omega_iff.2 hp.om, by rw [h1 _ _ hp]; exact G.chkEmb.mem_iff.2 h3⟩
  · intro ξ hξ
    obtain ⟨z, hz⟩ := h0
    obtain ⟨i, p, hp, h3, -⟩ := h2 ξ z hξ hz
    obtain ⟨⟨hη, -, hδ, -⟩, hηl⟩ := h.etP_spec hl Y p
    obtain ⟨hθ, -, hθl, hb, -⟩ := h.thP_spec hl Y p
    exact ⟨etP Y p, hηl, hη.1.trans h3 hδ, RP Y p, (leC_of_surj_ord hθ (F := app (bP Y p)) hb.2).trans ((hl.2 _).1 hθl).2, fun u => hG.mem_RP_iff hp⟩
  · intro z hz
    obtain ⟨i, p, hp, -, h3⟩ := h2 ∅ z ((hl.2 _).2 ⟨isOrd_empty, leC_of_subset fun _ h => (notMem_empty _ h).elim⟩) hz
    exact hG.generic hp h3

end Main

end SetModel
