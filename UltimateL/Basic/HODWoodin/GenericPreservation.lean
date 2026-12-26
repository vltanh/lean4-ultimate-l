module

public import UltimateL.Basic.HODWoodin.DegreePrikry
public import UltimateL.Basic.HODWoodin.Vopenka
public import UltimateL.Basic.SetTheory.ConstructibleChoice
public import UltimateL.Basic.SetTheory.WoodinEmbeddings

/-!
# Initial segments of the models of the degrees in a Prikry extension

`V` is a model of ZF and AD, `l` is its first uncountable ordinal, and `Y` is a relation on an ordinal. For a finite sequence `p` of `Y`-degrees with the last entry `d`, `K_p` is the model of the sets
that are hereditarily ordinal definable from `Y` and `p`.

* `RP Y p` is the initial segment of `K_p` of the height `etP Y p`, the least limit ordinal above `ω`, `Θ_d` (`dlP Y p`) and the length of the forcing notion of the reals of `H_d` (`nuP Y p`).
  `bP Y p` is a function in `K_p` from the countable ordinal `thP Y p` onto `RP Y p`, with the first value `Θ_d` (`AD.isBP`, `AD.thP_spec`). It is the collapse of a relation `rlP Y p` on this
  ordinal (`AD.isClp_bP`). All of them are uniformly definable from `Y` and `p`.
* Let `G` be generic for the Prikry forcing of the degrees. `XG Y l G` is the pair of `Y` and the sequence of the relations `rlP Y p`, for the initial segments `p` of the generic sequence. The model
  that is constructed from it is a model of ZFC (`isRelPair_XG` with `isZFC_inL`), and it contains `Y`, the relations `rlP Y p`, the functions `bP Y p` and the initial segments `RP Y p`
  (`inL_rlP`, `inL_bP`, `inL_RP`).
* `mem_kP_of_inL`: if the condition `(p, phP Y l p)` is in `G`, then each subset of `thP Y p` in this model belongs to `K_p`. The function `phP Y l p` decides whether there is a subset outside `K_p`, and
  it decides which ordinals belong to the first one. So the first one would be definable from `Y` and `p`.

No choice is made in the definition of the first new set: an element of `L(X)` is ordinal definable from `X` (`IsRelPair.isOD_of_inL`), and `pick X` gives the first one in the order of the definitions.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 6, Lemmas 6.18 and 6.19.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

/-! ### Surjections with a given first value -/

/-- A set that injects into a limit ordinal `θ` is an image of `θ`, by a function with a given value at `∅`. -/
theorem exists_isOnto_zero {V : Type u} [L.Structure V] [IsZF V] {θ b δ : V} (hθ : IsLim θ) (h : b ≼ᶜ θ) (hδ : δ ∈ b) : ∃ g, IsOnto g θ b ∧ app g ∅ = δ := by
  obtain ⟨i, hi, hinj⟩ := h
  obtain ⟨g, hg, h1⟩ := exists_fn_of_unique (R := fun x y => (y ∈ b ∧ succ (app i y) = x) ∨ (¬ ∃ y, y ∈ b ∧ succ (app i y) = x) ∧ y = δ) θ (fun x _ => by
    by_cases h : ∃ y, y ∈ b ∧ succ (app i y) = x
    · obtain ⟨y, h⟩ := h; exact ⟨y, .inl h⟩
    · exact ⟨δ, .inr ⟨h, rfl⟩⟩) fun x _ y z hy hz => by
      rcases hy with hy | ⟨hy, rfl⟩ <;> rcases hz with hz | ⟨hz, rfl⟩
      exacts [hinj _ _ hy.1 hz.1 (succ_inj (hy.2.trans hz.2.symm)), (hz ⟨_, hy⟩).elim, (hy ⟨_, hz⟩).elim, rfl]
  have hs : ∀ {y}, y ∈ b → succ (app i y) ∈ θ := fun hy => hθ.2.2 _ (hi.app_mem hy)
  refine ⟨g, ⟨hg.isFunc fun x hx => ?_, fun y hy => ⟨succ (app i y), hs hy, ?_⟩⟩, ?_⟩
  · rcases h1 x hx with h2 | ⟨-, h2⟩
    · exact h2.1
    · rwa [h2]
  · rcases h1 _ (hs hy) with h2 | ⟨h2, -⟩
    · exact hinj _ _ h2.1 hy (succ_inj h2.2)
    · exact (h2 ⟨y, hy, rfl⟩).elim
  · rcases h1 _ (empty_mem_lim hθ) with h2 | ⟨-, h2⟩
    · exact (succ_ne_empty _ h2.2).elim
    · exact h2

/-! ### The collapse of a relation -/

section Collapse

/-- `c` is the collapse of the relation `r` on its domain. -/
def IsClp {V : Type u} [L.Structure V] [IsZF V] (r c : V) : Prop :=
  IsFn c (dom r) ∧ ∀ x, x ∈ dom r → ∀ z, z ∈ app c x ↔ ∃ y, y ∈ dom r ∧ opair y x ∈ r ∧ z = app c y

@[defn] protected theorem DP.isClp {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsClp (f c) (g c) := by
  unfold IsClp; prove_def

@[defnu] protected theorem UP.isClp {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UP fun A c => IsClp (f A c) (g A c) := by
  unfold IsClp; prove_up

variable {V : Type u} [L.Structure V] [IsZF V] {r c c' : V}

/-- The collapse is unique. -/
theorem IsClp.unique (hc : IsClp r c) (hc' : IsClp r c') : c = c' := by
  refine hc.1.ext hc'.1 fun x hx => ?_
  have key : ∀ w, ∀ x, x ∈ dom r → app c x = w → app c x = app c' x := fun w => by
    refine mem_induction (P := fun w => ∀ x, x ∈ dom r → app c x = w → app c x = app c' x) (by prove_def) (fun w ih x hx h => ext fun z => ?_) w
    rw [hc.2 x hx, hc'.2 x hx]
    refine exists_congr fun y => and_congr_right fun hy => and_congr_right fun hyx => ?_
    rw [ih _ (h ▸ (hc.2 x hx _).2 ⟨y, hy, hyx, rfl⟩) y hy rfl]
  exact key _ x hx rfl

variable {W : Type v} [L.Structure W] [IsZF W] (e : EndEmb W V)

include e in
/-- The image of a collapse is a collapse. -/
theorem EndEmb.isClp {r c : W} (h1 : IsClp r c) : IsClp (e r) (e c) := by
  refine ⟨by rw [← e.map_dom]; exact e.isFn_iff.2 h1.1, fun x hx z => ?_⟩
  rw [← e.map_dom] at hx
  obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
  rw [← e.map_app, ← e.map_dom, e.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyx, rfl⟩ := (h1.2 x hx' z).1 hz
    exact ⟨e y, e.mem_iff.2 hy, by rw [← e.map_opair]; exact e.mem_iff.2 hyx, e.map_app _ _⟩
  · rintro ⟨y, hy, hyx, rfl⟩
    obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
    rw [← e.map_opair, e.mem_iff] at hyx
    exact ⟨_, (h1.2 x hx' _).2 ⟨y, hy', hyx, rfl⟩, (e.map_app _ _).symm⟩

include e in
/-- **Absoluteness of the collapse.** If a relation of an inner model has a collapse in the universe, then this collapse belongs to the inner model. -/
theorem EndEmb.exists_isClp {r : W} {c : V} (hc : IsClp (e r) c) : ∃ c', IsClp r c' ∧ e c' = c := by
  obtain ⟨c₀, h0⟩ := exists_collapse (S := dom r) (R := fun y x => opair y x ∈ r) (by prove_def) fun B hB ⟨x₀, hx₀⟩ => by
    have hm : ∀ w, w ∈ repl (e B) (app c) ↔ ∃ x, x ∈ e B ∧ w = app c x := fun w => mem_repl
    obtain ⟨w, hw, hmin⟩ := exists_disjoint (nonempty_iff.2 ⟨_, (hm _).2 ⟨e x₀, e.mem_iff.2 hx₀, rfl⟩⟩)
    obtain ⟨x, hx, rfl⟩ := (hm _).1 hw
    obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
    have hd : ∀ {y}, y ∈ B → e y ∈ dom (e r) := fun hy => by rw [← e.map_dom]; exact e.mem_iff.2 (hB _ hy)
    refine ⟨x, hx', fun y hy hyx => hmin (app c (e y)) ((hc.2 _ (hd hx') _).2 ⟨e y, hd hy, ?_, rfl⟩) ((hm _).2 ⟨e y, e.mem_iff.2 hy, rfl⟩)⟩
    rw [← e.map_opair]; exact e.mem_iff.2 hyx
  have h1 : IsClp r (lam (dom r) (app c₀)) := by
    refine ⟨isFn_lam _, fun x hx z => ?_⟩
    rw [app_lam hx, h0 x hx]
    exact exists_congr fun y => and_congr_right fun hy => by rw [app_lam hy]
  exact ⟨_, h1, (e.isClp h1).unique hc⟩

theorem IsOnto.ran_eq {θ R b : V} (hb : IsOnto b θ R) : ran b = R := ext fun y => by
  rw [mem_ran]
  constructor
  · rintro ⟨x, hx⟩
    exact (opair_mem_prod.1 (hb.1.1 _ hx)).2
  · intro hy
    obtain ⟨x, hx, rfl⟩ := hb.2 y hy
    exact ⟨x, hb.1.opair_app_mem hx⟩

/-- A function onto a transitive set is the collapse of the relation that it induces. -/
theorem IsOnto.isClp {θ R b : V} (hb : IsOnto b θ R) (hR : IsTrans R) (hr : r = sep (prod θ θ) fun z => app b (pfst z) ∈ app b (psnd z)) (hd : ∀ x, x ∈ θ → ∃ y, y ∈ θ ∧ app b x ∈ app b y) :
    IsClp r b := by
  have h1 : ∀ x y, opair x y ∈ r ↔ (x ∈ θ ∧ y ∈ θ) ∧ app b x ∈ app b y := fun x y => by rw [hr, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  have h2 : dom r = θ := ext fun x => by
    rw [mem_dom]
    exact ⟨fun ⟨y, hy⟩ => ((h1 x y).1 hy).1.1, fun hx => let ⟨y, hy, h⟩ := hd x hx; ⟨y, (h1 x y).2 ⟨⟨hx, hy⟩, h⟩⟩⟩
  refine ⟨h2 ▸ hb.1.isFn, fun x hx z => ?_⟩
  rw [h2] at hx ⊢
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := hb.2 z (hR _ (hb.1.app_mem hx) z hz)
    exact ⟨y, hy, (h1 _ _).2 ⟨⟨hy, hx⟩, hz⟩, rfl⟩
  · rintro ⟨y, -, hyx, rfl⟩
    exact ((h1 _ _).1 hyx).2

end Collapse

/-! ### The initial segment of the model of a finite sequence of degrees -/

section Segment

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Y p q d l η x y z : V}

/-- The last entry of a finite sequence. -/
noncomputable def lstE (p : V) : V := app p (sUnion (dom p))

/-- The ordinal `Θ_d` for the last entry `d` of `p`. -/
noncomputable def dlP (Y p : V) : V := ThD Y (lstE p)

/-- The length of the forcing notion of the reals of `H_d` over `K_p`, for the last entry `d` of `p`. -/
noncomputable def nuP (Y p : V) : V := voN (opair Y p) (Rd Y (lstE p))

/-- The height of the initial segment: the least limit ordinal above `ω`, `dlP Y p` and `nuP Y p`. -/
noncomputable def etP (Y p : V) : V := lst fun η => IsLim η ∧ omega ∈ η ∧ dlP Y p ∈ η ∧ nuP Y p ∈ η

/-- The initial segment of the model `K_p`: its sets of rank below `etP Y p`. -/
noncomputable def RP (Y p : V) : V := sep (Vs (etP Y p)) (HD (opair Y p))

/-- `b` is a function in `K_p` from a countable ordinal onto the initial segment, and its first value is `dlP Y p`. -/
def IsBP (Y p b : V) : Prop := HD (opair Y p) b ∧ ∃ θ, IsOrd θ ∧ ∅ ∈ θ ∧ θ ≼ᶜ omega ∧ IsOnto b θ (RP Y p) ∧ app b ∅ = dlP Y p

/-- The first such function in the order of the definitions. -/
noncomputable def bP (Y p : V) : V := pick (opair Y p) (IsBP Y p)

/-- The domain of `bP Y p`. -/
noncomputable def thP (Y p : V) : V := dom (bP Y p)

/-- The code of the initial segment: the relation on the ordinal `thP Y p` that `bP Y p` maps to the membership relation. -/
noncomputable def rlP (Y p : V) : V := sep (prod (thP Y p) (thP Y p)) fun z => app (bP Y p) (pfst z) ∈ app (bP Y p) (psnd z)

/-- The subsets of `thP Y p` in `K_p`. -/
noncomputable def kP (Y p : V) : V := sep (power (thP Y p)) (HD (opair Y p))

section Def

variable {f g h : (Fin n → V) → V} {f' g' h' : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defn] protected theorem DT.lstE (hf : DT f) : DT fun c => lstE (f c) := by unfold SetModel.lstE; prove_def

@[defnu] protected theorem UT.lstE (hf : UT f') : UT fun A c => lstE (f' A c) := by unfold SetModel.lstE; prove_up

@[defn] protected theorem DT.dlP (hf : DT f) (hg : DT g) : DT fun c => dlP (f c) (g c) := by unfold SetModel.dlP; prove_def

@[defnu] protected theorem UT.dlP (hf : UT f') (hg : UT g') : UT fun A c => dlP (f' A c) (g' A c) := by unfold SetModel.dlP; prove_up

@[defn] protected theorem DT.nuP (hf : DT f) (hg : DT g) : DT fun c => nuP (f c) (g c) := by unfold SetModel.nuP; prove_def

@[defnu] protected theorem UT.nuP (hf : UT f') (hg : UT g') : UT fun A c => nuP (f' A c) (g' A c) := by unfold SetModel.nuP; prove_up

@[defn] protected theorem DT.etP (hf : DT f) (hg : DT g) : DT fun c => etP (f c) (g c) := by unfold SetModel.etP; prove_def

@[defnu] protected theorem UT.etP (hf : UT f') (hg : UT g') : UT fun A c => etP (f' A c) (g' A c) := by unfold SetModel.etP; prove_up

@[defn] protected theorem DT.RP (hf : DT f) (hg : DT g) : DT fun c => RP (f c) (g c) := by unfold SetModel.RP; prove_def

@[defnu] protected theorem UT.RP (hf : UT f') (hg : UT g') : UT fun A c => RP (f' A c) (g' A c) := by unfold SetModel.RP; prove_up

@[defn] protected theorem DP.isBP (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => IsBP (f c) (g c) (h c) := by unfold IsBP; prove_def

@[defnu] protected theorem UP.isBP (hf : UT f') (hg : UT g') (hh : UT h') : UP fun A c => IsBP (f' A c) (g' A c) (h' A c) := by unfold IsBP; prove_up

@[defn] protected theorem DT.bP (hf : DT f) (hg : DT g) : DT fun c => bP (f c) (g c) := by unfold SetModel.bP; prove_def

@[defnu] protected theorem UT.bP (hf : UT f') (hg : UT g') : UT fun A c => bP (f' A c) (g' A c) := by unfold SetModel.bP; prove_up

@[defn] protected theorem DT.thP (hf : DT f) (hg : DT g) : DT fun c => thP (f c) (g c) := by unfold SetModel.thP; prove_def

@[defnu] protected theorem UT.thP (hf : UT f') (hg : UT g') : UT fun A c => thP (f' A c) (g' A c) := by unfold SetModel.thP; prove_up

@[defn] protected theorem DT.rlP (hf : DT f) (hg : DT g) : DT fun c => rlP (f c) (g c) := by unfold SetModel.rlP; prove_def

@[defnu] protected theorem UT.rlP (hf : UT f') (hg : UT g') : UT fun A c => rlP (f' A c) (g' A c) := by unfold SetModel.rlP; prove_up

@[defn] protected theorem DT.kP (hf : DT f) (hg : DT g) : DT fun c => kP (f c) (g c) := by unfold SetModel.kP; prove_def

@[defnu] protected theorem UT.kP (hf : UT f') (hg : UT g') : UT fun A c => kP (f' A c) (g' A c) := by unfold SetModel.kP; prove_up

end Def

theorem lstE_snoc (hq : q ∈ FinSeq x) (hd : d ∈ x) : lstE (snoc q d) = d := by
  obtain ⟨h1, h2⟩ := mem_FinSeq_dom hq
  have h3 : sUnion (succ (dom q)) = dom q := sUnion_succ (isOrd_of_mem_omega h1).1
  rw [lstE, dom_snoc hq hd, h3, app_snoc_last h2 hd]

variable (h : AD V) (hl : IsOmega1 l)

include h hl

theorem AD.dlP_mem (Y p : V) : dlP Y p ∈ l := h.ThD_mem_omega1 hl Y _

theorem AD.nuP_mem (Y p : V) : nuP Y p ∈ l := h.voN_Rd_mem_omega1 hl _ Y _

theorem AD.etP_spec (Y p : V) : (IsLim (etP Y p) ∧ omega ∈ etP Y p ∧ dlP Y p ∈ etP Y p ∧ nuP Y p ∈ etP Y p) ∧ etP Y p ∈ l := by
  have hO := hl.1
  have hω : (omega : V) ∈ l := (hl.2 _).2 ⟨isOrd_omega, .refl _⟩
  have h0 := hO.union_mem (hO.union_mem (h.dlP_mem hl Y p) (h.nuP_mem hl Y p)) hω
  obtain ⟨η, h1, h2, h3, -⟩ := (h.isInacc_omega1 hl (∅ : V)).smallCard.exists_isLim (α := ⟨_, .ord (hO.mem h0)⟩) (SetModel.coe_mem_coe.1 h0)
  replace h1 : (η : V) ∈ l := SetModel.coe_mem_coe.2 h1
  replace h2 : IsLim (η : V) := (HM.emb (∅ : V)).isLim_iff.2 h2
  replace h3 : (dlP Y p ∪ nuP Y p) ∪ omega ∈ (η : V) := SetModel.coe_mem_coe.2 h3
  have h4 : ∀ {α : V}, IsOrd α → α ⊆ (dlP Y p ∪ nuP Y p) ∪ omega → α ∈ (η : V) := fun hα h5 => hα.mem_of_subset_of_mem h2.1 h5 h3
  have h5 : IsLim (η : V) ∧ omega ∈ (η : V) ∧ dlP Y p ∈ (η : V) ∧ nuP Y p ∈ (η : V) := ⟨h2, h4 isOrd_omega fun z hz => mem_union.2 (.inr hz),
    h4 (hO.mem (h.dlP_mem hl Y p)) fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz))), h4 (hO.mem (h.nuP_mem hl Y p)) fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz)))⟩
  obtain ⟨h6, h7, h8⟩ := lst_spec (P := fun η => IsLim η ∧ omega ∈ η ∧ dlP Y p ∈ η ∧ nuP Y p ∈ η) h2.1 h5
  exact ⟨h7, h6.mem_of_subset_of_mem hO ((h2.1.not_mem_iff h6).1 fun h9 => h8 _ h9 h5) h1⟩

omit h hl in
theorem mem_RP (hη : IsOrd (etP Y p)) : x ∈ RP Y p ↔ rk x ∈ etP Y p ∧ HD (opair Y p) x := by rw [RP, mem_sep, mem_Vs hη]

/-- **The initial segment is an image of a countable ordinal** by a function in `K_p`. -/
theorem AD.isBP (Y p : V) : IsBP Y p (bP Y p) := by
  obtain ⟨⟨hη, hω, hδ, -⟩, hηl⟩ := h.etP_spec hl Y p
  have hi := h.isInacc_omega1 hl (opair Y p)
  let e := HM.emb (opair Y p)
  have hηK : HD (opair Y p) (etP Y p) := .ord hη.1
  have hηO : IsOrd (⟨etP Y p, hηK⟩ : HM (opair Y p)) := e.isOrd_iff.1 (by exact hη.1)
  have h1 : (⟨etP Y p, hηK⟩ : HM (opair Y p)) ∈ (⟨l, .ord hl.1⟩ : HM (opair Y p)) := SetModel.coe_mem_coe.1 hηl
  obtain ⟨α, hα, h2⟩ := hi.sizeLt_Vs h1
  obtain ⟨θ, hθ, h3, h4, -⟩ := hi.smallCard.exists_isLim hα
  have hR : ((Vs (⟨etP Y p, hηK⟩ : HM (opair Y p)) : HM (opair Y p)) : V) = RP Y p := ext fun x => by
    rw [mem_RP hη.1]
    constructor
    · intro hx
      have hxK := HD.mem (Subtype.property _) hx
      have h5 : (⟨x, hxK⟩ : HM (opair Y p)) ∈ Vs (⟨etP Y p, hηK⟩ : HM (opair Y p)) := SetModel.coe_mem_coe.1 hx
      have h6 := (e.mem_Vs_iff (x := ⟨x, hxK⟩) hηO).2 h5
      exact ⟨(mem_Vs hη.1).1 h6, hxK⟩
    · rintro ⟨hx, hxK⟩
      have h6 := (e.mem_Vs_iff (α := ⟨etP Y p, hηK⟩) (x := ⟨x, hxK⟩) hηO).1 ((mem_Vs hη.1).2 hx)
      exact SetModel.coe_mem_coe.2 h6
  have hδK : HD (opair Y p) (dlP Y p) := .ord (hη.1.mem hδ)
  have h5 : (⟨dlP Y p, hδK⟩ : HM (opair Y p)) ∈ Vs (⟨etP Y p, hηK⟩ : HM (opair Y p)) := (e.mem_Vs_iff (x := ⟨dlP Y p, hδK⟩) hηO).1 ((mem_Vs hη.1).2 (by
    change rk (dlP Y p) ∈ etP Y p
    rwa [rk_ord (hη.1.mem hδ)]))
  obtain ⟨b, hb, hb0⟩ := exists_isOnto_zero h3 (h2.trans (leC_of_subset (h3.1.1 _ h4))) h5
  have h6 : IsBP Y p (b : V) := by
    refine ⟨b.2, θ, e.isOrd_iff.2 h3.1, ?_, ((hl.2 _).1 (SetModel.coe_mem_coe.2 hθ)).2, ⟨?_, fun y hy => ?_⟩, ?_⟩
    · rw [← e.map_empty]; exact e.mem_iff.2 (empty_mem_lim h3)
    · rw [← hR]; exact e.isFunc_iff.2 hb.1
    · rw [← hR] at hy
      obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
      obtain ⟨x, hx, rfl⟩ := hb.2 y hy'
      exact ⟨x, SetModel.coe_mem_coe.2 hx, (e.map_app _ _).symm⟩
    · have h7 := e.map_app b ∅
      rw [hb0, e.map_empty] at h7
      exact h7.symm
  exact (pick_spec (P := opair Y p) (𝒜 := IsBP Y p) ⟨_, b.2.isOD, h6⟩).1

theorem AD.thP_spec (Y p : V) : IsOrd (thP Y p) ∧ ∅ ∈ thP Y p ∧ thP Y p ∈ l ∧ IsOnto (bP Y p) (thP Y p) (RP Y p) ∧ app (bP Y p) ∅ = dlP Y p := by
  obtain ⟨-, θ, h1, h2, h3, h4, h5⟩ := h.isBP hl Y p
  obtain rfl : thP Y p = θ := h4.1.dom_eq
  exact ⟨h1, h2, (hl.2 _).2 ⟨h1, h3⟩, h4, h5⟩

omit h hl in
theorem isTrans_RP (hη : IsOrd (etP Y p)) : IsTrans (RP Y p) := fun x hx y hy => by
  rw [mem_RP hη] at hx ⊢
  exact ⟨hη.trans (rk_mem hy) hx.1, hx.2.mem hy⟩

/-- The function `bP Y p` is the collapse of the relation `rlP Y p`. -/
theorem AD.isClp_bP (Y p : V) : IsClp (rlP Y p) (bP Y p) := by
  obtain ⟨⟨hη, -, -, -⟩, -⟩ := h.etP_spec hl Y p
  obtain ⟨-, -, -, hb, -⟩ := h.thP_spec hl Y p
  refine hb.isClp (isTrans_RP hη.1) rfl fun x hx => ?_
  obtain ⟨h1, h2⟩ := (mem_RP hη.1).1 (hb.1.app_mem hx)
  have h4 : upair (app (bP Y p) x) (app (bP Y p) x) ∈ RP Y p := by
    refine (mem_RP hη.1).2 ⟨(isOrd_rk _).mem_of_subset_of_mem hη.1 (rk_subset (isOrd_rk _).succ fun y hy => ?_) (hη.2.2 _ h1), h2.upair h2⟩
    rw [mem_upair, or_self] at hy
    rw [hy]; exact mem_succ.2 (.inr rfl)
  obtain ⟨y, hy, h3⟩ := hb.2 _ h4
  exact ⟨y, hy, by rw [h3]; simp⟩

end Segment

/-! ### The inner model of the extension -/

section Inner

/-- The sequence of the codes of the initial segments along the sequence `g`: the set of the triples `⟨i, z⟩` with `z` in the relation `rl(g ↾ (i + 1))`. -/
noncomputable def hgT {V : Type u} [L.Structure V] [IsZF V] (g rl l : V) : V := sep (prod omega (prod l l)) fun w => psnd w ∈ app rl (rst g (succ (pfst w)))

/-- The set from which the inner model is constructed: the pair of `Y` and of the sequence of codes for the generic sequence of the filter `g`. -/
noncomputable def XT {V : Type u} [L.Structure V] [IsZF V] (g Y rl l : V) : V := opair Y (hgT (prkSeq g) rl l)

/-- The function that gives for each finite sequence of degrees the code of its initial segment. -/
noncomputable def rlF {V : Type u} [L.Structure V] [IsZF V] (Y : V) : V := lam (FinSeq (𝔻 Y)) (rlP Y)

section Def

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}
variable {f₁ f₂ f₃ f₄ : (Fin n → V) → V} {g₁ g₂ g₃ g₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defn] protected theorem DT.hgT (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => hgT (f₁ c) (f₂ c) (f₃ c) := by unfold SetModel.hgT; prove_def

@[defnu] protected theorem UT.hgT (h₁ : UT g₁) (h₂ : UT g₂) (h₃ : UT g₃) : UT fun A c => hgT (g₁ A c) (g₂ A c) (g₃ A c) := by unfold SetModel.hgT; prove_up

@[defn] protected theorem DT.XT (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => XT (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.XT; prove_def

@[defnu] protected theorem UT.XT (h₁ : UT g₁) (h₂ : UT g₂) (h₃ : UT g₃) (h₄ : UT g₄) : UT fun A c => XT (g₁ A c) (g₂ A c) (g₃ A c) (g₄ A c) := by
  unfold SetModel.XT; prove_up

@[defn] protected theorem DT.rlF (h₁ : DT f₁) : DT fun c => rlF (f₁ c) := by unfold SetModel.rlF; prove_def

@[defnu] protected theorem UT.rlF (h₁ : UT g₁) : UT fun A c => rlF (g₁ A c) := by unfold SetModel.rlF; prove_up

end Def

/-- The set `X` in the extension by `G`. The inner model is `classSub (InL (XG Y l G))`. -/
noncomputable def XG {V : Type u} [L.Structure V] [IsZF V] {ℙ : ForcingNotion V} (Y l : V) (G : Generic ℙ) : G.Ext := XT G.gen (G.chkEmb Y) (G.chkEmb (rlF Y)) (G.chkEmb l)

variable {V : Type u} [L.Structure V] [IsZF V] {Y p l i z ν : V} {h : AD V} {G : Generic (prikP h Y)}

/-- **The inner model is a model of ZFC.** -/
theorem isRelPair_XG (hν : IsOrd ν) (hY : Y ⊆ prod ν ν) (hl : IsOrd l) (G : Generic (prikP h Y)) : IsRelPair (XG Y l G) :=
  ⟨_, _, G.chkEmb ν, G.chkEmb l, G.chkEmb.isOrd_iff.2 hν, G.chkEmb.isOrd_iff.2 hl, by rw [← G.chkEmb.map_prod]; exact G.chkEmb.subset_iff.2 hY, fun _ hw => ((mem_sep).1 hw).1, rfl⟩

theorem inL_XG_Y (l : V) (G : Generic (prikP h Y)) : InL (XG Y l G) (G.chkEmb Y) := inL_left _ _

/-- The sections of the second component of `X` are the codes of the initial segments of the generic sequence. -/
theorem mem_hgT (hl : IsOmega1 l) (hi : i ∈ (omega : V)) (hp : p ∈ FinSeq (𝔻 Y)) (hG : rst (prkSeq G.gen) (G.chkEmb (succ i)) = G.chkEmb p) {z : G.Ext} :
    opair (G.chkEmb i) z ∈ hgT (prkSeq G.gen) (G.chkEmb (rlF Y)) (G.chkEmb l) ↔ z ∈ G.chkEmb (rlP Y p) := by
  have h1 : app (rlF Y) p = rlP Y p := app_lam hp
  rw [hgT, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, ← G.chkEmb.map_succ, hG, ← G.chkEmb.map_app, h1, and_iff_right_iff_imp]
  intro hz
  refine ⟨G.chkEmb.mem_omega_iff.2 hi, ?_⟩
  rw [← G.chkEmb.map_prod]
  have h2 : thP Y p ⊆ l := hl.1.1 _ (h.thP_spec hl Y p).2.2.1
  refine G.chkEmb.subset_iff.2 (fun w hw => ?_) z hz
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_sep).1 hw).1
  exact opair_mem_prod.2 ⟨h2 a ha, h2 b hb⟩

/-- The section of a set of pairs at `i`. -/
noncomputable def scT {V : Type u} [L.Structure V] [IsZF V] (H i : V) : V := sep (ran H) fun z => opair i z ∈ H

@[defn] protected theorem DT.scT {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => scT (f c) (g c) := by
  unfold SetModel.scT; prove_def

theorem mem_scT {V : Type u} [L.Structure V] [IsZF V] {H i z : V} : z ∈ scT H i ↔ opair i z ∈ H := by
  rw [scT, mem_sep, and_iff_right_iff_imp]; exact fun hz => mem_ran.2 ⟨i, hz⟩

theorem EndEmb.map_scT {W : Type v} [L.Structure W] [IsZF W] (e : EndEmb W V) (H i : W) : e (scT H i) = scT (e H) (e i) := ext fun z => by
  rw [mem_scT, e.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [← e.map_opair]; exact e.mem_iff.2 (mem_scT.1 hz)
  · intro hz
    obtain ⟨a, z', h1, h2, rfl⟩ := e.opair_mem.1 hz
    obtain rfl := e.inj h2
    exact ⟨z', mem_scT.2 h1, rfl⟩

/-- The code of each initial segment belongs to the inner model. -/
theorem inL_rlP (hl : IsOmega1 l) (hi : i ∈ (omega : V)) (hp : p ∈ FinSeq (𝔻 Y)) (hG : rst (prkSeq G.gen) (G.chkEmb (succ i)) = G.chkEmb p) : InL (XG Y l G) (G.chkEmb (rlP Y p)) := by
  let e := InL.emb (XG Y l G)
  let H : classSub (InL (XG Y l G)) := ⟨_, inL_right (G.chkEmb Y) (hgT (prkSeq G.gen) (G.chkEmb (rlF Y)) (G.chkEmb l))⟩
  let j : classSub (InL (XG Y l G)) := ⟨G.chkEmb i, InL.ord _ (G.chkEmb.isOrd_iff.2 (isOrd_of_mem_omega hi))⟩
  have h1 : e (scT H j) = G.chkEmb (rlP Y p) := by
    rw [e.map_scT]
    exact ext fun z => mem_scT.trans (mem_hgT hl hi hp hG)
  exact h1 ▸ (scT H j).2

/-- **The function onto each initial segment belongs to the inner model.** -/
theorem inL_bP (hl : IsOmega1 l) (hi : i ∈ (omega : V)) (hp : p ∈ FinSeq (𝔻 Y)) (hG : rst (prkSeq G.gen) (G.chkEmb (succ i)) = G.chkEmb p) : InL (XG Y l G) (G.chkEmb (bP Y p)) := by
  obtain ⟨c, -, h1⟩ := (InL.emb (XG Y l G)).exists_isClp (r := ⟨_, inL_rlP hl hi hp hG⟩) (G.chkEmb.isClp (h.isClp_bP hl Y p))
  exact h1 ▸ c.2

/-- **Each initial segment belongs to the inner model.** -/
theorem inL_RP (hl : IsOmega1 l) (hi : i ∈ (omega : V)) (hp : p ∈ FinSeq (𝔻 Y)) (hG : rst (prkSeq G.gen) (G.chkEmb (succ i)) = G.chkEmb p) : InL (XG Y l G) (G.chkEmb (RP Y p)) := by
  let e := InL.emb (XG Y l G)
  have h1 : e (ran ⟨_, inL_bP hl hi hp hG⟩) = G.chkEmb (RP Y p) := by
    rw [e.map_ran]
    change ran (G.chkEmb (bP Y p)) = _
    rw [← G.chkEmb.map_ran, (h.thP_spec hl Y p).2.2.2.1.ran_eq]
  exact h1 ▸ (ran (⟨_, inL_bP hl hi hp hG⟩ : classSub (InL (XG Y l G)))).2

/-- **Every element of `L(X)` is ordinal definable from `X`**, for a pair `X` of a relation on an ordinal and a sequence of relations on an ordinal. -/
theorem IsRelPair.isOD_of_inL {X a : V} (hX : IsRelPair X) (ha : InL X a) : IsOD X a := by
  obtain ⟨α, β, n, hα, hβ, hn, h1⟩ := (hX.forall_HD ⟨a, ha⟩).isOD.exists_odc
  have h2 : relT (InL X) (fun A (c : Fin 4 → A) => odc (c 0) (c 1) (c 2) (c 3)) ![X, α, β, n] = a := by
    have h3 := relT_coe (N := InL X) (F := fun A (c : Fin 4 → A) => odc (c 0) (c 1) (c 2) (c 3)) ![InL.base X, α, β, n]
    rw [show (![X, (α : V), (β : V), (n : V)] : Fin 4 → V) = fun i => ((![InL.base X, α, β, n] : Fin 4 → classSub (InL X)) i : V) from
      funext fun i => by fin_cases i <;> rfl, h3]
    exact congrArg (fun z : classSub (InL X) => (z : V)) h1.symm
  rw [← h2]
  refine IsOD.of_UT (f := fun A (c : Fin 4 → A) => relT (InL (c 0)) (fun A (c : Fin 4 → A) => odc (c 0) (c 1) (c 2) (c 3)) ![c 0, c 1, c 2, c 3]) ?_ (c := ![X, α, β, n]) fun i => ?_
  · prove_up
  · let e := InL.emb X
    fin_cases i
    exacts [.self X, .ord (e.isOrd_iff.2 hα), .ord (e.isOrd_iff.2 hβ), .ord (e.isOrd_iff.2 (isOrd_of_mem_omega hn))]

end Inner

/-! ### Preservation -/

section Preservation

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Y p q l i z ν η s d : V}

/-- `a` is a subset of `θ` in the model that is constructed from `X`, and `a` is not an element of `k`. -/
def NewS (X θ k a : V) : Prop := InL X a ∧ a ⊆ θ ∧ a ∉ k

@[defn] protected theorem DP.newS {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => NewS (f c) (g c) (h c) (k c) := by
  unfold NewS; prove_def

@[defnu] protected theorem UP.newS {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) :
    UP fun A c => NewS (f A c) (g A c) (h A c) (k A c) := by unfold NewS; prove_up

/-- There is such a set, for `X = XT (c 0) (c 1) (c 2) (c 3)`, `θ = c 4` and `k = c 5`. -/
def NewE (A : ZModel.{u}) (c : Fin 6 → A) : Prop := ∃ a, NewS (XT (c 0) (c 1) (c 2) (c 3)) (c 4) (c 5) a

/-- There is such a set, and `c 6` is an element of the first one in the order of the definitions from `X`. -/
def NewM (A : ZModel.{u}) (c : Fin 7 → A) : Prop := (∃ a, NewS (XT (c 0) (c 1) (c 2) (c 3)) (c 4) (c 5) a) ∧
  c 6 ∈ pick (XT (c 0) (c 1) (c 2) (c 3)) (NewS (XT (c 0) (c 1) (c 2) (c 3)) (c 4) (c 5))

theorem UP.newE : UP NewE.{u} := by unfold NewE; prove_up

theorem UP.newM : UP NewM.{u} := by unfold NewM; prove_up

/-- A formula for `NewE`. -/
noncomputable def newEφ : L.BoundedFormula Empty 6 := UP.newE.{u}.choose

/-- A formula for `NewM`. -/
noncomputable def newMφ : L.BoundedFormula Empty 7 := UP.newM.{u}.choose

/-- The names for the arguments of the formulas. -/
noncomputable def nmV (Y l p : V) : Fin 6 → V := ![genN (prkP (𝔻 Y) (μD Y)), chk Y, chk (rlF Y), chk l, chk (thP Y p), chk (kP Y p)]

/-- The names for the arguments of the formula with an ordinal `η`. -/
noncomputable def nmW (Y l p η : V) : Fin 7 → V := ![genN (prkP (𝔻 Y) (μD Y)), chk Y, chk (rlF Y), chk l, chk (thP Y p), chk (kP Y p), chk η]

/-- **The function of the preservation theorem.** At the finite sequences that extend `p` it is below the functions that decide whether the inner model has a subset of `thP Y p` outside `K_p`, and which
ordinals belong to the first one. At the other finite sequences its value is the set of all degrees. -/
noncomputable def phP (Y l p : V) : V := lam (FinSeq (𝔻 Y)) fun s => sep (𝔻 Y) fun d => p ⊆ s →
  d ∈ app (prkD (𝔻 Y) (μD Y) newEφ.{u} (nmV Y l p)) s ∧ d ∈ app (prkF (𝔻 Y) (thP Y p) fun η => prkD (𝔻 Y) (μD Y) newMφ.{u} (nmW Y l p η)) s

section Def

variable {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} {f' g' h' k' : (Fin n → V) → V}

theorem UT.nmV (hf : UT f) (hg : UT g) (hh : UT h) (i : Fin 6) : UT fun A c => SetModel.nmV (f A c) (g A c) (h A c) i := by
  unfold SetModel.nmV; prove_up

theorem UT.nmW (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) (i : Fin 7) : UT fun A c => SetModel.nmW (f A c) (g A c) (h A c) (k A c) i := by
  unfold SetModel.nmW; prove_up

@[defnu] theorem UT.prkD_nmV (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => SetModel.prkD (𝔻 (f A c)) (μD (f A c)) newEφ.{u} (SetModel.nmV (f A c) (g A c) (h A c)) :=
  UT.prkD (by prove_up) (by prove_up) newEφ.{u} (v := fun i A c => SetModel.nmV (f A c) (g A c) (h A c) i) fun i => UT.nmV hf hg hh i

@[defnu] theorem UT.prkD_nmW (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) :
    UT fun A c => SetModel.prkD (𝔻 (f A c)) (μD (f A c)) newMφ.{u} (SetModel.nmW (f A c) (g A c) (h A c) (k A c)) :=
  UT.prkD (by prove_up) (by prove_up) newMφ.{u} (v := fun i A c => SetModel.nmW (f A c) (g A c) (h A c) (k A c) i) fun i => UT.nmW hf hg hh hk i

@[defnu] protected theorem UT.phP (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => phP (f A c) (g A c) (h A c) := by
  unfold SetModel.phP; prove_up

@[defn] protected theorem DT.phP (hf : DT f') (hg : DT g') (hh : DT h') : DT fun c => phP (f' c) (g' c) (h' c) :=
  ((UT.phP (.var 0) (.var 1) (.var 2) : UT fun A (c : Fin 3 → A) => phP (c 0) (c 1) (c 2)).dt ⟨V⟩).subst (t := ![f', g', h']) fun i => by
    fin_cases i <;> assumption

end Def

theorem DT.nmW₁ (Y l p : V) (j : Fin 7) : DT fun c : Fin 1 → V => nmW Y l p (c 0) j := by unfold nmW; prove_def

theorem app_phP (hs : s ∈ FinSeq (𝔻 Y)) : app (phP Y l p) s = sep (𝔻 Y) fun d => p ⊆ s →
    d ∈ app (prkD (𝔻 Y) (μD Y) newEφ.{u} (nmV Y l p)) s ∧ d ∈ app (prkF (𝔻 Y) (thP Y p) fun η => prkD (𝔻 Y) (μD Y) newMφ.{u} (nmW Y l p η)) s := by
  have h1 : DT fun c : Fin 1 → V => prkF (𝔻 Y) (thP Y p) fun η => prkD (𝔻 Y) (μD Y) newMφ.{u} (nmW Y l p η) := .const _
  exact app_lam hs

theorem mem_app_phP (hs : s ∈ FinSeq (𝔻 Y)) : d ∈ app (phP Y l p) s ↔ d ∈ 𝔻 Y ∧ (p ⊆ s →
    d ∈ app (prkD (𝔻 Y) (μD Y) newEφ.{u} (nmV Y l p)) s ∧ d ∈ app (prkF (𝔻 Y) (thP Y p) fun η => prkD (𝔻 Y) (μD Y) newMφ.{u} (nmW Y l p η)) s) := by
  rw [app_phP hs, mem_sep]

/-- At a finite sequence that does not extend `p` the value is the set of all degrees. -/
theorem app_phP_of_not (hs : s ∈ FinSeq (𝔻 Y)) (hps : ¬ p ⊆ s) : app (phP Y l p) s = 𝔻 Y := ext fun d => by
  rw [mem_app_phP hs]; exact ⟨fun h => h.1, fun h => ⟨h, fun h1 => (hps h1).elim⟩⟩

variable (h : AD V) (hl : IsOmega1 l)

include h hl

/-- The set of the `η` such that the condition `(p, phP Y l p)` forces that `η` is in the first new set. -/
noncomputable def fcS (Y l p : V) : V := sep (thP Y p) fun η => Forces (prkP (𝔻 Y) (μD Y)) (prkR (𝔻 Y) (μD Y)) newMφ.{u} (opair p (phP Y l p)) (nmW Y l p η)

omit h hl in
theorem mem_fcS : η ∈ fcS Y l p ↔ η ∈ thP Y p ∧ Forces (prkP (𝔻 Y) (μD Y)) (prkR (𝔻 Y) (μD Y)) newMφ.{u} (opair p (phP Y l p)) (nmW Y l p η) :=
  mem_sep (DP.forces newMφ.{u} (.const _) (.const _) (.const _) (v := fun i c => nmW Y l p (c 0) i) (DT.nmW₁ Y l p))

theorem hD_fcS (Y p : V) : HD (opair Y p) (fcS Y l p) := by
  have h1 : UT fun A (c : Fin 3 → A) => sep (thP (c 0) (c 2)) fun η =>
      Forces (prkP (𝔻 (c 0)) (μD (c 0))) (prkR (𝔻 (c 0)) (μD (c 0))) newMφ.{u} (opair (c 2) (phP (c 0) (c 1) (c 2))) (nmW (c 0) (c 1) (c 2) η) := by
    refine .sep (by prove_up) (UP.forces newMφ.{u} (by prove_up) (by prove_up) (by prove_up) (v := fun i A c => nmW (Fin.init c 0) (Fin.init c 1) (Fin.init c 2) (c (Fin.last 3)) i) fun i => ?_)
    exact UT.nmW (by prove_up) (by prove_up) (by prove_up) (by prove_up) i
  have h2 : IsOD (opair Y p) (fcS Y l p) := IsOD.of_UT h1 (c := ![Y, l, p]) fun i => by
    fin_cases i <;> [exact .of_opair_left (.self Y); exact .ord hl.1; exact .of_opair_right (.self p)]
  exact .of_subset h2 fun η hη => .ord ((h.thP_spec hl Y p).1.mem (mem_fcS.1 hη).1)

/-- The values are in the cone ultrafilter. -/
theorem isFunc_phP (Y p : V) : IsFunc (phP Y l p) (FinSeq (𝔻 Y)) (μD Y) := by
  have hμ := h.isUltOn_μD Y
  have h1 := (prikP_decide_family h Y ((hl.2 _).1 (h.thP_spec hl Y p).2.2.1).2 newMφ.{u} (v := fun j i => nmW Y l p i j) (DT.nmW₁ Y l p)).1
  have h2 := isFunc_prkD hμ newEφ.{u} (nmV Y l p)
  have h3 : DT fun c : Fin 1 → V => prkF (𝔻 Y) (thP Y p) fun η => prkD (𝔻 Y) (μD Y) newMφ.{u} (nmW Y l p η) := .const _
  refine (isFn_lam _).isFunc fun s hs => ?_
  rw [app_lam hs]
  refine hμ.up _ _ (hμ.inter _ _ (h2.app_mem hs) (h1.app_mem hs)) (fun d hd => ?_) fun d hd => ((mem_sep).1 hd).1
  obtain ⟨h4, h5⟩ := mem_inter.1 hd
  exact (mem_sep).2 ⟨hμ.sub _ (h2.app_mem hs) d h4, fun _ => ⟨h4, h5⟩⟩

/-- **Preservation.** If the condition `(p, phP Y l p)` is in the generic filter, then each subset of `thP Y p` in the inner model of the extension belongs to `K_p`. -/
theorem mem_kP_of_inL (hν : IsOrd ν) (hY : Y ⊆ prod ν ν) (hp : p ∈ FinSeq (𝔻 Y)) {G : Generic (prikP h Y)} (hG : opair p (phP Y l p) ∈ G) {a : G.Ext}
    (ha : InL (XG Y l G) a) (haθ : a ⊆ G.chkEmb (thP Y p)) : a ∈ G.chkEmb (kP Y p) := by
  by_contra hk
  have hθ := h.thP_spec hl Y p
  have hΦ := isFunc_phP h hl Y p
  have hX := isRelPair_XG hν hY hl.1 G
  -- the first new set
  have h1 : ∃ a, NewS (XG Y l G) (G.chkEmb (thP Y p)) (G.chkEmb (kP Y p)) a := ⟨a, ha, haθ, hk⟩
  have h2 := (pick_spec (P := XG Y l G) (𝒜 := NewS (XG Y l G) (G.chkEmb (thP Y p)) (G.chkEmb (kP Y p))) ⟨a, hX.isOD_of_inL ha, ha, haθ, hk⟩).1
  obtain ⟨-, h3, h4⟩ := h2
  -- its elements are decided by the condition
  have h5 : ∀ η, G.chkEmb η ∈ pick (XG Y l G) (NewS (XG Y l G) (G.chkEmb (thP Y p)) (G.chkEmb (kP Y p))) ↔
      (newMφ.{u}).Realize Empty.elim fun i => G.val (nmW Y l p η i) := fun η => by
    refine Iff.trans ?_ (UP.newM.{u}.choose_spec ⟨G.Ext⟩ fun i => G.val (nmW Y l p η i))
    exact ⟨fun h6 => ⟨h1, h6⟩, fun h6 => h6.2⟩
  have h6 : ∀ η, η ∈ thP Y p → (G.chkEmb η ∈ pick (XG Y l G) (NewS (XG Y l G) (G.chkEmb (thP Y p)) (G.chkEmb (kP Y p))) ↔
      Forces (prkP (𝔻 Y) (μD Y)) (prkR (𝔻 Y) (μD Y)) newMφ.{u} (opair p (phP Y l p)) (nmW Y l p η)) := fun η hη => by
    rw [h5, G.realize_iff]
    refine ⟨fun ⟨q, hq, h6⟩ => ?_, fun h6 => ⟨_, hG, h6⟩⟩
    have h7 := (prikP_decide_family h Y ((hl.2 _).1 hθ.2.2.1).2 newMφ.{u} (v := fun j i => nmW Y l p i j) (DT.nmW₁ Y l p)).2 p _ hp hΦ
      (fun s hs hps d hd => (((mem_app_phP hs).1 hd).2 hps).2) η hη
    refine h7.resolve_right fun h8 => ?_
    obtain ⟨r, -, h9, h10⟩ := G.dir hG hq
    exact (forces_not.1 h8).2 r h9 (h6.mono (prikP h Y).isPoset h10)
  have h7 : pick (XG Y l G) (NewS (XG Y l G) (G.chkEmb (thP Y p)) (G.chkEmb (kP Y p))) = G.chkEmb (fcS Y l p) := ext fun x => by
    rw [G.chkEmb.mem_map]
    constructor
    · intro hx
      obtain ⟨η, hη, rfl⟩ := G.chkEmb.mem_map.1 (h3 x hx)
      exact ⟨η, mem_fcS.2 ⟨hη, (h6 η hη).1 hx⟩, rfl⟩
    · rintro ⟨η, hη, rfl⟩
      obtain ⟨hη, h8⟩ := mem_fcS.1 hη
      exact (h6 η hη).2 h8
  rw [h7] at h4
  exact h4 (G.chkEmb.mem_iff.2 ((mem_sep).2 ⟨mem_power.2 fun η hη => (mem_fcS.1 hη).1, hD_fcS h hl Y p⟩))

end Preservation

end SetModel
