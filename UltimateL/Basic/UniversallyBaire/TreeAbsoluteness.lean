module

public import UltimateL.Basic.Determinacy.SequenceRecursion
public import UltimateL.Basic.SetTheory.Hessenberg
public import UltimateL.Basic.UniversallyBaire.Absoluteness

/-!
# Projections of trees in two models of ZF

A set is `WellOrderable` when it injects into an ordinal. The well-orderable sets are closed under subsets, products and finite sequences. For an end embedding `e` of a
model `W` of ZF in a model `U` of ZF:

* a relation of `W` on a well-orderable set has an infinite descending sequence in `W` if and only if its image has one in `U` (`EndEmb.desc_iff_of_wellOrderable`,
  `EndEmb.desc_iff_of_ord`);
* membership in the projection of a tree on `ω × Y`, and the disjointness of two projections, are absolute when the sets `Y` are well-orderable
  (`EndEmb.mem_proj_iff_of_ord`, `EndEmb.disjoint_proj_of_ord`).

`lmb T α x` is the leftmost branch of the tree `T` on `ω × α` over `x`, for an ordinal `α`: at the first difference with another branch it has the smaller value. It exists for
every `x` in the projection of `T` (`isLeftmost_lmb`).
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Well-orderable sets -/

/-- The set `X` injects into an ordinal. -/
def WellOrderable (X : V) : Prop := ∃ α, IsOrd α ∧ X ≼ᶜ α

@[defn] protected theorem DP.wellOrderable {f : (Fin n → V) → V} (hf : DT f) : DP fun c => WellOrderable (f c) := by
  unfold SetModel.WellOrderable; prove_def

namespace WellOrderable

variable {X Y S : V}

theorem of_ord {α : V} (hα : IsOrd α) : WellOrderable α := ⟨α, hα, .refl α⟩

theorem mono (h : X ≼ᶜ Y) (hY : WellOrderable Y) : WellOrderable X :=
  let ⟨α, hα, h'⟩ := hY; ⟨α, hα, h.trans h'⟩

theorem subset (h : X ⊆ Y) (hY : WellOrderable Y) : WellOrderable X := hY.mono (leC_of_subset h)

/-- Two well-orderable sets inject into one infinite ordinal. -/
theorem exists_large (hX : WellOrderable X) (hY : WellOrderable Y) : ∃ γ, IsOrd γ ∧ omega ⊆ γ ∧ X ≼ᶜ γ ∧ Y ≼ᶜ γ := by
  obtain ⟨α, hα, h1⟩ := hX
  obtain ⟨β, hβ, h2⟩ := hY
  have hU : ∀ {a b : V}, IsOrd a → IsOrd b → IsOrd (a ∪ b) := fun {a b} ha hb => by
    rw [show a ∪ b = sUnion (upair a b) from ext fun z => by simp]
    exact isOrd_sUnion fun c hc => (mem_upair.1 hc).elim (· ▸ ha) (· ▸ hb)
  refine ⟨α ∪ β ∪ omega, hU (hU hα hβ) isOrd_omega, fun z hz => by simp [hz], h1.trans (leC_of_subset fun z hz => by simp [hz]),
    h2.trans (leC_of_subset fun z hz => by simp [hz])⟩

protected theorem prod (hX : WellOrderable X) (hY : WellOrderable Y) : WellOrderable (prod X Y) := by
  obtain ⟨γ, hγ, hω, h1, h2⟩ := hX.exists_large hY
  exact ⟨γ, hγ, (prod_leC h1 h2).trans (square_leC_ord hγ hω)⟩

/-- The finite sequences of elements of a well-orderable set form a well-orderable set. -/
theorem finSeq (hS : WellOrderable S) : WellOrderable (FinSeq S) := by
  obtain ⟨γ, hγ, hω, ⟨j, hj⟩, -⟩ := hS.exists_large hS
  obtain ⟨p, hp, hinj⟩ := square_leC_ord hγ hω
  have h0 : (∅ : V) ∈ γ := hω _ empty_mem_omega
  -- the code of the first `k` elements of `s`
  let E : V → V → V := fun s k => natRec ∅ (fun i r => app p (opair r (app j (app s i)))) k
  have hE : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => E (f c) (g c) := fun hf hg => by prove_def
  have hE0 : ∀ s, E s ∅ = ∅ := fun s => natRec_empty (by prove_def)
  have hEs : ∀ s {k}, k ∈ (omega : V) → E s (succ k) = app p (opair (E s k) (app j (app s k))) := fun s k hk => natRec_succ (by prove_def) hk
  have hsub : ∀ {k d : V}, succ k ⊆ d → k ⊆ d ∧ k ∈ d := fun h => ⟨fun z hz => h z (mem_succ.2 (.inl hz)), h _ (by simp)⟩
  have hv : ∀ s, s ∈ FinSeq S → ∀ i, i ∈ dom s → app j (app s i) ∈ γ := fun s hs i hi => hj.1.app_mem ((mem_FinSeq_dom hs).2.app_mem hi)
  have hm : ∀ s, s ∈ FinSeq S → ∀ k, k ∈ (omega : V) → k ⊆ dom s → E s k ∈ γ := fun s hs k hk => by
    refine omega_induction (P := fun k => k ⊆ dom s → E s k ∈ γ) (by prove_def) (fun _ => by rw [hE0]; exact h0) (fun k hk ih h => ?_) hk
    rw [hEs s hk]
    exact hp.app_mem (opair_mem_prod.2 ⟨ih (hsub h).1, hv s hs k (hsub h).2⟩)
  have key : ∀ s, s ∈ FinSeq S → ∀ t, t ∈ FinSeq S → ∀ k, k ∈ (omega : V) → k ⊆ dom s → k ⊆ dom t → E s k = E t k →
      ∀ i, i ∈ k → app s i = app t i := fun s hs t ht k hk => by
    refine omega_induction (P := fun k => k ⊆ dom s → k ⊆ dom t → E s k = E t k → ∀ i, i ∈ k → app s i = app t i) (by prove_def)
      (fun _ _ _ i hi => (notMem_empty i hi).elim) (fun k hk ih h1 h2 h i hi => ?_) hk
    obtain ⟨h1, h1'⟩ := hsub h1
    obtain ⟨h2, h2'⟩ := hsub h2
    rw [hEs s hk, hEs t hk] at h
    obtain ⟨h3, h4⟩ := opair_inj.1 (hinj _ _ (opair_mem_prod.2 ⟨hm s hs k hk h1, hv s hs k h1'⟩)
      (opair_mem_prod.2 ⟨hm t ht k hk h2, hv t ht k h2'⟩) h)
    rcases mem_succ.1 hi with hi | rfl
    · exact ih h1 h2 h3 i hi
    · exact hj.2 _ _ ((mem_FinSeq_dom hs).2.app_mem h1') ((mem_FinSeq_dom ht).2.app_mem h2') h4
  have hd : ∀ s, s ∈ FinSeq S → opair (dom s) (E s (dom s)) ∈ prod γ γ := fun s hs =>
    opair_mem_prod.2 ⟨hω _ (mem_FinSeq_dom hs).1, hm s hs _ (mem_FinSeq_dom hs).1 (Subset.refl _)⟩
  refine ⟨γ, hγ, leC_of (F := fun s => app p (opair (dom s) (E s (dom s)))) (fun s hs => hp.app_mem (hd s hs)) fun s t hs ht h => ?_⟩
  obtain ⟨h1, h2⟩ := opair_inj.1 (hinj _ _ (hd s hs) (hd t ht) h)
  rw [← h1] at h2
  exact (mem_FinSeq_dom hs).2.ext (h1 ▸ (mem_FinSeq_dom ht).2) (key s hs t ht _ (mem_FinSeq_dom hs).1 (Subset.refl _) (h1 ▸ Subset.refl _) h2)

end WellOrderable

/-! ### Descending sequences -/

/-- A relation on a well-orderable set without infinite descending sequences has a collapsing function. -/
theorem WellOrderable.exists_collapse_of_not_desc {r D : V} (hD : WellOrderable D) (hr : r ⊆ prod D D) (h : ¬ Desc r) :
    ∃ c : V, ∀ x y, opair y x ∈ r → app c y ∈ app c x := by
  obtain ⟨c, hc⟩ := exists_collapse (S := D) (R := fun y x => opair y x ∈ r) (by prove_def) fun B hB ⟨x₀, hx₀⟩ => by
    by_contra hcon
    push Not at hcon
    obtain ⟨α, hα, hBα⟩ := hD.subset hB
    obtain ⟨f, hf, -, h1⟩ := exists_dc_of_leC_ord hα hBα (R := fun _ x y => opair y x ∈ r) (by prove_def) hx₀
      fun _ _ x hx => hcon x hx
    exact h ⟨f, hf.isFn, h1⟩
  refine ⟨c, fun x y hyx => ?_⟩
  obtain ⟨hy, hx⟩ := opair_mem_prod.1 (hr _ hyx)
  exact (hc x hx _).2 ⟨y, hy, hyx, rfl⟩

/-- The second components of the elements of a tree on `ω × Y` are finite sequences of elements of `Y`. -/
theorem IsTreeOn.ran_subset {T Y : V} (hT : IsTreeOn T Y) : ran T ⊆ FinSeq Y := fun t ht => by
  obtain ⟨s, hs⟩ := mem_ran.1 ht
  obtain ⟨n, hn, -, h⟩ := hT.exists_of_mem hs
  exact mem_FinSeq.2 ⟨n, hn, h⟩

/-- The first components of the elements of a tree on `ω × Y` are finite sequences of numbers. -/
theorem IsTreeOn.dom_subset {T Y : V} (hT : IsTreeOn T Y) : dom T ⊆ FinSeq omega := fun s hs => by
  obtain ⟨t, ht⟩ := mem_dom.1 hs
  obtain ⟨n, hn, h, -⟩ := hT.exists_of_mem ht
  exact mem_FinSeq.2 ⟨n, hn, h⟩

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

/-- The existence of an infinite descending sequence is absolute, for relations on well-orderable sets. -/
theorem desc_iff_of_wellOrderable {r D : W} (hr : r ⊆ prod D D) (hD : WellOrderable D) : Desc (e r) ↔ Desc r := by
  constructor
  · rintro ⟨f, hf, h⟩
    by_contra hcon
    obtain ⟨c, hc⟩ := hD.exists_collapse_of_not_desc hr hcon
    refine not_descending (c := e c) (f := f) fun n hn => ?_
    obtain ⟨y, x, hyx, h1, h2⟩ := e.opair_mem.1 (h n hn)
    rw [h1, h2, ← e.map_app, ← e.map_app, e.mem_iff]
    exact hc x y hyx
  · rintro ⟨f, hf, h⟩
    refine ⟨e f, by rw [← e.map_omega, e.isFn_iff]; exact hf, fun n hn => ?_⟩
    rw [← e.map_omega] at hn
    obtain ⟨n, hn, rfl⟩ := e.mem_map.1 hn
    rw [← e.map_succ, ← e.map_app, ← e.map_app, ← e.map_opair, e.mem_iff]
    exact h n (e.mem_iff.1 hn)

/-- The existence of an infinite descending sequence is absolute, for relations on a set that injects into an ordinal. -/
theorem desc_iff_of_ord {r D α f : W} (hr : r ⊆ prod D D) (hα : IsOrd α) (hf : IsInj f D α) : Desc (e r) ↔ Desc r :=
  e.desc_iff_of_wellOrderable hr ⟨α, hα, f, hf⟩

/-- **Absoluteness of membership in a projection**, for models of ZF and trees on `ω × Y` with `Y` well-orderable. -/
theorem mem_proj_iff_of_ord {T Y x : W} (hT : IsTreeOn T Y) (hY : WellOrderable Y) : e x ∈ proj (e T) (e Y) ↔ x ∈ proj T Y := by
  by_cases hx : IsFunc x omega omega
  · rw [mem_proj_iff_desc (e.isTreeOn hT) (e.isReal_iff.2 hx), mem_proj_iff_desc hT hx, ← e.map_stepR]
    exact e.desc_iff_of_wellOrderable (fun z hz => ((mem_sep).1 hz).1) (hY.finSeq.subset hT.ran_subset)
  · exact iff_of_false (fun h => hx (e.isReal_iff.1 (mem_proj.1 h).1)) fun h => hx (mem_proj.1 h).1

/-- **Absoluteness of the disjointness of two projections**, for models of ZF and trees on `ω × Y` and `ω × Z` with `Y` and `Z` well-orderable. -/
theorem disjoint_proj_of_ord {S T Y Z : W} (hS : IsTreeOn S Y) (hT : IsTreeOn T Z) (hY : WellOrderable Y) (hZ : WellOrderable Z) :
    (∃ x, x ∈ proj (e S) (e Y) ∧ x ∈ proj (e T) (e Z)) ↔ ∃ x, x ∈ proj S Y ∧ x ∈ proj T Z := by
  rw [exists_mem_proj_iff_desc (e.isTreeOn hS) (e.isTreeOn hT), exists_mem_proj_iff_desc hS hT, ← e.map_stepR₂]
  exact e.desc_iff_of_wellOrderable (fun z hz => ((mem_sep).1 hz).1) (((WellOrderable.of_ord isOrd_omega).finSeq.subset hS.dom_subset).prod
    ((hY.finSeq.subset hS.ran_subset).prod (hZ.finSeq.subset hT.ran_subset)))

end EndEmb

/-! ### Leftmost branches -/

/-- `y` is the leftmost branch of `T` over `x`: at the first difference with another branch it has the smaller value. -/
def IsLeftmost (T α x y : V) : Prop :=
  IsBranch T α x y ∧ ∀ y', IsBranch T α x y' → ∀ n, n ∈ (omega : V) → rst y n = rst y' n → app y n ⊆ app y' n

@[defn] protected theorem DP.isLeftmost {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => IsLeftmost (f c) (g c) (h c) (k c) := by unfold SetModel.IsLeftmost; prove_def

theorem IsLeftmost.unique {T α x y y' : V} (h : IsLeftmost T α x y) (h' : IsLeftmost T α x y') : y = y' := by
  have key : ∀ n, n ∈ (omega : V) → rst y n = rst y' n := fun n hn => by
    refine omega_induction (P := fun n => rst y n = rst y' n) (by prove_def) (by rw [rst_empty, rst_empty]) (fun n hn ih => ?_) hn
    rw [← h.1.1.snoc_rst hn, ← h'.1.1.snoc_rst hn, ih, Subset.antisymm (h.2 y' h'.1 n hn ih) (h'.2 y h.1 n hn ih.symm)]
  exact h.1.1.eq_of_rst h'.1.1 key

/-- Over every real in the projection of a tree on `ω × α`, `α` an ordinal, there is a leftmost branch. -/
theorem exists_isLeftmost {T α x : V} (hα : IsOrd α) (hx : x ∈ proj T α) : ∃ y, IsLeftmost T α x y := by
  obtain ⟨-, b, hb⟩ := mem_proj.1 hx
  -- the initial segments of branches
  let S : V := sep (FinSeq α) fun s => ∃ y, IsBranch T α x y ∧ rst y (dom s) = s
  have hS : ∀ s, s ∈ S ↔ s ∈ FinSeq α ∧ ∃ y, IsBranch T α x y ∧ rst y (dom s) = s := fun s => mem_sep
  obtain ⟨β, hβ, hSβ⟩ := (WellOrderable.of_ord hα).finSeq.subset (X := S) fun s hs => ((hS s).1 hs).1
  obtain ⟨f, hf, hf0, hfs⟩ := exists_dc_of_leC_ord hβ hSβ (s₀ := ∅) (R := fun _ s s' => ∃ ξ, ξ ∈ α ∧ s' = snoc s ξ ∧
      ∀ y, IsBranch T α x y → rst y (dom s) = s → ξ ⊆ app y (dom s)) (by prove_def)
    ((hS _).2 ⟨empty_mem_FinSeq α, b, hb, by rw [dom_empty, rst_empty]⟩) fun _ _ s hs => by
      obtain ⟨hsF, y, hy, hys⟩ := (hS s).1 hs
      have hd := (mem_FinSeq_dom hsF).1
      obtain ⟨ξ, hξO, ⟨z, hz, hzs, hzξ⟩, hmin⟩ := (hα.mem (hy.1.app_mem hd)).exists_least
        (P := fun ξ => ∃ z, IsBranch T α x z ∧ rst z (dom s) = s ∧ app z (dom s) = ξ) ⟨y, hy, hys, rfl⟩
      have hξ : ξ ∈ α := hzξ ▸ hz.1.app_mem hd
      refine ⟨snoc s ξ, (hS _).2 ⟨snoc_mem_FinSeq hsF hξ, z, hz, ?_⟩, ξ, hξ, rfl, fun y' hy' hys' => ?_⟩
      · rw [dom_snoc hsF hξ, ← hz.1.snoc_rst hd, hzs, hzξ]
      · exact (hα.mem (hy'.1.app_mem hd)).not_mem_iff hξO |>.1 fun h => hmin _ h ⟨y', hy', hys', rfl⟩
  have hfS := fun i hi => (hS _).1 (hf.app_mem (a := i) hi)
  have hd : ∀ i, i ∈ (omega : V) → dom (app f i) = i := fun i hi => by
    refine omega_induction (P := fun i => dom (app f i) = i) (by prove_def) (by rw [hf0, dom_empty]) (fun i hi ih => ?_) hi
    obtain ⟨ξ, hξ, h1, -⟩ := hfs i hi
    rw [h1, dom_snoc (hfS i hi).1 hξ, ih]
  obtain ⟨y, hy, h1, -⟩ := exists_glue (c := f) (Y := α) fun i hi => by
    obtain ⟨ξ, hξ, h1, -⟩ := hfs i hi
    refine ⟨(mem_FinSeq_dom (hfS i hi).1).1, (mem_FinSeq_dom (hfS i hi).1).2, by rw [hd i hi, hd _ (succ_mem_omega hi)], ?_⟩
    rw [h1, (mem_FinSeq_dom (hfS i hi).1).2.rst_snoc hξ]
  have h2 : ∀ i, i ∈ (omega : V) → app f i = rst y i := fun i hi => by have := h1 i hi; rwa [hd i hi] at this
  refine ⟨y, ⟨hy, fun i hi => ?_⟩, fun y' hy' i hi hyy' => ?_⟩
  · obtain ⟨-, z, hz, hzi⟩ := hfS i hi
    rw [hd i hi, h2 i hi] at hzi
    exact hzi ▸ hz.2 i hi
  · obtain ⟨ξ, hξ, h3, h4⟩ := hfs i hi
    have h5 := h4 y' hy' (by rw [hd i hi, h2 i hi, hyy'])
    have h6 := app_snoc_last (mem_FinSeq_dom (hfS i hi).1).2 hξ
    rw [← h3, hd i hi, h2 _ (succ_mem_omega hi), hy.app_rst (mem_omega_subset (succ_mem_omega hi)) (by simp)] at h6
    rw [h6]; rwa [hd i hi] at h5

/-- The leftmost branch of `T` over `x`. -/
noncomputable def lmb (T α x : V) : V := sUnion (sep (funcs omega α) (IsLeftmost T α x))

@[defn] protected theorem DT.lmb {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => lmb (f c) (g c) (h c) := by
  unfold SetModel.lmb; prove_def

theorem IsLeftmost.eq_lmb {T α x y : V} (h : IsLeftmost T α x y) : y = lmb T α x := ext fun z => by
  rw [lmb, mem_sUnion]
  refine ⟨fun hz => ⟨y, (mem_sep).2 ⟨mem_funcs.2 h.1.1, h⟩, hz⟩, fun ⟨w, hw, hz⟩ => ?_⟩
  rwa [h.unique ((mem_sep).1 hw).2]

theorem isLeftmost_lmb {T α x : V} (hα : IsOrd α) (hx : x ∈ proj T α) : IsLeftmost T α x (lmb T α x) := by
  obtain ⟨y, hy⟩ := exists_isLeftmost hα hx
  exact hy.eq_lmb ▸ hy

/-- One formula defines the leftmost branch in all models of ZF. -/
@[defnu] protected theorem UT.lmb {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => lmb (f A c) (g A c) (h A c) := by unfold SetModel.lmb SetModel.IsLeftmost; prove_up

end SetModel
