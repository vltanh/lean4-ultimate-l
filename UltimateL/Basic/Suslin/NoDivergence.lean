module

public import UltimateL.Basic.Determinacy.DependentChoice
public import UltimateL.Basic.Determinacy.SystemOperations
public import UltimateL.Basic.Reflection.CompareTrees
public import UltimateL.Basic.Suslin.PointedTrees
public import UltimateL.Basic.Suslin.TypeSemiscale

/-!
# No divergence of models of determinacy over a tree

Let `Q₁` and `Q₂` be models of ZF and AD, embedded in a model `M` of ZF and dependent choice for reals with the same reals. Suppose that `T` is a tree on `ω × κ` in
both models, and that the complement of `proj T κ` is not Suslin in `Q₁`. Then the sets of reals of one of the models are all in the other model.

* `ClR w`: the rows of the real `w` are closed under `jn` and contain all reals computed from them.
* `RfT T κ w s s'`: no strategy with a code in the rows of `w` wins the Wadge game of the types of `s` and `s'`, and a row of `w` is a witness for this.
* `AD.not_forall_rfP`: under AD, not every real is a row of a closed real `w` with `RfT T κ w s s'` for some `s`, `s'`. The proof is a game in which the players also play the real for which the
  least pair `(s, s')` is taken.
* `EndEmb.types_wadge`: let `U` be a model of ZF and dependent choice for reals, with the same reals as a model `W` of AD that contains `T`. The Wadge game of two types of `T` in `U` is
  determined in `U`.
* `no_divergence`: the theorem. `exists_rd_of_notMem`: if `C` is a set of reals of `Q₂` that is not in `Q₁`, every set of reals of `Q₁` is Wadge reducible to `C`, by a code in the common reals.

## References

* T. M. Wilson, *Contributions to descriptive inner model theory*, PhD thesis, University of California, Berkeley, 2012, Sections 3.2, 3.6 and 3.7.
* A. S. Kechris, W. H. Woodin, *Equivalence of partition properties and determinacy*, 1983.
-/

@[expose] public section

namespace SetModel

universe u v w

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {T κ C C' w s s' p x y z : V}

/-! ### Closed countable sets of reals -/

/-- The rows of `w` contain all reals that are computed from two of them. -/
def ClR (w : V) : Prop := ∀ a, a ∈ (omega : V) → ∀ b, b ∈ (omega : V) → ∀ t, t ∈ (omega : V) → ∃ c, c ∈ (omega : V) ∧ row c w = tvD (jn (row a w) (row b w)) t

@[defn] protected theorem DP.clR {f : (Fin n → V) → V} (hf : DT f) : DP fun c => ClR (f c) := by unfold SetModel.ClR; prove_def

theorem ClR.exists_row {a b : V} (h : ClR w) (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) (hx : Dg x (jn (row a w) (row b w))) : ∃ c, c ∈ (omega : V) ∧ row c w = x := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨c, hc, h1⟩ := h a ha b hb t ht
  exact ⟨c, hc, h1⟩

theorem dg_jn_left (hx : x ∈ Rl V) (hy : y ∈ Rl V) : Dg x (jn x y) := by simpa [evn_jn hx hy] using (Dg.refl (jn x y)).evn

theorem dg_jn_right (hx : x ∈ Rl V) (hy : y ∈ Rl V) : Dg y (jn x y) := by simpa [odd_jn hx hy] using (Dg.refl (jn x y)).odd

/-- For each code `d` of a continuous function in the rows of `w` there are rows of `w` against which `d` loses the Wadge game of the types of `s` and `s'`, as a strategy of the first and of the
second player. The strategy `d` receives the pair of the move of the opponent and `d`, and the first half of its answer counts. -/
def RfT (T κ w s s' : V) : Prop := ∀ a, a ∈ (omega : V) → IsCts (lam (Rl V) (cf (row a w))) →
  (∃ b, b ∈ (omega : V) ∧ (evn (cf (row a w) (jn (row b w) (row a w))) ∈ typ T κ s ↔ row b w ∈ typ T κ s')) ∧
    ∃ b, b ∈ (omega : V) ∧ ¬ (row b w ∈ typ T κ s ↔ evn (cf (row a w) (jn (row b w) (row a w))) ∈ typ T κ s')

@[defn] protected theorem DP.rfT {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => RfT (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.RfT; prove_def

/-- The real `z` is a row of a closed real that refutes the pair `p`. -/
def RfP (T κ z p : V) : Prop := ∃ w, w ∈ Rl V ∧ ClR w ∧ (∃ a, a ∈ (omega : V) ∧ row a w = z) ∧ RfT T κ w (pfst p) (psnd p)

@[defn] protected theorem DP.rfP {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => RfP (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.RfP; prove_def

/-! ### The game with the least refuted pair -/

/-- **Under AD, some real is in no closed countable set that refutes a pair of types.** -/
theorem AD.not_forall_rfP (h : AD V) (hκ : IsOrd κ) : ¬ ∀ z, z ∈ Rl V → ∃ p, p ∈ prod (FinSeq κ) (FinSeq κ) ∧ RfP T κ z p := fun hall => by
  have hκ' : IsOrd (κ ∪ omega) := hκ.union isOrd_omega
  have hω : (omega : V) ⊆ κ ∪ omega := fun a ha => mem_union.2 (.inr ha)
  have h1 : FinSeq κ ≼ᶜ κ ∪ omega := (leC_of_subset (FinSeq_mono fun a ha => mem_union.2 (.inl ha))).trans (FinSeq_leC_ord hκ' hω)
  obtain ⟨j, hj, hinj⟩ := (prod_leC h1 h1).trans (square_leC_ord hκ' hω)
  let P : V := prod (FinSeq κ) (FinSeq κ)
  let α : V → V := fun z => lst fun ξ => ∃ p, p ∈ P ∧ app j p = ξ ∧ RfP T κ z p
  have hα : ∀ z, z ∈ Rl V → ∃ p, p ∈ P ∧ app j p = α z ∧ RfP T κ z p := fun z hz => by
    obtain ⟨p, hp, h2⟩ := hall z hz
    exact (lst_spec (P := fun ξ => ∃ p, p ∈ P ∧ app j p = ξ ∧ RfP T κ z p) (hκ'.mem (hj.app_mem hp)) ⟨p, hp, rfl, h2⟩).2.1
  have hle : ∀ z p, p ∈ P → RfP T κ z p → α z ⊆ app j p := fun z p hp h2 =>
    lst_subset (P := fun ξ => ∃ p, p ∈ P ∧ app j p = ξ ∧ RfP T κ z p) (hκ'.mem (hj.app_mem hp)) ⟨p, hp, rfl, h2⟩
  have hmono : ∀ z z', z' ∈ Rl V → Dg z z' → α z ⊆ α z' := fun z z' hz' hzz => by
    obtain ⟨p, hp, h2, w, hw, h3, ⟨a, ha, rfl⟩, h4⟩ := hα z' hz'
    obtain ⟨c, hc, h5⟩ := h3.exists_row ha ha (hzz.trans (dg_jn_left (row_mem hw ha) (row_mem hw ha)))
    rw [← h2]
    exact hle z p hp ⟨w, hw, h3, ⟨c, hc, h5⟩, h4⟩
  -- the least pair of a real above `d` in a closed set for the least pair of `d`
  have heq : ∀ p w a b z, p ∈ P → w ∈ Rl V → ClR w → a ∈ (omega : V) → b ∈ (omega : V) → app j p = α (row a w) → RfT T κ w (pfst p) (psnd p) →
      Dg (row a w) z → Dg z (jn (row b w) (row a w)) → α z = app j p := fun p w a b z hp hw h3 ha hb h2 h4 h5 h6 => by
    obtain ⟨c, hc, rfl⟩ := h3.exists_row hb ha h6
    refine Subset.antisymm (hle _ p hp ⟨w, hw, h3, ⟨c, hc, rfl⟩, h4⟩) ?_
    rw [h2]; exact hmono _ _ (row_mem hw hc) h5
  -- the payoff set
  let A : V := sep (Rl V) fun v => ∃ p, p ∈ P ∧ app j p = α (jn (odd (evn v)) (odd (odd v))) ∧ ¬ (evn (evn v) ∈ typ T κ (pfst p) ↔ evn (odd v) ∈ typ T κ (psnd p))
  have hA : ∀ u v, u ∈ Rl V → v ∈ Rl V → (jn u v ∈ A ↔ ∃ p, p ∈ P ∧ app j p = α (jn (odd u) (odd v)) ∧ ¬ (evn u ∈ typ T κ (pfst p) ↔ evn v ∈ typ T κ (psnd p))) :=
    fun u v hu hv => by
      have h2 : jn u v ∈ A ↔ _ := mem_sep
      rw [h2, evn_jn hu hv, odd_jn hu hv]
      exact and_iff_right (jn_mem hu hv)
  rcases h.codes (A := A) fun v hv => ((mem_sep).1 hv).1 with ⟨d, hd, hcd, hwin⟩ | ⟨d, hd, hcd, hwin⟩ <;>
    obtain ⟨p, hp, h2, w, hw, h3, ⟨a, ha, rfl⟩, h4⟩ := hα d hd
  · obtain ⟨⟨b, hb, h5⟩, -⟩ := h4 a ha hcd.isCts
    have hbw := row_mem hw hb
    have hv := jn_mem hbw hd
    have hu := cf_mem hd hv
    have hdv := dg_jn_right hbw hd
    obtain ⟨p', hp', h8, h9⟩ := (hA _ _ hu hv).1 (hwin _ hv)
    rw [odd_jn hbw hd, heq p w a b _ hp hw h3 ha hb h2 h4 (dg_jn_right (odd_mem hu) hd) ((hdv.cf (.refl _)).odd.jn hdv)] at h8
    rw [evn_jn hbw hd] at h9
    obtain rfl := hinj _ _ hp' hp h8
    exact h9 h5
  · obtain ⟨-, b, hb, h5⟩ := h4 a ha hcd
    have hbw := row_mem hw hb
    have hv := jn_mem hbw hd
    have hu := cf_mem hd hv
    have hdv := dg_jn_right hbw hd
    refine hwin _ hv ((hA _ _ hv hu).2 ⟨p, hp, ?_, ?_⟩)
    · rw [odd_jn hbw hd, heq p w a b _ hp hw h3 ha hb h2 h4 (dg_jn_left hd (odd_mem hu)) (hdv.jn (hdv.cf (.refl _)).odd)]
    · rwa [evn_jn hbw hd]

/-! ### Refuted pairs from two types without winning strategies -/

/-- If the Wadge game of two types is not determined, every real is a row of a closed real that refutes a pair. -/
theorem DCon.forall_rfP (hD : DCon (Rl V)) (hC : IsType T κ C) (hC' : IsType T κ C') (h1 : ¬ ∃ f, IsCts f ∧ C = SetModel.pre (Rl V) f C')
    (h2 : ¬ ∃ f, IsCts f ∧ C' = SetModel.pre (Rl V) f (Rl V \ C)) (hz : z ∈ Rl V) : ∃ p, p ∈ prod (FinSeq κ) (FinSeq κ) ∧ RfP T κ z p := by
  have hCs : C ⊆ Rl V := let ⟨_, _, h⟩ := hC; h.1
  have hCs' : C' ⊆ Rl V := let ⟨_, _, h⟩ := hC'; h.1
  -- each code of a continuous function loses against some real
  have hg : ∀ d, d ∈ Rl V → IsCts (lam (Rl V) (cf d)) → IsCts (lam (Rl V) fun y => evn (cf d (jn y d))) := fun d hd hc =>
    isCts_comp (F := fun x => evn x) (G := fun y => cf d (jn y d)) isCts_evn (isCts_comp (F := cf d) (G := fun y => jn y d) hc (isCts_jn_left hd))
  let Wt : V → V → Prop := fun d y => (evn (cf d (jn (evn y) d)) ∈ C ↔ evn y ∈ C') ∧ ¬ (odd y ∈ C ↔ evn (cf d (jn (odd y) d)) ∈ C')
  have hWt : ∀ d, d ∈ Rl V → ∃ y, y ∈ Rl V ∧ (IsCts (lam (Rl V) (cf d)) → Wt d y) := fun d hd => by
    by_cases hc : IsCts (lam (Rl V) (cf d))
    swap; · exact ⟨d, hd, fun h => absurd h hc⟩
    have hm : ∀ y, y ∈ Rl V → evn (cf d (jn y d)) ∈ Rl V := fun y hy => evn_mem (cf_mem hd (jn_mem hy hd))
    obtain ⟨y, hy, h3⟩ : ∃ y, y ∈ Rl V ∧ (evn (cf d (jn y d)) ∈ C ↔ y ∈ C') := by
      by_contra hcon
      have hcon : ∀ y, y ∈ Rl V → ¬ (evn (cf d (jn y d)) ∈ C ↔ y ∈ C') := fun y hy h => hcon ⟨y, hy, h⟩
      refine h2 ⟨_, hg d hd hc, SetModel.ext fun y => ?_⟩
      rw [mem_pre]
      constructor
      · intro hy
        have hy' := hCs' y hy
        rw [app_lam hy', mem_sdiff]
        exact ⟨hy', hm y hy', fun h => hcon y hy' (iff_of_true h hy)⟩
      · rintro ⟨hy, h4⟩
        rw [app_lam hy, mem_sdiff] at h4
        exact by_contra fun h5 => hcon y hy (iff_of_false h4.2 h5)
    obtain ⟨x, hx, h4⟩ : ∃ x, x ∈ Rl V ∧ ¬ (x ∈ C ↔ evn (cf d (jn x d)) ∈ C') := by
      by_contra hcon
      have hcon : ∀ x, x ∈ Rl V → (x ∈ C ↔ evn (cf d (jn x d)) ∈ C') := fun x hx => by_contra fun h => hcon ⟨x, hx, h⟩
      refine h1 ⟨_, hg d hd hc, SetModel.ext fun x => ?_⟩
      rw [mem_pre]
      constructor
      · exact fun hx => ⟨hCs x hx, by rw [app_lam (hCs x hx)]; exact (hcon x (hCs x hx)).1 hx⟩
      · rintro ⟨hx, h5⟩
        rw [app_lam hx] at h5
        exact (hcon x hx).2 h5
    refine ⟨jn y x, jn_mem hy hx, fun _ => ?_⟩
    change (evn (cf d (jn (evn (jn y x)) d)) ∈ C ↔ evn (jn y x) ∈ C') ∧ ¬ (odd (jn y x) ∈ C ↔ evn (cf d (jn (odd (jn y x)) d)) ∈ C')
    rw [evn_jn hy hx, odd_jn hy hx]; exact ⟨h3, h4⟩
  -- a sequence of reals with witnesses
  have hstep : ∀ r, r ∈ Rl V → ∃ r', r' ∈ Rl V ∧ (Dg r r' ∧ ∀ t, t ∈ (omega : V) → IsCts (lam (Rl V) (cf (tvD r t))) → ∃ y, Dg y r' ∧ Wt (tvD r t) y) := fun r hr => by
    obtain ⟨f, hf, h3⟩ := hD.ccRl.exists_seq (P := fun t y => IsCts (lam (Rl V) (cf (tvD r t))) → Wt (tvD r t) y) fun t ht => hWt _ (tvD_mem hr ht)
    obtain ⟨b, hb, h4⟩ := isDegree_Dg.exists_bound hf
    exact ⟨jn r b, jn_mem hr hb, dg_jn_left hr hb, fun t ht hc => ⟨app f t, (h4 t ht).trans (dg_jn_right hr hb), h3 t ht hc⟩⟩
  obtain ⟨f, hf, hf0, hf1⟩ := hD.exists_seq hz hstep
  have hfm := fun m hm => hf.app_mem (a := m) hm
  have hmono : ∀ N, N ∈ (omega : V) → ∀ m, m ∈ (omega : V) → m ⊆ N → Dg (app f m) (app f N) := fun N hN => by
    refine omega_induction (P := fun N => ∀ m, m ∈ (omega : V) → m ⊆ N → Dg (app f m) (app f N)) (by prove_def) (fun m _ h => ?_) (fun N hN ih m hm h => ?_) hN
    · rw [show m = ∅ from eq_empty_iff.2 fun a ha => by simpa using h a ha]; exact .refl _
    · rcases (isOrd_of_mem_omega hN).mem_or_subset (isOrd_of_mem_omega hm) with h3 | h3
      · rw [show m = succ N from Subset.antisymm h (succ_subset_of_mem hm h3)]; exact .refl _
      · exact (ih m hm h3).trans (hf1 N hN).1
  -- the real that lists the reals below some member of the sequence
  obtain ⟨w, hw, hrow⟩ := exists_row (f := lam omega fun j => tvD (app f (prl j)) (prr j)) ((isFn_lam _).isFunc fun j hj => by
    rw [app_lam hj]; exact tvD_mem (hfm _ (prl_mem_omega j)) (prr_mem_omega j))
  have hr1 : ∀ j, j ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ Dg (row j w) (app f m) := fun j hj =>
    ⟨prl j, prl_mem_omega j, prr j, prr_mem_omega j, by rw [hrow j hj, app_lam hj]⟩
  have hr2 : ∀ x m, m ∈ (omega : V) → Dg x (app f m) → ∃ j, j ∈ (omega : V) ∧ row j w = x := fun x m hm ⟨t, ht, h3⟩ =>
    ⟨pr m t, pr_mem hm ht, by rw [hrow _ (pr_mem hm ht), app_lam (pr_mem hm ht), prl_pr hm ht, prr_pr hm ht, h3]⟩
  have hrm : ∀ j, j ∈ (omega : V) → row j w ∈ Rl V := fun j hj => row_mem hw hj
  have hcl : ClR w := fun a ha b hb t ht => by
    obtain ⟨m, hm, h3⟩ := hr1 a ha
    obtain ⟨m', hm', h4⟩ := hr1 b hb
    obtain ⟨N, hN, h5, h6⟩ := exists_omega_max hm hm'
    exact hr2 _ N hN (Dg.trans ⟨t, ht, rfl⟩ ((h3.trans (hmono N hN m hm h5)).jn (h4.trans (hmono N hN m' hm' ((isOrd_of_mem_omega hN).1 _ h6)))))
  obtain ⟨_, _, hC⟩ := hC
  obtain ⟨_, _, hC'⟩ := hC'
  obtain ⟨s, hs, -, h3⟩ := hC.exists_on (S := omega) (.refl _) (F := fun j => row j w) hrm
  obtain ⟨s', hs', -, h4⟩ := hC'.exists_on (S := omega) (.refl _) (F := fun j => row j w) hrm
  refine ⟨opair s s', opair_mem_prod.2 ⟨hs, hs'⟩, w, hw, hcl, hr2 z ∅ empty_mem_omega (hf0 ▸ .refl _), ?_⟩
  rw [pfst_opair, psnd_opair]
  intro a ha hc
  obtain ⟨m, hm, t, ht, h5⟩ := hr1 a ha
  have hm' := succ_mem_omega hm
  obtain ⟨y, hy, h6, h7⟩ := (hf1 m hm).2 t ht (h5 ▸ hc)
  rw [← h5] at h6 h7
  have h8 : Dg (row a w) (app f (succ m)) := Dg.trans ⟨t, ht, h5⟩ (hf1 m hm).1
  have h9 : ∀ x, Dg x (app f (succ m)) → ∃ b, b ∈ (omega : V) ∧ row b w = x ∧ ∃ c, c ∈ (omega : V) ∧ row c w = evn (cf (row a w) (jn x (row a w))) := fun x hx =>
    let ⟨b, hb, h10⟩ := hr2 x _ hm' hx
    ⟨b, hb, h10, hr2 _ _ hm' (h8.cf (hx.jn h8)).evn⟩
  obtain ⟨b, hb, h10, c, hc, h11⟩ := h9 _ hy.evn
  obtain ⟨b', hb', h12, c', hc', h13⟩ := h9 _ hy.odd
  refine ⟨⟨b, hb, ?_⟩, b', hb', ?_⟩
  · rw [h10, ← h11, ← h10, ← h3 c hc, ← h4 b hb, h10, h11]; exact h6
  · rw [h12, ← h13, ← h12, ← h3 b' hb', ← h4 c' hc', h12, h13]; exact h7

/-- The limit condition concerns the terms of the sequence only. -/
theorem IsTSq.congr {F F' : V} (h : IsTSq T κ F) (he : ∀ i, i ∈ (omega : V) → app F' i = app F i) : IsTSq T κ F' := by
  refine ⟨fun i hi => by rw [he i hi]; exact h.1 i hi, fun z hz x hx h1 h2 h3 => h.2 z hz x hx h1 h2 fun i hi => ?_⟩
  rw [← he i hi]; exact h3 i hi

end ZF

/-! ### Determinacy for types -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {T κ w s s' z p d : W} {C C' : U}

theorem isCts_cf_iff (hR : e (Rl W) = Rl U) : IsCts (lam (Rl U) (cf (e d))) ↔ IsCts (lam (Rl W) (cf d)) := by
  rw [← e.isCts_iff hR, e.map_lam (F' := cf (e d)) fun x _ => e.map_cf d x, hR]

theorem clR_iff : ClR (e w) ↔ ClR w := by
  rw [ClR, ClR, ← e.map_omega]
  simp only [e.forall_mem, e.exists_mem, ← e.map_row, ← e.map_jn_all, ← e.map_tvD, e.eq_iff]

theorem rfT_iff (hR : e (Rl W) = Rl U) (hκ : IsOrd κ) (hT : IsTreeOn T κ) : RfT (e T) (e κ) (e w) (e s) (e s') ↔ RfT T κ w s s' := by
  rw [RfT, RfT, ← e.map_omega]
  simp only [e.forall_mem, e.exists_mem, ← e.map_row, ← e.map_jn_all, ← e.map_cf, ← e.map_evn, ← e.map_typ hR hκ hT, e.mem_iff, e.isCts_cf_iff hR]

theorem rfP_iff (hR : e (Rl W) = Rl U) (hκ : IsOrd κ) (hT : IsTreeOn T κ) : RfP (e T) (e κ) (e z) (e p) ↔ RfP T κ z p := by
  rw [RfP, RfP, ← e.map_omega, ← hR]
  simp only [e.exists_mem, ← e.map_row, e.eq_iff, e.clR_iff, ← e.map_pfst, ← e.map_psnd, e.rfT_iff hR hκ hT]

/-- **The Wadge game of two types is determined** in a model of dependent choice for reals, if a model of AD with the same reals contains the tree: `C` is a continuous preimage of `C'`, or `C'` is
a continuous preimage of the complement of `C`. -/
theorem types_wadge (hR : e (Rl W) = Rl U) (h : AD W) (hD : DCon (Rl U)) (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hC : IsType (e T) (e κ) C) (hC' : IsType (e T) (e κ) C') :
    (∃ f, IsCts f ∧ C = SetModel.pre (Rl U) f C') ∨ ∃ f, IsCts f ∧ C' = SetModel.pre (Rl U) f (Rl U \ C) := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  refine h.not_forall_rfP hκ (T := T) fun z hz => ?_
  have h3 := hD.forall_rfP hC hC' h1 h2 (hR ▸ e.mem_iff.2 hz : e z ∈ Rl U)
  rw [← e.map_FinSeq, ← e.map_prod, e.exists_mem] at h3
  obtain ⟨p, hp, h3⟩ := h3
  exact ⟨p, hp, (e.rfP_iff hR hκ hT).1 h3⟩

/-- A set of reals that is Wadge reducible to a set of the inner model is in the inner model. -/
theorem exists_eq_of_wLe (hR : e (Rl W) = Rl U) {A : W} {B : U} (h : WLe B (e A)) : ∃ B', B' ⊆ Rl W ∧ B = e B' := by
  obtain ⟨c, hc, -, rfl⟩ := h.exists_rd
  rw [← hR] at hc
  obtain ⟨c, -, rfl⟩ := e.mem_map.1 hc
  exact ⟨rd A c, rd_subset A c, (e.map_rd hR A c).symm⟩

/-- Dependent choice for reals passes to an inner model with the same reals. -/
theorem dcon_Rl_of_eq (hR : e (Rl W) = Rl U) (hD : DCon (Rl U)) : DCon (Rl W) := e.dcon_Rl (fun x hx => by
  rw [← hR] at hx
  obtain ⟨y, -, h⟩ := e.mem_map.1 hx
  exact ⟨y, h.symm⟩) hD

end EndEmb

/-! ### The theorem -/

section Models

variable {Q₁ : Type u} {Q₂ : Type v} {M : Type w} [L.Structure Q₁] [L.Structure Q₂] [L.Structure M] [IsZF Q₁] [IsZF Q₂] [IsZF M]

/-- **No divergence over a tree whose projection has a complement that is not Suslin.** -/
theorem no_divergence (e₁ : EndEmb Q₁ M) (e₂ : EndEmb Q₂ M) (r₁ : e₁ (Rl Q₁) = Rl M) (r₂ : e₂ (Rl Q₂) = Rl M) (h₁ : AD Q₁) (h₂ : AD Q₂) (d : DCon (Rl M))
    {T₁ κ₁ : Q₁} {T₂ κ₂ : Q₂} (hT : e₂ T₂ = e₁ T₁) (hκ : e₂ κ₂ = e₁ κ₁) (hκ₁ : IsOrd κ₁) (hT₁ : IsTreeOn T₁ κ₁) (hs : ¬ IsSuslin (Rl Q₁ \ proj T₁ κ₁)) :
    (∀ E, E ⊆ Rl Q₁ → ∃ E', E' ⊆ Rl Q₂ ∧ e₂ E' = e₁ E) ∨ ∀ E, E ⊆ Rl Q₂ → ∃ E', E' ⊆ Rl Q₁ ∧ e₁ E' = e₂ E := by
  have d₁ : DCon (Rl Q₁) := e₁.dcon_Rl_of_eq r₁ d
  have d₂ : DCon (Rl Q₂) := e₂.dcon_Rl_of_eq r₂ d
  refine or_iff_not_imp_left.2 fun hn Z hZ => ?_
  obtain ⟨E, hE, hn⟩ : ∃ E, E ⊆ Rl Q₁ ∧ ∀ E', E' ⊆ Rl Q₂ → e₂ E' ≠ e₁ E := by
    by_contra hcon
    exact hn fun E hE => by_contra fun h => hcon ⟨E, hE, fun E' hE' he => h ⟨E', hE', he⟩⟩
  have hκ₂ : IsOrd κ₂ := e₂.isOrd_iff.1 (hκ ▸ e₁.isOrd_iff.2 hκ₁)
  have hT₂ : IsTreeOn T₂ κ₂ := e₂.isTreeOn_iff.1 (by rw [hT, hκ]; exact e₁.isTreeOn_iff.2 hT₁)
  -- a type that is not in the second model
  obtain ⟨C₀, hC₀, hEC⟩ := h₁.exists_wLe_isType d₁ hκ₁ hT₁ hs hE
  have hn₀ : ∀ C, ¬ WLe (e₁ C₀) (e₂ C) := fun C h =>
    let ⟨E', hE', h3⟩ := e₂.exists_eq_of_wLe r₂ (((e₁.wLe_iff r₁).2 hEC).trans h); hn E' hE' h3.symm
  have hM : IsType (e₂ T₂) (e₂ κ₂) (e₁ C₀) := by rw [hT, hκ]; exact (e₁.isType_iff r₁ hκ₁ hT₁).2 hC₀
  -- the types of the second model are below it
  have hle : ∀ C, IsType T₂ κ₂ C → WLe (e₂ C) (e₁ C₀) := fun C hC =>
    (e₂.types_wadge r₂ h₂ d hκ₂ hT₂ hM ((e₂.isType_iff r₂ hκ₂ hT₂).2 hC)).elim (fun ⟨f, hf, h⟩ => absurd ⟨f, hf, .inl h⟩ (hn₀ C)) fun ⟨f, hf, h⟩ => ⟨f, hf, .inr h⟩
  by_contra hcon
  have hcon : ∀ C, IsType T₂ κ₂ C → ¬ WLe Z C := fun C hC h =>
    let ⟨E', hE', h3⟩ := e₁.exists_eq_of_wLe r₁ (((e₂.wLe_iff r₂).2 h).trans (hle C hC)); hcon ⟨E', hE', h3.symm⟩
  -- a semiscale in the second model
  obtain ⟨F, hF, -⟩ := h₂.exists_isTSq_of_not_wLe d₂ hκ₂ hT₂ hZ hcon
  have hF' := (e₂.isTSq_iff r₂ hκ₂ hT₂).2 hF
  -- it is in the first model
  obtain ⟨f, hf, h3⟩ := d.ccRl.exists_seq (P := fun i c => app (e₂ F) i = rd (e₁ C₀) c) fun i hi => by
    rw [← e₂.map_omega] at hi
    obtain ⟨i, hi', rfl⟩ := e₂.mem_map.1 hi
    obtain ⟨c, hc, -, h4⟩ := (hle _ (hF.1 i hi')).exists_rd
    exact ⟨c, hc, by rw [← e₂.map_app]; exact h4⟩
  obtain ⟨r, hr, h4⟩ := exists_row hf
  rw [← r₁] at hr
  obtain ⟨r, -, rfl⟩ := e₁.mem_map.1 hr
  have h5 : IsTSq (e₁ T₁) (e₁ κ₁) (e₁ (lam omega fun i => rd C₀ (row i r))) := by
    rw [← hT, ← hκ]
    refine hF'.congr fun i hi => ?_
    rw [e₁.map_lam (F' := fun i => rd (e₁ C₀) (row i (e₁ r))) fun i _ => by rw [e₁.map_rd r₁, e₁.map_row], e₁.map_omega, app_lam hi, h4 i hi, h3 i hi]
  exact hs (((e₁.isTSq_iff r₁ hκ₁ hT₁).1 h5).isSuslin hκ₁ hT₁ d₁)

/-- If a set `C` of reals of the second model is not in the first model, every set of reals of the first model is Wadge reducible to `C`, by a code in the common reals. -/
theorem exists_rd_of_notMem (e₁ : EndEmb Q₁ M) (e₂ : EndEmb Q₂ M) (r₁ : e₁ (Rl Q₁) = Rl M) (r₂ : e₂ (Rl Q₂) = Rl M) (h₁ : AD Q₁) (h₂ : AD Q₂) (d : DCon (Rl M))
    {T₁ κ₁ : Q₁} {T₂ κ₂ : Q₂} (hT : e₂ T₂ = e₁ T₁) (hκ : e₂ κ₂ = e₁ κ₁) (hκ₁ : IsOrd κ₁) (hT₁ : IsTreeOn T₁ κ₁) (hs : ¬ IsSuslin (Rl Q₁ \ proj T₁ κ₁))
    {C : Q₂} (hC : C ⊆ Rl Q₂) (hn : ∀ C' : Q₁, e₁ C' ≠ e₂ C) {E : Q₁} (hE : E ⊆ Rl Q₁) :
    ∃ r, r ∈ Rl M ∧ IsCts (lam (Rl M) (cf (odd r))) ∧ e₁ E = rd (e₂ C) r := by
  rcases no_divergence e₁ e₂ r₁ r₂ h₁ h₂ d hT hκ hκ₁ hT₁ hs with h | h
  swap; · obtain ⟨E', -, h⟩ := h C hC; exact absurd h (hn E')
  obtain ⟨E', hE', h3⟩ := h E hE
  rcases h₂.wLe_total hE' hC with h4 | h4
  · rw [← h3]; exact ((e₂.wLe_iff r₂).2 h4).exists_rd
  · have h5 := (e₂.wLe_iff r₂).2 h4
    rw [h3] at h5
    obtain ⟨E'', -, h6⟩ := e₁.exists_eq_of_wLe r₁ h5
    exact absurd h6.symm (hn E'')

end Models

end SetModel
