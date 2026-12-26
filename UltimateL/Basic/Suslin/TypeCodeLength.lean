module

public import UltimateL.Basic.Suslin.CodedRelations
public import UltimateL.Basic.Suslin.CodesOfTypes
public import UltimateL.Basic.Suslin.GoodClasses
public import UltimateL.Basic.Suslin.GoodTreeDefs
public import UltimateL.Basic.Suslin.TraceList

/-!
# The length of the code for types

Let `T` be a tree on `ω × κ`, and let `tcS T κ` be the code whose nodes code the types of the finite sequences of elements of `κ`, on the ordinal `tcL T κ`.

* `AD.rkU_mem_supNm`: if a pointclass `Γ` that is closed under complements contains a prewellorder of length `κ`, then it contains one whose length is the ordinal `rkU T κ` of the ranks of
  finite sequences in the trees over the reals outside the projection of `T`, unless there are no such reals.
* `AD.tcL_mem_supNm`: it also contains a prewellorder of length `tcL T κ`.
* `EndEmb.map_tcS`, `EndEmb.map_tcL`: the code and its ordinal are the same in two models with the same reals.

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 11.
-/

@[expose] public section

namespace SetModel

universe u v

section Length

variable {V : Type u} [L.Structure V] [IsZF V] {Γ T κ l μ : V}

/-- An ordinal with at most the size of an element of `supNm Γ` is an element of `supNm Γ`. -/
theorem AD.mem_supNm_of_leC (h : AD V) (hΓ : IsSdPtCl Γ) (hl : IsOrd l) (hμ : μ ∈ supNm Γ) (hi : l ≼ᶜ μ) : l ∈ supNm Γ :=
  (hl.mem_or_subset (isOrd_supNm Γ)).resolve_right fun h1 =>
    (h.isCard_supNm hΓ).2 μ hμ ((leC_of_subset h1).trans hi)

/-- The length of the code `tcS T κ` has at most the size of `max(rkU T κ, κ)`. -/
theorem tcL_leC (hκ : IsOrd κ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) : tcL T κ ≼ᶜ rkU T κ ∪ κ := by
  have hm : IsOrd (rkU T κ ∪ κ) := (isOrd_rkU hκ hT).union hκ
  have h1 : κ ⊆ rkU T κ ∪ κ := fun z hz => mem_union.2 (.inr hz)
  have h2 : (omega : V) ⊆ rkU T κ ∪ κ := fun z hz => h1 z (hω z hz)
  have hsq := square_leC_ord hm h2
  have h3 : FinSeq κ ≼ᶜ rkU T κ ∪ κ := (FinSeq_leC_ord hκ hω).trans (leC_of_subset h1)
  have h4 : succ (rkU T κ) ≼ᶜ rkU T κ ∪ κ := (leC_of_subset fun z hz => (mem_succ.1 hz).elim (fun h => mem_succ.2 (.inl (mem_union.2 (.inl h)))) fun h => by
    subst h
    exact mem_succ.2 (((isOrd_rkU hκ hT).mem_or_subset hκ).imp (fun h => mem_union.2 (.inr h)) fun h => SetModel.ext fun z => by
      rw [mem_union]; exact ⟨.inl, fun h1 => h1.elim id (h z)⟩)).trans
    ((succ_leC_square (h2 _ empty_mem_omega) (h2 _ (succ_mem_omega empty_mem_omega))).trans hsq)
  have h5 : tcN T κ ≼ᶜ rkU T κ ∪ κ := (prod_leC h4 ((prod_leC (leC_of_subset fun z hz => h2 _ (mem_omega_subset (num_mem_omega 11) _ hz))
    ((prod_leC h3 h3).trans hsq)).trans hsq)).trans hsq
  -- the nodes of the code: the numbers, and the images of the elements of `tcN T κ`
  have h6 : repl (tcN T κ) (xn omega (tcR T κ) (tcN T κ)) ≼ᶜ rkU T κ ∪ κ := (repl_leC_of_leC_ord hm h5).trans h5
  obtain ⟨f, hf, hfi⟩ := h6
  have h7 : ∀ {i}, i ∈ tcL T κ → i ∉ (omega : V) → i ∈ repl (tcN T κ) (xn omega (tcR T κ) (tcN T κ)) := fun hi h0 => by
    obtain ⟨p, hp, rfl⟩ := ((mem_xl_iff isOrd_omega (isWellOn_tcR hκ hT)).1 hi).resolve_left h0
    exact mem_repl_of_mem hp
  classical
  refine (leC_of (F := fun i => if i ∈ (omega : V) then opair ∅ i else opair (succ ∅) (app f i)) (fun i hi => ?_) fun i j hi hj h => ?_).trans hsq
  · split_ifs with h0
    · exact opair_mem_prod.2 ⟨h2 _ empty_mem_omega, h2 _ h0⟩
    · exact opair_mem_prod.2 ⟨h2 _ (succ_mem_omega empty_mem_omega), hf.app_mem (h7 hi h0)⟩
  · split_ifs at h with h0 h0' h0'
    · exact (opair_inj.1 h).2
    · exact (succ_ne_empty _ (opair_inj.1 h).1.symm).elim
    · exact (succ_ne_empty _ (opair_inj.1 h).1).elim
    · exact hfi _ _ (h7 hi h0) (h7 hj h0') (opair_inj.1 h).2

/-- **The ranks of a tree on the length of a prewellorder in the pointclass** form an ordinal below the supremum of the lengths. -/
theorem AD.rkU_mem_supNm (h : AD V) (hΓ : IsSdPtCl Γ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hκΓ : κ ∈ supNm Γ) : rkU T κ ∈ supNm Γ := by
  have hκ : IsOrd κ := (isOrd_supNm Γ).mem hκΓ
  by_cases h0 : rkU T κ = ∅
  · rw [h0]; exact (isOrd_supNm Γ).trans empty_mem_omega (omega_mem_supNm hΓ.toIsPtCl)
  obtain ⟨g, hg, hR⟩ := (hasNm_iff hΓ fun h1 => notMem_empty ∅ (h1 ▸ hω _ empty_mem_omega)).2 hκΓ
  have hC : IsCdn Γ g κ := ⟨h, hΓ, hg, hR, hω⟩
  obtain ⟨k, hk⟩ := exists_mapsOnto (hC.leC_finSeq (.refl κ)) ⟨∅, empty_mem_FinSeq κ⟩
  let X : V := sep (Rl V) fun v => evn v ∉ proj T κ
  have hX : ∀ {v}, v ∈ X ↔ v ∈ Rl V ∧ evn v ∉ proj T κ := mem_sep
  have h1 : ∀ {v}, v ∈ X → app (lam X fun v => app (trk T κ (evn v)) (app k (app g (odd v)))) v = app (trk T κ (evn v)) (app k (app g (odd v))) := fun hv => app_lam hv
  have h2 : ∀ {v}, v ∈ Rl V → app k (app g (odd v)) ∈ FinSeq κ := fun hv => hk.1 _ (hC.app_mem (odd_mem hv))
  have hΓ' := hC.isPtCl
  refine (HasNm.of_isNm hΓ (fun v hv => (hX.1 hv).1) (g := lam X fun v => app (trk T κ (evn v)) (app k (app g (odd v)))) ⟨isOrd_rkU hκ hT, (isFn_lam _).isFunc fun v hv => ?_, fun γ hγ => ?_⟩ h0
    (InP.sep_mem hΓ' ?_)).mem_supNm hΓ'
  · rw [h1 hv]; exact mem_rkU.2 ⟨_, _, evn_mem (hX.1 hv).1, (hX.1 hv).2, h2 (hX.1 hv).1, rfl⟩
  · obtain ⟨x, t, hx, hxp, ht, rfl⟩ := mem_rkU.1 hγ
    obtain ⟨β, hβ, rfl⟩ := hk.2 t ht
    obtain ⟨b, hb, rfl⟩ := hg.2.2 β hβ
    have hv : jn x b ∈ X := hX.2 ⟨jn_mem hx hb, by rwa [evn_jn hx hb]⟩
    exact ⟨_, hv, by rw [h1 hv, evn_jn hx hb, odd_jn hx hb]⟩
  · refine (hC.trk_subset hκ (.refl _) hT (x := fun w => evn (evn w)) (y := fun w => evn (odd w)) (r := fun w => app k (app g (odd (evn w)))) (t := fun w => app k (app g (odd (odd w))))
      (by prove_inp) (by prove_inp) (by prove_inp) (by prove_inp)).congr fun w hw => ?_
    have h3 := evn_mem hw
    have h4 := odd_mem hw
    constructor
    · rintro ⟨h5, h6, h7⟩
      rw [h1 h5, h1 h6] at h7
      exact ⟨⟨(hX.1 h5).2, (hX.1 h6).2, h2 h3, h2 h4⟩, h7⟩
    · rintro ⟨⟨h5, h6, -, -⟩, h7⟩
      have h5' := hX.2 ⟨h3, h5⟩
      have h6' := hX.2 ⟨h4, h6⟩
      exact ⟨h5', h6', by rwa [h1 h5', h1 h6']⟩

/-- **The length of the code for types**: a pointclass that is closed under complements and contains a prewellorder of length `κ` contains one of length `tcL T κ`. -/
theorem AD.tcL_mem_supNm (h : AD V) (hΓ : IsSdPtCl Γ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hκΓ : κ ∈ supNm Γ) : tcL T κ ∈ supNm Γ := by
  have hκ : IsOrd κ := (isOrd_supNm Γ).mem hκΓ
  exact h.mem_supNm_of_leC hΓ (isCode_tcS hκ hT).isOrd ((isOrd_supNm Γ).union_mem (h.rkU_mem_supNm hΓ hω hT hκΓ) hκΓ) (tcL_leC hκ hω hT)

theorem AD.exists_isNmIn_tcL (h : AD V) (hΓ : IsSdPtCl Γ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hκΓ : κ ∈ supNm Γ) : ∃ π, IsNmIn Γ (Rl V) π (tcL T κ) := by
  have h1 : ∅ ∈ tcL T κ := (isCode_tcS ((isOrd_supNm Γ).mem hκΓ) hT).omega_subset _ empty_mem_omega
  exact ((hasNm_iff hΓ fun h0 => notMem_empty ∅ (by rwa [h0] at h1)).2 (h.tcL_mem_supNm hΓ hω hT hκΓ)).exists_isNmIn hΓ

end Length

/-! ### The code in two models with the same reals -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {T κ l R N S K C p : W}

theorem map_addN (m k : W) : e (addN m k) = addN (e m) (e k) := by
  refine e.map_recV (H' := fun k g => e m ∪ bigU k fun j => succ (app g j)) (fun k g _ => ?_) k
  rw [e.map_union, e.map_bigU (F' := fun j => succ (app (e g) j)) fun j _ => by rw [e.map_succ, e.map_app]]

theorem map_xn (l : W) (hR : IsWellOn R N) (p : W) : e (xn l R N p) = xn (e l) (e R) (e N) (e p) := by
  rw [xn, e.map_addN, e.map_app, e.map_wrk_of_isWellOn hR, xn]

theorem map_xl (l : W) (hR : IsWellOn R N) : e (xl l R N) = xl (e l) (e R) (e N) := by
  rw [xl, e.map_addN, e.map_ran, e.map_wrk_of_isWellOn hR, xl]

open Classical in
theorem map_xC (hR : IsWellOn R N) : e (xC S l R N K C) = xC (e S) (e l) (e R) (e N) (e K) (e C) := by
  rw [xC, xC, ← e.map_xl l hR]
  refine e.map_lam fun i hi => ?_
  by_cases h : i ∈ l
  · rw [ite_eq_left h, ite_eq_left (e.mem_iff.2 h), e.map_app]
  · rw [ite_eq_right h, ite_eq_right fun h1 => h (e.mem_iff.1 h1)]
    refine e.map_sep fun j _ => ?_
    rw [e.exists_mem]
    refine exists_congr fun p => and_congr_right fun _ => ?_
    rw [← e.map_xn l hR, e.eq_iff, e.mem_iff, ← e.map_opair, e.mem_iff, e.exists_mem]
    refine and_congr_right fun _ => or_congr_right (exists_congr fun q => and_congr_right fun _ => ?_)
    rw [← e.map_xn l hR, e.eq_iff, ← e.map_opair, e.mem_iff]

theorem map_atC : e (atC W) = atC U := by
  rw [atC, atC, ← e.map_omega]; exact e.map_lam fun _ _ => e.map_empty

theorem map_rkU (hR : e (Rl W) = Rl U) (hκ : IsOrd κ) (hT : IsTreeOn T κ) : e (rkU T κ) = rkU (e T) (e κ) := by
  rw [rkU, rkU, ← e.map_proj hR hT hκ, ← hR, ← e.map_sdiff, ← e.map_FinSeq, ← e.map_prod]
  refine e.map_repl fun p hp => ?_
  obtain ⟨x, t, hx, -, rfl⟩ := mem_prod.1 hp
  obtain ⟨hx, hxp⟩ := mem_sdiff.1 hx
  rw [← e.map_pfst, ← e.map_psnd, pfst_opair, psnd_opair, e.map_app, e.map_trk hκ hT hx hxp]

theorem map_tcN (hR : e (Rl W) = Rl U) (hκ : IsOrd κ) (hT : IsTreeOn T κ) : e (tcN T κ) = tcN (e T) (e κ) := by
  simp only [tcN, e.map_prod, e.map_succ, e.map_rkU hR hκ hT, e.map_num, e.map_FinSeq]

theorem map_tcR (hR : e (Rl W) = Rl U) (hκ : IsOrd κ) (hT : IsTreeOn T κ) : e (tcR T κ) = tcR (e T) (e κ) := by
  simp only [tcR, e.map_lexR, e.map_memR, e.map_seqR, e.map_prod, e.map_succ, e.map_rkU hR hκ hT, e.map_num, e.map_FinSeq]

open Classical in
theorem map_poS (w k : W) : e (poS w k) = poS (e w) (e k) := by
  by_cases h : w = ∅
  · rw [poS, poS, ite_eq_left h, ite_eq_left (by rw [h, e.map_empty])]; simp only [e.map_succ, e.map_dbl]
  · rw [poS, poS, ite_eq_right h, ite_eq_right fun h1 => h (e.eq_iff.1 (h1.trans e.map_empty.symm))]; simp only [e.map_succ, e.map_dbl]

theorem eq_num_iff {j : W} (k : ℕ) : e j = num k ↔ j = num k := by rw [← e.map_num, e.eq_iff]

theorem tcK_iff {j t w k : W} : TcK (e j) (e t) (e w) (e k) ↔ TcK j t w k := by
  have h1 : ∀ {j t w k : W}, TcK j t w k → TcK (e j) (e t) (e w) (e k) := by
    rintro j t w k (⟨rfl, i, m, hi, hm, h, rfl⟩ | ⟨h, ⟨m, hm, h1, rfl⟩ | ⟨m, hm, h1, rfl⟩ | ⟨m, hm, h1, rfl⟩⟩)
    · exact .inl ⟨e.map_num 0, e i, e m, by rwa [← e.map_dom, e.mem_iff], by rwa [← e.map_omega, e.mem_iff], by rwa [← e.map_app, Ne, e.eq_iff], by rw [e.map_pr, e.map_poS]⟩
    · exact .inr ⟨by simpa only [e.eq_num_iff] using h, .inl ⟨e m, by rwa [← e.map_omega, e.mem_iff], by simpa only [e.eq_num_iff] using h1, by rw [e.map_pr, e.map_num]⟩⟩
    · exact .inr ⟨by simpa only [e.eq_num_iff] using h, .inr (.inl ⟨e m, by rwa [← e.map_omega, e.mem_iff], by rwa [← e.map_dom, Ne, e.eq_iff], by rw [e.map_pr, e.map_num]⟩)⟩
    · exact .inr ⟨by simpa only [e.eq_num_iff] using h, .inr (.inr ⟨e m, by rwa [← e.map_omega, e.mem_iff], by rwa [← e.map_dom, Ne, e.eq_iff], by rw [e.map_pr, e.map_num]⟩)⟩
  refine ⟨?_, h1⟩
  have h2 : ∀ {m : U}, m ∈ (omega : U) → ∃ m', m' ∈ (omega : W) ∧ m = e m' := fun hm => e.mem_map.1 (by rwa [e.map_omega])
  rintro (⟨h, i, m, hi, hm, h1, h3⟩ | ⟨h, ⟨m, hm, h1, h3⟩ | ⟨m, hm, h1, h3⟩ | ⟨m, hm, h1, h3⟩⟩)
  · rw [← e.map_dom] at hi
    obtain ⟨i, hi', rfl⟩ := e.mem_map.1 hi
    obtain ⟨m, hm', rfl⟩ := h2 hm
    exact .inl ⟨(e.eq_num_iff 0).1 h, i, m, hi', hm', by rwa [← e.map_app, Ne, e.eq_iff] at h1, by rwa [← e.map_poS, ← e.map_pr, e.eq_iff] at h3⟩
  · obtain ⟨m, hm', rfl⟩ := h2 hm
    exact .inr ⟨by simpa only [e.eq_num_iff] using h, .inl ⟨m, hm', by simpa only [e.eq_num_iff] using h1, by rwa [← e.map_num 0, ← e.map_pr, e.eq_iff] at h3⟩⟩
  · obtain ⟨m, hm', rfl⟩ := h2 hm
    exact .inr ⟨by simpa only [e.eq_num_iff] using h, .inr (.inl ⟨m, hm', by rwa [← e.map_dom, Ne, e.eq_iff] at h1, by rwa [← e.map_num 1, ← e.map_pr, e.eq_iff] at h3⟩)⟩
  · obtain ⟨m, hm', rfl⟩ := h2 hm
    exact .inr ⟨by simpa only [e.eq_num_iff] using h, .inr (.inr ⟨m, hm', by rwa [← e.map_dom, Ne, e.eq_iff] at h1, by rwa [← e.map_num 3, ← e.map_pr, e.eq_iff] at h3⟩)⟩

theorem map_oneS : e (oneS : W) = oneS := by rw [oneS, e.map_snoc, e.map_empty, oneS]

theorem tcC_iff {β j t w β' j' t' w' : W} : TcC (e T) (e κ) (e β) (e j) (e t) (e w) (e β') (e j') (e t') (e w') ↔ TcC T κ β j t w β' j' t' w' := by
  have h1 : ∀ {a : W}, e a = ∅ ↔ a = ∅ := fun {a} => by rw [← e.map_empty, e.eq_iff]
  have h2 : (∃ ξ, ξ ∈ e κ ∧ e t' = snoc (e t) ξ) ↔ ∃ ξ, ξ ∈ κ ∧ t' = snoc t ξ := by rw [e.exists_mem]; simp only [← e.map_snoc, e.eq_iff]
  have h3 : (∃ k k', k ∈ succ (dom (e t)) ∧ k' ∈ succ (dom (e t)) ∧ e t' = rst (e t) k ∧ e w' = rst (e t) k') ↔
      ∃ k k', k ∈ succ (dom t) ∧ k' ∈ succ (dom t) ∧ t' = rst t k ∧ w' = rst t k' := by
    rw [← e.map_dom, ← e.map_succ]
    constructor
    · rintro ⟨k, k', hk, hk', h4, h5⟩
      obtain ⟨k, h6, rfl⟩ := e.mem_map.1 hk
      obtain ⟨k', h7, rfl⟩ := e.mem_map.1 hk'
      rw [← e.map_rst, e.eq_iff] at h4 h5
      exact ⟨k, k', h6, h7, h4, h5⟩
    · rintro ⟨k, k', hk, hk', rfl, rfl⟩
      exact ⟨e k, e k', e.mem_iff.2 hk, e.mem_iff.2 hk', e.map_rst .., e.map_rst ..⟩
  simp only [TcC, e.eq_num_iff, h1, h2, h3, ← e.map_opair, ← e.map_oneS, e.mem_iff, e.eq_iff, Ne]

theorem map_tcA (hR : e (Rl W) = Rl U) (hκ : IsOrd κ) (hT : IsTreeOn T κ) : e (tcA T κ) = tcA (e T) (e κ) := e.eq_of fun z => by
  rw [mem_tcA, ← e.map_tcN hR hκ hT, ← e.map_omega, ← e.map_prod]
  constructor
  swap
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := mem_tcA.1 hz
    exact ⟨e.mem_iff.2 h1, by simpa only [← e.map_pfst, ← e.map_psnd] using e.tcK_iff.2 h2⟩
  · rintro ⟨hz, h2⟩
    obtain ⟨z, hz', rfl⟩ := e.mem_map.1 hz
    simp only [← e.map_pfst, ← e.map_psnd] at h2
    exact ⟨z, mem_tcA.2 ⟨hz', e.tcK_iff.1 h2⟩, rfl⟩

theorem map_tcB (hR : e (Rl W) = Rl U) (hκ : IsOrd κ) (hT : IsTreeOn T κ) : e (tcB T κ) = tcB (e T) (e κ) := e.eq_of fun z => by
  rw [mem_tcB, ← e.map_tcN hR hκ hT, ← e.map_prod]
  constructor
  swap
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := mem_tcB.1 hz
    exact ⟨e.mem_iff.2 h1, by simpa only [← e.map_pfst, ← e.map_psnd] using e.tcC_iff.2 h2⟩
  · rintro ⟨hz, h2⟩
    obtain ⟨z, hz', rfl⟩ := e.mem_map.1 hz
    simp only [← e.map_pfst, ← e.map_psnd] at h2
    exact ⟨z, mem_tcB.2 ⟨hz', e.tcC_iff.1 h2⟩, rfl⟩

/-- **The code for the types is absolute** between models with the same reals. -/
theorem map_tcS (hR : e (Rl W) = Rl U) (hκ : IsOrd κ) (hT : IsTreeOn T κ) : e (tcS T κ) = tcS (e T) (e κ) := by
  rw [tcS, e.map_xC (isWellOn_tcR hκ hT), e.map_atC, e.map_omega, e.map_tcR hR hκ hT, e.map_tcN hR hκ hT, e.map_tcA hR hκ hT, e.map_tcB hR hκ hT, tcS]

theorem map_tcL (hR : e (Rl W) = Rl U) (hκ : IsOrd κ) (hT : IsTreeOn T κ) : e (tcL T κ) = tcL (e T) (e κ) := by
  rw [tcL, e.map_xl omega (isWellOn_tcR hκ hT), e.map_omega, e.map_tcR hR hκ hT, e.map_tcN hR hκ hT, tcL]

end EndEmb

end SetModel
