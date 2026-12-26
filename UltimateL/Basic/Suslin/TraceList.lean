module

public import UltimateL.Basic.Determinacy.MeasureCoding
public import UltimateL.Basic.Determinacy.WadgeDeterminacy
public import UltimateL.Basic.SetTheory.BrouwerKleene
public import UltimateL.Basic.SetTheory.FinSeqOrder
public import UltimateL.Basic.Suslin.TreeTypes

/-!
# The list of the traces of types

Let `T` be a tree on `ω × κ`, `κ` a regular uncountable cardinal, and `x` a real.

* `trE E x`: the trace of the set of reals `E` on `x`. It is the real whose digit `m` is `0` if the real number `m` below `x` is in `E`, and `1` otherwise.
* `bT T κ ξ`, `ξ < κ`: the types over the initial parts of `T`. The pairs `(γ, s)`, `γ < κ`, `s` a finite sequence of elements of `γ`, are ordered first by `γ` and then by the order of finite
  sequences; every pair has a rank below `κ` (`pcK_mem`), and `bT T κ ξ` is the type of `s` over the part of `T` below `γ` for the pair of rank `ξ` (`bT_pcK`).
* `vT T κ x ξ k`: the trace on `x` of the set that is reducible to `bT T κ ξ` by the real number `k` below `x`.
* `faL R I v`: the values of the function `v` on the set `I`, well-ordered by `R`, in the order of their first appearance.
* `trL T κ x`: the list of the reals `vT T κ x ξ k`, for the lexicographic order of the pairs `(ξ, k)`. It is a sequence of different reals (`trL_inj`), its length is an ordinal
  (`isOrd_dom_trL`), countable under AD (`AD.dom_trL_leC`), and it contains the trace on `x` of the sets with a code below `x` relative to the type of a finite sequence over an initial part
  of `T` (`exists_app_trL_eq`).

The list is given by one term in all models of ZF, and it is the same in models with the same reals (`EndEmb.map_trL`).
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Traces -/

section Trace

/-- The trace of the set of reals `E` on `x`: the digit `m` is `0` if the real number `m` below `x` is in `E`, and `1` otherwise. -/
noncomputable def trE (E x : V) : V := lam omega fun m => sep (succ ∅) fun _ => tvD x m ∉ E

@[defn] protected theorem DT.trE {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => trE (f c) (g c) := by unfold SetModel.trE; prove_def

@[defnu] protected theorem UT.trE {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => trE (f A c) (g A c) := by unfold SetModel.trE; prove_up

variable {E E' x m : V}

theorem app_trE_of_mem (hm : m ∈ (omega : V)) (h : tvD x m ∈ E) : app (trE E x) m = ∅ := by
  rw [trE, app_lam hm]; exact eq_empty_iff.2 fun z hz => ((mem_sep).1 hz).2 h

theorem app_trE_of_notMem (hm : m ∈ (omega : V)) (h : tvD x m ∉ E) : app (trE E x) m = succ ∅ := by
  rw [trE, app_lam hm]; exact SetModel.ext fun z => (mem_sep).trans (and_iff_left h)

theorem app_trE_eq_empty_iff (hm : m ∈ (omega : V)) : app (trE E x) m = ∅ ↔ tvD x m ∈ E :=
  ⟨fun h => by_contra fun h1 => succ_ne_empty _ ((app_trE_of_notMem hm h1).symm.trans h), app_trE_of_mem hm⟩

theorem app_trE_eq_one_iff (hm : m ∈ (omega : V)) : app (trE E x) m = succ ∅ ↔ tvD x m ∉ E :=
  ⟨fun h h1 => succ_ne_empty _ (h.symm.trans (app_trE_of_mem hm h1)), app_trE_of_notMem hm⟩

theorem trE_mem : trE E x ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun m hm => by
  by_cases h : tvD x m ∈ E
  · rw [← trE, app_trE_of_mem hm h]; exact empty_mem_omega
  · rw [← trE, app_trE_of_notMem hm h]; exact succ_mem_omega empty_mem_omega)

/-- Two sets have the same trace if they agree on the reals below `x`. -/
theorem trE_eq_iff : trE E x = trE E' x ↔ ∀ m, m ∈ (omega : V) → (tvD x m ∈ E ↔ tvD x m ∈ E') := by
  constructor
  · intro h m hm; rw [← app_trE_eq_empty_iff hm, h, app_trE_eq_empty_iff hm]
  · refine fun h => (mem_Rl.1 trE_mem).ext (mem_Rl.1 trE_mem) fun m hm => ?_
    by_cases h1 : tvD x m ∈ E
    · rw [app_trE_of_mem hm h1, app_trE_of_mem hm ((h m hm).1 h1)]
    · rw [app_trE_of_notMem hm h1, app_trE_of_notMem hm (mt (h m hm).2 h1)]

/-- A real is the trace of `E` if and only if its digits are. -/
theorem eq_trE_iff {z : V} (hz : z ∈ Rl V) : z = trE E x ↔ ∀ m, m ∈ (omega : V) → (app z m = ∅ ∧ tvD x m ∈ E) ∨ (app z m = succ ∅ ∧ tvD x m ∉ E) := by
  constructor
  · rintro rfl m hm
    by_cases h1 : tvD x m ∈ E
    · exact .inl ⟨app_trE_of_mem hm h1, h1⟩
    · exact .inr ⟨app_trE_of_notMem hm h1, h1⟩
  · refine fun h => (mem_Rl.1 hz).ext (mem_Rl.1 trE_mem) fun m hm => ?_
    rcases h m hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, app_trE_of_mem hm h2]
    · rw [h1, app_trE_of_notMem hm h2]

theorem EndEmb.map_trE {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) (E x : W) : e (trE E x) = trE (e E) (e x) := by
  rw [trE, e.map_lam (F' := fun m => sep (succ ∅) fun _ => tvD (e x) m ∉ e E) fun m _ => ?_, e.map_omega]
  · rfl
  · rw [e.map_sep (P' := fun _ => tvD (e x) (e m) ∉ e E) fun _ _ => by rw [← e.map_tvD, e.mem_iff], e.map_succ, e.map_empty]

end Trace

/-! ### The values of a function in the order of their first appearance -/

section FirstAppearance

/-- The value `z` appears before the value `z'`: some index of `z` is before all indices of `z'`. -/
noncomputable def faR (R I v : V) : V := sep (prod (ran v) (ran v)) fun p => ∃ i, i ∈ I ∧ app v i = pfst p ∧ ∀ j, j ∈ I → app v j = psnd p → opair i j ∈ R

/-- The values of the function `v` on `I` in the order of their first appearance for the order `R`. -/
noncomputable def faL (R I v : V) : V := lam (ran (wrk (faR R I v) (ran v))) fun β => sUnion (sep (ran v) fun z => app (wrk (faR R I v) (ran v)) z = β)

@[defn] protected theorem DT.faR {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => faR (f c) (g c) (h c) := by unfold SetModel.faR; prove_def
@[defn] protected theorem DT.faL {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => faL (f c) (g c) (h c) := by unfold SetModel.faL; prove_def

@[defnu] protected theorem UT.faR {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => faR (f A c) (g A c) (h A c) := by
  unfold SetModel.faR; prove_up
@[defnu] protected theorem UT.faL {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => faL (f A c) (g A c) (h A c) := by
  unfold SetModel.faL; prove_up

variable {R I v z z' i j β : V}

theorem opair_mem_faR : opair z z' ∈ faR R I v ↔ (z ∈ ran v ∧ z' ∈ ran v) ∧ ∃ i, i ∈ I ∧ app v i = z ∧ ∀ j, j ∈ I → app v j = z' → opair i j ∈ R := by
  rw [faR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

theorem IsFn.mem_ran_iff (hv : IsFn v I) : z ∈ ran v ↔ ∃ i, i ∈ I ∧ app v i = z := by
  have h1 : IsFunc v I (ran v) := hv.isFunc fun i hi => mem_ran.2 ⟨i, hv.opair_app_mem hi⟩
  exact mem_ran.trans ⟨fun ⟨i, hi⟩ => ⟨i, (opair_mem_prod.1 (h1.1 _ hi)).1, ((h1.opair_mem_iff (opair_mem_prod.1 (h1.1 _ hi)).1).1 hi).symm⟩,
    fun ⟨i, hi, h⟩ => ⟨i, h ▸ hv.opair_app_mem hi⟩⟩

variable (hR : IsWellOn R I) (hv : IsFn v I)

include hR hv

/-- The index of the first appearance of a value. -/
theorem exists_first (hz : z ∈ ran v) : ∃ i, (i ∈ I ∧ app v i = z) ∧ ∀ j, j ∈ I → app v j = z → i = j ∨ opair i j ∈ R := by
  have h1 : ∀ i, i ∈ sep I (fun i => app v i = z) ↔ i ∈ I ∧ app v i = z := fun i => mem_sep
  obtain ⟨i, hi, h2⟩ := hR.2.2 (sep I fun i => app v i = z) (fun i hi => ((h1 i).1 hi).1) (by obtain ⟨i, hi⟩ := hv.mem_ran_iff.1 hz; exact ⟨i, (h1 i).2 hi⟩)
  refine ⟨i, (h1 i).1 hi, fun j hj hjz => ?_⟩
  rcases hR.2.1 i ((h1 i).1 hi).1 j hj with h3 | h3 | h3
  · exact .inr h3
  · exact .inl h3
  · exact (h2 j ((h1 j).2 ⟨hj, hjz⟩) h3).elim

/-- For the first appearances `i` and `j` of two values, the first value is before the second one if and only if `i` is before `j`. -/
theorem opair_mem_faR_iff (hi : i ∈ I ∧ app v i = z) (hi' : ∀ j, j ∈ I → app v j = z → i = j ∨ opair i j ∈ R) (hj : j ∈ I ∧ app v j = z')
    (hj' : ∀ k, k ∈ I → app v k = z' → j = k ∨ opair j k ∈ R) : opair z z' ∈ faR R I v ↔ opair i j ∈ R := by
  rw [opair_mem_faR, and_iff_right ⟨hv.mem_ran_iff.2 ⟨i, hi⟩, hv.mem_ran_iff.2 ⟨j, hj⟩⟩]
  constructor
  · rintro ⟨k, hk, hkz, h1⟩
    have h2 := h1 j hj.1 hj.2
    rcases hi' k hk hkz with rfl | h3
    · exact h2
    · exact hR.1 _ hi.1 _ hk _ hj.1 h3 h2
  · intro h1
    refine ⟨i, hi.1, hi.2, fun k hk hkz => ?_⟩
    rcases hj' k hk hkz with rfl | h3
    · exact h1
    · exact hR.1 _ hi.1 _ hj.1 _ hk h1 h3

/-- The order of first appearance is a well-order. -/
theorem isWellOn_faR : IsWellOn (faR R I v) (ran v) := by
  refine ⟨fun x hx y hy z hz h1 h2 => ?_, fun x hx y hy => ?_, fun B hB ⟨z₀, hz₀⟩ => ?_⟩
  · obtain ⟨i, hi, hi'⟩ := exists_first hR hv hx
    obtain ⟨j, hj, hj'⟩ := exists_first hR hv hy
    obtain ⟨k, hk, hk'⟩ := exists_first hR hv hz
    rw [opair_mem_faR_iff hR hv hi hi' hj hj'] at h1
    rw [opair_mem_faR_iff hR hv hj hj' hk hk'] at h2
    rw [opair_mem_faR_iff hR hv hi hi' hk hk']
    exact hR.1 _ hi.1 _ hj.1 _ hk.1 h1 h2
  · obtain ⟨i, hi, hi'⟩ := exists_first hR hv hx
    obtain ⟨j, hj, hj'⟩ := exists_first hR hv hy
    rw [opair_mem_faR_iff hR hv hi hi' hj hj', opair_mem_faR_iff hR hv hj hj' hi hi']
    exact (hR.2.1 i hi.1 j hj.1).imp_right fun h => h.imp_left fun h => by rw [← hi.2, ← hj.2, h]
  · have h1 : ∀ i, i ∈ sep I (fun i => app v i ∈ B) ↔ i ∈ I ∧ app v i ∈ B := fun i => mem_sep
    obtain ⟨i₀, hi₀, h2⟩ := hv.mem_ran_iff.1 (hB _ hz₀)
    obtain ⟨i, hi, h3⟩ := hR.2.2 (sep I fun i => app v i ∈ B) (fun i hi => ((h1 i).1 hi).1) ⟨i₀, (h1 _).2 ⟨hi₀, h2 ▸ hz₀⟩⟩
    refine ⟨app v i, ((h1 i).1 hi).2, fun y hy h4 => ?_⟩
    obtain ⟨-, j, hj, hjy, h5⟩ := opair_mem_faR.1 h4
    exact h3 j ((h1 j).2 ⟨hj, hjy ▸ hy⟩) (h5 i ((h1 i).1 hi).1 rfl)

theorem isOrd_dom_faL : IsOrd (dom (faL R I v)) := by rw [faL, (isFn_lam _).dom_eq]; exact (isWellOn_faR hR hv).isOrd_ran_wrk

omit hR hv in
theorem mem_dom_faL : β ∈ dom (faL R I v) ↔ β ∈ ran (wrk (faR R I v) (ran v)) := by rw [faL, (isFn_lam _).dom_eq]

/-- The member of the list at the rank of a value is the value. -/
theorem app_faL_wrk (hz : z ∈ ran v) : app (wrk (faR R I v) (ran v)) z ∈ dom (faL R I v) ∧ app (faL R I v) (app (wrk (faR R I v) (ran v)) z) = z := by
  have hW := isWellOn_faR hR hv
  have h1 : app (wrk (faR R I v) (ran v)) z ∈ ran (wrk (faR R I v) (ran v)) := hW.mem_ran_wrk.2 ⟨z, hz, rfl⟩
  refine ⟨mem_dom_faL.2 h1, ?_⟩
  rw [faL, app_lam h1]
  refine SetModel.ext fun y => mem_sUnion.trans ⟨?_, fun hy => ⟨z, (mem_sep).2 ⟨hz, rfl⟩, hy⟩⟩
  rintro ⟨z', hz', hy⟩
  obtain ⟨h2, h3⟩ := (mem_sep).1 hz'
  rwa [hW.wrk_inj h2 hz h3] at hy

/-- A member of the list is a value, and its rank is its place in the list. -/
theorem app_faL_mem (hβ : β ∈ dom (faL R I v)) : app (faL R I v) β ∈ ran v ∧ app (wrk (faR R I v) (ran v)) (app (faL R I v) β) = β := by
  obtain ⟨z, hz, rfl⟩ := (isWellOn_faR hR hv).mem_ran_wrk.1 (mem_dom_faL.1 hβ)
  rw [(app_faL_wrk hR hv hz).2]; exact ⟨hz, rfl⟩

/-- **The members of the list are different.** -/
theorem faL_inj {β' : V} (hβ : β ∈ dom (faL R I v)) (hβ' : β' ∈ dom (faL R I v)) (h : app (faL R I v) β = app (faL R I v) β') : β = β' := by
  rw [← (app_faL_mem hR hv hβ).2, h, (app_faL_mem hR hv hβ').2]

end FirstAppearance

/-! ### Types over the initial parts of a tree -/

section Pairs

/-- The set of the pairs `(γ, s)`, `γ ∈ κ`, `s` a finite sequence of elements of `γ`. -/
noncomputable def pcS (κ : V) : V := sep (prod κ (FinSeq κ)) fun p => psnd p ∈ FinSeq (pfst p)

/-- The rank of the pair `p` in the order by the first member and then by the second one. -/
noncomputable def pcK (κ p : V) : V := app (wrk (lexR (memR κ) κ (seqR κ) (FinSeq κ)) (pcS κ)) p

@[defn] protected theorem DT.pcS {f : (Fin n → V) → V} (hf : DT f) : DT fun c => pcS (f c) := by unfold SetModel.pcS; prove_def
@[defn] protected theorem DT.pcK {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => pcK (f c) (g c) := by unfold SetModel.pcK; prove_def

@[defnu] protected theorem UT.pcS {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => pcS (f A c) := by unfold SetModel.pcS; prove_up
@[defnu] protected theorem UT.pcK {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => pcK (f A c) (g A c) := by unfold SetModel.pcK; prove_up

variable {T κ γ s ξ x k y : V}

theorem opair_mem_pcS (hκ : IsOrd κ) : opair γ s ∈ pcS κ ↔ γ ∈ κ ∧ s ∈ FinSeq γ := by
  rw [pcS, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, FinSeq_mono (hκ.1 _ h.1) _ h.2⟩, h.2⟩⟩

theorem isWellOn_pcS (hκ : IsOrd κ) : IsWellOn (lexR (memR κ) κ (seqR κ) (FinSeq κ)) (pcS κ) := by
  have h := isWellOn_lexR (isWellOn_memR hκ) (isWellOn_seqR hκ)
  have hs : pcS κ ⊆ prod κ (FinSeq κ) := fun p hp => ((mem_sep).1 hp).1
  exact ⟨fun x hx y hy z hz => h.1 x (hs x hx) y (hs y hy) z (hs z hz), fun x hx y hy => h.2.1 x (hs x hx) y (hs y hy), fun B hB => h.2.2 B fun z hz => hs z (hB z hz)⟩

/-- **The rank of a pair is below `κ`**, for a regular uncountable `κ`. -/
theorem pcK_mem (hκ : IsReg κ) (hω : omega ∈ κ) (hγ : γ ∈ κ) (hs : s ∈ FinSeq γ) : pcK κ (opair γ s) ∈ κ := by
  have hκo := hκ.1.1
  refine (isWellOn_pcS hκo).wrk_mem hκ.isCard ((opair_mem_pcS hκo).2 ⟨hγ, hs⟩) ?_
  obtain ⟨μ, hμ, h1, h2⟩ : ∃ μ, μ ∈ κ ∧ omega ⊆ μ ∧ succ γ ⊆ μ := by
    have hγ' := hκ.1.2.2 γ hγ
    rcases (hκo.mem hγ').mem_or_subset isOrd_omega with h | h
    · exact ⟨_, hω, Subset.refl _, isOrd_omega.1 _ h⟩
    · exact ⟨_, hγ', h, Subset.refl _⟩
  have hμo := hκo.mem hμ
  refine ⟨μ, hμ, (leC_of_subset fun p hp => ?_).trans ((prod_leC (.refl μ) (FinSeq_leC_ord hμo h1)).trans (square_leC_ord hμo h1))⟩
  obtain ⟨hpS, h3⟩ := (mem_sep).1 hp
  obtain ⟨γ', s', -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hpS).1
  have h4 : γ' ∈ succ γ := by
    rcases (opair_mem_lexR.1 h3).2 with h5 | ⟨h5, -⟩
    · exact mem_succ.2 (.inl (opair_mem_memR.1 h5).2.2)
    · exact mem_succ.2 (.inr h5)
  exact opair_mem_prod.2 ⟨h2 _ h4, FinSeq_mono (hμo.1 _ (h2 _ h4)) _ ((opair_mem_pcS hκo).1 hpS).2⟩

/-- The type of `s` over the part of `T` below `γ`, for the pair `(γ, s)` of rank `ξ`. It is empty if there is no such pair. -/
noncomputable def bT (T κ ξ : V) : V := sep (Rl V) fun y => ∃ γ, γ ∈ κ ∧ ∃ s, s ∈ FinSeq γ ∧ pcK κ (opair γ s) = ξ ∧ y ∈ typ (trT T γ) γ s

@[defn] protected theorem DT.bT {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => bT (f c) (g c) (h c) := by unfold SetModel.bT; prove_def
@[defnu] protected theorem UT.bT {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => bT (f A c) (g A c) (h A c) := by
  unfold SetModel.bT; prove_up

theorem mem_bT : y ∈ bT T κ ξ ↔ y ∈ Rl V ∧ ∃ γ, γ ∈ κ ∧ ∃ s, s ∈ FinSeq γ ∧ pcK κ (opair γ s) = ξ ∧ y ∈ typ (trT T γ) γ s := mem_sep

theorem bT_pcK (hκ : IsOrd κ) (hγ : γ ∈ κ) (hs : s ∈ FinSeq γ) : bT T κ (pcK κ (opair γ s)) = typ (trT T γ) γ s := SetModel.ext fun y => by
  rw [mem_bT]
  constructor
  · rintro ⟨-, γ', hγ', s', hs', h1, h2⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 ((isWellOn_pcS hκ).wrk_inj ((opair_mem_pcS hκ).2 ⟨hγ', hs'⟩) ((opair_mem_pcS hκ).2 ⟨hγ, hs⟩) h1)
    exact h2
  · exact fun h => ⟨(mem_typ.1 h).1, γ, hγ, s, hs, rfl, h⟩

/-- `bT T κ ξ` is empty or the type of a sequence over an initial part of the tree. -/
theorem bT_cases (hκ : IsOrd κ) (T ξ : V) : bT T κ ξ = ∅ ∨ ∃ γ, γ ∈ κ ∧ ∃ s, s ∈ FinSeq γ ∧ bT T κ ξ = typ (trT T γ) γ s := by
  by_cases h : ∃ γ, γ ∈ κ ∧ ∃ s, s ∈ FinSeq γ ∧ pcK κ (opair γ s) = ξ
  · obtain ⟨γ, hγ, s, hs, rfl⟩ := h
    exact .inr ⟨γ, hγ, s, hs, bT_pcK hκ hγ hs⟩
  · exact .inl (eq_empty_iff.2 fun y hy => by obtain ⟨-, γ, hγ, s, hs, h1, -⟩ := mem_bT.1 hy; exact h ⟨γ, hγ, s, hs, h1⟩)

end Pairs

/-! ### The list -/

section List

/-- The trace on `x` of the set with the code `tvD x k` relative to `bT T κ ξ`. -/
noncomputable def vT (T κ x ξ k : V) : V := trE (rd (bT T κ ξ) (tvD x k)) x

/-- The function `(ξ, k) ↦ vT T κ x ξ k` on the pairs of `ξ ∈ κ` and a number `k`. -/
noncomputable def vF (T κ x : V) : V := lam (prod κ omega) fun q => vT T κ x (pfst q) (psnd q)

/-- **The list of the traces of types**: the reals `vT T κ x ξ k` in the order of their first appearance for the lexicographic order of the pairs `(ξ, k)`. -/
noncomputable def trL (T κ x : V) : V := faL (lexR (memR κ) κ (memR omega) omega) (prod κ omega) (vF T κ x)

/-- The function `x ↦ trL T κ x` on the reals. -/
noncomputable def trS (T κ : V) : V := lam (Rl V) (trL T κ)

@[defn] protected theorem DT.vT {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hl : DT l) :
    DT fun c => vT (f c) (g c) (h c) (k c) (l c) := by unfold SetModel.vT; prove_def
@[defn] protected theorem DT.vF {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => vF (f c) (g c) (h c) := by unfold SetModel.vF; prove_def
@[defn] protected theorem DT.trL {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => trL (f c) (g c) (h c) := by unfold SetModel.trL; prove_def
@[defn] protected theorem DT.trS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => trS (f c) (g c) := by unfold SetModel.trS; prove_def

@[defnu] protected theorem UT.vT {f g h k l : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) (hl : UT l) :
    UT fun A c => vT (f A c) (g A c) (h A c) (k A c) (l A c) := by unfold SetModel.vT; prove_up
@[defnu] protected theorem UT.vF {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => vF (f A c) (g A c) (h A c) := by
  unfold SetModel.vF; prove_up
@[defnu] protected theorem UT.trL {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => trL (f A c) (g A c) (h A c) := by
  unfold SetModel.trL; prove_up
@[defnu] protected theorem UT.trS {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => trS (f A c) (g A c) := by unfold SetModel.trS; prove_up

variable {T κ x z ξ k β γ s : V}

theorem vT_mem : vT T κ x ξ k ∈ Rl V := trE_mem

theorem app_vF (hξ : ξ ∈ κ) (hk : k ∈ (omega : V)) : app (vF T κ x) (opair ξ k) = vT T κ x ξ k := by
  rw [vF, app_lam (opair_mem_prod.2 ⟨hξ, hk⟩), pfst_opair, psnd_opair]

theorem isFn_vF : IsFn (vF T κ x) (prod κ omega) := isFn_lam _

theorem mem_ran_vF : z ∈ ran (vF T κ x) ↔ ∃ ξ, ξ ∈ κ ∧ ∃ k, k ∈ (omega : V) ∧ vT T κ x ξ k = z := by
  rw [isFn_vF.mem_ran_iff]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨ξ, k, hξ, hk, rfl⟩ := mem_prod.1 hq
    exact ⟨ξ, hξ, k, hk, by rw [← app_vF hξ hk, h]⟩
  · rintro ⟨ξ, hξ, k, hk, h⟩; exact ⟨_, opair_mem_prod.2 ⟨hξ, hk⟩, by rw [app_vF hξ hk, h]⟩

variable (hκ : IsOrd κ)

include hκ

/-- The order of the indices is a well-order. -/
theorem isWellOn_idx : IsWellOn (lexR (memR κ) κ (memR omega) omega) (prod κ omega) := isWellOn_lexR (isWellOn_memR hκ) (isWellOn_memR isOrd_omega)

theorem isOrd_dom_trL : IsOrd (dom (trL T κ x)) := isOrd_dom_faL (isWellOn_idx hκ) isFn_vF

/-- The members of the list are the reals `vT T κ x ξ k`. -/
theorem app_trL_mem (hβ : β ∈ dom (trL T κ x)) : ∃ ξ, ξ ∈ κ ∧ ∃ k, k ∈ (omega : V) ∧ app (trL T κ x) β = vT T κ x ξ k := by
  obtain ⟨ξ, hξ, k, hk, h⟩ := mem_ran_vF.1 (app_faL_mem (isWellOn_idx hκ) isFn_vF hβ).1
  exact ⟨ξ, hξ, k, hk, h.symm⟩

theorem isFunc_trL : IsFunc (trL T κ x) (dom (trL T κ x)) (Rl V) := by
  have h : IsFn (trL T κ x) (dom (trL T κ x)) := by rw [trL, faL, (isFn_lam _).dom_eq]; exact isFn_lam _
  exact h.isFunc fun β hβ => by obtain ⟨ξ, -, k, -, h1⟩ := app_trL_mem hκ hβ; rw [h1]; exact vT_mem

/-- **The members of the list are different reals.** -/
theorem trL_inj {β' : V} (hβ : β ∈ dom (trL T κ x)) (hβ' : β' ∈ dom (trL T κ x)) (h : app (trL T κ x) β = app (trL T κ x) β') : β = β' :=
  faL_inj (isWellOn_idx hκ) isFn_vF hβ hβ' h

theorem exists_app_trL_eq_vT (hξ : ξ ∈ κ) (hk : k ∈ (omega : V)) : ∃ β, β ∈ dom (trL T κ x) ∧ app (trL T κ x) β = vT T κ x ξ k :=
  ⟨_, app_faL_wrk (isWellOn_idx hκ) isFn_vF (mem_ran_vF.2 ⟨ξ, hξ, k, hk, rfl⟩)⟩

/-- **The list is countable**, under AD. -/
theorem AD.dom_trL_leC (h : AD V) : dom (trL T κ x) ≼ᶜ omega :=
  h.leC_omega_of_leC_ord (isOrd_dom_trL hκ) (.refl _) ⟨trL T κ x, isFunc_trL hκ, fun _ _ => trL_inj hκ⟩

omit hκ in
/-- **The traces of the types over the initial parts of the tree are members of the list**, for a regular uncountable `κ`. -/
theorem exists_app_trL_eq (hκ : IsReg κ) (hω : omega ∈ κ) (hγ : γ ∈ κ) (hs : s ∈ FinSeq γ) (hk : k ∈ (omega : V)) :
    ∃ β, β ∈ dom (trL T κ x) ∧ app (trL T κ x) β = trE (rd (typ (trT T γ) γ s) (tvD x k)) x := by
  obtain ⟨β, hβ, h⟩ := exists_app_trL_eq_vT (T := T) (x := x) hκ.1.1 (pcK_mem hκ hω hγ hs) hk
  exact ⟨β, hβ, by rw [h, vT, bT_pcK hκ.1.1 hγ hs]⟩

end List

/-! ### Absoluteness -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem map_memR (α : W) : e (memR α) = memR (e α) := by
  rw [memR, e.map_sep (P' := fun p => pfst p ∈ psnd p) fun p _ => by rw [← e.map_pfst, ← e.map_psnd, e.mem_iff], e.map_prod, memR]

theorem map_lexR (R A S B : W) : e (lexR R A S B) = lexR (e R) (e A) (e S) (e B) := by
  rw [lexR, e.map_sep (P' := fun p => opair (pfst (pfst p)) (pfst (psnd p)) ∈ e R ∨ (pfst (pfst p) = pfst (psnd p) ∧ opair (psnd (pfst p)) (psnd (psnd p)) ∈ e S)) fun p _ => by
    simp only [← e.map_pfst, ← e.map_psnd, ← e.map_opair, e.mem_iff, e.eq_iff], e.map_prod, e.map_prod, lexR]

theorem map_seqR (κ : W) : e (seqR κ) = seqR (e κ) := by
  rw [seqR, e.map_sep (P' := fun p => SeqLt (pfst p) (psnd p)) fun p _ => ?_, e.map_prod, e.map_FinSeq, seqR]
  unfold SeqLt
  rw [← e.map_pfst, ← e.map_psnd, ← e.map_dom, ← e.map_dom, e.mem_iff, e.eq_iff, e.exists_mem]
  simp only [← e.map_rst, ← e.map_app, e.mem_iff, e.eq_iff]

theorem map_wrk_of_isWellOn {R S : W} (h : IsWellOn R S) : e (wrk R S) = wrk (e R) (e S) := (e.isWfT_map ⟨h.1, h.2.2⟩).2

theorem map_pcS (κ : W) : e (pcS κ) = pcS (e κ) := by
  rw [pcS, e.map_sep (P' := fun p => psnd p ∈ FinSeq (pfst p)) fun p _ => by rw [← e.map_pfst, ← e.map_psnd, ← e.map_FinSeq, e.mem_iff], e.map_prod, e.map_FinSeq, pcS]

theorem map_pcK {κ : W} (hκ : IsOrd κ) (p : W) : e (pcK κ p) = pcK (e κ) (e p) := by
  rw [pcK, e.map_app, e.map_wrk_of_isWellOn (isWellOn_pcS hκ), e.map_lexR, e.map_memR, e.map_seqR, e.map_FinSeq, e.map_pcS, pcK]

theorem map_trT (T γ : W) : e (trT T γ) = trT (e T) (e γ) := by
  rw [trT, e.map_sep (P' := fun z => psnd z ∈ FinSeq (e γ)) fun p _ => by rw [← e.map_psnd, ← e.map_FinSeq, e.mem_iff], trT]

theorem map_faL {R I v : W} (hR : IsWellOn R I) (hv : IsFn v I) : e (faL R I v) = faL (e R) (e I) (e v) := by
  have h1 : e (faR R I v) = faR (e R) (e I) (e v) := by
    rw [faR, e.map_sep (P' := fun p => ∃ i, i ∈ e I ∧ app (e v) i = pfst p ∧ ∀ j, j ∈ e I → app (e v) j = psnd p → opair i j ∈ e R) fun p _ => ?_, e.map_prod, e.map_ran, faR]
    rw [e.exists_mem]
    simp only [e.forall_mem, ← e.map_app, ← e.map_pfst, ← e.map_psnd, ← e.map_opair, e.eq_iff, e.mem_iff]
  have h2 : e (wrk (faR R I v) (ran v)) = wrk (faR (e R) (e I) (e v)) (ran (e v)) := by rw [e.map_wrk_of_isWellOn (isWellOn_faR hR hv), h1, e.map_ran]
  rw [faL, e.map_lam (F' := fun β => sUnion (sep (ran (e v)) fun z => app (wrk (faR (e R) (e I) (e v)) (ran (e v))) z = β)) fun β _ => ?_, e.map_ran, h2, faL]
  rw [e.map_sUnion, e.map_sep (P' := fun z => app (wrk (faR (e R) (e I) (e v)) (ran (e v))) z = e β) fun z _ => by rw [← h2, ← e.map_app, e.eq_iff], e.map_ran]

variable (hR : e (Rl W) = Rl U) {T κ : W} (hκ : IsOrd κ) (hT : IsTreeOn T κ)

include hR hκ hT

theorem map_bT (ξ : W) : e (bT T κ ξ) = bT (e T) (e κ) (e ξ) := by
  rw [bT, e.map_sep (P' := fun y => ∃ γ, γ ∈ e κ ∧ ∃ s, s ∈ FinSeq γ ∧ pcK (e κ) (opair γ s) = e ξ ∧ y ∈ typ (trT (e T) γ) γ s) fun y _ => ?_, hR, bT]
  rw [e.exists_mem]
  refine exists_congr fun γ => and_congr_right fun hγ => ?_
  rw [← e.map_FinSeq, e.exists_mem]
  refine exists_congr fun s => and_congr_right fun hs => ?_
  rw [← e.map_opair, ← e.map_pcK hκ, e.eq_iff, ← e.map_trT, ← e.map_typ hR (hκ.mem hγ) (isTreeOn_trT hT), e.mem_iff]

theorem map_vT (x ξ k : W) : e (vT T κ x ξ k) = vT (e T) (e κ) (e x) (e ξ) (e k) := by
  rw [vT, e.map_trE, e.map_rd hR, e.map_bT hR hκ hT, e.map_tvD, vT]

/-- **The list is the same in models with the same reals.** -/
theorem map_trL (x : W) : e (trL T κ x) = trL (e T) (e κ) (e x) := by
  have h1 : e (vF T κ x) = vF (e T) (e κ) (e x) := by
    rw [vF, e.map_lam (F' := fun q => vT (e T) (e κ) (e x) (pfst q) (psnd q)) fun q _ => by rw [e.map_vT hR hκ hT, e.map_pfst, e.map_psnd], e.map_prod, e.map_omega, vF]
  rw [trL, e.map_faL (isWellOn_idx hκ) isFn_vF, h1, e.map_lexR, e.map_memR, e.map_memR, e.map_prod, e.map_omega, trL]

theorem map_trS : e (trS T κ) = trS (e T) (e κ) := by
  rw [trS, e.map_lam (F' := trL (e T) (e κ)) fun x _ => e.map_trL hR hκ hT x, hR, trS]

end EndEmb

end SetModel
