module

public import UltimateL.Basic.Determinacy.FlipSets
public import UltimateL.Basic.Forcing.Filter
public import UltimateL.Basic.Forcing.Ordinals
public import UltimateL.Basic.Forcing.UniformRelation

/-!
# The Prikry forcing for an ultrafilter

Let `μ` be an ultrafilter on a set `D` in a model of ZF. A condition of the Prikry forcing `prikry hμ` is a pair `(p, Φ)` of a finite sequence `p` of elements of `D` and a function `Φ` that
gives a set `Φ(s) ∈ μ` for each finite sequence `s`. An extension of `(p, Φ)` prolongs `p` by elements `d` of the sets `Φ(s)`, where `s` is the sequence before `d`, and makes the sets `Φ(s)`
smaller. The generic filter adds a sequence of elements of `D` of length `ω`.

* `le_prkI`: two conditions with the same finite sequence are compatible. `le_prk_snoc`: a condition has one-step extensions by almost all elements of `D`.
* `Prikry.isFunc_seq`: the generic sequence `prkSeq G.gen` is a function from `ω` to `D`. `Prikry.app_seq_mem`: its values are in the sets that the conditions of the filter give.
* `Prikry.mem_of_segment`: an initial segment of the generic sequence, with a function above the one of a condition in the filter, is in the filter.
* `prk_decide`: for each formula `φ` and names `v` there is a function `prkD D μ φ v`, given by a definable term, such that for every finite sequence `p` the condition `(p, prkD D μ φ v)` decides
  `φ(v)`. The proof uses the least set of finite sequences that contains the sequences of the conditions that force `φ(v)`, and each sequence for which almost all one-step extensions are in
  the set. It uses neither choice nor completeness of `μ`.
* `prk_decide_family`: one function for a countable family of names.

## Countable completeness

`CtblCompl D μ` says that the intersection of each sequence `⟨B_k : k ∈ ω⟩` of elements of `μ` is in `μ`, where the sequence is a set of the model. This is what ZF and the axiom of determinacy prove
(`AD.ctblCompl`). It covers the families that are given by a definable term `i ↦ F(i)` on a countable set (`CtblCompl.inter`), because the values of the term form a set by replacement. It
does not give a sequence of witnesses when only the existence of an element of `μ` is known for each `k`. In `prk_decide_family` the functions are the values of the term `prkD`, so no
choice is needed.

## References

* K. Prikry, *Changing measurable into accessible cardinals*, Dissertationes Mathematicae 68 (1970).
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 6.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Finite sequences -/

section Seq

variable {D p q s d k : V}

theorem dom_subset {x y : V} (h : x ⊆ y) : dom x ⊆ dom y := fun i hi => by
  obtain ⟨a, ha⟩ := mem_dom.1 hi
  exact mem_dom.2 ⟨a, h _ ha⟩

theorem rst_mem_FinSeq_of_subset (hq : q ∈ FinSeq D) (hk : k ∈ (omega : V)) (hkq : k ⊆ dom q) : rst q k ∈ FinSeq D ∧ dom (rst q k) = k := by
  have h := (mem_FinSeq_dom hq).2.rst hkq
  exact ⟨mem_FinSeq.2 ⟨k, hk, h⟩, h.dom_eq⟩

/-- A finite sequence that is contained in another one is an initial segment of it. -/
theorem rst_dom_of_subset (hp : p ∈ FinSeq D) (hq : q ∈ FinSeq D) (h : p ⊆ q) : rst q (dom p) = p := by
  have hp' := (mem_FinSeq_dom hp).2
  have hq' := (mem_FinSeq_dom hq).2
  refine (hq'.rst (dom_subset h)).ext hp' fun i hi => ?_
  rw [hq'.app_rst (dom_subset h) hi]
  exact ((hq'.opair_mem_iff (dom_subset h i hi)).1 (h _ (hp'.opair_app_mem hi))).symm

theorem rst_subset_self (x k : V) : rst x k ⊆ x := fun _ hz => (mem_rst_iff.1 hz).1

theorem subset_snoc (s d : V) : s ⊆ snoc s d := fun _ hz => mem_union.2 (.inl hz)

/-- The extension of a finite sequence by the next value of a longer one. -/
theorem snoc_rst_of_mem (hq : q ∈ FinSeq D) (hk : k ∈ dom q) : snoc (rst q k) (app q k) = rst q (succ k) := by
  obtain ⟨hd, hq'⟩ := mem_FinSeq_dom hq
  have hkω := isOrd_omega.trans hk hd
  have hsub : k ⊆ dom q := (isOrd_of_mem_omega hd).1 k hk
  have hsub' : succ k ⊆ dom q := fun z hz => (mem_succ.1 hz).elim (hsub z) (· ▸ hk)
  refine (isFunc_snoc (hq'.rst hsub) (hq'.app_mem hk)).ext (hq'.rst hsub') fun i hi => ?_
  rw [hq'.app_rst hsub' hi]
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc_of_mem (hq'.rst hsub) (hq'.app_mem hk) hi, hq'.app_rst hsub hi]
  · exact app_snoc_last (hq'.rst hsub) (hq'.app_mem hk)

/-- Induction on the finite sequences that extend `p`. -/
theorem FinSeq_induction_above {P : V → Prop} (hp : p ∈ FinSeq D) (h0 : P p)
    (h1 : ∀ s d, s ∈ FinSeq D → p ⊆ s → d ∈ D → P s → P (snoc s d)) (hq : q ∈ FinSeq D) (hpq : p ⊆ q)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : P q := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  obtain ⟨hdp, hp'⟩ := mem_FinSeq_dom hp
  obtain ⟨hdq, hq'⟩ := mem_FinSeq_dom hq
  have h2 : ∀ k, k ∈ (omega : V) → dom p ⊆ k → k ⊆ dom q → P (rst q k) := fun k hk => by
    refine omega_induction (P := fun k => dom p ⊆ k → k ⊆ dom q → P (rst q k)) (by prove_def) (fun h _ => ?_) (fun k hk ih h h' => ?_) hk
    · have h3 : dom p = ∅ := eq_empty_iff.2 fun z hz => notMem_empty z (h z hz)
      have h4 := rst_dom_of_subset hp hq hpq
      rw [h3] at h4; rw [h4]; exact h0
    · rcases (isOrd_of_mem_omega hdp).subset_iff (isOrd_of_mem_omega (succ_mem_omega hk)) |>.1 h with h3 | h3
      · have h4 : dom p ⊆ k := ((isOrd_of_mem_omega hdp).mem_succ_iff (isOrd_of_mem_omega hk)).1 h3
        have hkq : k ∈ dom q := h' k (by simp)
        have hk' : k ⊆ dom q := fun z hz => h' z (mem_succ.2 (.inl hz))
        rw [← snoc_rst_of_mem hq hkq]
        refine h1 _ _ (rst_mem_FinSeq_of_subset hq hk hk').1 ?_ (hq'.app_mem hkq) (ih h4 hk')
        rw [← rst_dom_of_subset hp hq hpq]
        intro z hz
        obtain ⟨h5, x, hx, h6⟩ := mem_rst_iff.1 hz
        exact mem_rst_iff.2 ⟨h5, x, h4 x hx, h6⟩
      · rw [← h3, rst_dom_of_subset hp hq hpq]; exact h0
  have h3 := h2 _ hdq (dom_subset hpq) (Subset.refl _)
  rwa [hq'.rst_self] at h3

end Seq

/-! ### The forcing -/

/-- `(q, Ψ) ≤ (p, Φ)`: `q` extends `p`, the new values are in the sets that `Φ` gives, and `Ψ` is below `Φ`. -/
def PrkLe (D y x : V) : Prop := pfst x ⊆ pfst y ∧ (∀ i, i ∈ dom (pfst y) → i ∉ dom (pfst x) → app (pfst y) i ∈ app (psnd x) (rst (pfst y) i)) ∧
  ∀ s, s ∈ FinSeq D → app (psnd y) s ⊆ app (psnd x) s

@[defn] protected theorem DP.prkLe {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => PrkLe (f c) (g c) (h c) := by
  unfold PrkLe; prove_def

/-- The conditions of the Prikry forcing: the pairs of a finite sequence of elements of `D` and a function that gives a set in `μ` for each finite sequence. -/
noncomputable def prkP (D μ : V) : V := prod (FinSeq D) (funcs (FinSeq D) μ)

@[defn] protected theorem DT.prkP {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => prkP (f c) (g c) := by unfold SetModel.prkP; prove_def

/-- The order of the Prikry forcing. -/
noncomputable def prkR (D μ : V) : V := sep (prod (prkP D μ) (prkP D μ)) fun z => PrkLe D (pfst z) (psnd z)

@[defn] protected theorem DT.prkR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => prkR (f c) (g c) := by unfold SetModel.prkR; prove_def

section Poset

variable {D μ p q s d Φ Ψ : V}

theorem opair_mem_prkP : opair p Φ ∈ prkP D μ ↔ p ∈ FinSeq D ∧ IsFunc Φ (FinSeq D) μ := by rw [prkP, opair_mem_prod, mem_funcs]

theorem le_prkR : Le (prkP D μ) (prkR D μ) (opair q Ψ) (opair p Φ) ↔ (q ∈ FinSeq D ∧ IsFunc Ψ (FinSeq D) μ) ∧ (p ∈ FinSeq D ∧ IsFunc Φ (FinSeq D) μ) ∧
    p ⊆ q ∧ (∀ i, i ∈ dom q → i ∉ dom p → app q i ∈ app Φ (rst q i)) ∧ ∀ s, s ∈ FinSeq D → app Ψ s ⊆ app Φ s := by
  unfold Le
  rw [opair_mem_prkP, opair_mem_prkP]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [prkR, mem_sep, opair_mem_prod, opair_mem_prkP, opair_mem_prkP, and_iff_right ⟨h1, h2⟩, PrkLe]
  simp only [pfst_opair, psnd_opair]

theorem isPoset_prk (h0 : ∃ A, A ∈ μ) : IsPoset (prkP D μ) (prkR D μ) := by
  obtain ⟨A, hA⟩ := h0
  refine ⟨⟨opair ∅ (lam (FinSeq D) fun _ => A), opair_mem_prkP.2 ⟨empty_mem_FinSeq D, (isFn_lam _).isFunc fun s hs => by rw [app_lam (F := fun _ => A) hs]; exact hA⟩⟩,
    fun x hx => ?_, fun x y z hxy hyz => ?_⟩
  · obtain ⟨p, Φ, hp, hΦ, rfl⟩ := mem_prod.1 hx
    exact le_prkR.2 ⟨⟨hp, mem_funcs.1 hΦ⟩, ⟨hp, mem_funcs.1 hΦ⟩, Subset.refl _, fun i hi hi' => (hi' hi).elim, fun _ _ => Subset.refl _⟩
  · obtain ⟨p, Φ, -, -, rfl⟩ := mem_prod.1 hxy.1
    obtain ⟨q, Ψ, -, -, rfl⟩ := mem_prod.1 hxy.2.1
    obtain ⟨r, Χ, -, -, rfl⟩ := mem_prod.1 hyz.2.1
    obtain ⟨hp, hq, h1, h2, h3⟩ := le_prkR.1 hxy
    obtain ⟨-, hr, h4, h5, h6⟩ := le_prkR.1 hyz
    refine le_prkR.2 ⟨hp, hr, fun z hz => h1 z (h4 z hz), fun i hi hir => ?_, fun s hs z hz => h6 s hs z (h3 s hs z hz)⟩
    obtain ⟨hdp, hp'⟩ := mem_FinSeq_dom hp.1
    obtain ⟨hdq, hq'⟩ := mem_FinSeq_dom hq.1
    by_cases hiq : i ∈ dom q
    · have h7 : rst p i = rst q i := by
        rw [← rst_dom_of_subset hq.1 hp.1 h1, rst_rst ((isOrd_of_mem_omega hdq).1 i hiq)]
      rw [h7, ← (hp'.opair_mem_iff hi).1 (h1 _ (hq'.opair_app_mem hiq))]
      exact h5 i hiq hir
    · exact h6 _ (rst_mem_FinSeq_of_subset hp.1 (isOrd_omega.trans hi hdp) ((isOrd_of_mem_omega hdp).1 i hi)).1 _ (h2 i hi hiq)

/-- The Prikry forcing for a set `D` and an ultrafilter `μ` on it. -/
noncomputable def prikry (hμ : IsUltOn D μ) : ForcingNotion V where
  P := prkP D μ
  R := prkR D μ
  isPoset := isPoset_prk ⟨D, hμ.top_mem⟩

/-- The intersection of two functions with values in the ultrafilter. -/
noncomputable def prkI (D Φ Ψ : V) : V := lam (FinSeq D) fun s => app Φ s ∩ app Ψ s

@[defn] protected theorem DT.prkI {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => prkI (f c) (g c) (h c) := by
  unfold SetModel.prkI; prove_def

theorem app_prkI (hs : s ∈ FinSeq D) : app (prkI D Φ Ψ) s = app Φ s ∩ app Ψ s := app_lam hs

variable (hμ : IsUltOn D μ)

include hμ

theorem isFunc_prkI (hΦ : IsFunc Φ (FinSeq D) μ) (hΨ : IsFunc Ψ (FinSeq D) μ) : IsFunc (prkI D Φ Ψ) (FinSeq D) μ :=
  (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hμ.inter _ _ (hΦ.app_mem hs) (hΨ.app_mem hs)

/-- Two conditions with the same finite sequence have a common extension with this sequence. -/
theorem le_prkI (hp : p ∈ FinSeq D) (hΦ : IsFunc Φ (FinSeq D) μ) (hΨ : IsFunc Ψ (FinSeq D) μ) :
    Le (prkP D μ) (prkR D μ) (opair p (prkI D Φ Ψ)) (opair p Φ) ∧ Le (prkP D μ) (prkR D μ) (opair p (prkI D Φ Ψ)) (opair p Ψ) := by
  have h := isFunc_prkI hμ hΦ hΨ
  exact ⟨le_prkR.2 ⟨⟨hp, h⟩, ⟨hp, hΦ⟩, Subset.refl _, fun i hi hi' => (hi' hi).elim, fun s hs z hz => by rw [app_prkI hs] at hz; exact (mem_inter.1 hz).1⟩,
    le_prkR.2 ⟨⟨hp, h⟩, ⟨hp, hΨ⟩, Subset.refl _, fun i hi hi' => (hi' hi).elim, fun s hs z hz => by rw [app_prkI hs] at hz; exact (mem_inter.1 hz).2⟩⟩

/-- The finite sequence of a condition can be extended by each element of the set that the condition gives. -/
theorem le_prk_snoc (hp : p ∈ FinSeq D) (hΦ : IsFunc Φ (FinSeq D) μ) (hd : d ∈ app Φ p) : Le (prkP D μ) (prkR D μ) (opair (snoc p d) Φ) (opair p Φ) := by
  have hdD := hμ.sub _ (hΦ.app_mem hp) d hd
  obtain ⟨hdp, hp'⟩ := mem_FinSeq_dom hp
  refine le_prkR.2 ⟨⟨snoc_mem_FinSeq hp hdD, hΦ⟩, ⟨hp, hΦ⟩, subset_snoc p d, fun i hi hi' => ?_, fun _ _ => Subset.refl _⟩
  rw [dom_snoc hp hdD] at hi
  obtain rfl := (mem_succ.1 hi).resolve_left hi'
  rwa [app_snoc_last hp' hdD, rst_snoc_of_subset hp hdD (Subset.refl _), hp'.rst_self]

end Poset

/-! ### Closure under almost all extensions -/

/-- The set `Z` contains each finite sequence for which almost all one-step extensions are in `Z`. -/
def PrkCl (D μ Z : V) : Prop := ∀ q, q ∈ FinSeq D → sep D (fun d => snoc q d ∈ Z) ∈ μ → q ∈ Z

@[defn] protected theorem DP.prkCl {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => PrkCl (f c) (g c) (h c) := by
  unfold PrkCl; prove_def

/-- The least set that contains `S` and each finite sequence for which almost all one-step extensions are in the set. -/
noncomputable def prkZ (D μ S : V) : V := sep (FinSeq D) fun q => ∀ Z, S ⊆ Z → PrkCl D μ Z → q ∈ Z

@[defn] protected theorem DT.prkZ {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => prkZ (f c) (g c) (h c) := by
  unfold SetModel.prkZ; prove_def

/-- The set `S` of finite sequences contains almost all one-step extensions of each of its elements. -/
def PrkUp (D μ S : V) : Prop := ∀ q, q ∈ S → sep D (fun d => snoc q d ∈ S) ∈ μ

section Closure

variable {D μ S S' Z q : V}

theorem mem_prkZ : q ∈ prkZ D μ S ↔ q ∈ FinSeq D ∧ ∀ Z, S ⊆ Z → PrkCl D μ Z → q ∈ Z := mem_sep

theorem subset_prkZ (hS : S ⊆ FinSeq D) : S ⊆ prkZ D μ S := fun q hq => mem_prkZ.2 ⟨hS q hq, fun _ h _ => h q hq⟩

theorem prkZ_min (hSZ : S ⊆ Z) (hZ : PrkCl D μ Z) : prkZ D μ S ⊆ Z := fun _ hq => (mem_prkZ.1 hq).2 Z hSZ hZ

variable (hμ : IsUltOn D μ)

include hμ

theorem sep_mem_mono {A B : V} (h : sep D (fun d => snoc q d ∈ A) ∈ μ) (h' : ∀ d, d ∈ D → snoc q d ∈ A → snoc q d ∈ B) : sep D (fun d => snoc q d ∈ B) ∈ μ :=
  hμ.up _ _ h (fun d hd => by obtain ⟨h1, h2⟩ := (mem_sep).1 hd; exact (mem_sep).2 ⟨h1, h' d h1 h2⟩) fun d hd => ((mem_sep).1 hd).1

theorem prkCl_prkZ : PrkCl D μ (prkZ D μ S) := fun q hq h => mem_prkZ.2 ⟨hq, fun _ hS hZ => hZ q hq (sep_mem_mono hμ h fun _ _ hd => (mem_prkZ.1 hd).2 _ hS hZ)⟩

theorem prkUp_prkZ (hS : S ⊆ FinSeq D) (hU : PrkUp D μ S) : PrkUp D μ (prkZ D μ S) := fun q hq => by
  by_contra hcon
  have hqS : q ∉ S := fun h => hcon (sep_mem_mono hμ (hU q h) fun d _ hd => subset_prkZ hS _ hd)
  have h1 : q ∈ prkZ D μ S \ upair q q := prkZ_min (fun s hs => mem_sdiff.2 ⟨subset_prkZ hS s hs, fun h => hqS (by rw [mem_upair, or_self] at h; exact h ▸ hs)⟩)
    (fun r hr h => by
      have h2 := sep_mem_mono (B := prkZ D μ S) hμ h fun d _ hd => (mem_sdiff.1 hd).1
      refine mem_sdiff.2 ⟨prkCl_prkZ hμ r hr h2, fun h3 => hcon ?_⟩
      rw [mem_upair, or_self] at h3
      rwa [h3] at h2) q hq
  exact (mem_sdiff.1 h1).2 (by simp)

/-- The closures of two disjoint sets of this kind are disjoint. -/
theorem prkZ_disjoint (hS : S ⊆ FinSeq D) (hS' : S' ⊆ FinSeq D) (hU : PrkUp D μ S) (hU' : PrkUp D μ S') (hd : ∀ q, q ∈ S → q ∉ S') : ∀ q, q ∈ prkZ D μ S → q ∉ prkZ D μ S' := by
  have h0 : ∀ {A B : V}, PrkUp D μ B → PrkCl D μ (FinSeq D \ B) := fun {A B} hB q hq h => mem_sdiff.2 ⟨hq, fun h1 => hμ.disjoint h (hB q h1) fun d hd hd' =>
    (mem_sdiff.1 ((mem_sep).1 hd).2).2 ((mem_sep).1 hd').2⟩
  have h1 : prkZ D μ S' ⊆ FinSeq D \ S := prkZ_min (fun s hs => mem_sdiff.2 ⟨hS' s hs, fun h => hd s h hs⟩) (h0 (A := S) hU)
  have h2 : prkZ D μ S ⊆ FinSeq D \ prkZ D μ S' := prkZ_min (fun s hs => mem_sdiff.2 ⟨hS s hs, fun h => (mem_sdiff.1 (h1 s h)).2 hs⟩) (h0 (A := S) (prkUp_prkZ hμ hS' hU'))
  exact fun q hq => (mem_sdiff.1 (h2 q hq)).2

/-- Almost no one-step extension of a finite sequence outside the closure is in the closure. -/
theorem sep_notMem_prkZ (hq : q ∈ FinSeq D) : sep D (fun d => q ∉ prkZ D μ S → snoc q d ∉ prkZ D μ S) ∈ μ := by
  have h0 : ∀ d, d ∈ sep D (fun d => q ∉ prkZ D μ S → snoc q d ∉ prkZ D μ S) ↔ d ∈ D ∧ (q ∉ prkZ D μ S → snoc q d ∉ prkZ D μ S) := fun d => mem_sep
  by_cases h : q ∈ prkZ D μ S
  · exact hμ.up _ _ hμ.top_mem (fun d hd => (h0 d).2 ⟨hd, fun h' => (h' h).elim⟩) fun d hd => ((h0 d).1 hd).1
  · refine hμ.up _ _ ((hμ.sdiff_mem_iff (Z := sep D fun d => snoc q d ∈ prkZ D μ S) fun d hd => ((mem_sep).1 hd).1).2 fun h1 => h (prkCl_prkZ hμ q hq h1)) (fun d hd => ?_)
      fun d hd => ((h0 d).1 hd).1
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hd
    exact (h0 d).2 ⟨h1, fun _ h3 => h2 ((mem_sep).2 ⟨h1, h3⟩)⟩

end Closure

/-! ### Decisions with a fixed finite sequence -/

/-- The finite sequences `q` such that a condition `(q, Ψ)` forces `φ`. -/
noncomputable def prkS (D μ : V) {n : ℕ} (φ : L.BoundedFormula Empty n) (v : Fin n → V) : V :=
  sep (FinSeq D) fun q => ∃ Ψ, Forces (prkP D μ) (prkR D μ) φ (opair q Ψ) v

theorem DT.prkS {m : ℕ} {f g : (Fin m → V) → V} (hf : DT f) (hg : DT g) (φ : L.BoundedFormula Empty n) {v : Fin n → (Fin m → V) → V} (hv : ∀ i, DT (v i)) :
    DT fun c => SetModel.prkS (f c) (g c) φ fun i => v i c := by
  unfold SetModel.prkS
  refine DT.sep (by prove_def) (DP.ex ?_)
  exact DP.forces φ (DT.prkP hf.comp_init.comp_init hg.comp_init.comp_init) (DT.prkR hf.comp_init.comp_init hg.comp_init.comp_init) (.opair (.init_var _) (.var _))
    fun i => (hv i).comp_init.comp_init

/-- For two sets `S` and `S'` of finite sequences: the function that gives for `q` the set of the `d` such that the step from `q` to `q ⌢ d` does not enter the closure of `S` or of `S'`. -/
noncomputable def prkE (D μ S S' : V) : V :=
  lam (FinSeq D) fun q => sep D (fun d => q ∉ prkZ D μ S → snoc q d ∉ prkZ D μ S) ∩ sep D fun d => q ∉ prkZ D μ S' → snoc q d ∉ prkZ D μ S'

@[defn] protected theorem DT.prkE {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DT fun c => prkE (f c) (g c) (h c) (k c) := by
  unfold SetModel.prkE; prove_def

/-- The function `Φ_{φ,v}`: a set in the ultrafilter for each finite sequence, such that the conditions `(p, Φ_{φ,v})` decide `φ(v)`. -/
noncomputable def prkD (D μ : V) {n : ℕ} (φ : L.BoundedFormula Empty n) (v : Fin n → V) : V := prkE D μ (prkS D μ φ v) (prkS D μ ∼φ v)

theorem DT.prkD {m : ℕ} {f g : (Fin m → V) → V} (hf : DT f) (hg : DT g) (φ : L.BoundedFormula Empty n) {v : Fin n → (Fin m → V) → V} (hv : ∀ i, DT (v i)) :
    DT fun c => SetModel.prkD (f c) (g c) φ fun i => v i c := DT.prkE hf hg (DT.prkS hf hg φ hv) (DT.prkS hf hg ∼φ hv)

section Decide

variable {D μ p q d Φ Ψ : V} (hμ : IsUltOn D μ) (φ : L.BoundedFormula Empty n) (v : Fin n → V)

theorem mem_prkS {φ : L.BoundedFormula Empty n} {v : Fin n → V} : q ∈ prkS D μ φ v ↔ ∃ Ψ, Forces (prkP D μ) (prkR D μ) φ (opair q Ψ) v := by
  rw [prkS, mem_sep (DP.ex (DP.forces φ (.const _) (.const _) (.opair (.init_var _) (.var _)) fun i => .const _))]
  exact and_iff_right_of_imp fun ⟨Ψ, h⟩ => (opair_mem_prkP.1 h.mem).1

theorem prkS_subset : prkS D μ φ v ⊆ FinSeq D := fun _ hq => by
  obtain ⟨Ψ, h⟩ := mem_prkS.1 hq
  exact (opair_mem_prkP.1 h.mem).1

include hμ

theorem prkUp_prkS : PrkUp D μ (prkS D μ φ v) := fun q hq => by
  obtain ⟨Ψ, h⟩ := mem_prkS.1 hq
  obtain ⟨hq', hΨ⟩ := opair_mem_prkP.1 h.mem
  exact hμ.up _ _ (hΨ.app_mem hq') (fun d hd => (mem_sep).2 ⟨hμ.sub _ (hΨ.app_mem hq') d hd, mem_prkS.2 ⟨Ψ, h.mono (prikry hμ).isPoset (le_prk_snoc hμ hq' hΨ hd)⟩⟩)
    fun d hd => ((mem_sep).1 hd).1

theorem prkS_disjoint : ∀ q, q ∈ prkS D μ φ v → q ∉ prkS D μ ∼φ v := fun q hq hq' => by
  obtain ⟨Ψ, h⟩ := mem_prkS.1 hq
  obtain ⟨Ψ', h'⟩ := mem_prkS.1 hq'
  obtain ⟨h1, hΨ⟩ := opair_mem_prkP.1 h.mem
  obtain ⟨-, hΨ'⟩ := opair_mem_prkP.1 h'.mem
  obtain ⟨h2, h3⟩ := le_prkI hμ h1 hΨ hΨ'
  exact (forces_not.1 h').2 _ h3 (h.mono (prikry hμ).isPoset h2)

theorem isFunc_prkD : IsFunc (prkD D μ φ v) (FinSeq D) μ := (isFn_lam _).isFunc fun q hq => by
  rw [app_lam hq]; exact hμ.inter _ _ (sep_notMem_prkZ hμ hq) (sep_notMem_prkZ hμ hq)

/-- **A fixed finite sequence decides.** If `Φ` is below `Φ_{φ,v}` at the finite sequences that extend `p`, then the condition `(p, Φ)` decides `φ(v)`. -/
theorem prk_decide (hp : p ∈ FinSeq D) (hΦ : IsFunc Φ (FinSeq D) μ) (h : ∀ s, s ∈ FinSeq D → p ⊆ s → app Φ s ⊆ app (prkD D μ φ v) s) :
    Forces (prkP D μ) (prkR D μ) φ (opair p Φ) v ∨ Forces (prkP D μ) (prkR D μ) ∼φ (opair p Φ) v := by
  have hP := (prikry hμ).isPoset
  have hpP : opair p Φ ∈ prkP D μ := opair_mem_prkP.2 ⟨hp, hΦ⟩
  -- outside the closure of the sequences that force a formula, the condition forces its negation
  have key : ∀ χ : L.BoundedFormula Empty n, (∀ s, s ∈ FinSeq D → ∀ d, d ∈ app (prkD D μ φ v) s → s ∉ prkZ D μ (prkS D μ χ v) → snoc s d ∉ prkZ D μ (prkS D μ χ v)) →
      p ∉ prkZ D μ (prkS D μ χ v) → Forces (prkP D μ) (prkR D μ) ∼χ (opair p Φ) v := fun χ hχ hpZ => by
    refine forces_not.2 ⟨hpP, fun y hy hf => ?_⟩
    obtain ⟨q, Ψ, -, -, rfl⟩ := mem_prod.1 hy.1
    obtain ⟨⟨hq, -⟩, -, hpq, h1, -⟩ := le_prkR.1 hy
    -- all initial segments of `q` that extend `p` are outside
    have h2 : ∀ r, r ∈ FinSeq D → p ⊆ r → r ⊆ q → r ∉ prkZ D μ (prkS D μ χ v) := fun r hr hpr => by
      refine FinSeq_induction_above (P := fun r => r ⊆ q → r ∉ prkZ D μ (prkS D μ χ v)) hp (fun _ => hpZ) (fun s d hs hps hd ih hsq => ?_) hr hpr
      obtain ⟨hds, hs'⟩ := mem_FinSeq_dom hs
      have hsq' : s ⊆ q := fun z hz => hsq z (subset_snoc s d z hz)
      have h3 := rst_dom_of_subset (snoc_mem_FinSeq hs hd) hq hsq
      have h4 : dom s ∈ dom q := dom_subset hsq _ (by rw [dom_snoc hs hd]; simp)
      have h5 : app q (dom s) = d := by
        rw [← app_snoc_last hs' hd, ← h3, (mem_FinSeq_dom hq).2.app_rst (dom_subset hsq) (by rw [dom_snoc hs hd]; simp)]
      have h6 := h1 _ h4 fun h7 => mem_irrefl _ (dom_subset hps _ h7)
      rw [h5, rst_dom_of_subset hs hq hsq'] at h6
      exact hχ s hs d (h s hs hps d h6) (ih hsq')
    exact h2 q hq hpq (Subset.refl _) (subset_prkZ (prkS_subset χ v) _ (mem_prkS.2 ⟨Ψ, hf⟩))
  have hm : ∀ s, s ∈ FinSeq D → ∀ d, d ∈ app (prkD D μ φ v) s → (s ∉ prkZ D μ (prkS D μ φ v) → snoc s d ∉ prkZ D μ (prkS D μ φ v)) ∧
      (s ∉ prkZ D μ (prkS D μ ∼φ v) → snoc s d ∉ prkZ D μ (prkS D μ ∼φ v)) := fun s hs d hd => by
    rw [prkD, prkE, app_lam hs] at hd
    obtain ⟨h1, h2⟩ := mem_inter.1 hd
    exact ⟨((mem_sep).1 h1).2, ((mem_sep).1 h2).2⟩
  by_cases h1 : p ∈ prkZ D μ (prkS D μ φ v)
  · have h2 := key ∼φ (fun s hs d hd => (hm s hs d hd).2) (prkZ_disjoint hμ (prkS_subset _ _) (prkS_subset _ _) (prkUp_prkS hμ _ _) (prkUp_prkS hμ _ _) (prkS_disjoint hμ φ v) p h1)
    refine .inl (Forces.of_dense hP hpP fun q hq => ?_)
    obtain ⟨r, hr, h3 | h3⟩ := exists_decides hP φ v hq.1
    · exact ⟨r, hr, h3⟩
    · exact ((forces_not.1 h2).2 r (hP.trans hr hq) h3).elim
  · exact .inr (key φ (fun s hs d hd => (hm s hs d hd).1) h1)

end Decide

/-! ### Countable families -/

/-- **Countable completeness** of `μ`: the intersection of a sequence `⟨B_k : k ∈ ω⟩` of elements of `μ` is in `μ`. The sequence is a set of the model. -/
def CtblCompl (D μ : V) : Prop := ∀ B, (∀ k, k ∈ (omega : V) → app B k ∈ μ) → sep D (fun d => ∀ k, k ∈ (omega : V) → d ∈ app B k) ∈ μ

@[defn] protected theorem DP.ctblCompl {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => CtblCompl (f c) (g c) := by
  unfold CtblCompl; prove_def

/-- Under AD every ultrafilter is countably complete. -/
theorem AD.ctblCompl (h : AD V) {D μ : V} (hμ : IsUltOn D μ) : CtblCompl D μ := fun _ hB => h.ult_countable hμ hB

/-- The function that gives for each finite sequence `s` the intersection of the sets `F(i)(s)`, `i ∈ I`. -/
noncomputable def prkF (D I : V) (F : V → V) : V := lam (FinSeq D) fun s => sep D fun d => ∀ i, i ∈ I → d ∈ app (F i) s

@[defn] protected theorem DT.prkF {f g : (Fin n → V) → V} {F : (Fin n → V) → V → V} (hf : DT f) (hg : DT g)
    (hF : DT fun c : Fin (n + 1) → V => F (Fin.init c) (c (Fin.last n))) : DT fun c => prkF (f c) (g c) (F c) := by
  have hF' := @DT.closed₁ _ _ _ F hF
  unfold SetModel.prkF; prove_def

section Family

variable {D μ I : V} (hμ : IsUltOn D μ) (hc : CtblCompl D μ)

include hμ hc

/-- Countable completeness for a family that is given by a definable term and indexed by a countable set. The values of the term form a set by replacement, so no choice is made. -/
theorem CtblCompl.inter (hI : I ≼ᶜ omega) {F : V → V} (hF : ∀ i, i ∈ I → F i ∈ μ) (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    sep D (fun d => ∀ i, i ∈ I → d ∈ F i) ∈ μ := by
  classical
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  obtain ⟨f, -, -, hf⟩ := exists_enum_omega ∅ hI
  have h0 : DT fun c : Fin 1 → V => if app f (c 0) ∈ I then F (app f (c 0)) else D := .ite (by prove_def) (by prove_def) (by prove_def)
  have h1 : ∀ k, k ∈ (omega : V) → app (lam omega fun k => if app f k ∈ I then F (app f k) else D) k = if app f k ∈ I then F (app f k) else D := fun k hk => app_lam hk h0
  refine hμ.up _ _ (hc (lam omega fun k => if app f k ∈ I then F (app f k) else D) fun k hk => ?_) (fun y hy => ?_) fun y hy => ((mem_sep).1 hy).1
  · rw [h1 k hk]
    split
    · exact hF _ ‹_›
    · exact hμ.top_mem
  · obtain ⟨hy, h2⟩ := (mem_sep).1 hy
    refine (mem_sep).2 ⟨hy, fun i hi => ?_⟩
    obtain ⟨k, hk, rfl⟩ := hf i hi
    have h3 := h2 k hk
    rwa [h1 k hk, ite_eq_left hi] at h3

theorem isFunc_prkF (hI : I ≼ᶜ omega) {F : V → V} (hF : ∀ i, i ∈ I → IsFunc (F i) (FinSeq D) μ) (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    IsFunc (prkF D I F) (FinSeq D) μ := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  exact (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hc.inter hμ hI fun i hi => (hF i hi).app_mem hs

omit hμ hc in
theorem app_prkF_subset {F : V → V} {i s : V} (hi : i ∈ I) (hs : s ∈ FinSeq D) (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : app (prkF D I F) s ⊆ app (F i) s := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  intro d hdm
  rw [prkF, app_lam hs] at hdm
  exact ((mem_sep).1 hdm).2 i hi

/-- **A fixed finite sequence decides a countable family.** Let the names `v_1(i), …, v_n(i)` be given by definable terms for the elements `i` of a countable set `I`. If `Φ` is below the
intersection of the functions `Φ_{φ,v(i)}` at the finite sequences that extend `p`, then the condition `(p, Φ)` decides every `φ(v(i))`. -/
theorem prk_decide_family (hI : I ≼ᶜ omega) (φ : L.BoundedFormula Empty n) {v : Fin n → V → V} (hv : ∀ j, DT fun c : Fin 1 → V => v j (c 0)) :
    IsFunc (prkF D I fun i => prkD D μ φ fun j => v j i) (FinSeq D) μ ∧ ∀ p Φ, p ∈ FinSeq D → IsFunc Φ (FinSeq D) μ →
      (∀ s, s ∈ FinSeq D → p ⊆ s → app Φ s ⊆ app (prkF D I fun i => prkD D μ φ fun j => v j i) s) → ∀ i, i ∈ I →
        Forces (prkP D μ) (prkR D μ) φ (opair p Φ) (fun j => v j i) ∨ Forces (prkP D μ) (prkR D μ) ∼φ (opair p Φ) fun j => v j i := by
  have hd : DT fun c : Fin 1 → V => prkD D μ φ fun j => v j (c 0) := DT.prkD (.const _) (.const _) φ hv
  generalize hF : (fun i => prkD D μ φ fun j => v j i) = F
  have hF' : ∀ i, F i = prkD D μ φ fun j => v j i := fun i => by rw [← hF]
  have hFd : DT fun c : Fin 1 → V => F (c 0) := by rw [← hF]; exact hd
  refine ⟨isFunc_prkF hμ hc hI (fun i _ => by rw [hF']; exact isFunc_prkD hμ φ _) hFd, fun p Φ hp hΦ h i hi => ?_⟩
  exact prk_decide hμ φ (fun j => v j i) hp hΦ fun s hs hps d hds => hF' i ▸ app_prkF_subset hi hs hFd d (h s hs hps d hds)

end Family

/-! ### The generic sequence -/

/-- The union of the finite sequences of the conditions in the set `g`. -/
noncomputable def prkSeq (g : V) : V := bigU g pfst

@[defn] protected theorem DT.prkSeq {f : (Fin n → V) → V} (hf : DT f) : DT fun c => prkSeq (f c) := by unfold SetModel.prkSeq; prove_def

@[defnu] protected theorem UT.prkSeq {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => prkSeq (f A c) := by unfold SetModel.prkSeq; prove_up

namespace Prikry

variable {D μ : V} {hμ : IsUltOn D μ} (G : Generic (prikry hμ)) {p q k i Φ Ψ : V}

theorem mem_seq {x : G.Ext} : x ∈ prkSeq G.gen ↔ ∃ q Ψ, opair q Ψ ∈ G ∧ x ∈ G.chkEmb q := by
  rw [prkSeq, mem_bigU]
  constructor
  · rintro ⟨y, hy, hx⟩
    obtain ⟨c, hc, rfl⟩ := G.mem_gen.1 hy
    obtain ⟨q, Ψ, -, -, rfl⟩ := mem_prod.1 (G.mem_P hc)
    refine ⟨q, Ψ, hc, ?_⟩
    rwa [← G.chkEmb_apply, ← G.chkEmb.map_pfst, pfst_opair] at hx
  · rintro ⟨q, Ψ, hc, hx⟩
    exact ⟨G.chkEmb (opair q Ψ), G.chk_mem_gen.2 hc, by rwa [← G.chkEmb.map_pfst, pfst_opair]⟩

variable {G}

theorem mem_FinSeq_of_mem (h : opair q Ψ ∈ G) : q ∈ FinSeq D ∧ IsFunc Ψ (FinSeq D) μ := opair_mem_prkP.1 (G.mem_P h)

/-- The finite sequences of two conditions in the generic filter have the same values. -/
theorem rst_eq (h : opair p Φ ∈ G) (h' : opair q Ψ ∈ G) (hp : k ⊆ dom p) (hq : k ⊆ dom q) : rst p k = rst q k := by
  obtain ⟨r, -, h1, h2⟩ := G.dir h h'
  obtain ⟨r, Χ, -, -, rfl⟩ := mem_prod.1 h1.1
  obtain ⟨⟨hr, -⟩, ⟨hp', -⟩, h1, -⟩ := le_prkR.1 h1
  obtain ⟨-, ⟨hq', -⟩, h2, -⟩ := le_prkR.1 h2
  rw [← rst_dom_of_subset hp' hr h1, ← rst_dom_of_subset hq' hr h2, rst_rst hp, rst_rst hq]

/-- Every natural number is in the domain of the finite sequence of a condition in the generic filter. -/
theorem exists_dom (G : Generic (prikry hμ)) (hk : k ∈ (omega : V)) : ∃ q Ψ, opair q Ψ ∈ G ∧ k ∈ dom q := by
  have h : ∀ x, x ∈ prkP D μ → ∃ y, Le (prkP D μ) (prkR D μ) y x ∧ k ∈ dom (pfst y) := fun x hx => by
    refine omega_induction (P := fun k => ∃ y, Le (prkP D μ) (prkR D μ) y x ∧ k ∈ dom (pfst y)) (by prove_def) ?_ (fun k hk ih => ?_) hk
    · obtain ⟨p, Φ, hp, hΦ, rfl⟩ := mem_prod.1 hx
      by_cases h0 : ∅ ∈ dom p
      · exact ⟨_, (prikry hμ).isPoset.refl hx, by rwa [pfst_opair]⟩
      · obtain ⟨d, hd⟩ := hμ.nonempty ((mem_funcs.1 hΦ).app_mem hp)
        refine ⟨_, le_prk_snoc hμ hp (mem_funcs.1 hΦ) hd, ?_⟩
        rw [pfst_opair, dom_snoc hp (hμ.sub _ ((mem_funcs.1 hΦ).app_mem hp) d hd)]
        rcases (isOrd_of_mem_omega (mem_FinSeq_dom hp).1).mem_or_subset isOrd_empty with h1 | h1
        · exact (notMem_empty _ h1).elim
        · rcases (isOrd_empty.subset_iff (isOrd_of_mem_omega (mem_FinSeq_dom hp).1)).1 h1 with h2 | h2
          · exact (h0 h2).elim
          · rw [← h2]; simp
    · obtain ⟨y, hy, hky⟩ := ih
      obtain ⟨p, Φ, hp, hΦ, rfl⟩ := mem_prod.1 hy.1
      rw [pfst_opair] at hky
      obtain ⟨hdp, -⟩ := mem_FinSeq_dom hp
      obtain ⟨d, hd⟩ := hμ.nonempty ((mem_funcs.1 hΦ).app_mem hp)
      refine ⟨_, (prikry hμ).isPoset.trans (le_prk_snoc hμ hp (mem_funcs.1 hΦ) hd) hy, ?_⟩
      rw [pfst_opair, dom_snoc hp (hμ.sub _ ((mem_funcs.1 hΦ).app_mem hp) d hd)]
      refine ((isOrd_of_mem_omega (succ_mem_omega hk)).mem_succ_iff (isOrd_of_mem_omega hdp)).2 fun z hz => ?_
      rcases mem_succ.1 hz with hz | rfl
      · exact (isOrd_of_mem_omega hdp).trans hz hky
      · exact hky
  obtain ⟨y, hy, hk'⟩ := G.meets' (D := fun y => k ∈ dom (pfst y)) (by prove_def) h
  obtain ⟨q, Ψ, -, -, rfl⟩ := mem_prod.1 (G.mem_P hy)
  exact ⟨q, Ψ, hy, by rwa [pfst_opair] at hk'⟩

/-- **The generic sequence** is a function from `ω` to `D`. -/
theorem isFunc_seq (G : Generic (prikry hμ)) : IsFunc (prkSeq G.gen) omega (G.chkEmb D) := by
  refine ⟨fun x hx => ?_, fun k hk => ?_⟩
  · obtain ⟨q, Ψ, hq, hx⟩ := (mem_seq G).1 hx
    obtain ⟨x, hx', rfl⟩ := G.chkEmb.mem_map.1 hx
    obtain ⟨hd, hq'⟩ := mem_FinSeq_dom (mem_FinSeq_of_mem hq).1
    obtain ⟨i, d, hi, hd', rfl⟩ := mem_prod.1 (hq'.1 _ hx')
    rw [G.chkEmb.map_opair]
    exact opair_mem_prod.2 ⟨G.chkEmb.mem_omega_iff.2 (isOrd_omega.trans hi hd), G.chkEmb.mem_iff.2 hd'⟩
  · obtain ⟨k, hk', rfl⟩ := G.chkEmb.exists_omega hk
    obtain ⟨q, Ψ, hq, hkq⟩ := exists_dom G hk'
    have hq' := (mem_FinSeq_dom (mem_FinSeq_of_mem hq).1).2
    refine ⟨G.chkEmb (app q k), (mem_seq G).2 ⟨q, Ψ, hq, by rw [← G.chkEmb.map_opair, G.chkEmb.mem_iff]; exact hq'.opair_app_mem hkq⟩, fun y hy => ?_⟩
    obtain ⟨r, Χ, hr, hy⟩ := (mem_seq G).1 hy
    obtain ⟨z, hz, h1⟩ := G.chkEmb.mem_map.1 hy
    have hr' := (mem_FinSeq_dom (mem_FinSeq_of_mem hr).1).2
    obtain ⟨i, d, hi, hd, rfl⟩ := mem_prod.1 (hr'.1 _ hz)
    rw [G.chkEmb.map_opair] at h1
    obtain ⟨h2, rfl⟩ := opair_inj.1 h1
    obtain rfl := G.chkEmb.inj h2
    have hO := isOrd_of_mem_omega (succ_mem_omega hk')
    have hs : ∀ {s : V}, s ∈ FinSeq D → k ∈ dom s → succ k ⊆ dom s := fun hs hk z hz => by
      rcases mem_succ.1 hz with hz | rfl
      · exact (isOrd_of_mem_omega (mem_FinSeq_dom hs).1).trans hz hk
      · exact hk
    have hrk := hs (mem_FinSeq_of_mem hr).1 hi
    have hqk := hs (mem_FinSeq_of_mem hq).1 hkq
    rw [(hr'.opair_mem_iff hi).1 hz, ← hr'.app_rst hrk (mem_succ.2 (.inr rfl)), rst_eq hr hq hrk hqk, hq'.app_rst hqk (mem_succ.2 (.inr rfl))]

/-- The initial segments of the generic sequence are those of the finite sequences in the generic filter. -/
theorem rst_seq (h : opair q Ψ ∈ G) (hk : k ⊆ dom q) : rst (prkSeq G.gen) (G.chkEmb k) = G.chkEmb (rst q k) := by
  obtain ⟨hd, hq⟩ := mem_FinSeq_dom (mem_FinSeq_of_mem h).1
  have h1 : G.chkEmb q ⊆ prkSeq G.gen := fun x hx => (mem_seq G).2 ⟨q, Ψ, h, hx⟩
  have hkω : k ⊆ (omega : V) := fun z hz => isOrd_omega.trans (hk z hz) hd
  have h2 : G.chkEmb k ⊆ (omega : G.Ext) := by rw [← G.chkEmb.map_omega]; exact G.chkEmb.subset_iff.2 hkω
  refine ((isFunc_seq G).rst h2).ext (G.chkEmb.isFunc_iff.2 (hq.rst hk)) fun i hi => ?_
  obtain ⟨i, hi', rfl⟩ := G.chkEmb.mem_map.1 hi
  rw [(isFunc_seq G).app_rst h2 hi, ← G.chkEmb.map_app, hq.app_rst hk hi']
  refine (((isFunc_seq G).opair_mem_iff (h2 _ hi)).1 (h1 _ ?_)).symm
  rw [← G.chkEmb.map_opair, G.chkEmb.mem_iff]; exact hq.opair_app_mem (hk i hi')

theorem app_seq (h : opair q Ψ ∈ G) (hk : k ∈ dom q) : app (prkSeq G.gen) (G.chkEmb k) = G.chkEmb (app q k) := by
  obtain ⟨hd, hq⟩ := mem_FinSeq_dom (mem_FinSeq_of_mem h).1
  have h1 : G.chkEmb (opair k (app q k)) ∈ prkSeq G.gen := (mem_seq G).2 ⟨q, Ψ, h, G.chkEmb.mem_iff.2 (hq.opair_app_mem hk)⟩
  rw [G.chkEmb.map_opair] at h1
  exact (((isFunc_seq G).opair_mem_iff (G.chkEmb.mem_omega_iff.2 (isOrd_omega.trans hk hd))).1 h1).symm

/-- Each initial segment of the generic sequence is in the ground model, and it is the initial segment of the finite sequence of a condition below a given one. -/
theorem exists_segment (h : opair p Φ ∈ G) (hk : k ∈ (omega : V)) : ∃ q Ψ, opair q Ψ ∈ G ∧ Le (prkP D μ) (prkR D μ) (opair q Ψ) (opair p Φ) ∧ k ⊆ dom q ∧
    rst (prkSeq G.gen) (G.chkEmb k) = G.chkEmb (rst q k) := by
  obtain ⟨r, Χ, hr, hkr⟩ := exists_dom G hk
  obtain ⟨x, hx, h1, h2⟩ := G.dir h hr
  obtain ⟨q, Ψ, -, -, rfl⟩ := mem_prod.1 h1.1
  obtain ⟨⟨hq, -⟩, -, h3, -⟩ := le_prkR.1 h2
  have hkq : k ⊆ dom q := (isOrd_of_mem_omega (mem_FinSeq_dom hq).1).1 k (dom_subset h3 k hkr)
  exact ⟨q, Ψ, hx, h1, hkq, rst_seq hx hkq⟩

/-- The values of the generic sequence after the finite sequence `p` of a condition `(p, Φ)` in the filter are in the sets that `Φ` gives. -/
theorem app_seq_mem (h : opair p Φ ∈ G) (hk : k ∈ (omega : V)) (hkp : k ∉ dom p) :
    app (prkSeq G.gen) (G.chkEmb k) ∈ app (G.chkEmb Φ) (rst (prkSeq G.gen) (G.chkEmb k)) := by
  obtain ⟨q, Ψ, hq, h1, h2, -⟩ := exists_segment h (succ_mem_omega hk)
  have hkq : k ∈ dom q := h2 k (by simp)
  obtain ⟨-, -, -, h3, -⟩ := le_prkR.1 h1
  rw [app_seq hq hkq, rst_seq hq fun z hz => h2 z (mem_succ.2 (.inl hz)), ← G.chkEmb.map_app, G.chkEmb.mem_iff]
  exact h3 k hkq hkp

/-- **Conditions in the generic filter.** Let `(p, Φ)` be in the filter, and let `r` be an initial segment of the generic sequence that extends `p`. If `Φ(s) ⊆ Φ'(s)` or `Φ'(s) = D` for each
finite sequence `s`, then `(r, Φ')` is in the filter. -/
theorem mem_of_segment {r Φ' : V} (h : opair p Φ ∈ G) (hk : k ∈ (omega : V)) (hpk : dom p ⊆ k) (hr : rst (prkSeq G.gen) (G.chkEmb k) = G.chkEmb r) (hΦ' : IsFunc Φ' (FinSeq D) μ)
    (h1 : ∀ s, s ∈ FinSeq D → (app Φ s ⊆ app Φ' s ∨ app Φ' s = D)) : opair r Φ' ∈ G := by
  obtain ⟨q, Ψ, hq, h2, h3, h4⟩ := exists_segment h hk
  obtain rfl : r = rst q k := G.chkEmb.inj (hr.symm.trans h4)
  obtain ⟨⟨hq', hΨ⟩, ⟨hp, -⟩, h5, h6, h7⟩ := le_prkR.1 h2
  obtain ⟨hdq, hqf⟩ := mem_FinSeq_dom hq'
  obtain ⟨hrF, hrd⟩ := rst_mem_FinSeq_of_subset hq' hk h3
  have h8 : ∀ s, s ∈ FinSeq D → ∀ d, d ∈ app Φ s → d ∈ D → d ∈ app Φ' s := fun s hs d hd hdD => (h1 s hs).elim (fun h => h d hd) fun h => h ▸ hdD
  refine G.up hq (le_prkR.2 ⟨⟨hq', hΨ⟩, ⟨hrF, hΦ'⟩, rst_subset_self q k, fun i hi hi' => ?_, fun s hs d hd => h8 s hs d (h7 s hs d hd) (hμ.sub _ (hΨ.app_mem hs) d hd)⟩)
  rw [hrd] at hi'
  exact h8 _ (rst_mem_FinSeq_of_subset hq' (isOrd_omega.trans hi hdq) ((isOrd_of_mem_omega hdq).1 i hi)).1 _ (h6 i hi fun h => hi' (hpk i h)) (hqf.app_mem hi)

end Prikry

/-! ### Uniform definitions -/

section Uniform

variable {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.prkLe (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => PrkLe (f A c) (g A c) (h A c) := by unfold PrkLe; prove_up

@[defnu] protected theorem UT.prkP (hf : UT f) (hg : UT g) : UT fun A c => prkP (f A c) (g A c) := by unfold SetModel.prkP; prove_up

@[defnu] protected theorem UT.prkR (hf : UT f) (hg : UT g) : UT fun A c => prkR (f A c) (g A c) := by unfold SetModel.prkR; prove_up

@[defnu] protected theorem UT.prkI (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => prkI (f A c) (g A c) (h A c) := by unfold SetModel.prkI; prove_up

@[defnu] protected theorem UP.prkCl (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => PrkCl (f A c) (g A c) (h A c) := by unfold PrkCl; prove_up

@[defnu] protected theorem UT.prkZ (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => prkZ (f A c) (g A c) (h A c) := by unfold SetModel.prkZ; prove_up

@[defnu] protected theorem UT.prkE (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) : UT fun A c => prkE (f A c) (g A c) (h A c) (k A c) := by
  unfold SetModel.prkE; prove_up

@[defnu] protected theorem UP.ctblCompl (hf : UT f) (hg : UT g) : UP fun A c => CtblCompl (f A c) (g A c) := by unfold CtblCompl; prove_up

theorem UT.prkS {m : ℕ} {f g : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g) (φ : L.BoundedFormula Empty n) {v : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A}
    (hv : ∀ i, UT (v i)) : UT fun A c => SetModel.prkS (f A c) (g A c) φ fun i => v i A c := by
  unfold SetModel.prkS
  refine UT.sep (by prove_up) (UP.ex ?_)
  exact UP.forces φ (UT.prkP hf.comp_init.comp_init hg.comp_init.comp_init) (UT.prkR hf.comp_init.comp_init hg.comp_init.comp_init) (UT.opair (UT.var (Fin.last m)).comp_init (.var _))
    fun i => (hv i).comp_init.comp_init

/-- One formula defines the function `prkD D μ φ v` in all models of ZF. -/
theorem UT.prkD {m : ℕ} {f g : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : UT f) (hg : UT g) (φ : L.BoundedFormula Empty n) {v : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A}
    (hv : ∀ i, UT (v i)) : UT fun A c => SetModel.prkD (f A c) (g A c) φ fun i => v i A c := UT.prkE hf hg (UT.prkS hf hg φ hv) (UT.prkS hf hg ∼φ hv)

@[defnu] protected theorem UT.prkF {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A} (hf : UT f) (hg : UT g)
    (hF : UT fun A (c : Fin (n + 1) → A) => F A (Fin.init c) (c (Fin.last n))) : UT fun A c => prkF (f A c) (g A c) (F A c) := by
  refine UT.lam (UT.FinSeq hf) (UT.sep hf.comp_init (UP.all (UP.imp (UP.mem (.var _) hg.comp_init.comp_init.comp_init) (UP.mem (UT.var (Fin.last (n + 1))).comp_init (UT.app ?_ ?_)))))
  · exact UT.closed₁ hF (fun i => i.castSucc.castSucc.castSucc) (UT.var (Fin.last (n + 2)))
  · exact (UT.var (Fin.last n)).comp_init.comp_init

end Uniform

end SetModel
