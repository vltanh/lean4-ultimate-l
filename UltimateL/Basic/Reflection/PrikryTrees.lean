module

public import UltimateL.Basic.Forcing.Iteration
public import UltimateL.Basic.Forcing.Prikry
public import UltimateL.Basic.Determinacy.AxiomOfDeterminacy
public import UltimateL.Basic.Determinacy.Theta
public import UltimateL.Basic.UniversallyBaire.SuslinSets
public import UltimateL.Basic.UniversallyBaire.Threads

/-!
# Trees in Prikry extensions

Let `V` be a countable model of ZF and dependent choice, and let `μ` be a countably complete ultrafilter on a set `D`. If a set of reals of `V` is the trace on `V` of the projection of a tree in an
extension by the Prikry forcing of `μ`, then it is Suslin in `V` (`isSuslin_of_prikry`).

## The proof

Let `p` be a finite sequence of elements of `D`, and let `τ` be a name of a tree on `ω × θ`.

* `prkN D μ p k`: the iterated ultrafilter on the finite sequences. A set `E` is in it if almost all extensions of `p` of length `k` are in `E`, where the elements are chosen one after the other
  and "almost all" refers to `μ` at each step. It is an ultrafilter (`isUltOn_prkN`), and it is countably complete if `μ` is (`ctblCompl_prkN`).
* `prkN_lift`: a relation that passes to almost all one-step extensions passes to almost all longer sequences.
* `exists_prkTr_seq`: for countably many sets in these ultrafilters there is one function `Φ` such that the finite sequences of all conditions below `(p, Φ)` have their initial segments in the sets.
* `exists_norm_ult`: the functions from the finite sequences to a well-orderable set, modulo countably complete ultrafilters, are well-ordered under dependent choice.
* `IsPrkBr D μ p θ τ y k a`: the functions `a_i` on the finite sequences of length `k(i)` give initial segments of a branch over the real `y`. The value `a_i(q)` is a finite sequence of length
  `i + 1`, so the conditions on a branch relate only two successive functions. The reals with such a branch form a Suslin set (`isSuslin_isPrkBr`): a node of the tree is a sequence of ordinals
  that stand for the pairs `(k(i), a_i)`.
* `exists_isPrkBr`: if a condition forces that `y` is in the projection of the tree, then there are such functions, because for each `i` some length decides the initial segment of length `i + 1` of
  the leftmost branch over `y`.
* `IsPrkBr.exists_generic`: if there are such functions, then `y` is in the projection of the tree in some generic extension. The finite sequence `q` decides the statements `(y ↾ (i+1), a_i(q)) ∈ τ`
  (`prk_decide`), and the functions for all `i` have a common lower bound by countable completeness.

Dependent choice is used in the form `DC V`. It is needed for the well-order of the functions modulo an ultrafilter and for the choice of representatives. `DC.exists_seq` is countable choice.

## References

* K. Prikry, *Changing measurable into accessible cardinals*, Dissertationes Mathematicae 68 (1970).
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 6.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Countable choice and ultrafilters -/

section Choice

variable {S X U k l : V}

/-- **Countable choice** follows from dependent choice. -/
theorem DC.exists_seq (hDC : DC V) {P : V → V → Prop} (h : ∀ n, n ∈ (omega : V) → ∃ x, x ∈ S ∧ P n x)
    (hd : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) : ∃ f, IsFunc f omega S ∧ ∀ n, n ∈ (omega : V) → P n (app f n) := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hd hf hg
  have hm : ∀ n x, opair n x ∈ sep (prod omega S) (fun z => P (pfst z) (psnd z)) ↔ (n ∈ (omega : V) ∧ x ∈ S) ∧ P n x := fun n x => by
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  obtain ⟨x₀, hx₀, h0⟩ := h ∅ empty_mem_omega
  obtain ⟨f, hf, hf0, hf1⟩ := (hDC (sep (prod omega S) fun z => P (pfst z) (psnd z))).exists_seq (R := fun y z => pfst z = succ (pfst y))
    ((hm _ _).2 ⟨⟨empty_mem_omega, hx₀⟩, h0⟩) fun z hz => by
      obtain ⟨n, x, hn, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
      obtain ⟨y, hy, h1⟩ := h _ (succ_mem_omega hn)
      exact ⟨opair (succ n) y, (hm _ _).2 ⟨⟨succ_mem_omega hn, hy⟩, h1⟩, by rw [pfst_opair, pfst_opair]⟩
  have h2 : ∀ n, n ∈ (omega : V) → pfst (app f n) = n := fun n hn => by
    refine omega_induction (P := fun n => pfst (app f n) = n) (by prove_def) (by rw [hf0, pfst_opair]) (fun n hn ih => ?_) hn
    rw [hf1 n hn, ih]
  have h3 : ∀ n, n ∈ (omega : V) → psnd (app f n) ∈ S ∧ P n (psnd (app f n)) := fun n hn => by
    have h4 := hf.app_mem hn
    obtain ⟨i, x, -, -, h5⟩ := mem_prod.1 ((mem_sep).1 h4).1
    have h6 := h2 n hn
    rw [h5, pfst_opair] at h6
    rw [h5, h6, hm] at h4
    rw [h5, psnd_opair]
    exact ⟨h4.1.2, h4.2⟩
  exact ⟨lam omega fun n => psnd (app f n), (isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact (h3 n hn).1, fun n hn => by rw [app_lam hn]; exact (h3 n hn).2⟩

/-- Induction on the natural numbers from `l` on. -/
theorem omega_induction_above {P : V → Prop} (hl : l ∈ (omega : V)) (h0 : P l) (h1 : ∀ k, k ∈ (omega : V) → l ⊆ k → P k → P (succ k)) (hk : k ∈ (omega : V)) (hlk : l ⊆ k)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : P k := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  have hO := isOrd_of_mem_omega hl
  refine omega_induction (P := fun k => l ⊆ k → P k) (by prove_def) (fun h => ?_) (fun k hk ih h => ?_) hk hlk
  · rwa [← show l = ∅ from eq_empty_iff.2 fun z hz => notMem_empty z (h z hz)]
  · rcases (hO.subset_iff (isOrd_of_mem_omega (succ_mem_omega hk))).1 h with h2 | h2
    · have h3 := (hO.mem_succ_iff (isOrd_of_mem_omega hk)).1 h2
      exact h1 k hk h3 (ih h3)
    · exact h2 ▸ h0

/-- A set in an ultrafilter that is given by a condition: a weaker condition gives a set in the ultrafilter. -/
theorem IsUltOn.ae_mono (hU : IsUltOn X U) {P Q : V → Prop} (h : sep X P ∈ U) (hPQ : ∀ x, x ∈ X → P x → Q x) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : sep X Q ∈ U :=
  hU.up _ _ h (fun x hx => by obtain ⟨h1, h2⟩ := (mem_sep hP).1 hx; exact (mem_sep hQ).2 ⟨h1, hPQ x h1 h2⟩) fun x hx => ((mem_sep hQ).1 hx).1

theorem IsUltOn.ae_and (hU : IsUltOn X U) {P Q R : V → Prop} (h : sep X P ∈ U) (h' : sep X Q ∈ U) (hPQ : ∀ x, x ∈ X → P x → Q x → R x)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) (hR : DP fun c : Fin 1 → V => R (c 0) := by prove_def) :
    sep X R ∈ U :=
  hU.up _ _ (hU.inter _ _ h h') (fun x hx => by
    obtain ⟨h1, h2⟩ := mem_inter.1 hx
    exact (mem_sep hR).2 ⟨((mem_sep hP).1 h1).1, hPQ x ((mem_sep hP).1 h1).1 ((mem_sep hP).1 h1).2 ((mem_sep hQ).1 h2).2⟩) fun x hx => ((mem_sep hR).1 hx).1

theorem IsUltOn.ae_mem (hU : IsUltOn X U) {E : V} (h : E ∈ U) : sep X (fun x => x ∈ E) ∈ U := by
  rwa [show sep X (fun x => x ∈ E) = E from SetModel.ext fun x => by rw [mem_sep]; exact and_iff_right_of_imp (hU.sub E h x)]

theorem IsUltOn.ae_not (hU : IsUltOn X U) {P : V → Prop} (h : sep X P ∉ U) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : sep X (fun x => ¬ P x) ∈ U := by
  have h1 := (hU.dich (sep X P) fun x hx => ((mem_sep hP).1 hx).1).resolve_left h
  rwa [show X \ sep X P = sep X fun x => ¬ P x from SetModel.ext fun x => by
    rw [mem_sdiff, mem_sep hP, mem_sep hP.not]; exact and_congr_right fun hx => not_congr (and_iff_right hx)] at h1

theorem IsUltOn.ae_exists (hU : IsUltOn X U) {P : V → Prop} (h : sep X P ∈ U) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : ∃ x, x ∈ X ∧ P x := by
  obtain ⟨x, hx⟩ := hU.nonempty h
  exact ⟨x, (mem_sep hP).1 hx⟩

end Choice

/-! ### The iterated ultrafilters -/

/-- The finite sequences such that almost all one-step extensions are in `E`. -/
noncomputable def prkB (D μ E : V) : V := sep (FinSeq D) fun q => sep D (fun d => snoc q d ∈ E) ∈ μ

@[defn] protected theorem DT.prkB {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => prkB (f c) (g c) (h c) := by
  unfold SetModel.prkB; prove_def

open Classical in
/-- The iterated ultrafilter: for `k ≥ dom p` the sets that contain almost all extensions of `p` of length `k`, one element after the other. For `k ≤ dom p` it is the principal ultrafilter
of `p`. -/
noncomputable def prkN (D μ p k : V) : V :=
  natRec (sep (power (FinSeq D)) fun E => p ∈ E) (fun j N => if j ∈ dom p then N else sep (power (FinSeq D)) fun E => prkB D μ E ∈ N) k

@[defn] protected theorem DT.prkN {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DT fun c => prkN (f c) (g c) (h c) (k c) := by
  classical
  unfold SetModel.prkN
  exact DT.natRec (by prove_def) (.ite (by prove_def) (by prove_def) (by prove_def)) hk

section Iterated

variable {D μ p q k m E : V}

theorem prkN_dom (hp : p ∈ FinSeq D) : prkN D μ p (dom p) = sep (power (FinSeq D)) fun E => p ∈ E := by
  classical
  have hH : DT fun c : Fin 2 → V => if c 0 ∈ dom p then c 1 else sep (power (FinSeq D)) fun E => prkB D μ E ∈ c 1 := .ite (by prove_def) (by prove_def) (by prove_def)
  have hO := isOrd_of_mem_omega (mem_FinSeq_dom hp).1
  refine omega_induction (P := fun k => k ⊆ dom p → prkN D μ p k = sep (power (FinSeq D)) fun E => p ∈ E) (by prove_def) (fun _ => natRec_empty hH) (fun k hk ih h => ?_)
    (mem_FinSeq_dom hp).1 (Subset.refl _)
  have h1 := h k (by simp)
  exact (natRec_succ hH hk).trans ((ite_eq_left h1).trans (ih (hO.1 k h1)))

theorem mem_prkN_dom (hp : p ∈ FinSeq D) : E ∈ prkN D μ p (dom p) ↔ E ⊆ FinSeq D ∧ p ∈ E := by rw [prkN_dom hp, mem_sep, mem_power]

theorem mem_prkN_succ (hk : k ∈ (omega : V)) (hpk : dom p ⊆ k) : E ∈ prkN D μ p (succ k) ↔ E ⊆ FinSeq D ∧ prkB D μ E ∈ prkN D μ p k := by
  classical
  have hH : DT fun c : Fin 2 → V => if c 0 ∈ dom p then c 1 else sep (power (FinSeq D)) fun E => prkB D μ E ∈ c 1 := .ite (by prove_def) (by prove_def) (by prove_def)
  have h1 : prkN D μ p (succ k) = sep (power (FinSeq D)) fun E => prkB D μ E ∈ prkN D μ p k :=
    (natRec_succ hH hk).trans (ite_eq_right fun h => mem_irrefl _ (hpk k h))
  rw [h1, mem_sep, mem_power]

theorem mem_prkB : q ∈ prkB D μ E ↔ q ∈ FinSeq D ∧ sep D (fun d => snoc q d ∈ E) ∈ μ := mem_sep

variable (hμ : IsUltOn D μ) (hp : p ∈ FinSeq D)

include hμ hp

/-- The iterated ultrafilters are ultrafilters. -/
theorem isUltOn_prkN (hk : k ∈ (omega : V)) (hpk : dom p ⊆ k) : IsUltOn (FinSeq D) (prkN D μ p k) := by
  refine omega_induction_above (P := fun k => IsUltOn (FinSeq D) (prkN D μ p k)) (mem_FinSeq_dom hp).1 ?_ (fun k hk hpk ih => ?_) hk hpk
  · constructor
    · exact fun Z hZ => ((mem_prkN_dom hp).1 hZ).1
    · exact fun Z Z' hZ h h' => (mem_prkN_dom hp).2 ⟨h', h _ ((mem_prkN_dom hp).1 hZ).2⟩
    · exact fun Z Z' hZ hZ' => (mem_prkN_dom hp).2 ⟨fun z hz => ((mem_prkN_dom hp).1 hZ).1 z (mem_inter.1 hz).1,
        mem_inter.2 ⟨((mem_prkN_dom hp).1 hZ).2, ((mem_prkN_dom hp).1 hZ').2⟩⟩
    · intro Z hZ
      by_cases h : p ∈ Z
      · exact .inl ((mem_prkN_dom hp).2 ⟨hZ, h⟩)
      · exact .inr ((mem_prkN_dom hp).2 ⟨fun z hz => (mem_sdiff.1 hz).1, mem_sdiff.2 ⟨hp, h⟩⟩)
    · exact fun h => notMem_empty _ ((mem_prkN_dom hp).1 h).2
  · have hs := fun {E : V} => mem_prkN_succ (D := D) (μ := μ) (E := E) hk hpk
    have hB : ∀ E, prkB D μ E ⊆ FinSeq D := fun E q hq => (mem_prkB.1 hq).1
    constructor
    · exact fun Z hZ => (hs.1 hZ).1
    · exact fun Z Z' hZ h h' => hs.2 ⟨h', ih.up _ _ (hs.1 hZ).2 (fun q hq => mem_prkB.2 ⟨(mem_prkB.1 hq).1, sep_mem_mono hμ (mem_prkB.1 hq).2 fun d _ hd => h _ hd⟩) (hB _)⟩
    · exact fun Z Z' hZ hZ' => hs.2 ⟨fun z hz => (hs.1 hZ).1 z (mem_inter.1 hz).1, ih.up _ _ (ih.inter _ _ (hs.1 hZ).2 (hs.1 hZ').2) (fun q hq => by
        obtain ⟨h1, h2⟩ := mem_inter.1 hq
        exact mem_prkB.2 ⟨(mem_prkB.1 h1).1, hμ.ae_and (mem_prkB.1 h1).2 (mem_prkB.1 h2).2 fun d _ hd hd' => mem_inter.2 ⟨hd, hd'⟩⟩) (hB _)⟩
    · intro Z hZ
      rcases ih.dich _ (hB Z) with h | h
      · exact .inl (hs.2 ⟨hZ, h⟩)
      · refine .inr (hs.2 ⟨fun z hz => (mem_sdiff.1 hz).1, ih.up _ _ h (fun q hq => ?_) (hB _)⟩)
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hq
        exact mem_prkB.2 ⟨h1, hμ.ae_mono (hμ.ae_not fun h3 => h2 (mem_prkB.2 ⟨h1, h3⟩)) fun d hd h3 => mem_sdiff.2 ⟨snoc_mem_FinSeq h1 hd, h3⟩⟩
    · have h0 : prkB D μ ∅ = ∅ := eq_empty_iff.2 fun q hq => by
        obtain ⟨d, -, hd⟩ := hμ.ae_exists (mem_prkB.1 hq).2
        exact notMem_empty _ hd
      exact fun h => ih.ne (h0 ▸ (hs.1 h).2)

/-- Almost all sequences for the iterated ultrafilter with index `k` are extensions of `p` of length `k`. -/
theorem prkN_above (hk : k ∈ (omega : V)) (hpk : dom p ⊆ k) : sep (FinSeq D) (fun q => p ⊆ q ∧ dom q = k) ∈ prkN D μ p k := by
  refine omega_induction_above (P := fun k => sep (FinSeq D) (fun q => p ⊆ q ∧ dom q = k) ∈ prkN D μ p k) (mem_FinSeq_dom hp).1 ?_ (fun k hk hpk ih => ?_) hk hpk
  · exact (mem_prkN_dom hp).2 ⟨fun q hq => ((mem_sep).1 hq).1, (mem_sep).2 ⟨hp, Subset.refl _, rfl⟩⟩
  · refine (mem_prkN_succ hk hpk).2 ⟨fun q hq => ((mem_sep).1 hq).1, (isUltOn_prkN hμ hp hk hpk).up _ _ ih (fun q hq => ?_) fun q hq => (mem_prkB.1 hq).1⟩
    obtain ⟨h1, h2, h3⟩ := (mem_sep).1 hq
    refine mem_prkB.2 ⟨h1, hμ.up _ _ hμ.top_mem (fun d hd => (mem_sep).2 ⟨hd, (mem_sep).2 ⟨snoc_mem_FinSeq h1 hd, fun z hz => subset_snoc q d z (h2 z hz), ?_⟩⟩)
      fun d hd => ((mem_sep).1 hd).1⟩
    rw [dom_snoc h1 hd, h3]

/-- The iterated ultrafilters are countably complete if `μ` is. -/
theorem ctblCompl_prkN (hc : CtblCompl D μ) (hk : k ∈ (omega : V)) (hpk : dom p ⊆ k) : CtblCompl (FinSeq D) (prkN D μ p k) := by
  refine omega_induction_above (P := fun k => CtblCompl (FinSeq D) (prkN D μ p k)) (mem_FinSeq_dom hp).1 ?_ (fun k hk hpk ih => ?_) hk hpk
  · exact fun B hB => (mem_prkN_dom hp).2 ⟨fun q hq => ((mem_sep).1 hq).1, (mem_sep).2 ⟨hp, fun i hi => ((mem_prkN_dom hp).1 (hB i hi)).2⟩⟩
  · intro B hB
    have h1 := ih (lam omega fun i => prkB D μ (app B i)) fun i hi => by rw [app_lam hi]; exact ((mem_prkN_succ hk hpk).1 (hB i hi)).2
    refine (mem_prkN_succ hk hpk).2 ⟨fun q hq => ((mem_sep).1 hq).1, (isUltOn_prkN hμ hp hk hpk).up _ _ h1 (fun q hq => ?_) fun q hq => (mem_prkB.1 hq).1⟩
    obtain ⟨h2, h3⟩ := (mem_sep).1 hq
    have h4 := hc (lam omega fun i => sep D fun d => snoc q d ∈ app B i) fun i hi => by
      have h5 := h3 i hi
      rw [app_lam hi] at h5 ⊢; exact (mem_prkB.1 h5).2
    refine mem_prkB.2 ⟨h2, hμ.up _ _ h4 (fun d hd => ?_) fun d hd => ((mem_sep).1 hd).1⟩
    obtain ⟨h5, h6⟩ := (mem_sep).1 hd
    refine (mem_sep).2 ⟨h5, (mem_sep).2 ⟨snoc_mem_FinSeq h2 h5, fun i hi => ?_⟩⟩
    have h7 := h6 i hi
    rw [app_lam hi] at h7
    exact ((mem_sep).1 h7).2

/-- Let `R(r, q)` be a relation that passes from `q` to almost all one-step extensions of `q`. If `R(q, q)` for almost all `q` of length `k`, then `R(q ↾ k, q)` for almost all `q` of
length `m ≥ k`. -/
theorem prkN_lift {R : V → V → Prop} (hk : k ∈ (omega : V)) (hpk : dom p ⊆ k) (hm : m ∈ (omega : V)) (hkm : k ⊆ m) (h : sep (FinSeq D) (fun q => R q q) ∈ prkN D μ p k)
    (hR : ∀ r q, q ∈ FinSeq D → R r q → sep D (fun d => R r (snoc q d)) ∈ μ) (hd : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    sep (FinSeq D) (fun q => R (rst q k) q) ∈ prkN D μ p m := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) := fun hf hg => DP.comp₂ hd hf hg
  refine omega_induction_above (P := fun m => sep (FinSeq D) (fun q => R (rst q k) q) ∈ prkN D μ p m) hk ?_ (fun m hm hkm ih => ?_) hm hkm
  · refine (isUltOn_prkN hμ hp hk hpk).ae_and h (prkN_above hμ hp hk hpk) fun q hq h1 h2 => ?_
    rwa [← h2.2, (mem_FinSeq_dom hq).2.rst_self]
  · have hpm : dom p ⊆ m := fun z hz => hkm z (hpk z hz)
    refine (mem_prkN_succ hm hpm).2 ⟨fun q hq => ((mem_sep).1 hq).1, (isUltOn_prkN hμ hp hm hpm).up _ _ ((isUltOn_prkN hμ hp hm hpm).inter _ _ ih (prkN_above hμ hp hm hpm))
      (fun q hq => ?_) fun q hq => (mem_prkB.1 hq).1⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 hq
    obtain ⟨h3, h4⟩ := (mem_sep).1 h1
    refine mem_prkB.2 ⟨h3, hμ.ae_mono (hR _ _ h3 h4) fun d hd h5 => (mem_sep).2 ⟨snoc_mem_FinSeq h3 hd, ?_⟩⟩
    rwa [rst_snoc_of_subset h3 hd (((mem_sep).1 h2).2.2 ▸ hkm)]

/-- Restriction to a shorter length. -/
theorem prkN_rst (hk : k ∈ (omega : V)) (hpk : dom p ⊆ k) (hm : m ∈ (omega : V)) (hkm : k ⊆ m) (hE : E ∈ prkN D μ p k) :
    sep (FinSeq D) (fun q => rst q k ∈ E) ∈ prkN D μ p m :=
  prkN_lift hμ hp hk hpk hm hkm (R := fun r _ => r ∈ E) ((isUltOn_prkN hμ hp hk hpk).ae_mem hE)
    fun _ _ _ h => hμ.up _ _ hμ.top_mem (fun _ hd => (mem_sep).2 ⟨hd, h⟩) fun _ hd => ((mem_sep).1 hd).1

end Iterated

/-! ### Sets for almost all branches -/

/-- The elements of the finite sequence `q` after those of `p` are in the sets that `Φ` gives. -/
def PrkTr (p Φ q : V) : Prop := ∀ i, i ∈ dom q → i ∉ dom p → app q i ∈ app Φ (rst q i)

@[defn] protected theorem DP.prkTr {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => PrkTr (f c) (g c) (h c) := by
  unfold PrkTr; prove_def

section Branches

variable {D μ p q k Φ Ψ E : V}

/-- A finite sequence contained in `q` is contained in each longer initial segment of `q`. -/
theorem subset_rst (hp : p ∈ FinSeq D) (hq : q ∈ FinSeq D) (hpq : p ⊆ q) (hpk : dom p ⊆ k) : p ⊆ SetModel.rst q k := by
  rw [← rst_dom_of_subset hp hq hpq]
  exact fun z hz => by
    obtain ⟨h, x, hx, h'⟩ := mem_rst_iff.1 hz
    exact mem_rst_iff.2 ⟨h, x, hpk x hx, h'⟩

theorem PrkTr.rst (h : PrkTr p Φ q) (hq : q ∈ FinSeq D) (hk : k ∈ (omega : V)) (hkq : k ⊆ dom q) : PrkTr p Φ (rst q k) := fun i hi hip => by
  rw [(rst_mem_FinSeq_of_subset hq hk hkq).2] at hi
  rw [(mem_FinSeq_dom hq).2.app_rst hkq hi, rst_rst ((isOrd_of_mem_omega hk).1 i hi)]
  exact h i (hkq i hi) hip

theorem PrkTr.mono (h : PrkTr p Φ q) (hq : q ∈ FinSeq D) (hΦ : ∀ s, s ∈ FinSeq D → app Φ s ⊆ app Ψ s) : PrkTr p Ψ q := fun i hi hip =>
  hΦ _ (rst_mem_FinSeq_of_subset hq (isOrd_omega.trans hi (mem_FinSeq_dom hq).1) ((isOrd_of_mem_omega (mem_FinSeq_dom hq).1).1 i hi)).1 _ (h i hi hip)

variable (hμ : IsUltOn D μ) (hp : p ∈ FinSeq D)

include hμ hp

/-- A set in an iterated ultrafilter contains all sequences whose elements are in the sets that some function gives. -/
theorem exists_prkTr (hk : k ∈ (omega : V)) (hpk : dom p ⊆ k) (hE : E ∈ prkN D μ p k) :
    ∃ Φ, IsFunc Φ (FinSeq D) μ ∧ ∀ q, q ∈ FinSeq D → p ⊆ q → dom q = k → PrkTr p Φ q → q ∈ E := by
  refine omega_induction_above (P := fun k => ∀ E, E ∈ prkN D μ p k → ∃ Φ, IsFunc Φ (FinSeq D) μ ∧ ∀ q, q ∈ FinSeq D → p ⊆ q → dom q = k → PrkTr p Φ q → q ∈ E)
    (mem_FinSeq_dom hp).1 (fun E hE => ?_) (fun k hk hpk ih E hE => ?_) hk hpk (by prove_def) E hE
  · refine ⟨lam (FinSeq D) fun _ => D, (isFn_lam _).isFunc fun s hs => by rw [app_lam (F := fun _ => D) hs]; exact hμ.top_mem, fun q hq hpq hd _ => ?_⟩
    have h1 := rst_dom_of_subset hp hq hpq
    rw [← hd, (mem_FinSeq_dom hq).2.rst_self] at h1
    exact h1 ▸ ((mem_prkN_dom hp).1 hE).2
  · obtain ⟨Φ, hΦ, h1⟩ := ih _ ((mem_prkN_succ hk hpk).1 hE).2
    have h2 : IsFunc (lam (FinSeq D) fun q => sep D fun d => q ∈ prkB D μ E → snoc q d ∈ E) (FinSeq D) μ := (isFn_lam _).isFunc fun q hq => by
      rw [app_lam hq]
      by_cases h : q ∈ prkB D μ E
      · exact hμ.ae_mono (mem_prkB.1 h).2 fun d _ hd _ => hd
      · exact hμ.up _ _ hμ.top_mem (fun d hd => (mem_sep).2 ⟨hd, fun h' => (h h').elim⟩) fun d hd => ((mem_sep).1 hd).1
    refine ⟨_, isFunc_prkI hμ hΦ h2, fun q hq hpq hd ht => ?_⟩
    have hkq : k ∈ dom q := by rw [hd]; simp
    have hkq' : k ⊆ dom q := (isOrd_of_mem_omega (mem_FinSeq_dom hq).1).1 k hkq
    obtain ⟨h3, h4⟩ := rst_mem_FinSeq_of_subset hq hk hkq'
    have h5 : p ⊆ SetModel.rst q k := subset_rst hp hq hpq hpk
    have h6 := h1 _ h3 h5 h4 ((ht.rst hq hk hkq').mono h3 fun s hs z hz => by rw [app_prkI hs] at hz; exact (mem_inter.1 hz).1)
    have h7 := ht k hkq fun h => mem_irrefl _ (hpk k h)
    rw [app_prkI h3, app_lam h3] at h7
    have h8 := ((mem_sep).1 (mem_inter.1 h7).2).2 h6
    rwa [snoc_rst_of_mem hq hkq, ← hd, (mem_FinSeq_dom hq).2.rst_self] at h8

/-- **Sets for almost all branches.** For a sequence of sets `E(n)` in the iterated ultrafilters with index `K(n)` there is one function `Φ` such that the restrictions to `K(n)` of all sequences
whose elements are in the sets that `Φ` gives are in `E(n)`. -/
theorem exists_prkTr_seq (hDC : DC V) (hc : CtblCompl D μ) {K E : V → V} (h : ∀ n, n ∈ (omega : V) → K n ∈ (omega : V) ∧ dom p ⊆ K n ∧ E n ∈ prkN D μ p (K n))
    (hK : DT fun c : Fin 1 → V => K (c 0) := by prove_def) (hE : DT fun c : Fin 1 → V => E (c 0) := by prove_def) :
    ∃ Φ, IsFunc Φ (FinSeq D) μ ∧ ∀ q, q ∈ FinSeq D → p ⊆ q → PrkTr p Φ q → ∀ n, n ∈ (omega : V) → K n ⊆ dom q → rst q (K n) ∈ E n := by
  have hK' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => K (f c) := fun hf => hK.subst (t := fun _ => _) fun _ => hf
  have hE' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => E (f c) := fun hf => hE.subst (t := fun _ => _) fun _ => hf
  obtain ⟨f, hf, h1⟩ := hDC.exists_seq (S := funcs (FinSeq D) μ) (P := fun n Φ => ∀ q, q ∈ FinSeq D → p ⊆ q → dom q = K n → PrkTr p Φ q → q ∈ E n) fun n hn => by
    obtain ⟨h1, h2, h3⟩ := h n hn
    obtain ⟨Φ, hΦ, h4⟩ := exists_prkTr hμ hp h1 h2 h3
    exact ⟨Φ, mem_funcs.2 hΦ, h4⟩
  refine ⟨prkF D omega fun n => app f n, isFunc_prkF hμ hc (.refl _) fun n hn => mem_funcs.1 (hf.app_mem hn), fun q hq hpq ht n hn hnq => ?_⟩
  obtain ⟨h2, h3, -⟩ := h n hn
  obtain ⟨h4, h5⟩ := rst_mem_FinSeq_of_subset hq h2 hnq
  exact h1 n hn _ h4 (subset_rst hp hq hpq h3) h5 ((ht.rst hq h2 hnq).mono h4 fun s hs => app_prkF_subset (F := fun n => app f n) hn hs)

end Branches

/-! ### Functions modulo a sequence of ultrafilters -/

/-- **Functions into a well-orderable set modulo countably complete ultrafilters.** Let `U(k)`, `k ∈ I ⊆ ω`, be countably complete ultrafilters on `Q`, and let `W` inject into an ordinal. Under
dependent choice there is a function `g` with ordinal values on the pairs `(k, a)`, `a : Q → W`, such that two pairs have the same value if and only if the numbers are the same and the functions
agree almost everywhere. -/
theorem exists_norm_ult (hDC : DC V) {I Q W j γ : V} {U : V → V} (hI : I ⊆ (omega : V)) (hU : ∀ k, k ∈ I → IsUltOn Q (U k)) (hc : ∀ k, k ∈ I → CtblCompl Q (U k))
    (hγ : IsOrd γ) (hj : IsInj j W γ) (hd : DT fun c : Fin 1 → V => U (c 0) := by prove_def) :
    ∃ g α, IsNm (prod I (funcs Q W)) g α ∧ ∀ k k' a a', k ∈ I → k' ∈ I → IsFunc a Q W → IsFunc a' Q W →
      (app g (opair k a) = app g (opair k' a') ↔ k = k' ∧ sep Q (fun q => app a q = app a' q) ∈ U k) := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => U (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  have hm : ∀ z, z ∈ prod I (funcs Q W) → pfst z ∈ I ∧ IsFunc (psnd z) Q W := fun z hz => by
    obtain ⟨k, a, hk, ha, rfl⟩ := mem_prod.1 hz
    rw [pfst_opair, psnd_opair]; exact ⟨hk, mem_funcs.1 ha⟩
  have hO : ∀ z q, z ∈ prod I (funcs Q W) → q ∈ Q → IsOrd (app j (app (psnd z) q)) := fun z q hz hq => hγ.mem (hj.1.app_mem ((hm z hz).2.app_mem hq))
  have hkO : ∀ z, z ∈ prod I (funcs Q W) → IsOrd (pfst z) := fun z hz => isOrd_of_mem_omega (hI _ (hm z hz).1)
  let L : V → V → Prop := fun z z' => sep Q (fun q => app j (app (psnd z) q) ⊆ app j (app (psnd z') q)) ∈ U (pfst z)
  have hL : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => L (f c) (g c) := fun hf hg => by
    change DP fun c => sep Q (fun q => app j (app (psnd _) q) ⊆ app j (app (psnd _) q)) ∈ U (pfst _); prove_def
  -- if the comparison fails, the strict comparison holds almost everywhere
  have hn : ∀ z z', z ∈ prod I (funcs Q W) → z' ∈ prod I (funcs Q W) → ¬ L z z' → sep Q (fun q => app j (app (psnd z') q) ∈ app j (app (psnd z) q)) ∈ U (pfst z) :=
    fun z z' hz hz' h => (hU _ (hm z hz).1).ae_mono ((hU _ (hm z hz).1).ae_not h) fun q hq h1 => by
      rwa [← (hO z' q hz' hq).not_mem_iff (hO z q hz hq), not_not] at h1
  obtain ⟨g, α, hg, h1⟩ := exists_norm (X := prod I (funcs Q W)) (R := fun z z' => pfst z ∈ pfst z' ∨ (pfst z = pfst z' ∧ L z z'))
    (fun z z' hz hz' => by
      rcases (hkO z hz).mem_or_subset (hkO z' hz') with h | h
      · exact .inl (.inl h)
      · rcases ((hkO z' hz').subset_iff (hkO z hz)).1 h with h | h
        · exact .inr (.inl h)
        · by_cases h2 : L z z'
          · exact .inl (.inr ⟨h.symm, h2⟩)
          · refine .inr (.inr ⟨h, ?_⟩)
            have h3 := (hU _ (hm z hz).1).ae_mono (hn z z' hz hz' h2) (Q := fun q => app j (app (psnd z') q) ⊆ app j (app (psnd z) q)) fun q hq h4 => (hO z q hz hq).1 _ h4
            rwa [← h] at h3)
    (fun x y z hx hy hz h h' => by
      rcases h with h | ⟨h, h2⟩ <;> rcases h' with h' | ⟨h', h3⟩
      · exact .inl ((hkO z hz).trans h h')
      · exact .inl (h' ▸ h)
      · exact .inl (h ▸ h')
      · refine .inr ⟨h.trans h', (hU _ (hm x hx).1).ae_and h2 (Q := fun q => app j (app (psnd y) q) ⊆ app j (app (psnd z) q)) (by rw [h]; exact h3) fun q _ h4 h5 w hw => h5 w (h4 w hw)⟩)
    (fun B hB ⟨x₀, hx₀⟩ => by
      obtain ⟨k, hk, ⟨x₁, hx₁, rfl⟩, hmin⟩ := (hkO _ (hB _ hx₀)).exists_least (P := fun k => ∃ x, x ∈ B ∧ pfst x = k) ⟨x₀, hx₀, rfl⟩
      by_contra hcon
      push Not at hcon
      have hB' : ∀ z, z ∈ sep B (fun z => pfst z = pfst x₁) ↔ z ∈ B ∧ pfst z = pfst x₁ := fun z => mem_sep
      obtain ⟨f, hf, -, hf1⟩ := (hDC (sep B fun z => pfst z = pfst x₁)).exists_seq
        (R := fun z y => sep Q (fun q => app j (app (psnd y) q) ∈ app j (app (psnd z) q)) ∈ U (pfst z)) ((hB' _).2 ⟨hx₁, rfl⟩) fun z hz => by
          obtain ⟨hz, hzk⟩ := (hB' z).1 hz
          obtain ⟨y, hy, h2, h3⟩ := hcon z hz
          have h4 : pfst y = pfst z := by
            rcases ((hkO _ (hB _ hy)).subset_iff (hkO _ (hB _ hz))).1 (((hkO _ (hB _ hz)).not_mem_iff (hkO _ (hB _ hy))).1 h2) with h5 | h5
            · exact (hmin _ (hzk ▸ h5) ⟨y, hy, rfl⟩).elim
            · exact h5
          exact ⟨y, (hB' y).2 ⟨hy, h4.trans hzk⟩, hn z y (hB _ hz) (hB _ hy) (h3 h4.symm)⟩
      have hI1 := (hm _ (hB _ hx₁)).1
      have h2 := hc _ hI1 (lam omega fun n => sep Q fun q => app j (app (psnd (app f (succ n))) q) ∈ app j (app (psnd (app f n)) q)) fun n hn => by
        have h3 := hf1 n hn
        rw [((hB' _).1 (hf.app_mem hn)).2] at h3
        rw [app_lam hn]; exact h3
      obtain ⟨q, -, h3⟩ := (hU _ hI1).ae_exists h2
      refine not_descending_from (F := fun n => app j (app (psnd (app f n)) q)) (by prove_def) empty_mem_omega fun n hn _ => ?_
      have h4 := h3 n hn
      rw [app_lam hn] at h4
      exact ((mem_sep).1 h4).2) (by prove_def)
  refine ⟨g, α, hg, fun k k' a a' hk hk' ha ha' => ?_⟩
  have hz := opair_mem_prod.2 ⟨hk, mem_funcs.2 ha⟩
  have hz' := opair_mem_prod.2 ⟨hk', mem_funcs.2 ha'⟩
  have h2 : app g (opair k a) = app g (opair k' a') ↔ app g (opair k a) ⊆ app g (opair k' a') ∧ app g (opair k' a') ⊆ app g (opair k a) :=
    ⟨fun h => ⟨h ▸ Subset.refl _, h ▸ Subset.refl _⟩, fun h => Subset.antisymm h.1 h.2⟩
  rw [h2, ← h1 _ _ hz hz', ← h1 _ _ hz' hz]
  simp only [L, pfst_opair, psnd_opair]
  constructor
  · rintro ⟨h | ⟨rfl, h⟩, h' | ⟨h3, h'⟩⟩
    · exact (mem_irrefl _ ((isOrd_of_mem_omega (hI _ hk)).trans h h')).elim
    · exact (mem_irrefl _ (h3 ▸ h)).elim
    · exact (mem_irrefl _ h').elim
    · exact ⟨rfl, (hU _ hk).ae_and h h' fun q hq h4 h5 => hj.2 _ _ (ha.app_mem hq) (ha'.app_mem hq) (Subset.antisymm h4 h5)⟩
  · rintro ⟨rfl, h⟩
    exact ⟨.inr ⟨rfl, (hU _ hk).ae_mono h fun q _ h4 => h4 ▸ Subset.refl _⟩, .inr ⟨rfl, (hU _ hk).ae_mono h fun q _ h4 => h4 ▸ Subset.refl _⟩⟩

/-! ### Branches given by functions on finite sequences -/

/-- The formula `v₀ ∈ v₁`. -/
def elF : L.BoundedFormula Empty 2 := (Term.var (Sum.inr 0)) ∈' (Term.var (Sum.inr 1))

omit [IsZF V] in
theorem realize_elF {c : Fin 2 → V} : elF.Realize Empty.elim c ↔ c 0 ∈ c 1 := by simp [elF]

/-- The finite sequences `q` such that a condition `(q, Ψ)` forces `(s, a(q)) ∈ τ`, where `a(q)` has the length of `s`. -/
noncomputable def prkA (D μ τ s a : V) : V :=
  sep (FinSeq D) fun q => dom (app a q) = dom s ∧ q ∈ prkS D μ elF ![chk (opair s (app a q)), τ]

theorem dp_prkA {f g t s a q : (Fin n → V) → V} (hf : DT f) (hg : DT g) (ht : DT t) (hs : DT s) (ha : DT a) (hq : DT q) :
    DP fun c => q c ∈ prkS (f c) (g c) elF ![chk (opair (s c) (app (a c) (q c))), t c] := by
  have h := DP.mem hq (DT.prkS hf hg elF (v := fun i c => (![chk (opair (s c) (app (a c) (q c))), t c] : Fin 2 → V) i) fun i => by
    fin_cases i
    · exact DT.chk (.opair hs (.app ha hq))
    · exact ht)
  exact h

@[defn] protected theorem DT.prkA {f g t s a : (Fin n → V) → V} (hf : DT f) (hg : DT g) (ht : DT t) (hs : DT s) (ha : DT a) :
    DT fun c => prkA (f c) (g c) (t c) (s c) (a c) := by
  unfold SetModel.prkA
  exact DT.sep (by prove_def) (DP.and (by prove_def) (dp_prkA hf.comp_init hg.comp_init ht.comp_init hs.comp_init ha.comp_init (.var _)))

theorem mem_prkA {D μ τ s a q : V} : q ∈ prkA D μ τ s a ↔ q ∈ FinSeq D ∧ dom (app a q) = dom s ∧ q ∈ prkS D μ elF ![chk (opair s (app a q)), τ] :=
  mem_sep (DP.and (by prove_def) (dp_prkA (.const _) (.const _) (.const _) (.const _) (.const _) (.var _)))

/-- The numbers `k(i)` and the functions `a_i` on the finite sequences give a branch over `y` in the tree with name `τ`: almost all `q` of length `k(i)` force that `(y ↾ (i+1), a_i(q))` is in the
tree, and almost all `q` of length `k(i+1)` satisfy `a_i(q ↾ k(i)) ⊆ a_{i+1}(q)`. -/
def IsPrkBr (D μ p θ τ y k a : V) : Prop := (∀ i, i ∈ (omega : V) → app k i ∈ (omega : V) ∧ dom p ⊆ app k i ∧ app k i ⊆ app k (succ i)) ∧
  (∀ i, i ∈ (omega : V) → IsFunc (app a i) (FinSeq D) (FinSeq θ)) ∧
  (∀ i, i ∈ (omega : V) → prkA D μ τ (rst y (succ i)) (app a i) ∈ prkN D μ p (app k i)) ∧
  ∀ i, i ∈ (omega : V) → sep (FinSeq D) (fun q => app (app a i) (rst q (app k i)) ⊆ app (app a (succ i)) q) ∈ prkN D μ p (app k (succ i))

@[defn] protected theorem DP.isPrkBr {f g h t s y k a : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (ht : DT t) (hs : DT s) (hy : DT y) (hk : DT k) (ha : DT a) :
    DP fun c => IsPrkBr (f c) (g c) (h c) (t c) (s c) (y c) (k c) (a c) := by unfold IsPrkBr; prove_def

/-- The set of the reals with a branch of this kind is Suslin. -/
theorem isSuslin_isPrkBr {D μ p θ : V} (hμ : IsUltOn D μ) (hc : CtblCompl D μ) (hDC : DC V) (hp : p ∈ FinSeq D) (hθ : IsOrd θ) (τ : V) :
    IsSuslin (sep (Rl V) fun y => ∃ k a, IsPrkBr D μ p θ τ y k a) := by
  obtain ⟨γ, hγ, j, hj⟩ := (WellOrderable.of_ord hθ).finSeq
  have hI : ∀ k, k ∈ sep omega (fun k => dom p ⊆ k) ↔ k ∈ (omega : V) ∧ dom p ⊆ k := fun k => mem_sep
  have hU : ∀ k, k ∈ sep omega (fun k => dom p ⊆ k) → IsUltOn (FinSeq D) (prkN D μ p k) := fun k hk => isUltOn_prkN hμ hp ((hI k).1 hk).1 ((hI k).1 hk).2
  obtain ⟨g, α, hg, h1⟩ := exists_norm_ult hDC (I := sep omega fun k => dom p ⊆ k) (Q := FinSeq D) (U := prkN D μ p) (fun k hk => ((hI k).1 hk).1) hU
    (fun k hk => ctblCompl_prkN hμ hp hc ((hI k).1 hk).1 ((hI k).1 hk).2) hγ hj
  have hgm : ∀ {k a}, k ∈ (omega : V) → dom p ⊆ k → IsFunc a (FinSeq D) (FinSeq θ) → app g (opair k a) ∈ α := fun hk hpk ha =>
    hg.2.1.app_mem (opair_mem_prod.2 ⟨(hI _).2 ⟨hk, hpk⟩, mem_funcs.2 ha⟩)
  let C : V → V → V → Prop := fun i s t => ∃ k a, (k ∈ (omega : V) ∧ dom p ⊆ k ∧ IsFunc a (FinSeq D) (FinSeq θ)) ∧ app g (opair k a) = app t i ∧ prkA D μ τ s a ∈ prkN D μ p k ∧
    ∀ i', i' ∈ (omega : V) → i = succ i' → ∃ k' a', (k' ∈ (omega : V) ∧ dom p ⊆ k' ∧ IsFunc a' (FinSeq D) (FinSeq θ)) ∧ app g (opair k' a') = app t i' ∧ k' ⊆ k ∧
      sep (FinSeq D) (fun q => app a' (rst q k') ⊆ app a q) ∈ prkN D μ p k
  have hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2) := by
    change DP fun c : Fin 3 → V => ∃ k a, (k ∈ (omega : V) ∧ dom p ⊆ k ∧ IsFunc a (FinSeq D) (FinSeq θ)) ∧ app g (opair k a) = app (c 2) (c 0) ∧
      prkA D μ τ (c 1) a ∈ prkN D μ p k ∧ ∀ i', i' ∈ (omega : V) → c 0 = succ i' → ∃ k' a', (k' ∈ (omega : V) ∧ dom p ⊆ k' ∧ IsFunc a' (FinSeq D) (FinSeq θ)) ∧
        app g (opair k' a') = app (c 2) i' ∧ k' ⊆ k ∧ sep (FinSeq D) (fun q => app a' (rst q k') ⊆ app a q) ∈ prkN D μ p k
    prove_def
  refine ⟨iniTree α C, α, hg.1, isTreeOn_iniTree hC, SetModel.ext fun y => ?_⟩
  rw [mem_sep, mem_proj_iniTree_iff hC, mem_Rl]
  refine and_congr_right fun hy => ⟨fun ⟨k, a, hk, ha, h2, h3⟩ => ?_, fun ⟨η, hη, h2⟩ => ?_⟩
  · have hη : IsFunc (lam omega fun i => app g (opair (app k i) (app a i))) omega α := (isFn_lam _).isFunc fun i hi => by
      rw [app_lam hi]; exact hgm (hk i hi).1 (hk i hi).2.1 (ha i hi)
    have h4 : ∀ i m, m ∈ (omega : V) → i ∈ succ m → app (rst (lam omega fun i => app g (opair (app k i) (app a i))) (succ m)) i = app g (opair (app k i) (app a i)) := fun i m hm hi => by
      rw [hη.app_rst (mem_omega_subset (succ_mem_omega hm)) hi, app_lam (mem_omega_subset (succ_mem_omega hm) _ hi)]
    refine ⟨_, hη, fun i hi => ⟨app k i, app a i, ⟨(hk i hi).1, (hk i hi).2.1, ha i hi⟩, (h4 i i hi (by simp)).symm, h2 i hi, ?_⟩⟩
    rintro i' hi' rfl
    exact ⟨app k i', app a i', ⟨(hk i' hi').1, (hk i' hi').2.1, ha i' hi'⟩, (h4 i' _ hi (by simp)).symm, (hk i' hi').2.2, h3 i' hi'⟩
  · -- representatives of the values of the branch
    have h3 : ∀ i m, m ∈ (omega : V) → i ∈ succ m → app (rst η (succ m)) i = app η i := fun i m hm hi => hη.app_rst (mem_omega_subset (succ_mem_omega hm)) hi
    obtain ⟨f, hf, h4⟩ := hDC.exists_seq (S := prod (sep omega fun k => dom p ⊆ k) (funcs (FinSeq D) (FinSeq θ)))
      (P := fun i z => app g z = app η i ∧ prkA D μ τ (rst y (succ i)) (psnd z) ∈ prkN D μ p (pfst z)) fun i hi => by
        obtain ⟨k, a, ⟨hk, hpk, ha⟩, h5, h6, -⟩ := h2 i hi
        exact ⟨opair k a, opair_mem_prod.2 ⟨(hI k).2 ⟨hk, hpk⟩, mem_funcs.2 ha⟩, h5.trans (h3 i i hi (by simp)), by rwa [pfst_opair, psnd_opair]⟩
    have h5 : ∀ i, i ∈ (omega : V) → ∃ k a, app f i = opair k a ∧ (k ∈ (omega : V) ∧ dom p ⊆ k ∧ IsFunc a (FinSeq D) (FinSeq θ)) ∧ app g (opair k a) = app η i ∧
        prkA D μ τ (rst y (succ i)) a ∈ prkN D μ p k := fun i hi => by
      obtain ⟨k, a, hk, ha, h5⟩ := mem_prod.1 (hf.app_mem hi)
      obtain ⟨h6, h7⟩ := h4 i hi
      rw [h5] at h6 h7
      rw [pfst_opair, psnd_opair] at h7
      exact ⟨k, a, h5, ⟨((hI k).1 hk).1, ((hI k).1 hk).2, mem_funcs.1 ha⟩, h6, h7⟩
    -- the condition for two successive values
    have h6 : ∀ i k a k₁ a₁, i ∈ (omega : V) → app f i = opair k a → app f (succ i) = opair k₁ a₁ → k ⊆ k₁ ∧ sep (FinSeq D) (fun q => app a (rst q k) ⊆ app a₁ q) ∈ prkN D μ p k₁ := by
      intro i k a k₁ a₁ hi hfi hfi'
      obtain ⟨k', a', h7, ⟨hk, hpk, ha⟩, h8, -⟩ := h5 i hi
      obtain ⟨rfl, rfl⟩ := opair_inj.1 (h7.symm.trans hfi)
      obtain ⟨k₂, a₂, h7', ⟨hk₁, hpk₁, ha₁⟩, h8', -⟩ := h5 _ (succ_mem_omega hi)
      obtain ⟨rfl, rfl⟩ := opair_inj.1 (h7'.symm.trans hfi')
      obtain ⟨m, b, ⟨hm, hpm, hb⟩, h9, -, h10⟩ := h2 _ (succ_mem_omega hi)
      obtain ⟨m', b', ⟨hm', hpm', hb'⟩, h11, h12, h13⟩ := h10 i hi rfl
      rw [h3 _ _ (succ_mem_omega hi) (by simp), ← h8'] at h9
      rw [h3 _ _ (succ_mem_omega hi) (by simp), ← h8] at h11
      obtain ⟨rfl, h14⟩ := (h1 _ _ _ _ ((hI _).2 ⟨hm, hpm⟩) ((hI _).2 ⟨hk₁, hpk₁⟩) hb ha₁).1 h9
      obtain ⟨rfl, h15⟩ := (h1 _ _ _ _ ((hI _).2 ⟨hm', hpm'⟩) ((hI _).2 ⟨hk, hpk⟩) hb' ha).1 h11
      refine ⟨h12, ?_⟩
      have h16 := prkN_rst hμ hp hm' hpm' hm h12 h15
      have hUm := isUltOn_prkN hμ hp hm hpm
      refine hUm.ae_and (hUm.ae_and h13 h14 (R := fun q => app b' (rst q m') ⊆ app a₂ q) fun q _ h h' => h' ▸ h) h16 fun q _ h h' => ?_
      rwa [((mem_sep).1 h').2] at h
    refine ⟨lam omega fun i => pfst (app f i), lam omega fun i => psnd (app f i), fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨k, a, h7, ⟨hk, hpk, ha⟩, -⟩ := h5 i hi
      obtain ⟨k₁, a₁, h7', -⟩ := h5 _ (succ_mem_omega hi)
      rw [app_lam hi, app_lam (succ_mem_omega hi), h7, h7', pfst_opair, pfst_opair]
      exact ⟨hk, hpk, (h6 i k a k₁ a₁ hi h7 h7').1⟩
    · obtain ⟨k, a, h7, ⟨hk, hpk, ha⟩, -⟩ := h5 i hi
      rw [app_lam hi, h7, psnd_opair]; exact ha
    · obtain ⟨k, a, h7, -, -, h8⟩ := h5 i hi
      rw [app_lam hi, app_lam hi, h7, pfst_opair, psnd_opair]; exact h8
    · obtain ⟨k, a, h7, ⟨hk, hpk, ha⟩, -⟩ := h5 i hi
      obtain ⟨k₁, a₁, h7', -⟩ := h5 _ (succ_mem_omega hi)
      rw [app_lam hi, app_lam hi, app_lam (succ_mem_omega hi), app_lam (succ_mem_omega hi), h7, h7']
      simp only [pfst_opair, psnd_opair]
      exact (h6 i k a k₁ a₁ hi h7 h7').2

/-! ### Statements forced by a finite sequence -/

section Star

variable [Countable V] {D μ p q r k Φ : V} (hμ : IsUltOn D μ) {m : ℕ} {φ : L.BoundedFormula Empty n} {ψ : L.BoundedFormula Empty m} {v : Fin n → V} {w : Fin m → V}

/-- Two statements forced by conditions with the finite sequence `q` are true together in a generic extension. -/
theorem exists_generic_star (hΦ : IsFunc Φ (FinSeq D) μ) (h : q ∈ prkS D μ φ v) (h' : q ∈ prkS D μ ψ w) :
    ∃ H : Generic (prikry hμ), opair q Φ ∈ H ∧ (φ.Realize Empty.elim fun i => H.val (v i)) ∧ ψ.Realize Empty.elim fun i => H.val (w i) := by
  obtain ⟨Ψ, h1⟩ := mem_prkS.1 h
  obtain ⟨Ψ', h2⟩ := mem_prkS.1 h'
  obtain ⟨hq, hΨ⟩ := opair_mem_prkP.1 h1.mem
  obtain ⟨-, hΨ'⟩ := opair_mem_prkP.1 h2.mem
  have h3 := isFunc_prkI hμ hΨ hΨ'
  obtain ⟨H, hH⟩ := exists_generic (prikry hμ) (opair_mem_prkP.2 ⟨hq, isFunc_prkI hμ hΦ h3⟩)
  have h4 := H.up hH (le_prkI hμ hq hΦ h3).2
  exact ⟨H, H.up hH (le_prkI hμ hq hΦ h3).1, (H.realize_iff φ v).2 ⟨_, H.up h4 (le_prkI hμ hq hΨ hΨ').1, h1⟩, (H.realize_iff ψ w).2 ⟨_, H.up h4 (le_prkI hμ hq hΨ hΨ').2, h2⟩⟩

include hμ in
theorem prkS_mono (h : q ∈ prkS D μ φ v) (h' : ∀ H : Generic (prikry hμ), (φ.Realize Empty.elim fun i => H.val (v i)) → ψ.Realize Empty.elim fun i => H.val (w i)) :
    q ∈ prkS D μ ψ w := by
  obtain ⟨Ψ, h1⟩ := mem_prkS.1 h
  obtain ⟨h2, h3⟩ := (forces_iff (ℙ := prikry hμ)).1 h1
  exact mem_prkS.2 ⟨Ψ, (forces_iff (ℙ := prikry hμ)).2 ⟨h2, fun H hH => h' H (h3 H hH)⟩⟩

omit [Countable V] in
/-- Let `r` be an initial segment of the generic sequence such that a condition `(r, Ψ)` forces `φ(v)`. If a condition `(p, Φ)` in the filter, with `p` contained in `r`, has `Φ` below
`Φ_{φ,v}` at the extensions of `r`, then `φ(v)` is true in the extension. -/
theorem realize_of_mem_prkS (H : Generic (prikry hμ)) (h : opair p Φ ∈ H) (hk : k ∈ (omega : V)) (hpk : dom p ⊆ k) (hr : rst (prkSeq H.gen) (H.chkEmb k) = H.chkEmb r)
    (hS : r ∈ prkS D μ φ v) (hF : ∀ s, s ∈ FinSeq D → r ⊆ s → app Φ s ⊆ app (prkD D μ φ v) s) : φ.Realize Empty.elim fun i => H.val (v i) := by
  have hΦ := (Prikry.mem_FinSeq_of_mem h).2
  have h1 := Prikry.mem_of_segment h hk hpk hr hΦ fun s _ => .inl (Subset.refl _)
  refine (H.realize_iff φ v).2 ⟨_, h1, (prk_decide hμ φ v (Prikry.mem_FinSeq_of_mem h1).1 hΦ hF).resolve_right fun h2 => ?_⟩
  exact prkS_disjoint hμ φ v r hS (mem_prkS.2 ⟨Φ, h2⟩)

end Star

/-- A branch given by functions on finite sequences is a branch of the tree in some generic extension. -/
theorem IsPrkBr.exists_generic [Countable V] {D μ p θ τ y k a Φ₀ : V} (hμ : IsUltOn D μ) (hc : CtblCompl D μ) (hDC : DC V) (hp : p ∈ FinSeq D) (hΦ₀ : IsFunc Φ₀ (FinSeq D) μ)
    (hy : y ∈ Rl V) (hT : ∀ H : Generic (prikry hμ), opair p Φ₀ ∈ H → IsTreeOn (H.val τ) (H.chkEmb θ)) (h : IsPrkBr D μ p θ τ y k a) :
    ∃ H : Generic (prikry hμ), opair p Φ₀ ∈ H ∧ H.chkEmb y ∈ proj (H.val τ) (H.chkEmb θ) := by
  obtain ⟨hk, ha, hA, hC⟩ := h
  rw [mem_Rl] at hy
  obtain ⟨Φ₁, hΦ₁, h1⟩ := exists_prkTr_seq hμ hp hDC hc (K := fun n => app k n) (E := fun n => prkA D μ τ (rst y (succ n)) (app a n)) fun n hn =>
    ⟨(hk n hn).1, (hk n hn).2.1, hA n hn⟩
  obtain ⟨Φ₂, hΦ₂, h2⟩ := exists_prkTr_seq hμ hp hDC hc (K := fun n => app k (succ n))
    (E := fun n => sep (FinSeq D) fun q => app (app a n) (rst q (app k n)) ⊆ app (app a (succ n)) q) fun n hn =>
      ⟨(hk _ (succ_mem_omega hn)).1, (hk _ (succ_mem_omega hn)).2.1, hC n hn⟩
  -- the functions that decide whether the initial segments are in the tree
  obtain ⟨F, hF, hFd⟩ : ∃ F : V → V → V, (∀ n s, F n s = prkD D μ elF ![chk (opair (rst y (succ n)) (app (app a n) (rst s (app k n)))), τ]) ∧ DT fun c : Fin 2 → V => F (c 0) (c 1) :=
    ⟨_, fun _ _ => rfl, DT.prkD (.const _) (.const _) elF (v := fun i c => (![chk (opair (rst y (succ (c 0))) (app (app a (c 0)) (rst (c 1) (app k (c 0))))), τ] : Fin 2 → V) i) fun i => by
      fin_cases i
      · change DT fun c : Fin 2 → V => chk (opair (rst y (succ (c 0))) (app (app a (c 0)) (rst (c 1) (app k (c 0))))); prove_def
      · exact .const _⟩
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) := fun hf hg => hFd.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  have hΦ₃ : IsFunc (lam (FinSeq D) fun s => sep D fun d => ∀ n, n ∈ (omega : V) → d ∈ app (F n s) s) (FinSeq D) μ := (isFn_lam _).isFunc fun s hs => by
    rw [app_lam hs]
    exact hc.inter hμ (.refl _) (F := fun n => app (F n s) s) fun n _ => by rw [hF]; exact (isFunc_prkD hμ _ _).app_mem hs
  have h12 := isFunc_prkI hμ hΦ₁ hΦ₂
  have h03 := isFunc_prkI hμ hΦ₀ hΦ₃
  have hΦ := isFunc_prkI hμ h03 h12
  obtain ⟨H, hH⟩ := SetModel.exists_generic (prikry hμ) (opair_mem_prkP.2 ⟨hp, hΦ⟩)
  have hH0 := H.up (H.up hH (le_prkI hμ hp h03 h12).1) (le_prkI hμ hp hΦ₀ hΦ₃).1
  refine ⟨H, hH0, ?_⟩
  -- the finite sequences that the functions give along the generic sequence
  let T : H.Ext → H.Ext := fun n => app (app (H.chkEmb a) n) (rst (prkSeq H.gen) (app (H.chkEmb k) n))
  have key : ∀ n, n ∈ (omega : V) → ∃ t t', T (H.chkEmb n) = H.chkEmb t ∧ T (H.chkEmb (succ n)) = H.chkEmb t' ∧ t ∈ FinSeq θ ∧ t' ∈ FinSeq θ ∧ dom t = succ n ∧ t ⊆ t' ∧
      H.chkEmb (opair (rst y (succ n)) t) ∈ H.val τ := by
    intro n hn
    have hn' := succ_mem_omega hn
    obtain ⟨q, Ψ, hq, hle, hkq, h3⟩ := Prikry.exists_segment hH (hk _ hn').1
    obtain ⟨⟨hqD, -⟩, -, hpq, ht, -⟩ := le_prkR.1 hle
    have hkq' : app k n ⊆ dom q := fun z hz => hkq z ((hk n hn).2.2 z hz)
    have h4 := Prikry.rst_seq hq hkq'
    have ht' : ∀ {Ψ}, (∀ s, s ∈ FinSeq D → app (prkI D (prkI D Φ₀ _) (prkI D Φ₁ Φ₂)) s ⊆ app Ψ s) → PrkTr p Ψ q := fun h => PrkTr.mono ht hqD h
    have h5 := h1 q hqD hpq (ht' fun s hs z hz => by
      rw [app_prkI hs] at hz; have := (mem_inter.1 hz).2; rw [app_prkI hs] at this; exact (mem_inter.1 this).1) n hn hkq'
    have h6 := h2 q hqD hpq (ht' fun s hs z hz => by
      rw [app_prkI hs] at hz; have := (mem_inter.1 hz).2; rw [app_prkI hs] at this; exact (mem_inter.1 this).2) n hn hkq
    obtain ⟨hr, hrd⟩ := rst_mem_FinSeq_of_subset hqD (hk n hn).1 hkq'
    obtain ⟨-, h7, h8⟩ := mem_prkA.1 h5
    have h9 := ((mem_sep).1 h6).2
    rw [rst_rst (hk n hn).2.2] at h9
    have h10 : dom (rst y (succ n)) = succ n := (hy.rst (mem_omega_subset hn')).dom_eq
    refine ⟨app (app a n) (rst q (app k n)), app (app a (succ n)) (rst q (app k (succ n))), ?_, ?_, (ha n hn).app_mem hr,
      (ha _ hn').app_mem (rst_mem_FinSeq_of_subset hqD (hk _ hn').1 hkq).1, h7.trans h10, h9, ?_⟩
    · change app (app _ _) (rst _ (app _ _)) = _
      rw [← H.chkEmb.map_app k n, h4, ← H.chkEmb.map_app, ← H.chkEmb.map_app]
    · change app (app _ _) (rst _ (app _ _)) = _
      rw [← H.chkEmb.map_app k (succ n), h3, ← H.chkEmb.map_app, ← H.chkEmb.map_app]
    · refine realize_elF.1 (realize_of_mem_prkS hμ H hH (hk n hn).1 (hk n hn).2.1 h4 h8 fun s hs hrs z hz => ?_)
      rw [app_prkI hs, app_prkI hs] at hz
      have h11 := (mem_inter.1 (mem_inter.1 hz).1).2
      rw [app_lam hs] at h11
      have h12 := ((mem_sep).1 h11).2 n hn
      rwa [hF, ← hrd, rst_dom_of_subset hr hs hrs] at h12
  have hTd : ∀ n, n ∈ (omega : V) → app (lam omega T) (H.chkEmb n) = T (H.chkEmb n) := fun n hn => app_lam (H.chkEmb.mem_omega_iff.2 hn)
  obtain ⟨b, hb, h3, -⟩ := exists_glue (c := lam omega T) (Y := H.chkEmb θ) fun i hi => by
    obtain ⟨n, hn, rfl⟩ := H.chkEmb.exists_omega hi
    obtain ⟨t, t', h4, h5, h6, h7, h8, h9, -⟩ := key n hn
    obtain ⟨s, s', h4', -, -, -, h8', -⟩ := key _ (succ_mem_omega hn)
    obtain rfl := H.chkEmb.inj (h5.symm.trans h4')
    rw [← H.chkEmb.map_succ, hTd n hn, hTd _ (succ_mem_omega hn), h4, h5, ← H.chkEmb.map_dom, ← H.chkEmb.map_dom, h8, h8', ← H.chkEmb.map_rst]
    refine ⟨H.chkEmb.mem_omega_iff.2 (succ_mem_omega hn), H.chkEmb.isFunc_iff.2 (h8 ▸ (mem_FinSeq_dom h6).2), H.chkEmb.map_succ _, ?_⟩
    rw [← h8, rst_dom_of_subset h6 h7 h9]
  refine (hT H hH0).mem_proj_of_succ (by rw [← H.chkEmb.map_omega]; exact H.chkEmb.isFunc_iff.2 hy) hb fun i hi => ?_
  obtain ⟨n, hn, rfl⟩ := H.chkEmb.exists_omega hi
  obtain ⟨t, -, h4, -, -, -, h8, -, h10⟩ := key n hn
  have h11 := h3 _ hi
  rw [hTd n hn, h4, ← H.chkEmb.map_dom, h8] at h11
  rwa [← H.chkEmb.map_succ, ← H.chkEmb.map_rst, ← h11, ← H.chkEmb.map_opair]

/-- **The leftmost branch is decided on large sets.** If a condition `(p, Φ₀)` forces that `y` is in the projection of the tree with name `τ`, then there is a branch over `y` that is given by
functions on finite sequences. -/
theorem exists_isPrkBr [Countable V] {D μ p θ τ y Φ₀ : V} (hμ : IsUltOn D μ) (hc : CtblCompl D μ) (hDC : DC V) (hp : p ∈ FinSeq D) (hΦ₀ : IsFunc Φ₀ (FinSeq D) μ) (hθ : IsOrd θ)
    (hy : y ∈ Rl V) (h : ∀ H : Generic (prikry hμ), opair p Φ₀ ∈ H → H.chkEmb y ∈ proj (H.val τ) (H.chkEmb θ)) : ∃ k a, IsPrkBr D μ p θ τ y k a := by
  rw [mem_Rl] at hy
  obtain ⟨χ, hχ⟩ : UP.{u} fun A (c : Fin 4 → A) => IsBranch (c 0) (c 1) (c 2) (lmb (c 0) (c 1) (c 2)) ∧ c 3 ⊆ lmb (c 0) (c 1) (c 2) := by unfold IsBranch; prove_up
  have hv : ∀ (H : Generic (prikry hμ)) t, (χ.Realize Empty.elim fun i => H.val ((![τ, chk θ, chk y, chk t] : Fin 4 → V) i)) ↔
      IsBranch (H.val τ) (H.chkEmb θ) (H.chkEmb y) (lmb (H.val τ) (H.chkEmb θ) (H.chkEmb y)) ∧ H.chkEmb t ⊆ lmb (H.val τ) (H.chkEmb θ) (H.chkEmb y) := fun H t => (hχ ⟨H.Ext⟩ _).symm
  -- `st q t`: a condition with the finite sequence `q` forces that `t` is an initial segment of the leftmost branch
  obtain ⟨st, hst, hstd⟩ : ∃ st : V → V → Prop, (∀ q t, st q t ↔ q ∈ prkS D μ χ ![τ, chk θ, chk y, chk t]) ∧ DP fun c : Fin 2 → V => st (c 0) (c 1) :=
    ⟨_, fun _ _ => Iff.rfl, DP.mem (.var 0) (DT.prkS (.const _) (.const _) χ (v := fun i c => (![τ, chk θ, chk y, chk (c 1)] : Fin 4 → V) i) fun i => by
      fin_cases i
      · exact .const _
      · exact .const _
      · exact .const _
      · exact DT.chk (.var 1))⟩
  have hstd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => st (f c) (g c) := fun hf hg => DP.comp₂ hstd hf hg
  have hmono : ∀ q t t', st q t → t' ⊆ t → st q t' := fun q t t' h1 h2 => (hst _ _).2 (prkS_mono hμ ((hst _ _).1 h1) fun H h3 => by
    obtain ⟨h4, h5⟩ := (hv H t).1 h3
    exact (hv H t').2 ⟨h4, fun z hz => h5 z (H.chkEmb.subset_iff.2 h2 z hz)⟩)
  have hsub : ∀ q t t', st q t → st q t' → t ∈ FinSeq θ → t' ∈ FinSeq θ → dom t ⊆ dom t' → t ⊆ t' := fun q t t' h1 h2 ht ht' hd z hz => by
    obtain ⟨H, -, h3, h4⟩ := exists_generic_star hμ hΦ₀ ((hst _ _).1 h1) ((hst _ _).1 h2)
    obtain ⟨h5, h6⟩ := (hv H t).1 h3
    obtain ⟨-, h7⟩ := (hv H t').1 h4
    have ht := (mem_FinSeq_dom ht).2
    have ht' := (mem_FinSeq_dom ht').2
    obtain ⟨i, x, hi, -, rfl⟩ := mem_prod.1 (ht.1 _ hz)
    have h8 := h6 _ (H.chkEmb.mem_iff.2 hz)
    have h9 := h7 _ (H.chkEmb.mem_iff.2 (ht'.opair_app_mem (hd i hi)))
    rw [H.chkEmb.map_opair] at h8 h9
    have hi' := (opair_mem_prod.1 (h5.1.1 _ h8)).1
    rw [H.chkEmb.inj (((h5.1.opair_mem_iff hi').1 h8).trans ((h5.1.opair_mem_iff hi').1 h9).symm)]
    exact ht'.opair_app_mem (hd i hi)
  have hE : ∀ i q, q ∈ sep (FinSeq D) (fun q => ∃ t, t ∈ FinSeq θ ∧ dom t = succ i ∧ st q t) ↔ q ∈ FinSeq D ∧ ∃ t, t ∈ FinSeq θ ∧ dom t = succ i ∧ st q t := fun i q => mem_sep
  -- some length decides the initial segment of length `i + 1`
  have h1 : ∀ i, i ∈ (omega : V) → ∃ k, k ∈ (omega : V) ∧ dom p ⊆ k ∧ sep (FinSeq D) (fun q => ∃ t, t ∈ FinSeq θ ∧ dom t = succ i ∧ st q t) ∈ prkN D μ p k := fun i hi => by
    by_contra hcon
    push Not at hcon
    have hdp := (mem_FinSeq_dom hp).1
    have hun : ∀ x : V, dom p ⊆ x → x ∪ dom p = x := fun x hx => SetModel.ext fun z => mem_union.trans (or_iff_left_of_imp (hx z))
    have hK : ∀ n, n ∈ (omega : V) → n ∪ dom p ∈ (omega : V) ∧ dom p ⊆ n ∪ dom p := fun n hn => ⟨by
      rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hdp) with h2 | h2
      · rwa [show n ∪ dom p = dom p from SetModel.ext fun z => mem_union.trans (or_iff_right_of_imp ((isOrd_of_mem_omega hdp).1 n h2 z))]
      · rwa [hun n h2], fun z hz => mem_union.2 (.inr hz)⟩
    obtain ⟨Φ₁, hΦ₁, h2⟩ := exists_prkTr_seq hμ hp hDC hc (K := fun n => n ∪ dom p) (E := fun _ => sep (FinSeq D) fun q => ¬ ∃ t, t ∈ FinSeq θ ∧ dom t = succ i ∧ st q t)
      fun n hn => ⟨(hK n hn).1, (hK n hn).2, (isUltOn_prkN hμ hp (hK n hn).1 (hK n hn).2).ae_not (hcon _ (hK n hn).1 (hK n hn).2)⟩
    obtain ⟨H, hH⟩ := exists_generic (prikry hμ) (opair_mem_prkP.2 ⟨hp, isFunc_prkI hμ hΦ₀ hΦ₁⟩)
    have h3 := isLeftmost_lmb (H.chkEmb.isOrd_iff.2 hθ) (h H (H.up hH (le_prkI hμ hp hΦ₀ hΦ₁).1))
    obtain ⟨t, ht, h4⟩ := H.chkEmb.exists_rst h3.1.1 hi
    obtain ⟨x, hx, h5⟩ := (H.realize_iff χ _).1 ((hv H t).2 ⟨h3.1, h4 ▸ rst_subset⟩)
    obtain ⟨z, -, h6, h7⟩ := H.dir hH hx
    obtain ⟨q, Ψ, -, -, rfl⟩ := mem_prod.1 h6.1
    obtain ⟨⟨hq, -⟩, -, hpq, htr, -⟩ := le_prkR.1 h6
    have h8 := dom_subset hpq
    have h9 := hun _ h8
    have h10 := h2 q hq hpq (PrkTr.mono htr hq fun s hs z hz => by rw [app_prkI hs] at hz; exact (mem_inter.1 hz).2) _ (mem_FinSeq_dom hq).1 (by rw [h9]; exact Subset.refl _)
    rw [h9, (mem_FinSeq_dom hq).2.rst_self] at h10
    exact ((mem_sep).1 h10).2 ⟨t, mem_FinSeq.2 ⟨_, succ_mem_omega hi, ht⟩, ht.dom_eq, (hst _ _).2 (mem_prkS.2 ⟨Ψ, h5.mono (prikry hμ).isPoset h7⟩)⟩
  -- the least such length
  obtain ⟨k, hk, hk1⟩ := hDC.exists_seq (S := omega) (P := fun i k => (dom p ⊆ k ∧ sep (FinSeq D) (fun q => ∃ t, t ∈ FinSeq θ ∧ dom t = succ i ∧ st q t) ∈ prkN D μ p k) ∧
      ∀ k', k' ∈ k → ¬ (dom p ⊆ k' ∧ sep (FinSeq D) (fun q => ∃ t, t ∈ FinSeq θ ∧ dom t = succ i ∧ st q t) ∈ prkN D μ p k')) fun i hi => by
    obtain ⟨k₀, hk₀, h2⟩ := h1 i hi
    obtain ⟨k, -, ⟨hk, h3⟩, hmin⟩ := (isOrd_of_mem_omega hk₀).exists_least
      (P := fun k => k ∈ (omega : V) ∧ dom p ⊆ k ∧ sep (FinSeq D) (fun q => ∃ t, t ∈ FinSeq θ ∧ dom t = succ i ∧ st q t) ∈ prkN D μ p k) ⟨hk₀, h2⟩
    exact ⟨k, hk, h3, fun k' hk' h4 => hmin k' hk' ⟨isOrd_omega.trans hk' hk, h4⟩⟩
  -- the initial segment of the leftmost branch that `q` decides
  let a : V := lam omega fun i => lam (FinSeq D) fun q => sUnion (sep (FinSeq θ) fun t => dom t = succ i ∧ st q t)
  have ha : ∀ i q, i ∈ (omega : V) → q ∈ FinSeq D → app (app a i) q = sUnion (sep (FinSeq θ) fun t => dom t = succ i ∧ st q t) := fun i q hi hq => by
    change app (app (lam omega _) i) q = _
    rw [app_lam hi, app_lam hq]
  have ha1 : ∀ i q t, i ∈ (omega : V) → q ∈ FinSeq D → t ∈ FinSeq θ → dom t = succ i → st q t → app (app a i) q = t := fun i q t hi hq ht hd hs => by
    rw [ha i q hi hq]
    refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => mem_sUnion.2 ⟨t, (mem_sep).2 ⟨ht, hd, hs⟩, hz⟩⟩
    obtain ⟨t', ht', hz⟩ := mem_sUnion.1 hz
    obtain ⟨h2, h3, h4⟩ := (mem_sep).1 ht'
    exact hsub q t' t h4 hs h2 ht (by rw [h3, hd]; exact Subset.refl _) z hz
  have ha2 : ∀ i, i ∈ (omega : V) → IsFunc (app a i) (FinSeq D) (FinSeq θ) := fun i hi => by
    have h2 : IsFn (app a i) (FinSeq D) := by change IsFn (app (lam omega _) i) _; rw [app_lam hi]; exact isFn_lam _
    refine h2.isFunc fun q hq => ?_
    by_cases h3 : ∃ t, t ∈ FinSeq θ ∧ dom t = succ i ∧ st q t
    · obtain ⟨t, ht, hd, hs⟩ := h3
      rwa [ha1 i q t hi hq ht hd hs]
    · rw [ha i q hi hq, show sUnion (sep (FinSeq θ) fun t => dom t = succ i ∧ st q t) = ∅ from eq_empty_iff.2 fun z hz => by
        obtain ⟨t, ht, -⟩ := mem_sUnion.1 hz
        exact h3 ⟨t, ((mem_sep).1 ht).1, ((mem_sep).1 ht).2⟩]
      exact empty_mem_FinSeq θ
  have hU := fun i (hi : i ∈ (omega : V)) => isUltOn_prkN hμ hp (hk.app_mem hi) (hk1 i hi).1.1
  have hkk : ∀ i, i ∈ (omega : V) → app k i ⊆ app k (succ i) := fun i hi => by
    have hi' := succ_mem_omega hi
    refine ((isOrd_of_mem_omega (hk.app_mem hi')).not_mem_iff (isOrd_of_mem_omega (hk.app_mem hi))).1 fun h2 => (hk1 i hi).2 _ h2 ⟨(hk1 _ hi').1.1, ?_⟩
    refine (hU _ hi').ae_mono (hk1 _ hi').1.2 fun q hq ⟨t, ht, hd, hs⟩ => ?_
    have h3 : succ i ⊆ dom t := by rw [hd]; exact fun z hz => mem_succ.2 (.inl hz)
    exact ⟨rst t (succ i), (rst_mem_FinSeq_of_subset ht hi' h3).1, (rst_mem_FinSeq_of_subset ht hi' h3).2, hmono q t _ hs rst_subset⟩
  refine ⟨k, a, fun i hi => ⟨hk.app_mem hi, (hk1 i hi).1.1, hkk i hi⟩, ha2, fun i hi => ?_, fun i hi => ?_⟩
  · refine (hU i hi).up _ _ (hk1 i hi).1.2 (fun q hq => ?_) fun q hq => (mem_prkA.1 hq).1
    obtain ⟨hqD, t, ht, hd, hs⟩ := (hE i q).1 hq
    have hi' := succ_mem_omega hi
    refine mem_prkA.2 ⟨hqD, ?_, ?_⟩
    · rw [ha1 i q t hi hqD ht hd hs, hd, (hy.rst (mem_omega_subset hi')).dom_eq]
    · rw [ha1 i q t hi hqD ht hd hs]
      refine prkS_mono hμ ((hst _ _).1 hs) fun H h2 => realize_elF.2 ?_
      obtain ⟨h3, h4⟩ := (hv H t).1 h2
      have h5 := h3.2 _ (H.chkEmb.mem_omega_iff.2 hi')
      have h6 := (H.chkEmb.isFunc_iff.2 (mem_FinSeq_dom ht).2).isFn.eq_rst h3.1.isFn (mem_omega_subset (H.chkEmb.mem_omega_iff.2 (mem_FinSeq_dom ht).1)) h4
      rw [hd] at h6
      rw [← h6, ← H.chkEmb.map_rst, ← H.chkEmb.map_opair] at h5
      exact h5
  · have hi' := succ_mem_omega hi
    have h2 := prkN_lift hμ hp (hk.app_mem hi) (hk1 i hi).1.1 (hk.app_mem hi') (hkk i hi)
      (R := fun r q => (app (app a i) r ∈ FinSeq θ ∧ dom (app (app a i) r) = succ i) ∧ st q (app (app a i) r))
      ((hU i hi).ae_mono (hk1 i hi).1.2 fun q hq ⟨t, ht, hd, hs⟩ => by rw [ha1 i q t hi hq ht hd hs]; exact ⟨⟨ht, hd⟩, hs⟩)
      fun r q hq ⟨h3, h4⟩ => hμ.up _ _ (prkUp_prkS hμ χ _ q ((hst _ _).1 h4)) (fun d hd => by
        have h7 : DP fun c : Fin 1 → V => snoc q (c 0) ∈ prkS D μ χ ![τ, chk θ, chk y, chk (app (app a i) r)] := DP.mem (by prove_def) (.const _)
        obtain ⟨h5, h6⟩ := (mem_sep h7).1 hd
        exact (mem_sep).2 ⟨h5, h3, (hst _ _).2 h6⟩) fun d hd => ((mem_sep).1 hd).1
    refine (hU _ hi').ae_and h2 (hk1 _ hi').1.2 fun q hq ⟨⟨h3, h4⟩, h5⟩ ⟨t, ht, hd, hs⟩ => ?_
    rw [ha1 _ q t hi' hq ht hd hs]
    exact hsub q _ t h5 hs h3 ht (by rw [h4, hd]; exact fun z hz => mem_succ.2 (.inl hz))

/-- **Trees in Prikry extensions.** Let `V` be a countable model of ZF and dependent choice, `μ` a countably complete ultrafilter on a set `D`, and `G` a generic filter for the Prikry forcing of
`μ`. Let `B` be a set of reals of `V`, and let `S ∈ V[G]` be a tree on `ω × θ`, `θ` an ordinal, such that the reals of `V` in the projection of `S` are the elements of `B`. Then `B` is Suslin
in `V`. -/
theorem isSuslin_of_prikry [Countable V] (hDC : DC V) {D μ : V} {hμ : IsUltOn D μ} (hc : CtblCompl D μ) (G : Generic (prikry hμ)) {S : G.Ext} {θ B : V} (hθ : IsOrd θ)
    (hB : B ⊆ Rl V) (hS : IsTreeOn S (G.chkEmb θ)) (h : ∀ x, x ∈ Rl V → (x ∈ B ↔ G.chkEmb x ∈ proj S (G.chkEmb θ))) : IsSuslin B := by
  obtain ⟨τ, rfl⟩ := G.val_surjective S
  obtain ⟨χ, hχ⟩ : UP.{u} fun A (c : Fin 4 → A) => IsTreeOn (c 0) (c 1) ∧ ∀ x, x ∈ c 2 → (x ∈ c 3 ↔ x ∈ proj (c 0) (c 1)) := by unfold IsTreeOn; prove_up
  have hv : ∀ H : Generic (prikry hμ), (χ.Realize Empty.elim fun i => H.val ((![τ, chk θ, chk (Rl V), chk B] : Fin 4 → V) i)) ↔
      IsTreeOn (H.val τ) (H.chkEmb θ) ∧ ∀ x, x ∈ H.chkEmb (Rl V) → (x ∈ H.chkEmb B ↔ x ∈ proj (H.val τ) (H.chkEmb θ)) := fun H => (hχ ⟨H.Ext⟩ _).symm
  obtain ⟨c, hc', h1⟩ := (G.realize_iff χ _).1 ((hv G).2 ⟨hS, fun x hx => by
    obtain ⟨x, hx', rfl⟩ := G.chkEmb.mem_map.1 hx
    rw [G.chkEmb.mem_iff]; exact h x hx'⟩)
  obtain ⟨p, Φ₀, -, -, rfl⟩ := mem_prod.1 (G.mem_P hc')
  obtain ⟨hp, hΦ₀⟩ := Prikry.mem_FinSeq_of_mem hc'
  have h2 : ∀ H : Generic (prikry hμ), opair p Φ₀ ∈ H → IsTreeOn (H.val τ) (H.chkEmb θ) ∧ ∀ x, x ∈ Rl V → (x ∈ B ↔ H.chkEmb x ∈ proj (H.val τ) (H.chkEmb θ)) := fun H hH => by
    obtain ⟨h3, h4⟩ := (hv H).1 ((H.realize_iff χ _).2 ⟨_, hH, h1⟩)
    exact ⟨h3, fun x hx => by rw [← h4 _ (H.chkEmb.mem_iff.2 hx), H.chkEmb.mem_iff]⟩
  have h3 := isSuslin_isPrkBr hμ hc hDC hp hθ τ
  rwa [show sep (Rl V) (fun y => ∃ k a, IsPrkBr D μ p θ τ y k a) = B from SetModel.ext fun y => ?_] at h3
  rw [mem_sep]
  constructor
  · rintro ⟨hy, k, a, h4⟩
    obtain ⟨H, hH, h5⟩ := h4.exists_generic hμ hc hDC hp hΦ₀ hy fun H hH => (h2 H hH).1
    exact ((h2 H hH).2 y hy).2 h5
  · exact fun hy => ⟨hB y hy, exists_isPrkBr hμ hc hDC hp hΦ₀ hθ (hB y hy) fun H hH => ((h2 H hH).2 y (hB y hy)).1 hy⟩

end SetModel
