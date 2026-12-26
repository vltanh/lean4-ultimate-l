module

public import UltimateL.Basic.Determinacy.CodedModels
public import UltimateL.Basic.Determinacy.ElementaryHulls
public import UltimateL.Basic.OrdinalDefinability.Hulls

/-!
# Ordinal definable reals are coded

Let `V` be a model of ZF in which every set is in `L(A, ℝ)`, for a set `A` of reals. If a real `x` is ordinal definable, then the coding formula is true for `x` and some set `E` of
reals (`exists_real_coded`): with `P` the family of all sets of reals, `x` is defined in a level `L_β(P)`, a set `V_l` satisfies `datFormula` at `x`, it has an elementary submodel that is an image of the
reals and contains them, and its transitive collapse has a code. Neither choice nor determinacy is used.

Reference: Goldberg and Hathaway, *On `(Σ²₁)^{uB}` absoluteness between V and HOD* (arXiv:2505.01393), Section 9.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The family of all sets of reals is closed. -/
theorem isClFam_power : IsClFam (power (Rl V)) :=
  ⟨fun _ hB => mem_power.1 hB, mem_power.2 (Subset.refl _), fun _ _ => mem_power.2 fun _ hz => (mem_sdiff.1 hz).1, fun _ _ _ _ => mem_power.2 fun _ hz => (mem_pre.1 hz).1⟩

/-- A subset with the same internal satisfaction relation satisfies the criterion of Tarski and Vaught. -/
theorem TV.of_sat {M N : V} (h : M ⊆ N) (h0 : ∃ x, x ∈ M) (h1 : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M → (s ∈ Sat M c ↔ s ∈ Sat N c)) : TV M N := by
  refine ⟨h, h0, fun c hc s hs ⟨x, hx, h2⟩ => ?_⟩
  have h3 : ∀ {a b : V}, a ∈ Vs (omega : V) → b ∈ Vs (omega : V) → opair a b ∈ Vs (omega : V) := fun ha hb => opair_mem_Vs isLim_omega ha hb
  have h4 : ∀ k : ℕ, (num k : V) ∈ Vs (omega : V) := fun k => ord_mem_Vs isLim_omega (num_mem_omega k)
  -- the code of `¬ φ` and the code of `∀ x, ¬ φ`
  let n : V := opair (num 2) (opair c ∅)
  let a : V := opair (num 3) n
  have hn : n ∈ Vs (omega : V) := h3 (h4 2) (h3 hc (h4 0))
  have ha : a ∈ Vs (omega : V) := h3 (h4 3) hn
  have hsN : s ∈ FinSeq N := let ⟨m, hm, hs⟩ := mem_FinSeq.1 hs; mem_FinSeq.2 ⟨m, hm, hs.isFn.isFunc fun i hi => h _ (hs.app_mem hi)⟩
  have h5 : ∀ {K t : V}, t ∈ FinSeq K → (t ∈ Sat K n ↔ t ∉ Sat K c) := fun ht => (mem_Sat_imp ht).trans (imp_congr_right fun _ => iff_of_false (not_mem_Sat_empty ht) fun h => h)
  by_contra hcon
  push Not at hcon
  have h6 : s ∈ Sat M a := (mem_Sat_all hs).2 fun y hy => (h5 (snoc_mem_FinSeq hs hy)).2 fun h7 => hcon y hy ((h1 c hc _ (snoc_mem_FinSeq hs hy)).1 h7)
  exact (h5 (snoc_mem_FinSeq hsN hx)).1 ((mem_Sat_all hsN).1 ((h1 a ha s hs).1 h6) x hx) h2

omit [IsZF V] in
/-- Truth in the class of all sets. -/
theorem rC_of_forall {N : V → Prop} (hN : ∀ x, N x) : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V), RC N φ c ↔ φ.Realize Empty.elim c
  | _, .falsum, _ => Iff.rfl
  | _, .equal s t, c => by rw [← Term.bdEqual, BoundedFormula.realize_bdEqual]; exact Iff.rfl
  | _, .rel .mem ts, c => by
    change tv (ts 0) c ∈ tv (ts 1) c ↔ _
    refine iff_of_eq (congrArg (Structure.RelMap (L := L) (M := V) Rel.mem) (funext fun i => ?_))
    match i with
    | 0 => rfl
    | 1 => rfl
  | _, .imp φ ψ, c => imp_congr (rC_of_forall hN φ c) (rC_of_forall hN ψ c)
  | _, .all φ, c => forall_congr' fun x => (forall_prop_of_true (hN x)).trans (rC_of_forall hN φ (Fin.snoc c x))

/-- **An ordinal definable real is defined in a level of the hierarchy over the family of all sets of reals**, if every set is in `L(A, ℝ)`. -/
theorem exists_lvDat {A x : V} (hA : A ⊆ Rl V) (hL : ∀ z : V, InL (opair A (Rl V)) z) (h : IsOD ∅ x) : ∃ β α ξ m, LvDat (power (Rl V)) β α ξ m x := by
  have hP : ∀ z : V, InL (power (Rl V)) z := fun z =>
    InL.trans (InL.opair_mem ((inL_self _).mem (mem_power.2 hA)) ((inL_self _).mem (mem_power.2 (Subset.refl _)))) (hL z)
  obtain ⟨α, ξ, m, hα, hξ, hm, hx⟩ := h.exists_odc
  obtain ⟨β, hβ, h1, h2, h3⟩ := InL.exists_stage (X := power (Rl V)) odFormula.{u} ![x, α, ξ, m] fun _ => hP _
  have h4 : ∀ {α : V}, IsOrd α → α ∈ Lv (power (Rl V)) β → α ∈ β := fun hα h => by
    rw [h1] at h
    have := (mem_Vs hβ.1).1 ((mem_sep).1 h).1
    rwa [rk_ord hα] at this
  refine ⟨β, α, ξ, m, isClFam_power, hβ.1, h4 hα (h2 1), h4 hξ (h2 2), hm, h2 0, fun y hy => ?_⟩
  rw [h3 ![y, α, ξ, m] fun i => by fin_cases i <;> [exact hy; exact h2 1; exact h2 2; exact h2 3] ]
  rw [rC_of_forall hP, realize_odFormula, ← hx]

/-- **Ordinal definable reals are coded.** If every set is in `L(A, ℝ)`, then the coding formula is true for each ordinal definable real and some set of reals. -/
theorem exists_real_coded {A x : V} (hA : A ⊆ Rl V) (hL : ∀ z : V, InL (opair A (Rl V)) z) (hx : x ∈ Rl V) (h : IsOD ∅ x) : ∃ E, E ⊆ Rl V ∧ codedFormula.{u}.Real E ![x] := by
  classical
  obtain ⟨β, α, ξ, m, hD⟩ := exists_lvDat hA hL h
  obtain ⟨t, ht⟩ := hD.exists_rIn hx
  obtain ⟨l, hl, htl, -⟩ := exists_add_omega (isOrd_rk (opair t (upair (Rl V) (Vs omega))))
  replace htl := (mem_Vs hl.1).2 htl
  have hN := isTrans_Vs hl.1
  have h1 : t ∈ Vs l ∧ upair (Rl V) (Vs omega) ∈ Vs l :=
    ⟨hN _ (hN _ htl (upair t t) (by simp [opair])) _ (by simp), hN _ (hN _ htl (upair t (upair (Rl V) (Vs omega))) (by simp [opair])) _ (by simp)⟩
  have hR := hN _ (hN _ h1.2 (Rl V) (by simp))
  have hω := hN _ (hN _ h1.2 (Vs omega) (by simp))
  obtain ⟨M, hM, hMN, hMR, hS⟩ := exists_hull_of_isImR (A := A) (N := Vs l) (isImR_Vs_omega.union isImR_Rl) (fun z => isODR_of_inL hA (hL z))
    fun z hz => (mem_union.1 hz).elim (hω z) (hR z)
  have hTV : TV M (Vs l) := .of_sat hMN hMR.nonempty hS
  -- the collapse fixes the reals and the hereditarily finite sets
  have hT : IsTrans (Vs (omega : V) ∪ Rl V) := fun y hy z hz => mem_union.2 (.inl (by
    rcases mem_union.1 hy with hy | hy
    · exact isTrans_Vs isOrd_omega y hy z hz
    · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_Rl.1 hy).1 z hz)
      exact opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega ha) (ord_mem_Vs isLim_omega hb)))
  have hcol : ∀ {y}, y ∈ Vs (omega : V) ∪ Rl V → col M y = y := fun hy => col_eq_self hT hM (hT _ hy)
  have hxT : x ∈ Vs (omega : V) ∪ Rl V := mem_union.2 (.inr hx)
  have h2 : RIn (clp M) datFormula.{u} ![x] := by
    have h3 := (hTV.rIn hN datFormula.{u} (c := ![x]) fun i => by fin_cases i; exact hM x hxT).2 (ht _ hN h1.1)
    rwa [show (fun i => col M ((![x] : Fin 1 → V) i)) = ![x] from funext fun i => by fin_cases i; exact hcol hxT] at h3
  -- the code
  obtain ⟨f₀, hf₀, hf₀'⟩ := hMR
  let F : V → V := fun w => if tg w = ∅ then odd w else if tg w = succ ∅ then app (odd w) ∅ else col M (app f₀ (odd w))
  have hF : ∀ {m : ℕ} {g : (Fin m → V) → V}, DT g → DT fun c => F (g c) := fun hg => .ite (by prove_def) (by prove_def) (.ite (by prove_def) (by prove_def) (by prove_def))
  have h01 : (succ ∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega
  have h02 : (succ (succ ∅) : V) ∈ (omega : V) := succ_mem_omega h01
  have happ : ∀ {w}, w ∈ Rl V → app (lam (Rl V) F) w = F w := fun hw => app_lam hw
  have hclp : ∀ {y}, y ∈ Vs (omega : V) ∪ Rl V → y ∈ clp M := fun {y} hy => mem_clp.2 ⟨y, hM y hy, (hcol hy).symm⟩
  have hfn : ∀ m, m ∈ (omega : V) → app (lam (Rl V) F) (cnum m) = m := fun m hm => by
    rw [happ (cnum_mem hm)]
    simp only [F, cnum, tg_mk h01 (cstR_mem hm), odd_mk h01 (cstR_mem hm), ite_eq_right (succ_ne_empty (∅ : V)), ite_eq_left, app_cstR empty_mem_omega]
  have hfr : ∀ y, y ∈ Rl V → app (lam (Rl V) F) (crl y) = y := fun y hy => by
    rw [happ (crl_mem hy)]
    simp only [F, crl, tg_mk empty_mem_omega hy, odd_mk empty_mem_omega hy, ite_eq_left]
  have hE : ∀ w, w ∈ sep (Rl V) (fun w => app (lam (Rl V) F) (evn w) ∈ app (lam (Rl V) F) (odd w)) ↔ w ∈ Rl V ∧ app (lam (Rl V) F) (evn w) ∈ app (lam (Rl V) F) (odd w) :=
    fun w => mem_sep
  refine ⟨sep (Rl V) fun w => app (lam (Rl V) F) (evn w) ∈ app (lam (Rl V) F) (odd w), fun w hw => ((hE w).1 hw).1, (real_codedFormula hx).2 ?_⟩
  refine IsCollE.isCoded (N := clp M) (f := lam (Rl V) F) ⟨isTrans_clp M, fun w hw => ?_, fun y hy => ?_, fun a b ha hb => ?_⟩ hfn hfr hx h2
  · rw [happ hw]
    by_cases h3 : tg w = ∅
    · simp only [F, ite_eq_left h3]; exact hclp (mem_union.2 (.inr (odd_mem hw)))
    · by_cases h4 : tg w = succ ∅
      · simp only [F, ite_eq_right h3, ite_eq_left h4]
        exact hclp (mem_union.2 (.inl (ord_mem_Vs isLim_omega ((mem_Rl.1 (odd_mem hw)).app_mem empty_mem_omega))))
      · simp only [F, ite_eq_right h3, ite_eq_right h4]
        exact mem_clp.2 ⟨_, hf₀.app_mem (odd_mem hw), rfl⟩
  · obtain ⟨z, hz, rfl⟩ := mem_clp.1 hy
    obtain ⟨r, hr, rfl⟩ := hf₀' z hz
    refine ⟨mk (succ (succ ∅)) r, mk_mem h02 hr, ?_⟩
    rw [happ (mk_mem h02 hr)]
    simp only [F, tg_mk h02 hr, odd_mk h02 hr, ite_eq_right (succ_ne_empty (succ (∅ : V))), ite_eq_right fun h : succ (succ (∅ : V)) = succ ∅ => succ_ne_empty _ (succ_inj h)]
  · rw [hE, evn_jn ha hb, odd_jn ha hb]
    exact and_iff_right (jn_mem ha hb)

end SetModel
