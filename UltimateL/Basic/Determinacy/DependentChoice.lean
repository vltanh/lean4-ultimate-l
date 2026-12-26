module

public import UltimateL.Basic.Determinacy.AxiomOfDeterminacy
public import UltimateL.Basic.Determinacy.ImagesOfReals
public import UltimateL.Basic.SetTheory.FinSeqOrder
public import UltimateL.Basic.SetTheory.LeastLevel

/-!
# Dependent choice in `L(C, ℝ)` and in its levels

Let `C` be a set of reals. If `V = L(C, ℝ)` and dependent choice holds for relations on the reals, then it holds for relations on all sets (`dc_of_inL`). Every set is a set of values
`J(p, ζ)`, where `p` is in an image of the reals and `ζ` is a finite sequence of ordinals below a fixed ordinal. For each `s` and `p` one takes the least `ζ` for which `J(p, ζ)` is a successor
of `s`. The sets that are reached from a given one in this way form an image of the finite sequences of parameters `p`, so an image of the reals.

* `IsImR.FinSeq`, `isImR_Vs_omega`: the finite sequences of elements of an image of the reals form an image of the reals, and so does `V_ω`.
* `DCon.of_codes`: dependent choice for a set that is coded in this way.
* `EndEmb.dcon_Rl`, `EndEmb.isDet_iff`, `EndEmb.ad`: dependent choice for the reals and the axiom of determinacy pass to a transitive submodel with the same reals, and determinacy of
  one game is absolute.
* `IsZFs.dc`, `AD.level`: if a level `L_γ(C, ℝ)` is a model of ZF, then it satisfies DC when dependent choice holds for the reals, and AD when AD holds.
* `dc_inL`: the class `L(C, ℝ)` satisfies DC when dependent choice holds for the reals.
* `LevelAD C`: the least level of `L(C, ℝ)` that is a model of ZF exists and satisfies AD.

## References

* R. M. Solovay, *The independence of DC from AD*, Cabal Seminar 76-77 (1978), 171-183.
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 2.
-/

@[expose] public section

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {S T : V}

/-! ### Images of the reals -/

theorem IsImR.dcon (h : IsImR S) (hD : DCon (Rl V)) : DCon S := let ⟨_, hg, hs⟩ := h; hD.image hg hs

/-- Finitely many reals are the rows of one real. -/
theorem exists_row_fin {n : V} (hn : n ∈ (omega : V)) {R : V → V → Prop} (h : ∀ i, i ∈ n → ∃ x, x ∈ Rl V ∧ R i x)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) : ∃ r, r ∈ Rl V ∧ ∀ i, i ∈ n → R i (row i r) := by
  classical
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) := fun hf hg => DP.comp₂ hR hf hg
  obtain ⟨f, -, hf⟩ := exists_fn_of_mem_omega (R := fun i x => x ∈ Rl V ∧ R i x) hn h
  have hFd : DT fun c : Fin 1 → V => if c 0 ∈ n then app f (c 0) else cstR ∅ := .ite (by prove_def) (by prove_def) (by prove_def)
  obtain ⟨r, hr, h1⟩ := exists_row (f := lam omega fun i => if i ∈ n then app f i else cstR ∅) ((isFn_lam _ hFd).isFunc fun i hi => by
    rw [app_lam hi hFd]
    split
    · exact (hf i ‹_›).1
    · exact cstR_mem empty_mem_omega)
  refine ⟨r, hr, fun i hi => ?_⟩
  have hi' := isOrd_omega.trans hi hn
  rw [h1 i hi', app_lam hi' hFd, ite_eq_left hi]; exact (hf i hi).2

/-- The finite sequences of elements of an image of the reals form an image of the reals. -/
theorem IsImR.FinSeq (hS : IsImR S) : IsImR (FinSeq S) := by
  obtain ⟨g, hg, hg'⟩ := hS
  refine isImR_of (F := fun x => lam (tg (evn x)) fun i => app g (row i (odd x))) (fun x hx => ?_) fun s hs => ?_
  · have hn := tg_mem (evn_mem hx)
    exact mem_FinSeq.2 ⟨_, hn, (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hg.app_mem (row_mem (odd_mem hx) (isOrd_omega.trans hi hn))⟩
  · obtain ⟨n, hn, hs⟩ := mem_FinSeq.1 hs
    obtain ⟨r, hr, h1⟩ := exists_row_fin (R := fun i x => app g x = app s i) hn fun i hi => hg' _ (hs.app_mem hi)
    refine ⟨jn (cstR n) r, jn_mem (cstR_mem hn) hr, ?_⟩
    rw [evn_jn (cstR_mem hn) hr, odd_jn (cstR_mem hn) hr, tg, app_cstR empty_mem_omega]
    exact (isFn_lam n).ext hs.isFn fun i hi => by rw [app_lam hi, h1 i hi]

/-- The set `V_ω` is an image of the reals. -/
theorem isImR_Vs_omega : IsImR (Vs (omega : V)) := by
  -- maps of the reals onto the levels `V_{k+1}`
  let H : V → V := fun k => natRec (lam (Rl V) fun _ => ∅) (fun _ h => lam (Rl V) fun x => repl (tg (evn x)) fun i => app h (row i (odd x))) k
  have hH : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => H (f c) := fun hf => by prove_def
  have hH0 : H ∅ = lam (Rl V) fun _ => ∅ := natRec_empty (by prove_def)
  have hHs : ∀ {k}, k ∈ (omega : V) → H (succ k) = lam (Rl V) fun x => repl (tg (evn x)) fun i => app (H k) (row i (odd x)) := fun hk => natRec_succ (by prove_def) hk
  have key : ∀ k, k ∈ (omega : V) → ∀ z, z ∈ Vs (succ k) → ∃ r, r ∈ Rl V ∧ app (H k) r = z := fun k hk => by
    refine omega_induction (P := fun k => ∀ z, z ∈ Vs (succ k) → ∃ r, r ∈ Rl V ∧ app (H k) r = z) (by prove_def) (fun z hz => ?_) (fun k hk ih z hz => ?_) hk
    · refine ⟨cstR ∅, cstR_mem empty_mem_omega, ?_⟩
      rw [hH0, app_lam (F := fun _ => ∅) (cstR_mem empty_mem_omega)]
      rw [Vs_succ isOrd_empty, mem_power] at hz
      refine (eq_empty_iff.2 fun y hy => ?_).symm
      obtain ⟨β, hβ, -⟩ := mem_Vs'.1 (hz y hy)
      exact notMem_empty _ hβ
    · have hk' := succ_mem_omega hk
      rw [Vs_succ (isOrd_omega.mem hk'), mem_power] at hz
      obtain ⟨n, hn, f, hf, rfl⟩ := exists_fin_enum (fins_of_subset (Vs_mem_fins hk') hz)
      have hfr : ∀ i, i ∈ n → app f i ∈ ran f := fun i hi => mem_ran.2 ⟨i, hf.opair_app_mem hi⟩
      obtain ⟨r, hr, h1⟩ := exists_row_fin (R := fun i x => app (H k) x = app f i) hn fun i hi => ih _ (hz _ (hfr i hi))
      have h2 := jn_mem (cstR_mem hn) hr
      refine ⟨_, h2, ?_⟩
      rw [hHs hk, app_lam h2, evn_jn (cstR_mem hn) hr, odd_jn (cstR_mem hn) hr, tg, app_cstR empty_mem_omega]
      refine ext fun y => ?_
      rw [mem_repl, mem_ran]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, by rw [h1 i hi]; exact hf.opair_app_mem hi⟩
      · rintro ⟨i, hi⟩
        have hi' := (opair_mem_prod.1 (hf.1 _ hi)).1
        exact ⟨i, hi', by rw [h1 i hi', ← (hf.opair_mem_iff hi').1 hi]⟩
  refine isImR_Rl.of_cover ⟨∅, ord_mem_Vs isLim_omega empty_mem_omega⟩ (F := fun w => app (H (tg (evn w))) (odd w)) fun z hz => ?_
  have hk := (mem_Vs isOrd_omega).1 hz
  obtain ⟨r, hr, h1⟩ := key _ hk z (mem_Vs_succ_rk z)
  exact ⟨jn (cstR (rk z)) r, jn_mem (cstR_mem hk) hr, by rw [evn_jn (cstR_mem hk) hr, odd_jn (cstR_mem hk) hr, tg, app_cstR empty_mem_omega, h1]⟩

/-- The union of two images of the reals is an image of the reals. -/
theorem IsImR.union (hS : IsImR S) (hT : IsImR T) : IsImR (S ∪ T) := by
  classical
  refine (isImR_omega.prod (hS.prod hT)).image (F := fun p => if pfst p = ∅ then pfst (psnd p) else psnd (psnd p)) (fun p hp => ?_) (fun z hz => ?_)
    (.ite (by prove_def) (by prove_def) (by prove_def))
  · obtain ⟨m, q, -, hq, rfl⟩ := mem_prod.1 hp
    obtain ⟨s, t, hs, ht, rfl⟩ := mem_prod.1 hq
    simp only [pfst_opair, psnd_opair]
    split
    · exact mem_union.2 (.inl hs)
    · exact mem_union.2 (.inr ht)
  · obtain ⟨s, hs⟩ := hS.nonempty
    obtain ⟨t, ht⟩ := hT.nonempty
    rcases mem_union.1 hz with hz | hz
    · exact ⟨opair ∅ (opair z t), opair_mem_prod.2 ⟨empty_mem_omega, opair_mem_prod.2 ⟨hz, ht⟩⟩, by simp⟩
    · exact ⟨opair (SetModel.succ ∅) (opair s z), opair_mem_prod.2 ⟨succ_mem_omega empty_mem_omega, opair_mem_prod.2 ⟨hs, hz⟩⟩, by simp [succ_ne_empty]⟩

theorem isImR_singleton (a : V) : IsImR (upair a a) :=
  isImR_of (F := fun _ => a) (fun _ _ => by simp) fun s hs => ⟨cstR ∅, cstR_mem empty_mem_omega, by rw [mem_upair, or_self] at hs; exact hs.symm⟩

theorem isImR_upair (a b : V) : IsImR (upair a b) := by
  rw [show upair a b = upair a a ∪ upair b b from ext fun z => by simp]
  exact (isImR_singleton a).union (isImR_singleton b)

/-! ### Dependent choice from codes -/

/-- **Dependent choice from codes.** Let every element of `S` be a value `J p ζ` with `p ∈ P` and a finite sequence `ζ` of ordinals below `κ`. If dependent choice holds for the finite
sequences of elements of `P`, then it holds for `S`. -/
theorem DCon.of_codes {P κ : V} (hP : DCon (FinSeq P)) (hκ : IsOrd κ) {J : V → V → V} (hJ : DT fun c : Fin 2 → V => J (c 0) (c 1))
    (h : ∀ s, s ∈ S → ∃ p, p ∈ P ∧ ∃ ζ, ζ ∈ SetModel.FinSeq κ ∧ J p ζ = s) : DCon S := by
  classical
  have hJ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => J (f c) (g c) := fun hf hg => hJ.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  intro R x₀ hx₀ hR
  -- the least code of a successor of `s` with the parameter `p`
  let A : V → V → V := fun s p => sep (SetModel.FinSeq κ) fun ζ => J p ζ ∈ S ∧ opair s (J p ζ) ∈ R
  have hA : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => A (f c) (g c) := fun hf hg => by prove_def
  have hAm : ∀ s p ζ, ζ ∈ A s p ↔ ζ ∈ SetModel.FinSeq κ ∧ J p ζ ∈ S ∧ opair s (J p ζ) ∈ R := fun s p ζ => mem_sep
  let N : V → V → V := fun s p => if A s p = ∅ then s else J p (leastSeq (A s p))
  have hN : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => N (f c) (g c) := fun hf hg => .ite (by prove_def) hf (by prove_def)
  have hleast : ∀ s p, A s p ≠ ∅ → leastSeq (A s p) ∈ A s p := fun s p => leastSeq_mem hκ fun ζ hζ => ((hAm s p ζ).1 hζ).1
  have hNS : ∀ {s p}, s ∈ S → N s p ∈ S := fun {s p} hs => by
    by_cases h0 : A s p = ∅
    · simpa only [N, ite_eq_left h0] using hs
    · simp only [N, ite_eq_right h0]; exact ((hAm s p _).1 (hleast s p h0)).2.1
  have hNR : ∀ {s}, s ∈ S → ∃ p, p ∈ P ∧ opair s (N s p) ∈ R := fun {s} hs => by
    obtain ⟨t, ht, hst⟩ := hR s hs
    obtain ⟨p, hp, ζ, hζ, rfl⟩ := h t ht
    have h0 : A s p ≠ ∅ := nonempty_iff.2 ⟨ζ, (hAm s p ζ).2 ⟨hζ, ht, hst⟩⟩
    exact ⟨p, hp, by simp only [N, ite_eq_right h0]; exact ((hAm s p _).1 (hleast s p h0)).2.2⟩
  -- the iteration along a finite sequence of parameters
  let E : V → V → V := fun q k => natRec x₀ (fun i r => N r (app q i)) k
  have hE : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => E (f c) (g c) := fun hf hg => by prove_def
  have hE0 : ∀ q, E q ∅ = x₀ := fun q => natRec_empty (by prove_def)
  have hEs : ∀ q {k}, k ∈ (omega : V) → E q (succ k) = N (E q k) (app q k) := fun q k hk => natRec_succ (by prove_def) hk
  have hEm : ∀ q {k}, k ∈ (omega : V) → E q k ∈ S := fun q k hk =>
    omega_induction (P := fun k => E q k ∈ S) (by prove_def) (by rwa [hE0]) (fun k hk ih => by rw [hEs q hk]; exact hNS ih) hk
  have hEq : ∀ q, q ∈ SetModel.FinSeq P → ∀ p, p ∈ P → ∀ k, k ∈ (omega : V) → k ⊆ dom q → E (snoc q p) k = E q k := fun q hq p hp k hk => by
    refine omega_induction (P := fun k => k ⊆ dom q → E (snoc q p) k = E q k) (by prove_def) (fun _ => by rw [hE0, hE0]) (fun k hk ih hkq => ?_) hk
    rw [hEs _ hk, hEs _ hk, ih fun z hz => hkq _ (mem_succ.2 (.inl hz)), app_snoc_of_mem (mem_FinSeq_dom hq).2 hp (hkq _ (by simp))]
  have hEsn : ∀ q, q ∈ SetModel.FinSeq P → ∀ p, p ∈ P → E (snoc q p) (dom (snoc q p)) = N (E q (dom q)) p := fun q hq p hp => by
    obtain ⟨hd, hq'⟩ := mem_FinSeq_dom hq
    rw [dom_snoc hq hp, hEs _ hd, hEq q hq p hp _ hd (Subset.refl _), app_snoc_last hq' hp]
  -- the values of the iteration form an image of the finite sequences
  have hm : ∀ s, s ∈ repl (SetModel.FinSeq P) (fun q => E q (dom q)) ↔ ∃ q, q ∈ SetModel.FinSeq P ∧ s = E q (dom q) := fun s => mem_repl
  have hD : DCon (repl (SetModel.FinSeq P) fun q => E q (dom q)) := hP.image (g := lam (SetModel.FinSeq P) fun q => E q (dom q))
    ((isFn_lam _).isFunc fun q hq => by rw [app_lam hq]; exact mem_repl_of_mem hq) fun s hs => by
      obtain ⟨q, hq, rfl⟩ := (hm s).1 hs
      exact ⟨q, hq, app_lam hq⟩
  have hsub : ∀ s, s ∈ repl (SetModel.FinSeq P) (fun q => E q (dom q)) → s ∈ S := fun s hs => by
    obtain ⟨q, hq, rfl⟩ := (hm s).1 hs
    exact hEm q (mem_FinSeq_dom hq).1
  obtain ⟨f, hf, h0, h1⟩ := hD R x₀ ((hm _).2 ⟨∅, empty_mem_FinSeq P, by rw [dom_empty, hE0]⟩) fun s hs => by
    obtain ⟨p, hp, h1⟩ := hNR (hsub s hs)
    obtain ⟨q, hq, rfl⟩ := (hm s).1 hs
    exact ⟨_, (hm _).2 ⟨snoc q p, snoc_mem_FinSeq hq hp, rfl⟩, by rwa [hEsn q hq p hp]⟩
  exact ⟨f, hf.isFn.isFunc fun n hn => hsub _ (hf.app_mem hn), h0, h1⟩

/-! ### Dependent choice in `L(C, ℝ)` -/

theorem Rl_subset_Vs_omega {x : V} (hx : x ∈ Rl V) : x ⊆ Vs omega := fun p hp => by
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_Rl.1 hx).1 p hp)
  exact opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega ha) (ord_mem_Vs isLim_omega hb)

/-- **Dependent choice in `L(C, ℝ)`.** If `V = L(C, ℝ)` for a set `C` of reals, and dependent choice holds for relations on the reals, then dependent choice holds. -/
theorem dc_of_inL {C : V} (hC : C ⊆ Rl V) (hL : ∀ x : V, InL (opair C (Rl V)) x) (hD : DCon (Rl V)) : DC V := by
  -- the set of `ℝ`, `C` and the singletons
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : V, Γ = upair (Rl V) C ∪ repl (Rl V) fun x => upair x x := ⟨_, rfl⟩
  have hΓm : ∀ B, B ∈ Γ ↔ (B = Rl V ∨ B = C) ∨ ∃ x, x ∈ Rl V ∧ B = upair x x := fun B => by rw [hΓ, mem_union, mem_upair, mem_repl]
  have hΓI : IsImR Γ := hΓ ▸ (isImR_upair _ _).union (isImR_Rl.image (F := fun x => upair x x) (fun x hx => mem_repl_of_mem hx) fun t ht => by
    obtain ⟨x, hx, rfl⟩ := (mem_repl).1 ht; exact ⟨x, hx, rfl⟩)
  have hB : IsCodeBase (Rl V) Γ := by
    refine ⟨fun B hB => ?_, (hΓm _).2 (.inl (.inl rfl)), fun x hx => (hΓm _).2 (.inr ⟨x, hx, rfl⟩), fun x hx => Rl_subset_Vs_omega hx⟩
    rcases (hΓm B).1 hB with (rfl | rfl) | ⟨x, hx, rfl⟩
    · exact Subset.refl _
    · exact hC
    · intro z hz; rw [mem_upair, or_self] at hz; exact hz ▸ hx
  -- `V = L(ℝ, Γ)`
  have hL' : ∀ x : V, InL (opair (Rl V) Γ) x := fun x => by
    let X : V := opair (Rl V) Γ
    let e : EndEmb (classSub (InL X)) V := classEmb fun _ _ h => h.mem
    have hCX : InL X C := (inL_right (Rl V) Γ).mem ((hΓm C).2 (.inl (.inr rfl)))
    let c : classSub (InL X) := ⟨C, hCX⟩
    let r : classSub (InL X) := ⟨Rl V, inL_left (Rl V) Γ⟩
    obtain ⟨y, rfl⟩ := e.exists_of_inL (X := opair c r) (fun α hα => ⟨⟨α, succ α, hα.succ, ord_mem_Lv_succ X hα⟩, rfl⟩) (u := x) (by
      rw [e.map_opair]; exact hL x)
    exact y.2
  intro S
  obtain ⟨β, hβ, h1⟩ := InL.exists_bound (X := opair (Rl V) Γ) S
  have hP : IsImR (prod (FinSeq Γ) (Vs (omega : V))) := hΓI.FinSeq.prod isImR_Vs_omega
  refine DCon.of_codes (hP.FinSeq.dcon hD) hβ (J := fun p ζ => cval (Rl V) Γ (pfst p) ζ (psnd p)) (by prove_def) fun s hs => ?_
  obtain ⟨a, ha, b, hb, h2⟩ := exists_code hB hβ s (h1 s hs (hL' s))
  obtain ⟨k, hk, A, hA, rfl⟩ := exists_fin_enum ha
  obtain ⟨m, hm, ζ, hζ, rfl⟩ := exists_fin_enum hb
  have hen : ∀ {k f X : V}, k ∈ (omega : V) → IsFunc f k X → ∀ y, y ∈ ran f → ∃ i, i ∈ (omega : V) ∧ app f i = y := fun hk hf y hy => by
    obtain ⟨i, hi⟩ := mem_ran.1 hy
    have hi' := (opair_mem_prod.1 (hf.1 _ hi)).1
    exact ⟨i, isOrd_omega.trans hi' hk, ((hf.opair_mem_iff hi').1 hi).symm⟩
  obtain ⟨c, hc, rfl⟩ := h2 A ζ (hen hk hA) (hen hm hζ)
  exact ⟨opair A c, opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨k, hk, hA⟩, hc⟩, ζ, mem_FinSeq.2 ⟨m, hm, hζ⟩, by rw [pfst_opair, psnd_opair]⟩

end Defs

/-! ### Submodels with the same reals -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem map_Rl_eq (h : ∀ x, x ∈ Rl U → ∃ y, e y = x) : e (Rl W) = Rl U := e.eq_of fun x => by
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := h x hx
    exact ⟨y, e.mem_Rl_iff.1 hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact e.mem_Rl_iff.2 hy

/-- Dependent choice for the reals passes to a transitive submodel with the same reals. -/
theorem dcon_Rl (h : ∀ x, x ∈ Rl U → ∃ y, e y = x) (hD : DCon (Rl U)) : DCon (Rl W) := by
  intro R x₀ hx₀ hR
  obtain ⟨f, hf, h0, h1⟩ := hD (e R) (e x₀) (e.mem_Rl_iff.2 hx₀) fun x hx => by
    obtain ⟨y, rfl⟩ := h x hx
    obtain ⟨z, hz, h1⟩ := hR y (e.mem_Rl_iff.1 hx)
    exact ⟨e z, e.mem_Rl_iff.2 hz, by rw [← e.map_opair, e.mem_iff]; exact h1⟩
  obtain ⟨r, hr, h2⟩ := exists_row hf
  obtain ⟨r, rfl⟩ := h r hr
  refine ⟨lam omega fun n => row n r, (isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact row_mem (e.mem_Rl_iff.1 hr) hn, ?_, fun n hn => ?_⟩
  · rw [app_lam empty_mem_omega]
    apply e.inj
    rw [e.map_row, e.map_empty, h2 _ empty_mem_omega, h0]
  · have h3 := h1 _ (e.mem_omega_iff.2 hn)
    rw [← h2 _ (e.mem_omega_iff.2 hn), ← e.map_succ, ← h2 _ (e.mem_omega_iff.2 (succ_mem_omega hn)), ← e.map_row, ← e.map_row, ← e.map_opair, e.mem_iff] at h3
    rwa [app_lam hn, app_lam (succ_mem_omega hn)]

/-- The strategies in games on `ω` are coded by reals, so they are in every transitive submodel with the same reals. -/
theorem exists_strategy (h : ∀ x, x ∈ Rl U → ∃ y, e y = x) {σ : U} (hσ : IsFunc σ (FinSeq omega) omega) : ∃ τ, e τ = σ := by
  obtain ⟨g, hg, hg1, hg2⟩ := exists_enum_omega (V := W) ∅ (FinSeq_leC (.refl omega))
  have hgF : ∀ n, n ∈ (omega : W) → app g n ∈ FinSeq (omega : W) := fun n hn => (hg1 n hn).elim (fun h => h) fun h => h ▸ empty_mem_FinSeq _
  have hF : ∀ {s}, s ∈ FinSeq (omega : W) → e s ∈ FinSeq (omega : U) := fun hs => by rw [← e.map_omega, ← e.map_FinSeq, e.mem_iff]; exact hs
  obtain ⟨r, hr⟩ := h (lam omega fun n => app σ (app (e g) n)) (mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    rw [app_lam hn, ← e.map_app]
    exact hσ.app_mem (hF (hgF n hn'))))
  have hl : ∀ s, s ∈ FinSeq (omega : W) → _ := fun s hs => lst_spec (P := fun n => n ∈ (omega : W) ∧ app g n = s) (isOrd_omega.mem (hg2 s hs).choose_spec.1) (hg2 s hs).choose_spec
  refine ⟨lam (FinSeq omega) fun s => app r (lst fun n => n ∈ (omega : W) ∧ app g n = s), ?_⟩
  have h1 : IsFn (e (lam (FinSeq omega) fun s => app r (lst fun n => n ∈ (omega : W) ∧ app g n = s))) (FinSeq (omega : U)) := by
    rw [← e.map_omega, ← e.map_FinSeq, e.isFn_iff]; exact isFn_lam _
  refine h1.ext hσ.isFn fun s hs => ?_
  rw [← e.map_omega, ← e.map_FinSeq] at hs
  obtain ⟨s, hs', rfl⟩ := e.mem_map.1 hs
  obtain ⟨-, ⟨h2, h3⟩, -⟩ := hl s hs'
  rw [← e.map_app, app_lam hs', e.map_app, hr, app_lam (e.mem_omega_iff.2 h2), ← e.map_app, h3]

/-- A strategy wins in a transitive submodel with the same reals if and only if it wins. -/
theorem wins_iff (h : ∀ x, x ∈ Rl U → ∃ y, e y = x) {σ E A : W} : Wins omega (e σ) (e E) (e A) ↔ Wins omega σ E A := by
  have h1 : ∀ x : W, Follows (e σ) (e E) (e x) ↔ Follows σ E x := fun x => by
    constructor
    · intro hf n hn hnE
      apply e.inj
      rw [e.map_app, e.map_app, e.map_rst]
      exact hf _ (e.mem_omega_iff.2 hn) (e.mem_iff.2 hnE)
    · intro hf n hn hnE
      obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
      rw [← e.map_app, hf n hn' (e.mem_iff.1 hnE), e.map_app, e.map_rst]
  unfold Wins
  refine and_congr (by rw [← e.isFunc_iff, e.map_FinSeq, e.map_omega]) ⟨fun h2 x hx hf => e.mem_iff.1 (h2 _ (e.isReal_iff.2 hx) ((h1 x).2 hf)), fun h2 x hx hf => ?_⟩
  obtain ⟨x, rfl⟩ := h x (mem_Rl.2 hx)
  exact e.mem_iff.2 (h2 x (e.isReal_iff.1 hx) ((h1 x).1 hf))

theorem map_evs : e evs = evs := e.eq_of fun n => by
  constructor
  · intro hn
    have hn' := mem_evs.1 hn
    obtain ⟨n, hn1, rfl⟩ := e.exists_omega hn'.1
    obtain ⟨k, hk, h1⟩ := (mem_evs_iff (e.mem_omega_iff.2 hn1)).1 hn
    obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
    exact ⟨n, (mem_evs_iff hn1).2 ⟨k, hk', e.inj (by rw [h1, e.map_dbl])⟩, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    have hn1 := (mem_evs.1 hn).1
    obtain ⟨k, hk, rfl⟩ := (mem_evs_iff hn1).1 hn
    exact (mem_evs_iff (e.mem_omega_iff.2 hn1)).2 ⟨e k, e.mem_omega_iff.2 hk, e.map_dbl k⟩

/-- Determinacy of a set of reals is absolute between transitive models with the same reals. -/
theorem isDet_iff (h : ∀ x, x ∈ Rl U → ∃ y, e y = x) {A : W} : IsDet omega evs (e A) ↔ IsDet omega evs A := by
  have h1 : ∀ E B : W, (∃ σ, Wins omega σ (e E) (e B)) ↔ ∃ σ, Wins omega σ E B := fun E B => by
    constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨σ, rfl⟩ := e.exists_strategy h hσ.1
      exact ⟨σ, (e.wins_iff h).1 hσ⟩
    · rintro ⟨σ, hσ⟩; exact ⟨e σ, (e.wins_iff h).2 hσ⟩
  unfold IsDet
  refine or_congr (by rw [← h1, e.map_evs]) ?_
  rw [← h1, e.map_sdiff, e.map_sdiff, e.map_omega, e.map_evs, show e (funcs omega omega) = funcs omega omega from e.map_Rl_eq h]

/-- The axiom of determinacy passes to a transitive submodel with the same reals. -/
theorem ad (h : ∀ x, x ∈ Rl U → ∃ y, e y = x) (hA : AD U) : AD W := fun A hAR =>
  (e.isDet_iff h).1 (hA (e A) (e.map_Rl_eq h ▸ e.subset_iff.2 hAR))

end EndEmb

/-! ### Levels of `L(C, ℝ)` -/

section Levels

variable {V : Type u} [L.Structure V] [IsZF V] {C γ : V}

/-- A level of `L(C, ℝ)` contains all reals. -/
theorem Rl_subset_Lv : Rl V ⊆ Lv (opair C (Rl V)) γ := fun x hx => by
  have hT := isTrans_Lv (opair C (Rl V)) γ
  exact hT _ (hT _ (hT _ (self_mem_Lv _ γ) (upair C (Rl V)) (by simp [opair])) (Rl V) (by simp)) x hx

/-- **Dependent choice in a level.** If the level `L_γ(C, ℝ)` is a model of ZF and dependent choice holds for relations on the reals, then the level satisfies dependent choice. -/
theorem IsZFs.dc (hC : C ⊆ Rl V) (hγ : IsOrd γ) (h : IsZFs (Lv (opair C (Rl V)) γ)) [IsZF (setSub (Lv (opair C (Rl V)) γ))] (hD : DCon (Rl V)) :
    DC (setSub (Lv (opair C (Rl V)) γ)) := by
  have hT := isTrans_Lv (opair C (Rl V)) γ
  let e := setEmb hT
  have hR : ∀ x, x ∈ Rl V → ∃ y, e y = x := fun x hx => ⟨⟨x, Rl_subset_Lv x hx⟩, rfl⟩
  have hCM : C ∈ Lv (opair C (Rl V)) γ := hT _ (hT _ (self_mem_Lv _ γ) (upair C C) (by simp [opair])) C (by simp)
  let c : setSub (Lv (opair C (Rl V)) γ) := ⟨C, hCM⟩
  have hRl := e.map_Rl_eq hR
  refine dc_of_inL (C := c) (e.subset_iff.1 (by rw [hRl]; exact hC)) (fun x => ?_) (e.dcon_Rl hR hD)
  have h1 := h.inL hγ (self_mem_Lv _ γ) x
  rwa [show (⟨opair C (Rl V), self_mem_Lv _ γ⟩ : setSub (Lv (opair C (Rl V)) γ)) = opair c (Rl _) from e.inj (by rw [e.map_opair, hRl]; rfl)] at h1

/-- **The class `L(C, ℝ)` satisfies dependent choice** if dependent choice holds for relations on the reals. -/
theorem dc_inL (hC : C ⊆ Rl V) (hD : DCon (Rl V)) : DC (classSub (InL (opair C (Rl V)))) := by
  let e : EndEmb (classSub (InL (opair C (Rl V)))) V := classEmb fun _ _ h => h.mem
  have hR : ∀ x, x ∈ Rl V → ∃ y, e y = x := fun x hx => ⟨⟨x, (inL_right C (Rl V)).mem hx⟩, rfl⟩
  let c : classSub (InL (opair C (Rl V))) := ⟨C, inL_left C (Rl V)⟩
  have hRl := e.map_Rl_eq hR
  refine dc_of_inL (C := c) (e.subset_iff.1 (by rw [hRl]; exact hC)) (fun x => ?_) (e.dcon_Rl hR hD)
  rw [← e.inL_iff fun α hα => ⟨⟨α, succ α, hα.succ, ord_mem_Lv_succ _ hα⟩, rfl⟩, e.map_opair, hRl]
  exact x.2

/-- A level `L_γ(C, ℝ)` that is a model of ZF satisfies the axiom of determinacy if and only if the sets of reals in the level are determined. -/
theorem ad_level_iff [IsZF (setSub (Lv (opair C (Rl V)) γ))] :
    AD (setSub (Lv (opair C (Rl V)) γ)) ↔ ∀ A, A ∈ Lv (opair C (Rl V)) γ → A ⊆ Rl V → IsDet omega evs A := by
  let e := setEmb (isTrans_Lv (opair C (Rl V)) γ)
  have hR : ∀ x, x ∈ Rl V → ∃ y, e y = x := fun x hx => ⟨⟨x, Rl_subset_Lv x hx⟩, rfl⟩
  have hRl := e.map_Rl_eq hR
  constructor
  · exact fun h A hA hAR => (e.isDet_iff hR (A := ⟨A, hA⟩)).2 (h ⟨A, hA⟩ (e.subset_iff.1 (by rw [hRl]; exact hAR)))
  · exact fun h A hAR => (e.isDet_iff hR).1 (h (e A) A.2 fun x hx => by have h1 := e.subset_iff.2 hAR x hx; rwa [hRl] at h1)

/-- The axiom of determinacy passes to a level `L_γ(C, ℝ)` that is a model of ZF. -/
theorem AD.level [IsZF (setSub (Lv (opair C (Rl V)) γ))] (hA : AD V) : AD (setSub (Lv (opair C (Rl V)) γ)) := ad_level_iff.2 fun A _ hAR => hA A hAR

variable {n : ℕ}

/-- There is a least level of `L(C, ℝ)` that is a model of ZF, and the sets of reals in it are determined. -/
def LevelAD (C : V) : Prop := ∃ γ, IsLst (opair C (Rl V)) γ ∧ ∀ A, A ∈ Lv (opair C (Rl V)) γ → A ⊆ Rl V → IsDet omega evs A

@[defn] protected theorem DP.levelAD {f : (Fin n → V) → V} (hf : DT f) : DP fun c => LevelAD (f c) := by unfold LevelAD; prove_def

end Levels

/-- `LevelAD` passes from a transitive submodel with the same reals to the larger model. -/
theorem EndEmb.levelAD {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) (h : ∀ x, x ∈ Rl U → ∃ y, e y = x) {C : W}
    (hC : LevelAD C) : LevelAD (e C) := by
  obtain ⟨γ, hγ, h1⟩ := hC
  have hRl := e.map_Rl_eq h
  have hX : opair (e C) (Rl U) = e (opair C (Rl W)) := by rw [e.map_opair, hRl]
  refine ⟨e γ, by rw [hX, e.isLst_iff]; exact hγ, fun A hA hAR => ?_⟩
  rw [hX, ← e.map_Lv] at hA
  obtain ⟨A, hA', rfl⟩ := e.mem_map.1 hA
  exact (e.isDet_iff h).2 (h1 A hA' (e.subset_iff.1 (by rwa [hRl])))

/-! ### Uniform definitions -/

section Uniform

variable {n : ℕ}

@[defnu] protected theorem UP.levelAD {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UP fun A c => LevelAD (f A c) := by
  unfold LevelAD; prove_up

end Uniform

end SetModel
