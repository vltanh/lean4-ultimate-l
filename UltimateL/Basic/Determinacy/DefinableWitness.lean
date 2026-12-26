module

public import UltimateL.Basic.Determinacy.KunenMeasures
public import UltimateL.Basic.Determinacy.MeasureCoding
public import UltimateL.Basic.Determinacy.SystemOperations

/-!
# Ordinal definable systems of ultrafilters

Under AD and dependent choice every ultrafilter on an ordinal below `Θ` is ordinal definable. So an ordinal definable closed condition on sequences of such ultrafilters has an ordinal definable
solution if it has a solution. This gives ordinal definable homogeneity systems.

* `exists_isOD_of_closed`: let `C` be a nonempty closed set of functions from `ω` to a set `A` whose elements are ordinal definable from `P`. If `C` is ordinal definable from `P`, then `C` has an
  element that is ordinal definable from `P`.
* `AD.isOD_ult_FinSeq`: the ultrafilters on the finite sequences of elements of a nonzero ordinal below `Θ` are ordinal definable.
* `IsLocOp κ ρ G`: the function `G` sends each system with support `κ` to a total system with support `ρ`, and each value of `G(ν)` depends only on the values of `ν` at finitely many nodes.
* `AD.exists_isOD_sys`: let `G` and the real `y` be ordinal definable from `P`. If `y` is not in the set of `G(ν)` for some system `ν` with support `κ`, then there is such a system that is
  ordinal definable from `P`. The systems with a sequence of ordinals that descends along `y`, which shows that `y` is not in the set of `G(ν)`, form a closed set.
* `AD.exists_isOD_sys_real`: let the real `x` be ordinal definable from `P`, and let `ψ` be a real formula. If `ψ` holds at `x` for the set of the reals `fd z` with `z` in the set of some system with
  support `κ`, then this holds for a system that is ordinal definable from `P`.

## References

* J. R. Steel, *The derived model theorem*, Lemma 7.2.
* G. Goldberg, D. Hathaway, *On `(Σ²₁)^{uB}` absoluteness between V and HOD*, arXiv:2505.01393, Lemma 9.2.
-/

@[expose] public section

namespace SetModel

universe u

section Closed

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {P A C : V}

/-! ### Closed sets of functions -/

/-- The finite sequences that are defined by taking the first ordinal definable extension that is an initial segment of an element of `C`. -/
noncomputable def fbr (P C m : V) : V := natRec ∅ (fun _ s => snoc s (pick P fun a => ∃ c, c ∈ C ∧ rst c (succ (dom s)) = snoc s a)) m

@[defn] protected theorem DT.fbr {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => fbr (f c) (g c) (h c) := by unfold SetModel.fbr; prove_def

@[defnu] protected theorem UT.fbr {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => fbr (f A c) (g A c) (h A c) := by
  unfold SetModel.fbr; prove_up

/-- **Closed sets.** Let `C` be a nonempty closed set of functions from `ω` to a set `A` whose elements are ordinal definable from `P`. If `C` is ordinal definable from `P`, then it has an element
that is ordinal definable from `P`. -/
theorem exists_isOD_of_closed (hA : ∀ a, a ∈ A → IsOD P a) (hC : IsOD P C) (hCf : ∀ c, c ∈ C → IsFunc c omega A)
    (hcl : ∀ y, IsFunc y omega A → (∀ n, n ∈ (omega : V) → ∃ c, c ∈ C ∧ rst c n = rst y n) → y ∈ C) (hne : ∃ c, c ∈ C) : ∃ c, c ∈ C ∧ IsOD P c := by
  have h0 : fbr P C ∅ = ∅ := natRec_empty (by prove_def)
  have hs : ∀ {m}, m ∈ (omega : V) → fbr P C (succ m) = snoc (fbr P C m) (pick P fun a => ∃ c, c ∈ C ∧ rst c (succ (dom (fbr P C m))) = snoc (fbr P C m) a) := fun hm =>
    natRec_succ (H := fun _ s => snoc s (pick P fun a => ∃ c, c ∈ C ∧ rst c (succ (dom s)) = snoc s a)) (by prove_def) hm
  -- each sequence is an initial segment of an element of `C`
  have h1 : ∀ m, m ∈ (omega : V) → ∃ c, c ∈ C ∧ rst c m = fbr P C m := fun m hm => by
    refine omega_induction (P := fun m => ∃ c, c ∈ C ∧ rst c m = fbr P C m) (by prove_def) ?_ (fun m hm ih => ?_) hm
    · obtain ⟨c, hc⟩ := hne
      exact ⟨c, hc, by rw [h0, rst_empty]⟩
    · obtain ⟨c, hc, h2⟩ := ih
      have hd : dom (fbr P C m) = m := by rw [← h2]; exact ((hCf c hc).rst (mem_omega_subset hm)).dom_eq
      have h3 := (pick_spec (P := P) (𝒜 := fun a => ∃ c, c ∈ C ∧ rst c (succ (dom (fbr P C m))) = snoc (fbr P C m) a)
        ⟨_, hA _ ((hCf c hc).app_mem hm), c, hc, by rw [hd, ← h2, (hCf c hc).snoc_rst hm]⟩).1
      rw [← hs hm, hd] at h3
      exact h3
  have hd : ∀ {m}, m ∈ (omega : V) → dom (fbr P C m) = m := fun hm => by
    obtain ⟨c, hc, h2⟩ := h1 _ hm
    rw [← h2]; exact ((hCf c hc).rst (mem_omega_subset hm)).dom_eq
  let y : V := lam omega fun m => app (fbr P C (succ m)) m
  have hy : IsFunc y omega A := (isFn_lam _).isFunc fun m hm => by
    obtain ⟨c, hc, h2⟩ := h1 _ (succ_mem_omega hm)
    rw [app_lam hm, ← h2, (hCf c hc).app_rst (mem_omega_subset (succ_mem_omega hm)) (by simp)]
    exact (hCf c hc).app_mem hm
  have h2 : ∀ m, m ∈ (omega : V) → rst y m = fbr P C m := fun m hm => by
    refine omega_induction (P := fun m => rst y m = fbr P C m) (by prove_def) (by rw [h0, rst_empty]) (fun m hm ih => ?_) hm
    obtain ⟨c, hc, h3⟩ := h1 _ (succ_mem_omega hm)
    have h4 : app y m = app c m := by
      rw [app_lam hm, ← h3, (hCf c hc).app_rst (mem_omega_subset (succ_mem_omega hm)) (by simp)]
    have h5 : rst c m = fbr P C m := by
      obtain ⟨c', hc', h5⟩ := h1 m hm
      have h6 := (hCf c' hc').rst (mem_omega_subset hm)
      rw [h5] at h6
      have h7 : ∀ a, rst (snoc (fbr P C m) a) m = fbr P C m := fun a =>
        (h6.isFn.isFunc (y := A ∪ upair a a) fun i hi => mem_union.2 (.inl (h6.app_mem hi))).rst_snoc (mem_union.2 (.inr (by simp)))
      rw [← rst_rst (f := c) (a := m) (b := succ m) (fun z hz => mem_succ.2 (.inl hz)), h3, hs hm, h7]
    rw [← hy.snoc_rst hm, ih, ← h3, ← (hCf c hc).snoc_rst hm, h4, h5]
  refine ⟨y, hcl y hy fun m hm => ?_, IsOD.op₂ (F := fun _ P C => lam omega fun m => app (fbr P C (succ m)) m) (by prove_up) (.self P) hC⟩
  obtain ⟨c, hc, h3⟩ := h1 m hm
  exact ⟨c, hc, h3.trans (h2 m hm).symm⟩

end Closed

section Ultrafilters

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {P κ ρ θ G l U ν ν' x y c : V}

/-! ### Ultrafilters on finite sequences of ordinals -/

/-- The image of an ultrafilter under a function. -/
theorem IsUltOn.image {T Z j : V} (hU : IsUltOn T U) (hj : IsFunc j T Z) : IsUltOn Z (sep (power Z) fun Y => sep T (fun t => app j t ∈ Y) ∈ U) := by
  have hB : ∀ Y t, t ∈ sep T (fun t => app j t ∈ Y) ↔ t ∈ T ∧ app j t ∈ Y := fun Y t => mem_sep
  have hm : ∀ Y, Y ∈ sep (power Z) (fun Y => sep T (fun t => app j t ∈ Y) ∈ U) ↔ Y ⊆ Z ∧ sep T (fun t => app j t ∈ Y) ∈ U := fun Y => by rw [mem_sep, mem_power]
  have hs : ∀ Y, sep T (fun t => app j t ∈ Y) ⊆ T := fun Y t ht => ((hB Y t).1 ht).1
  refine ⟨fun Y hY => ((hm Y).1 hY).1, fun Y Z hY hYZ hZ => (hm Z).2 ⟨hZ, ?_⟩, fun Y Z hY hZ => (hm _).2 ⟨?_, ?_⟩, fun Y hY => ?_, fun h1 => ?_⟩
  · exact hU.up _ _ ((hm Y).1 hY).2 (fun t ht => (hB Z t).2 ⟨((hB Y t).1 ht).1, hYZ _ ((hB Y t).1 ht).2⟩) (hs Z)
  · exact fun w hw => ((hm Y).1 hY).1 w (mem_inter.1 hw).1
  · refine hU.up _ _ (hU.inter _ _ ((hm Y).1 hY).2 ((hm Z).1 hZ).2) (fun t ht => ?_) (hs _)
    obtain ⟨h1, h2⟩ := mem_inter.1 ht
    exact (hB _ t).2 ⟨((hB Y t).1 h1).1, mem_inter.2 ⟨((hB Y t).1 h1).2, ((hB Z t).1 h2).2⟩⟩
  · refine (hU.dich _ (hs Y)).imp (fun h1 => (hm Y).2 ⟨hY, h1⟩) fun h1 => (hm _).2 ⟨fun w hw => (mem_sdiff.1 hw).1, hU.up _ _ h1 (fun t ht => ?_) (hs _)⟩
    obtain ⟨h2, h3⟩ := mem_sdiff.1 ht
    exact (hB _ t).2 ⟨h2, mem_sdiff.2 ⟨hj.app_mem h2, fun h4 => h3 ((hB Y t).2 ⟨h2, h4⟩)⟩⟩
  · obtain ⟨t, ht⟩ := hU.nonempty ((hm ∅).1 h1).2
    exact notMem_empty _ ((hB ∅ t).1 ht).2

/-- **Every ultrafilter on the finite sequences of elements of a nonzero ordinal below `Θ` is ordinal definable**, under AD and dependent choice. -/
theorem AD.isOD_ult_FinSeq (h : AD V) (hdc : DC V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (h0 : κ ≠ ∅) (hU : IsUltOn (FinSeq κ) U) (P : V) : IsOD P U := by
  have hκO := hθ.isOrd.mem hκ
  have hj := isFunc_seqIso hκO
  have hU' := hU.image hj
  have hI : IsImR (seqOrd κ) := ((hθ.isImR hκ h0).FinSeq).image (F := app (seqIso κ)) (fun s hs => hj.app_mem hs) fun α hα => exists_seqIso_eq hκO hα
  have h1 := h.isOD_ult (isOrd_seqOrd hκO) hI (hdc _) hU' P
  have h2 := IsOD.op₂ (F := fun _ κ U => sep (power (FinSeq κ)) fun X => repl X (app (seqIso κ)) ∈ U) (by prove_up) (.ord hκO) h1
  convert h2 using 1
  refine SetModel.ext fun X => ?_
  rw [mem_sep, mem_power, mem_sep, mem_power]
  have h3 : X ⊆ FinSeq κ → sep (FinSeq κ) (fun s => app (seqIso κ) s ∈ repl X (app (seqIso κ))) = X := fun hX => SetModel.ext fun s => by
    rw [mem_sep, mem_repl]
    exact ⟨fun ⟨hs, t, ht, h4⟩ => seqIso_inj hκO hs (hX t ht) h4 ▸ ht, fun hs => ⟨hX s hs, s, hs, rfl⟩⟩
  constructor
  · intro hX
    refine ⟨hU.sub X hX, fun α hα => ?_, (h3 (hU.sub X hX)).symm ▸ hX⟩
    obtain ⟨s, hs, rfl⟩ := (mem_repl).1 hα
    exact hj.app_mem (hU.sub X hX s hs)
  · exact fun ⟨hX, _, h4⟩ => h3 hX ▸ h4

/-! ### Functions from systems to systems -/

/-- The function `G` sends each system with support `κ` to a total system with support `ρ`. Each value of `G(ν)` depends only on the values of `ν` at finitely many nodes: those with a code below
some number. -/
structure IsLocOp (κ ρ G : V) : Prop where
  sys : ∀ ν, IsSys κ ν → IsSys ρ (app G ν)
  total : ∀ ν, IsSys κ ν → dom (app G ν) = FinSeq omega
  loc : ∀ s, s ∈ FinSeq (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ ν ν', IsSys κ ν → IsSys κ ν' → (∀ u, u ∈ FinSeq (omega : V) → cod u ∈ N → app ν u = app ν' u) →
    app (app G ν) s = app (app G ν') s

/-- The system that the first components of the values of `c` define: the value at a node `s` is the first component of `c` at the code of `s`, and `s` is not in the domain if this is empty. -/
noncomputable def dcSys (c : V) : V := lam (sep (FinSeq omega) fun s => pfst (app c (cod s)) ≠ ∅) fun s => pfst (app c (cod s))

@[defn] protected theorem DT.dcSys {f : (Fin n → V) → V} (hf : DT f) : DT fun c => dcSys (f c) := by unfold SetModel.dcSys; prove_def

@[defnu] protected theorem UT.dcSys {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => dcSys (f A c) := by unfold SetModel.dcSys; prove_up

theorem mem_dom_dcSys {s : V} : s ∈ dom (dcSys c) ↔ s ∈ FinSeq (omega : V) ∧ pfst (app c (cod s)) ≠ ∅ := by rw [dcSys, (isFn_lam _).dom_eq, mem_sep]

theorem app_dcSys {s : V} (hs : s ∈ FinSeq (omega : V)) : app (dcSys c) s = pfst (app c (cod s)) := by
  by_cases h : s ∈ dom (dcSys c)
  · have h1 : s ∈ sep (FinSeq omega) (fun s => pfst (app c (cod s)) ≠ ∅) := (mem_sep).2 (mem_dom_dcSys.1 h)
    rw [dcSys, app_lam h1]
  · rw [app_eq_empty_of_notMem h]
    by_contra h1
    exact h (mem_dom_dcSys.2 ⟨hs, fun h2 => h1 h2.symm⟩)

/-- The sequence of the pairs of the value of `ν` at the node with the code `i` and the value of `a` at `i`. -/
noncomputable def ecSys (ν a : V) : V := lam omega fun i => opair (bigU (sep (FinSeq omega) fun s => cod s = i) (app ν)) (app a i)

theorem ecSys_fst {a i : V} (hi : i ∈ (omega : V)) : pfst (app (ecSys ν a) i) = bigU (sep (FinSeq omega) fun s => cod s = i) (app ν) := by rw [ecSys, app_lam hi, pfst_opair]

theorem ecSys_snd {a i : V} (hi : i ∈ (omega : V)) : psnd (app (ecSys ν a) i) = app a i := by rw [ecSys, app_lam hi, psnd_opair]

theorem bigU_cod {s : V} (hs : s ∈ FinSeq (omega : V)) : bigU (sep (FinSeq omega) fun t => cod t = cod s) (app ν) = app ν s := SetModel.ext fun z => by
  rw [mem_bigU (F := app ν)]
  constructor
  · rintro ⟨t, ht, hz⟩
    obtain ⟨ht, h1⟩ := (mem_sep).1 ht
    rwa [← cod_inj ht hs h1]
  · exact fun hz => ⟨s, (mem_sep).2 ⟨hs, rfl⟩, hz⟩

theorem IsSys.dcSys_ecSys (h : IsSys κ ν) (a : V) : dcSys (ecSys ν a) = ν := by
  have h1 : ∀ {s}, s ∈ FinSeq (omega : V) → pfst (app (ecSys ν a) (cod s)) = app ν s := fun hs => by rw [ecSys_fst (cod_mem hs), bigU_cod hs]
  have h2 : dom (dcSys (ecSys ν a)) = dom ν := SetModel.ext fun s => by
    rw [mem_dom_dcSys, h.mem_dom_iff]
    exact and_congr_right fun hs => by rw [h1 hs]
  have h3 : IsFn (dcSys (ecSys ν a)) (dom (dcSys (ecSys ν a))) := by rw [dcSys, (isFn_lam _).dom_eq]; exact isFn_lam _
  refine IsFn.ext (h2 ▸ h3) h.isFn fun s hs => ?_
  rw [app_dcSys (h.mem_FinSeq hs), h1 (h.mem_FinSeq hs)]

/-- The sequences `c` of pairs that consist of a system `ν` with support `κ` and of a sequence of ordinals that descends along `y` in the ultrapowers by the ultrafilters of `G(ν)`. -/
noncomputable def witS (κ ρ G l y : V) : V :=
  sep (funcs omega (prod (Ults (FinSeq κ) ∪ upair ∅ ∅) (jS (FinSeq ρ) l (Ults (FinSeq ρ))))) fun c => IsSys κ (dcSys c) ∧ ∀ m, m ∈ (omega : V) →
    psnd (app c (succ m)) ∈ jj (FinSeq ρ) l (app (app G (dcSys c)) (rst y m)) (app (app G (dcSys c)) (rst y (succ m))) m (psnd (app c m))

@[defnu] protected theorem UT.witS {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UT fun A c => witS (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.witS; prove_up

theorem mem_witS : c ∈ witS κ ρ G l y ↔ IsFunc c omega (prod (Ults (FinSeq κ) ∪ upair ∅ ∅) (jS (FinSeq ρ) l (Ults (FinSeq ρ)))) ∧ IsSys κ (dcSys c) ∧ ∀ m, m ∈ (omega : V) →
    psnd (app c (succ m)) ∈ jj (FinSeq ρ) l (app (app G (dcSys c)) (rst y m)) (app (app G (dcSys c)) (rst y (succ m))) m (psnd (app c m)) := by rw [witS, mem_sep, mem_funcs]

theorem isSys_dcSys_of (hc : ∀ n, n ∈ (omega : V) → ∃ c', IsSys κ (dcSys c') ∧ ∀ i, i ∈ n → app c' i = app c i) : IsSys κ (dcSys c) := by
  have key : ∀ {s}, s ∈ FinSeq (omega : V) → ∃ ν', IsSys κ ν' ∧ ∀ t, t ∈ FinSeq (omega : V) → cod t ∈ succ (cod s) → (t ∈ dom (dcSys c) ↔ t ∈ dom ν') ∧ app (dcSys c) t = app ν' t := fun {s} hs => by
    obtain ⟨c', h1, h2⟩ := hc _ (succ_mem_omega (cod_mem hs))
    exact ⟨_, h1, fun t ht h3 => ⟨by rw [mem_dom_dcSys, mem_dom_dcSys, h2 _ h3], by rw [app_dcSys ht, app_dcSys ht, h2 _ h3]⟩⟩
  have hs' : ∀ {s : V}, cod s ∈ succ (cod s) := mem_succ.2 (.inr rfl)
  have hr : ∀ {s k : V}, s ∈ FinSeq (omega : V) → k ∈ dom s → rst s k ∈ FinSeq (omega : V) ∧ cod (rst s k) ∈ succ (cod s) := fun hs hk =>
    ⟨(rst_mem_FinSeq hs (mem_succ.2 (.inl hk))).1, mem_succ.2 (.inl (cod_rst_lt hs hk))⟩
  refine ⟨⟨_, isFn_lam _, fun s hs => ((mem_sep).1 hs).1⟩, ?_, fun s k hs hk => ?_, fun s hs => ?_, fun s hs k hk X hX => ?_⟩
  · obtain ⟨ν', h1, h2⟩ := key (empty_mem_FinSeq omega)
    exact (h2 _ (empty_mem_FinSeq omega) hs').1.2 h1.root
  all_goals
    have hsF := (mem_dom_dcSys.1 hs).1
    obtain ⟨ν', h1, h2⟩ := key hsF
    have h3 := (h2 _ hsF hs').1.1 hs
  · exact (h2 _ (hr hsF hk).1 (hr hsF hk).2).1.2 (h1.restr s k h3 hk)
  · rw [(h2 _ hsF hs').2]; exact h1.ult s h3
  · rw [(h2 _ (hr hsF hk).1 (hr hsF hk).2).2] at hX
    rw [(h2 _ hsF hs').2]; exact h1.coh s h3 k hk X hX

/-- The conditions that define `witS κ ρ G l y` are closed. -/
theorem IsLocOp.closed_witS (hG : IsLocOp κ ρ G) (hy : y ∈ Rl V) (hc : IsFunc c omega (prod (Ults (FinSeq κ) ∪ upair ∅ ∅) (jS (FinSeq ρ) l (Ults (FinSeq ρ)))))
    (h : ∀ n, n ∈ (omega : V) → ∃ c', c' ∈ witS κ ρ G l y ∧ rst c' n = rst c n) : c ∈ witS κ ρ G l y := by
  have h' : ∀ n, n ∈ (omega : V) → ∃ c', c' ∈ witS κ ρ G l y ∧ ∀ i, i ∈ n → app c' i = app c i := fun n hn => by
    obtain ⟨c', h1, h2⟩ := h n hn
    exact ⟨c', h1, fun i hi => by rw [← hc.app_rst (mem_omega_subset hn) hi, ← h2, (mem_witS.1 h1).1.app_rst (mem_omega_subset hn) hi]⟩
  have hs : IsSys κ (dcSys c) := isSys_dcSys_of fun n hn => let ⟨c', h1, h2⟩ := h' n hn; ⟨c', (mem_witS.1 h1).2.1, h2⟩
  refine mem_witS.2 ⟨hc, hs, fun m hm => ?_⟩
  obtain ⟨N, hN, h1⟩ := hG.loc _ ((mem_Rl.1 hy).rst_mem_FinSeq hm)
  obtain ⟨N', hN', h2⟩ := hG.loc _ ((mem_Rl.1 hy).rst_mem_FinSeq (succ_mem_omega hm))
  obtain ⟨c', h3, h4⟩ := h' (N ∪ (N' ∪ succ (succ m))) (isOrd_omega.union_mem hN (isOrd_omega.union_mem hN' (succ_mem_omega (succ_mem_omega hm))))
  obtain ⟨-, h5, h6⟩ := mem_witS.1 h3
  have h7 := h6 m hm
  rwa [h1 _ _ h5 hs fun u hu h8 => by rw [app_dcSys hu, app_dcSys hu, h4 _ (mem_union.2 (.inl h8))],
    h2 _ _ h5 hs fun u hu h8 => by rw [app_dcSys hu, app_dcSys hu, h4 _ (mem_union.2 (.inr (mem_union.2 (.inl h8))))],
    h4 m (mem_union.2 (.inr (mem_union.2 (.inr (mem_succ.2 (.inl (by simp))))))), h4 (succ m) (mem_union.2 (.inr (mem_union.2 (.inr (by simp)))))] at h7

theorem IsLocOp.mem_SS_iff (hG : IsLocOp κ ρ G) (hν : IsSys κ ν) (hy : y ∈ Rl V) : y ∈ SS (app G ν) ↔ CC (lam omega fun m => app (app G ν) (rst y m)) := by
  rw [mem_SS, hG.total ν hν]
  exact ⟨fun h => h.2.2, fun h => ⟨hy, fun m hm => (mem_Rl.1 hy).rst_mem_FinSeq hm, h⟩⟩

/-- **Ordinal definable systems.** Under AD and dependent choice, let `κ ∈ Θ` be an infinite ordinal and let `G` be a function from the systems with support `κ` to total systems with support `ρ`
such that each value of `G(ν)` depends only on finitely many values of `ν`. Let `G` and the real `y` be ordinal definable from `P`. If `y` is not in the set of `G(ν)` for some system `ν` with
support `κ`, then there is such a system that is ordinal definable from `P`. -/
theorem AD.exists_isOD_sys (h : AD V) (hdc : DC V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (h0 : κ ≠ ∅) (hρ : IsOrd ρ) (hρω : omega ⊆ ρ) (hG : IsLocOp κ ρ G) (hGo : IsOD P G) (hy : y ∈ Rl V)
    (hyo : IsOD P y) (hν : IsSys κ ν) (hyν : y ∉ SS (app G ν)) : ∃ ν', IsSys κ ν' ∧ IsOD P ν' ∧ y ∉ SS (app G ν') := by
  obtain ⟨l, hl, hl1⟩ := exists_hartogs ρ
  have hρl := (hl1 ρ).2 ⟨hρ, .refl _⟩
  have hU : ∀ {ν}, IsSys κ ν → ∀ {m}, m ∈ (omega : V) → app (app G ν) (rst y m) ∈ Ults (FinSeq ρ) := fun {ν} hν {m} hm =>
    mem_Ults.2 ((hG.sys ν hν).ult _ (hG.total ν hν ▸ (mem_Rl.1 hy).rst_mem_FinSeq hm)).1
  have hul : ∀ {U}, U ∈ Ults (FinSeq ρ) → IsUlp (FinSeq ρ) l U := fun hU => h.isUlp (mem_Ults.1 hU) hl.1 (hdc _)
  have hco : ∀ {ν}, IsSys κ ν → IsCohSeq ρ (lam omega fun m => app (app G ν) (rst y m)) := fun {ν} hν =>
    (hG.sys ν hν).isCohSeq (mem_Rl.1 hy) fun m hm => hG.total ν hν ▸ (mem_Rl.1 hy).rst_mem_FinSeq hm
  have key : ∃ c, c ∈ witS κ ρ G l y ∧ IsOD P c := by
    refine exists_isOD_of_closed (A := prod (Ults (FinSeq κ) ∪ upair ∅ ∅) (jS (FinSeq ρ) l (Ults (FinSeq ρ)))) (fun p hp => ?_) ?_ (fun c hc => (mem_witS.1 hc).1)
      (fun c hc h1 => hG.closed_witS hy hc h1) ?_
    · obtain ⟨U, α, hU', hα, rfl⟩ := mem_prod.1 hp
      refine .opair ((mem_union.1 hU').elim (fun h1 => h.isOD_ult_FinSeq hdc hθ hκ h0 (mem_Ults.1 h1) P) fun h1 => ?_) (.ord ((isOrd_jS fun U hU => hul hU).mem hα))
      rw [mem_upair, or_self] at h1
      exact h1 ▸ .empty
    · exact IsOD.of_UT (f := fun _ c => witS (c 0) (c 1) (c 2) (c 3) (c 4)) (by prove_up) (c := ![κ, ρ, G, l, y]) fun i => by
        fin_cases i <;> [exact .ord (hθ.isOrd.mem hκ); exact .ord hρ; exact hGo; exact .ord hl.1; exact hyo]
    · rw [hG.mem_SS_iff hν hy] at hyν
      obtain ⟨a, ha, h1⟩ := (hco hν).exists_descending (l := l) (fun m hm => by rw [app_lam hm]; exact hul (hU hν hm)) hρ hρω hl hρl hyν
      refine ⟨ecSys ν a, mem_witS.2 ⟨(isFn_lam _).isFunc fun i hi => ?_, ?_, fun m hm => ?_⟩⟩
      · rw [app_lam hi]
        refine opair_mem_prod.2 ⟨?_, mem_jS.2 ⟨_, hU hν hi, by have := (h1 i hi).1; rwa [app_lam hi] at this⟩⟩
        by_cases h2 : ∃ s, s ∈ dom ν ∧ cod s = i
        · obtain ⟨s, hs, rfl⟩ := h2
          rw [bigU_cod (hν.mem_FinSeq hs)]
          exact mem_union.2 (.inl (mem_Ults.2 (hν.ult s hs).1))
        · refine mem_union.2 (.inr ?_)
          rw [mem_upair, or_self]
          refine eq_empty_iff.2 fun z hz => ?_
          obtain ⟨s, hs, hz⟩ := (mem_bigU (F := app ν)).1 hz
          refine notMem_empty z ?_
          rwa [app_eq_empty_of_notMem fun h3 => h2 ⟨s, h3, ((mem_sep).1 hs).2⟩] at hz
      · rwa [hν.dcSys_ecSys]
      · obtain ⟨-, h2⟩ := h1 m hm
        rw [app_lam hm, app_lam (succ_mem_omega hm)] at h2
        rwa [hν.dcSys_ecSys, ecSys_snd hm, ecSys_snd (succ_mem_omega hm)]
  obtain ⟨c, hc, hco'⟩ := key
  obtain ⟨-, h1, h2⟩ := mem_witS.1 hc
  refine ⟨dcSys c, h1, .op₁ (F := fun _ c => dcSys c) (by prove_up) hco', fun h3 => ?_⟩
  rw [hG.mem_SS_iff h1 hy] at h3
  refine (hco h1).not_descending (l := l) (a := lam omega fun m => psnd (app c m)) (fun m hm => ?_) (hdc _) h3 fun m hm => ?_
  · rw [app_lam hm]; exact hul (hU h1 hm)
  · rw [app_lam hm, app_lam hm, app_lam (succ_mem_omega hm), app_lam (succ_mem_omega hm)]; exact h2 m hm

/-! ### Systems that satisfy a real formula -/

/-- The set of the systems with support `κ`. -/
noncomputable def Systs (κ : V) : V := sep (power (prod (FinSeq omega) (power (power (FinSeq κ))))) (IsSys κ)

@[defn] protected theorem DT.Systs {f : (Fin n → V) → V} (hf : DT f) : DT fun c => Systs (f c) := by unfold SetModel.Systs; prove_def

@[defnu] protected theorem UT.Systs {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => Systs (f A c) := by unfold SetModel.Systs; prove_up

theorem mem_Systs : ν ∈ Systs κ ↔ IsSys κ ν := by
  rw [Systs, mem_sep, mem_power]
  refine and_iff_right_of_imp fun h p hp => ?_
  obtain ⟨s, hs, rfl⟩ := h.isFn.mem_iff.1 hp
  exact opair_mem_prod.2 ⟨h.mem_FinSeq hs, mem_power.2 fun X hX => mem_power.2 ((h.ult s hs).1.sub X hX)⟩

/-- **The basis theorem for systems.** Under AD and dependent choice let `κ ∈ Θ` be an infinite ordinal such that the ultrafilters on `FinSeq κ` form an image of the reals. Let `ψ` be a real formula
and let the real `x` be ordinal definable from `P`. If `ψ` holds at `x` for the set of the reals `fd z`, `z` in the set of `ν`, for some system `ν` with support `κ`, then this holds for such a
system that is ordinal definable from `P`. -/
theorem AD.exists_isOD_sys_real (h : AD V) (hdc : DC V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hω : omega ⊆ κ) (hI : IsImR (Ults (FinSeq κ))) (ψ : RF 1) (hx : x ∈ Rl V) (hxo : IsOD P x)
    (hν : IsSys κ ν) (h1 : ψ.Real (repl (SS ν) fd) ![x]) : ∃ ν', IsSys κ ν' ∧ IsOD P ν' ∧ ψ.Real (repl (SS ν') fd) ![x] := by
  have hG : ∀ {ν}, IsSys κ ν → app (lam (Systs κ) (ψ.neg.ev κ)) ν = ψ.neg.ev κ ν := fun hν => app_lam (mem_Systs.2 hν)
  have hy := jn_mem hx hx
  have h2 : ∀ {ν}, IsSys κ ν → (jn x x ∉ SS (ψ.neg.ev κ ν) ↔ ψ.Real (repl (SS ν) fd) ![x]) := fun hν => by
    have h3 : (fun i : Fin 1 => sc (jn x x) (num i)) = ![x] := funext fun i => by
      fin_cases i; exact (sc_empty _).trans (evn_jn hx hx)
    rw [h.mem_SS_neg hdc hθ hκ hω hI hν, and_iff_right hy, not_not, h3]
  have h0 : κ ≠ ∅ := fun h3 => notMem_empty _ (h3 ▸ hω _ empty_mem_omega)
  obtain ⟨hρ, hρω⟩ := (h.op_spec hdc hθ hκ hω hI ψ.neg).1
  obtain ⟨ν', h3, h4, h5⟩ := h.exists_isOD_sys (P := P) (G := lam (Systs κ) (ψ.neg.ev κ)) (y := jn x x) hdc hθ hκ h0 (hθ.isOrd.mem hρ) hρω
    ⟨fun ν hν => by rw [hG hν]; exact h.isSys_ev hdc hθ hκ hω hI hν _, fun ν hν => by rw [hG hν]; exact ψ.dom_ev_neg, fun s hs => by
      obtain ⟨N, hN, h3⟩ := h.ev_local hdc hθ hκ hω hI ψ.neg hs
      exact ⟨N, hN, fun ν ν' hν hν' h4 => by rw [hG hν, hG hν']; exact h3 ν ν' hν hν' h4⟩⟩
    (.op₁ (F := fun _ κ => lam (Systs κ) (ψ.neg.ev κ)) (by prove_up) (.ord (hθ.isOrd.mem hκ))) hy (.op₁ (F := fun _ x => jn x x) (by prove_up) hxo) hν
      (by rw [hG hν]; exact (h2 hν).2 h1)
  exact ⟨ν', h3, h4, (h2 h3).1 (by rwa [hG h3] at h5)⟩

end Ultrafilters

end SetModel
