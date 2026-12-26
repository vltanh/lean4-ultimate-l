module

public import UltimateL.Basic.Determinacy.CodingStep
public import UltimateL.Basic.Determinacy.DependentChoice
public import UltimateL.Basic.Determinacy.MeasureCoding
public import UltimateL.Basic.Determinacy.ScaleUniformization
public import UltimateL.Basic.OrdinalDefinability.BasisDefs
public import UltimateL.Basic.OrdinalDefinability.HODL
public import UltimateL.Basic.OrdinalDefinability.MeasuresAboveTheta
public import UltimateL.Basic.UniversallyBaire.SuslinSets
public import UltimateL.External.Woodin.ReflectedSentence
public import UltimateL.External.Woodin.Sealing

/-!
# `V = Ultimate-L` implies that the universally Baire sets are not sealed

The theorem of Woodin that `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)` if `V = Ultimate-L` (`notSealed`), from two statements about the models `L(A, ℝ)`:

* `ReflectionTheorem`: if `A` is universally Baire, then `L(A, ℝ)` has a class of Suslin sets of reals that is closed under real formulas and uniformization and reflects the real formulas that hold for
  some set of reals.
* `BasisTheorem`: in a countable model of AD and DC every such class has the basis property `BasisUB`.

## The argument

Let the reflected sentence be true in `H = HOD^{L(A, ℝ)}`, with the witnesses `γ` and `x`. The real `x` is ordinal definable in `L(A, ℝ)`, so the coding formula `ψ` holds at `x` for some set of reals of
`L(A, ℝ)`, hence for a set in the good class. The good class has Skolem functions for `ψ` and this set, and by the basis property the set and the functions may be taken ordinal definable, and universally
Baire in `H` for the spaces in `V_Θ`. Because of the Skolem functions, `ψ` holds in `H` at `x` for the intersection of the set with `H` (`SkolemF.real_iff`). There are no measures of `H` above `Θ`, so
`γ ⊆ Θ`, and the witnesses `γ` and `x` say that `ψ` is false for this set.

## References

* W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic*, Singapore, 2019, Remark 4.4.
* G. Goldberg, D. Hathaway, *On `(Σ²₁)^{uB}` absoluteness between V and HOD* (arXiv:2505.01393), Section 9.
* J. R. Steel, *The derived model theorem*, Lemma 7.2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Two sets of reals in one -/

section Parts

variable {V : Type u} [L.Structure V] [IsZF V] {E F y k : V} {n : ℕ}

/-- The part of `E` with the tag `k`: the reals `y` such that `E` contains `y` with the tag `k`. -/
noncomputable def tpt (k E : V) : V := sep (Rl V) fun y => mk k y ∈ E

@[defn] protected theorem DT.tpt {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => tpt (f c) (g c) := by unfold SetModel.tpt; prove_def

@[defnu] protected theorem UT.tpt {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => tpt (f A c) (g A c) := by unfold SetModel.tpt; prove_up

theorem mem_tpt : y ∈ tpt k E ↔ y ∈ Rl V ∧ mk k y ∈ E := mem_sep

theorem tpt_subset : tpt k E ⊆ Rl V := fun _ h => (mem_tpt.1 h).1

/-- The set with the parts `E` and `F` for the tags `0` and `1`. -/
noncomputable def tpj (E F : V) : V := sep (Rl V) fun w => (tg w = ∅ ∧ odd w ∈ E) ∨ (¬ tg w = ∅ ∧ odd w ∈ F)

theorem tpt_tpj_zero (hE : E ⊆ Rl V) : tpt ∅ (tpj E F) = E := SetModel.ext fun y => by
  rw [mem_tpt, tpj, mem_sep]
  constructor
  · rintro ⟨hy, -, h⟩
    rw [tg_mk empty_mem_omega hy, odd_mk empty_mem_omega hy] at h
    exact h.elim (fun h => h.2) fun h => (h.1 rfl).elim
  · intro h
    have hy := hE y h
    rw [tg_mk empty_mem_omega hy, odd_mk empty_mem_omega hy]
    exact ⟨hy, mk_mem empty_mem_omega hy, .inl ⟨rfl, h⟩⟩

theorem tpt_tpj_one (hF : F ⊆ Rl V) : tpt (succ ∅) (tpj E F) = F := SetModel.ext fun y => by
  have h1 : succ (∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega
  rw [mem_tpt, tpj, mem_sep]
  constructor
  · rintro ⟨hy, -, h⟩
    rw [tg_mk h1 hy, odd_mk h1 hy] at h
    exact h.elim (fun h => (succ_ne_empty _ h.1).elim) fun h => h.2
  · intro h
    have hy := hF y h
    rw [tg_mk h1 hy, odd_mk h1 hy]
    exact ⟨hy, mk_mem h1 hy, .inr ⟨succ_ne_empty _, h⟩⟩

/-- A good class contains with two sets the set that has them as parts. -/
theorem IsGood.tpj {𝒟 : V → Prop} (h𝒟 : IsGood 𝒟) (hE : 𝒟 E) (hF : 𝒟 F) : 𝒟 (tpj E F) := by
  have hr := h𝒟.isRealClass
  have h0 : 𝒟 (sep (Rl V) fun w => tg w = ∅) := h𝒟.of_UR (P := fun A w => tg w = ∅) (by prove_ur)
  have h1 : ∀ {E : V}, 𝒟 E → 𝒟 (sep (Rl V) fun w => odd w ∈ E) := fun {E} hE => by
    refine (congrArg 𝒟 (SetModel.ext fun w => ?_)).mp (h𝒟.pre _ _ hE isCts_odd)
    rw [mem_pre, mem_sep]
    exact and_congr_right fun hw => by rw [app_lam hw]
  have h2 := hr.not (hr.and (hr.not (hr.and h0 (h1 hE))) (hr.not (hr.and (hr.not h0) (h1 hF))))
  refine (congrArg 𝒟 (SetModel.ext fun w => ?_)).mp h2
  rw [mem_sep, SetModel.tpj, mem_sep]
  exact and_congr_right fun _ => by tauto

end Parts

/-! ### Skolem functions for a real formula -/

section Skolem

variable {V : Type u} [L.Structure V] [IsZF V]

/-- Finitely many reals are the first sections of one real. -/
theorem exists_sc_num : ∀ {n : ℕ} (c : Fin n → V), (∀ i, c i ∈ Rl V) → ∃ d, d ∈ Rl V ∧ ∀ i : Fin n, sc d (num i) = c i
  | 0, _, _ => ⟨cstR ∅, cstR_mem empty_mem_omega, fun i => i.elim0⟩
  | n + 1, c, hc => by
    obtain ⟨d, hd, h⟩ := exists_sc_num (fun i : Fin n => c i.succ) fun i => hc _
    refine ⟨jn (c 0) d, jn_mem (hc 0) hd, Fin.cases ?_ fun i => ?_⟩
    · exact (sc_empty _).trans (evn_jn (hc 0) hd)
    · exact (sc_succ (num_mem_omega i)).trans ((congrArg (sc · _) (odd_jn (hc 0) hd)).trans (h i))

/-- The set `F` codes Skolem functions for the formula `φ` and the set `E`: for each quantified part `∀ y, χ` of `φ`, one part of `F` contains for each `d` for which `χ` fails at the sections of `d` and
some `y` exactly one such `y`. -/
def SkolemF (E : V) : ∀ {n : ℕ}, RF n → V → Prop
  | _, .falsum, _ => True
  | _, .mem _, _ => True
  | _, .jn _ _ _, _ => True
  | _, .sec _ _ _, _ => True
  | _, .val _ _ _, _ => True
  | _, .suc _ _, _ => True
  | _, .imp φ ψ, F => SkolemF E φ (tpt ∅ F) ∧ SkolemF E ψ (tpt (succ ∅) F)
  | n, .all φ, F => SkolemF E φ (tpt ∅ F) ∧ ∀ d, d ∈ Rl V → (∃ y, y ∈ Rl V ∧ ¬ φ.Real E (Fin.snoc (fun i : Fin n => sc d (num i)) y)) →
      ∃ y, y ∈ Rl V ∧ ¬ φ.Real E (Fin.snoc (fun i : Fin n => sc d (num i)) y) ∧ ∀ z, z ∈ Rl V → (jn d z ∈ tpt (succ ∅) F ↔ z = y)

/-- **A good class contains Skolem functions** for each real formula and each member. -/
theorem IsGood.exists_skolemF {𝒟 : V → Prop} (h𝒟 : IsGood 𝒟) {E : V} (hE : 𝒟 E) : ∀ {n : ℕ} (φ : RF n), ∃ F, 𝒟 F ∧ SkolemF E φ F
  | _, .falsum => ⟨E, hE, trivial⟩
  | _, .mem _ => ⟨E, hE, trivial⟩
  | _, .jn _ _ _ => ⟨E, hE, trivial⟩
  | _, .sec _ _ _ => ⟨E, hE, trivial⟩
  | _, .val _ _ _ => ⟨E, hE, trivial⟩
  | _, .suc _ _ => ⟨E, hE, trivial⟩
  | _, .imp φ ψ => by
    obtain ⟨F, hF, h⟩ := h𝒟.exists_skolemF hE φ
    obtain ⟨G, hG, h'⟩ := h𝒟.exists_skolemF hE ψ
    refine ⟨SetModel.tpj F G, h𝒟.tpj hF hG, ?_, ?_⟩
    · rwa [tpt_tpj_zero (h𝒟.sub F hF)]
    · rwa [tpt_tpj_one (h𝒟.sub G hG)]
  | n, .all φ => by
    obtain ⟨F, hF, h⟩ := h𝒟.exists_skolemF hE φ
    let t : Fin (n + 1) → V := Fin.snoc (fun i : Fin n => lam (Rl V) fun w => app (lam (Rl V) fun x => row (num i) x) (app (lam (Rl V) fun x => evn x) w)) (lam (Rl V) fun x => odd x)
    have ht : ∀ i, IsCts (t i) := Fin.lastCases (by simpa [t] using isCts_odd) fun i => by simpa [t] using (isCts_row (num_mem_omega i)).comp isCts_evn
    have h1 : ∀ d y, d ∈ Rl V → y ∈ Rl V → (jn d y ∈ Rl V \ sep (Rl V) (fun v => φ.Real E fun i => app (t i) v) ↔ ¬ φ.Real E (Fin.snoc (fun i : Fin n => sc d (num i)) y)) := fun d y hd hy => by
      have hj := jn_mem hd hy
      rw [mem_sdiff, and_iff_right hj, mem_sep (DP.real φ (.const E) fun i => .app (.const _) (.var 0)), and_iff_right hj]
      refine not_congr (iff_of_eq (congrArg _ (funext fun i => ?_)))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [t, Fin.snoc_last]; rw [app_lam hj, odd_jn hd hy]
      · simp only [t, Fin.snoc_castSucc]; rw [app_lam hj, app_lam hj, evn_jn hd hy, app_lam hd, sc]
    obtain ⟨G, hG, hGE, h2⟩ := h𝒟.unif _ (h𝒟.compl _ (h𝒟.isRealClass.real_comp hE φ t ht))
    refine ⟨SetModel.tpj F G, h𝒟.tpj hF hG, by rwa [tpt_tpj_zero (h𝒟.sub F hF)], fun d hd ⟨y, hy, h3⟩ => ?_⟩
    obtain ⟨z, ⟨hz, h4⟩, h5⟩ := h2 d hd ⟨y, hy, (h1 d y hd hy).2 h3⟩
    rw [tpt_tpj_one (h𝒟.sub G hG)]
    exact ⟨z, hz, (h1 d z hd hz).1 (hGE _ h4), fun w hw => ⟨fun h => h5 w ⟨hw, h⟩, fun h => h ▸ h4⟩⟩

end Skolem

/-! ### The Skolem functions in one real formula -/

section Uniform

variable {T T₀ : ∀ A : ZModel.{u}, A → A}

theorem UR.mem_set {m : ℕ} (hT : UR fun A E (c : Fin 1 → A) => c 0 ∈ T A E) {f : ∀ A : ZModel.{u}, A → (Fin m → A) → A} (hf : URT f) : UR fun A E c => f A E c ∈ T A E :=
  hT.comp (θ := fun _ => f) fun _ => hf

theorem UR.mem_tpt (hT : UR fun A E (c : Fin 1 → A) => c 0 ∈ T A E) (k : ℕ) : UR fun A E (c : Fin 1 → A) => c 0 ∈ tpt (num k) (T A E) :=
  (hT.mem_set (.mk (.num k) (.var 0))).congr fun _ _ _ hc => SetModel.mem_tpt.trans (and_iff_right (hc 0))

/-- The truth of a real formula for a set that is given by a real formula. -/
theorem UR.real_set (hT : UR fun A E (c : Fin 1 → A) => c 0 ∈ T A E) {n : ℕ} (φ : RF n) : UR fun A E (c : Fin n → A) => φ.Real (T A E) c := by
  obtain ⟨θ, hθ⟩ := hT
  refine ⟨RF.subst (n := 0) θ Fin.elim0 φ, fun A E c hc => ?_⟩
  refine Iff.trans (RF.real_congr (fun y hy => ?_) φ hc) (RF.real_subst (n := 0) θ φ Fin.elim0 hc).symm
  rw [RF.mem_ext, and_iff_right hy]
  exact hθ A E (Fin.snoc (c ∘ Fin.elim0) y) fun i => by fin_cases i; exact hy

theorem UR.skolemF (h₀ : UR fun A E (c : Fin 1 → A) => c 0 ∈ T₀ A E) : ∀ {n : ℕ} (φ : RF n) {T : ∀ A : ZModel.{u}, A → A}, (UR fun A E (c : Fin 1 → A) => c 0 ∈ T A E) →
    ∀ {m : ℕ}, UR fun A E (_ : Fin m → A) => SkolemF (T₀ A E) φ (T A E)
  | _, .falsum, _, _, _ => .true
  | _, .mem _, _, _, _ => .true
  | _, .jn _ _ _, _, _, _ => .true
  | _, .sec _ _ _, _, _, _ => .true
  | _, .val _ _ _, _, _, _ => .true
  | _, .suc _ _, _, _, _ => .true
  | _, .imp φ ψ, _, hT, _ => (UR.skolemF h₀ φ (hT.mem_tpt 0)).and (UR.skolemF h₀ ψ (hT.mem_tpt 1))
  | n, .all φ, T, hT, m => by
    -- the formula `φ` at the sections of the variable `j` and the variable `k`
    have h1 : ∀ {m : ℕ} (j k : Fin m), UR fun A E (c : Fin m → A) => ¬ φ.Real (T₀ A E) (Fin.snoc (fun i : Fin n => sc (c j) (num i)) (c k)) := fun {m} j k => by
      refine .not ((UR.comp (h₀.real_set φ) (θ := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, A → (Fin m → A) → A) (fun i _ _ c => sc (c j) (num i)) fun _ _ c => c k)
        (Fin.lastCases (by simpa using URT.var k) fun i => by simpa using URT.sc (.var j) (.num i))).congr fun A E c _ => iff_of_eq (congrArg _ (funext fun i => ?_)))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    refine (UR.skolemF h₀ φ (hT.mem_tpt 0)).and (.all (P := fun A E c d => (∃ y, y ∈ Rl A ∧ ¬ φ.Real (T₀ A E) (Fin.snoc (fun i : Fin n => sc d (num i)) y)) →
      ∃ y, y ∈ Rl A ∧ ¬ φ.Real (T₀ A E) (Fin.snoc (fun i : Fin n => sc d (num i)) y) ∧ ∀ z, z ∈ Rl A → (jn d z ∈ tpt (succ ∅) (T A E) ↔ z = y)) (.imp (.ex (h1 _ _)) (.ex (.and (h1 _ _)
      (.all (.iff ((hT.mem_tpt 1).mem_set (.jn (.var _) (.var _))) (.eq (.var _) (.var _))))))))

/-- **One real formula says that `φ` holds for the first part of `E` and that the second part codes Skolem functions.** -/
theorem exists_real_skolemF (φ : RF 1) : ∃ ψ : RF 1, ∀ (A : ZModel.{u}) (E x : A), x ∈ Rl A → (ψ.Real E ![x] ↔ φ.Real (tpt ∅ E) ![x] ∧ SkolemF (tpt ∅ E) φ (tpt (succ ∅) E)) := by
  have h : UR fun (A : ZModel.{u}) E (c : Fin 1 → A) => c 0 ∈ E := ⟨.mem 0, fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨ψ, h1⟩ := ((h.mem_tpt 0).real_set φ).and (UR.skolemF (h.mem_tpt 0) φ (h.mem_tpt 1) (m := 1))
  exact ⟨ψ, fun A E x hx => (h1 A E ![x] fun i => by fin_cases i; exact hx).symm⟩

end Uniform

/-! ### Elementarity for the model `HOD` -/

section HOD

variable {W : Type u} [L.Structure W] [IsZF W]

/-- **Real formulas are absolute between `HOD` and the universe** for a set `E` and its intersection `e` with `HOD`, if there are ordinal definable Skolem functions. -/
theorem SkolemF.real_iff {E : W} {e : HM (∅ : W)} (he : ∀ y : HM (∅ : W), y ∈ Rl (HM (∅ : W)) → (y ∈ e ↔ (y : W) ∈ E)) : ∀ {n : ℕ} (φ : RF n) {F : W}, IsOD ∅ F → SkolemF E φ F →
    ∀ c : Fin n → HM (∅ : W), (∀ i, c i ∈ Rl (HM (∅ : W))) → (φ.Real e c ↔ φ.Real E fun i => HM.emb ∅ (c i))
  | _, .falsum, _, _, _, _, _ => Iff.rfl
  | _, .mem i, _, _, _, _, hc => he _ (hc i)
  | _, .jn _ _ _, _, _, _, _, _ => by simp only [RF.Real, ← (HM.emb (∅ : W)).map_evn, ← (HM.emb (∅ : W)).map_odd, (HM.emb (∅ : W)).eq_iff]
  | _, .sec _ _ _, _, _, _, _, _ => by
    simp only [RF.Real, sc, ← (HM.emb (∅ : W)).map_empty, ← (HM.emb (∅ : W)).map_app, ← (HM.emb (∅ : W)).map_row, (HM.emb (∅ : W)).eq_iff]
  | _, .val _ _ _, _, _, _, _, _ => by simp only [RF.Real, ← (HM.emb (∅ : W)).map_empty, ← (HM.emb (∅ : W)).map_app, (HM.emb (∅ : W)).eq_iff]
  | _, .suc _ _, _, _, _, _, _ => by simp only [RF.Real, ← (HM.emb (∅ : W)).map_empty, ← (HM.emb (∅ : W)).map_app, ← (HM.emb (∅ : W)).map_succ, (HM.emb (∅ : W)).eq_iff]
  | _, .imp φ ψ, _, hF, h, c, hc => by
    have ho : ∀ k : ℕ, IsOD ∅ (tpt (num k) _) := fun k => .of_UT (f := fun A (c : Fin 1 → A) => tpt (num k) (c 0)) (by prove_up) (c := ![_]) fun i => by fin_cases i; exact hF
    exact imp_congr (SkolemF.real_iff he φ (ho 0) h.1 c hc) (SkolemF.real_iff he ψ (ho 1) h.2 c hc)
  | n, .all φ, F, hF, h, c, hc => by
    let i := HM.emb (∅ : W)
    have ho : ∀ k : ℕ, IsOD ∅ (tpt (num k) F) := fun k => .of_UT (f := fun A (c : Fin 1 → A) => tpt (num k) (c 0)) (by prove_up) (c := ![F]) fun i => by fin_cases i; exact hF
    have hs : ∀ y : HM (∅ : W), (Fin.snoc (fun j => i (c j)) (i y) : Fin (n + 1) → W) = fun j => i ((Fin.snoc c y : Fin (n + 1) → HM (∅ : W)) j) := fun y => funext fun j =>
      Fin.lastCases (by simp) (fun j => by simp) j
    have ih : ∀ y : HM (∅ : W), y ∈ Rl (HM (∅ : W)) → (φ.Real e (Fin.snoc c y) ↔ φ.Real E (Fin.snoc (fun j => i (c j)) (i y))) := fun y hy => by
      rw [hs]; exact SkolemF.real_iff he φ (ho 0) h.1 _ (Fin.lastCases (by simpa using hy) fun j => by simpa using hc j)
    constructor
    · intro h1
      by_contra h2
      obtain ⟨y, hy, h3⟩ : ∃ y, y ∈ Rl W ∧ ¬ φ.Real E (Fin.snoc (fun j => i (c j)) y) := by
        by_contra hcon; push Not at hcon; exact h2 hcon
      -- the parameters as the sections of a real of `HOD`
      obtain ⟨d, hd, h4⟩ := exists_sc_num c hc
      have h5 : (fun j : Fin n => sc (i d) (num j)) = fun j => i (c j) := funext fun j => by
        rw [← h4 j, sc, sc, ← i.map_num, ← i.map_row]
      obtain ⟨y, hy, h6, h7⟩ := h.2 (i d) (i.mem_Rl_iff.2 hd) ⟨y, hy, by rwa [h5]⟩
      -- the unique value of the Skolem function is ordinal definable
      have h8 : IsOD ∅ y := by
        have h9 : y = sUnion (sep (Rl W) fun z => jn (i d) z ∈ tpt (num 1) F) := SetModel.ext fun z => by
          rw [mem_sUnion]
          exact ⟨fun hz => ⟨y, (mem_sep).2 ⟨hy, (h7 y hy).2 rfl⟩, hz⟩, fun ⟨w, hw, hz⟩ => (h7 w ((mem_sep).1 hw).1).1 ((mem_sep).1 hw).2 ▸ hz⟩
        rw [h9]
        exact .of_UT (f := fun A (c : Fin 2 → A) => sUnion (sep (Rl A) fun z => jn (c 0) z ∈ tpt (num 1) (c 1))) (by prove_up) (c := ![i d, F]) fun j => by
          fin_cases j <;> [exact HD.isOD d.2; exact hF]
      have h10 : HD ∅ y := (isOD_iff_HD hy).1 h8
      rw [h5] at h6
      exact h6 ((ih ⟨y, h10⟩ (i.mem_Rl_iff.1 hy)).1 (h1 _ (i.mem_Rl_iff.1 hy)))
    · exact fun h1 y hy => (ih y hy).2 (h1 _ (i.mem_Rl_iff.2 hy))

/-- The composition of a continuous function into the reals with a continuous function on the reals. -/
theorem IsContR.comp_isCts {V : Type u} [L.Structure V] [IsZF V] {X τ f g : V} (hf : IsContR X τ f) (hg : IsCts g) : IsContR X τ (lam X fun z => app g (app f z)) := by
  have h1 : IsFunc (lam X fun z => app g (app f z)) X (Rl V) := (isFn_lam _).isFunc fun z hz => by rw [app_lam hz]; exact hg.1.app_mem (hf.1.app_mem hz)
  refine ⟨h1, fun O hO => ?_⟩
  rw [show pre X (lam X fun z => app g (app f z)) O = pre X f (pre (Rl V) g O) from SetModel.ext fun z => by
    rw [mem_pre, mem_pre, mem_pre]
    refine and_congr_right fun hz => ?_
    rw [app_lam hz, and_iff_right (hf.1.app_mem hz)] ]
  exact hf.2 _ (hg.2 O hO)

/-- **A real formula in `HOD`.** Let the basis property hold for a good class, and let `φ` hold at a real `x` of `HOD` for a set in the class. If `γ ≤ Θ` is a limit ordinal, then `HOD` has a set of reals
that has the property of Baire through the continuous functions of its level `V_γ` and for which `φ` holds at `x` in `HOD`. -/
theorem BasisUB.exists_real_hod {𝒟 : W → Prop} (hB : BasisUB 𝒟) (h𝒟 : IsGood 𝒟) (φ : RF 1) {x γ θ : HM (∅ : W)} (hx : x ∈ Rl (HM (∅ : W))) (h : ∃ E, 𝒟 E ∧ φ.Real E ![(x : W)])
    (hγ : IsLim γ) (hω : (omega : HM (∅ : W)) ∈ γ) (hθ : IsTheta (θ : W)) (hγθ : γ ⊆ θ) : ∃ E, E ⊆ Rl (HM (∅ : W)) ∧ UBBelow γ E ∧ φ.Real E ![x] := by
  let i := HM.emb (∅ : W)
  have hx' : (x : W) ∈ Rl W := i.mem_Rl_iff.2 hx
  obtain ⟨ψ, hψ⟩ := exists_real_skolemF.{u} φ
  obtain ⟨E₀, hE₀, h1⟩ := h
  obtain ⟨F, hF, h2⟩ := h𝒟.exists_skolemF hE₀ φ
  obtain ⟨E, hE, hER, h3, h4⟩ := hB ψ x hx' x.2 ⟨SetModel.tpj E₀ F, h𝒟.tpj hE₀ hF, (hψ ⟨W⟩ _ _ hx').2 (by
    rw [tpt_tpj_zero (h𝒟.sub _ hE₀), tpt_tpj_one (h𝒟.sub _ hF)]; exact ⟨h1, h2⟩)⟩
  obtain ⟨h5, h6⟩ := (hψ ⟨W⟩ E x hx').1 h3
  -- the intersection with `HOD`
  let e : HM (∅ : W) := ⟨sep E (HD ∅), HD.sep hE⟩
  have he : ∀ y : HM (∅ : W), y ∈ e ↔ (y : W) ∈ E := fun y => SetModel.coe_mem_coe.symm.trans ((mem_sep).trans (and_iff_left y.2))
  have h7 : ∀ y : HM (∅ : W), y ∈ Rl (HM (∅ : W)) → (y ∈ tpt ∅ e ↔ (y : W) ∈ tpt ∅ E) := fun y hy => by
    have hy' : (y : W) ∈ Rl W := i.mem_Rl_iff.2 hy
    rw [mem_tpt, mem_tpt, and_iff_right hy, and_iff_right hy', he]
    exact iff_of_eq (congrArg (· ∈ E) ((i.map_mk empty_mem_omega hy).trans (by rw [i.map_empty]; rfl)))
  refine ⟨tpt ∅ e, tpt_subset, fun X τ f hX hτ hf hT hc => ?_, ?_⟩
  · have hm := isCts_mk (V := HM (∅ : W)) empty_mem_omega
    have hc' := hc.comp_isCts hm
    have h8 : Vs γ ⊆ Vs θ := Vs_mono hγ.1 (i.isOrd_iff.1 hθ.1) hγθ
    have h9 : pre X f (tpt ∅ e) = pre X (lam X fun z => app (lam (Rl _) fun y => mk ∅ y) (app f z)) e := SetModel.ext fun z => by
      rw [mem_pre, mem_pre]
      refine and_congr_right fun hz => ?_
      have hz' := hc.1.app_mem hz
      rw [app_lam hz, app_lam hz', mem_tpt, and_iff_right hz']
    rw [h9]
    exact h4 e X τ _ θ he hθ (h8 _ hX) (h8 _ hτ) (h8 _ (isTrans_mem_Vs hγ hc'.1.1 (prod_mem_Vs hγ hX (Rl_mem_Vs_of_isLim hγ hω)))) hT hc'
  · have ho : ∀ k : ℕ, IsOD ∅ (tpt (num k) E) := fun k => .of_UT (f := fun A (c : Fin 1 → A) => tpt (num k) (c 0)) (by prove_up) (c := ![E]) fun i => by fin_cases i; exact hE
    refine (h6.real_iff h7 φ (ho 1) ![x] fun i => by fin_cases i; exact hx).2 ?_
    rwa [show (fun j => HM.emb (∅ : W) ((![x] : Fin 1 → HM (∅ : W)) j)) = ![(x : W)] from funext fun j => by fin_cases j; rfl]

end HOD

end SetModel

namespace UltimateL.Woodin

open SetModel

universe u

/-! ### The two theorems about `L(A, ℝ)` -/

/-- **The reflection theorem for `L(A, ℝ)`.** Let `V` be a countable model of ZFC with arbitrarily large Woodin cardinals in which every set of reals of `L(ℝ, Γ^∞)` is universally Baire, and let `A` be
universally Baire. Then `L(A, ℝ)` has a class of Suslin sets of reals that is closed under the operations of real formulas and has uniformizations, and that contains a set for which a real formula holds at
a real if there is any such set of reals. -/
def ReflectionTheorem : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V], ManyWoodin V → Sealed V → ∀ A : V, IsUB A →
    ∃ 𝒟 : classSub (InL (opair A (Rl V))) → Prop, IsGood 𝒟 ∧ ReflectsGood 𝒟 ∧ ∀ E, 𝒟 E → IsSuslin E

/-- **The basis theorem.** In a countable model of ZF with AD and DC, a class of Suslin sets of reals that is good and reflects real formulas has the basis property. -/
def BasisTheorem : Prop :=
  ∀ (W : Type u) [L.Structure W] [Countable W] [IsZF W], AD W → DC W → ∀ 𝒟 : W → Prop, IsGood 𝒟 → ReflectsGood 𝒟 → (∀ E, 𝒟 E → IsSuslin E) → BasisUB 𝒟

section Main

variable {V : Type u} [L.Structure V] [IsZFC V] {A : V}

/-- If the sets of reals of `L(ℝ, Γ^∞)` are universally Baire, then so are those of `L(A, ℝ)` for a universally Baire set `A`. -/
theorem isUB_of_inL (hS : Sealed V) (hA : IsUB A) {B : V} (hB : B ⊆ Rl V) (h : InL (opair A (Rl V)) B) : IsUB B := (hS B).2 ⟨hA.inL h, hB⟩

/-- **Determinacy in `L(A, ℝ)`** for a universally Baire set `A`. -/
theorem ad_of_sealed (hW : ManyWoodin V) (hS : Sealed V) (hA : IsUB A) : AD (classSub (InL (opair A (Rl V)))) := fun B hB => by
  let e := InL.emb (opair A (Rl V))
  have hR : e (Rl _) = Rl V := InL.coe_Rl A
  have hB' : e B ⊆ Rl V := fun z hz => (iff_of_eq (congrArg (z ∈ ·) hR)).1 (e.subset_iff.2 hB z hz)
  obtain ⟨δ', -, hδ'⟩ := hW ∅ isOrd_empty
  obtain ⟨δ, h, hδ⟩ := hW δ' hδ'.hasStrongEmb.1.1.1.1
  exact (e.isDet_iff fun _ hx => InL.exists_real A hx).1 ((isUB_of_inL hS hA hB' B.2).isDet hδ.hasStrongEmb hδ'.hasStrongEmb h evs)

end Main

/-- **If `V = Ultimate-L`, then `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)`**, from the reflection theorem for `L(A, ℝ)` and the basis theorem. -/
theorem notSealed (hrefl : ReflectionTheorem.{u}) (hbasis : BasisTheorem.{u}) : NotSealed.{u} := by
  intro V _ _ _ hU hS
  have hW := hU.manyWoodin
  obtain ⟨σ, hσ, h1⟩ := exists_reflected.{u}
  obtain ⟨A, hA, h2⟩ := hU.reflects σ hσ ((h1 ⟨V⟩).2 (hasUncoded hW hS))
  -- the model `HOD` of `L(A, ℝ)`
  have h3 : HM (∅ : classSub (InL (opair A (Rl V)))) ⊨ σ := (StrongHomClass.realize_sentence (hodlEquiv (opair A (Rl V))) σ).2 h2
  obtain ⟨γ, hγ, hω, h4, x, hx, h5⟩ := (h1 ⟨HM (∅ : classSub (InL (opair A (Rl V))))⟩).1 h3
  -- a set of reals of `L(A, ℝ)` that codes `x`, in the good class
  have hAR : InL.set A ⊆ Rl (classSub (InL (opair A (Rl V)))) := (InL.emb (opair A (Rl V))).subset_iff.1 (by
    rw [InL.emb_apply, InL.emb_apply, InL.coe_Rl]; exact hA.1)
  have hx' := (HM.emb (∅ : classSub (InL (opair A (Rl V))))).mem_Rl_iff.2 hx
  obtain ⟨𝒟, h𝒟, h6, h7⟩ := hrefl V hW hS A hA
  have h8 := h6 codedFormula.{u} x hx' (exists_real_coded hAR (InL.forall_set A) hx' x.2.isOD)
  -- the ordinal `Θ`
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := classSub (InL (opair A (Rl V))))
  obtain ⟨θ, rfl⟩ := HM.exists_ord ∅ hθ.1
  have h9 : γ ⊆ θ := fun α hα => by
    obtain ⟨κ, hκ, hακ, D, hD⟩ := h4 α hα
    exact SetModel.coe_mem_coe.1 (InL.isModMeas_subset_theta hW hA.1 (fun B hB h => isUB_of_inL hS hA hB h) hθ (hγ.1.mem hκ) hD _ (SetModel.coe_mem_coe.2 hακ))
  obtain ⟨E, hE, h10, h11⟩ := (hbasis _ (ad_of_sealed hW hS hA) (InL.dc hA.1) 𝒟 h𝒟 h6 h7).exists_real_hod h𝒟 codedFormula.{u} hx h8 hγ hω hθ h9
  exact h5 E hE h10 h11

end UltimateL.Woodin
