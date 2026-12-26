module

public import UltimateL.Basic.Determinacy.AxiomOfDeterminacy
public import UltimateL.Basic.Determinacy.RealFormulas
public import UltimateL.Basic.UniversallyBaire.SuslinSets

/-!
# Uniformization by scales

A set `C` of reals codes a sequence of relations `a ≤_m b` (`ScLe C m a b`): the real `⟨m, a, b⟩ = mk m (jn a b)` is in `C`. `ScaleOn C E` says that these relations are prewellorders of `E` that
form a scale. Everything holds in every model of ZF.

* `ScaleOn.unif`: with dependent choice for the reals, the set `UnS C` of the reals `jn y z` in `E` for which `z` is minimal in the order of the section at `y` uniformizes `E`. The order
  compares `z'` and `z` at the first number `m` where they differ for `≤_m` or in the digit `m`.
* `exists_real_unS`: one real formula defines `UnS C` from `C` in all models of ZF.
* `IsRealClass 𝒞`: the class `𝒞` of sets of reals contains the open sets and is closed under complements, intersections, continuous preimages and quantifiers over the reals. Such a class is
  closed under real formulas (`IsRealClass.real_comp`, `IsRealClass.real_sc`, `IsRealClass.real`, `IsRealClass.ext_mem`).
* `IsGood.isRealClass`, `IsGood.real`: good classes are closed under real formulas. `IsRealClass.isGood`: with dependent choice for the reals, such a class is good if each member has a scale
  with a code in the class.

## References

* Y. N. Moschovakis, *Descriptive set theory*, Sections 4B and 4E.
* A. S. Kechris and Y. N. Moschovakis, *Notes on the theory of scales*, Cabal Seminar 76–77.
-/

@[expose] public section

namespace SetModel

universe u v

section Scale

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Scales -/

/-- The relation `a ≤_m b` with the code `C`. -/
def ScLe (C m a b : V) : Prop := mk m (jn a b) ∈ C

/-- The sequence `a` of reals converges to `x`. -/
def ConvR (a x : V) : Prop := ∀ k, k ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → app (app a i) k = app x k

@[defn] protected theorem DP.scLe {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => ScLe (f c) (g c) (h c) (k c) := by
  unfold SetModel.ScLe; prove_def

@[defn] protected theorem DP.convR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => ConvR (f c) (g c) := by unfold SetModel.ConvR; prove_def

/-- `C` codes a scale on the set `E` of reals: the relations `≤_m` are prewellorders of `E`, and if a sequence in `E` converges to `x` and its members are eventually equivalent for each `≤_m`,
then `x ∈ E`, and `x ≤_m a_i` for all large `i`. -/
structure ScaleOn (C E : V) : Prop where
  sub_code : C ⊆ Rl V
  sub : E ⊆ Rl V
  field : ∀ m a b, m ∈ (omega : V) → a ∈ Rl V → b ∈ Rl V → ScLe C m a b → a ∈ E ∧ b ∈ E
  trans : ∀ m a b c, m ∈ (omega : V) → a ∈ E → b ∈ E → c ∈ E → ScLe C m a b → ScLe C m b c → ScLe C m a c
  total : ∀ m a b, m ∈ (omega : V) → a ∈ E → b ∈ E → ScLe C m a b ∨ ScLe C m b a
  least : ∀ m X, m ∈ (omega : V) → X ⊆ E → (∃ a, a ∈ X) → ∃ a, a ∈ X ∧ ∀ b, b ∈ X → ScLe C m a b
  lim : ∀ a x, IsFunc a omega E → x ∈ Rl V → ConvR a x →
    (∀ m, m ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → N ⊆ i → N ⊆ j → ScLe C m (app a i) (app a j)) →
    x ∈ E ∧ ∀ m, m ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → ScLe C m x (app a i)

theorem scaleOn_iff {C E : V} : ScaleOn C E ↔ C ⊆ Rl V ∧ E ⊆ Rl V ∧
    (∀ m a b, m ∈ (omega : V) → a ∈ Rl V → b ∈ Rl V → ScLe C m a b → a ∈ E ∧ b ∈ E) ∧
    (∀ m a b c, m ∈ (omega : V) → a ∈ E → b ∈ E → c ∈ E → ScLe C m a b → ScLe C m b c → ScLe C m a c) ∧
    (∀ m a b, m ∈ (omega : V) → a ∈ E → b ∈ E → ScLe C m a b ∨ ScLe C m b a) ∧
    (∀ m X, m ∈ (omega : V) → X ⊆ E → (∃ a, a ∈ X) → ∃ a, a ∈ X ∧ ∀ b, b ∈ X → ScLe C m a b) ∧
    ∀ a x, IsFunc a omega E → x ∈ Rl V → ConvR a x →
      (∀ m, m ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → N ⊆ i → N ⊆ j → ScLe C m (app a i) (app a j)) →
      x ∈ E ∧ ∀ m, m ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → ScLe C m x (app a i) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

@[defn] protected theorem DP.scaleOn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => ScaleOn (f c) (g c) :=
  DP.congr (by prove_def) fun _ => scaleOn_iff

/-! ### The order of the sections -/

/-- The reals `z'` and `z` are equivalent below `m` in the section at `y`: `jn y z'` and `jn y z` are equivalent for `≤_i`, and `z' (i) = z (i)`, for all `i < m`. -/
def ScEq (C y m z' z : V) : Prop := ∀ i, i ∈ m → (ScLe C i (jn y z') (jn y z) ∧ ScLe C i (jn y z) (jn y z')) ∧ app z' i = app z i

/-- `z'` is below `z` in the section at `y`, and they differ first at `m`. -/
def ScLtAt (C y m z' z : V) : Prop := ScEq C y m z' z ∧ ScLe C m (jn y z') (jn y z) ∧ (ScLe C m (jn y z) (jn y z') → app z' m ∈ app z m)

/-- The order of the section at `y`: at the first `m` where `z'` and `z` differ, `jn y z' <_m jn y z`, or these are equivalent for `≤_m` and `z' (m) < z (m)`. -/
def ScLt (C y z' z : V) : Prop := ∃ m, m ∈ (omega : V) ∧ ScLtAt C y m z' z

/-- The set of the reals `jn y z` in the field of the scale such that `z` is minimal in the order of the section at `y`. -/
noncomputable def UnS (C : V) : V := sep (Rl V) fun v => ScLe C ∅ v v ∧ ∀ z', z' ∈ Rl V → ScLe C ∅ (jn (evn v) z') (jn (evn v) z') → ¬ ScLt C (evn v) z' (odd v)

section Def

variable {f g h k l : (Fin n → V) → V}

@[defn] protected theorem DP.scEq (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hl : DT l) : DP fun c => ScEq (f c) (g c) (h c) (k c) (l c) := by
  unfold SetModel.ScEq; prove_def

@[defn] protected theorem DP.scLtAt (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hl : DT l) : DP fun c => ScLtAt (f c) (g c) (h c) (k c) (l c) := by
  unfold SetModel.ScLtAt; prove_def

@[defn] protected theorem DP.scLt (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => ScLt (f c) (g c) (h c) (k c) := by unfold SetModel.ScLt; prove_def

@[defn] protected theorem DT.unS (hf : DT f) : DT fun c => UnS (f c) := by unfold SetModel.UnS; prove_def

end Def

theorem unS_subset {C : V} : UnS C ⊆ Rl V := fun _ h => ((mem_sep).1 h).1

theorem jn_mem_unS {C y z : V} (hy : y ∈ Rl V) (hz : z ∈ Rl V) : jn y z ∈ UnS C ↔
    ScLe C ∅ (jn y z) (jn y z) ∧ ∀ z', z' ∈ Rl V → ScLe C ∅ (jn y z') (jn y z') → ¬ ScLt C y z' z := by
  rw [UnS, mem_sep, evn_jn hy hz, odd_jn hy hz, and_iff_right (jn_mem hy hz)]

/-! ### Uniformization -/

/-- `jn y z` is in `E`, and no member of the section at `y` is below `z` with the first difference below `m`. -/
def ScMin (C E y m z : V) : Prop := jn y z ∈ E ∧ ∀ i, i ∈ m → ∀ z', z' ∈ Rl V → jn y z' ∈ E → ¬ ScLtAt C y i z' z

@[defn] protected theorem DP.scMin {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hl : DT l) :
    DP fun c => ScMin (f c) (g c) (h c) (k c) (l c) := by unfold SetModel.ScMin; prove_def

variable {C E y m k z z' z'' a : V}

theorem ScEq.symm (h : ScEq C y m z z') : ScEq C y m z' z := fun i hi => ⟨(h i hi).1.symm, (h i hi).2.symm⟩

theorem ScEq.mono (h : ScEq C y k z z') (hm : m ⊆ k) : ScEq C y m z z' := fun i hi => h i (hm i hi)

theorem ScMin.mono (h : ScMin C E y k z) (hm : m ⊆ k) : ScMin C E y m z := ⟨h.1, fun i hi => h.2 i (hm i hi)⟩

namespace ScaleOn

section

variable (h : ScaleOn C E)
include h

theorem refl (hm : m ∈ (omega : V)) (ha : a ∈ E) : ScLe C m a a := (h.total m a a hm ha ha).elim id id

/-- The set `E` is the field of each of the relations `≤_m`. -/
theorem mem_iff (hm : m ∈ (omega : V)) (ha : a ∈ Rl V) : ScLe C m a a ↔ a ∈ E := ⟨fun h1 => (h.field m a a hm ha ha h1).1, h.refl hm⟩

theorem unS_subset : UnS C ⊆ E := fun v hv => (h.mem_iff empty_mem_omega (SetModel.unS_subset v hv)).1 ((mem_sep).1 hv).2.1

theorem scEq_refl (hm : m ∈ (omega : V)) (hz : jn y z ∈ E) : ScEq C y m z z := fun i hi =>
  have hi' := mem_omega_subset hm i hi
  ⟨⟨h.refl hi' hz, h.refl hi' hz⟩, rfl⟩

theorem scEq_trans (hm : m ∈ (omega : V)) (hz : jn y z ∈ E) (hz' : jn y z' ∈ E) (hz'' : jn y z'' ∈ E) (h1 : ScEq C y m z z') (h2 : ScEq C y m z' z'') : ScEq C y m z z'' :=
  fun i hi => by
    have hi' := mem_omega_subset hm i hi
    obtain ⟨⟨a1, a2⟩, a3⟩ := h1 i hi
    obtain ⟨⟨b1, b2⟩, b3⟩ := h2 i hi
    exact ⟨⟨h.trans i _ _ _ hi' hz hz' hz'' a1 b1, h.trans i _ _ _ hi' hz'' hz' hz b2 a2⟩, a3.trans b3⟩

/-- If `z` is below `z'` with the first difference at `m`, then it is so for every real that is equivalent to `z'` beyond `m`. -/
theorem scLtAt_congr (hk : k ∈ (omega : V)) (hm : m ∈ k) (hz : jn y z ∈ E) (hz' : jn y z' ∈ E) (hz'' : jn y z'' ∈ E) (h1 : ScLtAt C y m z z') (h2 : ScEq C y k z' z'') :
    ScLtAt C y m z z'' := by
  have hm' := mem_omega_subset hk m hm
  obtain ⟨⟨b1, b2⟩, b3⟩ := h2 m hm
  refine ⟨h.scEq_trans hm' hz hz' hz'' h1.1 (h2.mono ((isOrd_of_mem_omega hk).1 m hm)), h.trans m _ _ _ hm' hz hz' hz'' h1.2.1 b1, fun h3 => ?_⟩
  rw [← b3]; exact h1.2.2 (h.trans m _ _ _ hm' hz' hz'' hz b1 h3)

/-- Two reals that are minimal below `m` are equivalent below `m`. -/
theorem scEq_of_scMin (hm : m ∈ (omega : V)) (hz : z ∈ Rl V) (hz' : z' ∈ Rl V) (h1 : ScMin C E y m z) (h2 : ScMin C E y m z') : ScEq C y m z z' := by
  suffices H : ∀ i, IsOrd i → i ∈ m → (ScLe C i (jn y z) (jn y z') ∧ ScLe C i (jn y z') (jn y z)) ∧ app z i = app z' i from
    fun i hi => H i (isOrd_of_mem_omega (mem_omega_subset hm i hi)) hi
  intro i hi
  refine IsOrd.induction (P := fun i => i ∈ m → (ScLe C i (jn y z) (jn y z') ∧ ScLe C i (jn y z') (jn y z)) ∧ app z i = app z' i) (fun i hi ih him => ?_) hi
  have hi' := mem_omega_subset hm i him
  have h3 : ScEq C y i z z' := fun j hj => ih j hj ((isOrd_of_mem_omega hm).1 i him j hj)
  have h4 : ScLe C i (jn y z) (jn y z') → ScLe C i (jn y z') (jn y z) := fun h5 => by
    by_contra h6; exact h2.2 i him z hz h1.1 ⟨h3, h5, fun h7 => (h6 h7).elim⟩
  have h5 : ScLe C i (jn y z') (jn y z) → ScLe C i (jn y z) (jn y z') := fun h5 => by
    by_contra h6; exact h1.2 i him z' hz' h2.1 ⟨h3.symm, h5, fun h7 => (h6 h7).elim⟩
  have h6 : ScLe C i (jn y z) (jn y z') ∧ ScLe C i (jn y z') (jn y z) := (h.total i _ _ hi' h1.1 h2.1).elim (fun h6 => ⟨h6, h4 h6⟩) fun h6 => ⟨h5 h6, h6⟩
  refine ⟨h6, ?_⟩
  rcases (isOrd_of_mem_omega ((mem_Rl.1 hz).app_mem hi')).trichotomy (isOrd_of_mem_omega ((mem_Rl.1 hz').app_mem hi')) with h7 | h7 | h7
  · exact (h2.2 i him z hz h1.1 ⟨h3, h6.1, fun _ => h7⟩).elim
  · exact h7
  · exact (h1.2 i him z' hz' h2.1 ⟨h3.symm, h6.2, fun _ => h7⟩).elim

/-- For each number `m` there is a real that is minimal below `m`. -/
theorem exists_scMin (hE : ∃ z, z ∈ Rl V ∧ jn y z ∈ E) (hm : m ∈ (omega : V)) : ∃ z, z ∈ Rl V ∧ ScMin C E y m z := by
  refine omega_induction (P := fun m => ∃ z, z ∈ Rl V ∧ ScMin C E y m z) (by prove_def) ?_ (fun m hm ih => ?_) hm
  · obtain ⟨z, hz, h1⟩ := hE
    exact ⟨z, hz, h1, fun i hi => (notMem_empty i hi).elim⟩
  obtain ⟨z₀, hz₀, h0⟩ := ih
  -- a least element among the reals that are equivalent to `z₀` below `m`
  obtain ⟨a, ha, h1⟩ := h.least m (sep E fun v => ∃ z, z ∈ Rl V ∧ v = jn y z ∧ ScEq C y m z z₀) hm (fun v hv => ((mem_sep).1 hv).1)
    ⟨jn y z₀, (mem_sep).2 ⟨h0.1, z₀, hz₀, rfl, h.scEq_refl hm h0.1⟩⟩
  obtain ⟨haE, z₁, hz₁, rfl, h2⟩ := (mem_sep).1 ha
  have h3 : ∀ z, z ∈ Rl V → jn y z ∈ E → ScEq C y m z z₀ → ScLe C m (jn y z₁) (jn y z) := fun z hz hzE hz0 => h1 _ ((mem_sep).2 ⟨hzE, z, hz, rfl, hz0⟩)
  -- the least digit at `m`
  have h4 : ∃ z, z ∈ Rl V ∧ jn y z ∈ E ∧ ScEq C y m z z₀ ∧ ScLe C m (jn y z) (jn y z₁) ∧ app z₁ m = app z m := ⟨z₁, hz₁, haE, h2, h.refl hm haE, rfl⟩
  obtain ⟨-, ⟨z, hz, hzE, h5, h6, h7⟩, h8⟩ := lst_spec (P := fun d => ∃ z, z ∈ Rl V ∧ jn y z ∈ E ∧ ScEq C y m z z₀ ∧ ScLe C m (jn y z) (jn y z₁) ∧ d = app z m)
    (isOrd_of_mem_omega ((mem_Rl.1 hz₁).app_mem hm)) h4
  refine ⟨z, hz, hzE, fun i hi z' hz' hzE' hlt => ?_⟩
  rcases mem_succ.1 hi with hi | rfl
  · exact h0.2 i hi z' hz' hzE' (h.scLtAt_congr hm hi hzE' hzE h0.1 hlt h5)
  · have h9 := h.scEq_trans hm hzE' hzE h0.1 hlt.1 h5
    refine h8 (app z' i) ?_ ⟨z', hz', hzE', h9, h.trans i _ _ _ hm hzE' hzE haE hlt.2.1 h6, rfl⟩
    rw [h7]; exact hlt.2.2 (h.trans i _ _ _ hm hzE haE hzE' h6 (h3 z' hz' hzE' h9))

/-- The members of `UnS C` are the reals `jn y z` such that `z` is minimal below each number. -/
theorem jn_mem_unS (hy : y ∈ Rl V) (hz : z ∈ Rl V) : jn y z ∈ UnS C ↔ ∀ m, m ∈ (omega : V) → ScMin C E y m z := by
  rw [SetModel.jn_mem_unS hy hz, h.mem_iff empty_mem_omega (jn_mem hy hz)]
  constructor
  · rintro ⟨h1, h2⟩ m hm
    exact ⟨h1, fun i hi z' hz' hzE hlt => h2 z' hz' ((h.mem_iff empty_mem_omega (jn_mem hy hz')).2 hzE) ⟨i, mem_omega_subset hm i hi, hlt⟩⟩
  · intro h1
    refine ⟨(h1 ∅ empty_mem_omega).1, fun z' hz' hzE ⟨m, hm, hlt⟩ => ?_⟩
    exact (h1 (succ m) (succ_mem_omega hm)).2 m (mem_succ.2 (.inr rfl)) z' hz' ((h.mem_iff empty_mem_omega (jn_mem hy hz')).1 hzE) hlt

end

end ScaleOn

/-- If `a i` converges to `z`, then `jn y (a i)` converges to `jn y z`. -/
theorem ConvR.jn (h : ConvR a z) (hy : y ∈ Rl V) (hz : z ∈ Rl V) (ha : IsFunc a omega (Rl V)) : ConvR (lam omega fun i => jn y (app a i)) (jn y z) := fun k hk => by
  obtain ⟨j, hj, rfl | rfl⟩ := dbl_cases hk
  · exact ⟨∅, empty_mem_omega, fun i hi _ => by rw [app_lam hi, app_jn_dbl hy (ha.app_mem hi) hj, app_jn_dbl hy hz hj]⟩
  · obtain ⟨N, hN, h1⟩ := h j hj
    exact ⟨N, hN, fun i hi hNi => by rw [app_lam hi, app_jn_succ_dbl hy (ha.app_mem hi) hj, app_jn_succ_dbl hy hz hj, h1 i hi hNi]⟩

/-- With dependent choice there is a sequence of reals such that the member `i` is minimal below `i + 1`. -/
theorem ScaleOn.exists_seq (hdc : DCon (Rl V)) (h : ScaleOn C E) (hE : ∃ z, z ∈ Rl V ∧ SetModel.jn y z ∈ E) :
    ∃ g, IsFunc g omega (Rl V) ∧ ∀ i, i ∈ (omega : V) → ScMin C E y (succ i) (app g i) := by
  obtain ⟨z₀, hz₀, h0⟩ := h.exists_scMin hE (succ_mem_omega empty_mem_omega)
  obtain ⟨f, hf, hf0, hf1⟩ := hdc.exists_seq (R := fun w w' => ScMin C E y (succ (tg w)) (odd w) → tg w' = succ (tg w) ∧ ScMin C E y (succ (tg w')) (odd w'))
    (mk_mem empty_mem_omega hz₀) fun w hw => by
      have hs := succ_mem_omega (tg_mem hw)
      obtain ⟨z, hz, h1⟩ := h.exists_scMin hE (succ_mem_omega hs)
      exact ⟨SetModel.mk (succ (tg w)) z, mk_mem hs hz, fun _ => ⟨tg_mk hs hz, by rwa [tg_mk hs hz, odd_mk hs hz]⟩⟩
  have h1 : ∀ i, i ∈ (omega : V) → tg (app f i) = i ∧ ScMin C E y (succ (tg (app f i))) (odd (app f i)) := fun i hi => by
    refine omega_induction (P := fun i => tg (app f i) = i ∧ ScMin C E y (succ (tg (app f i))) (odd (app f i))) (by prove_def) ?_ (fun i hi ih => ?_) hi
    · rw [hf0, tg_mk empty_mem_omega hz₀, odd_mk empty_mem_omega hz₀]; exact ⟨rfl, h0⟩
    · obtain ⟨h2, h3⟩ := hf1 i hi ih.2
      exact ⟨h2.trans (by rw [ih.1]), h3⟩
  refine ⟨lam omega fun i => odd (app f i), (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact odd_mem (hf.app_mem hi), fun i hi => ?_⟩
  have h2 := h1 i hi
  rw [h2.1] at h2
  rw [app_lam hi]; exact h2.2

/-- The members of a sequence as in `ScaleOn.exists_seq` are equivalent to each other on initial segments. -/
theorem ScaleOn.scEq_seq (h : ScaleOn C E) {g i : V} (hg : IsFunc g omega (Rl V)) (hgm : ∀ i, i ∈ (omega : V) → ScMin C E y (succ i) (app g i)) (hk : k ∈ (omega : V))
    (hi : i ∈ (omega : V)) (hki : k ⊆ i) : ScEq C y (succ k) (app g k) (app g i) :=
  h.scEq_of_scMin (succ_mem_omega hk) (hg.app_mem hk) (hg.app_mem hi) (hgm k hk) ((hgm i hi).mono fun j hj => mem_succ.2 ((mem_succ.1 hj).elim (fun h1 => .inl (hki j h1))
    fun h1 => h1 ▸ ((isOrd_of_mem_omega hk).subset_iff (isOrd_of_mem_omega hi)).1 hki))

/-- The limit of a sequence as in `ScaleOn.exists_seq` is in the section and is equivalent to the member `m` up to `m`. -/
theorem ScaleOn.exists_limit (h : ScaleOn C E) {g : V} (hy : y ∈ Rl V) (hg : IsFunc g omega (Rl V)) (hgm : ∀ i, i ∈ (omega : V) → ScMin C E y (succ i) (app g i)) :
    ∃ z, z ∈ Rl V ∧ SetModel.jn y z ∈ E ∧ ∀ m, m ∈ (omega : V) → ScEq C y (succ m) z (app g m) := by
  have hl : ∀ m : V, m ∈ succ m := fun m => mem_succ.2 (.inr rfl)
  have hgE : ∀ i, i ∈ (omega : V) → SetModel.jn y (app g i) ∈ E := fun i hi => (hgm i hi).1
  have hgR : ∀ i, i ∈ (omega : V) → app g i ∈ Rl V := fun i hi => hg.app_mem hi
  obtain ⟨z, hz, hgz⟩ : ∃ z, z ∈ Rl V ∧ ∀ k, k ∈ (omega : V) → app z k = app (app g k) k :=
    ⟨lam omega fun k => app (app g k) k, mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact (mem_Rl.1 (hgR k hk)).app_mem hk), fun k hk => app_lam hk⟩
  have hcv : ConvR g z := fun k hk => ⟨k, hk, fun i hi hki => by rw [hgz k hk]; exact (h.scEq_seq hg hgm hk hi hki k (hl k)).2.symm⟩
  obtain ⟨hzE, hzl⟩ := h.lim (lam omega fun i => SetModel.jn y (app g i)) (SetModel.jn y z) ((isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hgE i hi) (jn_mem hy hz)
    (hcv.jn hy hz hg) fun m hm => ⟨m, hm, fun i j hi hj hmi hmj => by
      rw [app_lam hi, app_lam hj]
      exact h.trans m _ _ _ hm (hgE i hi) (hgE m hm) (hgE j hj) (h.scEq_seq hg hgm hm hi hmi m (hl m)).1.2 (h.scEq_seq hg hgm hm hj hmj m (hl m)).1.1⟩
  have hle : ∀ m, m ∈ (omega : V) → ScLe C m (SetModel.jn y z) (SetModel.jn y (app g m)) := fun m hm => by
    obtain ⟨N, hN, h1⟩ := hzl m hm
    obtain ⟨M, hM, hNM, hmM⟩ := exists_omega_max hN hm
    have h2 := h1 M hM hNM
    rw [app_lam hM] at h2
    exact h.trans m _ _ _ hm hzE (hgE M hM) (hgE m hm) h2 (h.scEq_seq hg hgm hm hM ((isOrd_of_mem_omega hM).1 m hmM) m (hl m)).1.2
  -- one step: from below `m` to `m`
  have hs : ∀ m, m ∈ (omega : V) → ScEq C y m z (app g m) → ScEq C y (succ m) z (app g m) := fun m hm h1 i hi => by
    rcases mem_succ.1 hi with hi | rfl
    · exact h1 i hi
    refine ⟨⟨hle i hm, ?_⟩, hgz i hm⟩
    by_contra hcon
    exact (hgm i hm).2 i (hl i) z hz hzE ⟨h1, hle i hm, fun h2 => (hcon h2).elim⟩
  refine ⟨z, hz, hzE, fun m hm => ?_⟩
  refine omega_induction (P := fun m => ScEq C y (succ m) z (app g m)) (by prove_def) (hs ∅ empty_mem_omega fun i hi => (notMem_empty i hi).elim) (fun m hm ih => ?_) hm
  have hm' := succ_mem_omega hm
  exact hs _ hm' (h.scEq_trans hm' hzE (hgE m hm) (hgE _ hm') ih (h.scEq_seq hg hgm hm hm' fun j hj => mem_succ.2 (.inl hj)))

/-- **Uniformization by a scale.** If `C` codes a scale on `E`, then `UnS C` is a subset of `E` that uniformizes it. -/
theorem ScaleOn.unif (hdc : DCon (Rl V)) (h : ScaleOn C E) :
    UnS C ⊆ E ∧ ∀ y, y ∈ Rl V → (∃ z, z ∈ Rl V ∧ SetModel.jn y z ∈ E) → ∃! z, z ∈ Rl V ∧ SetModel.jn y z ∈ UnS C := by
  refine ⟨h.unS_subset, fun y hy hE => ?_⟩
  obtain ⟨g, hg, hgm⟩ := h.exists_seq hdc hE
  obtain ⟨z, hz, hzE, hq⟩ := h.exists_limit hy hg hgm
  have hl : ∀ m : V, m ∈ succ m := fun m => mem_succ.2 (.inr rfl)
  refine ⟨z, ⟨hz, (h.jn_mem_unS hy hz).2 fun m hm => ⟨hzE, fun i hi z' hz' hzE' hlt => ?_⟩⟩, fun z' ⟨hz', h1⟩ => ?_⟩
  · have hi' := mem_omega_subset hm i hi
    exact (hgm i hi').2 i (hl i) z' hz' hzE' (h.scLtAt_congr (succ_mem_omega hi') (hl i) hzE' hzE (hgm i hi').1 hlt (hq i hi'))
  · refine Rl_ext hz' hz fun k hk => ?_
    have h3 := h.scEq_of_scMin (succ_mem_omega hk) hz' (hg.app_mem hk) ((h.jn_mem_unS hy hz').1 h1 _ (succ_mem_omega hk)) (hgm k hk) k (hl k)
    rw [h3.2, (hq k hk k (hl k)).2]

end Scale

/-! ### Neighborhoods in the space of reals -/

section Open

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {P Q : V → Prop} {f g h v k : V}

/-- `P` holds for all reals that agree with `v` up to some number. -/
def Nbd (v : V) (P : V → Prop) : Prop := ∃ n, n ∈ (omega : V) ∧ ∀ w, w ∈ Rl V → rst w n = rst v n → P w

theorem Nbd.mono (h : Nbd v P) (h' : ∀ w, w ∈ Rl V → P w → Q w) : Nbd v Q := let ⟨n, hn, h⟩ := h; ⟨n, hn, fun w hw hwv => h' w hw (h w hw hwv)⟩

theorem Nbd.and (h : Nbd v P) (h' : Nbd v Q) : Nbd v fun w => P w ∧ Q w := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨m, hm, h'⟩ := h'
  obtain ⟨N, hN, h1, h2⟩ := exists_omega_max hn hm
  exact ⟨N, hN, fun w hw hwv => ⟨h w hw (rst_eq_of_subset h1 hwv), h' w hw (rst_eq_of_subset ((isOrd_of_mem_omega hN).1 m h2) hwv)⟩⟩

theorem IsCts.nbd (hf : IsCts f) (hv : v ∈ Rl V) (hk : k ∈ (omega : V)) : Nbd v fun w => app (app f w) k = app (app f v) k := hf.exists_digits hv hk

theorem isOpenR_sep (h : ∀ v, v ∈ Rl V → P v → Nbd v P) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : IsOpenR (sep (Rl V) P) :=
  ⟨fun v hv => ((mem_sep hP).1 hv).1, fun v hv => by
    obtain ⟨n, hn, h1⟩ := h v ((mem_sep hP).1 hv).1 ((mem_sep hP).1 hv).2
    exact ⟨n, hn, fun w hw hwv => (mem_sep hP).2 ⟨hw, h1 w hw hwv⟩⟩⟩

/-- The set of the reals at which two continuous functions differ is open. -/
theorem isOpenR_ne (hf : IsCts f) (hg : IsCts g) : IsOpenR (sep (Rl V) fun v => app f v ≠ app g v) := isOpenR_sep fun v hv h => by
  obtain ⟨k, hk, h1⟩ : ∃ k, k ∈ (omega : V) ∧ app (app f v) k ≠ app (app g v) k := by
    by_contra hcon
    exact h (Rl_ext (hf.1.app_mem hv) (hg.1.app_mem hv) fun k hk => by_contra fun h1 => hcon ⟨k, hk, h1⟩)
  exact ((hf.nbd hv hk).and (hg.nbd hv hk)).mono fun w _ h2 h3 => h1 (by rw [← h2.1, h3, h2.2])

/-- The section of a continuous function whose number is given by a continuous function is continuous. -/
theorem isCts_sc (hf : IsCts f) (hg : IsCts g) : IsCts (lam (Rl V) fun v => sc (app f v) (app (app g v) ∅)) :=
  isCts_of_digits (fun v hv => sc_mem (hf.1.app_mem hv) (tg_mem (hg.1.app_mem hv))) fun v hv k hk => by
    have h1 : app (app g v) ∅ ∈ (omega : V) := tg_mem (hg.1.app_mem hv)
    refine ((hg.nbd hv empty_mem_omega).and (((isCts_row h1).comp hf).nbd hv hk)).mono fun w hw h2 => ?_
    rw [h2.1]
    have h3 := h2.2
    rwa [app_lam hw, app_lam hv, app_lam (hf.1.app_mem hw), app_lam (hf.1.app_mem hv)] at h3

/-- The empty set is open. -/
theorem isOpenR_empty : IsOpenR (∅ : V) := ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩

/-! ### Classes of sets of reals that are closed under real formulas -/

/-- A class of sets of reals that contains the open sets and is closed under complements, intersections, continuous preimages and existential quantifiers over the reals. -/
structure IsRealClass (𝒞 : V → Prop) : Prop where
  opn : ∀ O, IsOpenR O → 𝒞 O
  compl : ∀ E, 𝒞 E → 𝒞 (Rl V \ E)
  inter : ∀ E F, 𝒞 E → 𝒞 F → 𝒞 (E ∩ F)
  pre : ∀ E f, 𝒞 E → IsCts f → 𝒞 (pre (Rl V) f E)
  ex : ∀ E, 𝒞 E → 𝒞 (sep (Rl V) fun y => ∃ z, z ∈ Rl V ∧ jn y z ∈ E)

namespace IsRealClass

variable {𝒞 : V → Prop} {C E : V} (h𝒞 : IsRealClass 𝒞)
include h𝒞

theorem not (h : 𝒞 (sep (Rl V) P)) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : 𝒞 (sep (Rl V) fun v => ¬ P v) := by
  rw [show sep (Rl V) (fun v => ¬ P v) = Rl V \ sep (Rl V) P from SetModel.ext fun v => by
    rw [mem_sep hP.not, mem_sdiff, mem_sep hP]; tauto]
  exact h𝒞.compl _ h

theorem and (h : 𝒞 (sep (Rl V) P)) (h' : 𝒞 (sep (Rl V) Q)) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) :
    𝒞 (sep (Rl V) fun v => P v ∧ Q v) := by
  rw [show sep (Rl V) (fun v => P v ∧ Q v) = sep (Rl V) P ∩ sep (Rl V) Q from SetModel.ext fun v => by
    rw [mem_sep (hP.and hQ), mem_inter, mem_sep hP, mem_sep hQ]; tauto]
  exact h𝒞.inter _ _ h h'

/-- The set of the reals at which two continuous functions agree is in the class. -/
theorem eq (hf : IsCts f) (hg : IsCts g) : 𝒞 (sep (Rl V) fun v => app f v = app g v) := by
  have h := h𝒞.not (h𝒞.opn _ (isOpenR_ne hf hg))
  simpa only [ne_eq, not_not] using h

/-- **Closure under real formulas.** The set of the reals `v` such that a real formula holds at the values of continuous functions at `v`, for a predicate in the class, is in the class. -/
theorem real_comp (hC : 𝒞 C) : ∀ {n : ℕ} (φ : RF n) (t : Fin n → V), (∀ i, IsCts (t i)) → 𝒞 (sep (Rl V) fun v => φ.Real C fun i => app (t i) v)
  | _, .falsum, t, _ => by
    refine (congrArg 𝒞 (SetModel.ext fun v => ?_)).mp (h𝒞.opn _ isOpenR_empty)
    rw [mem_sep (DP.real .falsum (.const C) fun i => .app (.const (t i)) (.var 0))]
    exact ⟨fun h => (notMem_empty _ h).elim, fun h => h.2.elim⟩
  | _, .mem i, t, ht => h𝒞.pre C (t i) hC (ht i)
  | _, .jn i j k, t, ht => by
    have h1 := h𝒞.and (h𝒞.eq (isCts_evn.comp (ht i)) (ht j)) (h𝒞.eq (isCts_odd.comp (ht i)) (ht k))
    refine (congrArg 𝒞 (SetModel.ext fun v => ?_)).mp h1
    rw [mem_sep, mem_sep (DP.real (.jn i j k) (.const C) fun i => .app (.const (t i)) (.var 0))]
    refine and_congr_right fun hv => ?_
    rw [app_lam hv, app_lam hv, app_lam ((ht i).1.app_mem hv), app_lam ((ht i).1.app_mem hv)]; rfl
  | _, .sec i j k, t, ht => by
    refine (congrArg 𝒞 (SetModel.ext fun v => ?_)).mp (h𝒞.eq (ht i) (isCts_sc (ht j) (ht k)))
    rw [mem_sep, mem_sep (DP.real (.sec i j k) (.const C) fun i => .app (.const (t i)) (.var 0))]
    refine and_congr_right fun hv => ?_
    rw [app_lam hv]; rfl
  | _, .val i j k, t, ht => h𝒞.opn _ (isOpenR_sep (fun v hv h => by
      have h1 : app (app (t j) v) ∅ ∈ (omega : V) := tg_mem ((ht j).1.app_mem hv)
      refine (((ht i).nbd hv h1).and (((ht j).nbd hv empty_mem_omega).and ((ht k).nbd hv empty_mem_omega))).mono fun w hw h2 => ?_
      exact (congrArg (app (app (t i) w)) h2.2.1).trans (h2.1.trans (Eq.trans h h2.2.2.symm)))
      (DP.real (.val i j k) (.const C) fun i => .app (.const (t i)) (.var 0)))
  | _, .suc i j, t, ht => h𝒞.opn _ (isOpenR_sep (fun v hv h => (((ht i).nbd hv empty_mem_omega).and ((ht j).nbd hv empty_mem_omega)).mono fun w hw h2 =>
      h2.2.trans (Eq.trans h (congrArg succ h2.1.symm))) (DP.real (.suc i j) (.const C) fun i => .app (.const (t i)) (.var 0)))
  | _, .imp φ ψ, t, ht => by
    have hd := fun φ : RF _ => DP.real φ (m := 1) (.const C) (t := fun i c => app (t i) (c 0)) fun i => .app (.const (t i)) (.var 0)
    have h1 := h𝒞.not (h𝒞.and (real_comp hC φ t ht) (h𝒞.not (real_comp hC ψ t ht) (hd ψ)) (hd φ) (hd ψ).not) ((hd φ).and (hd ψ).not)
    refine (congrArg 𝒞 (SetModel.ext fun v => ?_)).mp h1
    rw [mem_sep ((hd φ).and (hd ψ).not).not, mem_sep (hd (.imp φ ψ))]
    refine and_congr_right fun _ => ?_
    simp only [not_and, not_not]; rfl
  | n, .all φ, t, ht => by
    have hd := fun {n : ℕ} (φ : RF n) (t : Fin n → V) => DP.real φ (m := 1) (.const C) (t := fun i c => app (t i) (c 0)) fun i => .app (.const (t i)) (.var 0)
    -- the functions of `jn v y` with the values `t i v` and `y`
    let t' : Fin (n + 1) → V := Fin.snoc (fun i => lam (Rl V) fun w => app (t i) (app (lam (Rl V) fun x => evn x) w)) (lam (Rl V) fun x => odd x)
    have ht' : ∀ i, IsCts (t' i) := Fin.lastCases (by simpa [t'] using isCts_odd) fun i => by simpa [t'] using (ht i).comp isCts_evn
    have hq : ∀ v y, v ∈ Rl V → y ∈ Rl V → (fun i => app (t' i) (jn v y)) = Fin.snoc (fun i => app (t i) v) y := fun v y hv hy => funext fun i => by
      have hj := jn_mem hv hy
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [t', Fin.snoc_last]; rw [app_lam hj, odd_jn hv hy]
      · simp only [t', Fin.snoc_castSucc]; rw [app_lam hj, app_lam hj, evn_jn hv hy]
    have h1 := h𝒞.not (h𝒞.ex _ (h𝒞.not (real_comp hC φ t' ht') (hd φ t')))
    refine (congrArg 𝒞 (SetModel.ext fun v => ?_)).mp h1
    rw [mem_sep, mem_sep (hd (.all φ) t)]
    refine and_congr_right fun hv => ?_
    have h2 : ∀ y, y ∈ Rl V → (jn v y ∈ sep (Rl V) (fun w => ¬ φ.Real C fun i => app (t' i) w) ↔ ¬ φ.Real C (Fin.snoc (fun i => app (t i) v) y)) := fun y hy => by
      rw [mem_sep (hd φ t').not, and_iff_right (jn_mem hv hy), hq v y hv hy]
    constructor
    · intro h3 y hy
      by_contra h4; exact h3 ⟨y, hy, (h2 y hy).2 h4⟩
    · rintro h3 ⟨y, hy, h4⟩; exact (h2 y hy).1 h4 (h3 y hy)

/-- The set of the reals `v` such that a real formula holds at the sections of `v` is in the class. -/
theorem real_sc (hC : 𝒞 C) {n : ℕ} (φ : RF n) : 𝒞 (sep (Rl V) fun v => φ.Real C fun i => sc v (num i)) := by
  refine (congrArg 𝒞 (SetModel.ext fun v => ?_)).mp (h𝒞.real_comp hC φ (fun i => lam (Rl V) fun x => row (num i) x) fun i => isCts_row (num_mem_omega i))
  rw [mem_sep (DP.real φ (.const C) fun i => .app (.const _) (.var 0)), mem_sep (DP.real φ (.const C) fun i => .sc (.var 0) (.const _))]
  refine and_congr_right fun hv => iff_of_eq (congrArg _ (funext fun i => ?_))
  rw [app_lam hv, sc]

/-- The set that a real formula with one variable defines is in the class. -/
theorem real (hC : 𝒞 C) (φ : RF 1) : 𝒞 (sep (Rl V) fun y => φ.Real C ![y]) := by
  refine (congrArg 𝒞 (SetModel.ext fun v => ?_)).mp (h𝒞.real_comp hC φ (fun _ => lam (Rl V) fun x => x) fun _ => isCts_id)
  rw [mem_sep (DP.real φ (.const C) fun i => .app (.const _) (.var 0)), mem_sep]
  refine and_congr_right fun hv => iff_of_eq (congrArg _ (funext fun i => ?_))
  fin_cases i; exact app_lam hv

/-- The set that a real formula with real parameters defines is in the class. -/
theorem ext_mem (hC : 𝒞 C) {n : ℕ} (φ : RF (n + 1)) {c : Fin n → V} (hc : ∀ i, c i ∈ Rl V) : 𝒞 (φ.ext C c) := by
  refine (congrArg 𝒞 (SetModel.ext fun v => ?_)).mp (h𝒞.real_comp hC φ (Fin.snoc (fun i => lam (Rl V) fun _ => c i) (lam (Rl V) fun x => x))
    (Fin.lastCases (by simpa using isCts_id) fun i => by simpa using isCts_const (hc i)))
  rw [mem_sep (DP.real φ (.const C) fun i => .app (.const _) (.var 0)), RF.mem_ext]
  refine and_congr_right fun hv => iff_of_eq (congrArg _ (funext fun i => ?_))
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]; rw [app_lam hv]
  · simp only [Fin.snoc_castSucc]; rw [app_lam (F := fun _ => c i) hv]

end IsRealClass

end Open

/-! ### The minimal set of a scale is given by a real formula -/

section Uniform

variable {n : ℕ}

section UP

variable {f g h k l : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.scLe (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) : UP fun A c => ScLe (f A c) (g A c) (h A c) (k A c) := by unfold SetModel.ScLe; prove_up

@[defnu] protected theorem UP.convR (hf : UT f) (hg : UT g) : UP fun A c => ConvR (f A c) (g A c) := by unfold SetModel.ConvR; prove_up

@[defnu] protected theorem UP.scaleOn (hf : UT f) (hg : UT g) : UP fun A c => ScaleOn (f A c) (g A c) :=
  UP.congr (by prove_up) fun _ _ => scaleOn_iff

@[defnu] protected theorem UP.scEq (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) (hl : UT l) : UP fun A c => ScEq (f A c) (g A c) (h A c) (k A c) (l A c) := by
  unfold SetModel.ScEq; prove_up

@[defnu] protected theorem UP.scLtAt (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) (hl : UT l) : UP fun A c => ScLtAt (f A c) (g A c) (h A c) (k A c) (l A c) := by
  unfold SetModel.ScLtAt; prove_up

@[defnu] protected theorem UP.scLt (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) : UP fun A c => ScLt (f A c) (g A c) (h A c) (k A c) := by unfold SetModel.ScLt; prove_up

@[defnu] protected theorem UT.unS (hf : UT f) : UT fun A c => UnS (f A c) := by unfold SetModel.UnS; prove_up

end UP

theorem UR.scLe {f g h : ∀ A : ZModel.{u}, A → (Fin n → A) → A} (hf : URN f) (hg : URT g) (hh : URT h) : UR fun A E c => ScLe E (f A E c) (g A E c) (h A E c) :=
  UR.mem (.mk hf (.jn hg hh))

macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.scLe ?_ ?_ ?_)

/-- **One real formula defines the minimal set of a scale from its code in all models of ZF.** -/
theorem exists_real_unS : ∃ θ : RF 1, ∀ (A : ZModel.{u}) (C : A), UnS C = sep (Rl A) fun v => θ.Real C ![v] := by
  have h : UR fun A E (c : Fin 1 → A) => ScLe E ∅ (c 0) (c 0) ∧ ∀ z', z' ∈ Rl A → ScLe E ∅ (jn (evn (c 0)) z') (jn (evn (c 0)) z') →
      ¬ ∃ m, m ∈ (omega : A) ∧ (∀ i, i ∈ (omega : A) → i ∈ m → (ScLe E i (jn (evn (c 0)) z') (jn (evn (c 0)) (odd (c 0))) ∧ ScLe E i (jn (evn (c 0)) (odd (c 0))) (jn (evn (c 0)) z')) ∧
        app z' i = app (odd (c 0)) i) ∧ ScLe E m (jn (evn (c 0)) z') (jn (evn (c 0)) (odd (c 0))) ∧
        (ScLe E m (jn (evn (c 0)) (odd (c 0))) (jn (evn (c 0)) z') → app z' m ∈ app (odd (c 0)) m) := by prove_ur
  obtain ⟨θ, h⟩ := h
  refine ⟨θ, fun A C => SetModel.ext fun v => ?_⟩
  rw [UnS, mem_sep, mem_sep]
  refine and_congr_right fun hv => (Iff.trans ?_ (h A C ![v] fun i => by fin_cases i; exact hv))
  refine and_congr_right fun _ => forall_congr' fun z' => imp_congr_right fun _ => imp_congr_right fun _ => not_congr (exists_congr fun m => and_congr_right fun hm => and_congr_left fun _ => ?_)
  exact ⟨fun h i _ hi => h i hi, fun h i hi => h i (mem_omega_subset hm i hi) hi⟩

end Uniform

/-! ### Good classes -/

section Good

variable {W : Type u} [L.Structure W] [IsZF W] {𝒞 : W → Prop} {C E O : W}

/-- An open set has a code: a real that is nonzero at the numbers of the initial segments all of whose extensions are in the set. -/
theorem IsOpenR.exists_code (hO : IsOpenR O) : ∃ r, r ∈ Rl W ∧ ∀ y, y ∈ Rl W → (y ∈ O ↔ ∃ m, m ∈ (omega : W) ∧ app r (encn y m) ≠ ∅) := by
  obtain ⟨r, hr, h⟩ := exists_fn_of_unique
    (R := fun k j => ((∃ y, y ∈ O ∧ ∃ m, m ∈ (omega : W) ∧ encn y m = k ∧ ∀ w, w ∈ Rl W → rst w m = rst y m → w ∈ O) ∧ j = succ ∅) ∨
      (¬ (∃ y, y ∈ O ∧ ∃ m, m ∈ (omega : W) ∧ encn y m = k ∧ ∀ w, w ∈ Rl W → rst w m = rst y m → w ∈ O) ∧ j = ∅)) (omega : W)
    (fun k _ => (em _).elim (fun h => ⟨succ ∅, .inl ⟨h, rfl⟩⟩) fun h => ⟨∅, .inr ⟨h, rfl⟩⟩)
    (by rintro k _ j j' (⟨h, rfl⟩ | ⟨h, rfl⟩) (⟨h', rfl⟩ | ⟨h', rfl⟩) <;> first | rfl | exact (h h').elim | exact (h' h).elim)
  refine ⟨r, mem_Rl.2 (hr.isFunc fun k hk => ?_), fun y hy => ⟨fun hyO => ?_, fun ⟨m, hm, h1⟩ => ?_⟩⟩
  · rcases h k hk with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
    exacts [succ_mem_omega empty_mem_omega, empty_mem_omega]
  · obtain ⟨m, hm, h1⟩ := hO.2 y hyO
    refine ⟨m, hm, ?_⟩
    rcases h _ (encn_mem hy hm) with ⟨-, h2⟩ | ⟨h2, -⟩
    · rw [h2]; exact succ_ne_empty _
    · exact (h2 ⟨y, hyO, m, hm, rfl, h1⟩).elim
  · rcases h _ (encn_mem hy hm) with ⟨⟨y', hy', m', hm', h2, h3⟩, -⟩ | ⟨-, h2⟩
    · obtain ⟨rfl, h4⟩ := encn_inj (hO.1 _ hy') hy hm' hm h2
      exact h3 y hy h4.symm
    · exact (h1 h2).elim

/-- A good class contains the open sets. -/
theorem IsGood.isRealClass (h : IsGood 𝒞) : IsRealClass 𝒞 where
  opn O hO := by
    obtain ⟨r, hr, h1⟩ := hO.exists_code
    have h2 := h.of_UR (P := fun A w => ∃ m, m ∈ (omega : A) ∧ app (evn w) (encn (odd w) m) ≠ ∅) (by simp only [ne_eq]; prove_ur)
    refine (congrArg 𝒞 (SetModel.ext fun v => ?_)).mp (h.pre _ _ h2 (isCts_jn_right hr))
    rw [mem_pre, mem_sep]
    constructor
    · rintro ⟨hv, -, h3⟩
      rw [app_lam hv, evn_jn hr hv, odd_jn hr hv] at h3
      exact (h1 v hv).2 h3
    · intro hv
      have hv' := hO.1 v hv
      refine ⟨hv', ?_⟩
      rw [app_lam hv', evn_jn hr hv', odd_jn hr hv']
      exact ⟨jn_mem hr hv', (h1 v hv').1 hv⟩
  compl := h.compl
  inter := h.inter
  pre := h.pre
  ex := h.ex

/-- A good class is closed under real formulas. -/
theorem IsGood.real (h : IsGood 𝒞) (hE : 𝒞 E) (φ : RF 1) : 𝒞 (sep (Rl W) fun y => φ.Real E ![y]) := h.isRealClass.real hE φ

namespace IsRealClass

variable (h𝒞 : IsRealClass 𝒞)
include h𝒞

/-- The minimal set of a scale is in the class if the code of the scale is. -/
theorem unS (hC : 𝒞 C) : 𝒞 (UnS C) := by
  obtain ⟨θ, h⟩ := exists_real_unS.{u}
  rw [h ⟨W⟩ C]; exact h𝒞.real hC θ

/-- A set with a scale whose code is in the class has a uniformization in the class. -/
theorem exists_unif (hdc : DCon (Rl W)) (hC : 𝒞 C) (h : ScaleOn C E) :
    ∃ F, 𝒞 F ∧ F ⊆ E ∧ ∀ y, y ∈ Rl W → (∃ z, z ∈ Rl W ∧ jn y z ∈ E) → ∃! z, z ∈ Rl W ∧ jn y z ∈ F :=
  ⟨UnS C, h𝒞.unS hC, h.unif hdc⟩

/-- **A class with scales is good.** If the class contains the open sets, is closed under the operations of real formulas, and every member has a scale with a code in the class, then it is good. -/
theorem isGood (hdc : DCon (Rl W)) (hsub : ∀ E, 𝒞 E → E ⊆ Rl W) (hs : ∀ E, 𝒞 E → ∃ C, 𝒞 C ∧ ScaleOn C E) : IsGood 𝒞 where
  sub := hsub
  arith φ _ := h𝒞.real (h𝒞.opn _ isOpenR_empty) φ
  compl := h𝒞.compl
  inter := h𝒞.inter
  pre := h𝒞.pre
  ex := h𝒞.ex
  unif E hE := let ⟨_, hC, h⟩ := hs E hE; h𝒞.exists_unif hdc hC h

end IsRealClass

/-- The Suslin and co-Suslin sets form a class that is closed under real formulas if the quantifiers over the reals preserve it. -/
theorem isRealClass_SCS (h : ∀ E : W, SCS E → SCS (sep (Rl W) fun y => ∃ z, z ∈ Rl W ∧ jn y z ∈ E)) : IsRealClass (SCS (V := W)) where
  opn _ hO := hO.scs
  compl _ hE := hE.compl
  inter _ _ hE hF := hE.inter hF
  pre _ _ hE hf := hE.pre hf
  ex := h

end Good

/-- An end embedding between models of ZF that is onto the reals preserves the minimal set of a scale. -/
theorem EndEmb.map_unS {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) (he : ∀ y, y ∈ Rl U → ∃ x, y = e x) (C : W) :
    e (UnS C) = UnS (e C) := by
  obtain ⟨θ, h⟩ := exists_real_unS.{u}
  have h1 : ∀ x : W, e x ∈ e (UnS C) ↔ e x ∈ UnS (e C) := fun x => by
    rw [e.mem_iff, h ⟨W⟩ C, h ⟨U⟩ (e C), mem_sep, mem_sep, e.mem_Rl_iff, ← RF.real_endEmb e he θ ![x]]
    refine and_congr_right fun _ => iff_of_eq (congrArg _ (funext fun i => ?_))
    fin_cases i; rfl
  refine SetModel.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨x, rfl⟩ := e.exists_eq' _ _ hv
    exact (h1 x).1 hv
  · obtain ⟨x, rfl⟩ := he v (unS_subset v hv)
    exact (h1 x).2 hv

end SetModel
