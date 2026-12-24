module

public import UltimateL.Basic.StationaryTower.SmallTowers
public import UltimateL.Basic.StationaryTower.WoodinCapturing

/-!
# Submodels that capture the predense sets of a chain of countable towers

Let `δ_0 < δ_1 < …` be Woodin cardinals. For every condition `b` of the countable tower `ℚ_{<δ_0}` there is a countable elementary submodel `X` of a rank-initial segment
of the universe such that `X ∩ ⋃ b ∈ b` and `X` captures, for every `n`, all the predense sets of `ℚ_{<δ_n}` that it contains (`exists_captureChain`).

* `ChainAlg.exists_capture_one`: one predense set `A ∈ X` of `ℚ_{<δ_n}` is captured by a larger submodel with the same trace on `V_γ`, for a given `γ ∈ X ∩ δ_n`.
* `ChainAlg.exists_capture_tower`: all the predense sets of one tower are captured, again without changing the trace on `V_γ`. The submodel is the union of a
  sequence in which every predense set of every member is captured at some later step (`exists_dc_tasks`).
* `exists_captureChain`: the towers are treated one after the other. The step for `δ_{n+1}` does not change the trace on `V_{δ_n + 1}`.

This is Sublemma 6.7 of J. R. Steel, *The derived model theorem*, for an increasing sequence of Woodin cardinals of type `ω`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

/-! ### Dependent choice with tasks -/

section Tasks

variable [IsZFC V]

/-- An enumeration of `ω × ω` in which the first component of the entry with the index `k` is at most `k`. -/
theorem exists_enum_pairs_le : ∃ g : V, IsFunc g omega (prod omega omega) ∧ (∀ k, k ∈ (omega : V) → pfst (app g k) ⊆ k) ∧
    ∀ j m, j ∈ (omega : V) → m ∈ (omega : V) → ∃ k, k ∈ (omega : V) ∧ app g k = opair j m := by
  classical
  obtain ⟨f, hf, hf'⟩ := exists_enum_pairs (V := V)
  have h2 : ∀ k, k ∈ (omega : V) → psnd (app f k) ∈ (omega : V) := fun k hk => by
    obtain ⟨a, b, -, hb, h⟩ := mem_prod.1 (hf.app_mem hk)
    rwa [h, psnd_opair]
  let G : V → V := fun k => if pfst (app f (psnd (app f k))) ⊆ k then app f (psnd (app f k)) else opair ∅ ∅
  have hG : DT fun c : Fin 1 → V => G (c 0) := by prove_def
  refine ⟨lam omega G, (isFn_lam _ hG).isFunc fun k hk => ?_, fun k hk => ?_, fun j m hj hm => ?_⟩
  · rw [app_lam hk hG]
    by_cases h : pfst (app f (psnd (app f k))) ⊆ k
    · simp only [G, h, ite_true]; exact hf.app_mem (h2 k hk)
    · simp only [G, h, ite_false]; exact opair_mem_prod.2 ⟨empty_mem_omega, empty_mem_omega⟩
  · rw [app_lam hk hG]
    by_cases h : pfst (app f (psnd (app f k))) ⊆ k
    · simp only [G, h, ite_true]
    · simp only [G, h, ite_false, pfst_opair]; exact fun z hz => (notMem_empty z hz).elim
  · obtain ⟨b, hb, hb'⟩ := hf' _ (opair_mem_prod.2 ⟨hj, hm⟩)
    obtain ⟨k, hk, h3, h4⟩ : ∃ k, k ∈ (omega : V) ∧ psnd (app f k) = b ∧ j ⊆ k := by
      by_contra hcon
      push Not at hcon
      refine isReg_omega.isCard.2 j hj (leC_of_surj_ord (isOrd_of_mem_omega hj) (F := fun k => pfst (app f k)) fun a ha => ?_)
      obtain ⟨k, hk, h⟩ := hf' _ (opair_mem_prod.2 ⟨ha, hb⟩)
      refine ⟨k, ((isOrd_of_mem_omega hk).mem_or_subset (isOrd_of_mem_omega hj)).resolve_right
        (hcon k hk (by rw [h, psnd_opair])), by rw [h, pfst_opair]⟩
    refine ⟨k, hk, ?_⟩
    rw [app_lam hk hG]
    have h5 : pfst (app f (psnd (app f k))) ⊆ k := by rwa [h3, hb', pfst_opair]
    simp only [G, h5, ite_true]
    rw [h3, hb']

/-- **Dependent choice with tasks.** Every state `x ∈ S` has a countable nonempty set `Z x` of tasks. Each of them can be carried out in one step, to a state with at least
the same tasks. Then there is a sequence of states in which every task of every state is carried out at a later step. -/
theorem exists_dc_tasks {S s₀ : V} {Z : V → V} {R : V → V → V → Prop} (hZ : DT fun c : Fin 1 → V => Z (c 0))
    (hR : DP fun c : Fin 3 → V => R (c 0) (c 1) (c 2)) (h0 : s₀ ∈ S) (hZω : ∀ x, x ∈ S → Z x ≼ᶜ omega) (hZ0 : ∀ x, x ∈ S → ∃ t, t ∈ Z x)
    (h : ∀ t x, x ∈ S → t ∈ Z x → ∃ y, y ∈ S ∧ Z x ⊆ Z y ∧ R t x y) :
    ∃ f, IsFunc f omega S ∧ app f ∅ = s₀ ∧ (∀ n, n ∈ (omega : V) → ∃ t, R t (app f n) (app f (succ n))) ∧
      ∀ j t, j ∈ (omega : V) → t ∈ Z (app f j) → ∃ i, i ∈ (omega : V) ∧ j ⊆ i ∧ R t (app f i) (app f (succ i)) := by
  classical
  have hZ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => Z (f c) := fun hf => hZ.subst (t := fun _ => _) fun _ => hf
  have hR' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => R (f c) (g c) (h c) :=
    fun hf hg hh => (hR.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  obtain ⟨g, hg, hg1, hg2⟩ := exists_enum_pairs_le (V := V)
  -- enumerations of the tasks
  obtain ⟨E, -, hE⟩ := exists_fn (R := fun x e => (∀ m, m ∈ (omega : V) → app e m ∈ Z x) ∧ ∀ t, t ∈ Z x → ∃ m, m ∈ (omega : V) ∧ app e m = t) S fun x hx => by
    obtain ⟨t₀, ht₀⟩ := hZ0 x hx
    obtain ⟨e, -, h1, h2⟩ := exists_enum_omega t₀ (hZω x hx)
    exact ⟨e, fun m hm => (h1 m hm).elim id fun h => h ▸ ht₀, h2⟩
  -- the choice of the steps
  obtain ⟨C, -, hC⟩ := exists_fn (R := fun z y => y ∈ S ∧ Z (psnd z) ⊆ Z y ∧ R (pfst z) (psnd z) y)
    (sep (prod (bigU S Z) S) fun z => pfst z ∈ Z (psnd z)) fun z hz => by
      obtain ⟨h1, h2⟩ := (mem_sep).1 hz
      obtain ⟨t, x, -, hx, rfl⟩ := mem_prod.1 h1
      rw [pfst_opair, psnd_opair] at h2 ⊢
      exact h t x hx h2
  have hC' : ∀ t x, x ∈ S → t ∈ Z x → app C (opair t x) ∈ S ∧ Z x ⊆ Z (app C (opair t x)) ∧ R t x (app C (opair t x)) := fun t x hx ht => by
    simpa using hC (opair t x) ((mem_sep).2 ⟨opair_mem_prod.2 ⟨(mem_bigU).2 ⟨x, hx, ht⟩, hx⟩, by simpa using ht⟩)
  let H : V → V → V := fun n h => if n = ∅ then s₀ else
    app C (opair (app (app E (app h (pfst (app g (sUnion n))))) (psnd (app g (sUnion n)))) (app h (sUnion n)))
  let s : V → V := recV H
  have hs : DT fun c : Fin 1 → V => s (c 0) := by prove_def
  have hs' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => s (f c) := fun hf => hs.subst (t := fun _ => _) fun _ => hf
  let T : V → V := fun k => app (app E (s (pfst (app g k)))) (psnd (app g k))
  have hs0 : s ∅ = s₀ := by
    change recV H _ = _
    rw [recV_eq]; simp only [H, ite_true]
  have hp : ∀ k, k ∈ (omega : V) → pfst (app g k) ∈ succ k ∧ psnd (app g k) ∈ (omega : V) := fun k hk => by
    obtain ⟨a, b, ha, hb, h1⟩ := mem_prod.1 (hg.app_mem hk)
    have h2 := hg1 k hk
    rw [h1, pfst_opair] at h2
    rw [h1, pfst_opair, psnd_opair]
    exact ⟨((isOrd_of_mem_omega ha).mem_succ_iff (isOrd_of_mem_omega hk)).2 h2, hb⟩
  have hss : ∀ k, k ∈ (omega : V) → s (succ k) = app C (opair (T k) (s k)) := fun k hk => by
    change recV H _ = _
    rw [recV_eq]
    have h1 : sUnion (succ k) = k := ext fun z => by
      rw [mem_sUnion]
      constructor
      · rintro ⟨y, hy, hz⟩
        rcases mem_succ.1 hy with h | rfl
        · exact (isOrd_of_mem_omega hk).trans hz h
        · exact hz
      · exact fun hz => ⟨k, by simp, hz⟩
    simp only [H, succ_ne_empty, ite_false]
    rw [h1, app_lam (hp k hk).1 hs, app_lam (mem_succ.2 (.inr rfl)) hs]
  -- the states
  have key : ∀ n, n ∈ (omega : V) → s n ∈ S ∧ ∀ j, j ∈ succ n → s j ∈ S ∧ Z (s j) ⊆ Z (s n) := fun n hn => by
    refine omega_induction (P := fun n => s n ∈ S ∧ ∀ j, j ∈ succ n → s j ∈ S ∧ Z (s j) ⊆ Z (s n)) (by prove_def) ?_ (fun n hn ih => ?_) hn
    · refine ⟨hs0 ▸ h0, fun j hj => ?_⟩
      rcases mem_succ.1 hj with hj | rfl
      · exact (notMem_empty _ hj).elim
      · exact ⟨hs0 ▸ h0, Subset.refl _⟩
    · have h1 : T n ∈ Z (s n) := (ih.2 _ (hp n hn).1).2 _ ((hE _ (ih.2 _ (hp n hn).1).1).1 _ (hp n hn).2)
      obtain ⟨h2, h3, -⟩ := hC' (T n) (s n) ih.1 h1
      rw [← hss n hn] at h2 h3
      refine ⟨h2, fun j hj => ?_⟩
      rcases mem_succ.1 hj with hj | rfl
      · exact ⟨(ih.2 j hj).1, Subset.trans (ih.2 j hj).2 h3⟩
      · exact ⟨h2, Subset.refl _⟩
  have hT : ∀ n, n ∈ (omega : V) → R (T n) (s n) (s (succ n)) := fun n hn => by
    have h1 : T n ∈ Z (s n) := ((key n hn).2 _ (hp n hn).1).2 _ ((hE _ ((key n hn).2 _ (hp n hn).1).1).1 _ (hp n hn).2)
    rw [hss n hn]
    exact (hC' (T n) (s n) (key n hn).1 h1).2.2
  have ha : ∀ n, n ∈ (omega : V) → app (lam omega s) n = s n := fun n hn => app_lam hn hs
  refine ⟨lam omega s, (isFn_lam _ hs).isFunc fun n hn => by rw [ha n hn]; exact (key n hn).1, by rw [ha _ empty_mem_omega, hs0],
    fun n hn => ⟨T n, by rw [ha n hn, ha _ (succ_mem_omega hn)]; exact hT n hn⟩, fun j t hj ht => ?_⟩
  rw [ha j hj] at ht
  obtain ⟨m, hm, rfl⟩ := (hE _ (key j hj).1).2 t ht
  obtain ⟨i, hi, h1⟩ := hg2 j m hj hm
  have h2 := hg1 i hi
  rw [h1, pfst_opair] at h2
  refine ⟨i, hi, h2, ?_⟩
  have h3 := hT i hi
  simp only [T, h1, pfst_opair, psnd_opair] at h3
  rwa [ha i hi, ha _ (succ_mem_omega hi)]

end Tasks

/-! ### Unions of coherent sequences -/

section Union

variable [IsZF V] {F E : V → V}

/-- The members of an increasing sequence of sets are increasing. -/
theorem subset_of_omega (hF : DT fun c : Fin 1 → V => F (c 0)) (hF1 : ∀ i, i ∈ (omega : V) → F i ⊆ F (succ i)) {i j : V} (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V))
    (h : i ⊆ j) : F i ⊆ F j := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  refine omega_induction (P := fun j => i ⊆ j → F i ⊆ F j) (by prove_def) (fun h => ?_) (fun j hj ih h => ?_) hj h
  · obtain rfl : i = ∅ := eq_empty_iff.2 fun z hz => notMem_empty z (h z hz)
    exact Subset.refl _
  · rcases ((isOrd_of_mem_omega hi).subset_iff (isOrd_of_mem_omega hj).succ).1 h with h | rfl
    · exact Subset.trans (ih (((isOrd_of_mem_omega hi).mem_succ_iff (isOrd_of_mem_omega hj)).1 h)) (hF1 j hj)
    · exact Subset.refl _

/-- Let the step from `F_i` to `F_{i+1}` not change the trace on `V_{E_i}`, for an increasing sequence of sets `F_i` and increasing ordinals `E_i`. Then the union has the
same trace on `V_{E_j}` as `F_j`. -/
theorem bigU_inter_Vs (hF : DT fun c : Fin 1 → V => F (c 0)) (hE : DT fun c : Fin 1 → V => E (c 0)) (hEO : ∀ i, i ∈ (omega : V) → IsOrd (E i))
    (hE1 : ∀ i, i ∈ (omega : V) → E i ⊆ E (succ i)) (hF1 : ∀ i, i ∈ (omega : V) → F i ⊆ F (succ i))
    (hF2 : ∀ i, i ∈ (omega : V) → F (succ i) ∩ Vs (E i) = F i ∩ Vs (E i)) {j : V} (hj : j ∈ (omega : V)) : bigU omega F ∩ Vs (E j) = F j ∩ Vs (E j) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  have hE' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => E (f c) := fun hf => hE.subst (t := fun _ => _) fun _ => hf
  have hjO := isOrd_of_mem_omega hj
  have key : ∀ i, i ∈ (omega : V) → j ⊆ i → ∀ z, z ∈ Vs (E j) → z ∈ F i → z ∈ F j := fun i hi => by
    refine omega_induction (P := fun i => j ⊆ i → ∀ z, z ∈ Vs (E j) → z ∈ F i → z ∈ F j) (by prove_def) (fun h z _ hz => ?_) (fun i hi ih h z hz hzi => ?_) hi
    · rwa [show j = ∅ from eq_empty_iff.2 fun z hz => notMem_empty z (h z hz)]
    · rcases (hjO.subset_iff (isOrd_of_mem_omega hi).succ).1 h with h | rfl
      · have h1 := (hjO.mem_succ_iff (isOrd_of_mem_omega hi)).1 h
        have h2 := Vs_mono (hEO j hj) (hEO i hi) (subset_of_omega hE hE1 hj hi h1) z hz
        have h3 : z ∈ F (succ i) ∩ Vs (E i) := mem_inter.2 ⟨hzi, h2⟩
        rw [hF2 i hi] at h3
        exact ih h1 z hz (mem_inter.1 h3).1
      · exact hzi
  refine ext fun z => ?_
  simp only [mem_inter]
  refine and_congr_left fun hz => ⟨fun h => ?_, fun h => (mem_bigU hF).2 ⟨j, hj, h⟩⟩
  obtain ⟨i, hi, h⟩ := (mem_bigU hF).1 h
  rcases (isOrd_of_mem_omega hi).mem_or_subset hjO with h1 | h1
  · exact subset_of_omega hF hF1 hi hj (hjO.1 i h1) z h
  · exact key i hi h1 z hz h

/-- The union of an increasing sequence of elementary submodels is an elementary submodel. -/
theorem isElem_bigU {B g c : V} (hF : DT fun c : Fin 1 → V => F (c 0)) (hF1 : ∀ i, i ∈ (omega : V) → F i ⊆ F (succ i))
    (h : ∀ i, i ∈ (omega : V) → IsElem B g c (F i)) : IsElem B g c (bigU omega F) := by
  refine isElem_sUnion ⟨F ∅, mem_repl_of_mem (F := F) empty_mem_omega hF⟩ (fun X hX => ?_) fun X Y hX hY => ?_
  · obtain ⟨i, hi, rfl⟩ := (mem_repl hF).1 hX; exact h i hi
  · obtain ⟨i, hi, rfl⟩ := (mem_repl hF).1 hX
    obtain ⟨j, hj, rfl⟩ := (mem_repl hF).1 hY
    rcases (isOrd_of_mem_omega hi).mem_or_subset (isOrd_of_mem_omega hj) with h1 | h1
    · exact ⟨F j, mem_repl_of_mem (F := F) hj hF, subset_of_omega hF hF1 hi hj ((isOrd_of_mem_omega hj).1 i h1), Subset.refl _⟩
    · exact ⟨F i, mem_repl_of_mem (F := F) hi hF, Subset.refl _, subset_of_omega hF hF1 hj hi h1⟩

end Union

/-! ### The parameters of the algebra -/

section Chain

variable [IsZFC V] {δ l Λ g c c₀ σ u t w J X n A γ η b : V}

/-- The function `h` on the finite subsets of `V_{κ+1}` and the numbers shows that `κ` is good for the predense set `A`: every countable `x ⊆ V_{κ+1}` closed under `h` is good
(`GoodM`) for the code `{0} × A`. -/
def GoodAt (A κ h : V) : Prop := IsLim κ ∧ ∀ x, x ⊆ Vs (succ κ) → x ≼ᶜ omega →
  (∀ s, s ∈ fins x → ∀ k, k ∈ (omega : V) → app h (opair s k) ∈ Vs (succ κ) → app h (opair s k) ∈ x) →
    GoodM (Vs κ) (lam κ Vs) (prod (upair ∅ ∅) A ∩ Vs κ) ∅ x

@[defn] protected theorem DP.goodAt {m : ℕ} {f g h : (Fin m → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => GoodAt (f c) (g c) (h c) := by
  unfold GoodAt; prove_def

/-- For a predense set `A` of the tower at `δ` and `γ < δ` there is a good `κ` between `γ` and `δ`. -/
theorem HasStrongEmb.exists_goodAt {δ A γ : V} (hδ : HasStrongEmb δ) (hA : Predense (condQ δ) A) (hγ : γ ∈ δ) :
    ∃ κ h, κ ∈ δ ∧ γ ∈ κ ∧ GoodAt A κ h ∧ IsFunc h (prod (fins (Vs (succ κ))) omega) (Vs (succ κ)) := by
  obtain ⟨κ, hκδ, hγκ, hκ⟩ := hδ.2 (prod (upair ∅ ∅) A) γ hγ
  obtain ⟨_, _, _, h₀⟩ := hκ ∅ (empty_mem_lim hδ.1.1.1)
  obtain ⟨E, hE, hE1⟩ := exists_good hδ.1 hκδ hκ empty_mem_omega hA fun b hb => opair_mem_prod.2 ⟨by simp, hb⟩
  obtain ⟨h, hh⟩ := exists_fins_enum hE
  have h1 : ∀ s k, s ∈ fins (Vs (succ κ)) → k ∈ (omega : V) →
      app (lam (prod (fins (Vs (succ κ))) omega) fun p => app (app h (pfst p)) (psnd p)) (opair s k) = app (app h s) k := fun s k hs hk => by
    rw [app_lam (opair_mem_prod.2 ⟨hs, hk⟩), pfst_opair, psnd_opair]
  have h0 : ∅ ∈ Vs (succ κ) := (mem_Vs h₀.lim.1.succ).2 (by rw [rk_ord isOrd_empty]; exact mem_succ.2 (.inl (empty_mem_lim h₀.lim)))
  refine ⟨κ, _, hκδ, hγκ, ⟨h₀.lim, fun x hx hxω hcl => hE1 x hx hxω fun s hs y hy => ?_⟩, (isFn_lam (V := V) (F := fun p => app (app h (pfst p)) (psnd p)) _).isFunc fun p hp => ?_⟩
  · have hs' := fins_mono hx s hs
    obtain ⟨k, hk, rfl⟩ := (hh s hs').2 y hy
    have h2 := hcl s hs k hk
    rw [h1 s k hs' hk] at h2
    exact h2 (fins_subset (hE.app_mem hs') _ hy)
  · obtain ⟨s, k, hs, hk, rfl⟩ := mem_prod.1 hp
    rw [h1 s k hs hk]
    exact ((hh s hs).1 k hk).elim (fun h => fins_subset (hE.app_mem hs) _ h) fun h => h ▸ h0

/-- An algebra on `V_Λ` with the parameters for the towers at the ordinals `δ_n`, `n ∈ ω`, below `l`: `σ` is the successor of the rank, `u` adds a point to a finite set, `t` is
the successor on `ω`, `w` is the function `α ↦ V_α`, and `J` chooses a good `κ` for a predense set of the tower at `δ_n` and an ordinal below `δ_n`. -/
structure ChainAlg (δ l Λ g c σ u t w J : V) : Prop where
  lim : IsLim Λ
  alg : IsAlg (Vs Λ) g c
  l_mem : l ∈ Λ
  l_lim : IsLim l
  mem_l : ∀ n, n ∈ (omega : V) → app δ n ∈ l
  strong : ∀ n, n ∈ (omega : V) → HasStrongEmb (app δ n)
  par : ∀ X, IsElem (Vs Λ) g c X → (∅ ∈ X ∧ δ ∈ X) ∧ (σ ∈ X ∧ u ∈ X) ∧ t ∈ X ∧ w ∈ X ∧ J ∈ X
  σ_app : ∀ z, z ∈ Vs l → app σ z = succ (rk z)
  u_app : ∀ s x, s ∈ fins (Vs l) → x ∈ Vs l → app u (opair s x) = s ∪ upair x x
  t_app : ∀ k, k ∈ (omega : V) → app t k = succ k
  w_app : ∀ α, α ∈ l → app w α = Vs α
  J_app : ∀ n A γ, n ∈ (omega : V) → Predense (condQ (app δ n)) A → γ ∈ app δ n → ∃ κ h, app J (opair n (opair A γ)) = opair κ h ∧ κ ∈ app δ n ∧ γ ∈ κ ∧ GoodAt A κ h

/-- The algebra on `V_Λ` exists, with any additional parameter `c₀ ∈ V_Λ`. -/
theorem exists_chainAlg (hδ : ∀ n, n ∈ (omega : V) → HasStrongEmb (app δ n)) (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n)) (hΛ : IsLim Λ)
    (hδΛ : δ ∈ Vs Λ) (hc : c₀ ∈ Vs Λ) : ∃ g c σ u t w J, ChainAlg δ (bigU omega (app δ)) Λ g c σ u t w J ∧ ∀ X, IsElem (Vs Λ) g c X → c₀ ∈ X := by
  set l := bigU omega (app δ) with hl
  have hml : ∀ z, z ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ z ∈ app δ n := fun z => mem_bigU
  have hδO : ∀ n, n ∈ (omega : V) → IsOrd (app δ n) := fun n hn => (hδ n hn).1.1.1.1
  have hδl : ∀ n, n ∈ (omega : V) → app δ n ∈ l := fun n hn => (hml _).2 ⟨_, succ_mem_omega hn, hinc n hn⟩
  have hlO : IsOrd l := isOrd_sUnion fun x hx => by
    obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hx; exact hδO n hn
  have hlim : IsLim l := ⟨hlO, ⟨_, hδl ∅ empty_mem_omega⟩, fun β hβ => by
    obtain ⟨n, hn, h⟩ := (hml β).1 hβ
    exact (hml _).2 ⟨n, hn, (hδ n hn).1.1.1.2.2 β h⟩⟩
  have hlV : l ∈ Vs Λ := isTrans_mem_Vs hΛ (fun z hz => by
    obtain ⟨n, -, h⟩ := (hml z).1 hz
    obtain ⟨y, hy, hz⟩ := mem_app.1 h
    exact mem_sUnion.2 ⟨y, mem_sUnion_sUnion_right hy, hz⟩) (sUnion_mem_Vs hΛ (sUnion_mem_Vs hΛ (sUnion_mem_Vs hΛ hδΛ)))
  have hlΛ : l ∈ Λ := by have := (mem_Vs hΛ.1).1 hlV; rwa [rk_ord hlO] at this
  have hVl : Vs l ∈ Vs Λ := Vs_mem_Vs hΛ hlΛ
  have hωl : omega ∈ l := (hml _).2 ⟨∅, empty_mem_omega, (hδ _ empty_mem_omega).1.2.1⟩
  have hωΛ : omega ∈ Vs Λ := ord_mem_Vs hΛ (hΛ.1.trans hωl hlΛ)
  -- the choice of `κ` and `h`
  let W : V := prod l (power (prod (prod (power (Vs l)) omega) (Vs l)))
  have hW : W ∈ Vs Λ := prod_mem_Vs hΛ hlV (power_mem_Vs hΛ (prod_mem_Vs hΛ (prod_mem_Vs hΛ (power_mem_Vs hΛ hVl) hωΛ) hVl))
  let a : V := prod omega (prod (power (Vs l)) l)
  have ha : a ∈ Vs Λ := prod_mem_Vs hΛ hωΛ (prod_mem_Vs hΛ (power_mem_Vs hΛ hVl) hlV)
  obtain ⟨J, hJ, hJ'⟩ := exists_fn (R := fun z y => y ∈ W ∧ (Predense (condQ (app δ (pfst z))) (pfst (psnd z)) → psnd (psnd z) ∈ app δ (pfst z) →
    pfst y ∈ app δ (pfst z) ∧ psnd (psnd z) ∈ pfst y ∧ GoodAt (pfst (psnd z)) (pfst y) (psnd y))) a fun z hz => by
      obtain ⟨n, q, hn, -, rfl⟩ := mem_prod.1 hz
      by_cases h : Predense (condQ (app δ n)) (pfst q) ∧ psnd q ∈ app δ n
      · obtain ⟨κ, h, h1, h2, h3, h4⟩ := (hδ n hn).exists_goodAt h.1 h.2
        have h5 : Vs (succ κ) ⊆ Vs l := Vs_mono h3.1.1.succ hlO (hlO.1 _ (hlim.2.2 _ (hlO.trans h1 (hδl n hn))))
        refine ⟨opair κ h, opair_mem_prod.2 ⟨hlO.trans h1 (hδl n hn), mem_power.2 fun p hp => ?_⟩, fun _ _ => by simpa using ⟨h1, h2, h3⟩⟩
        obtain ⟨q, z, hq, hz, rfl⟩ := mem_prod.1 (h4.1 p hp)
        obtain ⟨s, k, hs, hk, rfl⟩ := mem_prod.1 hq
        exact opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨mem_power.2 (Subset.trans (fins_subset hs) h5), hk⟩, h5 z hz⟩
      · exact ⟨opair ∅ ∅, opair_mem_prod.2 ⟨empty_mem_lim hlim, mem_power.2 fun z hz => (notMem_empty z hz).elim⟩, fun h1 h2 => by
          simp only [pfst_opair, psnd_opair] at h1 h2; exact (h ⟨h1, h2⟩).elim⟩
  have hJΛ : J ∈ Vs Λ := isTrans_mem_Vs hΛ (hJ.isFunc fun z hz => (hJ' z hz).1).1 (prod_mem_Vs hΛ ha hW)
  -- the other functions
  have hfn : ∀ {x y : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)), x ∈ Vs Λ → y ∈ Vs Λ → (∀ z, z ∈ x → F z ∈ y) → lam x F ∈ Vs Λ := fun {x y F} hF hx hy h =>
    isTrans_mem_Vs hΛ (((isFn_lam x hF).isFunc (y := y) fun z hz => by rw [app_lam hz hF]; exact h z hz).1) (prod_mem_Vs hΛ hx hy)
  let σ : V := lam (Vs l) fun z => succ (rk z)
  let u : V := lam (prod (power (Vs l)) (Vs l)) fun q => pfst q ∪ upair (psnd q) (psnd q)
  let t : V := lam omega succ
  let w : V := lam l Vs
  have hσ : σ ∈ Vs Λ := hfn (by prove_def) hVl hlV fun z hz => hlim.2.2 _ ((mem_Vs hlO).1 hz)
  have hu : u ∈ Vs Λ := hfn (by prove_def) (prod_mem_Vs hΛ (power_mem_Vs hΛ hVl) hVl) (power_mem_Vs hΛ hVl) fun q hq => by
    obtain ⟨s, x, hs, hx, rfl⟩ := mem_prod.1 hq
    rw [pfst_opair, psnd_opair]
    refine mem_power.2 fun z hz => (mem_union.1 hz).elim (mem_power.1 hs z) fun h => ?_
    rw [mem_upair, or_self] at h; exact h ▸ hx
  have ht : t ∈ Vs Λ := hfn (by prove_def) hωΛ hωΛ fun k hk => succ_mem_omega hk
  have hw : w ∈ Vs Λ := hfn (by prove_def) hlV hVl fun α hα => Vs_mem_Vs hlim hα
  have h0 : ∅ ∈ Vs Λ := ord_mem_Vs hΛ (empty_mem_lim hΛ)
  have hp : ∀ {x y : V}, x ∈ Vs Λ → y ∈ Vs Λ → opair x y ∈ Vs Λ := opair_mem_Vs hΛ
  let c : V := opair c₀ (opair (opair ∅ δ) (opair (opair σ u) (opair t (opair w J))))
  obtain ⟨g, hg⟩ := exists_isAlg hΛ
  have hB : IsAlg (Vs Λ) g c := hg c (hp hc (hp (hp h0 hδΛ) (hp (hp hσ hu) (hp ht (hp hw hJΛ)))))
  have hpar : ∀ X, IsElem (Vs Λ) g c X → c₀ ∈ X ∧ (∅ ∈ X ∧ δ ∈ X) ∧ (σ ∈ X ∧ u ∈ X) ∧ t ∈ X ∧ w ∈ X ∧ J ∈ X := fun X hX => by
    have hsk := isElem_iff.1 hX
    have h1 : ∀ {x y : V}, opair x y ∈ X → x ∈ X ∧ y ∈ X := fun h => ⟨by simpa using hsk.fst hB h, by simpa using hsk.snd hB h⟩
    obtain ⟨h2, h3⟩ := h1 hsk.const
    obtain ⟨h4, h5⟩ := h1 h3
    obtain ⟨h6, h7⟩ := h1 h5
    obtain ⟨h8, h9⟩ := h1 h7
    exact ⟨h2, h1 h4, h1 h6, h8, h1 h9⟩
  refine ⟨g, c, σ, u, t, w, J, ⟨hΛ, hB, hlΛ, hlim, hδl, hδ, fun X hX => (hpar X hX).2, fun z hz => app_lam hz, fun s x hs hx => ?_, fun k hk => app_lam hk,
    fun α hα => app_lam hα, fun n A γ hn hA hγ => ?_⟩, fun X hX => (hpar X hX).1⟩
  · rw [app_lam (opair_mem_prod.2 ⟨mem_power.2 (fins_subset hs), hx⟩), pfst_opair, psnd_opair]
  · have hz : opair n (opair A γ) ∈ a := opair_mem_prod.2 ⟨hn, opair_mem_prod.2 ⟨mem_power.2 fun z hz =>
      Vs_mono (hδO n hn) hlO (hlO.1 _ (hδl n hn)) z (mem_condQ.1 (hA.1 z hz)).1, hlO.trans hγ (hδl n hn)⟩⟩
    obtain ⟨h1, h2⟩ := hJ' _ hz
    obtain ⟨κ, h, -, -, h3⟩ := mem_prod.1 h1
    rw [h3] at h2
    simp only [pfst_opair, psnd_opair] at h2
    exact ⟨κ, h, h3, h2 hA hγ⟩

namespace ChainAlg

variable (T : ChainAlg δ l Λ g c σ u t w J)
include T

theorem isElem_omega (hX : IsElem (Vs Λ) g c X) : omega ⊆ X := fun k hk => by
  obtain ⟨⟨h0, -⟩, -, ht, -⟩ := T.par X hX
  exact omega_induction (P := fun k => k ∈ X) (by prove_def) h0 (fun k hk ih => by
    rw [← T.t_app k hk]; exact (isElem_iff.1 hX).app_mem T.lim T.alg ht ih) hk

/-- The parameters for the end-extensions at `κ ∈ X`. -/
theorem tools (hX : IsElem (Vs Λ) g c X) {κ : V} (hκ : κ ∈ X) (hκl : κ ∈ l) : Tools κ X σ u t := by
  obtain ⟨⟨h0, -⟩, ⟨hσ, hu⟩, ht, hw, -⟩ := T.par X hX
  have hlO := T.l_lim.1
  have h1 : Vs (succ κ) ⊆ Vs l := Vs_mono (hlO.mem hκl).succ hlO (hlO.1 _ (T.l_lim.2.2 κ hκl))
  exact ⟨h0, by rw [← T.w_app κ hκl]; exact (isElem_iff.1 hX).app_mem T.lim T.alg hw hκ, hσ, fun z hz => T.σ_app z (Vs_mono (hlO.mem hκl) hlO (hlO.1 κ hκl) z hz), hu,
    fun s x hs hx => T.u_app s x (fins_mono h1 s hs) (h1 x hx), ht, T.t_app⟩

/-- **One predense set.** The submodel `X` has a countable extension with the same trace on `V_γ` that captures a given predense set `A ∈ X` of the tower at `δ_n`. The captured element
belongs to `V_κ` for some `κ ∈ X` between `γ` and `δ_n`. -/
theorem exists_capture_one (hX : IsElem (Vs Λ) g c X) (hXω : X ≼ᶜ omega) (hn : n ∈ (omega : V)) (hA : A ∈ X) (hAp : Predense (condQ (app δ n)) A) (hγ : γ ∈ X) (hγδ : γ ∈ app δ n) :
    ∃ Y κ, IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega ∧ X ⊆ Y ∧ Y ∩ Vs γ = X ∩ Vs γ ∧ κ ∈ X ∧ κ ∈ app δ n ∧ γ ∈ κ ∧ ∃ a, a ∈ A ∧ a ∈ Y ∧ a ∈ Vs κ ∧ Y ∩ sUnion a ∈ a := by
  have hsk := isElem_iff.1 hX
  have hB := T.alg
  have hΛ := T.lim
  obtain ⟨κ, h, hJ, hκδ, hγκ, hκl, hG⟩ := T.J_app n A γ hn hAp hγδ
  have hκh : opair κ h ∈ X := by
    rw [← hJ]
    exact hsk.app_mem hΛ hB (T.par X hX).2.2.2.2 (hsk.opair _ _ (T.isElem_omega hX n hn) (hsk.opair _ _ hA hγ))
  have hκX : κ ∈ X := by simpa using hsk.fst hB hκh
  have hhX : h ∈ X := by simpa using hsk.snd hB hκh
  have hκl' : κ ∈ l := T.l_lim.1.trans hκδ (T.mem_l n hn)
  have hT := T.tools hX hκX hκl'
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  have h1 : X ∩ Vs (succ κ) ⊆ X := fun z hz => (mem_inter.1 hz).1
  have h2 : X ∩ Vs (succ κ) ⊆ Vs (succ κ) := fun z hz => (mem_inter.1 hz).2
  obtain ⟨Y, hY, hYX, b, hb, hbD, hbY⟩ := hT.exists_capture hΛ hB hX hκl (hΛ.1.trans hκl' T.l_mem) hω₁ (hω₁.sizeLt_iff.2 hXω)
    (hG _ h2 ((leC_of_subset h1).trans hXω) fun s hs k hk hkT => mem_inter.2 ⟨hsk.app_mem hΛ hB hhX (hsk.opair _ _ (hT.fins_mem hΛ hB hX h1 h2 hs)
      (T.isElem_omega hX k hk)), hkT⟩)
  obtain ⟨hYe, hYω⟩ := mem_xP.1 hY
  refine ⟨Y, κ, hYe, hω₁.sizeLt_iff.1 hYω, hYX.1, ext fun z => ?_, hκX, hκδ, hγκ, b, (opair_mem_prod.1 (mem_inter.1 hbD).1).2, hb,
    ((isTrans_Vs hκl.1).of_opair_mem (mem_inter.1 hbD).2).2, hbY⟩
  simp only [mem_inter]
  refine and_congr_left fun hz => (hYX.mem_iff ?_).symm
  exact Vs_mono (hκl.1.mem hγκ) (isOrd_dl hκl.1 X) (fun β hβ => mem_sUnion.2 ⟨γ, mem_inter.2 ⟨hγ, hγκ⟩, hβ⟩) z hz

/-- **One tower.** The submodel `X` has a countable extension with the same trace on `V_η` that captures all the predense sets of the tower at `δ_n` that it contains. -/
theorem exists_capture_tower (hX : IsElem (Vs Λ) g c X) (hXω : X ≼ᶜ omega) (hn : n ∈ (omega : V)) (hη : η ∈ X) (hηδ : η ∈ app δ n) :
    ∃ Y, IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega ∧ X ⊆ Y ∧ Y ∩ Vs η = X ∩ Vs η ∧ CapturesAll (condQ (app δ n)) Y := by
  have hδO : IsOrd (app δ n) := (T.strong n hn).1.1.1.1
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  let S : V := sep (prod (xP ω₁ (Vs Λ) g c) (app δ n)) fun x => psnd x ∈ pfst x
  have hS : ∀ {Y γ}, opair Y γ ∈ S ↔ (IsElem (Vs Λ) g c Y ∧ Y ≼ᶜ omega) ∧ γ ∈ app δ n ∧ γ ∈ Y := fun {Y γ} => by
    rw [show opair Y γ ∈ S ↔ _ from mem_sep, opair_mem_prod, mem_xP, hω₁.sizeLt_iff, pfst_opair, psnd_opair, and_assoc]
  have hS' : ∀ x, x ∈ S → ∃ Y γ, x = opair Y γ := fun x hx => by
    obtain ⟨Y, γ, -, -, h⟩ := mem_prod.1 ((mem_sep).1 hx).1; exact ⟨Y, γ, h⟩
  -- the steps
  let R : V → V → V → Prop := fun A x y => pfst x ⊆ pfst y ∧ psnd x ⊆ psnd y ∧ pfst y ∩ Vs (psnd x) = pfst x ∩ Vs (psnd x) ∧
    (Predense (condQ (app δ n)) A → ∃ a, a ∈ A ∧ a ∈ pfst y ∧ a ∈ Vs (psnd y) ∧ pfst y ∩ sUnion a ∈ a)
  obtain ⟨f, hf, hf0, hf1, hf2⟩ := exists_dc_tasks (S := S) (s₀ := opair X η) (Z := pfst) (R := R) (by prove_def) (by prove_def) (hS.2 ⟨⟨hX, hXω⟩, hηδ, hη⟩)
    (fun x hx => by obtain ⟨Y, γ, rfl⟩ := hS' x hx; rw [pfst_opair]; exact (hS.1 hx).1.2)
    (fun x hx => by obtain ⟨Y, γ, rfl⟩ := hS' x hx; rw [pfst_opair]; exact ⟨γ, (hS.1 hx).2.2⟩) fun A x hx hA => by
      obtain ⟨Y, γ, rfl⟩ := hS' x hx
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hS.1 hx
      simp only [R, pfst_opair, psnd_opair] at hA ⊢
      by_cases hAp : Predense (condQ (app δ n)) A
      · obtain ⟨Y', κ, h5, h6, h7, h8, h9, h10, h11, h12⟩ := T.exists_capture_one h1 h2 hn hA hAp h4 h3
        exact ⟨opair Y' κ, hS.2 ⟨⟨h5, h6⟩, h10, h7 κ h9⟩, by simpa using h7, by simpa using ⟨h7, (hδO.mem h10).1 γ h11, h8, fun _ => h12⟩⟩
      · exact ⟨opair Y γ, hx, by simpa using Subset.refl Y, by simpa using ⟨Subset.refl Y, Subset.refl γ, fun h => (hAp h).elim⟩⟩
  have hfS : ∀ i, i ∈ (omega : V) → (IsElem (Vs Λ) g c (pfst (app f i)) ∧ pfst (app f i) ≼ᶜ omega) ∧ psnd (app f i) ∈ app δ n ∧ psnd (app f i) ∈ pfst (app f i) := fun i hi => by
    have h1 := hf.app_mem hi
    obtain ⟨Y, γ, h2⟩ := hS' _ h1
    rw [h2] at h1 ⊢
    rw [pfst_opair, psnd_opair]
    exact hS.1 h1
  let F : V → V := fun i => pfst (app f i)
  let E : V → V := fun i => psnd (app f i)
  have hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have hE : DT fun c : Fin 1 → V => E (c 0) := by prove_def
  have hF1 : ∀ i, i ∈ (omega : V) → F i ⊆ F (succ i) := fun i hi => let ⟨_, h⟩ := hf1 i hi; h.1
  have hE1 : ∀ i, i ∈ (omega : V) → E i ⊆ E (succ i) := fun i hi => let ⟨_, h⟩ := hf1 i hi; h.2.1
  have hEO : ∀ i, i ∈ (omega : V) → IsOrd (E i) := fun i hi => hδO.mem (hfS i hi).2.1
  have hU : ∀ {j}, j ∈ (omega : V) → bigU omega F ∩ Vs (E j) = F j ∩ Vs (E j) := bigU_inter_Vs hF hE hEO hE1 hF1 fun i hi => let ⟨_, h⟩ := hf1 i hi; h.2.2.1
  have h0 : F ∅ = X ∧ E ∅ = η := by simp only [F, E, hf0, pfst_opair, psnd_opair, and_self]
  have hsub : ∀ {j}, j ∈ (omega : V) → F j ⊆ bigU omega F := fun hj z hz => (mem_bigU hF).2 ⟨_, hj, hz⟩
  refine ⟨bigU omega F, isElem_bigU hF hF1 fun i hi => (hfS i hi).1.1, hω₁.sizeLt_iff.1 (hω₁.smallCard.bigU hω₁.smallCard.omega_lt hF fun i hi =>
    hω₁.sizeLt_iff.2 (hfS i hi).1.2), ?_, ?_, fun A hA hAp => ?_⟩
  · have := hsub empty_mem_omega; rwa [h0.1] at this
  · have := hU empty_mem_omega; rwa [h0.1, h0.2] at this
  · obtain ⟨j, hj, hA⟩ := (mem_bigU hF).1 hA
    obtain ⟨i, hi, -, -, -, -, h3⟩ := hf2 j A hj hA
    obtain ⟨a, haA, haF, haV, h4⟩ := h3 hAp
    have hi' := succ_mem_omega hi
    refine ⟨a, haA, hsub hi' a haF, ?_⟩
    rwa [show bigU omega F ∩ sUnion a = F (succ i) ∩ sUnion a from ext fun z => ?_]
    simp only [mem_inter]
    refine and_congr_left fun hz => ?_
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    have htr := isTrans_Vs (hEO _ hi')
    have h5 : z ∈ bigU omega F ∩ Vs (E (succ i)) ↔ z ∈ F (succ i) ∩ Vs (E (succ i)) := by rw [hU hi']
    simpa only [mem_inter, htr y (htr a haV y hy) z hz, and_true] using h5

end ChainAlg

/-- **The capturing chain.** Let `δ_0 < δ_1 < …` be Woodin cardinals (`IsWoodin.hasStrongEmb`) and `b` a condition of the countable tower at `δ_0`. There is a countable elementary submodel
`X` of `V_Λ`, with a given parameter `c₀`, such that `X ∩ ⋃ b ∈ b` and `X` captures all the predense sets of the tower at `δ_n` in it, for every `n`. -/
theorem exists_captureChain (hδ : ∀ n, n ∈ (omega : V) → HasStrongEmb (app δ n)) (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n)) (hΛ : IsLim Λ) (hδΛ : δ ∈ Vs Λ)
    (hb : b ∈ condQ (app δ ∅)) (hc : c₀ ∈ Vs Λ) : ∃ g c X, IsAlg (Vs Λ) g c ∧ IsElem (Vs Λ) g c X ∧ c₀ ∈ X ∧ X ≼ᶜ omega ∧ X ∩ sUnion b ∈ b ∧
      ∀ n, n ∈ (omega : V) → CapturesAll (condQ (app δ n)) X := by
  have h0 : ∅ ∈ (omega : V) := empty_mem_omega
  have hδO : ∀ n, n ∈ (omega : V) → IsOrd (app δ n) := fun n hn => (hδ n hn).1.1.1.1
  have hlim : ∀ n, n ∈ (omega : V) → IsLim (app δ n) := fun n hn => (hδ n hn).1.1.1
  obtain ⟨hbV, hbst, hbω⟩ := mem_condQ.1 hb
  have hbΛ : b ∈ Vs Λ := by
    obtain ⟨g, c, σ, u, t, w, J, T, -⟩ := exists_chainAlg hδ hinc hΛ hδΛ hc
    exact Vs_mono (hδO _ h0) hΛ.1 (hΛ.1.1 _ (hΛ.1.trans (T.mem_l _ h0) T.l_mem)) b hbV
  obtain ⟨g, c, σ, u, t, w, J, T, hpar⟩ := exists_chainAlg hδ hinc hΛ hδΛ (opair_mem_Vs hΛ hc hbΛ)
  have hB := T.alg
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  have hbX : ∀ {X}, IsElem (Vs Λ) g c X → c₀ ∈ X ∧ b ∈ X := fun {X} hX => by
    have hsk := isElem_iff.1 hX
    exact ⟨by simpa using hsk.fst hB (hpar X hX), by simpa using hsk.snd hB (hpar X hX)⟩
  -- the first submodel
  obtain ⟨X₀, hX₀, -, hX₀ω, hX₀b⟩ := hbst.exists_isElem hB hω₁.smallCard (fun x hx => hω₁.sizeLt_iff.2 (hbω x hx)) (hB.trans _ (sUnion_mem_Vs hΛ hbΛ)) (S := upair c c)
    (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hB.const_mem) ⟨c, by simp⟩ (fins_leC_omega (singleton_mem_fins (X := upair c c) (by simp)))
  rw [hω₁.sizeLt_iff] at hX₀ω
  have hrb : succ (rk b) ∈ X₀ := by
    rw [← T.σ_app b (Vs_mono (hδO _ h0) T.l_lim.1 (T.l_lim.1.1 _ (T.mem_l _ h0)) b hbV)]
    exact (isElem_iff.1 hX₀).app_mem hΛ hB (T.par _ hX₀).2.1.1 (hbX hX₀).2
  have hrbδ : succ (rk b) ∈ app δ ∅ := (hlim _ h0).2.2 _ ((mem_Vs (hδO _ h0)).1 hbV)
  obtain ⟨X₁, hX₁, hX₁ω, h01, h01', hcap₁⟩ := T.exists_capture_tower hX₀ hX₀ω h0 hrb hrbδ
  -- the sequence
  have hδX : ∀ {X n}, IsElem (Vs Λ) g c X → n ∈ (omega : V) → succ (app δ n) ∈ X := fun {X n} hX hn =>
    (isElem_iff.1 hX).succ_mem hΛ hB ((isElem_iff.1 hX).app_mem hΛ hB (T.par X hX).1.2 (T.isElem_omega hX n hn))
  obtain ⟨f, hf, hf0, hf1⟩ := exists_dc (S := xP ω₁ (Vs Λ) g c) (s₀ := X₁) (R := fun n x y => x ⊆ y ∧ y ∩ Vs (succ (app δ n)) = x ∩ Vs (succ (app δ n)) ∧
    CapturesAll (condQ (app δ (succ n))) y) (by prove_def) (mem_xP.2 ⟨hX₁, hω₁.sizeLt_iff.2 hX₁ω⟩) fun n hn X hX => by
      obtain ⟨hXe, hXω⟩ := mem_xP.1 hX
      obtain ⟨Y, h1, h2, h3, h4, h5⟩ := T.exists_capture_tower hXe (hω₁.sizeLt_iff.1 hXω) (succ_mem_omega hn) (hδX hXe hn) ((hlim _ (succ_mem_omega hn)).2.2 _ (hinc n hn))
      exact ⟨Y, mem_xP.2 ⟨h1, hω₁.sizeLt_iff.2 h2⟩, h3, h4, h5⟩
  have hfP : ∀ i, i ∈ (omega : V) → IsElem (Vs Λ) g c (app f i) ∧ SizeLt (app f i) ω₁ := fun i hi => mem_xP.1 (hf.app_mem hi)
  have hF : DT fun c : Fin 1 → V => app f (c 0) := by prove_def
  have hF1 : ∀ i, i ∈ (omega : V) → app f i ⊆ app f (succ i) := fun i hi => (hf1 i hi).1
  have hEO : ∀ i, i ∈ (omega : V) → IsOrd (succ (app δ i)) := fun i hi => (hδO i hi).succ
  have hU : ∀ {j}, j ∈ (omega : V) → bigU omega (app f) ∩ Vs (succ (app δ j)) = app f j ∩ Vs (succ (app δ j)) := bigU_inter_Vs (F := app f) (E := fun i => succ (app δ i)) hF
    (by prove_def) hEO (fun i hi => hEO _ (succ_mem_omega hi) |>.1 _ (mem_succ.2 (.inl ((hlim _ (succ_mem_omega hi)).2.2 _ (hinc i hi))))) hF1 fun i hi => (hf1 i hi).2.1
  have htr : ∀ {j z}, j ∈ (omega : V) → z ∈ Vs (succ (app δ j)) → (z ∈ bigU omega (app f) ↔ z ∈ app f j) := fun {j z} hj hz => by
    have h : z ∈ bigU omega (app f) ∩ Vs (succ (app δ j)) ↔ z ∈ app f j ∩ Vs (succ (app δ j)) := by rw [hU hj]
    simpa only [mem_inter, hz, and_true] using h
  have hVs : ∀ {j}, j ∈ (omega : V) → Vs (app δ j) ⊆ Vs (succ (app δ j)) := fun hj => Vs_mono (hδO _ hj) (hEO _ hj) fun z hz => mem_succ.2 (.inl hz)
  -- the trace on the union of a condition
  have hun : ∀ {j a}, j ∈ (omega : V) → a ∈ Vs (app δ j) → bigU omega (app f) ∩ sUnion a = app f j ∩ sUnion a := fun {j a} hj ha => ext fun z => by
    simp only [mem_inter]
    refine and_congr_left fun hz => htr hj (hVs hj z ?_)
    exact isTrans_Vs (hδO _ hj) _ (sUnion_mem_Vs (hlim _ hj) ha) z hz
  have hcap : ∀ n, n ∈ (omega : V) → CapturesAll (condQ (app δ n)) (app f n) := fun n hn => by
    rcases omega_cases hn with rfl | ⟨m, hm, rfl⟩
    · rw [hf0]; exact hcap₁
    · exact (hf1 m hm).2.2
  have hXe : IsElem (Vs Λ) g c (bigU omega (app f)) := isElem_bigU hF hF1 fun i hi => (hfP i hi).1
  refine ⟨g, c, bigU omega (app f), hB, hXe, (hbX hXe).1, hω₁.sizeLt_iff.1 (hω₁.smallCard.bigU hω₁.smallCard.omega_lt hF fun i hi => (hfP i hi).2), ?_, fun n hn D hD hDp => ?_⟩
  · rw [hun h0 hbV, hf0]
    rwa [show X₁ ∩ sUnion b = X₀ ∩ sUnion b from ext fun z => ?_]
    simp only [mem_inter]
    refine and_congr_left fun hz => ?_
    have h1 : z ∈ X₁ ∩ Vs (succ (rk b)) ↔ z ∈ X₀ ∩ Vs (succ (rk b)) := by rw [h01']
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    have h2 := isTrans_Vs (isOrd_rk b).succ
    simpa only [mem_inter, h2 y (h2 b (mem_Vs_succ_rk b) y hy) z hz, and_true] using h1
  · have h1 : D ∈ Vs (succ (app δ n)) := by
      rw [Vs_succ (hδO n hn)]; exact mem_power.2 fun z hz => (mem_condQ.1 (hDp.1 z hz)).1
    obtain ⟨a, haD, haX, ha⟩ := hcap n hn D ((htr hn h1).1 hD) hDp
    have haV := (mem_condQ.1 (hDp.1 a haD)).1
    exact ⟨a, haD, (htr hn (hVs hn a haV)).2 haX, by rwa [hun hn haV]⟩

end Chain

end SetModel
