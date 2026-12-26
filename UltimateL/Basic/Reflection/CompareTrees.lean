module

public import UltimateL.Basic.UniversallyBaire.MissedSets
public import UltimateL.Basic.UniversallyBaire.SuslinSets

/-!
# Comparison of trees that accept reals at an ordinal

Let `S` be a tree on `ω × Y`, `x` a real and `β` an ordinal. The real `z` is accepted by `S` at `(x, β)` if `⟨a, x, u, z⟩ ∈ p[S]` for some real `u` that codes `β`. If no two different
reals can be accepted, also for different codes of the same ordinal, then the accepted real does not depend on the model.

* `EndEmb.exists_seq_iff`: the existence of an `ω`-sequence that satisfies a set of conditions, each of which depends on finitely many terms, is absolute between models of ZF. The terms are
  taken from a well-orderable set.
* `OrdCode u β`: the real `u` codes the ordinal `β`, by a prewellorder of `ω` of length `β + 1`.
* `Clash a S Y S' Y'`: at some real `x` and for codes `u`, `u'` of the same length, `S` and `S'` accept different reals. This is absolute between models of ZF (`EndEmb.clash_iff`), and it
  fails for `S' = S` if the reals accepted by `S` are given by functions of the ordinal (`not_clash_of_seq`).
* `Accepts.eq`: trees that do not clash accept the same real at `(x, β)`.
* `Acc a S Y x β i m`: the forcing notion `Col(ω, β + 1)` of the finite sequences (`seqCol`) forces that some real accepted by `S` at `(x, β)` has the digit `m` at `i`.
* `EndEmb.app_eq_iff_acc`, `EndEmb.exists_eq_of_accepts`: if `S` does not clash with itself, then a real that is accepted by `S` at `(x, β)` in an outer model belongs to the smaller model,
  and `Acc` defines it there.

## References

* J. R. Steel, *The derived model theorem*, Section 7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

theorem WellOrderable.map {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {Y : W} (hY : WellOrderable Y) (e : EndEmb W U) :
    WellOrderable (e Y) :=
  let ⟨α, hα, f, hf⟩ := hY; ⟨e α, e.isOrd_iff.2 hα, e f, e.isInj_iff.2 hf⟩

/-! ### Sequences given by local conditions -/

section Local

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Z y : V} {α β γ : Type*}

/-- The value `F y` depends only on finitely many terms of the sequence `y` of elements of `Z`. -/
def LocAt (Z y : V) (F : V → α) : Prop := ∃ N, N ∈ (omega : V) ∧ ∀ y', IsFunc y' omega Z → rst y' N = rst y N → F y' = F y

theorem LocAt.map {F : V → α} (hF : LocAt Z y F) (H : α → β) : LocAt Z y fun y => H (F y) := by
  obtain ⟨N, hN, h⟩ := hF
  exact ⟨N, hN, fun y' hy' hyy => congrArg H (h y' hy' hyy)⟩

theorem LocAt.map₂ {F : V → α} {G : V → β} (hF : LocAt Z y F) (hG : LocAt Z y G) (H : α → β → γ) : LocAt Z y fun y => H (F y) (G y) := by
  obtain ⟨N, hN, h⟩ := hF
  obtain ⟨M, hM, h'⟩ := hG
  obtain ⟨K, hK, h1, h2⟩ := exists_omega_max hN hM
  have h3 := (isOrd_of_mem_omega hK).1 _ h2
  refine ⟨K, hK, fun y' hy' hyy => ?_⟩
  show H (F y') (G y') = _
  rw [h y' hy' (rst_eq_of_subset h1 hyy), h' y' hy' (rst_eq_of_subset h3 hyy)]

theorem LocAt.const (a : α) : LocAt Z y fun _ => a := ⟨∅, empty_mem_omega, fun _ _ _ => rfl⟩

theorem LocAt.congr {F F' : V → α} (hF : LocAt Z y F) (hy : IsFunc y omega Z) (h : ∀ y, IsFunc y omega Z → F' y = F y) : LocAt Z y F' := by
  obtain ⟨N, hN, h'⟩ := hF
  exact ⟨N, hN, fun y' hy' hyy => by rw [h y' hy', h y hy, h' y' hy' hyy]⟩

/-- A term of the sequence. -/
theorem LocAt.val (hy : IsFunc y omega Z) {k : V} (hk : k ∈ (omega : V)) : LocAt Z y fun y => app y k := by
  have h1 := succ_mem_omega hk
  have h2 := mem_omega_subset h1
  have h3 := mem_succ.2 (.inr rfl : k ∈ k ∨ k = k)
  exact ⟨_, h1, fun y' hy' hyy => by beta_reduce; rw [← hy'.app_rst h2 h3, hyy, hy.app_rst h2 h3]⟩

/-- A digit whose number depends on the sequence. -/
theorem LocAt.app {g F : V → V} (hg : ∀ k, k ∈ (omega : V) → LocAt Z y fun y => app (g y) k) (hF : LocAt Z y F) (h : F y ∈ (omega : V)) :
    LocAt Z y fun y => app (g y) (F y) := by
  obtain ⟨N, hN, h1⟩ := hF
  obtain ⟨M, hM, h2⟩ := hg _ h
  obtain ⟨K, hK, h3, h4⟩ := exists_omega_max hN hM
  refine ⟨K, hK, fun y' hy' hyy => ?_⟩
  show SetModel.app (g y') (F y') = _
  rw [h1 y' hy' (rst_eq_of_subset h3 hyy)]
  exact h2 y' hy' (rst_eq_of_subset ((isOrd_of_mem_omega hK).1 _ h4) hyy)

/-- An initial segment of a sequence each of whose terms depends on finitely many terms of `y`. -/
theorem LocAt.rst {g : V → V} (hg : ∀ k, k ∈ (omega : V) → LocAt Z y fun y => SetModel.app (g y) k) (hy : IsFunc y omega Z)
    (hg' : ∀ y, IsFunc y omega Z → ∃ A, IsFunc (g y) omega A) {k : V} (hk : k ∈ (omega : V)) (hd : DT fun c : Fin 1 → V => g (c 0) := by prove_def) :
    LocAt Z y fun y => rst (g y) k := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => g (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  obtain ⟨N, hN, h⟩ := omega_induction (P := fun k => ∃ N, N ∈ (omega : V) ∧ ∀ y', IsFunc y' omega Z → SetModel.rst y' N = SetModel.rst y N →
      ∀ j, j ∈ k → SetModel.app (g y') j = SetModel.app (g y) j) (by prove_def) ⟨∅, empty_mem_omega, fun _ _ _ j hj => (notMem_empty j hj).elim⟩
    (fun k hk ⟨N, hN, h⟩ => by
      obtain ⟨M, hM, h'⟩ := hg k hk
      obtain ⟨K, hK, h1, h2⟩ := exists_omega_max hN hM
      refine ⟨K, hK, fun y' hy' hyy j hj => ?_⟩
      rcases mem_succ.1 hj with hj | rfl
      · exact h y' hy' (rst_eq_of_subset h1 hyy) j hj
      · exact h' y' hy' (rst_eq_of_subset ((isOrd_of_mem_omega hK).1 _ h2) hyy)) hk
  refine ⟨N, hN, fun y' hy' hyy => ?_⟩
  obtain ⟨A, hA⟩ := hg' y hy
  obtain ⟨B, hB⟩ := hg' y' hy'
  have hk' := mem_omega_subset hk
  exact (hB.rst hk').ext (hA.rst hk') fun j hj => by rw [hB.app_rst hk' hj, hA.app_rst hk' hj, h y' hy' hyy j hj]

/-- A finite sequence of positive length extends to an `ω`-sequence. -/
theorem exists_extend {t k : V} (hk : k ∈ (omega : V)) (ht : IsFunc t (succ k) Z) : ∃ y, IsFunc y omega Z ∧ SetModel.rst y (succ k) = t := by
  obtain ⟨y, hy, h⟩ := exists_fn_of_unique (R := fun j v => (j ∈ succ k ∧ v = SetModel.app t j) ∨ (j ∉ succ k ∧ v = SetModel.app t k)) (omega : V)
    (fun j _ => by
      by_cases hj : j ∈ succ k
      · exact ⟨_, .inl ⟨hj, rfl⟩⟩
      · exact ⟨_, .inr ⟨hj, rfl⟩⟩)
    (by
      rintro j - v w (⟨h1, rfl⟩ | ⟨h1, rfl⟩) (⟨h2, rfl⟩ | ⟨h2, rfl⟩)
      · rfl
      · exact (h2 h1).elim
      · exact (h1 h2).elim
      · rfl)
  have hy' : IsFunc y omega Z := hy.isFunc fun j hj => by
    rcases h j hj with ⟨h1, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
    · exact ht.app_mem h1
    · exact ht.app_mem (mem_succ.2 (.inr rfl))
  have hk' := mem_omega_subset (succ_mem_omega hk)
  exact ⟨y, hy', (hy'.rst hk').ext ht fun j hj => by
    rw [hy'.app_rst hk' hj]
    exact ((h j (hk' j hj)).resolve_right fun h1 => h1.1 hj).2⟩

end Local

/-- **Absoluteness of the existence of sequences.** Let `Q c`, `c ∈ I`, be conditions on `ω`-sequences of elements of a well-orderable set `Z`. If each condition depends on finitely many
terms and is absolute for sequences of the smaller model, then a sequence that satisfies all conditions exists in the smaller model if there is one in the larger model. -/
theorem EndEmb.exists_seq_iff {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {Z I : W} (hZ : WellOrderable Z)
    {Q : W → W → Prop} {Q' : U → U → Prop} (hQ : DP fun c : Fin 2 → W => Q (c 0) (c 1)) (habs : ∀ c y, c ∈ I → IsFunc y omega Z → (Q' (e c) (e y) ↔ Q c y))
    (hloc : ∀ c y, c ∈ I → IsFunc y omega (e Z) → LocAt (e Z) y (Q' (e c))) :
    (∃ y, IsFunc y omega (e Z) ∧ ∀ c, c ∈ e I → Q' c y) ↔ ∃ y, IsFunc y omega Z ∧ ∀ c, c ∈ I → Q c y := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → W) → W}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  have hfun : ∀ {y : W}, IsFunc y omega Z → IsFunc (e y) omega (e Z) := fun hy => by rw [← e.map_omega]; exact e.isFunc_iff.2 hy
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ⟨e y, hfun hy, e.forall_mem.2 fun c hc => (habs c y hc hy).2 (h c hc)⟩⟩
  let C : W → W → W → Prop := fun k _ t => ∀ c, c ∈ I → ∃ y', IsFunc y' omega Z ∧ rst y' (succ k) = t ∧ Q c y'
  have hC : DP fun c : Fin 3 → W => C (c 0) (c 1) (c 2) := by prove_def
  have hx : IsFunc (cstR (∅ : U)) omega omega := mem_Rl.1 (cstR_mem empty_mem_omega)
  -- the sequence of the larger model gives a branch of the tree of attempts
  have h1 : cstR (∅ : U) ∈ proj (e (iniTree Z C)) (e Z) := e.mem_proj_iniTree hC hx hy fun k s t hk _ ht _ ht' c hc => by
    obtain ⟨N, hN, h2⟩ := hloc c y hc hy
    obtain ⟨N, hN', rfl⟩ := e.exists_omega hN
    obtain ⟨M, hM, h3, h4⟩ := exists_omega_max hN' hk
    have h5 := succ_mem_omega hM
    have h6 := mem_omega_subset (e.mem_omega_iff.2 h5)
    obtain ⟨t', h7, h8⟩ := e.exists_fin_func h5 (hy.rst h6)
    obtain ⟨y', h9, h10⟩ := exists_extend hM h7
    have h11 : ∀ {a : W}, a ⊆ succ M → rst (e y') (e a) = rst y (e a) := fun {a} ha =>
      rst_eq_of_subset (e.subset_iff.2 ha) (by rw [← e.map_rst, h10, h8])
    refine ⟨y', h9, e.eq_iff.1 ?_, (habs c y' hc h9).1 ((h2 _ (hfun h9) (h11 fun z hz => mem_succ.2 (.inl (h3 z hz)))).symm ▸ h _ (e.mem_iff.2 hc))⟩
    rw [e.map_rst, ht', h11 (succ_subset_of_mem h5 (mem_succ.2 (.inl h4)))]
  obtain ⟨x, hx, -⟩ := (e.disjoint_proj_of_ord (isTreeOn_iniTree hC) (isTreeOn_iniTree hC) hZ hZ).1 ⟨_, h1, h1⟩
  obtain ⟨-, y₀, hy₀, h2⟩ := (SetModel.mem_proj_iniTree_iff hC).1 hx
  refine ⟨y₀, hy₀, fun c hc => (habs c y₀ hc hy₀).1 ?_⟩
  obtain ⟨N, hN, h3⟩ := hloc c _ hc (hfun hy₀)
  obtain ⟨N, hN', rfl⟩ := e.exists_omega hN
  obtain ⟨y', h4, h5, h6⟩ := h2 N hN' c hc
  rw [← h3 _ (hfun h4) (by rw [← e.map_rst, ← e.map_rst, rst_eq_of_subset (fun z hz => mem_succ.2 (.inl hz)) h5])]
  exact (habs c y' hc h4).2 h6

/-! ### Codes of countable ordinals -/

section Codes

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {u u' β γ : V}

/-- The real `u` codes the ordinal `β`: for a function `k` of `ω` onto `β + 1`, the digit of `u` at the pair `(i, j)` is `0` if and only if `k(i) ≤ k(j)`. -/
def OrdCode (u β : V) : Prop := IsOrd β ∧ ∃ k, IsFunc k omega (succ β) ∧ (∀ ξ, ξ ∈ succ β → ∃ i, i ∈ (omega : V) ∧ app k i = ξ) ∧
  ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → (app u (pr i j) = ∅ ↔ app k i ⊆ app k j)

@[defn] protected theorem DP.ordCode {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => OrdCode (f c) (g c) := by unfold SetModel.OrdCode; prove_def

/-- The relations on `ω` coded by `u` and `u'` have the same length: there is an embedding `f` that meets every class, as witnessed by `f'`. -/
def SameLen (u u' : V) : Prop := ∃ f f', f ∈ Rl V ∧ f' ∈ Rl V ∧
  ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → (app u (pr i j) = ∅ ↔ app u' (pr (app f i) (app f j)) = ∅) ∧
    app u' (pr i (app f (app f' i))) = ∅ ∧ app u' (pr (app f (app f' i)) i) = ∅

@[defn] protected theorem DP.sameLen {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => SameLen (f c) (g c) := by unfold SetModel.SameLen; prove_def

/-- Codes of the same ordinal have the same length. -/
theorem OrdCode.sameLen (h : OrdCode u β) (h' : OrdCode u' β) : SameLen u u' := by
  obtain ⟨-, k, hk, hs, h1⟩ := h
  obtain ⟨-, k', hk', hs', h1'⟩ := h'
  obtain ⟨f, hf, h2⟩ : ∃ f, IsFunc f omega omega ∧ ∀ i, i ∈ (omega : V) → app k' (app f i) = app k i := by
    obtain ⟨f, hf, h⟩ := exists_fn_ord (R := fun i j => j ∈ (omega : V) ∧ app k' j = app k i) (omega : V) fun i hi =>
      let ⟨j, hj, h⟩ := hs' _ (hk.app_mem hi); ⟨j, isOrd_of_mem_omega hj, hj, h⟩
    exact ⟨f, hf.isFunc fun i hi => (h i hi).2.1.1, fun i hi => (h i hi).2.1.2⟩
  obtain ⟨f', hf', h2'⟩ : ∃ f', IsFunc f' omega omega ∧ ∀ i, i ∈ (omega : V) → app k (app f' i) = app k' i := by
    obtain ⟨f', hf', h⟩ := exists_fn_ord (R := fun i j => j ∈ (omega : V) ∧ app k j = app k' i) (omega : V) fun i hi =>
      let ⟨j, hj, h⟩ := hs _ (hk'.app_mem hi); ⟨j, isOrd_of_mem_omega hj, hj, h⟩
    exact ⟨f', hf'.isFunc fun i hi => (h i hi).2.1.1, fun i hi => (h i hi).2.1.2⟩
  refine ⟨f, f', mem_Rl.2 hf, mem_Rl.2 hf', fun i j hi hj => ⟨?_, ?_, ?_⟩⟩
  · rw [h1 i j hi hj, h1' _ _ (hf.app_mem hi) (hf.app_mem hj), h2 i hi, h2 j hj]
  · rw [h1' _ _ hi (hf.app_mem (hf'.app_mem hi)), h2 _ (hf'.app_mem hi), h2' i hi]; exact Subset.refl _
  · rw [h1' _ _ (hf.app_mem (hf'.app_mem hi)) hi, h2 _ (hf'.app_mem hi), h2' i hi]; exact Subset.refl _

/-- A real of the same length as a code of `β` codes `β`. -/
theorem OrdCode.of_sameLen (h : SameLen u u') (h' : OrdCode u' β) : OrdCode u β := by
  obtain ⟨f, f', hf, hf', h⟩ := h
  obtain ⟨hβ, k, hk, hs, h1⟩ := h'
  have hf := mem_Rl.1 hf
  have hf' := mem_Rl.1 hf'
  have h2 : ∀ i, i ∈ (omega : V) → app (lam omega fun i => app k (app f i)) i = app k (app f i) := fun i hi => app_lam hi
  refine ⟨hβ, lam omega fun i => app k (app f i), (isFn_lam _).isFunc fun i hi => by rw [h2 i hi]; exact hk.app_mem (hf.app_mem hi), fun ξ hξ => ?_, fun i j hi hj => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := hs ξ hξ
    obtain ⟨-, h3, h4⟩ := h j j hj hj
    have h5 := hf.app_mem (hf'.app_mem hj)
    exact ⟨_, hf'.app_mem hj, by rw [h2 _ (hf'.app_mem hj)]; exact Subset.antisymm ((h1 _ _ h5 hj).1 h4) ((h1 _ _ hj h5).1 h3)⟩
  · rw [(h i j hi hj).1, h1 _ _ (hf.app_mem hi) (hf.app_mem hj), h2 i hi, h2 j hj]

/-- A real codes at most one ordinal. -/
theorem OrdCode.unique (h : OrdCode u β) (h' : OrdCode u γ) : β = γ := by
  obtain ⟨hβ, k, hk, hs, h1⟩ := h
  obtain ⟨hγ, k', hk', hs', h1'⟩ := h'
  have hko : ∀ i, i ∈ (omega : V) → IsOrd (app k i) := fun i hi => hβ.succ.mem (hk.app_mem hi)
  have hko' : ∀ i, i ∈ (omega : V) → IsOrd (app k' i) := fun i hi => hγ.succ.mem (hk'.app_mem hi)
  have hlt : ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → (app k j ∈ app k i ↔ app k' j ∈ app k' i) := fun i j hi hj => by
    rw [← not_iff_not, (hko j hj).not_mem_iff (hko i hi), (hko' j hj).not_mem_iff (hko' i hi), ← h1 i j hi hj, h1' i j hi hj]
  have key : ∀ ξ, ξ ∈ succ β → ∀ i, i ∈ (omega : V) → app k i = ξ → app k' i = ξ := fun ξ hξ => by
    refine IsOrd.induction (P := fun ξ => ξ ∈ succ β → ∀ i, i ∈ (omega : V) → app k i = ξ → app k' i = ξ) (fun ξ _ ih hξ i hi h => ?_) (hβ.succ.mem hξ) (by prove_def) hξ
    subst h
    refine ext fun η => ⟨fun hη => ?_, fun hη => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := hs' η (hγ.succ.1 _ (hk'.app_mem hi) _ hη)
      have h2 := (hlt i j hi hj).2 hη
      rwa [ih _ h2 (hβ.succ.1 _ hξ _ h2) j hj rfl]
    · obtain ⟨j, hj, rfl⟩ := hs η (hβ.succ.1 _ hξ _ hη)
      have h2 := (hlt i j hi hj).1 hη
      rwa [ih _ hη (hβ.succ.1 _ hξ _ hη) j hj rfl] at h2
  have h2 : succ β = succ γ := ext fun ξ => by
    constructor
    · intro hξ
      obtain ⟨i, hi, h⟩ := hs ξ hξ
      rw [← key ξ hξ i hi h]; exact hk'.app_mem hi
    · intro hξ
      obtain ⟨i, hi, rfl⟩ := hs' ξ hξ
      rw [key _ (hk.app_mem hi) i hi rfl]; exact hk.app_mem hi
  rw [← sUnion_succ hβ.1, h2, sUnion_succ hγ.1]

/-- A function of `ω` onto `β + 1` gives a code of `β`. -/
theorem exists_ordCode (hβ : IsOrd β) {k : V} (hk : IsFunc k omega (succ β)) (hs : ∀ ξ, ξ ∈ succ β → ∃ i, i ∈ (omega : V) ∧ app k i = ξ) :
    ∃ u, u ∈ Rl V ∧ OrdCode u β := by
  obtain ⟨u, hu, h⟩ := exists_fn_of_unique (R := fun m v => ((∃ i j, i ∈ (omega : V) ∧ j ∈ (omega : V) ∧ m = pr i j ∧ app k i ⊆ app k j) ∧ v = ∅) ∨
      (¬ (∃ i j, i ∈ (omega : V) ∧ j ∈ (omega : V) ∧ m = pr i j ∧ app k i ⊆ app k j) ∧ v = succ ∅)) (omega : V)
    (fun m _ => by
      by_cases h : ∃ i j, i ∈ (omega : V) ∧ j ∈ (omega : V) ∧ m = pr i j ∧ app k i ⊆ app k j
      · exact ⟨_, .inl ⟨h, rfl⟩⟩
      · exact ⟨_, .inr ⟨h, rfl⟩⟩)
    (by
      rintro j - v w (⟨h1, rfl⟩ | ⟨h1, rfl⟩) (⟨h2, rfl⟩ | ⟨h2, rfl⟩)
      · rfl
      · exact (h2 h1).elim
      · exact (h1 h2).elim
      · rfl)
  refine ⟨u, mem_Rl.2 (hu.isFunc fun m hm => ?_), hβ, k, hk, hs, fun i j hi hj => ?_⟩
  · rcases h m hm with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
    · exact empty_mem_omega
    · exact succ_mem_omega empty_mem_omega
  · rcases h _ (pr_mem hi hj) with ⟨⟨i', j', hi', hj', h1, h2⟩, h3⟩ | ⟨h1, h3⟩
    · obtain ⟨rfl, rfl⟩ := pr_inj hi hj hi' hj' h1
      exact iff_of_true h3 h2
    · exact iff_of_false (h3 ▸ succ_ne_empty _) fun h2 => h1 ⟨i, j, hi, hj, rfl, h2⟩

end Codes

/-- A code of `β` is a code of `β` in every outer model. -/
theorem EndEmb.ordCode {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {u β : W} (h : OrdCode u β) :
    OrdCode (e u) (e β) := by
  obtain ⟨hβ, k, hk, hs, h⟩ := h
  refine ⟨e.isOrd_iff.2 hβ, e k, by rw [← e.map_omega, ← e.map_succ]; exact e.isFunc_iff.2 hk, fun ξ hξ => ?_, fun i j hi hj => ?_⟩
  · rw [← e.map_succ] at hξ
    obtain ⟨ξ, hξ', rfl⟩ := e.mem_map.1 hξ
    obtain ⟨i, hi, rfl⟩ := hs ξ hξ'
    exact ⟨e i, e.mem_omega_iff.2 hi, (e.map_app k i).symm⟩
  · obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
    obtain ⟨j, hj', rfl⟩ := e.exists_omega hj
    rw [← e.map_pr, ← e.map_app, ← e.map_app, ← e.map_app, ← e.map_empty, e.eq_iff, e.subset_iff]
    exact h i j hi' hj'

/-! ### Two trees at the same ordinal -/

section Compare

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {a x u u' z z' v m R S Y S' Y' y Z : V}

/-- The tuple `⟨a, x, u, z⟩` of a number and three reals. -/
noncomputable def tp4 (a x u z : V) : V := mk a (jn x (jn u z))

@[defn] protected theorem DT.tp4 {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DT fun c => tp4 (f c) (g c) (h c) (k c) := by
  unfold SetModel.tp4; prove_def

theorem tp4_mem (ha : a ∈ (omega : V)) (hx : x ∈ Rl V) (hu : u ∈ Rl V) (hz : z ∈ Rl V) : tp4 a x u z ∈ Rl V := mk_mem ha (jn_mem hx (jn_mem hu hz))

theorem tp4_parts (ha : a ∈ (omega : V)) (hx : x ∈ Rl V) (hu : u ∈ Rl V) (hz : z ∈ Rl V) :
    evn (tp4 a x u z) = cstR a ∧ evn (odd (tp4 a x u z)) = x ∧ evn (odd (odd (tp4 a x u z))) = u ∧ odd (odd (odd (tp4 a x u z))) = z := by
  have h1 := jn_mem hu hz
  have h2 := jn_mem hx h1
  rw [tp4, evn_mk ha h2, odd_mk ha h2, evn_jn hx h1, odd_jn hx h1, evn_jn hu hz, odd_jn hu hz]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem tp4_inj {x' u' z' : V} (ha : a ∈ (omega : V)) (hx : x ∈ Rl V) (hu : u ∈ Rl V) (hz : z ∈ Rl V) (hx' : x' ∈ Rl V) (hu' : u' ∈ Rl V) (hz' : z' ∈ Rl V)
    (h : tp4 a x u z = tp4 a x' u' z') : x = x' ∧ u = u' ∧ z = z' := by
  obtain ⟨-, h1, h2, h3⟩ := tp4_parts ha hx hu hz
  obtain ⟨-, h1', h2', h3'⟩ := tp4_parts ha hx' hu' hz'
  exact ⟨by rw [← h1, h, h1'], by rw [← h2, h, h2'], by rw [← h3, h, h3']⟩

theorem eq_tp4 (hv : v ∈ Rl V) (h : evn v = cstR a) : v = tp4 a (evn (odd v)) (evn (odd (odd v))) (odd (odd (odd v))) := by
  rw [tp4, SetModel.mk, jn_evn_odd (odd_mem (odd_mem hv)), jn_evn_odd (odd_mem hv), ← h, jn_evn_odd hv]

/-- There are a real `x` and reals `u`, `u'` of the same length such that `⟨a, x, u, z⟩ ∈ p[S]` and `⟨a, x, u', z'⟩ ∈ p[S']` for reals `z`, `z'` with `(z(m), z'(m)) ∈ R`. -/
def Cmp (a R m S Y S' Y' : V) : Prop := ∃ x u u' z z', (x ∈ Rl V ∧ u ∈ Rl V ∧ u' ∈ Rl V ∧ z ∈ Rl V ∧ z' ∈ Rl V) ∧ SameLen u u' ∧
  opair (app z m) (app z' m) ∈ R ∧ tp4 a x u z ∈ proj S Y ∧ tp4 a x u' z' ∈ proj S' Y'

@[defn] protected theorem DP.cmp {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆)
    (h₇ : DT f₇) : DP fun c => Cmp (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.Cmp; prove_def

/-- The conditions with the numbers `i`, `j` on the sequence `y` of the attempts to build tuples `v = ⟨a, x, u, z⟩` and `v' = ⟨a, x, u', z'⟩`, functions `f` and `f'` that compare `u` with
`u'`, and branches of `S` over `v` and of `S'` over `v'`. -/
def CmpC (a R m S S' i j y : V) : Prop :=
  (opair (rst (evn (evn (fsq y))) i) (rst (fsq (snq y)) i) ∈ S ∧ opair (rst (odd (evn (fsq y))) i) (rst (snq (snq y)) i) ∈ S') ∧
  ((app (evn (evn (evn (fsq y)))) i = a ∧ app (evn (odd (evn (fsq y)))) i = a) ∧
    app (evn (odd (evn (evn (fsq y))))) i = app (evn (odd (odd (evn (fsq y))))) i) ∧
  ((app (evn (odd (odd (evn (evn (fsq y)))))) (pr i j) = ∅ ↔
      app (evn (odd (odd (odd (evn (fsq y)))))) (pr (app (evn (odd (fsq y))) i) (app (evn (odd (fsq y))) j)) = ∅) ∧
    app (evn (odd (odd (odd (evn (fsq y)))))) (pr i (app (evn (odd (fsq y))) (app (odd (odd (fsq y))) i))) = ∅ ∧
    app (evn (odd (odd (odd (evn (fsq y)))))) (pr (app (evn (odd (fsq y))) (app (odd (odd (fsq y))) i)) i) = ∅) ∧
  opair (app (odd (odd (odd (evn (evn (fsq y)))))) m) (app (odd (odd (odd (odd (evn (fsq y)))))) m) ∈ R

theorem cmp_iff_exists_seq (ha : a ∈ (omega : V)) : Cmp a R m S Y S' Y' ↔
    ∃ y, IsFunc y omega (prod omega (prod Y Y')) ∧ ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → CmpC a R m S S' i j y := by
  constructor
  · rintro ⟨x, u, u', z, z', ⟨hx, hu, hu', hz, hz'⟩, ⟨f, f', hf, hf', h1⟩, h2, h3, h4⟩
    obtain ⟨hv, b, hb, h3⟩ := mem_proj.1 h3
    obtain ⟨hv', b', hb', h4⟩ := mem_proj.1 h4
    have hv := mem_Rl.2 hv
    have hv' := mem_Rl.2 hv'
    obtain ⟨t, ht, rfl, rfl⟩ := exists_zip hb hb'
    obtain ⟨y, hy, h5, rfl⟩ := exists_zip (mem_Rl.1 (jn_mem (jn_mem hv hv') (jn_mem hf hf'))) ht
    refine ⟨y, hy, fun i j hi hj => ?_⟩
    obtain ⟨p1, p2, p3, p4⟩ := tp4_parts ha hx hu hz
    obtain ⟨p1', p2', p3', p4'⟩ := tp4_parts ha hx hu' hz'
    rw [CmpC, h5, evn_jn (jn_mem hv hv') (jn_mem hf hf'), odd_jn (jn_mem hv hv') (jn_mem hf hf'), evn_jn hv hv', odd_jn hv hv', evn_jn hf hf', odd_jn hf hf', p1, p2, p3, p4,
      p1', p2', p3', p4', app_cstR hi]
    exact ⟨⟨h3 i hi, h4 i hi⟩, ⟨⟨rfl, rfl⟩, rfl⟩, h1 i j hi hj, h2⟩
  · rintro ⟨y, hy, h⟩
    have h0 := empty_mem_omega (V := V)
    have hw := mem_Rl.2 (isFunc_fsq hy)
    have hv := evn_mem (evn_mem hw)
    have hv' := odd_mem (evn_mem hw)
    have hb := isFunc_snq hy
    have hc : ∀ {v}, v ∈ Rl V → (∀ i, i ∈ (omega : V) → app (evn v) i = a) → evn v = cstR a := fun hv h =>
      Rl_ext (evn_mem hv) (cstR_mem ha) fun i hi => by rw [h i hi, app_cstR hi]
    have h1 := eq_tp4 hv (hc hv fun i hi => (h i i hi hi).2.1.1.1)
    have h2 := eq_tp4 hv' (hc hv' fun i hi => (h i i hi hi).2.1.1.2)
    have h3 : evn (odd (odd (evn (fsq y)))) = evn (odd (evn (evn (fsq y)))) := Rl_ext (evn_mem (odd_mem hv')) (evn_mem (odd_mem hv)) fun i hi => (h i i hi hi).2.1.2.symm
    rw [h3] at h2
    refine ⟨evn (odd (evn (evn (fsq y)))), evn (odd (odd (evn (evn (fsq y))))), evn (odd (odd (odd (evn (fsq y))))), odd (odd (odd (evn (evn (fsq y))))),
      odd (odd (odd (odd (evn (fsq y))))), ⟨evn_mem (odd_mem hv), evn_mem (odd_mem (odd_mem hv)), evn_mem (odd_mem (odd_mem hv')), odd_mem (odd_mem (odd_mem hv)),
      odd_mem (odd_mem (odd_mem hv'))⟩, ⟨evn (odd (fsq y)), odd (odd (fsq y)), evn_mem (odd_mem hw), odd_mem (odd_mem hw), fun i j hi hj => (h i j hi hj).2.2.1⟩,
      (h _ _ h0 h0).2.2.2, ?_, ?_⟩
    · rw [← h1]; exact mem_proj.2 ⟨mem_Rl.1 hv, _, isFunc_fsq hb, fun i hi => (h i i hi hi).1.1⟩
    · rw [← h2]; exact mem_proj.2 ⟨mem_Rl.1 hv', _, isFunc_snq hb, fun i hi => (h i i hi hi).1.2⟩

theorem forall_omega₂_iff {P : V → V → Prop} :
    (∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → P i j) ↔ ∀ c, c ∈ prod (omega : V) omega → P (pfst c) (psnd c) := by
  constructor
  · intro h c hc
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_prod.1 hc
    rw [pfst_opair, psnd_opair]; exact h i j hi hj
  · intro h i j hi hj
    have := h _ (opair_mem_prod.2 ⟨hi, hj⟩)
    rwa [pfst_opair, psnd_opair] at this

/-- Each of the conditions depends on finitely many terms. -/
theorem locAt_cmpC {A B i j : V} (hy : IsFunc y omega (prod omega (prod A B))) (hm : m ∈ (omega : V)) (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) :
    LocAt (prod omega (prod A B)) y (CmpC a R m S S' i j) := by
  let Z : V := prod omega (prod A B)
  have hE : ∀ {g : V → V}, (∀ k, k ∈ (omega : V) → LocAt Z y fun y => app (g y) k) → ∀ k, k ∈ (omega : V) → LocAt Z y fun y => app (evn (g y)) k :=
    fun h k hk => (h _ (dbl_mem hk)).congr hy fun y _ => app_evn hk
  have hO : ∀ {g : V → V}, (∀ k, k ∈ (omega : V) → LocAt Z y fun y => app (g y) k) → ∀ k, k ∈ (omega : V) → LocAt Z y fun y => app (odd (g y)) k :=
    fun h k hk => (h _ (succ_mem_omega (dbl_mem hk))).congr hy fun y _ => app_odd hk
  have hw : ∀ k, k ∈ (omega : V) → LocAt Z y fun y => app (fsq y) k := fun k hk => ((LocAt.val hy hk).map pfst).congr hy fun y hy => app_fsq hy hk
  have hb : ∀ k, k ∈ (omega : V) → LocAt Z y fun y => app (fsq (snq y)) k := fun k hk => ((LocAt.val hy hk).map fun t => pfst (psnd t)).congr hy fun y hy => by
    rw [app_fsq (isFunc_snq hy) hk, app_snq hy hk]
  have hb' : ∀ k, k ∈ (omega : V) → LocAt Z y fun y => app (snq (snq y)) k := fun k hk => ((LocAt.val hy hk).map fun t => psnd (psnd t)).congr hy fun y hy => by
    rw [app_snq (isFunc_snq hy) hk, app_snq hy hk]
  have hR : ∀ y, IsFunc y omega Z → fsq y ∈ Rl V := fun y hy => mem_Rl.2 (isFunc_fsq hy)
  have hf := mem_Rl.1 (evn_mem (odd_mem (hR y hy)))
  have hf' := mem_Rl.1 (odd_mem (odd_mem (hR y hy)))
  have hv := hE (hE hw)
  have hv' := hO (hE hw)
  have hF := hE (hO hw)
  have hF' := hO (hO hw)
  have hU := hE (hO (hO hv'))
  have hff := LocAt.app hF (hF' i hi) (hf'.app_mem hi)
  have hffm := hf.app_mem (hf'.app_mem hi)
  refine LocAt.map₂ (LocAt.map₂ ?_ ?_ And) (LocAt.map₂ (LocAt.map₂ ?_ ?_ And) (LocAt.map₂ (LocAt.map₂ ?_ ?_ And) ?_ And) And) And
  · exact (LocAt.rst hv hy (fun y hy => ⟨_, mem_Rl.1 (evn_mem (evn_mem (hR y hy)))⟩) hi).map₂ (LocAt.rst hb hy (fun y hy => ⟨_, isFunc_fsq (isFunc_snq hy)⟩) hi)
      fun s t => opair s t ∈ S
  · exact (LocAt.rst hv' hy (fun y hy => ⟨_, mem_Rl.1 (odd_mem (evn_mem (hR y hy)))⟩) hi).map₂ (LocAt.rst hb' hy (fun y hy => ⟨_, isFunc_snq (isFunc_snq hy)⟩) hi)
      fun s t => opair s t ∈ S'
  · exact (hE hv i hi).map₂ (hE hv' i hi) fun s t => s = a ∧ t = a
  · exact (hE (hO hv) i hi).map₂ (hE (hO hv') i hi) Eq
  · exact (hE (hO (hO hv)) _ (pr_mem hi hj)).map₂ (LocAt.app hU ((hF i hi).map₂ (hF j hj) pr) (pr_mem (hf.app_mem hi) (hf.app_mem hj))) fun s t => s = ∅ ↔ t = ∅
  · exact (LocAt.app hU (hff.map (pr i)) (pr_mem hi hffm)).map₂ (LocAt.app hU (hff.map fun t => pr t i) (pr_mem hffm hi)) fun s t => s = ∅ ∧ t = ∅
  · exact (hO (hO (hO hv)) m hm).map₂ (hO (hO (hO hv')) m hm) fun s t => opair s t ∈ R

end Compare

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {a x u z m R S Y S' Y' : W}

theorem map_tp4 (ha : a ∈ (omega : W)) (hx : x ∈ Rl W) (hu : u ∈ Rl W) (hz : z ∈ Rl W) : e (tp4 a x u z) = tp4 (e a) (e x) (e u) (e z) := by
  rw [tp4, e.map_mk ha (jn_mem hx (jn_mem hu hz)), e.map_jn hx (jn_mem hu hz), e.map_jn hu hz]; rfl

/-- **The comparison of two trees is absolute** between models of ZF. -/
theorem cmp_iff (ha : a ∈ (omega : W)) (hm : m ∈ (omega : W)) (hY : WellOrderable Y) (hY' : WellOrderable Y') :
    Cmp (e a) (e R) (e m) (e S) (e Y) (e S') (e Y') ↔ Cmp a R m S Y S' Y' := by
  have hZ : WellOrderable (prod omega (prod Y Y')) := (WellOrderable.of_ord isOrd_omega).prod (hY.prod hY')
  have heZ : e (prod omega (prod Y Y')) = prod omega (prod (e Y) (e Y')) := by rw [e.map_prod, e.map_prod, e.map_omega]
  have h := e.exists_seq_iff (Z := prod omega (prod Y Y')) (I := prod omega omega) hZ (Q := fun c y => CmpC a R m S S' (pfst c) (psnd c) y)
    (Q' := fun c y => CmpC (e a) (e R) (e m) (e S) (e S') (pfst c) (psnd c) y) (by unfold CmpC; prove_def)
    (fun c y hc hy => by
      have h1 := isFunc_snq hy
      simp only [CmpC, ← e.map_fsq hy, ← e.map_snq hy, ← e.map_fsq h1, ← e.map_snq h1, ← e.map_evn, ← e.map_odd, ← e.map_pfst, ← e.map_psnd, ← e.map_rst, ← e.map_app, ← e.map_pr,
        ← e.map_opair, ← e.map_empty, e.mem_iff, e.eq_iff])
    (fun c y hc hy => by
      obtain ⟨i, j, hi, hj, rfl⟩ := mem_prod.1 hc
      have hi' := e.mem_omega_iff.2 hi
      have hj' := e.mem_omega_iff.2 hj
      rw [heZ] at hy ⊢
      simp only [e.map_opair, pfst_opair, psnd_opair]
      exact locAt_cmpC hy (e.mem_omega_iff.2 hm) hi' hj')
  rw [cmp_iff_exists_seq (e.mem_omega_iff.2 ha), cmp_iff_exists_seq ha]
  simp only [forall_omega₂_iff]
  rw [heZ, e.map_prod, e.map_omega] at h
  exact h

end EndEmb

section Accepts

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {a x u z z' β S Y S' Y' : V}

/-- The relation `≠` on `ω`. -/
noncomputable def neR : V := sep (prod omega omega) fun p => pfst p ≠ psnd p

@[defn] protected theorem DT.neR : DT fun _ : Fin n → V => (neR : V) := by unfold SetModel.neR; prove_def

theorem opair_mem_neR {i j : V} : opair i j ∈ (neR : V) ↔ (i ∈ (omega : V) ∧ j ∈ (omega : V)) ∧ i ≠ j := by rw [neR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

/-- The trees `S` and `S'` clash: for some real `x` and codes `u`, `u'` of the same length there are different reals `z`, `z'` with `⟨a, x, u, z⟩ ∈ p[S]` and `⟨a, x, u', z'⟩ ∈ p[S']`. -/
def Clash (a S Y S' Y' : V) : Prop := ∃ m, m ∈ (omega : V) ∧ Cmp a neR m S Y S' Y'

@[defn] protected theorem DP.clash {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => Clash (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.Clash; prove_def

/-- The real `z` is accepted by the tree `S` on `ω × Y` at `(x, β)`: `⟨a, x, u, z⟩ ∈ p[S]` for some code `u` of `β`. -/
def Accepts (a S Y x β z : V) : Prop := z ∈ Rl V ∧ ∃ u, u ∈ Rl V ∧ OrdCode u β ∧ tp4 a x u z ∈ proj S Y

@[defn] protected theorem DP.accepts {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => Accepts (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.Accepts; prove_def

theorem clash_iff : Clash a S Y S' Y' ↔ ∃ x u u' z z', (x ∈ Rl V ∧ u ∈ Rl V ∧ u' ∈ Rl V ∧ z ∈ Rl V ∧ z' ∈ Rl V) ∧ SameLen u u' ∧ z ≠ z' ∧
    tp4 a x u z ∈ proj S Y ∧ tp4 a x u' z' ∈ proj S' Y' := by
  constructor
  · rintro ⟨m, -, x, u, u', z, z', h1, h2, h3, h4⟩
    exact ⟨x, u, u', z, z', h1, h2, fun h => (opair_mem_neR.1 h3).2 (by rw [h]), h4⟩
  · rintro ⟨x, u, u', z, z', h1, h2, h3, h4⟩
    obtain ⟨m, hm, h5⟩ : ∃ m, m ∈ (omega : V) ∧ app z m ≠ app z' m := by
      by_contra hcon
      push Not at hcon
      exact h3 (Rl_ext h1.2.2.2.1 h1.2.2.2.2 hcon)
    exact ⟨m, hm, x, u, u', z, z', h1, h2, opair_mem_neR.2 ⟨⟨(mem_Rl.1 h1.2.2.2.1).app_mem hm, (mem_Rl.1 h1.2.2.2.2).app_mem hm⟩, h5⟩, h4⟩

/-- **Uniqueness of the accepted real**: if the trees do not clash, then a real accepted by `S` at `(x, β)` is the only real accepted by `S'` at `(x, β)`. -/
theorem Accepts.eq (h : ¬ Clash a S Y S' Y') (hx : x ∈ Rl V) (hz : Accepts a S Y x β z) (hz' : Accepts a S' Y' x β z') : z = z' := by
  obtain ⟨hz, u, hu, h1, h2⟩ := hz
  obtain ⟨hz', u', hu', h1', h2'⟩ := hz'
  exact by_contra fun h3 => h (clash_iff.2 ⟨x, u, u', z, z', ⟨hx, hu, hu', hz, hz'⟩, h1.sameLen h1', h3, h2, h2'⟩)

/-- If the tuples `⟨a, x, u, z⟩` in `p[S]` are given by codes `u` of ordinals and by functions `β ↦ z_β(x)`, then `S` does not clash with itself. -/
theorem not_clash_of_seq {Ξ : V} (h : ∀ x u z, x ∈ Rl V → u ∈ Rl V → z ∈ Rl V → tp4 a x u z ∈ proj S Y → ∃ β, OrdCode u β ∧ z = app (app Ξ x) β) :
    ¬ Clash a S Y S Y := fun hc => by
  obtain ⟨x, u, u', z, z', ⟨hx, hu, hu', hz, hz'⟩, h1, h2, h3, h4⟩ := clash_iff.1 hc
  obtain ⟨β, h5, rfl⟩ := h x u z hx hu hz h3
  obtain ⟨γ, h6, rfl⟩ := h x u' z' hx hu' hz' h4
  exact h2 (by rw [h5.unique (h6.of_sameLen h1)])

/-- The tree on `ω × 1` with the only branch `v`. -/
noncomputable def sglT (v : V) : V := iniTree (succ ∅) fun k s _ => rst v (succ k) = s

theorem isTreeOn_sglT (v : V) : IsTreeOn (sglT v) (succ ∅) := isTreeOn_iniTree (by prove_def)

theorem mem_proj_sglT {v w : V} (hv : v ∈ Rl V) : w ∈ proj (sglT v) (succ ∅) ↔ w = v := by
  rw [sglT, mem_proj_iniTree_iff (by prove_def)]
  constructor
  · rintro ⟨hw, -, -, h⟩
    refine Rl_ext (mem_Rl.2 hw) hv fun k hk => (app_eq_of_rst (mem_Rl.2 hw) hv hk (h k hk)).symm
  · rintro rfl
    exact ⟨mem_Rl.1 hv, cstR ∅, (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact mem_succ.2 (.inr rfl), fun _ _ => rfl⟩

end Accepts

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {a x z β S Y S' Y' : W}

theorem map_neR : e (neR : W) = (neR : U) := by
  rw [neR, e.map_sep (P' := fun p => pfst p ≠ psnd p) fun p _ => by rw [← e.map_pfst, ← e.map_psnd, Ne, e.eq_iff], e.map_prod, e.map_omega]; rfl

/-- **Absoluteness of a clash of two trees.** -/
theorem clash_iff (ha : a ∈ (omega : W)) (hY : WellOrderable Y) (hY' : WellOrderable Y') : Clash (e a) (e S) (e Y) (e S') (e Y') ↔ Clash a S Y S' Y' := by
  rw [Clash, Clash, ← e.map_omega, e.exists_mem]
  exact exists_congr fun m => and_congr_right fun hm => by rw [← e.map_neR, e.cmp_iff ha hm hY hY']

/-- An accepted real is accepted in every outer model. -/
theorem accepts (ha : a ∈ (omega : W)) (hx : x ∈ Rl W) (hS : IsTreeOn S Y) (hY : WellOrderable Y) (h : Accepts a S Y x β z) :
    Accepts (e a) (e S) (e Y) (e x) (e β) (e z) := by
  obtain ⟨hz, u, hu, h1, h2⟩ := h
  exact ⟨e.mem_Rl_iff.2 hz, e u, e.mem_Rl_iff.2 hu, e.ordCode h1, by rw [← e.map_tp4 ha hx hu hz]; exact (e.mem_proj_iff_of_ord hS hY).2 h2⟩

theorem mem_proj_sglT {v : W} {w : U} (hv : v ∈ Rl W) : w ∈ proj (e (sglT v)) (e (succ ∅)) ↔ w = e v := by
  rw [sglT, e.mem_proj_iniTree_iff (by prove_def)]
  constructor
  · rintro ⟨hw, y, hy, h⟩
    refine Rl_ext (mem_Rl.2 hw) (e.mem_Rl_iff.2 hv) fun k hk => (app_eq_of_rst (mem_Rl.2 hw) (e.mem_Rl_iff.2 hv) hk ?_).symm
    obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
    obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hw hk'
    obtain ⟨t, ht, ht'⟩ := e.exists_rst hy hk'
    rw [← e.map_succ, ← hs', ← h k s t hk' hs ht hs' ht', e.map_rst]
  · rintro rfl
    refine ⟨mem_Rl.1 (e.mem_Rl_iff.2 hv), cstR ∅, (isFn_lam _).isFunc fun k hk => ?_, fun k s t _ _ _ hs _ => e.eq_iff.1 ?_⟩
    · rw [app_lam hk, ← e.map_empty, e.mem_iff]; exact mem_succ.2 (.inr rfl)
    · rw [hs, e.map_rst]

/-- If a real is accepted in an outer model at `(x, β)`, and `β` has a code in the smaller model, then the smaller model has an accepted real with a given digit in common with it. -/
theorem exists_accepts (ha : a ∈ (omega : W)) (hx : x ∈ Rl W) (hY : WellOrderable Y) {u₀ i : W} (hu₀ : u₀ ∈ Rl W) (h₀ : OrdCode u₀ β)
    (hi : i ∈ (omega : W)) {z : U} (h : Accepts (e a) (e S) (e Y) (e x) (e β) z) : ∃ z₀, Accepts a S Y x β z₀ ∧ e (app z₀ i) = app z (e i) := by
  obtain ⟨hz, u, hu, h1, h2⟩ := h
  obtain ⟨m, hm, hm'⟩ := e.exists_omega ((mem_Rl.1 hz).app_mem (e.mem_omega_iff.2 hi))
  let D : W := sep (prod omega omega) fun p => pfst p = psnd p
  have hD : ∀ j k, opair j k ∈ D ↔ (j ∈ (omega : W) ∧ k ∈ (omega : W)) ∧ j = k := fun j k => by rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  have hc := cstR_mem hm
  have hv := tp4_mem ha hx hu₀ hc
  have h3 : Cmp (e a) (e D) (e i) (e S) (e Y) (e (sglT (tp4 a x u₀ (cstR m)))) (e (succ ∅)) :=
    ⟨e x, u, e u₀, z, e (cstR m), ⟨e.mem_Rl_iff.2 hx, hu, e.mem_Rl_iff.2 hu₀, hz, e.mem_Rl_iff.2 hc⟩, h1.sameLen (e.ordCode h₀), by
      rw [← e.map_app, app_cstR hi, hm', ← e.map_opair, e.mem_iff]; exact (hD m m).2 ⟨⟨hm, hm⟩, rfl⟩, h2, by
      rw [e.mem_proj_sglT hv, e.map_tp4 ha hx hu₀ hc]⟩
  obtain ⟨x', u', u₁, z₀, z₁, ⟨hx', hu', hu₁, hz₀, hz₁⟩, h4, h5, h6, h7⟩ :=
    (e.cmp_iff ha hi hY (.of_ord isOrd_empty.succ)).1 h3
  obtain ⟨rfl, rfl, rfl⟩ := tp4_inj ha hx' hu₁ hz₁ hx hu₀ hc ((SetModel.mem_proj_sglT hv).1 h7)
  refine ⟨z₀, ⟨hz₀, u', hu', h₀.of_sameLen h4, h6⟩, ?_⟩
  rw [((hD _ _).1 h5).2, app_cstR hi, hm']

end EndEmb

/-! ### The collapse by finite sequences -/

section Collapse

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Z : V}

/-- The order of extension on the finite sequences of elements of `Z`. -/
noncomputable def sqR (Z : V) : V := sep (prod (FinSeq Z) (FinSeq Z)) fun z => psnd z ⊆ pfst z

@[defn] protected theorem DT.sqR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => sqR (f c) := by unfold SetModel.sqR; prove_def

theorem le_sqR {q p : V} : Le (FinSeq Z) (sqR Z) q p ↔ q ∈ FinSeq Z ∧ p ∈ FinSeq Z ∧ p ⊆ q := by
  rw [Le, sqR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact ⟨fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ⟨h1, h2⟩, h3⟩⟩

/-- The forcing notion `Col(ω, Z)`: the finite sequences of elements of `Z`, ordered by extension. -/
noncomputable def seqCol (Z : V) : ForcingNotion V where
  P := FinSeq Z
  R := sqR Z
  isPoset := ⟨⟨∅, empty_mem_FinSeq Z⟩, fun p hp => le_sqR.2 ⟨hp, hp, Subset.refl _⟩, fun p q r h h' => by
    obtain ⟨h1, -, h2⟩ := le_sqR.1 h
    obtain ⟨-, h3, h4⟩ := le_sqR.1 h'
    exact le_sqR.2 ⟨h1, h3, fun x hx => h2 x (h4 x hx)⟩⟩

/-- A generic filter for `Col(ω, Z)` gives a function of `ω` onto `Z`, which extends the conditions in the filter. -/
theorem Generic.exists_onto (G : Generic (seqCol Z)) (hZ : ∃ z, z ∈ Z) : ∃ k : G.Ext, IsFunc k omega (G.chkEmb Z) ∧
    (∀ ξ, ξ ∈ G.chkEmb Z → ∃ i, i ∈ (omega : G.Ext) ∧ app k i = ξ) ∧ ∀ p, p ∈ G → ∀ i, i ∈ dom p → app k (G.chkEmb i) = G.chkEmb (app p i) := by
  let i := G.chkEmb
  have hG : ∀ {p}, p ∈ G → dom p ∈ (omega : V) ∧ IsFunc p (dom p) Z := fun hp => mem_FinSeq_dom (G.mem_P hp)
  have hmem : ∀ {j z : G.Ext}, opair j z ∈ sUnion G.gen ↔ ∃ p, p ∈ G ∧ ∃ j' z', opair j' z' ∈ p ∧ j = i j' ∧ z = i z' := fun {j z} => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hw
      exact ⟨p, hp, i.opair_mem.1 h⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨i p, G.mem_gen.2 ⟨p, hp, rfl⟩, i.opair_mem.2 h⟩
  -- two conditions agree
  have hagree : ∀ {p q j a b}, p ∈ G → q ∈ G → opair j a ∈ p → opair j b ∈ q → a = b := fun hp hq h h' => by
    obtain ⟨r, hr, h1, h2⟩ := G.dir hp hq
    have h3 := (le_sqR.1 h1).2.2 _ h
    have h4 := (le_sqR.1 h2).2.2 _ h'
    have h5 := (opair_mem_prod.1 ((hG hr).2.1 _ h3)).1
    exact (((hG hr).2.opair_mem_iff h5).1 h3).trans (((hG hr).2.opair_mem_iff h5).1 h4).symm
  -- the numbers in the domains of the conditions
  have hdom : ∀ j, j ∈ (omega : V) → ∃ p, p ∈ G ∧ j ∈ dom p := fun j hj => by
    refine omega_induction (P := fun j => ∀ q, q ∈ FinSeq Z → ∃ r, r ∈ FinSeq Z ∧ q ⊆ r ∧ j ∈ dom r) (by prove_def) (fun q hq => ?_) (fun j hj ih q hq => ?_) hj |>
      fun h => (G.meets' (D := fun p => j ∈ dom p) (by prove_def) fun q hq => let ⟨r, h1, h2, h3⟩ := h q hq; ⟨r, le_sqR.2 ⟨h1, hq, h2⟩, h3⟩).imp fun p h => h
    · obtain ⟨z, hz⟩ := hZ
      obtain ⟨h1, h2⟩ := mem_FinSeq_dom hq
      refine ⟨snoc q z, snoc_mem_FinSeq hq hz, fun w hw => mem_union.2 (.inl hw), ?_⟩
      rw [(isFunc_snoc h2 hz).dom_eq]; exact empty_mem_succ h1
    · obtain ⟨z, hz⟩ := hZ
      obtain ⟨r, h1, h2, h3⟩ := ih q hq
      obtain ⟨h4, h5⟩ := mem_FinSeq_dom h1
      refine ⟨snoc r z, snoc_mem_FinSeq h1 hz, fun w hw => mem_union.2 (.inl (h2 w hw)), ?_⟩
      rw [(isFunc_snoc h5 hz).dom_eq, (isOrd_of_mem_omega (succ_mem_omega hj)).mem_succ_iff (isOrd_of_mem_omega h4)]
      exact succ_subset_of_mem h4 h3
  have hk : IsFunc (sUnion G.gen) omega (i Z) := by
    refine ⟨fun w hw => ?_, fun a ha => ?_⟩
    · obtain ⟨t, ht, hwt⟩ := mem_sUnion.1 hw
      obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 ht
      obtain ⟨w, hw', rfl⟩ := i.mem_map.1 hwt
      obtain ⟨h1, h2⟩ := hG hp
      obtain ⟨j, z, hj, hz, rfl⟩ := mem_prod.1 (h2.1 w hw')
      rw [i.map_opair]
      exact opair_mem_prod.2 ⟨i.mem_omega_iff.2 (mem_omega_subset h1 j hj), i.mem_iff.2 hz⟩
    · obtain ⟨j, hj, rfl⟩ := i.exists_omega ha
      obtain ⟨p, hp, hjp⟩ := hdom j hj
      refine ⟨i (app p j), hmem.2 ⟨p, hp, j, _, (hG hp).2.opair_app_mem hjp, rfl, rfl⟩, fun b hb => ?_⟩
      obtain ⟨q, hq, j', z', h1, h2, rfl⟩ := hmem.1 hb
      obtain rfl := i.eq_iff.1 h2
      exact i.eq_iff.2 (hagree hq hp h1 ((hG hp).2.opair_app_mem hjp))
  refine ⟨sUnion G.gen, hk, fun ξ hξ => ?_, fun p hp j hj => ?_⟩
  · obtain ⟨ξ, hξ', rfl⟩ := i.mem_map.1 hξ
    obtain ⟨p, hp, j, hj⟩ := G.meets' (D := fun p => ∃ j, opair j ξ ∈ p) (by prove_def) fun q hq => by
      obtain ⟨h1, h2⟩ := mem_FinSeq_dom hq
      exact ⟨snoc q ξ, le_sqR.2 ⟨snoc_mem_FinSeq hq hξ', hq, fun w hw => mem_union.2 (.inl hw)⟩, dom q, (opair_mem_snoc h2).2 (.inr ⟨rfl, rfl⟩)⟩
    have h1 := i.mem_omega_iff.2 (mem_omega_subset (hG hp).1 j (mem_dom.2 ⟨ξ, hj⟩))
    exact ⟨i j, h1, ((hk.opair_mem_iff h1).1 (hmem.2 ⟨p, hp, j, ξ, hj, rfl, rfl⟩)).symm⟩
  · have h1 := i.mem_omega_iff.2 (mem_omega_subset (hG hp).1 j hj)
    exact ((hk.opair_mem_iff h1).1 (hmem.2 ⟨p, hp, j, _, (hG hp).2.opair_app_mem hj, rfl, rfl⟩)).symm

/-- The ordinal `β` has a code in the extension by `Col(ω, β + 1)`. -/
theorem Generic.exists_ordCode {β : V} (hβ : IsOrd β) (G : Generic (seqCol (succ β))) : ∃ u : G.Ext, u ∈ Rl G.Ext ∧ OrdCode u (G.chkEmb β) := by
  obtain ⟨k, hk, hs, -⟩ := G.exists_onto ⟨β, mem_succ.2 (.inr rfl)⟩
  rw [G.chkEmb.map_succ] at hk hs
  exact SetModel.exists_ordCode (G.chkEmb.isOrd_iff.2 hβ) hk hs

end Collapse

/-! ### Generic filters over an outer model -/

section Outer

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

/-- A forcing notion of the smaller model is a forcing notion of the larger one. -/
def EndEmb.mapF (ℙ : ForcingNotion W) : ForcingNotion U := ⟨e ℙ.P, e ℙ.R, e.isPoset_iff.2 ℙ.isPoset⟩

/-- A filter that is generic over the larger model gives a filter that is generic over the smaller model. -/
def Generic.pull {ℙ : ForcingNotion W} (K : Generic (e.mapF ℙ)) : Generic ℙ where
  carrier := {p | e p ∈ K}
  mem_P h := e.mem_iff.1 (K.mem_P h)
  up h h' := K.up h (e.le_iff.2 h')
  dir h h' := by
    obtain ⟨r, hr, h1, h2⟩ := K.dir h h'
    obtain ⟨r, -, rfl⟩ := e.mem_map.1 (K.mem_P hr)
    exact ⟨r, hr, e.le_iff.1 h1, e.le_iff.1 h2⟩
  meets D hD := by
    obtain ⟨d, hd, h⟩ := K.meets (e D) fun p hp => by
      obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
      obtain ⟨d, hd, h⟩ := hD p hp'
      exact ⟨e d, e.mem_iff.2 hd, e.le_iff.2 h⟩
    obtain ⟨d, hd', rfl⟩ := e.mem_map.1 hd
    exact ⟨d, hd', h⟩

theorem Generic.mem_pull {ℙ : ForcingNotion W} {K : Generic (e.mapF ℙ)} {p : W} : p ∈ K.pull e ↔ e p ∈ K := Iff.rfl

/-- The extension of the smaller model is contained in the extension of the larger one. -/
theorem Generic.exists_pullEmb {ℙ : ForcingNotion W} (K : Generic (e.mapF ℙ)) :
    ∃ E : EndEmb (K.pull e).Ext K.Ext, ∀ x, E ((K.pull e).chkEmb x) = K.chkEmb (e x) :=
  ⟨Generic.evEmb (G := K.pull e) (K.chkEmb.comp e) (g := K.gen) fun q => by rw [EndEmb.comp_apply]; exact K.chk_mem_gen,
    fun x => Generic.evEmb_chk (G := K.pull e) (K.chkEmb.comp e) _ x⟩

end Outer

/-! ### The digits of the accepted real -/

section Uniform

variable {n : ℕ} {f g h k f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.ordCode (hf : UT f) (hg : UT g) : UP fun A c => OrdCode (f A c) (g A c) := by unfold SetModel.OrdCode; prove_up

@[defnu] protected theorem UP.sameLen (hf : UT f) (hg : UT g) : UP fun A c => SameLen (f A c) (g A c) := by unfold SetModel.SameLen; prove_up

@[defnu] protected theorem UT.tp4 (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) : UT fun A c => tp4 (f A c) (g A c) (h A c) (k A c) := by
  unfold SetModel.tp4; prove_up

@[defnu] protected theorem UP.clash (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => Clash (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.Clash Cmp neR; prove_up

@[defnu] protected theorem UP.accepts (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UP fun A c => Accepts (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by unfold SetModel.Accepts; prove_up

theorem UP.exists_accepts_digit : UP.{u} fun _ (c : Fin 7 → _) => ∃ z, Accepts (c 0) (c 1) (c 2) (c 3) (c 4) z ∧ app z (c 5) = c 6 := by prove_up

/-- A formula that says that some accepted real has a given digit. -/
noncomputable def accF : L.BoundedFormula Empty 7 := UP.exists_accepts_digit.{u}.choose

end Uniform

section Acc

variable {V : Type u} [L.Structure V]

section

variable [IsZF V] {n : ℕ} {a S Y x β i m : V}

/-- The condition `p` of `Col(ω, β + 1)` forces that some real accepted by `S` at `(x, β)` has the digit `m` at `i`. -/
def AccAt (a S Y x β i m p : V) : Prop := Forces (FinSeq (succ β)) (sqR (succ β)) accF.{u} p ![chk a, chk S, chk Y, chk x, chk β, chk i, chk m]

@[defn] protected theorem DP.accAt {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆)
    (h₇ : DT f₇) (h₈ : DT f₈) : DP fun c => AccAt (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by
  refine (DP.forces accF.{u} (v := ![fun c => chk (f₁ c), fun c => chk (f₂ c), fun c => chk (f₃ c), fun c => chk (f₄ c), fun c => chk (f₅ c), fun c => chk (f₆ c),
    fun c => chk (f₇ c)]) (h₅.succ.FinSeq) h₅.succ.sqR h₈ ?_).congr fun c => iff_of_eq (congrArg (Forces _ _ accF.{u} (f₈ c)) ?_)
  · intro i; fin_cases i
    · exact h₁.chk
    · exact h₂.chk
    · exact h₃.chk
    · exact h₄.chk
    · exact h₅.chk
    · exact h₆.chk
    · exact h₇.chk
  · ext i; fin_cases i <;> rfl

@[defnu] protected theorem UP.accAt {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) (h₇ : UT f₇) (h₈ : UT f₈) :
    UP fun A c => AccAt (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) (f₈ A c) := by
  refine (UP.forces accF.{u} (v := ![fun A c => chk (f₁ A c), fun A c => chk (f₂ A c), fun A c => chk (f₃ A c), fun A c => chk (f₄ A c), fun A c => chk (f₅ A c),
    fun A c => chk (f₆ A c), fun A c => chk (f₇ A c)]) (f := fun A c => FinSeq (succ (f₅ A c))) (g := fun A c => sqR (succ (f₅ A c))) (by prove_up)
    (by unfold SetModel.sqR; prove_up) h₈ ?_).congr fun A c => iff_of_eq (congrArg (Forces _ _ accF.{u} (f₈ A c)) ?_)
  · intro i; fin_cases i
    · exact h₁.chk
    · exact h₂.chk
    · exact h₃.chk
    · exact h₄.chk
    · exact h₅.chk
    · exact h₆.chk
    · exact h₇.chk
  · ext i; fin_cases i <;> rfl

/-- The forcing notion `Col(ω, β + 1)` forces that some real accepted by `S` at `(x, β)` has the digit `m` at `i`. -/
def Acc (a S Y x β i m : V) : Prop := ∀ p, p ∈ FinSeq (succ β) → AccAt a S Y x β i m p

@[defn] protected theorem DP.acc {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆)
    (h₇ : DT f₇) : DP fun c => Acc (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.Acc; prove_def

/-- One formula defines `Acc` in all models of ZF. -/
@[defnu] protected theorem UP.acc {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅)
    (h₆ : UT f₆) (h₇ : UT f₇) : UP fun A c => Acc (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) := by unfold SetModel.Acc; prove_up

/-- The truth lemma for the statement about the accepted reals. -/
theorem exists_accepts_iff (G : Generic (seqCol (succ β))) :
    (∃ z, Accepts (G.chkEmb a) (G.chkEmb S) (G.chkEmb Y) (G.chkEmb x) (G.chkEmb β) z ∧ app z (G.chkEmb i) = G.chkEmb m) ↔
      ∃ p, p ∈ G ∧ AccAt a S Y x β i m p := by
  have h1 := G.realize_iff accF.{u} ![chk a, chk S, chk Y, chk x, chk β, chk i, chk m]
  rw [show (fun j => G.val ((![chk a, chk S, chk Y, chk x, chk β, chk i, chk m] : Fin 7 → V) j)) =
      ![G.chkEmb a, G.chkEmb S, G.chkEmb Y, G.chkEmb x, G.chkEmb β, G.chkEmb i, G.chkEmb m] from by funext j; fin_cases j <;> rfl] at h1
  exact (UP.exists_accepts_digit.{u}.choose_spec ⟨G.Ext⟩ ![G.chkEmb a, G.chkEmb S, G.chkEmb Y, G.chkEmb x, G.chkEmb β, G.chkEmb i, G.chkEmb m]).trans h1

end

end Acc

namespace EndEmb

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] [Countable U] (e : EndEmb W U) {a S Y x β : W}

/-- **The digits of an accepted real are definable in the smaller model.** Let `S` be a tree that does not clash with itself. If the real `z` of an outer model is accepted by `S` at
`(x, β)`, then its digits are given by the statement `Acc` of the smaller model. -/
theorem app_eq_iff_acc (ha : a ∈ (omega : W)) (hx : x ∈ Rl W) (hβ : IsOrd β) (hS : IsTreeOn S Y) (hY : WellOrderable Y) (hc : ¬ Clash a S Y S Y) {z : U}
    (hz : Accepts (e a) (e S) (e Y) (e x) (e β) z) {i m : W} (hi : i ∈ (omega : W)) : app z (e i) = e m ↔ Acc a S Y x β i m := by
  have hP := (seqCol (succ β)).isPoset
  -- a filter that is generic over the larger model, and its restriction
  have key : ∀ q, q ∈ FinSeq (succ β) → ∃ G : Generic (seqCol (succ β)), q ∈ G ∧ ∃ (U' : Type u) (_ : L.Structure U') (_ : IsZF U') (E : EndEmb G.Ext U') (E' : EndEmb U U'),
      ∀ w, E (G.chkEmb w) = E' (e w) := fun q hq => by
    obtain ⟨K, hK⟩ := exists_generic (e.mapF (seqCol (succ β))) (p := e q) (e.mem_iff.2 hq)
    obtain ⟨E, hE⟩ := K.exists_pullEmb e
    exact ⟨K.pull e, hK, K.Ext, inferInstance, inferInstance, E, K.chkEmb, hE⟩
  have hz' : ∀ {U' : Type u} [L.Structure U'] [IsZF U'] (E' : EndEmb U U'), Accepts (E' (e a)) (E' (e S)) (E' (e Y)) (E' (e x)) (E' (e β)) (E' z) := fun E' =>
    E'.accepts (e.mem_omega_iff.2 ha) (e.mem_Rl_iff.2 hx) (e.isTreeOn hS) (hY.map e) hz
  constructor
  · intro h p hp
    refine Forces.of_dense hP hp fun q hq => ?_
    obtain ⟨G, hG, U', _, _, E, E', hE⟩ := key q hq.1
    obtain ⟨u₀, hu₀, h₀⟩ := G.exists_ordCode hβ
    have h1 := hz' E'
    simp only [← hE] at h1
    obtain ⟨z₀, h2, h3⟩ := E.exists_accepts (G.chkEmb.mem_omega_iff.2 ha) (G.chkEmb.mem_Rl_iff.2 hx) (hY.map G.chkEmb) hu₀ h₀ (G.chkEmb.mem_omega_iff.2 hi) h1
    rw [hE, ← E'.map_app, h, ← hE, E.eq_iff] at h3
    obtain ⟨r, hr, h4⟩ := (exists_accepts_iff G).1 ⟨z₀, h2, h3⟩
    obtain ⟨s, -, h5, h6⟩ := G.dir hG hr
    exact ⟨s, h5, h4.mono hP h6⟩
  · intro h
    obtain ⟨G, -, U', _, _, E, E', hE⟩ := key ∅ (empty_mem_FinSeq _)
    obtain ⟨p, hp⟩ := G.exists_mem
    obtain ⟨z₀, h1, h2⟩ := (exists_accepts_iff G).2 ⟨p, hp, h p (G.mem_P hp)⟩
    have h3 := E.accepts (G.chkEmb.mem_omega_iff.2 ha) (G.chkEmb.mem_Rl_iff.2 hx) (G.chkEmb.isTreeOn hS) (hY.map G.chkEmb) h1
    simp only [hE] at h3
    have h4 : ¬ Clash (E' (e a)) (E' (e S)) (E' (e Y)) (E' (e S)) (E' (e Y)) := by
      rwa [E'.clash_iff (e.mem_omega_iff.2 ha) (hY.map e) (hY.map e), e.clash_iff ha hY hY]
    have h5 := (hz' E').eq h4 (E'.mem_Rl_iff.2 (e.mem_Rl_iff.2 hx)) h3
    refine E'.eq_iff.1 ?_
    rw [E'.map_app, h5, ← hE, ← E.map_app, h2, hE]

/-- **An accepted real belongs to the smaller model**, if the tree does not clash with itself. -/
theorem exists_eq_of_accepts (ha : a ∈ (omega : W)) (hx : x ∈ Rl W) (hβ : IsOrd β) (hS : IsTreeOn S Y) (hY : WellOrderable Y) (hc : ¬ Clash a S Y S Y) {z : U}
    (hz : Accepts (e a) (e S) (e Y) (e x) (e β) z) : ∃ z₀, z₀ ∈ Rl W ∧ z = e z₀ ∧ ∀ i m, i ∈ (omega : W) → (app z₀ i = m ↔ Acc a S Y x β i m) := by
  have h := fun {i m : W} (hi : i ∈ (omega : W)) => e.app_eq_iff_acc ha hx hβ hS hY hc hz (m := m) hi
  have hzf := mem_Rl.1 hz.1
  obtain ⟨z₀, hz₀, h1⟩ := exists_fn_of_unique (R := fun i m => Acc a S Y x β i m) (omega : W) (fun i hi => by
    obtain ⟨m, -, hm⟩ := e.exists_omega (hzf.app_mem (e.mem_omega_iff.2 hi))
    exact ⟨m, (h hi).1 hm⟩) fun i hi m m' hm hm' => e.eq_iff.1 (((h hi).2 hm).symm.trans ((h hi).2 hm'))
  have h2 : ∀ i, i ∈ (omega : W) → app z (e i) = e (app z₀ i) := fun i hi => (h hi).2 (h1 i hi)
  have hz₁ : z₀ ∈ Rl W := mem_Rl.2 (hz₀.isFunc fun i hi => e.mem_omega_iff.1 (h2 i hi ▸ hzf.app_mem (e.mem_omega_iff.2 hi)))
  refine ⟨z₀, hz₁, Rl_ext hz.1 (e.mem_Rl_iff.2 hz₁) fun k hk => ?_, fun i m hi => by rw [← h hi, h2 i hi, e.eq_iff]⟩
  obtain ⟨i, hi, rfl⟩ := e.exists_omega hk
  rw [h2 i hi, e.map_app]

omit [Countable U] in
/-- A real that is accepted in an outer model is the only real accepted in any further outer model. -/
theorem accepts_unique {U' : Type u} [L.Structure U'] [IsZF U'] (e' : EndEmb U U') (ha : a ∈ (omega : W)) (hx : x ∈ Rl W) (hS : IsTreeOn S Y) (hY : WellOrderable Y)
    (hc : ¬ Clash a S Y S Y) {z : U} (hz : Accepts (e a) (e S) (e Y) (e x) (e β) z) {z' : U'}
    (hz' : Accepts (e' (e a)) (e' (e S)) (e' (e Y)) (e' (e x)) (e' (e β)) z') : z' = e' z := by
  have h := e'.accepts (e.mem_omega_iff.2 ha) (e.mem_Rl_iff.2 hx) (e.isTreeOn hS) (hY.map e) hz
  refine hz'.eq ?_ (e'.mem_Rl_iff.2 (e.mem_Rl_iff.2 hx)) h
  rwa [e'.clash_iff (e.mem_omega_iff.2 ha) (hY.map e) (hY.map e), e.clash_iff ha hY hY]

end EndEmb

/-- Trees on `ω × Y` are absolute between a model and an outer model. -/
theorem EndEmb.isTreeOn_iff {W : Type u} {U : Type*} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {T Y : W} : IsTreeOn (e T) (e Y) ↔ IsTreeOn T Y := by
  refine ⟨fun h => ⟨fun z hz => ?_, fun s t n h1 hn => ?_⟩, e.isTreeOn⟩
  · obtain ⟨n, hn, s, t, hs, ht, h1⟩ := h.1 _ (e.mem_iff.2 hz)
    obtain ⟨s, t, rfl, rfl, rfl⟩ := e.opair_eq h1
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    exact ⟨n, hn', s, t, e.isFunc_iff.1 (by rwa [e.map_omega]), e.isFunc_iff.1 ht, rfl⟩
  · have h2 := h.2 (e s) (e t) (e n) (by rw [← e.map_opair]; exact e.mem_iff.2 h1) (e.mem_omega_iff.2 hn)
    rwa [← e.map_rst, ← e.map_rst, ← e.map_opair, e.mem_iff] at h2

end SetModel
