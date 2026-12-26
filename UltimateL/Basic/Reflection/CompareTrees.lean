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

## References

* J. R. Steel, *The derived model theorem*, Section 7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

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

end SetModel
