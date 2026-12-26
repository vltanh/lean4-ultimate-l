module

public import UltimateL.Basic.Suslin.SmallTrees

/-!
# A scale on a Suslin set with Suslin relations

Let `S : SuslinTop V` be a largest class of Suslin sets, `δ = S.δ`, and let `R` be a tree on `ω × δ`.

* `tsc_lsc`: the semiscale `tsc T l` of a tree is a scale: its norms are lower semicontinuous.
* `treeSc R δ`: the tree of the sequences `⟨α⟩ ⌢ t`, where `t` is a sequence of elements of `α` in the tree `R`. If `δ` is regular and uncountable, it has the same projection as `R` (`proj_treeSc`),
  because a branch of `R` is bounded below `δ`. The first value of the leftmost branch of `treeSc R δ` over `x` is the least `α` such that `x` is in the projection of the part of `R` below `α`.
* `SuslinTop.exists_scale`: the scale of `treeSc R δ` on the projection of `R` has relations `x ≤ₘ y`, `x <ₘ y` that are Suslin, uniformly in `m`. Each relation is a union of length `δ` of the
  corresponding relations for the parts of the tree below `γ < δ` (`tsc_le_iff_exists`), and these are Suslin and co-Suslin.

## References

* Y. N. Moschovakis, *Descriptive set theory*, Sections 4C, 4E.
* A. S. Kechris, *AD and projective ordinals*, Cabal Seminar.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Lower semicontinuity -/

/-- **The norms of a tree are lower semicontinuous.** -/
theorem tsc_lsc {T l s x m : V} (hl : IsOrd l) (hm : m ∈ (omega : V)) (hs : IsFunc s omega (proj T l)) (hx : x ∈ Rl V) (hsx : ConvR s x)
    (hc : ∀ m, m ∈ (omega : V) → EvConst (app (tsc T l) m) s) :
    ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → app (app (tsc T l) m) x ⊆ app (app (tsc T l) m) (app s i) := by
  -- the leftmost branches converge to a branch `b` over `x`
  let N : V → V := fun m => lst fun N => N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → app (app (tsc T l) m) (app s i) = app (app (tsc T l) m) (app s N)
  have hN : ∀ m, m ∈ (omega : V) → N m ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N m ⊆ i → rst (lmb T l (app s i)) (succ m) = rst (lmb T l (app s (N m))) (succ m) := fun m hm => by
    obtain ⟨K, hK, h1⟩ := hc m hm
    obtain ⟨-, ⟨h2, h3⟩, -⟩ := lst_spec (P := fun N => N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → app (app (tsc T l) m) (app s i) = app (app (tsc T l) m) (app s N))
      (isOrd_of_mem_omega hK) ⟨hK, h1⟩
    exact ⟨h2, fun i hi hNi => (tsc_eq_iff hl hm (hs.app_mem hi) (hs.app_mem h2)).1 (h3 i hi hNi)⟩
  have hbr : ∀ {i}, i ∈ (omega : V) → IsBranch T l (app s i) (lmb T l (app s i)) := fun hi => (isLeftmost_lmb hl (hs.app_mem hi)).1
  let b : V := lam omega fun m => app (lmb T l (app s (N m))) m
  have hb : IsFunc b omega l := (isFn_lam _).isFunc fun m hm => by rw [app_lam hm]; exact (hbr (hN m hm).1).1.app_mem hm
  have hbi : ∀ m i, m ∈ (omega : V) → i ∈ (omega : V) → N m ⊆ i → app (lmb T l (app s i)) m = app b m := fun m i hm hi h => by
    have h1 := mem_omega_subset (succ_mem_omega hm)
    have h2 : m ∈ succ m := mem_succ.2 (.inr rfl)
    rw [app_lam hm, ← (hbr hi).1.app_rst h1 h2, (hN m hm).2 i hi h, (hbr (hN m hm).1).1.app_rst h1 h2]
  -- one index is large for the first `k` places
  have hM : ∀ k, k ∈ (omega : V) → ∃ M, M ∈ (omega : V) ∧ ∀ j, j ∈ k → ∀ i, i ∈ (omega : V) → M ⊆ i → app (app s i) j = app x j ∧ app (lmb T l (app s i)) j = app b j := fun k hk => by
    refine omega_induction (P := fun k => ∃ M, M ∈ (omega : V) ∧ ∀ j, j ∈ k → ∀ i, i ∈ (omega : V) → M ⊆ i → app (app s i) j = app x j ∧ app (lmb T l (app s i)) j = app b j)
      (by prove_def) ⟨∅, empty_mem_omega, fun j hj => (notMem_empty j hj).elim⟩ (fun k hk ⟨M, hM, ih⟩ => ?_) hk
    obtain ⟨K, hK, h2⟩ := hsx k hk
    obtain ⟨M', hM', h3, h4⟩ := exists_omega_max hM hK
    obtain ⟨M'', hM'', h5, h6⟩ := exists_omega_max hM' (hN k hk).1
    refine ⟨M'', hM'', fun j hj i hi hMi => ?_⟩
    rcases mem_succ.1 hj with hj | rfl
    · exact ih j hj i hi (Subset.trans h3 (Subset.trans h5 hMi))
    · exact ⟨h2 i hi (Subset.trans ((isOrd_of_mem_omega hM').1 _ h4) (Subset.trans h5 hMi)), hbi _ i hk hi (Subset.trans ((isOrd_of_mem_omega hM'').1 _ h6) hMi)⟩
  have hbx : IsBranch T l x b := ⟨hb, fun k hk => by
    obtain ⟨M, hM, h1⟩ := hM k hk
    have h2 := mem_omega_subset hk
    have h3 := (hbr hM).2 k hk
    rwa [((mem_Rl.1 (mem_Rl.2 (mem_proj.1 (hs.app_mem hM)).1)).rst h2).ext ((mem_Rl.1 hx).rst h2) fun j hj => by
        rw [(mem_proj.1 (hs.app_mem hM)).1.app_rst h2 hj, (mem_Rl.1 hx).app_rst h2 hj, (h1 j hj M hM (Subset.refl _)).1],
      ((hbr hM).1.rst h2).ext (hb.rst h2) fun j hj => by rw [(hbr hM).1.app_rst h2 hj, hb.app_rst h2 hj, (h1 j hj M hM (Subset.refl _)).2]] at h3⟩
  have hxp : x ∈ proj T l := mem_proj.2 ⟨mem_Rl.1 hx, b, hbx⟩
  have hL := isLeftmost_lmb hl hxp
  obtain ⟨M, hMω, h1⟩ := hM _ (succ_mem_omega hm)
  refine ⟨M, hMω, fun i hi hMi => ?_⟩
  rw [← (isOrd_tsc hl hm (hs.app_mem hi)).not_mem_iff (isOrd_tsc hl hm hxp), tsc_mem_iff hl hm (hs.app_mem hi) hxp]
  rintro ⟨k, hk, h2, h3⟩
  have hkω := mem_omega_subset (succ_mem_omega hm) k hk
  have hkm : k ⊆ succ m := (isOrd_of_mem_omega (succ_mem_omega hm)).1 _ hk
  rw [(h1 k hk i hi hMi).2] at h3
  refine mem_irrefl _ (hL.2 b hbx k hkω ?_ _ h3)
  rw [← h2]
  have h4 := mem_omega_subset hkω
  exact ((hbr hi).1.rst h4).ext (hb.rst h4) fun j hj => by rw [(hbr hi).1.app_rst h4 hj, hb.app_rst h4 hj, (h1 j (hkm j hj) i hi hMi).2]

/-! ### The tree with bounds -/

section ScT

/-- The tree of the sequences `⟨α⟩ ⌢ t`, `t` a sequence of elements of `α` in the tree `R`. -/
noncomputable def treeSc (R δ : V) : V := iniTree δ fun k s t => (∀ i, i ∈ k → app t (succ i) ∈ app t ∅) ∧ opair (rst s k) (lam k fun i => app t (succ i)) ∈ R

@[defn] protected theorem DT.treeSc {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => treeSc (f c) (g c) := by unfold SetModel.treeSc; prove_def

variable {R δ γ m x y : V}

theorem isTreeOn_treeSc : IsTreeOn (treeSc R δ) δ := isTreeOn_iniTree (by prove_def)

theorem mem_proj_treeSc : x ∈ proj (treeSc R δ) δ ↔ IsFunc x omega omega ∧ ∃ b, IsFunc b omega δ ∧ (∀ i, i ∈ (omega : V) → app b (succ i) ∈ app b ∅) ∧
    ∀ k, k ∈ (omega : V) → opair (rst x k) (lam k fun i => app b (succ i)) ∈ R := by
  rw [treeSc, mem_proj_iniTree_iff (by prove_def)]
  refine and_congr_right fun hx => exists_congr fun b => and_congr_right fun hb => ?_
  have h0 : ∀ {k : V}, k ∈ (omega : V) → ∅ ∈ succ k := fun hk => empty_mem_succ hk
  have h1 : ∀ {k : V}, k ∈ (omega : V) → ∀ {j}, j ∈ succ k → app (rst b (succ k)) j = app b j := fun hk j hj => hb.app_rst (mem_omega_subset (succ_mem_omega hk)) hj
  have h2 : ∀ {k : V}, k ∈ (omega : V) → ∀ {i}, i ∈ k → succ i ∈ succ k := fun hk i hi =>
    ((isOrd_of_mem_omega (succ_mem_omega (mem_omega_subset hk i hi))).mem_succ_iff (isOrd_of_mem_omega hk)).2 (succ_subset_of_mem hk hi)
  have h3 : ∀ {k : V}, k ∈ (omega : V) → (lam k fun i => app (rst b (succ k)) (succ i)) = lam k fun i => app b (succ i) := fun hk =>
    (isFn_lam _).ext (isFn_lam _) fun i hi => by rw [app_lam hi, app_lam hi, h1 hk (h2 hk hi)]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun k hk => ?_⟩
    · have hi' := succ_mem_omega hi
      have h4 := (h _ hi').1 i (mem_succ.2 (.inr rfl))
      rwa [h1 hi' (h2 hi' (mem_succ.2 (.inr rfl))), h1 hi' (h0 hi')] at h4
    · have h4 := (h k hk).2
      rwa [rst_rst fun z hz => mem_succ.2 (.inl hz), h3 hk] at h4
  · rintro ⟨h4, h5⟩ k hk
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [h1 hk (h2 hk hi), h1 hk (h0 hk)]; exact h4 i (mem_omega_subset hk i hi)
    · rw [rst_rst fun z hz => mem_succ.2 (.inl hz), h3 hk]; exact h5 k hk

/-- **The tree with bounds has the same projection**, for a regular uncountable `δ`. -/
theorem proj_treeSc (hδ : IsReg δ) (hω : omega ∈ δ) : proj (treeSc R δ) δ = proj R δ := SetModel.ext fun x => by
  rw [mem_proj_treeSc, mem_proj]
  refine and_congr_right fun hx => ⟨?_, ?_⟩
  · rintro ⟨b, hb, -, h1⟩
    have h2 : IsFunc (lam omega fun i => app b (succ i)) omega δ := (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hb.app_mem (succ_mem_omega hi)
    refine ⟨_, h2, fun k hk => ?_⟩
    have hk' := mem_omega_subset hk
    rw [show rst (lam omega fun i => app b (succ i)) k = lam k fun i => app b (succ i) from
      (h2.rst hk').isFn.ext (isFn_lam _) fun i hi => by rw [h2.app_rst hk' hi, app_lam hi, app_lam (hk' i hi)]]
    exact h1 k hk
  · rintro ⟨b, hb, h1⟩
    classical
    obtain ⟨β, hβ, h2⟩ := hδ.exists_bound hω (S := omega) (.refl _) (F := app b) fun i hi => hb.app_mem hi
    have h3 : ∀ i, i ∈ (omega : V) → app (lam omega fun j => if j = ∅ then β else app b (sUnion j)) (succ i) = app b i := fun i hi => by
      rw [app_lam (succ_mem_omega hi), ite_eq_right (succ_ne_empty i), sUnion_succ (isOrd_of_mem_omega hi).1]
    have h4 : app (lam omega fun j => if j = ∅ then β else app b (sUnion j)) ∅ = β := by rw [app_lam empty_mem_omega, ite_eq_left rfl]
    refine ⟨lam omega fun j => if j = ∅ then β else app b (sUnion j), (isFn_lam _).isFunc fun j hj => ?_, fun i hi => by rw [h3 i hi, h4]; exact h2 i hi, fun k hk => ?_⟩
    · rw [app_lam hj]
      split_ifs with h5
      · exact hβ
      · exact hb.app_mem (sUnion_mem_omega hj)
    · have hk' := mem_omega_subset hk
      rw [show (lam k fun i => app (lam omega fun j => if j = ∅ then β else app b (sUnion j)) (succ i)) = rst b k from
        (isFn_lam _).ext (hb.rst hk').isFn fun i hi => by rw [hb.app_rst hk' hi, app_lam hi, h3 i (hk' i hi)]]
      exact h1 k hk

/-- The values of a branch of the tree with bounds are at most the first value. -/
theorem branch_treeSc_subset {b i : V} (hδ : IsOrd δ) (hb : IsBranch (treeSc R δ) δ x b) (hi : i ∈ (omega : V)) : app b i ⊆ app b ∅ := by
  have h1 := succ_mem_omega hi
  have h2 := hb.2 _ (succ_mem_omega h1)
  rw [treeSc, mem_iniTree (by prove_def)] at h2
  obtain ⟨m, hm, s, t, -, ht, h3, h4⟩ := h2
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
  have h5 := mem_omega_subset (succ_mem_omega h1)
  obtain rfl : m = succ (succ i) := ht.dom_eq.symm.trans (hb.1.rst h5).dom_eq
  by_cases h6 : i = ∅
  · rw [h6]; exact Subset.refl _
  obtain ⟨j, hj, rfl⟩ := (omega_cases hi).resolve_left h6
  have h7 := (h4 _ (mem_succ.2 (.inr rfl))).1 j (mem_succ.2 (.inl (mem_succ.2 (.inr rfl))))
  rw [rst_rst (Subset.refl _), hb.1.app_rst h5 (mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))), hb.1.app_rst h5 (empty_mem_succ h1)] at h7
  exact (hδ.mem (hb.1.app_mem empty_mem_omega)).1 _ h7

/-- A real is in the projection of the part of the tree below `γ` if and only if the first value of its leftmost branch is in `γ`, and then the leftmost branches are the same. -/
theorem mem_proj_trT_treeSc (hδ : IsOrd δ) (hγ : γ ∈ δ) : (x ∈ proj (trT (treeSc R δ) γ) γ ↔ x ∈ proj (treeSc R δ) δ ∧ app (lmb (treeSc R δ) δ x) ∅ ∈ γ) ∧
    (x ∈ proj (trT (treeSc R δ) γ) γ → lmb (trT (treeSc R δ) γ) γ x = lmb (treeSc R δ) δ x) := by
  have hγo := hδ.mem hγ
  have hγs := hδ.1 _ hγ
  have hT : IsTreeOn (treeSc R δ) δ := isTreeOn_treeSc
  have h1 : ∀ {b}, IsBranch (trT (treeSc R δ) γ) γ x b → IsBranch (treeSc R δ) δ x b := fun hb =>
    ⟨hb.1.isFn.isFunc fun i hi => hγs _ (hb.1.app_mem hi), fun k hk => (opair_mem_trT.1 (hb.2 k hk)).1⟩
  have h2 : ∀ {b}, IsBranch (treeSc R δ) δ x b → app b ∅ ∈ γ → IsBranch (trT (treeSc R δ) γ) γ x b := fun hb h0 => by
    have h3 : IsFunc _ omega γ := hb.1.isFn.isFunc fun i hi => (hδ.mem (hb.1.app_mem hi)).mem_of_subset_of_mem hγo (branch_treeSc_subset hδ hb hi) h0
    exact ⟨h3, fun k hk => opair_mem_trT.2 ⟨hb.2 k hk, mem_FinSeq.2 ⟨k, hk, h3.rst (mem_omega_subset hk)⟩⟩⟩
  have h3 : x ∈ proj (trT (treeSc R δ) γ) γ → x ∈ proj (treeSc R δ) δ ∧ app (lmb (treeSc R δ) δ x) ∅ ∈ γ := fun hx => by
    obtain ⟨hxω, b, hb⟩ := mem_proj.1 hx
    have hx' : x ∈ proj (treeSc R δ) δ := mem_proj.2 ⟨hxω, _, h1 hb⟩
    have hL := isLeftmost_lmb hδ hx'
    exact ⟨hx', (hδ.mem (hL.1.1.app_mem empty_mem_omega)).mem_of_subset_of_mem hγo (hL.2 b (h1 hb) ∅ empty_mem_omega (by rw [rst_empty, rst_empty])) (hb.1.app_mem empty_mem_omega)⟩
  refine ⟨⟨h3, fun ⟨hx, h0⟩ => mem_proj.2 ⟨(mem_proj.1 hx).1, _, h2 (isLeftmost_lmb hδ hx).1 h0⟩⟩, fun hx => ?_⟩
  obtain ⟨hx', h0⟩ := h3 hx
  have hL := isLeftmost_lmb hδ hx'
  exact (IsLeftmost.eq_lmb ⟨h2 hL.1 h0, fun y' hy' n hn h => hL.2 y' (h1 hy') n hn h⟩).symm

/-- The scale of the part of the tree below `γ` is ordered as the scale of the tree. -/
theorem tsc_trT_treeSc_iff (hδ : IsOrd δ) (hγ : γ ∈ δ) (hm : m ∈ (omega : V)) (hx : x ∈ proj (trT (treeSc R δ) γ) γ) (hy : y ∈ proj (trT (treeSc R δ) γ) γ) :
    app (app (tsc (trT (treeSc R δ) γ) γ) m) x ∈ app (app (tsc (trT (treeSc R δ) γ) γ) m) y ↔ app (app (tsc (treeSc R δ) δ) m) x ∈ app (app (tsc (treeSc R δ) δ) m) y := by
  have h1 := fun z => mem_proj_trT_treeSc (R := R) (x := z) hδ hγ
  rw [tsc_mem_iff (hδ.mem hγ) hm hx hy, tsc_mem_iff hδ hm ((h1 x).1.1 hx).1 ((h1 y).1.1 hy).1, (h1 x).2 hx, (h1 y).2 hy]

/-- A real over which the leftmost branch starts below `γ` is before a real over which it does not. -/
theorem tsc_mem_of_notMem (hδ : IsOrd δ) (hγ : γ ∈ δ) (hm : m ∈ (omega : V)) (hx : x ∈ proj (trT (treeSc R δ) γ) γ) (hy : y ∈ proj (treeSc R δ) δ)
    (hy' : y ∉ proj (trT (treeSc R δ) γ) γ) : app (app (tsc (treeSc R δ) δ) m) x ∈ app (app (tsc (treeSc R δ) δ) m) y := by
  obtain ⟨hx', h1⟩ := (mem_proj_trT_treeSc hδ hγ).1.1 hx
  have h2 : app (lmb (treeSc R δ) δ y) ∅ ∉ γ := fun h => hy' ((mem_proj_trT_treeSc hδ hγ).1.2 ⟨hy, h⟩)
  have h3 := hδ.mem ((isLeftmost_lmb hδ hy).1.1.app_mem empty_mem_omega)
  rw [tsc_mem_iff hδ hm hx' hy]
  exact ⟨∅, empty_mem_succ hm, by rw [rst_empty, rst_empty], (h3.not_mem_iff (hδ.mem hγ)).1 h2 _ h1⟩

/-- Two reals in the projection are in the projection of the part of the tree below some `γ`. -/
theorem exists_mem_proj_trT (hδ : IsLim δ) (hx : x ∈ proj (treeSc R δ) δ) (hy : y ∈ proj (treeSc R δ) δ) :
    ∃ γ, γ ∈ δ ∧ x ∈ proj (trT (treeSc R δ) γ) γ ∧ y ∈ proj (trT (treeSc R δ) γ) γ := by
  have h1 := (isLeftmost_lmb hδ.1 hx).1.1.app_mem empty_mem_omega
  have h2 := (isLeftmost_lmb hδ.1 hy).1.1.app_mem empty_mem_omega
  have key : ∀ {a b : V}, a ∈ δ → b ∈ δ → ∃ γ, γ ∈ δ ∧ a ∈ γ ∧ b ∈ γ := fun {a b} ha hb => by
    have hb' := (hδ.1.mem hb).succ
    rcases (hδ.1.mem ha).mem_or_subset (hδ.1.mem hb) with h | h
    · exact ⟨_, hδ.2.2 b hb, mem_succ.2 (.inl h), mem_succ.2 (.inr rfl)⟩
    · exact ⟨_, hδ.2.2 a ha, mem_succ.2 (.inr rfl), ((hδ.1.mem hb).mem_succ_iff (hδ.1.mem ha)).2 h⟩
  obtain ⟨γ, hγ, h3, h4⟩ := key h1 h2
  exact ⟨γ, hγ, (mem_proj_trT_treeSc hδ.1 hγ).1.2 ⟨hx, h3⟩, (mem_proj_trT_treeSc hδ.1 hγ).1.2 ⟨hy, h4⟩⟩

/-- **The strict relation of the scale is the union of the relations for the parts of the tree.** -/
theorem tsc_lt_iff_exists (hδ : IsLim δ) (hm : m ∈ (omega : V)) :
    x ∈ proj (treeSc R δ) δ ∧ (y ∉ proj (treeSc R δ) δ ∨ app (app (tsc (treeSc R δ) δ) m) x ∈ app (app (tsc (treeSc R δ) δ) m) y) ↔
      ∃ γ, γ ∈ δ ∧ x ∈ proj (trT (treeSc R δ) γ) γ ∧ (y ∉ proj (trT (treeSc R δ) γ) γ ∨ app (app (tsc (trT (treeSc R δ) γ) γ) m) x ∈ app (app (tsc (trT (treeSc R δ) γ) γ) m) y) := by
  constructor
  · rintro ⟨hx, h⟩
    by_cases hy : y ∈ proj (treeSc R δ) δ
    · obtain ⟨γ, hγ, hx', hy'⟩ := exists_mem_proj_trT hδ hx hy
      exact ⟨γ, hγ, hx', .inr ((tsc_trT_treeSc_iff hδ.1 hγ hm hx' hy').2 (h.resolve_left fun h1 => h1 hy))⟩
    · obtain ⟨γ, hγ, hx', -⟩ := exists_mem_proj_trT hδ hx hx
      exact ⟨γ, hγ, hx', .inl fun h1 => hy ((mem_proj_trT_treeSc hδ.1 hγ).1.1 h1).1⟩
  · rintro ⟨γ, hγ, hx, h⟩
    refine ⟨((mem_proj_trT_treeSc hδ.1 hγ).1.1 hx).1, ?_⟩
    by_cases hy : y ∈ proj (treeSc R δ) δ
    · by_cases hy' : y ∈ proj (trT (treeSc R δ) γ) γ
      · exact .inr ((tsc_trT_treeSc_iff hδ.1 hγ hm hx hy').1 (h.resolve_left fun h1 => h1 hy'))
      · exact .inr (tsc_mem_of_notMem hδ.1 hγ hm hx hy hy')
    · exact .inl hy

/-- **The relation of the scale is the union of the relations for the parts of the tree.** -/
theorem tsc_le_iff_exists (hδ : IsLim δ) (hm : m ∈ (omega : V)) :
    x ∈ proj (treeSc R δ) δ ∧ (y ∉ proj (treeSc R δ) δ ∨ app (app (tsc (treeSc R δ) δ) m) x ⊆ app (app (tsc (treeSc R δ) δ) m) y) ↔
      ∃ γ, γ ∈ δ ∧ x ∈ proj (trT (treeSc R δ) γ) γ ∧ (y ∉ proj (trT (treeSc R δ) γ) γ ∨ app (app (tsc (trT (treeSc R δ) γ) γ) m) x ⊆ app (app (tsc (trT (treeSc R δ) γ) γ) m) y) := by
  have key : ∀ {γ}, γ ∈ δ → x ∈ proj (trT (treeSc R δ) γ) γ → y ∈ proj (trT (treeSc R δ) γ) γ →
      (app (app (tsc (trT (treeSc R δ) γ) γ) m) x ⊆ app (app (tsc (trT (treeSc R δ) γ) γ) m) y ↔ app (app (tsc (treeSc R δ) δ) m) x ⊆ app (app (tsc (treeSc R δ) δ) m) y) := fun {γ} hγ hx hy => by
    have hγo := hδ.1.mem hγ
    rw [← (isOrd_tsc hγo hm hy).not_mem_iff (isOrd_tsc hγo hm hx), tsc_trT_treeSc_iff hδ.1 hγ hm hy hx,
      (isOrd_tsc hδ.1 hm ((mem_proj_trT_treeSc hδ.1 hγ).1.1 hy).1).not_mem_iff (isOrd_tsc hδ.1 hm ((mem_proj_trT_treeSc hδ.1 hγ).1.1 hx).1)]
  constructor
  · rintro ⟨hx, h⟩
    by_cases hy : y ∈ proj (treeSc R δ) δ
    · obtain ⟨γ, hγ, hx', hy'⟩ := exists_mem_proj_trT hδ hx hy
      exact ⟨γ, hγ, hx', .inr ((key hγ hx' hy').2 (h.resolve_left fun h1 => h1 hy))⟩
    · obtain ⟨γ, hγ, hx', -⟩ := exists_mem_proj_trT hδ hx hx
      exact ⟨γ, hγ, hx', .inl fun h1 => hy ((mem_proj_trT_treeSc hδ.1 hγ).1.1 h1).1⟩
  · rintro ⟨γ, hγ, hx, h⟩
    refine ⟨((mem_proj_trT_treeSc hδ.1 hγ).1.1 hx).1, ?_⟩
    by_cases hy : y ∈ proj (treeSc R δ) δ
    · by_cases hy' : y ∈ proj (trT (treeSc R δ) γ) γ
      · exact .inr ((key hγ hx hy').1 (h.resolve_left fun h1 => h1 hy'))
      · exact .inr ((isOrd_tsc hδ.1 hm hy).1 _ (tsc_mem_of_notMem hδ.1 hγ hm hx hy hy'))
    · exact .inl hy

end ScT

/-! ### The relations of the scale -/

namespace SuslinTop

variable (S : SuslinTop V)

/-- **A scale with Suslin relations.** The projection of a tree on `ω × δ` is the projection of a tree `T` on `ω × δ` such that the relations `x ≤ₘ y` and `x <ₘ y` of the scale of `T` are
Suslin, uniformly in `m`. For `γ < δ` the set of the reals over which the leftmost branch of `T` starts below `γ` is in `Λ`. -/
theorem exists_scale {R : V} : ∃ T, IsTreeOn T S.δ ∧ proj T S.δ = proj R S.δ ∧
    InP (susC V) (fun w => evn (odd w) ∈ proj T S.δ ∧ (odd (odd w) ∉ proj T S.δ ∨ app (app (tsc T S.δ) (tg w)) (evn (odd w)) ⊆ app (app (tsc T S.δ) (tg w)) (odd (odd w)))) ∧
    InP (susC V) (fun w => evn (odd w) ∈ proj T S.δ ∧ (odd (odd w) ∉ proj T S.δ ∨ app (app (tsc T S.δ) (tg w)) (evn (odd w)) ∈ app (app (tsc T S.δ) (tg w)) (odd (odd w)))) ∧
    ∀ γ, γ ∈ S.δ → InP (scsC V) fun x => x ∈ proj T S.δ ∧ app (lmb T S.δ x) ∅ ∈ γ := by
  have hΛ := S.isSdPtCl
  have hΓ := S.ptCl
  have hδ := S.reg.1
  have hT : IsTreeOn (treeSc R S.δ) S.δ := isTreeOn_treeSc
  have h1 : ∀ {P : V → V → Prop}, (DP fun c : Fin 2 → V => P (c 0) (c 1)) → (∀ m, m ∈ (omega : V) → InP (susC V) (P m)) → InP (susC V) fun w => P (tg w) (odd w) := fun {P} hP h => by
    have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => hP.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
    refine (S.ex_sus (I := omega) (P := fun m w => tg w = m ∧ P m (odd w)) (leC_of_subset (hδ.1.1 _ S.unc)) fun m hm =>
      hΓ.and (hΓ.relN (R := fun k => k = m) (hΓ.inN_tg hΓ.inR_id)) (hΓ.comp (h m hm) (hΓ.inR_odd hΓ.inR_id))).congr fun w hw => ?_
    exact ⟨fun h => ⟨_, tg_mem hw, rfl, h⟩, fun ⟨m, _, h2, h3⟩ => h2 ▸ h3⟩
  refine ⟨treeSc R S.δ, hT, proj_treeSc S.reg S.unc, ?_, ?_, fun γ hγ => ?_⟩
  · refine h1 (P := fun m w => evn w ∈ proj (treeSc R S.δ) S.δ ∧ (odd w ∉ proj (treeSc R S.δ) S.δ ∨ app (app (tsc (treeSc R S.δ) S.δ) m) (evn w) ⊆ app (app (tsc (treeSc R S.δ) S.δ) m) (odd w)))
      (by prove_def) fun m hm => ?_
    exact (S.ex_sus (P := fun γ w => evn w ∈ proj (trT (treeSc R S.δ) γ) γ ∧ (odd w ∉ proj (trT (treeSc R S.δ) γ) γ ∨
      app (app (tsc (trT (treeSc R S.δ) γ) γ) m) (evn w) ⊆ app (app (tsc (trT (treeSc R S.δ) γ) γ) m) (odd w))) (.refl _) fun γ hγ =>
        (S.inP_tsc_le hγ (isTreeOn_trT hT) hm).sus).congr fun w _ => tsc_le_iff_exists hδ hm
  · refine h1 (P := fun m w => evn w ∈ proj (treeSc R S.δ) S.δ ∧ (odd w ∉ proj (treeSc R S.δ) S.δ ∨ app (app (tsc (treeSc R S.δ) S.δ) m) (evn w) ∈ app (app (tsc (treeSc R S.δ) S.δ) m) (odd w)))
      (by prove_def) fun m hm => ?_
    exact (S.ex_sus (P := fun γ w => evn w ∈ proj (trT (treeSc R S.δ) γ) γ ∧ (odd w ∉ proj (trT (treeSc R S.δ) γ) γ ∨
      app (app (tsc (trT (treeSc R S.δ) γ) γ) m) (evn w) ∈ app (app (tsc (trT (treeSc R S.δ) γ) γ) m) (odd w))) (.refl _) fun γ hγ =>
        (S.inP_tsc_lt hγ (isTreeOn_trT hT) hm).sus).congr fun w _ => tsc_lt_iff_exists hδ hm
  · exact (S.inP_proj hγ (isTreeOn_trT hT)).congr fun x _ => (mem_proj_trT_treeSc hδ.1 hγ).1.symm

end SuslinTop

end SetModel
