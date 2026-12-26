module

public import UltimateL.Basic.Determinacy.ConeMeasure
public import UltimateL.Basic.Determinacy.ScaleUniformization
public import UltimateL.Basic.Reflection.PrikryTrees
public import UltimateL.Basic.SetTheory.BrouwerKleene

/-!
# Trees and semiscales

`IsSus l A` says that the set of reals `A` is the projection of a tree on `ω × l`. The sets `IsSuslin` are those with `IsSus l A` for some ordinal `l`.

* Semiscales: `IsSemiscale ψ A` for a sequence `ψ` of functions from `A` to the ordinals. A limit `x` of reals `s_i ∈ A` along which each `ψ_m(s_i)` is eventually
  constant belongs to `A`. With countable choice for reals, `CCRl V`, which follows from `AD V` and from `DCon (Rl V)`, a set with a semiscale is the projection of a
  tree on the bound of the values (`IsSemiscale.eq_proj`). Conversely `tsc T l`, the ranks of the initial segments of the leftmost branches, is a semiscale on `proj T l`
  (`isSemiscale_tsc`), and its norms refine each other (`tsc_mono`).
* Closure properties with the lengths of the trees: continuous preimages (`IsSus.pre`), and for infinite `l` real quantifiers, intersections, unions, products
  (`IsSus.ex`, `IsSus.inter`, `IsSus.union`, `IsSus.prod`), and unions and intersections along a sequence of trees (`isSus_iUnion`, `isSus_iInter`). With dependent choice,
  Suslin sets are closed under countable unions and intersections (`DC.isSuslin_iUnion`, `DC.isSuslin_iInter`).
* Uniformization: `unfT T l` is the set of the pairs `jn y z ∈ proj T l` such that `jn y z` is the real given by the leftmost branch at `y` (`unfT_unif`,
  `IsSuslin.exists_unif`).

## References

* Y. N. Moschovakis, *Descriptive set theory*, Sections 2B, 4B and 4E.
* A. S. Kechris, *Classical descriptive set theory*, Sections 31 and 36.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Countable choice for reals -/

variable (V) in
/-- Countable choice for relations between numbers and reals. -/
def CCRl : Prop := ∀ R : V, (∀ n, n ∈ (omega : V) → ∃ x, x ∈ Rl V ∧ opair n x ∈ R) → ∃ f, IsFunc f omega (Rl V) ∧ ∀ n, n ∈ (omega : V) → opair n (app f n) ∈ R

theorem CCRl.exists_seq (h : CCRl V) {P : V → V → Prop} (hP : ∀ n, n ∈ (omega : V) → ∃ x, x ∈ Rl V ∧ P n x)
    (hd : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) : ∃ f, IsFunc f omega (Rl V) ∧ ∀ n, n ∈ (omega : V) → P n (app f n) := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hd hf hg
  have hm : ∀ n x, opair n x ∈ sep (prod omega (Rl V)) (fun z => P (pfst z) (psnd z)) ↔ (n ∈ (omega : V) ∧ x ∈ Rl V) ∧ P n x := fun n x => by
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  obtain ⟨f, hf, h1⟩ := h (sep (prod omega (Rl V)) fun z => P (pfst z) (psnd z)) fun n hn => by
    obtain ⟨x, hx, h1⟩ := hP n hn
    exact ⟨x, hx, (hm n x).2 ⟨⟨hn, hx⟩, h1⟩⟩
  exact ⟨f, hf, fun n hn => ((hm _ _).1 (h1 n hn)).2⟩

theorem AD.ccRl (h : AD V) : CCRl V := fun _ hR => h.exists_seq hR

theorem DCon.ccRl (h : DCon (Rl V)) : CCRl V := fun R hR => by
  obtain ⟨x₀, hx₀, h0⟩ := hR ∅ empty_mem_omega
  obtain ⟨f, hf, hf0, hf1⟩ := h.exists_seq (R := fun v w => opair (tg v) (odd v) ∈ R → tg w = succ (tg v) ∧ opair (tg w) (odd w) ∈ R) (mk_mem empty_mem_omega hx₀) fun v hv => by
    obtain ⟨x, hx, h1⟩ := hR _ (succ_mem_omega (tg_mem hv))
    exact ⟨_, mk_mem (succ_mem_omega (tg_mem hv)) hx, fun _ => by rw [tg_mk (succ_mem_omega (tg_mem hv)) hx, odd_mk (succ_mem_omega (tg_mem hv)) hx]; exact ⟨rfl, h1⟩⟩
  have h1 : ∀ n, n ∈ (omega : V) → tg (app f n) = n ∧ opair (tg (app f n)) (odd (app f n)) ∈ R := fun n hn => by
    refine omega_induction (P := fun n => tg (app f n) = n ∧ opair (tg (app f n)) (odd (app f n)) ∈ R) (by prove_def) ?_ (fun n hn ih => ?_) hn
    · rw [hf0, tg_mk empty_mem_omega hx₀, odd_mk empty_mem_omega hx₀]; exact ⟨rfl, h0⟩
    · obtain ⟨h2, h3⟩ := hf1 n hn ih.2
      exact ⟨by rw [h2, ih.1], h3⟩
  refine ⟨lam omega fun n => odd (app f n), (isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact odd_mem (hf.app_mem hn), fun n hn => ?_⟩
  have h2 := (h1 n hn).2
  rw [(h1 n hn).1] at h2
  rwa [app_lam hn]

/-! ### Semiscales -/

/-- The set `A` of reals is the projection of a tree on `ω × l`. -/
def IsSus (l A : V) : Prop := ∃ T, IsTreeOn T l ∧ A = proj T l

@[defn] protected theorem DP.isSus {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsSus (f c) (g c) := by unfold SetModel.IsSus; prove_def

/-- The values of the function `f` at the members of the sequence `s` are eventually equal. -/
def EvConst (f s : V) : Prop := ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → app f (app s i) = app f (app s N)

@[defn] protected theorem DP.evConst {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => EvConst (f c) (g c) := by unfold SetModel.EvConst; prove_def

/-- `ψ` is a semiscale on the set `A` of reals: a sequence of functions from `A` to the ordinals such that a real `x` belongs to `A` if it is the limit of a sequence in `A` for which the values
of each of the functions are eventually constant. -/
structure IsSemiscale (ψ A : V) : Prop where
  sub : A ⊆ Rl V
  isFn : ∀ m, m ∈ (omega : V) → IsFn (app ψ m) A
  isOrd : ∀ m x, m ∈ (omega : V) → x ∈ A → IsOrd (app (app ψ m) x)
  lim : ∀ s x, IsFunc s omega A → x ∈ Rl V → ConvR s x → (∀ m, m ∈ (omega : V) → EvConst (app ψ m) s) → x ∈ A

theorem isSemiscale_iff {ψ A : V} : IsSemiscale ψ A ↔ A ⊆ Rl V ∧ (∀ m, m ∈ (omega : V) → IsFn (app ψ m) A) ∧ (∀ m x, m ∈ (omega : V) → x ∈ A → IsOrd (app (app ψ m) x)) ∧
    ∀ s x, IsFunc s omega A → x ∈ Rl V → ConvR s x → (∀ m, m ∈ (omega : V) → EvConst (app ψ m) s) → x ∈ A :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

@[defn] protected theorem DP.isSemiscale {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsSemiscale (f c) (g c) := by
  simp only [isSemiscale_iff]; prove_def

section Uniform

variable {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isSus (hf : UT f) (hg : UT g) : UP fun A c => IsSus (f A c) (g A c) := by unfold SetModel.IsSus IsTreeOn proj IsBranch; prove_up

@[defnu] protected theorem UP.evConst (hf : UT f) (hg : UT g) : UP fun A c => EvConst (f A c) (g A c) := by unfold SetModel.EvConst; prove_up

@[defnu] protected theorem UP.isSemiscale (hf : UT f) (hg : UT g) : UP fun A c => IsSemiscale (f A c) (g A c) := by
  simp only [isSemiscale_iff]; unfold ConvR; prove_up

end Uniform

/-! ### The tree of a semiscale -/

/-- The tree of the initial segments of the pairs `(x, ⟨ψ_i(x) : i ∈ ω⟩)` for `x ∈ A`. -/
noncomputable def smT (ψ A l : V) : V := iniTree l fun k s t => ∃ x, x ∈ A ∧ rst x (succ k) = s ∧ ∀ i, i ∈ succ k → app t i = app (app ψ i) x

theorem isTreeOn_smT (ψ A l : V) : IsTreeOn (smT ψ A l) l := isTreeOn_iniTree (by prove_def)

/-- **The tree of a semiscale projects to its set.** -/
theorem IsSemiscale.eq_proj {ψ A l : V} (hc : CCRl V) (h : IsSemiscale ψ A) (hl : ∀ m x, m ∈ (omega : V) → x ∈ A → app (app ψ m) x ∈ l) : A = proj (smT ψ A l) l := by
  refine SetModel.ext fun x => ?_
  rw [smT, mem_proj_iniTree_iff (by prove_def)]
  constructor
  · intro hx
    have hg : IsFunc (lam omega fun i => app (app ψ i) x) omega l := (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hl i x hi hx
    refine ⟨mem_Rl.1 (h.sub x hx), _, hg, fun k hk => ⟨x, hx, rfl, fun i hi => ?_⟩⟩
    have h1 := mem_omega_subset (succ_mem_omega hk)
    rw [hg.app_rst h1 hi, app_lam (h1 i hi)]
  · rintro ⟨hx, g, hg, h1⟩
    obtain ⟨s, hs, h2⟩ := hc.exists_seq (P := fun k y => y ∈ A ∧ rst y (succ k) = rst x (succ k) ∧ ∀ i, i ∈ succ k → app (rst g (succ k)) i = app (app ψ i) y) fun k hk => by
      obtain ⟨y, hy, h2⟩ := h1 k hk
      exact ⟨y, h.sub y hy, hy, h2⟩
    have hk1 : ∀ {k : V}, k ∈ (omega : V) → succ k ⊆ (omega : V) := fun hk => mem_omega_subset (succ_mem_omega hk)
    have hlt : ∀ {k i : V}, k ∈ (omega : V) → i ∈ (omega : V) → k ⊆ i → k ∈ succ i := fun hk hi h => ((isOrd_of_mem_omega hk).mem_succ_iff (isOrd_of_mem_omega hi)).2 h
    refine h.lim s x (hs.isFn.isFunc fun k hk => (h2 k hk).1) (mem_Rl.2 hx) (fun k hk => ⟨k, hk, fun i hi hki => ?_⟩) fun m hm => ⟨m, hm, fun i hi hmi => ?_⟩
    · have h3 := hlt hk hi hki
      rw [← (mem_Rl.1 (hs.app_mem hi)).app_rst (hk1 hi) h3, (h2 i hi).2.1, hx.app_rst (hk1 hi) h3]
    · have h3 : ∀ i, i ∈ (omega : V) → m ⊆ i → app (app ψ m) (app s i) = app g m := fun i hi hmi => by
        rw [← (h2 i hi).2.2 m (hlt hm hi hmi), hg.app_rst (hk1 hi) (hlt hm hi hmi)]
      rw [h3 i hi hmi, h3 m hm (Subset.refl _)]

/-- The values of a semiscale are bounded. -/
theorem IsSemiscale.exists_bound {ψ A : V} (h : IsSemiscale ψ A) : ∃ l : V, IsOrd l ∧ ∀ m x, m ∈ (omega : V) → x ∈ A → app (app ψ m) x ∈ l := by
  refine ⟨sUnion (repl (prod omega A) fun p => succ (app (app ψ (pfst p)) (psnd p))), isOrd_sUnion fun α hα => ?_, fun m x hm hx => mem_sUnion.2 ⟨_, mem_repl_of_mem (opair_mem_prod.2 ⟨hm, hx⟩), ?_⟩⟩
  · obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hα
    obtain ⟨m, x, hm, hx, rfl⟩ := mem_prod.1 hp
    rw [pfst_opair, psnd_opair]; exact (h.isOrd m x hm hx).succ
  · rw [pfst_opair, psnd_opair]; exact mem_succ.2 (.inr rfl)

/-- **A set with a semiscale is Suslin**, with countable choice for reals. -/
theorem IsSemiscale.isSuslin {ψ A : V} (hc : CCRl V) (h : IsSemiscale ψ A) : IsSuslin A := by
  obtain ⟨l, hl, h1⟩ := h.exists_bound
  exact ⟨_, l, hl, isTreeOn_smT ψ A l, h.eq_proj hc h1⟩

/-! ### The semiscale of a tree -/

/-- The functions from a natural number to an ordinal are well-ordered lexicographically. -/
theorem isWellOn_kbR_funcs {l m : V} (hl : IsOrd l) (hm : m ∈ (omega : V)) : IsWellOn (kbR (memR l) l) (funcs m l) :=
  isWellOn_kbR_of_bounded (isWellOn_memR hl) (fun _ hs => mem_FinSeq.2 ⟨m, hm, mem_funcs.1 hs⟩) hm fun _ hs => by rw [(mem_funcs.1 hs).dom_eq]; exact Subset.refl _

/-- The lexicographic order of the initial segments of two sequences. -/
theorem rst_kbR_iff {l m b b' : V} (hm : m ∈ (omega : V)) (hb : IsFunc b omega l) (hb' : IsFunc b' omega l) : opair (rst b m) (rst b' m) ∈ kbR (memR l) l ↔
    ∃ k, k ∈ m ∧ rst b k = rst b' k ∧ app b k ∈ app b' k := by
  have h1 := mem_omega_subset hm
  have h2 : ∀ {k}, k ∈ m → k ⊆ m := fun hk => (isOrd_of_mem_omega hm).1 _ hk
  rw [opair_mem_kbR, and_iff_right (mem_FinSeq.2 ⟨m, hm, hb.rst h1⟩), and_iff_right (mem_FinSeq.2 ⟨m, hm, hb'.rst h1⟩), KBLt, (hb.rst h1).dom_eq, (hb'.rst h1).dom_eq]
  refine exists_congr fun k => and_congr_right fun hk => ?_
  rw [rst_rst (h2 hk), rst_rst (h2 hk), or_iff_right fun h : k = m => mem_irrefl m (h ▸ hk), and_iff_right hk, hb.app_rst h1 hk, hb'.app_rst h1 hk, opair_mem_memR,
    and_iff_right (hb.app_mem (h1 k hk)), and_iff_right (hb'.app_mem (h1 k hk))]

/-- The semiscale of the tree `T` on `ω × l`: the `m`-th value at `x` is the rank of the first `m + 1` elements of the leftmost branch over `x` in the lexicographic order. -/
noncomputable def tsc (T l : V) : V := lam omega fun m => lam (proj T l) fun x => app (wrk (kbR (memR l) l) (funcs (succ m) l)) (rst (lmb T l x) (succ m))

@[defn] protected theorem DT.tsc {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => tsc (f c) (g c) := by unfold SetModel.tsc; prove_def

@[defnu] protected theorem UT.tsc {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => tsc (f A c) (g A c) := by
  unfold SetModel.tsc SetModel.proj SetModel.IsBranch; prove_up

section Tsc

variable {T l m x y : V}

theorem app_tsc (hm : m ∈ (omega : V)) (hx : x ∈ proj T l) : app (app (tsc T l) m) x = app (wrk (kbR (memR l) l) (funcs (succ m) l)) (rst (lmb T l x) (succ m)) := by
  rw [tsc, app_lam hm, app_lam hx]

theorem rst_lmb_mem (hl : IsOrd l) (hm : m ∈ (omega : V)) (hx : x ∈ proj T l) : rst (lmb T l x) m ∈ funcs m l :=
  mem_funcs.2 ((isLeftmost_lmb hl hx).1.1.rst (mem_omega_subset hm))

theorem tsc_mem_iff (hl : IsOrd l) (hm : m ∈ (omega : V)) (hx : x ∈ proj T l) (hy : y ∈ proj T l) : app (app (tsc T l) m) x ∈ app (app (tsc T l) m) y ↔
    ∃ k, k ∈ succ m ∧ rst (lmb T l x) k = rst (lmb T l y) k ∧ app (lmb T l x) k ∈ app (lmb T l y) k := by
  have h1 := succ_mem_omega hm
  rw [app_tsc hm hx, app_tsc hm hy, (isWellOn_kbR_funcs hl h1).wrk_mem_iff (rst_lmb_mem hl h1 hx) (rst_lmb_mem hl h1 hy),
    rst_kbR_iff h1 (isLeftmost_lmb hl hx).1.1 (isLeftmost_lmb hl hy).1.1]

theorem isOrd_tsc (hl : IsOrd l) (hm : m ∈ (omega : V)) (hx : x ∈ proj T l) : IsOrd (app (app (tsc T l) m) x) := by
  rw [app_tsc hm hx]; exact (isWellOn_kbR_funcs hl (succ_mem_omega hm)).isOrd_wrk (rst_lmb_mem hl (succ_mem_omega hm) hx)

/-- The later functions of the semiscale of a tree refine the earlier ones. -/
theorem tsc_mono (hl : IsOrd l) {i : V} (hm : m ∈ (omega : V)) (hi : i ∈ (omega : V)) (hmi : m ⊆ i) (hx : x ∈ proj T l) (hy : y ∈ proj T l)
    (h : app (app (tsc T l) i) x ⊆ app (app (tsc T l) i) y) : app (app (tsc T l) m) x ⊆ app (app (tsc T l) m) y := by
  rw [← (isOrd_tsc hl hi hy).not_mem_iff (isOrd_tsc hl hi hx), tsc_mem_iff hl hi hy hx] at h
  rw [← (isOrd_tsc hl hm hy).not_mem_iff (isOrd_tsc hl hm hx), tsc_mem_iff hl hm hy hx]
  exact fun ⟨k, hk, h1⟩ => h ⟨k, (((isOrd_of_mem_omega (mem_omega_subset (succ_mem_omega hm) k hk)).mem_succ_iff (isOrd_of_mem_omega hi)).2
    (Subset.trans (((isOrd_of_mem_omega (mem_omega_subset (succ_mem_omega hm) k hk)).mem_succ_iff (isOrd_of_mem_omega hm)).1 hk) hmi)), h1⟩

theorem tsc_eq_iff (hl : IsOrd l) (hm : m ∈ (omega : V)) (hx : x ∈ proj T l) (hy : y ∈ proj T l) :
    app (app (tsc T l) m) x = app (app (tsc T l) m) y ↔ rst (lmb T l x) (succ m) = rst (lmb T l y) (succ m) := by
  have h1 := succ_mem_omega hm
  rw [app_tsc hm hx, app_tsc hm hy]
  exact ⟨(isWellOn_kbR_funcs hl h1).wrk_inj (rst_lmb_mem hl h1 hx) (rst_lmb_mem hl h1 hy), fun h => by rw [h]⟩

/-- **The projection of a tree has a semiscale.** -/
theorem isSemiscale_tsc (hl : IsOrd l) : IsSemiscale (tsc T l) (proj T l) where
  sub := fun _ hx => ((mem_sep).1 hx).1
  isFn m hm := by rw [tsc, app_lam hm]; exact isFn_lam _
  isOrd _ _ hm hx := isOrd_tsc hl hm hx
  lim s x hs hx hsx hc := by
    -- the leftmost branches converge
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
    refine mem_proj.2 ⟨mem_Rl.1 hx, b, hb, fun k hk => ?_⟩
    -- one index is large for the first `k` places
    obtain ⟨M, hM, h1⟩ : ∃ M, M ∈ (omega : V) ∧ ∀ j, j ∈ k → ∀ i, i ∈ (omega : V) → M ⊆ i → app (app s i) j = app x j ∧ app (lmb T l (app s i)) j = app b j := by
      refine omega_induction (P := fun k => ∃ M, M ∈ (omega : V) ∧ ∀ j, j ∈ k → ∀ i, i ∈ (omega : V) → M ⊆ i → app (app s i) j = app x j ∧ app (lmb T l (app s i)) j = app b j)
        (by prove_def) ⟨∅, empty_mem_omega, fun j hj => (notMem_empty j hj).elim⟩ (fun k hk ⟨M, hM, ih⟩ => ?_) hk
      obtain ⟨K, hK, h2⟩ := hsx k hk
      obtain ⟨M', hM', h3, h4⟩ := exists_omega_max hM hK
      obtain ⟨M'', hM'', h5, h6⟩ := exists_omega_max hM' (hN k hk).1
      refine ⟨M'', hM'', fun j hj i hi hMi => ?_⟩
      rcases mem_succ.1 hj with hj | rfl
      · exact ih j hj i hi (Subset.trans h3 (Subset.trans h5 hMi))
      · exact ⟨h2 i hi (Subset.trans ((isOrd_of_mem_omega hM').1 _ h4) (Subset.trans h5 hMi)), hbi _ i hk hi (Subset.trans ((isOrd_of_mem_omega hM'').1 _ h6) hMi)⟩
    have h2 := mem_omega_subset hk
    have h3 := (hbr hM).2 k hk
    rwa [((mem_Rl.1 (mem_Rl.2 (mem_proj.1 (hs.app_mem hM)).1)).rst h2).ext ((mem_Rl.1 hx).rst h2) fun j hj => by
        rw [(mem_proj.1 (hs.app_mem hM)).1.app_rst h2 hj, (mem_Rl.1 hx).app_rst h2 hj, (h1 j hj M hM (Subset.refl _)).1],
      ((hbr hM).1.rst h2).ext (hb.rst h2) fun j hj => by rw [(hbr hM).1.app_rst h2 hj, hb.app_rst h2 hj, (h1 j hj M hM (Subset.refl _)).2]] at h3

/-- With countable choice for reals, a set of reals is Suslin if and only if it has a semiscale. -/
theorem isSuslin_iff_exists_isSemiscale {A : V} (hc : CCRl V) : IsSuslin A ↔ ∃ ψ, IsSemiscale ψ A :=
  ⟨fun ⟨_, _, hl, _, h⟩ => ⟨_, h ▸ isSemiscale_tsc hl⟩, fun ⟨_, h⟩ => h.isSuslin hc⟩

end Tsc

/-! ### Closure properties with the lengths of the trees -/

section Closure

variable {T Y l l' A B f 𝒯 : V}

theorem IsSus.subset (h : IsSus l A) : A ⊆ Rl V := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun x hx => ((mem_sep).1 hx).1

theorem IsSus.isSuslin (hl : IsOrd l) (h : IsSus l A) : IsSuslin A := let ⟨T, hT, h⟩ := h; ⟨T, l, hl, hT, h⟩

theorem isSuslin_iff_exists_isSus : IsSuslin A ↔ ∃ l, IsOrd l ∧ IsSus l A :=
  ⟨fun ⟨T, l, hl, hT, h⟩ => ⟨l, hl, T, hT, h⟩, fun ⟨_, hl, h⟩ => h.isSuslin hl⟩

/-- The projection of a tree on `ω × Y` is the projection of a tree on `ω × l` if `Y` injects into `l`. -/
theorem isSus_proj (hT : IsTreeOn T Y) (hY : Y ≼ᶜ l) : IsSus l (proj T Y) := by
  obtain ⟨g, hg⟩ := hY
  exact ⟨_, isTreeOn_ordTree g T Y l, ((EndEmb.id V).proj_ordTree hT hg).symm⟩

theorem IsSus.mono (h : IsSus l A) (hl : l ≼ᶜ l') : IsSus l' A := by
  obtain ⟨T, hT, rfl⟩ := h
  exact isSus_proj hT hl

theorem omega_prod_leC_ord (hl : IsOrd l) (hω : omega ⊆ l) : prod omega l ≼ᶜ l := (prod_leC (leC_of_subset hω) (.refl l)).trans (square_leC_ord hl hω)

/-- A tree on `ω × Y` is a tree on `ω × Z` with the same projection, if `Y ⊆ Z`. -/
theorem IsTreeOn.mono_proj {Z : V} (hT : IsTreeOn T Y) (h : Y ⊆ Z) : IsTreeOn T Z ∧ proj T Z = proj T Y := by
  refine ⟨⟨fun z hz => ?_, hT.2⟩, SetModel.ext fun x => ?_⟩
  · obtain ⟨m, hm, s, t, hs, ht, h1⟩ := hT.1 z hz
    exact ⟨m, hm, s, t, hs, ht.isFn.isFunc fun i hi => h _ (ht.app_mem hi), h1⟩
  · rw [mem_proj, mem_proj]
    refine and_congr_right fun hx => exists_congr fun y => ⟨fun ⟨hy, h1⟩ => ⟨hy.isFn.isFunc fun k hk => ?_, h1⟩, fun ⟨hy, h1⟩ => ⟨hy.isFn.isFunc fun k hk => h _ (hy.app_mem hk), h1⟩⟩
    have h2 := succ_mem_omega hk
    obtain ⟨m, -, -, h3⟩ := hT.exists_of_mem (h1 _ h2)
    have h4 := hy.rst (mem_omega_subset h2)
    have h5 : k ∈ m := by rw [← h3.dom_eq, h4.dom_eq]; exact mem_succ.2 (.inr rfl)
    rw [← hy.app_rst (mem_omega_subset h2) (mem_succ.2 (.inr rfl))]
    exact h3.app_mem h5

theorem IsSus.ex (hl : IsOrd l) (hω : omega ⊆ l) (h : IsSus l A) : IsSus l (sep (Rl V) fun y => ∃ z, z ∈ Rl V ∧ jn y z ∈ A) := by
  obtain ⟨T, hT, rfl⟩ := h
  rw [show sep (Rl V) (fun y => ∃ z, z ∈ Rl V ∧ jn y z ∈ proj T l) = proj (exTree T l) (prod omega l) from SetModel.ext fun y => by
    rw [mem_sep]; exact ((EndEmb.id V).mem_proj_exTree hT).symm]
  exact isSus_proj (isTreeOn_exTree T l) (omega_prod_leC_ord hl hω)

theorem IsSus.inter (hl : IsOrd l) (hω : omega ⊆ l) (hA : IsSus l A) (hB : IsSus l B) : IsSus l (A ∩ B) := by
  obtain ⟨S, hS, rfl⟩ := hA
  obtain ⟨T, hT, rfl⟩ := hB
  rw [← show proj (interTree S T l l) (prod l l) = proj S l ∩ proj T l from (EndEmb.id V).proj_interTree hS hT]
  exact isSus_proj (isTreeOn_interTree S T l l) (square_leC_ord hl hω)

theorem IsSus.union (hl : IsOrd l) (hω : omega ⊆ l) (hA : IsSus l A) (hB : IsSus l B) : IsSus l (A ∪ B) := by
  obtain ⟨S, hS, rfl⟩ := hA
  obtain ⟨T, hT, rfl⟩ := hB
  rw [← show proj (unionTree S T l l) (prod omega (l ∪ l)) = proj S l ∪ proj T l from (EndEmb.id V).proj_unionTree hS hT]
  refine isSus_proj (isTreeOn_unionTree S T l l) ?_
  rw [show l ∪ l = l from SetModel.ext fun z => by rw [mem_union, or_self]]
  exact omega_prod_leC_ord hl hω

/-- A continuous function determines the first digits of the value from finitely many digits of the argument. -/
theorem IsCts.exists_rst {x j : V} (hf : IsCts f) (hx : x ∈ Rl V) (hj : j ∈ (omega : V)) :
    ∃ N, N ∈ (omega : V) ∧ ∀ x', x' ∈ Rl V → rst x' N = rst x N → rst (app f x') j = rst (app f x) j := by
  refine omega_induction (P := fun j => ∃ N, N ∈ (omega : V) ∧ ∀ x', x' ∈ Rl V → rst x' N = rst x N → rst (app f x') j = rst (app f x) j) (by prove_def)
    ⟨∅, empty_mem_omega, fun x' _ _ => by rw [rst_empty, rst_empty]⟩ (fun j hj ⟨N, hN, ih⟩ => ?_) hj
  obtain ⟨m, hm, h1⟩ := hf.exists_digits hx hj
  obtain ⟨M, hM, h2, h3⟩ := exists_omega_max hm hN
  refine ⟨M, hM, fun x' hx' h4 => ?_⟩
  rw [← (mem_Rl.1 (hf.1.app_mem hx')).snoc_rst hj, ← (mem_Rl.1 (hf.1.app_mem hx)).snoc_rst hj, h1 x' hx' (rst_eq_of_subset h2 h4),
    ih x' hx' (rst_eq_of_subset ((isOrd_of_mem_omega hM).1 _ h3) h4)]

theorem IsSus.pre (hA : IsSus l A) (hf : IsCts f) : IsSus l (SetModel.pre (Rl V) f A) := by
  obtain ⟨T, hT, rfl⟩ := hA
  let C : V → V → V → Prop := fun k s t => ∀ j, j ∈ (omega : V) → j ⊆ succ k → ∀ u, (∀ x', x' ∈ Rl V → rst x' (succ k) = s → rst (app f x') j = u) → opair u (rst t j) ∈ T
  have hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2) := by prove_def
  refine ⟨iniTree l C, isTreeOn_iniTree hC, SetModel.ext fun x => ?_⟩
  rw [mem_pre, mem_proj_iniTree_iff hC, mem_Rl]
  refine and_congr_right fun hx => ⟨fun h => ?_, fun ⟨y, hy, h⟩ => ?_⟩
  · obtain ⟨-, b, hb, h1⟩ := mem_proj.1 h
    refine ⟨b, hb, fun k hk j hj hjk u hu => ?_⟩
    rw [← hu x (mem_Rl.2 hx) rfl, rst_rst hjk]
    exact h1 j hj
  · refine mem_proj.2 ⟨mem_Rl.1 (hf.1.app_mem (mem_Rl.2 hx)), y, hy, fun j hj => ?_⟩
    obtain ⟨N, hN, h1⟩ := hf.exists_rst (mem_Rl.2 hx) hj
    obtain ⟨k, hk, h2, h3⟩ := exists_omega_max hN hj
    have h4 : ∀ {a : V}, a ⊆ k → a ⊆ succ k := fun h z hz => mem_succ.2 (.inl (h z hz))
    have h5 := h k hk j hj (h4 ((isOrd_of_mem_omega hk).1 _ h3)) (rst (app f x) j) fun x' hx' h6 => h1 x' hx' (rst_eq_of_subset (h4 h2) h6)
    rwa [rst_rst (h4 ((isOrd_of_mem_omega hk).1 _ h3))] at h5

/-- Products, as sets of the reals `jn a b`. -/
theorem IsSus.prod (hl : IsOrd l) (hω : omega ⊆ l) (hA : IsSus l A) (hB : IsSus l B) : IsSus l (sep (Rl V) fun w => evn w ∈ A ∧ odd w ∈ B) := by
  rw [show sep (Rl V) (fun w => evn w ∈ A ∧ odd w ∈ B) = SetModel.pre (Rl V) (lam (Rl V) fun x => evn x) A ∩ SetModel.pre (Rl V) (lam (Rl V) fun x => odd x) B from
    SetModel.ext fun w => by
      rw [mem_sep, mem_inter, mem_pre, mem_pre]
      constructor
      · rintro ⟨hw, h1, h2⟩; rw [app_lam hw, app_lam hw]; exact ⟨⟨hw, h1⟩, hw, h2⟩
      · rintro ⟨⟨hw, h1⟩, -, h2⟩; rw [app_lam hw] at h1 h2; exact ⟨hw, h1, h2⟩]
  exact (hA.pre isCts_evn).inter hl hω (hB.pre isCts_odd)

/-- **Countable unions.** -/
theorem isSus_iUnion (hl : IsOrd l) (hω : omega ⊆ l) (hT : ∀ i, i ∈ (omega : V) → IsTreeOn (app 𝒯 i) l) : IsSus l (bigU omega fun i => proj (app 𝒯 i) l) := by
  let C : V → V → V → Prop := fun _ s t => opair s (snq t) ∈ app 𝒯 (app (fsq t) ∅)
  have hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2) := by prove_def
  rw [show (bigU omega fun i => proj (app 𝒯 i) l) = proj (iniTree (SetModel.prod omega l) C) (SetModel.prod omega l) from SetModel.ext fun x => ?_]
  · exact isSus_proj (isTreeOn_iniTree hC) (omega_prod_leC_ord hl hω)
  rw [mem_bigU, mem_proj_iniTree_iff hC]
  have h0 : ∀ {y k : V}, IsFunc y omega (SetModel.prod omega l) → k ∈ (omega : V) → app (fsq (rst y (succ k))) ∅ = app (fsq y) ∅ := fun hy hk => by
    have h1 := mem_omega_subset (succ_mem_omega hk)
    rw [← rst_fsq hy h1, (isFunc_fsq hy).app_rst h1 (empty_mem_succ hk)]
  constructor
  · rintro ⟨i, hi, hx⟩
    obtain ⟨hx, b, hb, h1⟩ := mem_proj.1 hx
    obtain ⟨y, hy, h2, h3⟩ := exists_zip (mem_Rl.1 (cstR_mem hi)) hb
    refine ⟨hx, y, hy, fun k hk => ?_⟩
    change opair (rst x (succ k)) (snq (rst y (succ k))) ∈ app 𝒯 (app (fsq (rst y (succ k))) ∅)
    rw [h0 hy hk, ← rst_snq hy (mem_omega_subset (succ_mem_omega hk)), h2, h3, app_cstR empty_mem_omega]
    exact h1 _ (succ_mem_omega hk)
  · rintro ⟨hx, y, hy, h1⟩
    have h2 := (isFunc_fsq hy).app_mem empty_mem_omega
    refine ⟨_, h2, (hT _ h2).mem_proj_of_succ hx (isFunc_snq hy) fun k hk => ?_⟩
    have h3 : opair (rst x (succ k)) (snq (rst y (succ k))) ∈ app 𝒯 (app (fsq (rst y (succ k))) ∅) := h1 k hk
    rwa [h0 hy hk, ← rst_snq hy (mem_omega_subset (succ_mem_omega hk))] at h3

theorem succ_sUnion_pr {i j : V} (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) : sUnion (pr i j) ∈ (omega : V) ∧ succ (sUnion (pr i j)) = pr i j := by
  rcases omega_cases (pr_mem hi hj) with h | ⟨k, hk, h⟩
  · exact (pr_ne hi hj h).elim
  · rw [h, sUnion_succ (isOrd_of_mem_omega hk).1]; exact ⟨hk, rfl⟩

/-- **Countable intersections.** -/
theorem isSus_iInter (hl : IsOrd l) : IsSus l (sep (Rl V) fun x => ∀ i, i ∈ (omega : V) → x ∈ proj (app 𝒯 i) l) := by
  let C : V → V → V → Prop := fun k s t => ∀ i, i ∈ (omega : V) → ∀ m, m ∈ (omega : V) → m ⊆ succ k → (∀ j, j ∈ m → sUnion (pr i j) ∈ succ k) →
    opair (rst s m) (lam m fun j => app t (sUnion (pr i j))) ∈ app 𝒯 i
  have hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2) := by prove_def
  refine ⟨iniTree l C, isTreeOn_iniTree hC, SetModel.ext fun x => ?_⟩
  rw [mem_sep, mem_proj_iniTree_iff hC, mem_Rl]
  refine and_congr_right fun hx => ⟨fun h => ?_, fun ⟨y, hy, h⟩ i hi => ?_⟩
  · -- the leftmost branches of the trees are put together
    have hbr : ∀ i, i ∈ (omega : V) → IsBranch (app 𝒯 i) l x (lmb (app 𝒯 i) l x) := fun i hi => (isLeftmost_lmb hl (h i hi)).1
    let y : V := lam omega fun k => app (lmb (app 𝒯 (prl (succ k))) l x) (prr (succ k))
    have hy : IsFunc y omega l := (isFn_lam _).isFunc fun k hk => by
      obtain ⟨i, j, hi, hj, h1⟩ := exists_pr (succ_mem_omega hk) (succ_ne_empty k)
      rw [app_lam hk, h1, prl_pr hi hj, prr_pr hi hj]; exact (hbr i hi).1.app_mem hj
    have hyp : ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → app y (sUnion (pr i j)) = app (lmb (app 𝒯 i) l x) j := fun i j hi hj => by
      obtain ⟨h1, h2⟩ := succ_sUnion_pr hi hj
      rw [app_lam h1, h2, prl_pr hi hj, prr_pr hi hj]
    refine ⟨y, hy, fun k hk i hi m hm hmk hj => ?_⟩
    rw [rst_rst hmk, show (lam m fun j => app (rst y (succ k)) (sUnion (pr i j))) = rst (lmb (app 𝒯 i) l x) m from
      (isFn_lam _).ext ((hbr i hi).1.rst (mem_omega_subset hm)).isFn fun j hjm => ?_]
    · exact (hbr i hi).2 m hm
    · have hjω := mem_omega_subset hm j hjm
      rw [app_lam hjm, hy.app_rst (mem_omega_subset (succ_mem_omega hk)) (hj j hjm), hyp i j hi hjω, (hbr i hi).1.app_rst (mem_omega_subset hm) hjm]
  · refine mem_proj.2 ⟨hx, lam omega fun j => app y (sUnion (pr i j)), (isFn_lam _).isFunc fun j hj => by rw [app_lam hj]; exact hy.app_mem (succ_sUnion_pr hi hj).1, fun m hm => ?_⟩
    obtain ⟨k, hk, hmk, h1⟩ : ∃ k, k ∈ (omega : V) ∧ m ⊆ succ k ∧ ∀ j, j ∈ m → sUnion (pr i j) ∈ succ k := by
      refine omega_induction (P := fun m => ∃ k, k ∈ (omega : V) ∧ m ⊆ succ k ∧ ∀ j, j ∈ m → sUnion (pr i j) ∈ succ k) (by prove_def)
        ⟨∅, empty_mem_omega, fun j hj => (notMem_empty j hj).elim, fun j hj => (notMem_empty j hj).elim⟩ (fun m hm ⟨k, hk, h1, h2⟩ => ?_) hm
      obtain ⟨M, hM, h3, h4⟩ := exists_omega_max (succ_mem_omega hk) (succ_sUnion_pr hi hm).1
      obtain ⟨M', hM', h5, h6⟩ := exists_omega_max hM hm
      have h7 : ∀ {a : V}, a ∈ M → a ∈ succ M' := fun h => mem_succ.2 (.inl (h5 _ h))
      refine ⟨M', hM', fun j hj => ?_, fun j hj => ?_⟩ <;> rcases mem_succ.1 hj with hj | rfl
      · exact h7 (h3 _ (h1 _ hj))
      · exact mem_succ.2 (.inl h6)
      · exact h7 (h3 _ (h2 _ hj))
      · exact h7 h4
    have h2 := h k hk i hi m hm hmk h1
    rwa [rst_rst hmk, show (lam m fun j => app (rst y (succ k)) (sUnion (pr i j))) = rst (lam omega fun j => app y (sUnion (pr i j))) m from
      (isFn_lam _).ext ((isFn_lam _).rst (mem_omega_subset hm)) fun j hjm => by
        rw [app_lam hjm, hy.app_rst (mem_omega_subset (succ_mem_omega hk)) (h1 j hjm), (isFn_lam _).app_rst (mem_omega_subset hm) hjm, app_lam (mem_omega_subset hm j hjm)]] at h2

/-- With dependent choice, a sequence of Suslin sets has a sequence of trees on one infinite ordinal. -/
theorem DC.exists_trees (hDC : DC V) {F : V} (h : ∀ i, i ∈ (omega : V) → IsSuslin (app F i)) :
    ∃ l 𝒯 : V, IsOrd l ∧ omega ⊆ l ∧ ∀ i, i ∈ (omega : V) → IsTreeOn (app 𝒯 i) l ∧ app F i = proj (app 𝒯 i) l := by
  let P : V → V → Prop := fun i p => IsOrd (psnd p) ∧ IsTreeOn (pfst p) (psnd p) ∧ app F i = proj (pfst p) (psnd p)
  have hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def
  obtain ⟨β, -, hβ⟩ := exists_witness_bound (omega : V) (k := 1) (P := fun d => P (d 0) (d 1)) hP
  obtain ⟨f, hf, h1⟩ := hDC.exists_seq (S := Vs β) (P := P) (fun i hi => by
    obtain ⟨T, α, hα, hT, hA⟩ := h i hi
    obtain ⟨y, hy, h2⟩ := hβ (fun _ => i) (fun _ => hi) ⟨opair T α, by change P i (opair T α); refine ⟨?_, ?_, ?_⟩ <;> rw [psnd_opair] <;> [exact hα; (rw [pfst_opair]; exact hT); (rw [pfst_opair]; exact hA)]⟩
    exact ⟨y, hy, h2⟩) hP
  let l : V := omega ∪ bigU omega fun i => psnd (app f i)
  have hi' : ∀ i, i ∈ (omega : V) → psnd (app f i) ⊆ l := fun i hi z hz => mem_union.2 (.inr ((mem_bigU).2 ⟨i, hi, hz⟩))
  refine ⟨l, lam omega fun i => pfst (app f i), isOrd_omega.union (isOrd_sUnion fun a ha => ?_), fun z hz => mem_union.2 (.inl hz), fun i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := (mem_repl).1 ha; exact (h1 i hi).1
  · obtain ⟨-, h3, h4⟩ := h1 i hi
    obtain ⟨h5, h6⟩ := h3.mono_proj (hi' i hi)
    rw [app_lam hi]; exact ⟨h5, h4.trans h6.symm⟩

theorem DC.isSuslin_iUnion (hDC : DC V) {F : V} (h : ∀ i, i ∈ (omega : V) → IsSuslin (app F i)) : IsSuslin (bigU omega fun i => app F i) := by
  obtain ⟨l, 𝒯, hl, hω, hT⟩ := hDC.exists_trees h
  rw [show (bigU omega fun i => app F i) = bigU omega fun i => proj (app 𝒯 i) l from SetModel.ext fun x => by
    rw [mem_bigU, mem_bigU]; exact exists_congr fun i => and_congr_right fun hi => by rw [(hT i hi).2]]
  exact (isSus_iUnion hl hω fun i hi => (hT i hi).1).isSuslin hl

theorem DC.isSuslin_iInter (hDC : DC V) {F : V} (h : ∀ i, i ∈ (omega : V) → IsSuslin (app F i)) :
    IsSuslin (sep (Rl V) fun x => ∀ i, i ∈ (omega : V) → x ∈ app F i) := by
  obtain ⟨l, 𝒯, hl, -, hT⟩ := hDC.exists_trees h
  rw [show (sep (Rl V) fun x => ∀ i, i ∈ (omega : V) → x ∈ app F i) = sep (Rl V) fun x => ∀ i, i ∈ (omega : V) → x ∈ proj (app 𝒯 i) l from SetModel.ext fun x => by
    rw [mem_sep, mem_sep]; exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [(hT i hi).2]]
  exact (isSus_iInter hl).isSuslin hl

end Closure

/-! ### Uniformization -/

section Unif

variable {T l E : V}

theorem isBranch_iniTree_iff {Y x y : V} {C : V → V → V → Prop} (hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2)) (hx : IsFunc x omega omega) :
    IsBranch (iniTree Y C) Y x y ↔ IsFunc y omega Y ∧ ∀ k, k ∈ (omega : V) → C k (rst x (succ k)) (rst y (succ k)) := by
  refine and_congr_right fun hy => ⟨fun h k hk => ?_, fun h m hm => ?_⟩
  · have hk' := succ_mem_omega hk
    obtain ⟨m, -, s, t, hs, -, h1, h2⟩ := (mem_iniTree hC).1 (h _ hk')
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    have h3 := h2 k ((hx.rst (mem_omega_subset hk')).dom_eq.symm.trans hs.dom_eq ▸ mem_succ.2 (.inr rfl))
    rwa [rst_rst (Subset.refl _), rst_rst (Subset.refl _)] at h3
  · have hmω := mem_omega_subset hm
    refine (mem_iniTree hC).2 ⟨m, hm, _, _, hx.rst hmω, hy.rst hmω, rfl, fun k hk => ?_⟩
    have h1 := succ_subset_of_mem hm hk
    rw [rst_rst h1, rst_rst h1]; exact h k (hmω k hk)

/-- The section of a tree at `y`: the finite sequences `t` with `(y ↾ |t|, t) ∈ S`. -/
noncomputable def secT (S y : V) : V := sep (ran S) fun t => opair (rst y (dom t)) t ∈ S

@[defn] protected theorem DT.secT {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => secT (f c) (g c) := by unfold SetModel.secT; prove_def

@[defnu] protected theorem UT.secT {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UT fun A c => secT (f A c) (g A c) := by unfold SetModel.secT; prove_up

theorem rst_mem_secT {S Y x y m : V} (hy : IsFunc y omega Y) (hm : m ∈ (omega : V)) : rst y m ∈ secT S x ↔ opair (rst x m) (rst y m) ∈ S := by
  rw [secT, mem_sep, (hy.rst (mem_omega_subset hm)).dom_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_ran.2 ⟨_, h⟩, h⟩⟩

/-- The leftmost branch of the tree `exTree T l` at `y`: a real with the even part `y` and a branch of `T` over it. -/
noncomputable def exBr (T l y : V) : V := leftmost (lexR (memR omega) omega (memR l) l) (prod omega l) (secT (exTree T l) y)

/-- The uniformizing set of `p[T]`: the elements `v` that are given by the leftmost branch at the even part of `v`. -/
noncomputable def unfT (T l : V) : V := sep (proj T l) fun v => fsq (exBr T l (evn v)) = v

theorem exBr_spec {y : V} (hT : IsTreeOn T l) (hl : IsOrd l) (hy : y ∈ Rl V) (h : ∃ z, z ∈ Rl V ∧ jn y z ∈ proj T l) :
    fsq (exBr T l y) ∈ proj T l ∧ evn (fsq (exBr T l y)) = y := by
  let D : V → V → V → Prop := fun k s t => opair (fsq t) (snq t) ∈ T ∧ ∀ j, j ∈ (omega : V) → dbl j ∈ succ k → app (fsq t) (dbl j) = app s j
  have hD : DP fun c : Fin 3 → V => D (c 0) (c 1) (c 2) := by prove_def
  have hS : exTree T l = iniTree (prod omega l) D := rfl
  have h0 : y ∈ proj (exTree T l) (prod omega l) := ((EndEmb.id V).mem_proj_exTree hT).2 ⟨hy, h⟩
  obtain ⟨-, b, hb, h1⟩ := mem_proj.1 h0
  have h2 := (exists_leftmost (isWellOn_lexR (isWellOn_memR isOrd_omega) (isWellOn_memR hl)) ⟨b, hb, fun m hm => (rst_mem_secT hb hm).2 (h1 m hm)⟩).1
  have h3 : IsBranch (exTree T l) (prod omega l) y (exBr T l y) := ⟨h2.1, fun m hm => (rst_mem_secT h2.1 hm).1 (h2.2 m hm)⟩
  rw [hS, isBranch_iniTree_iff hD (mem_Rl.1 hy)] at h3
  obtain ⟨h4, h5⟩ := h3
  have h6 := isFunc_fsq h4
  refine ⟨hT.mem_proj_of_succ h6 (isFunc_snq h4) fun k hk => ?_, Rl_ext (evn_mem (mem_Rl.2 h6)) hy fun j hj => ?_⟩
  · have h7 := mem_omega_subset (succ_mem_omega hk)
    rw [rst_fsq h4 h7, rst_snq h4 h7]; exact (h5 k hk).1
  · have h7 := dbl_mem hj
    have h8 := mem_omega_subset (succ_mem_omega h7)
    have h9 := (h5 _ h7).2 j hj (mem_succ.2 (.inr rfl))
    rw [← rst_fsq h4 h8, h6.app_rst h8 (mem_succ.2 (.inr rfl)), (mem_Rl.1 hy).app_rst h8 (((isOrd_of_mem_omega hj).mem_succ_iff (isOrd_of_mem_omega h7)).2 (subset_dbl hj))] at h9
    rw [app_evn hj, h9]

/-- **Uniformization of a Suslin set by leftmost branches.** -/
theorem unfT_unif (hT : IsTreeOn T l) (hl : IsOrd l) :
    unfT T l ⊆ proj T l ∧ ∀ y, y ∈ Rl V → (∃ z, z ∈ Rl V ∧ jn y z ∈ proj T l) → ∃! z, z ∈ Rl V ∧ jn y z ∈ unfT T l := by
  refine ⟨fun v hv => ((mem_sep).1 hv).1, fun y hy h => ?_⟩
  obtain ⟨h1, h2⟩ := exBr_spec hT hl hy h
  have hw := ((mem_sep).1 h1).1
  have h3 := jn_evn_odd hw
  rw [h2] at h3
  refine ⟨odd (fsq (exBr T l y)), ⟨odd_mem hw, (mem_sep).2 ⟨by rwa [h3], by rw [h3, h2]⟩⟩, fun z ⟨hz, h4⟩ => ?_⟩
  have h5 := ((mem_sep).1 h4).2
  rw [evn_jn hy hz] at h5
  rw [h5, odd_jn hy hz]

/-- A Suslin set of pairs of reals has a uniformizing subset. -/
theorem IsSuslin.exists_unif (hE : IsSuslin E) : ∃ F, F ⊆ E ∧ ∀ y, y ∈ Rl V → (∃ z, z ∈ Rl V ∧ jn y z ∈ E) → ∃! z, z ∈ Rl V ∧ jn y z ∈ F := by
  obtain ⟨T, l, hl, hT, rfl⟩ := hE
  exact ⟨_, unfT_unif hT hl⟩

end Unif

end SetModel
