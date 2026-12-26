module

public import UltimateL.Basic.Determinacy.CodingComplexity
public import UltimateL.Basic.Determinacy.KunenMeasures
public import UltimateL.Basic.Suslin.PointedFunctions

/-!
# The bounding lemma

A real `u` codes a prewellorder of `ω` of length `α` (`IsOmNm u g α`) if the relation "the digit of `u` at the pair `(i, j)` is not `0`" is the relation `g(i) ⊆ g(j)` for a function `g` of `ω`
onto the ordinal `α`. Let `γ` be a function from the reals to an ordinal that depends only on the degree `Dg`, and let `f` be a function such that `f(x)` codes a prewellorder of `ω` of length
`γ(x)`. The bounding lemma says that the rank of `γ` in the order modulo the cone filter is the length of a prewellorder of a set of reals that is simple in `f`.

* `omCmp_iff`: the ranks in two coded prewellorders are compared by an embedding of initial segments, which is a real.
* `bndC f`: the set of the codes. A code consists of a number `k` and a pointed function `c` such that the rank of `k` in `f(x)` depends only on the degree of `x` in the range of `c`. It gives the
  function `y ↦` the rank of `k` in `f(cf c y)` (`bndF`), and every function below `γ` has a code (`AD.exists_bndC`).
* `bndR f`: the order of the codes, by comparison on a cone.
* `AD.exists_isNm_bndC`: under AD, the length of `bndR f` is the rank of `γ`.
* `IsSdPtCl.bndR_mem`: a pointclass that is closed under complements and contains the graph of `f` contains `bndC f` and `bndR f`. This uses that the degree is given by a set in every such
  pointclass (`IsSdPtCl.inP_dg`), because the list of the closure of a real is a real.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 9.
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Prewellorders of the numbers that are coded by reals -/

/-- The relation on the numbers that is coded by the real `u`: the digit of `u` at the pair `(i, j)` is not `0`. -/
def OmLe (u i j : V) : Prop := app u (pr i j) ≠ ∅

@[defn] protected theorem DP.omLe {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => OmLe (f c) (g c) (h c) := by unfold SetModel.OmLe; prove_def

/-- The real `u` codes a prewellorder of `ω` with the norm `g`, a function of `ω` onto the ordinal `α`. -/
def IsOmNm (u g α : V) : Prop := IsNm omega g α ∧ ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → (OmLe u i j ↔ app g i ⊆ app g j)

@[defn] protected theorem DP.isOmNm {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => IsOmNm (f c) (g c) (h c) := by
  unfold SetModel.IsOmNm; prove_def

/-- The rank of the number `k` in the prewellorder that is coded by `u`. -/
noncomputable def omRk (u k : V) : V := lst fun β => ∃ g α, IsOmNm u g α ∧ app g k = β

@[defn] protected theorem DT.omRk {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => omRk (f c) (g c) := by unfold SetModel.omRk; prove_def

/-- The initial segment below `k` in the relation `u` is embedded by a real `h` into the initial segment below `m` in the relation `v`. -/
def OmCmp (u k v m : V) : Prop := ∃ h, h ∈ Rl V ∧ (∀ i, i ∈ (omega : V) → ¬ OmLe u k i → ¬ OmLe v m (app h i)) ∧
  ∀ i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → ¬ OmLe u k i → ¬ OmLe u k j → (OmLe u i j ↔ OmLe v (app h i) (app h j))

@[defn] protected theorem DP.omCmp {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => OmCmp (f c) (g c) (h c) (k c) := by
  unfold SetModel.OmCmp; prove_def

section Codes

variable {u v w g g' α α' i j k m : V}

theorem IsOmNm.omRk_eq (h : IsOmNm u g α) (hk : k ∈ (omega : V)) : omRk u k = app g k := by
  obtain ⟨-, ⟨g', α', h', h1⟩, -⟩ := lst_spec (P := fun β => ∃ g α, IsOmNm u g α ∧ app g k = β) (h.1.isOrd_app hk) ⟨g, α, h, rfl⟩
  rw [omRk, ← h1, (h.1.unique h'.1 fun x y hx hy => (h.2 x y hx hy).symm.trans (h'.2 x y hx hy)).1]

theorem IsOmNm.not_omLe_iff (h : IsOmNm u g α) (hi : i ∈ (omega : V)) (hk : k ∈ (omega : V)) : ¬ OmLe u k i ↔ app g i ∈ app g k := by
  rw [h.2 k i hk hi, h.1.mem_iff hi hk]

/-- **Comparison of countable ordinals.** The rank of `k` in `u` is at most the rank of `m` in `v` if and only if the initial segment below `k` is embedded into the one below `m`. -/
theorem omCmp_iff (h : IsOmNm u g α) (h' : IsOmNm v g' α') (hk : k ∈ (omega : V)) (hm : m ∈ (omega : V)) : OmCmp u k v m ↔ omRk u k ⊆ omRk v m := by
  rw [h.omRk_eq hk, h'.omRk_eq hm]
  constructor
  · rintro ⟨e, he, h1, h2⟩
    have he' := mem_Rl.1 he
    have key : ∀ i, i ∈ (omega : V) → app g i ∈ app g k → app g i ⊆ app g' (app e i) := fun i hi hik =>
      IsOrd.induction (P := fun β => ∀ i, i ∈ (omega : V) → app g i = β → app g i ∈ app g k → app g i ⊆ app g' (app e i)) (fun β _ ih i hi hiβ hik z hz => by
        have hik' := (h.not_omLe_iff hi hk).2 hik
        obtain ⟨j, hj, rfl⟩ := h.1.2.2 z (h.1.1.trans hz (h.1.2.1.app_mem hi))
        have hjk := (h.1.isOrd_app hk).trans hz hik
        have h3 := ih _ (hiβ ▸ hz) j hj rfl hjk
        have h4 : app g' (app e j) ∈ app g' (app e i) := by
          rw [← h'.not_omLe_iff (he'.app_mem hj) (he'.app_mem hi), ← h2 i hi j hj hik' ((h.not_omLe_iff hj hk).2 hjk), h.not_omLe_iff hj hi]; exact hz
        exact (h.1.isOrd_app hj).mem_of_subset_of_mem (h'.1.isOrd_app (he'.app_mem hi)) h3 h4) (h.1.isOrd_app hi) (by prove_def) i hi rfl hik
    intro z hz
    obtain ⟨i, hi, rfl⟩ := h.1.2.2 z (h.1.1.trans hz (h.1.2.1.app_mem hk))
    exact (h.1.isOrd_app hi).mem_of_subset_of_mem (h'.1.isOrd_app hm) (key i hi hz) ((h'.not_omLe_iff (he'.app_mem hi) hm).1 (h1 i hi ((h.not_omLe_iff hi hk).2 hz)))
  · intro h1
    have h2 : ∀ i, i ∈ (omega : V) → ∃ j, j ∈ (omega : V) ∧ (app g i ∈ app g k → app g' j = app g i) := fun i hi => by
      by_cases hik : app g i ∈ app g k
      · obtain ⟨j, hj, h2⟩ := h'.1.2.2 _ (h'.1.1.trans (h1 _ hik) (h'.1.2.1.app_mem hm))
        exact ⟨j, hj, fun _ => h2⟩
      · exact ⟨∅, empty_mem_omega, fun h2 => (hik h2).elim⟩
    let e : V := lam omega fun i => lst fun j => j ∈ (omega : V) ∧ (app g i ∈ app g k → app g' j = app g i)
    have he : ∀ i, i ∈ (omega : V) → app e i ∈ (omega : V) ∧ (app g i ∈ app g k → app g' (app e i) = app g i) := fun i hi => by
      obtain ⟨j, hj, h3⟩ := h2 i hi
      rw [app_lam hi]
      exact (lst_spec (P := fun j => j ∈ (omega : V) ∧ (app g i ∈ app g k → app g' j = app g i)) (isOrd_of_mem_omega hj) ⟨hj, h3⟩).2.1
    refine ⟨e, mem_Rl.2 ((isFn_lam _).isFunc fun i hi => (he i hi).1), fun i hi hik => ?_, fun i hi j hj hik hjk => ?_⟩
    · rw [h.not_omLe_iff hi hk] at hik
      rw [h'.not_omLe_iff (he i hi).1 hm, (he i hi).2 hik]
      exact h1 _ hik
    · rw [h.not_omLe_iff hi hk] at hik
      rw [h.not_omLe_iff hj hk] at hjk
      rw [h.2 i j hi hj, h'.2 _ _ (he i hi).1 (he j hj).1, (he i hi).2 hik, (he j hj).2 hjk]

end Codes

/-! ### The prewellorder of the codes -/

/-- The codes `w = mk k c` of invariant functions: `c` is a pointed function, and for `x` in the range of `c` the rank of the number `k` in the prewellorder that is coded by `f(x)` depends only on
the degree of `x`. -/
noncomputable def bndC (f : V) : V := sep (Rl V) fun w => IsPt (odd w) ∧
  ∀ x y, x ∈ rg (odd w) → y ∈ rg (odd w) → Dg x y → Dg y x → OmCmp (app f x) (tg w) (app f y) (tg w)

@[defn] protected theorem DT.bndC {f : (Fin n → V) → V} (hf : DT f) : DT fun c => bndC (f c) := by unfold SetModel.bndC; prove_def

/-- The order of the codes: the pairs `jn w w'` of codes such that on a cone of reals `y` the rank of the number of `w` in the prewellorder `f(cf c y)` is at most that of the number of `w'` in the
prewellorder `f(cf c' y)`, where `c` and `c'` are the pointed functions of `w` and `w'`. -/
noncomputable def bndR (f : V) : V := sep (Rl V) fun w => (evn w ∈ bndC f ∧ odd w ∈ bndC f) ∧
  Cn Dg fun y => OmCmp (app f (cf (odd (evn w)) y)) (tg (evn w)) (app f (cf (odd (odd w)) y)) (tg (odd w))

@[defn] protected theorem DT.bndR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => bndR (f c) := by unfold SetModel.bndR; prove_def

/-- The function on the reals that is coded by `w`: the rank of the number of `w` in the prewellorder `f(cf c y)`, for `y` above the pointed function `c` of `w`. -/
noncomputable def bndF (l f w : V) : V := lam (Rl V) fun y => sep l fun β => Dg (odd w) y ∧ β ∈ omRk (app f (cf (odd w) y)) (tg w)

@[defn] protected theorem DT.bndF {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => bndF (f c) (g c) (h c) := by unfold SetModel.bndF; prove_def

section Length

variable {l c f γ w w' x y z : V}

theorem mem_bndC : w ∈ bndC f ↔ w ∈ Rl V ∧ IsPt (odd w) ∧ ∀ x y, x ∈ rg (odd w) → y ∈ rg (odd w) → Dg x y → Dg y x → OmCmp (app f x) (tg w) (app f y) (tg w) := by
  rw [bndC, mem_sep]

theorem bndC_subset : bndC f ⊆ Rl V := fun _ hw => (mem_bndC.1 hw).1

theorem jn_mem_bndR (hw : w ∈ bndC f) (hw' : w' ∈ bndC f) :
    jn w w' ∈ bndR f ↔ Cn Dg fun y => OmCmp (app f (cf (odd w) y)) (tg w) (app f (cf (odd w') y)) (tg w') := by
  have h := bndC_subset w hw
  have h' := bndC_subset w' hw'
  rw [bndR, mem_sep, evn_jn h h', odd_jn h h', and_iff_right (jn_mem h h'), and_iff_right ⟨hw, hw'⟩]

/-- The set `bndR f` codes the prewellorder of `bndC f` that is given by a norm `g`. -/
theorem bndR_eq {g : V} (h : ∀ w w', w ∈ bndC f → w' ∈ bndC f → (jn w w' ∈ bndR f ↔ app g w ⊆ app g w')) :
    bndR f = sep (Rl V) fun w => evn w ∈ bndC f ∧ odd w ∈ bndC f ∧ app g (evn w) ⊆ app g (odd w) := SetModel.ext fun w => by
  rw [mem_sep]
  constructor
  · intro hw
    obtain ⟨h1, ⟨h2, h3⟩, -⟩ := (mem_sep).1 hw
    exact ⟨h1, h2, h3, (h _ _ h2 h3).1 (by rwa [jn_evn_odd h1])⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 := (h _ _ h2 h3).2 h4
    rwa [jn_evn_odd h1] at h5

variable (hl : IsOrd l) (hγ : γ ∈ Fnd l) (hf : ∀ x, x ∈ Rl V → ∃ g, IsOmNm (app f x) g (app γ x))

include hf

theorem omCmp_iff' (hx : x ∈ Rl V) (hy : y ∈ Rl V) {k m : V} (hk : k ∈ (omega : V)) (hm : m ∈ (omega : V)) :
    OmCmp (app f x) k (app f y) m ↔ omRk (app f x) k ⊆ omRk (app f y) m := by
  obtain ⟨g, hg⟩ := hf x hx
  obtain ⟨g', hg'⟩ := hf y hy
  exact omCmp_iff hg hg' hk hm

include hl hγ

theorem omRk_mem (hx : x ∈ Rl V) {k : V} (hk : k ∈ (omega : V)) : omRk (app f x) k ∈ app γ x ∧ omRk (app f x) k ∈ l := by
  obtain ⟨g, hg⟩ := hf x hx
  have h := hg.1.2.1.app_mem hk
  rw [hg.omRk_eq hk]
  exact ⟨h, hl.trans h ((mem_Fnd.1 hγ).1.app_mem hx)⟩

theorem app_bndF (hw : w ∈ bndC f) (hy : y ∈ Rl V) (h : Dg (odd w) y) : app (bndF l f w) y = omRk (app f (cf (odd w) y)) (tg w) := by
  obtain ⟨hwR, hc, -⟩ := mem_bndC.1 hw
  have h1 := (omRk_mem hl hγ hf (cf_mem hc.1 hy) (tg_mem hwR)).2
  rw [bndF, app_lam hy]
  exact SetModel.ext fun β => by rw [mem_sep]; exact ⟨fun h2 => h2.2.2, fun h2 => ⟨hl.trans h2 h1, h, h2⟩⟩

/-- The function that is coded by an element of `bndC f` depends only on the degree, and on a cone its values are below those of `γ`. -/
theorem bndF_mem (hw : w ∈ bndC f) : bndF l f w ∈ Fnd l ∧ CLt (bndF l f w) γ := by
  obtain ⟨hwR, hc, hinv⟩ := mem_bndC.1 hw
  have hk := tg_mem hwR
  have h1 : ∀ y, y ∈ Rl V → ¬ Dg (odd w) y → app (bndF l f w) y = ∅ := fun y hy h => by
    rw [bndF, app_lam hy]; exact eq_empty_iff.2 fun β hβ => h ((mem_sep).1 hβ).2.1
  refine ⟨mem_Fnd.2 ⟨(isFn_lam _).isFunc fun y hy => ?_, fun x hx y hy hxy hyx => ?_⟩, odd w, odd_mem hwR, fun y hy h => ?_⟩
  · change app (bndF l f w) y ∈ l
    by_cases h : Dg (odd w) y
    · rw [app_bndF hl hγ hf hw hy h]; exact (omRk_mem hl hγ hf (cf_mem hc.1 hy) hk).2
    · rw [h1 y hy h]
      have h2 := (omRk_mem hl hγ hf hy hk).2
      exact (isOrd_empty.mem_or_subset hl).resolve_right fun h3 => notMem_empty _ (h3 _ h2)
  · by_cases h : Dg (odd w) x
    · have h' := h.trans hxy
      rw [app_bndF hl hγ hf hw hx h, app_bndF hl hγ hf hw hy h']
      have hcx := cf_mem hc.1 hx
      have hcy := cf_mem hc.1 hy
      have h2 : Dg (cf (odd w) x) (cf (odd w) y) := ((IsPt.cf_dg h).trans hxy).trans (hc.dg_cf hy)
      have h3 : Dg (cf (odd w) y) (cf (odd w) x) := ((IsPt.cf_dg h').trans hyx).trans (hc.dg_cf hx)
      have hx' := cf_mem_rg (c := odd w) hx
      have hy' := cf_mem_rg (c := odd w) hy
      exact Subset.antisymm ((omCmp_iff' hf hcx hcy hk hk).1 (hinv _ _ hx' hy' h2 h3)) ((omCmp_iff' hf hcy hcx hk hk).1 (hinv _ _ hy' hx' h3 h2))
    · rw [h1 x hx h, h1 y hy fun h2 => h (h2.trans hyx)]
  · beta_reduce
    rw [app_bndF hl hγ hf hw hy h, (mem_Fnd.1 hγ).2 y hy _ (cf_mem hc.1 hy) (hc.dg_cf hy) (IsPt.cf_dg h)]
    exact (omRk_mem hl hγ hf (cf_mem hc.1 hy) hk).1

/-- **Every function below `γ` has a code**, up to equality on a cone. -/
theorem AD.exists_bndC (h : AD V) {g : V} (hg : g ∈ Fnd l) (hgγ : CLt g γ) : ∃ w, w ∈ bndC f ∧ CEq (bndF l f w) g := by
  obtain ⟨z, hz, h1⟩ := hgγ
  have hm : ∀ x, x ∈ sep (Rl V) (Dg z) ↔ x ∈ Rl V ∧ Dg z x := fun x => mem_sep
  -- on a cofinal set of reals the value of `g` is the rank of a fixed number `k`
  obtain ⟨k, hk, h2⟩ := h.exists_cofinal_piece (Z := sep (Rl V) (Dg z)) (P := fun k x => app g x = omRk (app f x) k)
    (fun y hy => ⟨jn z y, (hm _).2 ⟨jn_mem hz hy, ((dg_jn_iff hz hy).1 (.refl _)).1⟩, ((dg_jn_iff hz hy).1 (.refl _)).2⟩) fun x hx => by
      obtain ⟨hx, hzx⟩ := (hm x).1 hx
      obtain ⟨e, he⟩ := hf x hx
      obtain ⟨k, hk, h3⟩ := he.1.2.2 _ (h1 x hx hzx)
      exact ⟨k, hk, by rw [he.omRk_eq hk, h3]⟩
  obtain ⟨c, hc, h3⟩ := h.exists_pt (fun x hx => ((hm x).1 ((mem_sep).1 hx).1).1) h2
  have h4 : ∀ x, x ∈ rg c → x ∈ Rl V ∧ app g x = omRk (app f x) k := fun x hx => ⟨rg_subset hc.1 x hx, ((mem_sep).1 (h3 x hx)).2⟩
  have hgi := (mem_Fnd.1 hg).2
  have hw : SetModel.mk k c ∈ bndC f := by
    refine mem_bndC.2 ⟨mk_mem hk hc.1, ?_⟩
    rw [odd_mk hk hc.1, tg_mk hk hc.1]
    refine ⟨hc, fun x y hx hy hxy hyx => ?_⟩
    obtain ⟨hxR, h5⟩ := h4 x hx
    obtain ⟨hyR, h6⟩ := h4 y hy
    rw [omCmp_iff' hf hxR hyR hk hk, ← h5, ← h6, hgi x hxR y hyR hxy hyx]
    exact Subset.refl _
  refine ⟨_, hw, c, hc.1, fun y hy hcy => ?_⟩
  have h5 := app_bndF hl hγ hf hw hy (by rwa [odd_mk hk hc.1])
  rw [odd_mk hk hc.1, tg_mk hk hc.1] at h5
  beta_reduce
  rw [h5, ← (h4 _ (cf_mem_rg hy)).2]
  exact hgi _ (cf_mem hc.1 hy) y hy (IsPt.cf_dg hcy) (hc.dg_cf hy)

/-- **The bounding lemma: the length.** Let `γ` be a function from the reals to the ordinal `l` that depends only on the degree, and let `f(x)` code a prewellorder of `ω` of length `γ(x)`, for all
reals `x`. Under AD the rank of `γ` in the order modulo the cone filter is the length of the prewellorder `bndR f` of the set `bndC f`. -/
theorem AD.exists_isNm_bndC (h : AD V) (hc : IsUltRk l c) :
    ∃ g, IsNm (bndC f) g (app c γ) ∧ (∀ w, w ∈ bndC f → app g w = app c (bndF l f w)) ∧ ∀ w w', w ∈ bndC f → w' ∈ bndC f → (jn w w' ∈ bndR f ↔ app g w ⊆ app g w') := by
  have h1 : ∀ {w}, w ∈ bndC f → app (lam (bndC f) fun w => app c (bndF l f w)) w = app c (bndF l f w) := fun hw => app_lam hw
  refine ⟨lam (bndC f) fun w => app c (bndF l f w), ⟨hc.isOrd_app hl hγ, (isFn_lam _).isFunc fun w hw => ?_, fun ξ hξ => ?_⟩, fun w hw => h1 hw, fun w w' hw hw' => ?_⟩
  · rw [h1 hw, hc.mem_iff hγ]
    exact ⟨_, (bndF_mem hl hγ hf hw).1, (bndF_mem hl hγ hf hw).2, rfl⟩
  · obtain ⟨g, hg, h2, rfl⟩ := (hc.mem_iff hγ).1 hξ
    obtain ⟨w, hw, h3⟩ := AD.exists_bndC hl hγ hf h hg h2
    exact ⟨w, hw, by rw [h1 hw]; exact (hc.app_eq_iff h hl (bndF_mem hl hγ hf hw).1 hg).2 h3⟩
  · have hF := (bndF_mem hl hγ hf hw).1
    have hF' := (bndF_mem hl hγ hf hw').1
    obtain ⟨hwR, hp, -⟩ := mem_bndC.1 hw
    obtain ⟨hwR', hp', -⟩ := mem_bndC.1 hw'
    rw [jn_mem_bndR hw hw', h1 hw, h1 hw']
    -- both sides say that the values of the first function are at most those of the second one, on a cone
    have h2 : (Cn Dg fun y => OmCmp (app f (cf (odd w) y)) (tg w) (app f (cf (odd w') y)) (tg w')) ↔ Cn Dg fun y => app (bndF l f w) y ⊆ app (bndF l f w') y := by
      have h3 := (cn_cone (D := Dg) (odd_mem hwR)).and isDegree_Dg (cn_cone (odd_mem hwR'))
      have h4 : ∀ y, y ∈ Rl V → Dg (odd w) y ∧ Dg (odd w') y → (OmCmp (app f (cf (odd w) y)) (tg w) (app f (cf (odd w') y)) (tg w') ↔ app (bndF l f w) y ⊆ app (bndF l f w') y) :=
        fun y hy h5 => by
          rw [omCmp_iff' hf (cf_mem hp.1 hy) (cf_mem hp'.1 hy) (tg_mem hwR) (tg_mem hwR'), app_bndF hl hγ hf hw hy h5.1, app_bndF hl hγ hf hw' hy h5.2]
      exact ⟨fun h5 => (h5.and isDegree_Dg h3).mono fun y hy h6 => (h4 y hy h6.2).1 h6.1, fun h5 => (h5.and isDegree_Dg h3).mono fun y hy h6 => (h4 y hy h6.2).2 h6.1⟩
    rw [h2]
    have hO := hc.isOrd_app hl hF
    have hO' := hc.isOrd_app hl hF'
    have h5 : ∀ {g y}, g ∈ Fnd l → y ∈ Rl V → IsOrd (app g y) := fun hg hy => hl.mem ((mem_Fnd.1 hg).1.app_mem hy)
    constructor
    · intro h3
      refine (hO.mem_or_subset hO').elim (fun h6 => hO'.1 _ h6) fun h6 => ?_
      rcases hO.trichotomy hO' with h7 | h7 | h7
      · exact hO'.1 _ h7
      · exact h7 ▸ Subset.refl _
      · obtain ⟨e, he, h8, h9⟩ := (hc.mem_iff hF).1 h7
        have h10 := (hc.app_eq_iff h hl hF' he).1 h9
        obtain ⟨y, hy, ⟨h11, h12⟩, h13⟩ := Cn.exists isDegree_Dg ((h3.and isDegree_Dg h8).and isDegree_Dg h10)
        exact (mem_irrefl _ (h13 ▸ h11 _ h12)).elim
    · intro h3
      rcases cone_trichotomy h hl hF hF' with h6 | h6 | h6
      · exact Cn.mono h6 fun y hy h7 => (h5 hF' hy).1 _ h7
      · exact Cn.mono h6 fun y hy h7 => h7 ▸ Subset.refl _
      · exact (mem_irrefl _ (h3 _ ((hc.mem_iff hF).2 ⟨_, hF', h6, rfl⟩))).elim

end Length

/-! ### The complexity of the prewellorder -/

section Complexity

variable {Γ f s x y : V}

/-- The rows of `s` are the members of the list `tvD y` of the closure of the real `y`. -/
def TvS (y s : V) : Prop := (∀ j, j ∈ (omega : V) → ¬ IsTri j → row j s = y) ∧ ∀ a, a ∈ (omega : V) → ∀ m, m ∈ (omega : V) → ∀ i, i ∈ (omega : V) →
  (a = ∅ → row (pr a (pr m i)) s = evn (row m s)) ∧ (a = succ ∅ → row (pr a (pr m i)) s = odd (row m s)) ∧
  (a = succ (succ ∅) → row (pr a (pr m i)) s = jn (row m s) (row i s)) ∧ (a ≠ ∅ → a ≠ succ ∅ → a ≠ succ (succ ∅) → row (pr a (pr m i)) s = cf (row m s) (row i s))

theorem tvS_iff : TvS y s ↔ ∀ t, t ∈ (omega : V) → row t s = tvD y t := by
  have key : ∀ {a u w b : V}, ((a = ∅ → b = evn u) ∧ (a = succ ∅ → b = odd u) ∧ (a = succ (succ ∅) → b = jn u w) ∧ (a ≠ ∅ → a ≠ succ ∅ → a ≠ succ (succ ∅) → b = cf u w)) ↔ b = opnD a u w := by
    intro a u w b
    have h1 : succ (∅ : V) ≠ ∅ := succ_ne_empty _
    have h2 : succ (succ (∅ : V)) ≠ ∅ := succ_ne_empty _
    have h3 : succ (succ (∅ : V)) ≠ succ ∅ := fun h => h1 (succ_inj h)
    by_cases h4 : a = ∅
    · subst h4; rw [opnD_zero]; exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun h5 => (h1 h5.symm).elim, fun h5 => (h2 h5.symm).elim, fun h5 => (h5 rfl).elim⟩⟩
    by_cases h5 : a = succ ∅
    · subst h5; rw [opnD_one]; exact ⟨fun h => h.2.1 rfl, fun h => ⟨fun h5 => (h1 h5).elim, fun _ => h, fun h5 => (h3 h5.symm).elim, fun _ h5 => (h5 rfl).elim⟩⟩
    by_cases h6 : a = succ (succ ∅)
    · subst h6; rw [opnD_two]; exact ⟨fun h => h.2.2.1 rfl, fun h => ⟨fun h5 => (h2 h5).elim, fun h5 => (h3 h5).elim, fun _ => h, fun _ _ h5 => (h5 rfl).elim⟩⟩
    · rw [opnD, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
      exact ⟨fun h => h.2.2.2 h4 h5 h6, fun h => ⟨fun h7 => (h4 h7).elim, fun h7 => (h5 h7).elim, fun h7 => (h6 h7).elim, fun _ _ _ => h⟩⟩
  constructor
  · rintro ⟨h1, h2⟩ t ht
    exact tvD_induction (P := fun t => row t s = tvD y t) (fun t ht h => by rw [h1 t ht h, tvD_of_not y h])
      (fun j m i hj hm hi h3 h4 => by rw [key.1 (h2 j hj m hm i hi), tvD_pr y hj hm hi, h3, h4]) ht
  · intro h
    refine ⟨fun j hj h1 => by rw [h j hj, tvD_of_not y h1], fun a ha m hm i hi => key.2 ?_⟩
    rw [h _ (pr_mem ha (pr_mem hm hi)), tvD_pr y ha hm hi, h m hm, h i hi]

/-- The degree in terms of real quantifiers. -/
theorem dg_iff_exists_tvS (hy : y ∈ Rl V) : Dg x y ↔ ∃ s, s ∈ Rl V ∧ TvS y s ∧ ∃ t, t ∈ (omega : V) ∧ x = row t s := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs, h⟩ := exists_row (f := lam omega (tvD y)) ((isFn_lam _).isFunc fun t ht => by rw [app_lam ht]; exact tvD_mem hy ht)
    have h1 : ∀ t, t ∈ (omega : V) → row t s = tvD y t := fun t ht => by rw [h t ht, app_lam ht]
    exact ⟨s, hs, tvS_iff.2 h1, t, ht, (h1 t ht).symm⟩
  · rintro ⟨s, -, h, t, ht, rfl⟩
    exact ⟨t, ht, tvS_iff.1 h t ht⟩

/-- **The degree is given by a set in every pointclass that is closed under complements.** -/
theorem IsSdPtCl.inP_dg (hΓ : IsSdPtCl Γ) {x y : V → V} (hx : InR Γ x) (hy : InR Γ y) : InP Γ fun v => Dg (x v) (y v) := by
  have h1 : InN Γ fun _ => succ (∅ : V) := hΓ.inN_const (succ_mem_omega empty_mem_omega)
  have h2 : InN Γ fun _ => succ (succ (∅ : V)) := hΓ.inN_const (succ_mem_omega (succ_mem_omega empty_mem_omega))
  have h3 : ∀ {z : V → V}, InN Γ z → InP Γ fun v => IsTri (z v) := fun hz => hΓ.relN (R := IsTri) hz
  have h4 : InP Γ fun v => ∃ s, s ∈ Rl V ∧ TvS (y v) s ∧ ∃ t, t ∈ (omega : V) ∧ x v = row t s := by unfold TvS; prove_inp
  exact h4.congr fun v hv => dg_iff_exists_tvS (hy.mem hv)

macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsSdPtCl.inP_dg (by assumption) ?_ ?_)

/-- A pointclass that is closed under complements is closed under quantifiers over cones. -/
theorem IsSdPtCl.inP_cn (hΓ : IsSdPtCl Γ) {P : V → V → Prop} (h : InP Γ fun w => P (evn w) (odd w)) : InP Γ fun v => Cn Dg (P v) := by
  unfold Cn
  have h1 : InP Γ fun w => P (evn (evn w)) (odd w) := (hΓ.comp_ct h (t := fun w => jn (evn (evn w)) (odd w)) (CtT.jn (CtT.evn (CtT.evn CtT.id)) (CtT.odd CtT.id))).congr fun w hw => by
    rw [evn_jn (evn_mem (evn_mem hw)) (odd_mem hw), odd_jn (evn_mem (evn_mem hw)) (odd_mem hw)]
  refine hΓ.ex' (hΓ.all' (hΓ.imp ?_ h1))
  prove_inp

theorem IsSdPtCl.inP_isPt (hΓ : IsSdPtCl Γ) {x : V → V} (hx : InR Γ x) : InP Γ fun v => IsPt (x v) := by
  refine InP.congr (P := fun v => ∀ w, w ∈ Rl V → Dg (jn (x v) w) (cf (x v) w)) ?_ fun v hv => and_iff_right (hx.mem hv)
  prove_inp

theorem IsSdPtCl.inP_omCmp (hΓ : IsSdPtCl Γ) {x k y m : V → V} (hx : InR Γ x) (hk : InN Γ k) (hy : InR Γ y) (hm : InN Γ m) : InP Γ fun v => OmCmp (x v) (k v) (y v) (m v) := by
  unfold OmCmp OmLe; prove_inp

/-- **The bounding lemma: the complexity.** A pointclass that is closed under complements and contains the graph of `f` contains the set `bndC f` of the codes and their prewellorder `bndR f`. -/
theorem IsSdPtCl.bndR_mem (hΓ : IsSdPtCl Γ) (hf : InR Γ (app f)) : bndC f ∈ Γ ∧ bndR f ∈ Γ := by
  have h1 : InP Γ fun v => v ∈ bndC f := by
    refine InP.congr (P := fun v => IsPt (odd v) ∧ ∀ a, a ∈ Rl V → ∀ b, b ∈ Rl V → Dg (cf (odd v) a) (cf (odd v) b) → Dg (cf (odd v) b) (cf (odd v) a) →
      OmCmp (app f (cf (odd v) a)) (tg v) (app f (cf (odd v) b)) (tg v)) ?_ fun v hv => ?_
    · refine hΓ.and (hΓ.inP_isPt ?_) (hΓ.all' (hΓ.all' (hΓ.imp ?_ (hΓ.imp ?_ (hΓ.inP_omCmp ?_ ?_ ?_ ?_))))) <;> prove_inp
    · rw [mem_bndC, and_iff_right hv]
      refine and_congr_right fun _ => ⟨fun h a ha b hb => h _ _ (cf_mem_rg ha) (cf_mem_rg hb), fun h x y hx hy => ?_⟩
      obtain ⟨a, ha, rfl⟩ := mem_rg.1 hx
      obtain ⟨b, hb, rfl⟩ := mem_rg.1 hy
      exact h a ha b hb
  have h2 := h1.mem hΓ.toIsPtCl bndC_subset
  refine ⟨h2, InP.sep_mem hΓ.toIsPtCl (hΓ.and (hΓ.and ?_ ?_) (hΓ.inP_cn (P := fun v y => OmCmp (app f (cf (odd (evn v)) y)) (tg (evn v)) (app f (cf (odd (odd v)) y)) (tg (odd v)))
    (hΓ.inP_omCmp ?_ ?_ ?_ ?_)))⟩ <;> prove_inp

/-- The complexity for a function whose graph is given as a set of reals. -/
theorem IsSdPtCl.bndR_mem_of_graph (hΓ : IsSdPtCl Γ) (hf : IsFunc f (Rl V) (Rl V)) (h : sep (Rl V) (fun w => odd w = app f (evn w)) ∈ Γ) : bndC f ∈ Γ ∧ bndR f ∈ Γ :=
  hΓ.bndR_mem ⟨fun v hv => ⟨_, hf.app_mem hv, rfl⟩, inP_sep h⟩

end Complexity

/-! ### Uniform definitions and absoluteness -/

section Uniform

variable {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.omLe (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => OmLe (f A c) (g A c) (h A c) := by unfold SetModel.OmLe; prove_up

@[defnu] protected theorem UP.isOmNm (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => IsOmNm (f A c) (g A c) (h A c) := by unfold SetModel.IsOmNm; prove_up

@[defnu] protected theorem UT.omRk (hf : UT f) (hg : UT g) : UT fun A c => omRk (f A c) (g A c) := by unfold SetModel.omRk; prove_up

@[defnu] protected theorem UP.omCmp (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) : UP fun A c => OmCmp (f A c) (g A c) (h A c) (k A c) := by unfold SetModel.OmCmp; prove_up

@[defnu] protected theorem UT.bndC (hf : UT f) : UT fun A c => bndC (f A c) := by unfold SetModel.bndC; prove_up

@[defnu] protected theorem UT.bndR (hf : UT f) : UT fun A c => bndR (f A c) := by unfold SetModel.bndR; prove_up

@[defnu] protected theorem UT.bndF (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => bndF (f A c) (g A c) (h A c) := by unfold SetModel.bndF; prove_up

end Uniform

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem omLe_iff {x i j : W} : OmLe (e x) (e i) (e j) ↔ OmLe x i j := by unfold OmLe; rw [← e.map_pr, ← e.map_app, ← e.map_empty, Ne, e.eq_iff]

variable (hR : e (Rl W) = Rl U)

include hR

theorem omCmp_iff {x k y m : W} : OmCmp (e x) (e k) (e y) (e m) ↔ OmCmp x k y m := by
  unfold OmCmp
  rw [← hR, e.exists_mem]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  rw [← e.map_omega, e.forall_mem, e.forall_mem]
  refine and_congr (forall₂_congr fun i _ => by rw [← e.map_app, e.omLe_iff, e.omLe_iff]) (forall₂_congr fun i _ => ?_)
  rw [e.forall_mem]
  exact forall₂_congr fun j _ => by rw [← e.map_app, ← e.map_app, e.omLe_iff, e.omLe_iff, e.omLe_iff, e.omLe_iff]

/-- **The codes of the bounding lemma are absolute** between models with the same reals. -/
theorem map_bndC (f : W) : e (bndC f) = bndC (e f) := by
  rw [bndC, e.map_sep (P' := fun w => IsPt (odd w) ∧ ∀ x y, x ∈ rg (odd w) → y ∈ rg (odd w) → Dg x y → Dg y x → OmCmp (app (e f) x) (tg w) (app (e f) y) (tg w)) fun w _ => ?_, hR]
  · rfl
  · rw [← e.map_odd, e.isPt_iff hR, ← e.map_rg hR, ← e.map_tg]
    refine and_congr_right fun _ => ⟨fun h x y hx hy hxy hyx => ?_, fun h x y hx hy hxy hyx => ?_⟩
    · have := h (e x) (e y) (e.mem_iff.2 hx) (e.mem_iff.2 hy) (e.dg_iff.2 hxy) (e.dg_iff.2 hyx)
      rwa [← e.map_app, ← e.map_app, e.omCmp_iff hR] at this
    · obtain ⟨x', hx', rfl⟩ := e.mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := e.mem_map.1 hy
      rw [← e.map_app, ← e.map_app, e.omCmp_iff hR]
      exact h x' y' hx' hy' (e.dg_iff.1 hxy) (e.dg_iff.1 hyx)

/-- **The prewellorder of the bounding lemma is absolute** between models with the same reals. -/
theorem map_bndR (f : W) : e (bndR f) = bndR (e f) := by
  rw [bndR, e.map_sep (P' := fun w => (evn w ∈ bndC (e f) ∧ odd w ∈ bndC (e f)) ∧
    Cn Dg fun y => OmCmp (app (e f) (cf (odd (evn w)) y)) (tg (evn w)) (app (e f) (cf (odd (odd w)) y)) (tg (odd w))) fun w _ => ?_, hR]
  · rfl
  · rw [← e.map_bndC hR, ← e.map_evn, ← e.map_odd, e.mem_iff, e.mem_iff, ← e.map_odd, ← e.map_odd, ← e.map_tg, ← e.map_tg]
    refine and_congr_right fun _ => ?_
    unfold Cn
    rw [← hR, e.exists_mem]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    rw [e.forall_mem]
    exact forall₂_congr fun z _ => by
      beta_reduce
      rw [e.dg_iff, ← e.map_cf, ← e.map_cf, ← e.map_app, ← e.map_app, e.omCmp_iff hR]

/-- **The bounding lemma for a function of a submodel.** Let `U` be a model of AD, and `W` a submodel
with the same reals that contains `f`. The rank in `U` of a function `γ` of `U` with prewellorders
coded by `f` is an ordinal of `W`, and it is the length of the prewellorder `bndR f` in `W`. -/
theorem exists_isNm_bndC (h : AD U) {f : W} {l c γ : U} (hl : IsOrd l) (hc : IsUltRk l c) (hγ : γ ∈ Fnd l) (hf : ∀ x, x ∈ Rl U → ∃ g, IsOmNm (app (e f) x) g (app γ x)) :
    ∃ g α, IsNm (bndC f) g α ∧ e α = app c γ ∧ ∀ w w', w ∈ bndC f → w' ∈ bndC f → (jn w w' ∈ bndR f ↔ app g w ⊆ app g w') := by
  obtain ⟨g, hg, -, h1⟩ := AD.exists_isNm_bndC hl hγ hf h hc
  rw [← e.map_bndC hR] at hg h1
  have h2 : ∀ w w', w ∈ bndC f → w' ∈ bndC f → (jn w w' ∈ bndR f ↔ app g (e w) ⊆ app g (e w')) := fun w w' hw hw' => by
    rw [← h1 _ _ (e.mem_iff.2 hw) (e.mem_iff.2 hw'), ← e.map_bndR hR, ← e.map_jn_all, e.mem_iff]
  have hO : ∀ w, w ∈ bndC f → IsOrd (app g (e w)) := fun w hw => hg.isOrd_app (e.mem_iff.2 hw)
  obtain ⟨g', α, hg', h3⟩ := exists_norm (X := bndC f) (R := fun w w' => jn w w' ∈ bndR f) (fun w w' hw hw' => by
      rw [h2 w w' hw hw', h2 w' w hw' hw]
      rcases (hO w hw).trichotomy (hO w' hw') with h3 | h3 | h3
      · exact .inl ((hO w' hw').1 _ h3)
      · exact .inl (h3 ▸ Subset.refl _)
      · exact .inr ((hO w hw).1 _ h3))
    (fun x y z hx hy hz h3 h4 => by
      rw [h2 _ _ hx hy] at h3
      rw [h2 _ _ hy hz] at h4
      rw [h2 _ _ hx hz]; exact Subset.trans h3 h4) fun B hB ⟨x, hx⟩ => by
      obtain ⟨β, hβ, ⟨w, hw, rfl⟩, h3⟩ := (hO x (hB x hx)).exists_least (P := fun β => ∃ w, w ∈ e B ∧ app g w = β) ⟨e x, e.mem_iff.2 hx, rfl⟩
      obtain ⟨w', hw', rfl⟩ := e.mem_map.1 hw
      refine ⟨w', hw', fun y hy => (h2 _ _ (hB w' hw') (hB y hy)).2 ?_⟩
      rcases hβ.trichotomy (hO y (hB y hy)) with h4 | h4 | h4
      · exact (hO y (hB y hy)).1 _ h4
      · exact h4 ▸ Subset.refl _
      · exact (h3 _ h4 ⟨_, e.mem_iff.2 hy, rfl⟩).elim
  have h5 : IsNm (e (bndC f)) (e g') (e α) := ⟨e.isOrd_iff.2 hg'.1, e.isFunc_iff.2 hg'.2.1, e.forall_mem.2 fun β hβ => by
    obtain ⟨x, hx, rfl⟩ := hg'.2.2 β hβ
    exact ⟨e x, e.mem_iff.2 hx, (e.map_app ..).symm⟩⟩
  refine ⟨g', α, hg', (h5.unique hg fun x y hx hy => ?_).2, h3⟩
  obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
  obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
  rw [← e.map_app, ← e.map_app, e.subset_iff, ← h3 x y hx' hy', h2 x y hx' hy']

end EndEmb

end SetModel
