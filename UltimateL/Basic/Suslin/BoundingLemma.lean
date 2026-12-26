module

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
  ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → ¬ OmLe u k i → ¬ OmLe u k j → (OmLe u i j ↔ OmLe v (app h i) (app h j))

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
          rw [← h'.not_omLe_iff (he'.app_mem hj) (he'.app_mem hi), ← h2 i j hi hj hik' ((h.not_omLe_iff hj hk).2 hjk), h.not_omLe_iff hj hi]; exact hz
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
    refine ⟨e, mem_Rl.2 ((isFn_lam _).isFunc fun i hi => (he i hi).1), fun i hi hik => ?_, fun i j hi hj hik hjk => ?_⟩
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

end SetModel
