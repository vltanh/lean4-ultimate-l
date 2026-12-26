module

public import UltimateL.Basic.Suslin.GoodTreeDefs
public import UltimateL.Basic.Suslin.TreeScale
public import UltimateL.Basic.Suslin.TreeSections

/-!
# A good tree on the largest Suslin cardinal

Let `S : SuslinTop V` be a largest class of Suslin sets of reals, with the complete set `X = S.X` and `δ = S.δ`.

* `IsReg.exists_isNm`: a function to a regular cardinal `δ` with unbounded values has the order relation of a function onto `δ`.
* `tsc_seT`: the scale of the section of a tree at a real `e` is the scale of the tree at the pairs `⟨e, x⟩`.
* `SuslinTop.fixed_point`: for a Suslin relation `Q` between reals there is a real `e` such that `cf e v ∈ X` if and only if `Q e v`, for all reals `v`.
* `SecU X e w`: the set of the reals `w` whose section at `0` consists of the pairs `⟨c, v⟩` with `cf c v ∈ X`, and whose section at `j + 1` is `{v : cf e ⟨j, v⟩ ∈ X}`. This set is the projection
  of a tree `T e`, uniformly in `e`, so the relations of the scale of `T e`, the codes of comparisons, and the list of the traces of the types over `T e` are Suslin relations of `e`. The fixed
  point `e` makes them the sections of the set itself.
* `SuslinTop.exists_isGT`: for the fixed point, `T e` is a good tree on `ω × δ` in the sense of `IsGT`, and `Last` holds.

## References

* A. S. Kechris, *AD and projective ordinals*, Cabal Seminar.
* Y. N. Moschovakis, *Descriptive set theory*, Sections 3H, 4C, 7D.
* J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Norms onto a regular cardinal -/

/-- **An unbounded function to a regular cardinal** has the same order relation as a function onto that cardinal. -/
theorem IsReg.exists_isNm {δ X N : V} (hδ : IsReg δ) (hN : IsFunc N X δ) (hu : ∀ γ, γ ∈ δ → ∃ x, x ∈ X ∧ app N x ∉ γ) :
    ∃ g, IsNm X g δ ∧ ∀ x y, x ∈ X → y ∈ X → (app N x ⊆ app N y ↔ app g x ⊆ app g y) := by
  have hδo := hδ.1.1
  have hO : ∀ x, x ∈ X → IsOrd (app N x) := fun x hx => hδo.mem (hN.app_mem hx)
  obtain ⟨g, α, hg, h1⟩ := exists_norm (X := X) (R := fun x y => app N x ⊆ app N y) (fun x y hx hy => ((hO x hx).mem_or_subset (hO y hy)).imp (fun h => (hO y hy).1 _ h) id)
    (fun _ _ _ _ _ _ h h' => Subset.trans h h') fun B hB ⟨x₀, hx₀⟩ => by
      obtain ⟨ξ, hξ, ⟨x, hx, rfl⟩, h2⟩ := (hO x₀ (hB _ hx₀)).exists_least (P := fun ξ => ∃ x, x ∈ B ∧ app N x = ξ) ⟨_, hx₀, rfl⟩
      exact ⟨x, hx, fun y hy => ((hO y (hB y hy)).not_mem_iff hξ).1 fun h3 => h2 _ h3 ⟨y, hy, rfl⟩⟩
  have h2 : ∀ x y, x ∈ X → y ∈ X → (app N x ∈ app N y ↔ app g x ∈ app g y) := fun x y hx hy => by
    rw [hg.mem_iff hx hy, ← h1 y x hy hx, ← (hO x hx).not_mem_iff (hO y hy), not_not]
  -- the values of `g` are at most those of `N`
  have h3 : ∀ x, x ∈ X → app g x ⊆ app N x := fun x hx => by
    refine IsOrd.induction (P := fun β => ∀ x, x ∈ X → app N x = β → app g x ⊆ app N x) (fun β _ ih x hx hxβ ξ hξ => ?_) (hO x hx) (by prove_def) x hx rfl
    obtain ⟨y, hy, rfl⟩ := hg.2.2 ξ (hg.1.1 _ (hg.2.1.app_mem hx) _ hξ)
    have h4 := (h2 y x hy hx).2 hξ
    exact (hg.isOrd_app hy).mem_of_subset_of_mem (hO x hx) (ih _ (hxβ ▸ h4) y hy rfl) h4
  have h4 : α = δ := by
    rcases hg.1.trichotomy hδo with h | h | h
    · -- the inverse of `g` is cofinal in `δ`
      obtain ⟨f, hf, h5⟩ := exists_fn_of_unique (R := fun β ξ => ∃ x, x ∈ X ∧ app g x = β ∧ app N x = ξ) α (fun β hβ => by
        obtain ⟨x, hx, h6⟩ := hg.2.2 β hβ; exact ⟨_, x, hx, h6, rfl⟩) (fun β _ ξ ξ' ⟨x, hx, h6, h7⟩ ⟨y, hy, h8, h9⟩ => by
          rw [← h7, ← h9]
          exact Subset.antisymm ((h1 x y hx hy).2 (by rw [h6, h8]; exact Subset.refl _)) ((h1 y x hy hx).2 (by rw [h6, h8]; exact Subset.refl _)))
      obtain ⟨γ, hγ, h6⟩ := hδ.2 α h f (hf.isFunc fun β hβ => by obtain ⟨x, hx, -, h7⟩ := h5 β hβ; exact h7 ▸ hN.app_mem hx)
      obtain ⟨x, hx, h7⟩ := hu γ hγ
      obtain ⟨y, hy, h8, h9⟩ := h5 _ (hg.2.1.app_mem hx)
      refine (h7 ?_).elim
      rw [Subset.antisymm ((h1 x y hx hy).2 (h8 ▸ Subset.refl _)) ((h1 y x hy hx).2 (h8 ▸ Subset.refl _)), h9]
      exact h6 _ (hg.2.1.app_mem hx)
    · exact h
    · obtain ⟨x, hx, h5⟩ := hg.2.2 δ h
      have h6 := h3 x hx
      rw [h5] at h6
      exact (mem_irrefl _ (h6 _ (hN.app_mem hx))).elim
  exact ⟨g, h4 ▸ hg, h1⟩

/-! ### The scale of a section -/

section TscSeT

variable {R δ e x y m : V} (hR : IsTreeOn R δ) (he : e ∈ Rl V)

include hR he

theorem lmb_seT (hx : x ∈ Rl V) : lmb (seT R δ e) δ x = lmb R δ (jn e x) := by
  rw [lmb, lmb]
  congr 1
  refine SetModel.ext fun b => ?_
  rw [mem_sep, mem_sep]
  refine and_congr_right fun _ => ?_
  unfold IsLeftmost
  simp only [isBranch_seT_iff hR he hx]

/-- The scale of the section of `R` at `e` is the scale of `R` at the pairs `⟨e, x⟩`. -/
theorem tsc_seT (hm : m ∈ (omega : V)) (hx : x ∈ proj (seT R δ e) δ) : app (app (tsc (seT R δ e) δ) m) x = app (app (tsc R δ) m) (jn e x) := by
  have hx' := mem_Rl.2 (mem_proj.1 hx).1
  rw [app_tsc hm hx, app_tsc hm ((mem_proj_seT hR he hx').1 hx), lmb_seT hR he hx']

end TscSeT

/-- **A scale with a change of its first norm.** If `ψ` is a scale on `U` with the relations `LeN a U m`, `LeN b U m`, and the function `g` onto `κ` has the order relation of the first norm, then
there are norms onto `κ` as in `IsGTNorms`. -/
theorem exists_isGTNorms {a b κ U ψ g : V} (hψ : IsSemiscale ψ U)
    (hlsc : ∀ s x m, m ∈ (omega : V) → IsFunc s omega U → x ∈ Rl V → ConvR s x → (∀ m, m ∈ (omega : V) → EvConst (app ψ m) s) →
      ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → app (app ψ m) x ⊆ app (app ψ m) (app s i))
    (hg : IsNm U g κ) (hg' : ∀ x y, x ∈ U → y ∈ U → (app (app ψ ∅) x ⊆ app (app ψ ∅) y ↔ app g x ⊆ app g y))
    (hle : ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (LeN a U m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app ψ m) x ⊆ app (app ψ m) y)))
    (hlt : ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (LeN b U m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app ψ m) x ∈ app (app ψ m) y))) :
    ∃ φ, IsGTNorms a b κ U φ := by
  obtain ⟨φ, h0, h1⟩ : ∃ φ : V, app φ ∅ = g ∧ ∀ m, m ∈ (omega : V) → m ≠ ∅ → app φ m = app ψ m := by
    classical
    have h : DT fun c : Fin 1 → V => if c 0 = ∅ then g else app ψ (c 0) := .ite (by prove_def) (by prove_def) (by prove_def)
    exact ⟨lam omega fun m => if m = ∅ then g else app ψ m, by rw [app_lam empty_mem_omega h, ite_eq_left rfl], fun m hm h' => by rw [app_lam hm h, ite_eq_right h']⟩
  have hF : ∀ m, m ∈ (omega : V) → IsFn (app φ m) U := fun m hm => by
    by_cases h : m = ∅
    · subst h; rw [h0]; exact hg.2.1.isFn
    · rw [h1 m hm h]; exact hψ.isFn m hm
  have hO : ∀ m x, m ∈ (omega : V) → x ∈ U → IsOrd (app (app φ m) x) := fun m x hm hx => by
    by_cases h : m = ∅
    · subst h; rw [h0]; exact hg.isOrd_app hx
    · rw [h1 m hm h]; exact hψ.isOrd m x hm hx
  have he : ∀ m x y, m ∈ (omega : V) → x ∈ U → y ∈ U → (app (app φ m) x ⊆ app (app φ m) y ↔ app (app ψ m) x ⊆ app (app ψ m) y) := fun m x y hm hx hy => by
    by_cases h : m = ∅
    · subst h; rw [h0]; exact (hg' x y hx hy).symm
    · rw [h1 m hm h]
  have h2 : ∀ m x y, m ∈ (omega : V) → x ∈ U → y ∈ U → (app (app φ m) x ∈ app (app φ m) y ↔ app (app ψ m) x ∈ app (app ψ m) y) := fun m x y hm hx hy => by
    rw [← not_iff_not, (hO m x hm hx).not_mem_iff (hO m y hm hy), (hψ.isOrd m x hm hx).not_mem_iff (hψ.isOrd m y hm hy), he m y x hm hy hx]
  have h3 : ∀ s, IsFunc s omega U → (∀ m, m ∈ (omega : V) → EvConst (app φ m) s) → ∀ m, m ∈ (omega : V) → EvConst (app ψ m) s := fun s hs h4 m hm => by
    obtain ⟨N, hN, h5⟩ := h4 m hm
    refine ⟨N, hN, fun i hi hNi => Subset.antisymm ((he m _ _ hm (hs.app_mem hi) (hs.app_mem hN)).1 ?_) ((he m _ _ hm (hs.app_mem hN) (hs.app_mem hi)).1 ?_)⟩ <;>
      rw [h5 i hi hNi] <;> exact Subset.refl _
  refine ⟨φ, ⟨hψ.sub, hF, hO, fun s x hs hx hc hv => hψ.lim s x hs hx hc (h3 s hs hv)⟩, fun s x m hm hs hx hc hv => ?_, fun β => ?_, fun m x y hm hx hy => ?_, fun m x y hm hx hy => ?_⟩
  · obtain ⟨N, hN, h4⟩ := hlsc s x m hm hs hx hc (h3 s hs hv)
    exact ⟨N, hN, fun i hi hNi => (he m _ _ hm (hψ.lim s x hs hx hc (h3 s hs hv)) (hs.app_mem hi)).2 (h4 i hi hNi)⟩
  · rw [h0]; exact ⟨hg.2.2 β, fun ⟨x, hx, h⟩ => h ▸ hg.2.1.app_mem hx⟩
  · rw [hle m x y hm hx hy]
    refine and_congr_right fun hx' => ?_
    by_cases hy' : y ∈ U
    · rw [he m x y hm hx' hy']
    · exact iff_of_true (.inl hy') (.inl hy')
  · rw [hlt m x y hm hx hy]
    refine and_congr_right fun hx' => ?_
    by_cases hy' : y ∈ U
    · rw [h2 m x y hm hx' hy']
    · exact iff_of_true (.inl hy') (.inl hy')

/-- The first norm of the scale of a tree compares the first values of the leftmost branches. -/
theorem tsc_empty_mem_iff {T l x y : V} (hl : IsOrd l) (hx : x ∈ proj T l) (hy : y ∈ proj T l) :
    app (app (tsc T l) ∅) x ∈ app (app (tsc T l) ∅) y ↔ app (lmb T l x) ∅ ∈ app (lmb T l y) ∅ := by
  rw [tsc_mem_iff hl empty_mem_omega hx hy]
  constructor
  · rintro ⟨k, hk, -, h⟩
    rcases mem_succ.1 hk with h1 | rfl
    · exact (notMem_empty k h1).elim
    · exact h
  · exact fun h => ⟨∅, mem_succ.2 (.inr rfl), by rw [rst_empty, rst_empty], h⟩

/-! ### The fixed point -/

/-- The section of the set at `0` is the set of the pairs `⟨c, v⟩` with `cf c v ∈ X`, and the section at `j + 1` is `{v : cf e ⟨j, v⟩ ∈ X}`. -/
def SecU (X e w : V) : Prop := (tg w = ∅ ∧ cf (evn (odd w)) (odd (odd w)) ∈ X) ∨ ∃ j, j ∈ (omega : V) ∧ tg w = succ j ∧ cf e (mk j (odd w)) ∈ X

@[defn] protected theorem DP.secU {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => SecU (f c) (g c) (h c) := by unfold SetModel.SecU; prove_def

theorem secU_zero {X e c v : V} (hc : c ∈ Rl V) (hv : v ∈ Rl V) : SecU X e (mk ∅ (jn c v)) ↔ cf c v ∈ X := by
  rw [SecU, tg_mk empty_mem_omega (jn_mem hc hv), odd_mk empty_mem_omega (jn_mem hc hv), evn_jn hc hv, odd_jn hc hv]
  exact ⟨fun h => h.elim (fun h => h.2) fun ⟨j, _, h, _⟩ => (notMem_empty j (h ▸ mem_succ.2 (.inr rfl))).elim, fun h => .inl ⟨rfl, h⟩⟩

theorem secU_succ {X e j v : V} (hj : j ∈ (omega : V)) (hv : v ∈ Rl V) : SecU X e (mk (succ j) v) ↔ cf e (mk j v) ∈ X := by
  rw [SecU, tg_mk (succ_mem_omega hj) hv, odd_mk (succ_mem_omega hj) hv]
  refine ⟨fun h => h.elim (fun h => (notMem_empty j (h.1 ▸ mem_succ.2 (.inr rfl))).elim) fun ⟨i, _, h, h1⟩ => ?_, fun h => .inr ⟨j, hj, rfl, h⟩⟩
  rwa [succ_inj h]

namespace SuslinTop

variable (S : SuslinTop V)

include S in
/-- **The recursion theorem for the complete Suslin set.** For a Suslin relation `Q` there is a real `e` with `cf e v ∈ X` if and only if `Q e v`, for all reals `v`. -/
theorem fixed_point {Q : V → V → Prop} (hQ : InP (susC V) fun w => Q (evn w) (odd w)) : ∃ e, e ∈ Rl V ∧ ∀ v, v ∈ Rl V → (cf e v ∈ S.X ↔ Q e v) := by
  have hΓ := S.ptCl
  obtain ⟨D, hD, h1⟩ : InP (susC V) fun w => Q (cf (evn w) (evn w)) (odd w) := by
    refine (hΓ.comp hQ (x := fun w => jn (cf (evn w) (evn w)) (odd w)) (by prove_inp)).congr fun w hw => ?_
    rw [evn_jn (cf_mem (evn_mem hw) (evn_mem hw)) (odd_mem hw), odd_jn (cf_mem (evn_mem hw) (evn_mem hw)) (odd_mem hw)]
  obtain ⟨f, hf, rfl⟩ := S.complete D (mem_susC.1 hD)
  obtain ⟨g, hg, h2⟩ := smn hf
  obtain ⟨c, hc, h3⟩ := exists_code_cts hg
  refine ⟨cf c c, cf_mem hc hc, fun v hv => ?_⟩
  have h4 := h1 (jn c v) (jn_mem hc hv)
  simp only [mem_pre, jn_mem hc hv, true_and, evn_jn hc hv, odd_jn hc hv] at h4
  rw [← h4, h3 c hc, h2 c v hc hv]

theorem inP_secU : InP (susC V) fun w => SecU S.X (evn w) (odd w) := by
  have hΓ := S.ptCl
  have hX := S.inP_X
  unfold SecU
  have h1 : ∀ {x : V → V}, InR (susC V) x → InP (susC V) fun v => x v ∈ S.X := fun h => hΓ.comp hX h
  refine hΓ.or (hΓ.and (by prove_inp) (h1 (by prove_inp))) (hΓ.exN (hΓ.and (by prove_inp) (h1 (by prove_inp))))

end SuslinTop

/-! ### The good tree -/

/-- The real `v` is a code `⟨m, z, z'⟩` with `x` below `z` and `z'`, and `⟨1, 0, x, z⟩` is below `⟨1, 0, x, z'⟩` in the relation number `m`. -/
def CdP (L : V → V → V → V → Prop) (e x v : V) : Prop := v = mk (tg v) (odd v) ∧ L e ∅ x (evn (odd v)) ∧ L e ∅ x (odd (odd v)) ∧
  L e (tg v) (mk (num 1) (mk ∅ (jn x (evn (odd v))))) (mk (num 1) (mk ∅ (jn x (odd (odd v)))))

/-- The real `v` is not a code `⟨m, z, z'⟩`, or one of the comparisons fails, expressed by the strict relations `L'`. -/
def CdN (L' : V → V → V → V → Prop) (e x v : V) : Prop := (∃ k, k ∈ (omega : V) ∧ app v k ≠ app (mk (tg v) (odd v)) k) ∨ L' e ∅ (evn (odd v)) x ∨ L' e ∅ (odd (odd v)) x ∨
  L' e (tg v) (mk (num 1) (mk ∅ (jn x (odd (odd v))))) (mk (num 1) (mk ∅ (jn x (evn (odd v)))))

theorem exists_app_ne_iff {x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) : ¬ x = y ↔ ∃ k, k ∈ (omega : V) ∧ app x k ≠ app y k := by
  constructor
  · intro h
    by_contra h1
    push Not at h1
    exact h ((mem_Rl.1 hx).ext (mem_Rl.1 hy) h1)
  · rintro ⟨k, -, h⟩ rfl; exact h rfl

/-- The relation of the recursion: the sections at `0` to `4` are the relations `L`, `L'` of a scale, the codes `⟨m, z, z'⟩` for the pairs with `L e m ⟨1, 0, x, z⟩ ⟨1, 0, x, z'⟩`, where `x` is
below `z` and `z'`, the other reals, and the relation `Z`. -/
def RecQ (L L' : V → V → V → V → Prop) (M Z : V → V → Prop) (e w : V) : Prop :=
  (tg w = num 0 ∧ L e (tg (odd w)) (evn (odd (odd w))) (odd (odd (odd w)))) ∨ (tg w = num 1 ∧ L' e (tg (odd w)) (evn (odd (odd w))) (odd (odd (odd w)))) ∨
  (tg w = num 2 ∧ M e (evn (odd w)) ∧ CdP L e (evn (odd w)) (odd (odd w))) ∨ (tg w = num 3 ∧ M e (evn (odd w)) ∧ CdN L' e (evn (odd w)) (odd (odd w))) ∨ (tg w = num 4 ∧ Z e (odd w))

theorem recQ_mk {L L' : V → V → V → V → Prop} {M Z : V → V → Prop} {e v : V} (hv : v ∈ Rl V) :
    (RecQ L L' M Z e (mk (num 0) v) ↔ L e (tg v) (evn (odd v)) (odd (odd v))) ∧ (RecQ L L' M Z e (mk (num 1) v) ↔ L' e (tg v) (evn (odd v)) (odd (odd v))) ∧
    (RecQ L L' M Z e (mk (num 2) v) ↔ M e (evn v) ∧ CdP L e (evn v) (odd v)) ∧ (RecQ L L' M Z e (mk (num 3) v) ↔ M e (evn v) ∧ CdN L' e (evn v) (odd v)) ∧
    (RecQ L L' M Z e (mk (num 4) v) ↔ Z e v) := by
  unfold RecQ
  simp only [tg_mk (num_mem_omega _) hv, odd_mk (num_mem_omega _) hv, num_eq_iff]
  simp

section Relations

variable {Γ : V} (hΓ : IsPtCl Γ)

include hΓ

theorem inP_recQ {L L' : V → V → V → V → Prop} {M Z : V → V → Prop}
    (hL : ∀ {e m x y : V → V}, InR Γ e → InN Γ m → InR Γ x → InR Γ y → InP Γ fun v => L (e v) (m v) (x v) (y v))
    (hL' : ∀ {e m x y : V → V}, InR Γ e → InN Γ m → InR Γ x → InR Γ y → InP Γ fun v => L' (e v) (m v) (x v) (y v))
    (hM : ∀ {e x : V → V}, InR Γ e → InR Γ x → InP Γ fun v => M (e v) (x v)) (hZ : InP Γ fun w => Z (evn w) (odd w)) : InP Γ fun w => RecQ L L' M Z (evn w) (odd w) := by
  have h1 : InP Γ fun w => CdP L (evn w) (evn (odd (odd w))) (odd (odd (odd w))) := by
    unfold CdP
    exact hΓ.and (by prove_inp) (hΓ.and (hL (by prove_inp) (by prove_inp) (by prove_inp) (by prove_inp)) (hΓ.and (hL (by prove_inp) (by prove_inp) (by prove_inp) (by prove_inp))
      (hL (by prove_inp) (by prove_inp) (by prove_inp) (by prove_inp))))
  have h2 : InP Γ fun w => CdN L' (evn w) (evn (odd (odd w))) (odd (odd (odd w))) := by
    unfold CdN
    exact hΓ.or (by prove_inp) (hΓ.or (hL' (by prove_inp) (by prove_inp) (by prove_inp) (by prove_inp)) (hΓ.or (hL' (by prove_inp) (by prove_inp) (by prove_inp) (by prove_inp))
      (hL' (by prove_inp) (by prove_inp) (by prove_inp) (by prove_inp))))
  have h3 : InP Γ fun w => Z (evn w) (odd (odd w)) := (hΓ.comp hZ (x := fun w => jn (evn w) (odd (odd w))) (by prove_inp)).congr fun w hw => by
    rw [evn_jn (evn_mem hw) (odd_mem (odd_mem hw)), odd_jn (evn_mem hw) (odd_mem (odd_mem hw))]
  unfold RecQ
  exact hΓ.or (hΓ.and (by prove_inp) (hL (by prove_inp) (by prove_inp) (by prove_inp) (by prove_inp))) (hΓ.or (hΓ.and (by prove_inp) (hL' (by prove_inp) (by prove_inp) (by prove_inp)
    (by prove_inp))) (hΓ.or (hΓ.and (by prove_inp) (hΓ.and (hM (by prove_inp) (by prove_inp)) h1)) (hΓ.or (hΓ.and (by prove_inp) (hΓ.and (hM (by prove_inp) (by prove_inp)) h2))
      (hΓ.and (by prove_inp) h3))))

end Relations

/-- **The codes of the comparisons**, for a set `U` whose sections at `1` and `2` are the relations of a sequence of functions to the ordinals. -/
theorem isGTCodes_of {U ψ e : V} {L L' : V → V → V → V → Prop} (hU : U ⊆ Rl V) (hO : ∀ m x, m ∈ (omega : V) → x ∈ U → IsOrd (app (app ψ m) x))
    (hL : ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (L e m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app ψ m) x ⊆ app (app ψ m) y)))
    (hL' : ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (L' e m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app ψ m) x ∈ app (app ψ m) y)))
    (hLe : ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (LeN (num 1) U m x y ↔ L e m x y))
    (h3 : ∀ x v, x ∈ U → v ∈ Rl V → (mk (num 3) (jn x v) ∈ U ↔ CdP L e x v)) (h4 : ∀ x v, x ∈ U → v ∈ Rl V → (mk (num 4) (jn x v) ∈ U ↔ CdN L' e x v)) :
    IsGTCodes (num 1) (num 3) (num 4) U := by
  intro x v hx hv
  have hxR := hU x hx
  have h0 := empty_mem_omega (V := V)
  have ha : ∀ {z}, z ∈ Rl V → mk (num 1) (mk ∅ (jn x z)) ∈ Rl V := fun hz => mk_mem (num_mem_omega 1) (mk_mem h0 (jn_mem hxR hz))
  have h1 : InC (num 1) U x v ↔ CdP L e x v := by
    constructor
    · rintro ⟨m, z, z', hm, hz, hz', rfl, h5, h6, h7⟩
      rw [hLe _ _ _ h0 hxR hz] at h5
      rw [hLe _ _ _ h0 hxR hz'] at h6
      rw [hLe _ _ _ hm (ha hz) (ha hz')] at h7
      unfold CdP
      rw [tg_mk hm (jn_mem hz hz'), odd_mk hm (jn_mem hz hz'), evn_jn hz hz', odd_jn hz hz']
      exact ⟨rfl, h5, h6, h7⟩
    · rintro ⟨h5, h6, h7, h8⟩
      have hz := evn_mem (odd_mem hv)
      have hz' := odd_mem (odd_mem hv)
      have hm := tg_mem hv
      refine ⟨_, _, _, hm, hz, hz', by rw [jn_evn_odd (odd_mem hv)]; exact h5, (hLe _ _ _ h0 hxR hz).2 h6, (hLe _ _ _ h0 hxR hz').2 h7, (hLe _ _ _ hm (ha hz) (ha hz')).2 h8⟩
  have hz := evn_mem (odd_mem hv)
  have hz' := odd_mem (odd_mem hv)
  have hm := tg_mem hv
  refine ⟨(h3 x v hx hv).trans h1.symm, (h4 x v hx hv).trans (Iff.trans ?_ (not_congr h1).symm)⟩
  -- the negation of `L` is the relation `L'` in the other direction
  have hn : ∀ {m a b}, m ∈ (omega : V) → a ∈ U → b ∈ Rl V → (¬ L e m a b ↔ L' e m b a) := fun {m a b} hm ha hb => by
    rw [hL _ _ _ hm (hU a ha) hb, hL' _ _ _ hm hb (hU a ha)]
    by_cases hb' : b ∈ U
    · have h5 := (hO m a hm ha).not_mem_iff (hO m b hm hb')
      have h6 := (hO m b hm hb').not_mem_iff (hO m a hm ha)
      tauto
    · tauto
  unfold CdN CdP
  rw [← exists_app_ne_iff hv (mk_mem hm (odd_mem hv)), ← hn h0 hx hz, ← hn h0 hx hz']
  by_cases h5 : L e ∅ x (evn (odd v))
  · have h6 : mk (num 1) (mk ∅ (jn x (evn (odd v)))) ∈ U := (hLe _ _ _ h0 hxR hz).2 h5
    rw [← hn hm h6 (ha hz')]
    tauto
  · tauto

namespace SuslinTop

variable (S : SuslinTop V)

/-- **Theorem (a good tree on the largest Suslin cardinal).** Under AD, every largest class of Suslin sets gives a good tree `T` on `ω × κ`, for the list of the traces of the types over `T`, such that
every Suslin set is the projection of a tree on `ω × κ` and the complement of the projection of `T` is not Suslin. The assumption `hTr` is that the graph of the list for the sections of a tree is
Suslin, uniformly in the section. -/
theorem exists_isGT (h : AD V) (hTr : ∀ R, IsTreeOn R S.δ → InP (susC V) fun w => ∃ β, β ∈ dom (trL (seT R S.δ (evn w)) S.δ (evn (odd w))) ∧ OrdCode (evn (odd (odd w))) β ∧
      odd (odd (odd w)) = app (trL (seT R S.δ (evn w)) S.δ (evn (odd w))) β) :
    ∃ (e : Fin 5 → ℕ) (κ T : V), IsGT e κ T (trS T κ) ∧ Last κ T := by
  have hΓ := S.ptCl
  have hδ := S.reg.1.1
  have h0 := empty_mem_omega (V := V)
  -- the set of the pairs `⟨e, w⟩` with `SecU X e w`, a tree for it, and the relations of its scale
  obtain ⟨A, hA, hA'⟩ := S.inP_secU
  obtain ⟨f, hf, rfl⟩ := S.complete A (mem_susC.1 hA)
  obtain ⟨R₀, hR₀, h1⟩ : IsSus S.δ (pre (Rl V) f S.X) := IsSus.pre ⟨S.T, S.tree, S.proj_eq⟩ hf
  obtain ⟨R, hR, h2, hLe, hLt, hbd⟩ := S.exists_scale (R := R₀)
  rw [← h1] at h2
  have hP : ∀ {e w}, e ∈ Rl V → w ∈ Rl V → (jn e w ∈ proj R S.δ ↔ SecU S.X e w) := fun he hw => by
    have h3 := hA' _ (jn_mem he hw)
    simp only [evn_jn he hw, odd_jn he hw] at h3
    rw [h2, h3]
  let L : V → V → V → V → Prop := fun e m x y => jn e x ∈ proj R S.δ ∧ (jn e y ∉ proj R S.δ ∨ app (app (tsc R S.δ) m) (jn e x) ⊆ app (app (tsc R S.δ) m) (jn e y))
  let L' : V → V → V → V → Prop := fun e m x y => jn e x ∈ proj R S.δ ∧ (jn e y ∉ proj R S.δ ∨ app (app (tsc R S.δ) m) (jn e x) ∈ app (app (tsc R S.δ) m) (jn e y))
  have hw : ∀ {e m x y : V → V}, InR (susC V) e → InN (susC V) m → InR (susC V) x → InR (susC V) y →
      InR (susC V) fun v => SetModel.mk (m v) (jn (jn (e v) (x v)) (jn (e v) (y v))) := fun he hm hx hy => by prove_inp
  have hw' : ∀ {e m x y v : V}, e ∈ Rl V → m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → v = SetModel.mk m (jn (jn e x) (jn e y)) → tg v = m ∧ evn (odd v) = jn e x ∧ odd (odd v) = jn e y :=
    fun he hm hx hy hv => by
      have h3 := jn_mem he hx
      have h4 := jn_mem he hy
      subst hv
      exact ⟨tg_mk hm (jn_mem h3 h4), by rw [odd_mk hm (jn_mem h3 h4), evn_jn h3 h4], by rw [odd_mk hm (jn_mem h3 h4), odd_jn h3 h4]⟩
  have hQ : InP (susC V) fun w => RecQ L L' (fun e x => jn e x ∈ proj R S.δ) (fun e v => ∃ β, β ∈ dom (trL (seT R S.δ e) S.δ (evn v)) ∧ OrdCode (evn (odd v)) β ∧
      odd (odd v) = app (trL (seT R S.δ e) S.δ (evn v)) β) (evn w) (odd w) := by
    refine inP_recQ hΓ (fun he hm hx hy => ?_) (fun he hm hx hy => ?_) (fun he hx => ?_) (hTr R hR)
    · refine (hΓ.comp hLe (hw he hm hx hy)).congr fun v hv => ?_
      obtain ⟨h3, h4, h5⟩ := hw' (he.mem hv) (hm.mem hv) (hx.mem hv) (hy.mem hv) rfl
      rw [h3, h4, h5]
    · refine (hΓ.comp hLt (hw he hm hx hy)).congr fun v hv => ?_
      obtain ⟨h3, h4, h5⟩ := hw' (he.mem hv) (hm.mem hv) (hx.mem hv) (hy.mem hv) rfl
      rw [h3, h4, h5]
    · exact hΓ.comp (P := fun v => v ∈ proj R S.δ) (.of_mem (h2 ▸ hA)) (hΓ.inR_jn he hx)
  obtain ⟨e, he, hfix⟩ := S.fixed_point hQ
  -- the tree
  obtain ⟨T, hTe⟩ : ∃ T, T = seT R S.δ e := ⟨_, rfl⟩
  have hT : IsTreeOn T S.δ := hTe ▸ isTreeOn_seT hR he
  obtain ⟨U, hUe⟩ : ∃ U, U = proj T S.δ := ⟨_, rfl⟩
  obtain ⟨ψ, hψe⟩ : ∃ ψ, ψ = tsc T S.δ := ⟨_, rfl⟩
  have hU : U ⊆ Rl V := fun x hx => mem_Rl.2 (mem_proj.1 (hUe ▸ hx)).1
  have hM : ∀ {x}, x ∈ Rl V → (jn e x ∈ proj R S.δ ↔ x ∈ U) := fun hx => by rw [hUe, hTe]; exact (mem_proj_seT hR he hx).symm
  have hsec : ∀ {x}, x ∈ Rl V → (x ∈ U ↔ SecU S.X e x) := fun hx => (hM hx).symm.trans (hP he hx)
  have hψ : ∀ {m x}, m ∈ (omega : V) → x ∈ U → app (app ψ m) x = app (app (tsc R S.δ) m) (jn e x) := fun hm hx => by
    rw [hψe, hTe]; exact tsc_seT hR he hm (by rwa [← hTe, ← hUe])
  have hL : ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (L e m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app ψ m) x ⊆ app (app ψ m) y)) := fun m x y hm hx hy => by
    show _ ∧ (¬ _ ∨ _) ↔ _
    rw [hM hx, hM hy]
    refine and_congr_right fun hx' => ?_
    by_cases hy' : y ∈ U
    · rw [hψ hm hx', hψ hm hy']
    · exact iff_of_true (.inl hy') (.inl hy')
  have hL' : ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (L' e m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app ψ m) x ∈ app (app ψ m) y)) := fun m x y hm hx hy => by
    show _ ∧ (¬ _ ∨ _) ↔ _
    rw [hM hx, hM hy]
    refine and_congr_right fun hx' => ?_
    by_cases hy' : y ∈ U
    · rw [hψ hm hx', hψ hm hy']
    · exact iff_of_true (.inl hy') (.inl hy')
  -- the sections of `U`
  have hs : ∀ (i : ℕ) {v}, v ∈ Rl V → (SetModel.mk (num (i + 1)) v ∈ U ↔ RecQ L L' (fun e x => jn e x ∈ proj R S.δ) (fun e v => ∃ β, β ∈ dom (trL (seT R S.δ e) S.δ (evn v)) ∧
      OrdCode (evn (odd v)) β ∧ odd (odd v) = app (trL (seT R S.δ e) S.δ (evn v)) β) e (SetModel.mk (num i) v)) := fun i v hv => by
    rw [hsec (mk_mem (num_mem_omega _) hv), ← hfix _ (mk_mem (num_mem_omega i) hv)]
    exact secU_succ (num_mem_omega i) hv
  have hs1 : ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (LeN (num 1) U m x y ↔ L e m x y) := fun m x y hm hx hy => by
    have h3 := jn_mem hx hy
    rw [LeN, hs 0 (mk_mem hm h3), (recQ_mk (mk_mem hm h3)).1, tg_mk hm h3, odd_mk hm h3, evn_jn hx hy, odd_jn hx hy]
  have hs2 : ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (LeN (num 2) U m x y ↔ L' e m x y) := fun m x y hm hx hy => by
    have h3 := jn_mem hx hy
    rw [LeN, hs 1 (mk_mem hm h3), (recQ_mk (mk_mem hm h3)).2.1, tg_mk hm h3, odd_mk hm h3, evn_jn hx hy, odd_jn hx hy]
  -- the complement of `U` is not Suslin
  obtain ⟨c, hc, hc'⟩ := exists_code_cts (isCts_id (V := V))
  have hXU : ∀ v, v ∈ Rl V → (v ∈ S.X ↔ SetModel.mk ∅ (jn c v) ∈ U) := fun v hv => by
    rw [hsec (mk_mem h0 (jn_mem hc hv)), secU_zero hc hv, hc' v hv, app_lam hv]
  have hnU : ¬ InP (susC V) fun v => v ∉ U := fun h3 => S.not_sus (mem_susC.1 (InP.mem hΓ ((hΓ.comp h3 (x := fun v => SetModel.mk ∅ (jn c v)) (by prove_inp)).congr fun v hv => by
    rw [mem_sdiff, and_iff_right hv, hXU v hv]) fun v hv => (mem_sdiff.1 hv).1))
  -- the first norm
  have hN : ∀ x, x ∈ U → app (lmb T S.δ x) ∅ ∈ S.δ := fun x hx => (isLeftmost_lmb hδ (hUe ▸ hx)).1.1.app_mem h0
  obtain ⟨g, hg, hg'⟩ := S.reg.exists_isNm (X := U) (N := lam U fun x => app (lmb T S.δ x) ∅) ((isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact hN x hx) fun γ hγ => by
    by_contra h3
    push Not at h3
    refine hnU ((hΓ.comp (hbd γ hγ).sus_not (x := fun v => jn e v) (by prove_inp)).congr fun x hx => not_congr ?_)
    rw [hM hx]
    refine ⟨fun hx' => ⟨hx', ?_⟩, fun h4 => h4.1⟩
    have h4 := h3 x hx'
    rwa [app_lam hx', hTe, lmb_seT hR he hx] at h4
  obtain ⟨φ, hφ⟩ : ∃ φ, IsGTNorms (num 1) (num 2) S.δ U φ := by
    refine exists_isGTNorms (ψ := ψ) (g := g) (by rw [hψe, hUe]; exact isSemiscale_tsc hδ) (fun s x m hm hs hx hsx hc => ?_) hg (fun x y hx hy => ?_)
      (fun m x y hm hx hy => (hs1 m x y hm hx hy).trans (hL m x y hm hx hy)) fun m x y hm hx hy => (hs2 m x y hm hx hy).trans (hL' m x y hm hx hy)
    · subst hψe hUe
      exact tsc_lsc hδ hm hs hx hsx hc
    · rw [← hg' x y hx hy, app_lam hx, app_lam hy]
      subst hψe hUe
      rw [← (isOrd_tsc hδ h0 hy).not_mem_iff (isOrd_tsc hδ h0 hx), tsc_empty_mem_iff hδ hy hx, (hδ.mem (hN y hy)).not_mem_iff (hδ.mem (hN x hx))]
  refine ⟨![1, 2, 3, 4, 5], S.δ, T, ⟨hδ, hδ.1 _ S.unc, hT, ⟨φ, hUe ▸ hφ⟩, ?_, ?_, fun E hE => ?_, S.reg, S.unc⟩, fun E hE => ?_, fun h3 => ?_⟩
  · refine hUe ▸ isGTCodes_of (ψ := ψ) (e := e) (L := L) (L' := L') hU (fun m x hm hx => by subst hψe hUe; exact isOrd_tsc hδ hm hx) hL hL' hs1 (fun x v hx hv => ?_) fun x v hx hv => ?_
    · rw [hs 2 (jn_mem (hU x hx) hv), (recQ_mk (jn_mem (hU x hx) hv)).2.2.1, evn_jn (hU x hx) hv, odd_jn (hU x hx) hv]
      exact and_iff_right ((hM (hU x hx)).2 hx)
    · rw [hs 3 (jn_mem (hU x hx) hv), (recQ_mk (jn_mem (hU x hx) hv)).2.2.2.1, evn_jn (hU x hx) hv, odd_jn (hU x hx) hv]
      exact and_iff_right ((hM (hU x hx)).2 hx)
  · have h3 : ∀ {x}, x ∈ Rl V → app (trS T S.δ) x = trL T S.δ x := fun hx => app_lam hx
    refine ⟨fun x hx => by rw [h3 hx]; exact isOrd_dom_trL hδ, fun x hx => by rw [h3 hx]; exact AD.dom_trL_leC hδ h, fun x hx => by rw [h3 hx]; exact isFunc_trL hδ,
      fun x u z hx hu hz => ?_⟩
    have h4 := jn_mem hu hz
    rw [← hUe, h3 hx, tp4]
    refine (hs 4 (jn_mem hx h4)).trans ((recQ_mk (jn_mem hx h4)).2.2.2.2.trans ?_)
    rw [evn_jn hx h4, odd_jn hx h4, evn_jn hu hz, odd_jn hu hz, hTe]
  · obtain ⟨f, hf, rfl⟩ := S.complete E (by obtain ⟨T', hT', h3⟩ := hE; exact ⟨_, _, hδ, hT', h3⟩)
    obtain ⟨w, hw, h3⟩ := exists_code_cts hf
    exact ⟨∅, w, h0, hw, fun y hy => by rw [← hUe, hsec (mk_mem h0 (jn_mem hw hy)), secU_zero hw hy, h3 y hy, mem_pre, and_iff_right hy]⟩
  · obtain ⟨f, hf, rfl⟩ := S.complete E hE
    exact IsSus.pre ⟨S.T, S.tree, S.proj_eq⟩ hf
  · exact hnU ((InP.of_mem (mem_susC.2 h3)).congr fun v hv => by rw [mem_sdiff, and_iff_right hv, hUe])

end SuslinTop

end SetModel
