module

public import UltimateL.Basic.Determinacy.MeasureCoding
public import UltimateL.Basic.Determinacy.WadgeDeterminacy
public import UltimateL.Basic.Suslin.TreeTypes

/-!
# A semiscale on the complement of a projection

Let `T` be a tree on `ω × κ`. A type `C` of `T` (`IsType T κ C`) of length `n + 1` gives the norm `phT T κ C` on the reals outside `proj T κ`: the rank of `(x ↾ n, s ↾ n)` in the order of the
type. Under AD and dependent choice for reals, if the set `TyS T κ` of the types is an image of the reals, some sequence of types gives a semiscale on the complement of `proj T κ`.

* `WnT T κ σ u s p h`: the first player wins the open game in which this player builds a real `x` and a branch of `T` at `x`, and the second player answers with a sequence of types from `σ`,
  each a type of the next length above the last, and with a decreasing sequence of ranks. It is defined by a closed set of positions. `notMem_proj_of_not_wnT`: suppose that the first player
  does not win from any initial position; if a sequence of reals outside `proj T κ` converges to `x` and the norms of all types in `σ` are eventually constant on it, then `x` is outside
  `proj T κ`.
* `AD.exists_not_wnT`: if a function maps the reals onto the types, then for some real `d` the first player does not win the game for the countable set `sgT π d` of the types computed from `d`.
  The proof integrates the winning strategies over the cone filter.
* `IsTSq T κ F`: `F` is a sequence of types with the limit condition of a semiscale, stated with the comparisons in the types. `isTSq_iff`: this holds if and only if the norms `phT T κ (F i)`
  form a semiscale. `EndEmb.isTSq_iff`: the condition is the same in models with the same reals.
* `AD.exists_isTSq`: such a sequence exists if the set of the types is an image of the reals. `AD.exists_isTSq_of_not_wLe`: it exists if some set `E` of reals is not Wadge reducible to any type,
  and then all types in it are strictly below `E`. `AD.exists_wLe_isType`: if the complement of `proj T κ` is not Suslin, each set of reals is Wadge reducible to a type.
* `BdT T κ x u`: the rows of `u` contain the traces of all types on the reals computed from `x`. Under AD such a `u` exists for each `x` (`AD.exists_bdT`), and if a function gives one for each
  `x`, the set of the types is an image of the reals (`AD.isImR_TyS`, `AD.isImR_TyS_of_unif`).

## References

* T. M. Wilson, *Contributions to descriptive inner model theory*, PhD thesis, University of California, Berkeley, 2012, Section 3.6.
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

section Prelim

variable {T κ s p q m x y : V}

/-- A sequence of reals that converges to `x` agrees with `x` on every finite set of places from some index on. -/
theorem ConvR.exists_rst {a : V} (h : ConvR a x) (ha : IsFunc a omega (Rl V)) (hx : x ∈ Rl V) {k : V} (hk : k ∈ (omega : V)) :
    ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → rst (app a i) k = rst x k := by
  refine omega_induction (P := fun k => ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → rst (app a i) k = rst x k) (by prove_def)
    ⟨∅, empty_mem_omega, fun i _ _ => by rw [rst_empty, rst_empty]⟩ (fun k hk ⟨N, hN, ih⟩ => ?_) hk
  obtain ⟨M, hM, h1⟩ := h k hk
  obtain ⟨K, hK, h2, h3⟩ := exists_omega_max hN hM
  refine ⟨K, hK, fun i hi hKi => ?_⟩
  rw [← (mem_Rl.1 (ha.app_mem hi)).snoc_rst hk, ← (mem_Rl.1 hx).snoc_rst hk, ih i hi (Subset.trans h2 hKi),
    h1 i hi (Subset.trans ((isOrd_of_mem_omega hK).1 _ h3) hKi)]

theorem upair_leC_omega (a b : V) : upair a b ≼ᶜ (omega : V) :=
  (leC_of_subset fun z hz => mem_union.2 ((mem_upair.1 hz).imp (fun h => by rw [h]; simp) fun h => by rw [h]; simp)).trans
    (union_leC_omega (singleton_leC_omega a) (singleton_leC_omega b))

/-- Membership of the code of an initial segment depends on the segment only. -/
theorem IsTypeN.icT_congr (h : IsTypeN T κ m p) {k : V} (hk : k ∈ (omega : V)) (hx : x ∈ Rl V) (hy : y ∈ Rl V) (he : rst x k = rst y k) (h1 : icT k x ∈ p) : icT k y ∈ p := by
  obtain ⟨s, -, -, h2⟩ := h.exists_on (S := upair (icT k x) (icT k y)) (upair_leC_omega _ _) (F := fun a => a) fun a ha => by
    rcases mem_upair.1 ha with rfl | rfl
    · exact icT_mem hk hx
    · exact icT_mem hk hy
  rw [h2 _ (by simp), icT_mem_typ hk hy, ← he, ← icT_mem_typ hk hx, ← h2 _ (by simp)]
  exact h1

/-- If a type of length `i + 1` contains the initial segment of length `i + 1` of `y`, the rank at `i + 1` is smaller than the rank at `i`. -/
theorem IsTypeN.rnT_succ_mem {i : V} (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hD : DCon (Rl V)) (hi : i ∈ (omega : V)) (h : IsTypeN T κ (succ i) q)
    (hy : y ∈ Rl V) (hyp : y ∉ proj T κ) (h1 : icT (succ i) y ∈ q) : app (rnT q) (mk (succ i) y) ∈ app (rnT q) (mk i y) := by
  have hi' := succ_mem_omega hi
  have hii : i ⊆ succ i := fun z hz => mem_succ.2 (.inl hz)
  have hv := h.mk_mem_dmT hi hii hy hyp
  have hw := h.mk_mem_dmT hi' (Subset.refl _) hy hyp
  have hvR := mk_mem hi hy
  have hwR := mk_mem hi' hy
  rw [h.rnT_mem_iff hκ hT hD hw hv]
  obtain ⟨s, hs, hsd, h2⟩ := h.exists_on (S := upair (icT (succ i) y) (cmT (mk i y) (mk (succ i) y))) (upair_leC_omega _ _) (F := fun a => a) fun a ha => by
    rcases mem_upair.1 ha with rfl | rfl
    · exact icT_mem hi' hy
    · exact cmT_mem hvR hwR
  rw [h2 _ (by simp), icT_mem_typ hi' hy] at h1
  rw [h2 _ (by simp), h.cmT_mem_typ_iff hsd hv hw, rkS, rkS, odd_mk hi hy, odd_mk hi' hy, tg_mk hi hy, tg_mk hi' hy]
  have h3 : rst s (succ i) = s := by rw [← hsd]; exact (mem_FinSeq_dom hs).2.rst_self
  rw [h3] at h1 ⊢
  intro h4
  exact mem_irrefl _ (h4 _ (trk_rst_mem hκ hT hy hyp hs (hsd ▸ mem_succ.2 (.inr rfl)) (by rw [hsd]; exact h1.2)))

end Prelim

/-! ### The positions of the first player -/

section Win

variable {T κ σ S u s p h q x : V}

/-- `h'` is below the image of `h` when `p` is extended to `q`. -/
def DnR (p q h h' : V) : Prop := ∃ v, v ∈ dmT p ∧ app (rnT p) v = h ∧ h' ∈ app (rnT q) v

/-- `q` is a legal answer to the move `m` after `u` and `p`: a type that is longer by one, extends `p` and contains the initial segment `u ⌢ m`. -/
def LgT (T κ u m p q : V) : Prop := IsTypeN T κ (succ (dom u)) q ∧ rsT q (dom u) = p ∧ ∃ x, x ∈ Rl V ∧ rst x (succ (dom u)) = snoc u m ∧ icT (succ (dom u)) x ∈ q

/-- In every position of `S` the first player has a move such that for every legal answer in `σ` some continuation is in `S`. -/
def IClT (T κ σ S : V) : Prop := ∀ u s p h, opair (opair u s) (opair p h) ∈ S → ∃ m, m ∈ (omega : V) ∧ ∃ ξ, ξ ∈ κ ∧ opair (snoc u m) (snoc s ξ) ∈ T ∧
  ∀ q, q ∈ σ → LgT T κ u m p q → ∃ h', DnR p q h h' ∧ opair (opair (snoc u m) (snoc s ξ)) (opair q h') ∈ S

/-- The first player can go on for ever from the position `(u, s, p, h)`. -/
def WnT (T κ σ u s p h : V) : Prop := ∃ S, IClT T κ σ S ∧ opair (opair u s) (opair p h) ∈ S

/-- The move `(m, ξ)` keeps the position good for the first player. -/
def GmT (T κ σ u s p h m ξ : V) : Prop := opair (snoc u m) (snoc s ξ) ∈ T ∧ ∀ q, q ∈ σ → LgT T κ u m p q → ∃ h', DnR p q h h' ∧ WnT T κ σ (snoc u m) (snoc s ξ) q h'

@[defn] protected theorem DP.dnR {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => DnR (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.DnR; prove_def

@[defn] protected theorem DP.lgT {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => LgT (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.LgT; prove_def

@[defn] protected theorem DP.iClT {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => IClT (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.IClT; prove_def

@[defn] protected theorem DP.wnT {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => WnT (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.WnT; prove_def

@[defn] protected theorem DP.gmT {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆)
    (h₇ : DT f₇) (h₈ : DT f₈) (h₉ : DT f₉) : DP fun c => GmT (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) (f₉ c) := by unfold SetModel.GmT; prove_def

/-- From a good position there is a good move. -/
theorem WnT.exists_move (h1 : WnT T κ σ u s p h) : ∃ m, m ∈ (omega : V) ∧ ∃ ξ, ξ ∈ κ ∧ GmT T κ σ u s p h m ξ := by
  obtain ⟨S, hS, h1⟩ := h1
  obtain ⟨m, hm, ξ, hξ, h2, h3⟩ := hS u s p h h1
  exact ⟨m, hm, ξ, hξ, h2, fun q hq hl => let ⟨h', h4, h5⟩ := h3 q hq hl; ⟨h', h4, S, hS, h5⟩⟩

/-- **The limit property from a set of types without good initial position.** Suppose that `σ` contains the type of length `0`, and that no initial position is good. If a sequence of reals outside `p[T]` converges to `x` and all functions `phT T κ p`, `p ∈ σ`, are eventually constant on it, then
`x` is outside `p[T]`. -/
theorem notMem_proj_of_not_wnT (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hD : DCon (Rl V))
    (hσ0 : typ T κ ∅ ∈ σ) (hw : ∀ h, IsOrd h → ¬ WnT T κ σ ∅ ∅ (typ T κ ∅) h) {a : V} (ha : IsFunc a omega (Rl V \ proj T κ)) (hx : x ∈ Rl V) (hc : ConvR a x)
    (hev : ∀ p, p ∈ σ → EvConst (phT T κ p) a) : x ∉ proj T κ := fun hxp => by
  obtain ⟨-, b, hb, h1⟩ := mem_proj.1 hxp
  have haR : ∀ j, j ∈ (omega : V) → app a j ∈ Rl V ∧ app a j ∉ proj T κ := fun j hj => mem_sdiff.1 (ha.app_mem hj)
  have haf : IsFunc a omega (Rl V) := ha.isFn.isFunc fun j hj => (haR j hj).1
  let Ev : V → V → Prop := fun p c => ∃ N, N ∈ (omega : V) ∧ ∀ j, j ∈ (omega : V) → N ⊆ j → app (phT T κ p) (app a j) = c
  have hEv : ∀ p, p ∈ σ → ∃ c, Ev p c := fun p hp => let ⟨N, hN, h2⟩ := hev p hp; ⟨_, N, hN, h2⟩
  have hcH : ∀ p c, p ∈ σ → Ev p c → c ∈ bigU σ fun p => ran (phT T κ p) := fun p c hp ⟨N, hN, h2⟩ => by
    rw [← h2 N hN (Subset.refl _)]
    exact (mem_bigU).2 ⟨p, hp, mem_ran.2 ⟨_, (isFn_lam _).opair_app_mem (mem_sdiff.2 (haR N hN))⟩⟩
  let S : V := sep (prod (prod (FinSeq omega) (FinSeq κ)) (prod σ (bigU σ fun p => ran (phT T κ p)))) fun z =>
    ∃ i, i ∈ (omega : V) ∧ ∃ p, ∃ c, z = opair (opair (rst x i) (rst b i)) (opair p c) ∧ IsTypeN T κ i p ∧ Ev p c
  have hS : ∀ i p c, i ∈ (omega : V) → p ∈ σ → IsTypeN T κ i p → Ev p c → opair (opair (rst x i) (rst b i)) (opair p c) ∈ S := fun i p c hi hp h2 h3 =>
    (mem_sep).2 ⟨opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨(mem_Rl.1 hx).rst_mem_FinSeq hi, hb.rst_mem_FinSeq hi⟩, opair_mem_prod.2 ⟨hp, hcH p c hp h3⟩⟩, i, hi, p, c, rfl, h2, h3⟩
  have hcl : IClT T κ σ S := fun u s p h hz => by
    obtain ⟨-, i, hi, p', c, h2, h3, N₁, hN₁, h4⟩ := (mem_sep).1 hz
    obtain ⟨h5, h6⟩ := opair_inj.1 h2
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h5
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h6
    have hi' := succ_mem_omega hi
    have hd : dom (rst x i) = i := ((mem_Rl.1 hx).rst (mem_omega_subset hi)).dom_eq
    refine ⟨app x i, (mem_Rl.1 hx).app_mem hi, app b i, hb.app_mem hi, ?_, fun q hq ⟨h7, h8, x', hx', h9, h10⟩ => ?_⟩
    · rw [(mem_Rl.1 hx).snoc_rst hi, hb.snoc_rst hi]; exact h1 _ hi'
    rw [hd] at h7 h8 h9 h10
    rw [(mem_Rl.1 hx).snoc_rst hi] at h9 ⊢
    rw [hb.snoc_rst hi]
    obtain ⟨c', N₂, hN₂, h11⟩ := hEv q hq
    refine ⟨c', ?_, hS _ q c' hi' hq h7 ⟨N₂, hN₂, h11⟩⟩
    -- a large index
    obtain ⟨N₃, hN₃, h12⟩ := hc.exists_rst haf hx hi'
    obtain ⟨M, hM, h13, h14⟩ := exists_omega_max hN₁ hN₂
    obtain ⟨M', hM', h15, h16⟩ := exists_omega_max hN₃ hM
    have h17 : M ⊆ M' := (isOrd_of_mem_omega hM').1 _ h16
    obtain ⟨hyR, hyp⟩ := haR M' hM'
    have h18 := h4 M' hM' (Subset.trans h13 h17)
    have h19 := h11 M' hM' (Subset.trans ((isOrd_of_mem_omega hM).1 _ h14) h17)
    rw [app_phT hyR hyp, h3.lenT_eq hi] at h18
    rw [app_phT hyR hyp, h7.lenT_eq hi'] at h19
    refine ⟨mk i (app a M'), h3.mk_mem_dmT hi (Subset.refl _) hyR hyp, h18, ?_⟩
    rw [← h19]
    exact h7.rnT_succ_mem hκ hT hD hi hyR hyp (h7.icT_congr hi' hx' hyR (h9.trans (h12 M' hM' h15).symm) h10)
  -- the initial position
  obtain ⟨c, hc'⟩ := hEv _ hσ0
  have h0 : IsTypeN T κ ∅ (typ T κ ∅) := by
    have := isTypeN_typ (T := T) (empty_mem_FinSeq κ); rwa [dom_empty] at this
  have h2 := hS ∅ _ c empty_mem_omega hσ0 h0 hc'
  rw [rst_empty, rst_empty] at h2
  obtain ⟨N, hN, h3⟩ := hc'
  obtain ⟨hyR, hyp⟩ := haR N hN
  refine hw c ?_ ⟨S, hcl, h2⟩
  rw [← h3 N hN (Subset.refl _), app_phT hyR hyp, h0.lenT_eq empty_mem_omega]
  exact h0.isOrd_rnT hκ hT hD (h0.mk_mem_dmT empty_mem_omega (Subset.refl _) hyR hyp)

end Win

/-! ### The types of a degree -/

section Sg

variable {π T κ C d d' m y : V}

/-- The restrictions of the sets `π y`, `y` in the closure of `d`. -/
noncomputable def sgT (π d : V) : V := bigU omega fun t => repl omega fun m => rsT (app π (tvD d t)) m

@[defn] protected theorem DT.sgT {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => sgT (f c) (g c) := by unfold SetModel.sgT; prove_def

theorem mem_sgT : C ∈ sgT π d ↔ ∃ y, Dg y d ∧ ∃ m, m ∈ (omega : V) ∧ C = rsT (app π y) m := by
  rw [sgT, mem_bigU]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨m, hm, h⟩ := (mem_repl).1 h
    exact ⟨_, ⟨t, ht, rfl⟩, m, hm, h⟩
  · rintro ⟨y, ⟨t, ht, rfl⟩, m, hm, h⟩
    exact ⟨t, ht, (mem_repl).2 ⟨m, hm, h⟩⟩

theorem sgT_congr (h : Dg d d') (h' : Dg d' d) : sgT π d = sgT π d' := SetModel.ext fun C => by
  rw [mem_sgT, mem_sgT]
  exact ⟨fun ⟨y, hy, h1⟩ => ⟨y, hy.trans h, h1⟩, fun ⟨y, hy, h1⟩ => ⟨y, hy.trans h', h1⟩⟩

theorem isType_of_mem_sgT (hπ : IsFunc π (Rl V) (TyS T κ)) (hd : d ∈ Rl V) (h : C ∈ sgT π d) : IsType T κ C := by
  obtain ⟨y, hy, m, hm, rfl⟩ := mem_sgT.1 h
  exact (mem_TyS.1 (hπ.app_mem (hy.mem hd))).rsT hm

end Sg

/-! ### The recursion -/

section Rec

variable {T κ π A A' P d d' m k u : V}

/-- The limit of the types of the sequences `(app A d).2` along the cone filter. -/
noncomputable def lmT (T κ A : V) : V := sep (Rl V) fun c => Cn Dg fun d => c ∈ typ T κ (psnd (app A d))

@[defn] protected theorem DT.lmT {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => lmT (f c) (g c) (h c) := by
  unfold SetModel.lmT; prove_def

/-- The invariant functions on the degrees, as functions on the reals. -/
def InvR (A : V) : Prop := ∀ d d', d ∈ Rl V → d' ∈ Rl V → Dg d d' → Dg d' d → app A d = app A d'

@[defn] protected theorem DP.invR {f : (Fin n → V) → V} (hf : DT f) : DP fun c => InvR (f c) := by unfold SetModel.InvR; prove_def

/-- The limit agrees with the types on a cone, for one code. -/
theorem cn_mem_lmT_iff (hA : AD V) (hi : InvR A) {c : V} (hc : c ∈ Rl V) : Cn Dg fun d => (c ∈ lmT T κ A ↔ c ∈ typ T κ (psnd (app A d))) := by
  have hm : c ∈ lmT T κ A ↔ Cn Dg fun d => c ∈ typ T κ (psnd (app A d)) := by
    rw [lmT, mem_sep]; exact and_iff_right hc
  by_cases h : c ∈ lmT T κ A
  · exact (hm.1 h).mono fun d _ h1 => iff_of_true h h1
  · refine ((Cn.not_iff hA isDegree_Dg (P := fun d => c ∈ typ T κ (psnd (app A d))) fun x y hx hy hxy hyx h1 => ?_).2 (mt hm.2 h)).mono fun d _ h1 => iff_of_false h h1
    rwa [← hi x y hx hy hxy hyx]

/-- The same for countably many codes. -/
theorem cn_mem_lmT_iff_all (hA : AD V) (hi : InvR A) {f : V} (hf : ∀ i, i ∈ (omega : V) → app f i ∈ Rl V) :
    Cn Dg fun d => ∀ i, i ∈ (omega : V) → (app f i ∈ lmT T κ A ↔ app f i ∈ typ T κ (psnd (app A d))) :=
  Cn.all hA isDegree_Dg (P := fun i d => (app f i ∈ lmT T κ A ↔ app f i ∈ typ T κ (psnd (app A d)))) fun i hi' => cn_mem_lmT_iff hA hi (hf i hi')

/-- **The limit is a type.** -/
theorem isTypeN_lmT (hA : AD V) (hi : InvR A) (h : Cn Dg fun d => psnd (app A d) ∈ FinSeq κ ∧ dom (psnd (app A d)) = m) : IsTypeN T κ m (lmT T κ A) := by
  refine ⟨fun c hc => ((mem_sep).1 hc).1, fun z hz => ?_⟩
  obtain ⟨d, -, ⟨h1, h2⟩, h3⟩ := Cn.exists isDegree_Dg (h.and isDegree_Dg (cn_mem_lmT_iff_all (T := T) (κ := κ) hA hi (f := lam omega fun i => row i z) fun i hi' => by
    rw [app_lam hi']; exact row_mem hz hi'))
  refine ⟨_, h1, h2, fun i hi' => ?_⟩
  have := h3 i hi'
  rwa [app_lam hi'] at this

/-- The restriction of the limit is the limit of the restrictions. -/
theorem rsT_lmT (h : Cn Dg fun d => psnd (app A' d) ∈ FinSeq κ ∧ m ⊆ dom (psnd (app A' d)) ∧ rst (psnd (app A' d)) m = psnd (app A d)) :
    rsT (lmT T κ A') m = lmT T κ A := SetModel.ext fun c => by
  rw [mem_rsT, lmT, mem_sep, lmT, mem_sep, and_assoc]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ?_, fun h1 => ?_⟩
  · refine (h1.and isDegree_Dg h).mono fun d _ ⟨h3, h4, h5, h6⟩ => ?_
    rw [← h6, ← rsT_typ h4 h5, mem_rsT]; exact ⟨h3, h2⟩
  · have h2 : Cn Dg fun d => c ∈ typ T κ (psnd (app A' d)) ∧ cnL c ⊆ m ∧ cnR c ⊆ m := (h1.and isDegree_Dg h).mono fun d _ ⟨h3, h4, h5, h6⟩ => by
      rw [← h6, ← rsT_typ h4 h5, mem_rsT] at h3; exact h3
    exact ⟨h2.mono fun d _ h => h.1, (Cn.exists isDegree_Dg h2).choose_spec.2.2⟩

/-- The least ordinal move of the first player at the position of `d`. A state `P` is a pair: the function that gives the two finite sequences, and the one that gives the ordinal. -/
noncomputable def xiT (T κ π P d : V) : V := lst fun ξ => ξ ∈ κ ∧ ∃ m, m ∈ (omega : V) ∧
  GmT T κ (sgT π d) (pfst (app (pfst P) d)) (psnd (app (pfst P) d)) (lmT T κ (pfst P)) (app (psnd P) d) m ξ

/-- The least number that goes with it. -/
noncomputable def nmT (T κ π P d : V) : V := lst fun m => m ∈ (omega : V) ∧
  GmT T κ (sgT π d) (pfst (app (pfst P) d)) (psnd (app (pfst P) d)) (lmT T κ (pfst P)) (app (psnd P) d) m (xiT T κ π P d)

/-- The finite sequences after the move. -/
noncomputable def nxA (T κ π P : V) : V := lam (Rl V) fun d => opair (snoc (pfst (app (pfst P) d)) (nmT T κ π P d)) (snoc (psnd (app (pfst P) d)) (xiT T κ π P d))

/-- The ordinal after the answer. -/
noncomputable def nxH (T κ π P : V) : V := lam (Rl V) fun d => lst fun h' => DnR (lmT T κ (pfst P)) (lmT T κ (nxA T κ π P)) (app (psnd P) d) h' ∧
  WnT T κ (sgT π d) (pfst (app (nxA T κ π P) d)) (psnd (app (nxA T κ π P) d)) (lmT T κ (nxA T κ π P)) h'

@[defn] protected theorem DT.xiT {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => xiT (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.xiT; prove_def

@[defn] protected theorem DT.nmT {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => nmT (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.nmT; prove_def

@[defn] protected theorem DT.nxA {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => nxA (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.nxA; prove_def

@[defn] protected theorem DT.nxH {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => nxH (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.nxH; prove_def

/-- The invariant of the recursion, at the stage `m`. -/
structure StT (T κ π P m : V) : Prop where
  inv : InvR (pfst P) ∧ InvR (psnd P)
  win : Cn Dg fun d => WnT T κ (sgT π d) (pfst (app (pfst P) d)) (psnd (app (pfst P) d)) (lmT T κ (pfst P)) (app (psnd P) d)
  seq : Cn Dg fun d => psnd (app (pfst P) d) ∈ FinSeq κ ∧ dom (psnd (app (pfst P) d)) = m
  cst : ∃ u, u ∈ FinSeq (omega : V) ∧ dom u = m ∧ Cn Dg fun d => pfst (app (pfst P) d) = u

theorem stT_iff : StT T κ π P m ↔ (InvR (pfst P) ∧ InvR (psnd P)) ∧
    (Cn Dg fun d => WnT T κ (sgT π d) (pfst (app (pfst P) d)) (psnd (app (pfst P) d)) (lmT T κ (pfst P)) (app (psnd P) d)) ∧
    (Cn Dg fun d => psnd (app (pfst P) d) ∈ FinSeq κ ∧ dom (psnd (app (pfst P) d)) = m) ∧ ∃ u, u ∈ FinSeq (omega : V) ∧ dom u = m ∧ Cn Dg fun d => pfst (app (pfst P) d) = u :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

@[defn] protected theorem DP.stT {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => StT (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by simp only [stT_iff]; prove_def

/-- **One step of the recursion**: the invariant is preserved, and on a cone the sequences are extended and the ordinals go down. -/
theorem StT.step (h : StT T κ π P m) (hA : AD V) (hD : DCon (Rl V)) (hκ : IsOrd κ) (hT : IsTreeOn T κ)
    (hπs : ∀ C, C ∈ TyS T κ → ∃ y, y ∈ Rl V ∧ app π y = C) (hm : m ∈ (omega : V)) :
    StT T κ π (opair (nxA T κ π P) (nxH T κ π P)) (succ m) ∧
      (Cn Dg fun d => rst (psnd (app (nxA T κ π P) d)) m = psnd (app (pfst P) d)) ∧
      Cn Dg fun d => DnR (lmT T κ (pfst P)) (lmT T κ (nxA T κ π P)) (app (psnd P) d) (app (nxH T κ π P) d) := by
  have hm' := succ_mem_omega hm
  have hdg := isDegree_Dg (V := V)
  have eA : ∀ d, d ∈ Rl V → app (nxA T κ π P) d = opair (snoc (pfst (app (pfst P) d)) (nmT T κ π P d)) (snoc (psnd (app (pfst P) d)) (xiT T κ π P d)) := fun d hd => app_lam hd
  -- invariance
  have ix : ∀ d d', d ∈ Rl V → d' ∈ Rl V → Dg d d' → Dg d' d → xiT T κ π P d = xiT T κ π P d' := fun d d' hd hd' h1 h2 => by
    rw [xiT, xiT, sgT_congr h1 h2, h.inv.1 d d' hd hd' h1 h2, h.inv.2 d d' hd hd' h1 h2]
  have im : ∀ d d', d ∈ Rl V → d' ∈ Rl V → Dg d d' → Dg d' d → nmT T κ π P d = nmT T κ π P d' := fun d d' hd hd' h1 h2 => by
    rw [nmT, nmT, sgT_congr h1 h2, h.inv.1 d d' hd hd' h1 h2, h.inv.2 d d' hd hd' h1 h2, ix d d' hd hd' h1 h2]
  have iA : InvR (nxA T κ π P) := fun d d' hd hd' h1 h2 => by
    rw [eA d hd, eA d' hd', h.inv.1 d d' hd hd' h1 h2, ix d d' hd hd' h1 h2, im d d' hd hd' h1 h2]
  have iH : InvR (nxH T κ π P) := fun d d' hd hd' h1 h2 => by
    rw [nxH, app_lam hd, app_lam hd', sgT_congr h1 h2, h.inv.2 d d' hd hd' h1 h2, iA d d' hd hd' h1 h2]
  -- the moves are good
  have hg : Cn Dg fun d => (xiT T κ π P d ∈ κ ∧ nmT T κ π P d ∈ (omega : V)) ∧
      GmT T κ (sgT π d) (pfst (app (pfst P) d)) (psnd (app (pfst P) d)) (lmT T κ (pfst P)) (app (psnd P) d) (nmT T κ π P d) (xiT T κ π P d) :=
    h.win.mono fun d _ h1 => by
      obtain ⟨k, hk, ξ, hξ, h2⟩ := h1.exists_move
      obtain ⟨-, ⟨h3, k', hk', h4⟩, -⟩ := lst_spec (P := fun ξ => ξ ∈ κ ∧ ∃ m, m ∈ (omega : V) ∧
        GmT T κ (sgT π d) (pfst (app (pfst P) d)) (psnd (app (pfst P) d)) (lmT T κ (pfst P)) (app (psnd P) d) m ξ) (hκ.mem hξ) ⟨hξ, k, hk, h2⟩
      obtain ⟨-, ⟨h5, h6⟩, -⟩ := lst_spec (P := fun m => m ∈ (omega : V) ∧
        GmT T κ (sgT π d) (pfst (app (pfst P) d)) (psnd (app (pfst P) d)) (lmT T κ (pfst P)) (app (psnd P) d) m (xiT T κ π P d)) (isOrd_of_mem_omega hk') ⟨hk', h4⟩
      exact ⟨⟨h3, h5⟩, h6⟩
  -- the number is constant
  obtain ⟨u, hu, hum, hcu⟩ := h.cst
  obtain ⟨k, hk, hck⟩ := hA.cn_const_omega hdg (F := fun d => nmT T κ π P d) (hg.mono fun d _ h1 => h1.1.2) im
  have hu' : Cn Dg fun d => pfst (app (nxA T κ π P) d) = snoc u k := (hcu.and hdg hck).mono fun d hd ⟨h1, h2⟩ => by rw [eA d hd, pfst_opair, h1, h2]
  -- the sequences
  have hs' : Cn Dg fun d => (psnd (app (nxA T κ π P) d) ∈ FinSeq κ ∧ dom (psnd (app (nxA T κ π P) d)) = succ m) ∧
      rst (psnd (app (nxA T κ π P) d)) m = psnd (app (pfst P) d) := (h.seq.and hdg hg).mono fun d hd ⟨⟨h1, h2⟩, h3, _⟩ => by
    rw [eA d hd, psnd_opair]
    refine ⟨⟨snoc_mem_FinSeq h1 h3.1, by rw [dom_snoc h1 h3.1, h2]⟩, ?_⟩
    rw [← h2]; exact (mem_FinSeq_dom h1).2.rst_snoc h3.1
  have hty : IsTypeN T κ (succ m) (lmT T κ (nxA T κ π P)) := isTypeN_lmT hA iA (hs'.mono fun d _ h1 => h1.1)
  have hrs : rsT (lmT T κ (nxA T κ π P)) m = lmT T κ (pfst P) :=
    rsT_lmT (hs'.mono fun d _ h1 => ⟨h1.1.1, (by rw [h1.1.2]; exact fun z hz => mem_succ.2 (.inl hz)), h1.2⟩)
  -- the limit is a legal answer
  have hsk : snoc u k ∈ FinSeq (omega : V) := snoc_mem_FinSeq hu hk
  obtain ⟨x, hx⟩ := exists_mem_nb hsk
  obtain ⟨hxf, hxr⟩ := mem_nb.1 hx
  rw [dom_snoc hu hk, hum] at hxr
  have hic : icT (succ m) x ∈ lmT T κ (nxA T κ π P) := (mem_sep).2 ⟨icT_mem hm' (mem_Rl.2 hxf), ((hs'.and hdg hu').and hdg hg).mono fun d hd ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ => by
    rw [icT_mem_typ hm' (mem_Rl.2 hxf), h1.2, hxr, ← h2]
    refine ⟨Subset.refl _, ?_⟩
    rw [show rst (psnd (app (nxA T κ π P) d)) (succ m) = psnd (app (nxA T κ π P) d) from by rw [← h1.2]; exact (mem_FinSeq_dom h1.1).2.rst_self, eA d hd, pfst_opair, psnd_opair]
    exact h3.2.1⟩
  obtain ⟨y, hy, hπy⟩ := hπs _ (mem_TyS.2 ⟨_, hm', hty⟩)
  have hsg : Cn Dg fun d => lmT T κ (nxA T κ π P) ∈ sgT π d := (cn_cone hy).mono fun d _ h1 => mem_sgT.2 ⟨y, h1, _, hm', by rw [hπy, hty.rsT_eq (Subset.refl _)]⟩
  have hH : Cn Dg fun d => DnR (lmT T κ (pfst P)) (lmT T κ (nxA T κ π P)) (app (psnd P) d) (app (nxH T κ π P) d) ∧
      WnT T κ (sgT π d) (pfst (app (nxA T κ π P) d)) (psnd (app (nxA T κ π P) d)) (lmT T κ (nxA T κ π P)) (app (nxH T κ π P) d) :=
    (((hg.and hdg hsg).and hdg hcu).and hdg hck).mono fun d hd ⟨⟨⟨⟨_, _, h2⟩, h3⟩, h4⟩, h5⟩ => by
      obtain ⟨h', h6, h7⟩ := h2 _ h3 (by
        rw [h4, h5, LgT, hum]
        exact ⟨hty, hrs, x, mem_Rl.2 hxf, hxr, hic⟩)
      have h8 : IsOrd h' := by
        obtain ⟨v, hv, -, h9⟩ := h6
        have h10 := isTypeN_lmT (T := T) hA h.inv.1 h.seq
        obtain ⟨h11, h12, h13⟩ := h10.mem_dmT.1 hv
        exact (hty.isOrd_rnT hκ hT hD (hty.mem_dmT.2 ⟨h11, Subset.trans h12 fun z hz => mem_succ.2 (.inl hz), h13⟩)).mem h9
      have h9 := (lst_spec (P := fun h' => DnR (lmT T κ (pfst P)) (lmT T κ (nxA T κ π P)) (app (psnd P) d) h' ∧
        WnT T κ (sgT π d) (pfst (app (nxA T κ π P) d)) (psnd (app (nxA T κ π P) d)) (lmT T κ (nxA T κ π P)) h') h8 ⟨h6, by rw [eA d hd, pfst_opair, psnd_opair]; exact h7⟩).2.1
      rw [nxH, app_lam hd]; exact h9
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hs'.mono fun d _ h1 => h1.2, hH.mono fun d _ h1 => h1.1⟩
  · rw [pfst_opair, psnd_opair]; exact ⟨iA, iH⟩
  · rw [pfst_opair, psnd_opair]; exact hH.mono fun d _ h1 => h1.2
  · rw [pfst_opair]; exact hs'.mono fun d _ h1 => h1.1
  · rw [pfst_opair]; exact ⟨_, hsk, by rw [dom_snoc hu hk, hum], hu'⟩

/-- **For some degree the first player has no good initial position**, if every type is of the form `π y`. -/
theorem AD.exists_not_wnT (hA : AD V) (hD : DCon (Rl V)) (hκ : IsOrd κ) (hT : IsTreeOn T κ)
    (hπs : ∀ C, C ∈ TyS T κ → ∃ y, y ∈ Rl V ∧ app π y = C) : ∃ d, d ∈ Rl V ∧ ∀ h, IsOrd h → ¬ WnT T κ (sgT π d) ∅ ∅ (typ T κ ∅) h := by
  by_contra hcon
  push Not at hcon
  have hdg := isDegree_Dg (V := V)
  let P₀ : V := opair (lam (Rl V) fun _ => opair ∅ ∅) (lam (Rl V) fun d => lst fun h => WnT T κ (sgT π d) ∅ ∅ (typ T κ ∅) h)
  obtain ⟨f, hf, hf0, hfs⟩ := exists_rec_omega P₀ (T := fun _ P => opair (nxA T κ π P) (nxH T κ π P)) (by prove_def)
  have e0 : ∀ d, d ∈ Rl V → app (lam (Rl V) fun _ => opair (∅ : V) ∅) d = opair ∅ ∅ := fun d hd => app_lam hd
  have hl0 : lmT T κ (lam (Rl V) fun _ => opair (∅ : V) ∅) = typ T κ ∅ := SetModel.ext fun c => by
    rw [lmT, mem_sep]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨d, hd, h1⟩ := Cn.exists hdg h
      rwa [e0 d hd, psnd_opair] at h1
    · exact fun h => ⟨(mem_typ.1 h).1, Cn.of_forall fun d hd => by rwa [e0 d hd, psnd_opair]⟩
  have hst : ∀ k, k ∈ (omega : V) → StT T κ π (app f k) k := fun k hk => by
    refine omega_induction (P := fun k => StT T κ π (app f k) k) (by prove_def) ?_ (fun k hk ih => ?_) hk
    · rw [hf0]
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ∅, empty_mem_FinSeq _, dom_empty, ?_⟩
      · rw [pfst_opair]; exact fun d d' hd hd' _ _ => by rw [e0 d hd, e0 d' hd']
      · rw [psnd_opair]; exact fun d d' hd hd' h1 h2 => by rw [app_lam hd, app_lam hd', sgT_congr h1 h2]
      · refine Cn.of_forall fun d hd => ?_
        obtain ⟨h, ho, h1⟩ := hcon d hd
        rw [pfst_opair, psnd_opair, e0 d hd, pfst_opair, psnd_opair, hl0, app_lam hd]
        exact (lst_spec (P := fun h => WnT T κ (sgT π d) ∅ ∅ (typ T κ ∅) h) ho h1).2.1
      · refine Cn.of_forall fun d hd => ?_
        rw [pfst_opair, e0 d hd, psnd_opair]; exact ⟨empty_mem_FinSeq κ, dom_empty⟩
      · exact Cn.of_forall fun d hd => by rw [pfst_opair, e0 d hd, pfst_opair]
    · rw [hfs k hk]; exact (ih.step hA hD hκ hT hπs hk).1
  -- the types and the relations between the stages
  let p : V → V := fun k => lmT T κ (pfst (app f k))
  let sq : V → V → V := fun k d => psnd (app (pfst (app f k)) d)
  have hp : ∀ k, k ∈ (omega : V) → IsTypeN T κ k (p k) := fun k hk => isTypeN_lmT hA (hst k hk).inv.1 (hst k hk).seq
  have hr : ∀ k, k ∈ (omega : V) → (Cn Dg fun d => rst (sq (succ k) d) k = sq k d) ∧ Cn Dg fun d => DnR (p k) (p (succ k)) (app (psnd (app f k)) d) (app (psnd (app f (succ k))) d) := fun k hk => by
    have h1 := ((hst k hk).step hA hD hκ hT hπs hk).2
    have e1 : pfst (app f (succ k)) = nxA T κ π (app f k) := by rw [hfs k hk, pfst_opair]
    have e2 : psnd (app f (succ k)) = nxH T κ π (app f k) := by rw [hfs k hk, psnd_opair]
    simp only [p, sq, e1, e2]; exact h1
  obtain ⟨d₀, hd₀, h1⟩ := Cn.exists hdg (Cn.all hA hdg (P := fun k d => DnR (p k) (p (succ k)) (app (psnd (app f k)) d) (app (psnd (app f (succ k))) d)) fun k hk => (hr k hk).2)
  obtain ⟨w, hw, h2⟩ := hD.ccRl.exists_seq (P := fun k v => v ∈ dmT (p k) ∧ app (rnT (p k)) v = app (psnd (app f k)) d₀ ∧ app (psnd (app f (succ k))) d₀ ∈ app (rnT (p (succ k))) v)
    fun k hk => let ⟨v, hv, h2⟩ := h1 k hk; ⟨v, ((hp k hk).mem_dmT.1 hv).1, hv, h2⟩
  have hw' : ∀ k, k ∈ (omega : V) → app w k ∈ dmT (p (succ k)) := fun k hk => by
    obtain ⟨h3, h4, h5⟩ := (hp k hk).mem_dmT.1 (h2 k hk).1
    exact (hp _ (succ_mem_omega hk)).mem_dmT.2 ⟨h3, Subset.trans h4 fun z hz => mem_succ.2 (.inl hz), h5⟩
  have h3 : ∀ k, k ∈ (omega : V) → cmT (app w k) (app w (succ k)) ∉ p (succ k) := fun k hk => by
    have hk' := succ_mem_omega hk
    rw [← (hp _ hk').rnT_mem_iff hκ hT hD (h2 _ hk').1 (hw' k hk), (h2 _ hk').2.1]
    exact (h2 k hk).2.2
  -- one degree at which all sequences realize the comparisons
  obtain ⟨d, -, h4⟩ := Cn.exists hdg (Cn.all hA hdg (P := fun k d => (rst (sq (succ k) d) k = sq k d ∧ (sq (succ k) d ∈ FinSeq κ ∧ dom (sq (succ k) d) = succ k)) ∧
      (cmT (app w k) (app w (succ k)) ∈ p (succ k) ↔ cmT (app w k) (app w (succ k)) ∈ typ T κ (sq (succ k) d))) fun k hk =>
    ((hr k hk).1.and hdg (hst _ (succ_mem_omega hk)).seq).and hdg (cn_mem_lmT_iff hA (hst _ (succ_mem_omega hk)).inv.1 (cmT_mem (hw.app_mem hk) (hw.app_mem (succ_mem_omega hk)))))
  refine SetModel.not_descending (c := lam omega fun k => rkS T κ (sq k d) (app w k)) (f := lam omega fun k => k) fun k hk => ?_
  have hk' := succ_mem_omega hk
  obtain ⟨⟨h5, h6, h7⟩, h8⟩ := h4 k hk
  rw [app_lam hk, app_lam hk', app_lam hk, app_lam hk']
  have h9 := mt h8.2 (h3 k hk)
  rw [(hp _ hk').cmT_mem_typ_iff h7 (hw' k hk) (h2 _ hk').1] at h9
  have h10 : rkS T κ (sq k d) (app w k) = rkS T κ (sq (succ k) d) (app w k) := by
    rw [rkS, rkS, ← h5, rst_rst ((hp k hk).mem_dmT.1 (h2 k hk).1).2.1]
  rw [h10]
  exact (((hp _ hk').isOrd_rkS hκ hT h6 (h2 _ hk').1 h7).mem_or_subset ((hp _ hk').isOrd_rkS hκ hT h6 (hw' k hk) h7)).resolve_right h9

end Rec

/-! ### Sequences of types that give a semiscale -/

section Seq

variable {T κ F E : V}

/-- `F` is a sequence of types over `T` whose functions form a semiscale on the complement of the projection of `T`. The condition on the limits is written with the comparisons in the
types and with sequences of reals coded by a real, so that it is the same in models with the same reals. -/
def IsTSq (T κ F : V) : Prop := (∀ i, i ∈ (omega : V) → IsType T κ (app F i)) ∧ ∀ z, z ∈ Rl V → ∀ x, x ∈ Rl V → (∀ j, j ∈ (omega : V) → row j z ∉ proj T κ) →
  (∀ k, k ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ j, j ∈ (omega : V) → N ⊆ j → app (row j z) k = app x k) →
  (∀ i, i ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ j, j ∈ (omega : V) → N ⊆ j →
    cmT (mk (lenT (app F i)) (row j z)) (mk (lenT (app F i)) (row N z)) ∈ app F i ∧ cmT (mk (lenT (app F i)) (row N z)) (mk (lenT (app F i)) (row j z)) ∈ app F i) → x ∉ proj T κ

@[defn] protected theorem DP.isTSq {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => IsTSq (f c) (g c) (h c) := by
  unfold SetModel.IsTSq; prove_def

/-- The value of `phT` determines the class in the prewellorder. -/
theorem IsType.phT_eq_iff {p x y : V} (h : IsType T κ p) (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hD : DCon (Rl V)) (hx : x ∈ Rl V) (hxp : x ∉ proj T κ) (hy : y ∈ Rl V) (hyp : y ∉ proj T κ) :
    app (phT T κ p) x = app (phT T κ p) y ↔ cmT (mk (lenT p) x) (mk (lenT p) y) ∈ p ∧ cmT (mk (lenT p) y) (mk (lenT p) x) ∈ p := by
  obtain ⟨m, hm, h⟩ := h
  rw [app_phT hx hxp, app_phT hy hyp, h.lenT_eq hm]
  exact h.rnT_eq_iff hκ hT hD (h.mk_mem_dmT hm (Subset.refl _) hx hxp) (h.mk_mem_dmT hm (Subset.refl _) hy hyp)

theorem IsType.isOrd_phT {p x : V} (h : IsType T κ p) (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hD : DCon (Rl V)) (hx : x ∈ Rl V) (hxp : x ∉ proj T κ) :
    IsOrd (app (phT T κ p) x) := by
  obtain ⟨m, hm, h⟩ := h
  rw [app_phT hx hxp, h.lenT_eq hm]
  exact h.isOrd_rnT hκ hT hD (h.mk_mem_dmT hm (Subset.refl _) hx hxp)

/-- A sequence of types satisfies the limit condition if and only if its functions form a semiscale. -/
theorem isTSq_iff (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hD : DCon (Rl V)) (hF : ∀ i, i ∈ (omega : V) → IsType T κ (app F i)) :
    IsTSq T κ F ↔ IsSemiscale (lam omega fun i => phT T κ (app F i)) (Rl V \ proj T κ) := by
  have e : ∀ i, i ∈ (omega : V) → app (lam omega fun i => phT T κ (app F i)) i = phT T κ (app F i) := fun i hi => app_lam hi
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun x hx => (mem_sdiff.1 hx).1, fun i hi => by rw [e i hi]; exact isFn_lam _, fun i x hi hx => ?_, fun s x hs hx hc hev => mem_sdiff.2 ⟨hx, ?_⟩⟩
    · rw [e i hi]; exact (hF i hi).isOrd_phT hκ hT hD (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2
    have hsR := fun j hj => mem_sdiff.1 (hs.app_mem (a := j) hj)
    obtain ⟨z, hz, h1⟩ := exists_row (hs.isFn.isFunc (y := Rl V) fun j hj => (hsR j hj).1)
    refine h z hz x hx (fun j hj => by rw [h1 j hj]; exact (hsR j hj).2) (fun k hk => ?_) fun i hi => ?_
    · obtain ⟨N, hN, h2⟩ := hc k hk
      exact ⟨N, hN, fun j hj hNj => by rw [h1 j hj]; exact h2 j hj hNj⟩
    · obtain ⟨N, hN, h2⟩ := hev i hi
      refine ⟨N, hN, fun j hj hNj => ?_⟩
      have h3 := h2 j hj hNj
      rw [e i hi] at h3
      rw [h1 j hj, h1 N hN]
      exact ((hF i hi).phT_eq_iff hκ hT hD (hsR j hj).1 (hsR j hj).2 (hsR N hN).1 (hsR N hN).2).1 h3
  · intro h
    refine ⟨hF, fun z hz x hx hzp hc hev => ?_⟩
    have ha : IsFunc (lam omega fun j => row j z) omega (Rl V \ proj T κ) := (isFn_lam _).isFunc fun j hj => by
      rw [app_lam hj]; exact mem_sdiff.2 ⟨row_mem hz hj, hzp j hj⟩
    refine (mem_sdiff.1 (h.lim _ x ha hx (fun k hk => ?_) fun i hi => ?_)).2
    · obtain ⟨N, hN, h2⟩ := hc k hk
      exact ⟨N, hN, fun j hj hNj => by rw [app_lam hj]; exact h2 j hj hNj⟩
    · obtain ⟨N, hN, h2⟩ := hev i hi
      refine ⟨N, hN, fun j hj hNj => ?_⟩
      rw [e i hi, app_lam hj, app_lam hN]
      exact ((hF i hi).phT_eq_iff hκ hT hD (row_mem hz hj) (hzp j hj) (row_mem hz hN) (hzp N hN)).2 (h2 j hj hNj)

/-- If there is such a sequence of types, the complement of the projection is Suslin. -/
theorem IsTSq.isSuslin (h : IsTSq T κ F) (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hD : DCon (Rl V)) : IsSuslin (Rl V \ proj T κ) :=
  ((isTSq_iff hκ hT hD h.1).1 h).isSuslin hD.ccRl

/-- **A semiscale on the complement of a projection** (AD and dependent choice for reals). If the set of the types over `T` is an image of the reals, there is a sequence of types whose
functions form a semiscale on the complement of the projection of `T`. -/
theorem AD.exists_isTSq (h : AD V) (hD : DCon (Rl V)) (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hS : IsImR (TyS T κ)) : ∃ F, IsTSq T κ F := by
  obtain ⟨π, hπ, hπs⟩ := hS
  obtain ⟨d, hd, hw⟩ := h.exists_not_wnT hD hκ hT hπs
  let F : V := lam omega fun i => rsT (app π (tvD d (prl (succ i)))) (prr (succ i))
  have eF : ∀ i, i ∈ (omega : V) → app F i = rsT (app π (tvD d (prl (succ i)))) (prr (succ i)) := fun i hi => app_lam hi
  have hF : ∀ i, i ∈ (omega : V) → app F i ∈ sgT π d := fun i hi => by
    obtain ⟨t, m, ht, hm, h1⟩ := exists_pr (succ_mem_omega hi) (succ_ne_empty i)
    rw [eF i hi, h1, prl_pr ht hm, prr_pr ht hm]
    exact mem_sgT.2 ⟨_, ⟨t, ht, rfl⟩, m, hm, rfl⟩
  have hF' : ∀ p, p ∈ sgT π d → ∃ i, i ∈ (omega : V) ∧ app F i = p := fun p hp => by
    obtain ⟨y, ⟨t, ht, rfl⟩, m, hm, rfl⟩ := mem_sgT.1 hp
    obtain ⟨i, hi, h1⟩ := (omega_cases (pr_mem ht hm)).resolve_left (pr_ne ht hm)
    exact ⟨i, hi, by rw [eF i hi, ← h1, prl_pr ht hm, prr_pr ht hm]⟩
  have hFt : ∀ i, i ∈ (omega : V) → IsType T κ (app F i) := fun i hi => isType_of_mem_sgT hπ hd (hF i hi)
  refine ⟨F, (isTSq_iff hκ hT hD hFt).2 ⟨fun x hx => (mem_sdiff.1 hx).1, fun i hi => by rw [app_lam hi]; exact isFn_lam _, fun i x hi hx => ?_, fun s x hs hx hc hev => mem_sdiff.2 ⟨hx, ?_⟩⟩⟩
  · rw [app_lam hi]; exact (hFt i hi).isOrd_phT hκ hT hD (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2
  · refine notMem_proj_of_not_wnT hκ hT hD (mem_sgT.2 ⟨d, .refl d, ∅, empty_mem_omega, ?_⟩) hw hs hx hc fun p hp => ?_
    · obtain ⟨m, hm, h1⟩ := mem_TyS.1 (hπ.app_mem hd)
      exact ((h1.rsT empty_mem_omega fun z hz => (notMem_empty z hz).elim).eq_typ_empty).symm
    · obtain ⟨i, hi, rfl⟩ := hF' p hp
      have := hev i hi
      rwa [app_lam hi] at this

/-- **The dichotomy for the types**: if a set of reals `E` is not Wadge reducible to a type, then there is a sequence of types, all strictly below `E`, whose functions form a semiscale on the
complement of the projection. -/
theorem AD.exists_isTSq_of_not_wLe (h : AD V) (hD : DCon (Rl V)) (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hE : E ⊆ Rl V) (hn : ∀ C, IsType T κ C → ¬ WLe E C) :
    ∃ F, IsTSq T κ F ∧ ∀ i, i ∈ (omega : V) → WLe (app F i) E ∧ ¬ WLe E (app F i) := by
  have hle : ∀ C, IsType T κ C → WLe C E := fun C hC => (h.wLe_total (let ⟨_, _, h1⟩ := hC; h1.1) hE).resolve_right (hn C hC)
  obtain ⟨F, hF⟩ := h.exists_isTSq hD hκ hT (isImR_Rl.of_cover ⟨_, mem_TyS.2 (isType_typ (T := T) (empty_mem_FinSeq κ))⟩ (F := fun c => rd E c) fun C hC =>
    let ⟨c, hc, _, h1⟩ := (hle C (mem_TyS.1 hC)).exists_rd; ⟨c, hc, h1.symm⟩)
  exact ⟨F, hF, fun i hi => ⟨hle _ (hF.1 i hi), hn _ (hF.1 i hi)⟩⟩

/-- If the complement of the projection is not Suslin, every set of reals is Wadge reducible to a type. -/
theorem AD.exists_wLe_isType (h : AD V) (hD : DCon (Rl V)) (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hs : ¬ IsSuslin (Rl V \ proj T κ)) (hE : E ⊆ Rl V) :
    ∃ C, IsType T κ C ∧ WLe E C := by
  by_contra hcon
  push Not at hcon
  obtain ⟨F, hF, -⟩ := h.exists_isTSq_of_not_wLe hD hκ hT hE hcon
  exact hs (hF.isSuslin hκ hT hD)

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {T κ F p : W}

theorem map_cmT (v w : W) : e (cmT v w) = cmT (e v) (e w) := by rw [cmT, SetModel.mk, e.map_jn_all, e.map_cstR, e.map_jn_all, e.map_num]; rfl

theorem map_ncT (k : W) : e (ncT k) = ncT (e k) := by
  rw [ncT, cdT, SetModel.mk, SetModel.mk]; simp only [e.map_jn_all, e.map_cstR, e.map_num, e.map_empty]; rfl

theorem map_lenT : e (lenT p) = lenT (e p) := by
  rw [lenT, e.map_sUnion, e.map_sep (P' := fun k => ncT k ∈ e p) fun k _ => by rw [← e.map_ncT, e.mem_iff], e.map_omega]; rfl

/-- **The sequences of types with the limit condition are the same in models with the same reals.** -/
theorem isTSq_iff (hR : e (Rl W) = Rl U) (hκ : IsOrd κ) (hT : IsTreeOn T κ) : IsTSq (e T) (e κ) (e F) ↔ IsTSq T κ F := by
  have hp : ∀ x : W, e x ∈ proj (e T) (e κ) ↔ x ∈ proj T κ := fun x => e.mem_proj_iff_of_ord hT (.of_ord hκ)
  have hk : ∀ k x : W, e (SetModel.mk k x) = SetModel.mk (e k) (e x) := fun k x => by rw [SetModel.mk, e.map_jn_all, e.map_cstR]; rfl
  rw [IsTSq, IsTSq, ← e.map_omega, ← hR]
  simp only [e.forall_mem, e.exists_mem, ← e.map_app, ← e.map_row, ← e.map_lenT, ← hk, ← e.map_cmT, e.mem_iff, hp, e.eq_iff, e.subset_iff, e.isType_iff hR hκ hT]

end EndEmb

end Seq

/-! ### A function that bounds the types -/

section Bound

variable {T κ x u f : V}

/-- The rows of `u` contain, as characteristic functions on the reals `tvD x t` computed from `x`, the traces of all types of finite sequences. -/
def BdT (T κ x u : V) : Prop := ∀ s, s ∈ FinSeq κ → ∃ k, k ∈ (omega : V) ∧ ∀ t, t ∈ (omega : V) → (app (row k u) t = ∅ ↔ tvD x t ∈ typ T κ s)

@[defn] protected theorem DP.bdT {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => BdT (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.BdT; prove_def

/-- Under AD the traces of the types on the reals computed from `x` form a countable set. -/
theorem AD.exists_bdT (h : AD V) (hκ : IsOrd κ) (T x : V) : ∃ u, u ∈ Rl V ∧ BdT T κ x u := by
  classical
  let G : V → V := fun s => lam omega fun t => if tvD x t ∈ typ T κ s then ∅ else num 1
  have hG : ∀ s, G s ∈ Rl V := fun s => mem_Rl.2 ((isFn_lam _).isFunc fun t ht => by
    rw [app_lam ht]; split_ifs
    · exact empty_mem_omega
    · exact num_mem_omega 1)
  have hd : DT fun c : Fin 1 → V => G (c 0) := by prove_def
  have h1 : FinSeq κ ≼ᶜ κ ∪ omega := (leC_of_subset (FinSeq_mono fun a ha => mem_union.2 (.inl ha))).trans
    (FinSeq_leC_ord (hκ.union isOrd_omega) fun a ha => mem_union.2 (.inr ha))
  have h2 : repl (FinSeq κ) G ≼ᶜ omega := h.leC_omega_of_leC_ord (hκ.union isOrd_omega)
    ((repl_leC_of_leC_ord (hκ.union isOrd_omega) h1 (F := G) hd).trans h1) (leC_of_subset fun z hz => by
      obtain ⟨s, _, rfl⟩ := (mem_repl hd).1 hz; exact hG s)
  obtain ⟨F, hF, h3, h4⟩ := exists_enum_omega (cstR ∅) h2
  obtain ⟨u, hu, h5⟩ := exists_row (hF.isFunc (y := Rl V) fun k hk => by
    rcases h3 k hk with h6 | h6
    · obtain ⟨a, _, h7⟩ := (mem_repl hd).1 h6; rw [h7]; exact hG a
    · rw [h6]; exact cstR_mem empty_mem_omega)
  refine ⟨u, hu, fun s hs => ?_⟩
  obtain ⟨k, hk, h6⟩ := h4 _ (mem_repl_of_mem hs hd)
  refine ⟨k, hk, fun t ht => ?_⟩
  rw [h5 k hk, h6]
  change app (lam omega _) t = ∅ ↔ _
  rw [app_lam ht]
  split_ifs with h7
  · exact ⟨fun _ => h7, fun _ => rfl⟩
  · exact ⟨fun h8 => absurd h8 (succ_ne_empty _), fun h8 => absurd h8 h7⟩

/-- **A function that bounds the types makes the set of the types an image of the reals.** -/
theorem AD.isImR_TyS (h : AD V) (hf : ∀ x, x ∈ Rl V → app f x ∈ Rl V ∧ BdT T κ x (app f x)) : IsImR (TyS T κ) := by
  let G : V := sep (Rl V) fun w => ∃ k, k ∈ (omega : V) ∧ ∃ c, c ∈ Rl V ∧ ∃ z, z ∈ Rl V ∧ w = jn (cstR k) (jn c z) ∧
    ¬ (tg c = ∅ ↔ ∃ t, t ∈ (omega : V) ∧ tvD z t = cf (odd c) w ∧ app (row k (app f z)) t = ∅)
  have hGs : G ⊆ Rl V := fun w hw => ((mem_sep).1 hw).1
  have hn : ∀ C, IsType T κ C → ¬ WLe G C := fun C hC hle => by
    obtain ⟨m, hm, hC⟩ := hC
    obtain ⟨c, hc, -, hGc⟩ := hle.exists_rd
    obtain ⟨b, hb, hb1⟩ := isDegree_Dg.exists_bound (V := V) (f := lam omega cstR) ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact cstR_mem hk)
    have hz : jn b c ∈ Rl V := jn_mem hb hc
    obtain ⟨h1, h2⟩ := hf _ hz
    obtain ⟨s, hs, -, h3⟩ := hC.exists_on (S := omega) (.refl _) (F := fun t => tvD (jn b c) t) fun t ht => tvD_mem hz ht
    obtain ⟨k, hk, h4⟩ := h2 s hs
    have hw : jn (cstR k) (jn c (jn b c)) ∈ Rl V := jn_mem (cstR_mem hk) (jn_mem hc hz)
    have hzz := Dg.refl (jn b c)
    have hzc : Dg c (jn b c) := by simpa [odd_jn hb hc] using hzz.odd
    have hzb : Dg b (jn b c) := by simpa [evn_jn hb hc] using hzz.evn
    have hkz : Dg (cstR k) (jn b c) := by have := hb1 k hk; rw [app_lam hk] at this; exact this.trans hzb
    have hwz : Dg (jn (cstR k) (jn c (jn b c))) (jn b c) := hkz.jn (hzc.jn hzz)
    obtain ⟨t, ht, h5⟩ := hzc.odd.cf hwz
    have h6 : (∃ t', t' ∈ (omega : V) ∧ tvD (jn b c) t' = cf (odd c) (jn (cstR k) (jn c (jn b c))) ∧ app (row k (app f (jn b c))) t' = ∅) ↔
        cf (odd c) (jn (cstR k) (jn c (jn b c))) ∈ C := by
      constructor
      · rintro ⟨t', ht', h7, h8⟩
        rw [← h7]; exact (h3 t' ht').2 ((h4 t' ht').1 h8)
      · intro h7
        rw [h5] at h7
        exact ⟨t, ht, h5.symm, (h4 t ht).2 ((h3 t ht).1 h7)⟩
    have h7 : jn (cstR k) (jn c (jn b c)) ∈ G ↔ ¬ (tg c = ∅ ↔ cf (odd c) (jn (cstR k) (jn c (jn b c))) ∈ C) := by
      rw [← h6]
      refine ⟨fun h8 => ?_, fun h8 => (mem_sep).2 ⟨hw, k, hk, c, hc, _, hz, rfl, h8⟩⟩
      obtain ⟨-, k', hk', c', hc', z', hz', h9, h10⟩ := (mem_sep).1 h8
      obtain ⟨e1, e2⟩ := jn_inj (cstR_mem hk) (jn_mem hc hz) (cstR_mem hk') (jn_mem hc' hz') h9
      obtain ⟨e3, e4⟩ := jn_inj hc hz hc' hz' e2
      have e5 : k = k' := by rw [← app_cstR (n := k) empty_mem_omega, e1, app_cstR empty_mem_omega]
      subst e5; rw [← e3, ← e4] at h10; exact h10
    have h8 : jn (cstR k) (jn c (jn b c)) ∈ G ↔ (tg c = ∅ ↔ cf (odd c) (jn (cstR k) (jn c (jn b c))) ∈ C) := by
      conv_lhs => rw [hGc]
      rw [mem_rd]; exact and_iff_right hw
    exact iff_not_self (h8.symm.trans h7)
  exact isImR_Rl.of_cover ⟨_, mem_TyS.2 (isType_typ (T := T) (empty_mem_FinSeq κ))⟩ (F := fun c => rd G c) fun C hC =>
    let ⟨c, hc, _, h1⟩ := ((h.wLe_total (let ⟨_, _, h1⟩ := mem_TyS.1 hC; h1.1) hGs).resolve_right (hn C (mem_TyS.1 hC))).exists_rd; ⟨c, hc, h1.symm⟩

/-- The pairs of a real `x` and a real `u` whose rows contain the traces of all types on the reals computed from `x`. -/
noncomputable def QT (T κ : V) : V := sep (Rl V) fun w => BdT T κ (evn w) (odd w)

@[defn] protected theorem DT.qT {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => QT (f c) (g c) := by unfold SetModel.QT; prove_def

theorem jn_mem_QT (hx : x ∈ Rl V) (hu : u ∈ Rl V) : jn x u ∈ QT T κ ↔ BdT T κ x u := by
  rw [QT, mem_sep, evn_jn hx hu, odd_jn hx hu]; exact and_iff_right (jn_mem hx hu)

/-- If `QT T κ` has a uniformization, the set of the types is an image of the reals. -/
theorem AD.isImR_TyS_of_unif (h : AD V) (hκ : IsOrd κ) {F : V} (hF : F ⊆ QT T κ)
    (hu : ∀ y, y ∈ Rl V → (∃ z, z ∈ Rl V ∧ jn y z ∈ QT T κ) → ∃! z, z ∈ Rl V ∧ jn y z ∈ F) : IsImR (TyS T κ) := by
  have h2 : ∀ y, y ∈ Rl V → ∃! z, z ∈ Rl V ∧ jn y z ∈ F := fun y hy =>
    hu y hy (let ⟨u, h2, h3⟩ := h.exists_bdT hκ T y; ⟨u, h2, (jn_mem_QT hy h2).2 h3⟩)
  obtain ⟨g, hg, h1⟩ := exists_fn_of_unique (R := fun y z => z ∈ Rl V ∧ jn y z ∈ F) (Rl V)
    (fun y hy => (h2 y hy).exists) fun y hy z z' h3 h4 => (h2 y hy).unique h3 h4
  exact h.isImR_TyS fun x hx => ⟨(h1 x hx).1, (jn_mem_QT hx (h1 x hx).1).1 (hF _ (h1 x hx).2)⟩

end Bound

end SetModel
