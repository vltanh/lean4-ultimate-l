module

public import UltimateL.Basic.Reflection.ConeUltrapower
public import UltimateL.Basic.Reflection.GenericBranches
public import UltimateL.Basic.Reflection.PointedReal

/-!
# Approximations to a branch of the ultrapower by the cone measure

Let `T` be a good tree on `ω × κ`, with the lists `Ξ x`, and let `f : ℝ → κ` be constant on degrees, with `f(x)` below the length of the list `Ξ x` for all `x` in a set `b₀`.

* `ucd k`: the code of an ordinal given by a function `k` on `ω`: the digit at the pair `(i, j)` is `0` if and only if `k(i) ≤ k(j)`.
* `nbT a T κ Ξ f x`: the pairs `(t, s)` of a finite sequence `t` in `f(x) + 1` and a finite sequence `s` in `κ`, not longer than `t`, such that `s` is a node of `T` over the real
  `⟨a, x, ucd t, z⟩`, where `z` is the member `f(x)` of the list `Ξ x`.
* `gdT a T κ Ξ f x`: the kernel of this set. `IsGT.empty_mem_gdT`: it contains `(∅, ∅)`.
* `Ap c a T κ Ξ f q t σ`: finite sequences of functions that represent `t` and `σ` have values in `gdT a T κ Ξ f x` for all `x ∈ q`.
* `Ap.mem_ulT`: such sequences `σ` are the second coordinates of nodes of the ultrapower `ulT κ T`.
* `Ap.exists_snoc`: if `Ap` holds for `q`, `t`, `σ`, then for each extension `t'` of `t` there are a smaller condition, an extension of `t'` and an ordinal `v` for which it holds with `σ ⌢ v`.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 9.
* J. R. Steel, *The derived model theorem*, Section 7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Digits of tuples -/

section Digits

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {m k a x x' y y' u u' z z' i j N : V}

theorem mem_pr_left (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) : i ∈ pr i j :=
  omega_induction (P := fun i => i ∈ pr i j) (by prove_def) (by rw [pr_empty]; exact empty_mem_succ (dbl_mem hj)) (fun i hi ih => by
    have h1 := pr_mem hi hj
    have h2 := isOrd_of_mem_omega (dbl_mem h1)
    rw [pr_succ j hi]
    obtain ⟨p, hp, h3⟩ := (omega_cases h1).resolve_left (pr_ne hi hj)
    rw [h3, dbl_succ hp]
    refine mem_succ.2 ?_
    have h4 : succ i ⊆ succ (dbl p) := fun w hw => by
      have h5 : w ∈ succ p := by
        rw [← h3]
        rcases mem_succ.1 hw with h5 | rfl
        · exact (isOrd_of_mem_omega h1).1 i ih w h5
        · exact ih
      rcases mem_succ.1 h5 with h6 | rfl
      · exact mem_succ.2 (.inl (subset_dbl hp w h6))
      · exact ((isOrd_of_mem_omega hp).mem_succ_iff (isOrd_of_mem_omega (dbl_mem hp))).2 (subset_dbl hp)
    rcases ((isOrd_of_mem_omega (succ_mem_omega hi)).subset_iff (isOrd_of_mem_omega (succ_mem_omega (dbl_mem hp)))).1 h4 with h5 | h5
    · exact .inl h5
    · exact .inr h5) hi

theorem mem_pr_right (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) : j ∈ pr i j :=
  omega_induction (P := fun i => j ∈ pr i j) (by prove_def)
    (by rw [pr_empty]; exact ((isOrd_of_mem_omega hj).mem_succ_iff (isOrd_of_mem_omega (dbl_mem hj))).2 (subset_dbl hj))
    (fun i hi ih => by rw [pr_succ j hi]; exact subset_dbl (pr_mem hi hj) _ ih) hi

theorem prl_subset (m : V) : prl m ⊆ m := by
  rcases lst_eq_iff.1 (rfl : prl m = lst _) with ⟨-, ⟨i, hi, h, h1⟩, -⟩ | ⟨-, h⟩
  · have h2 := mem_pr_left h hi
    rw [← h1] at h2
    exact (isOrd_of_mem_omega (h1 ▸ pr_mem h hi)).1 _ h2
  · rw [h]; exact fun w hw => (notMem_empty w hw).elim

theorem prr_subset (m : V) : prr m ⊆ m := by
  rcases lst_eq_iff.1 (rfl : prr m = lst _) with ⟨-, ⟨i, hi, h, h1⟩, -⟩ | ⟨-, h⟩
  · have h2 := mem_pr_right hi h
    rw [← h1] at h2
    exact (isOrd_of_mem_omega (h1 ▸ pr_mem hi h)).1 _ h2
  · rw [h]; exact fun w hw => (notMem_empty w hw).elim

/-- Digits of `jn x y` below `N` depend on digits of `x` and `y` below `N`. -/
theorem app_jn_congr (hN : N ∈ (omega : V)) (hx : x ∈ Rl V) (hx' : x' ∈ Rl V) (hy : y ∈ Rl V) (hy' : y' ∈ Rl V) (h : ∀ m, m ∈ N → app x m = app x' m)
    (h' : ∀ m, m ∈ N → app y m = app y' m) : ∀ m, m ∈ N → app (jn x y) m = app (jn x' y') m := fun m hm => by
  have hmω := isOrd_omega.trans hm hN
  have hlt : ∀ {l}, l ∈ (omega : V) → l ⊆ m → l ∈ N := fun {l} hl h1 => by
    rcases ((isOrd_of_mem_omega hl).subset_iff (isOrd_of_mem_omega hmω)).1 h1 with h2 | rfl
    · exact (isOrd_of_mem_omega hN).trans h2 hm
    · exact hm
  obtain ⟨l, hl, rfl | rfl⟩ := dbl_cases hmω
  · rw [app_jn_dbl hx hy hl, app_jn_dbl hx' hy' hl, h l (hlt hl (subset_dbl hl))]
  · rw [app_jn_succ_dbl hx hy hl, app_jn_succ_dbl hx' hy' hl, h' l (hlt hl fun w hw => mem_succ.2 (.inl (subset_dbl hl w hw)))]

/-- The first `N` digits of a tuple depend on the first `N` digits of its members. -/
theorem rst_tp4_congr (hN : N ∈ (omega : V)) (ha : a ∈ (omega : V)) (hx : x ∈ Rl V) (hx' : x' ∈ Rl V) (hu : u ∈ Rl V) (hu' : u' ∈ Rl V) (hz : z ∈ Rl V)
    (hz' : z' ∈ Rl V) (h1 : ∀ m, m ∈ N → app x m = app x' m) (h2 : ∀ m, m ∈ N → app u m = app u' m) (h3 : ∀ m, m ∈ N → app z m = app z' m) :
    rst (tp4 a x u z) N = rst (tp4 a x' u' z') N := by
  have hN' := mem_omega_subset hN
  have h4 := app_jn_congr hN (cstR_mem ha) (cstR_mem ha) (jn_mem hx (jn_mem hu hz)) (jn_mem hx' (jn_mem hu' hz')) (fun _ _ => rfl)
    (app_jn_congr hN hx hx' (jn_mem hu hz) (jn_mem hu' hz') h1 (app_jn_congr hN hu hu' hz hz' h2 h3))
  have h5 := mem_Rl.1 (tp4_mem ha hx hu hz)
  have h6 := mem_Rl.1 (tp4_mem ha hx' hu' hz')
  exact (h5.rst hN').ext (h6.rst hN') fun m hm => by rw [h5.app_rst hN' hm, h6.app_rst hN' hm]; exact h4 m hm

/-- The code of the order of the values of `k`: the digit at the pair `(i, j)` is `0` if and only if `k(i) ≤ k(j)`. -/
noncomputable def ucd (k : V) : V := lam omega fun m => sep (succ ∅) fun _ => ¬ app k (prl m) ⊆ app k (prr m)

@[defn] protected theorem DT.ucd {f : (Fin n → V) → V} (hf : DT f) : DT fun c => ucd (f c) := by unfold SetModel.ucd; prove_def

theorem app_ucd_eq_empty_iff (hm : m ∈ (omega : V)) : app (ucd k) m = ∅ ↔ app k (prl m) ⊆ app k (prr m) := by
  rw [ucd, app_lam hm]
  constructor
  · intro h
    by_contra h1
    have h2 : (∅ : V) ∈ sep (succ ∅) fun _ => ¬ app k (prl m) ⊆ app k (prr m) := (mem_sep).2 ⟨mem_succ.2 (.inr rfl), h1⟩
    rw [h] at h2; exact notMem_empty _ h2
  · intro h
    exact eq_empty_iff.2 fun w hw => ((mem_sep).1 hw).2 h

theorem app_ucd_eq_one (hm : m ∈ (omega : V)) (h : ¬ app k (prl m) ⊆ app k (prr m)) : app (ucd k) m = succ ∅ := by
  rw [ucd, app_lam hm]
  exact SetModel.ext fun w => by rw [mem_sep]; exact and_iff_left h

theorem ucd_mem (k : V) : ucd k ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun m hm => by
  by_cases h : app k (prl m) ⊆ app k (prr m)
  · rw [show app (lam omega _) m = ∅ from (app_ucd_eq_empty_iff hm).2 h]; exact empty_mem_omega
  · rw [show app (lam omega _) m = succ ∅ from app_ucd_eq_one hm h]; exact succ_mem_omega empty_mem_omega)

/-- The digits of `ucd k` below `N` depend on the order of the values of `k` below `N`. -/
theorem app_ucd_congr {k' : V} (hN : N ∈ (omega : V)) (h : ∀ i j, i ∈ N → j ∈ N → (app k i ⊆ app k j ↔ app k' i ⊆ app k' j)) :
    ∀ m, m ∈ N → app (ucd k) m = app (ucd k') m := fun m hm => by
  have hmω := isOrd_omega.trans hm hN
  have hlt : ∀ {l}, l ∈ (omega : V) → l ⊆ m → l ∈ N := fun {l} hl h1 => by
    rcases ((isOrd_of_mem_omega hl).subset_iff (isOrd_of_mem_omega hmω)).1 h1 with h2 | rfl
    · exact (isOrd_of_mem_omega hN).trans h2 hm
    · exact hm
  have h1 := h _ _ (hlt (prl_mem_omega m) (prl_subset m)) (hlt (prr_mem_omega m) (prr_subset m))
  by_cases h2 : app k (prl m) ⊆ app k (prr m)
  · rw [(app_ucd_eq_empty_iff hmω).2 h2, (app_ucd_eq_empty_iff hmω).2 (h1.1 h2)]
  · rw [app_ucd_eq_one hmω h2, app_ucd_eq_one hmω (mt h1.2 h2)]

/-- For a function `k` of `ω` onto `β + 1` the real `ucd k` codes `β`. -/
theorem ordCode_ucd {β : V} (hβ : IsOrd β) (hk : IsFunc k omega (succ β)) (hs : ∀ ξ, ξ ∈ succ β → ∃ i, i ∈ (omega : V) ∧ app k i = ξ) : OrdCode (ucd k) β :=
  ⟨hβ, k, hk, hs, fun i j hi hj => by rw [app_ucd_eq_empty_iff (pr_mem hi hj), prl_pr hi hj, prr_pr hi hj]⟩

end Digits

/-! ### The possible nodes at a real -/

section Nodes

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {a c T κ Ξ f x s t t' q σ i k : V}

/-- The member `f x` of the list `Ξ x`. -/
noncomputable def zsq (Ξ f x : V) : V := app (app Ξ x) (app f x)

@[defn] protected theorem DT.zsq {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => zsq (f₁ c) (f₂ c) (f₃ c) := by
  unfold SetModel.zsq; prove_def

/-- The pairs of a finite sequence `t` in `f x + 1` and a finite sequence `s`, not longer than `t`, that is a node of `T` over `⟨a, x, ucd t, zsq Ξ f x⟩`. -/
noncomputable def nbT (a T κ Ξ f x : V) : V := sep (prod (FinSeq (succ (app f x))) (FinSeq κ)) fun p =>
  dom (psnd p) ⊆ dom (pfst p) ∧ opair (rst (tp4 a x (ucd (pfst p)) (zsq Ξ f x)) (dom (psnd p))) (psnd p) ∈ T

@[defn] protected theorem DT.nbT {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => nbT (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.nbT; prove_def

/-- The kernel of the set of the possible nodes. -/
noncomputable def gdT (a T κ Ξ f x : V) : V := kerT (succ (app f x)) κ (nbT a T κ Ξ f x)

@[defn] protected theorem DT.gdT {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => gdT (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.gdT; prove_def

/-- Finite sequences of functions that represent `t` and `σ` have values in the kernel at all `x ∈ q`. -/
def Ap (c a T κ Ξ f q t σ : V) : Prop := ∃ F H, (F ∈ FinSeq (Fnd κ) ∧ H ∈ FinSeq (Fnd κ)) ∧ (Reps c F t ∧ Reps c H σ) ∧ ∀ x, x ∈ q → opair (evS F x) (evS H x) ∈ gdT a T κ Ξ f x

@[defn] protected theorem DP.ap {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇)
    (h₈ : DT f₈) (h₉ : DT f₉) : DP fun c => Ap (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) (f₉ c) := by unfold SetModel.Ap; prove_def

theorem opair_mem_nbT : opair t s ∈ nbT a T κ Ξ f x ↔ (t ∈ FinSeq (succ (app f x)) ∧ s ∈ FinSeq κ) ∧ dom s ⊆ dom t ∧ opair (rst (tp4 a x (ucd t) (zsq Ξ f x)) (dom s)) s ∈ T := by
  rw [nbT, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

variable {e : Fin 5 → ℕ} (hT : IsGT e κ T Ξ) (hx : x ∈ Rl V) (hfx : app f x ∈ dom (app Ξ x))

include hT hx hfx

theorem zsq_mem : zsq Ξ f x ∈ Rl V := (hT.list.isFunc x hx).app_mem hfx

/-- **The kernel contains the empty node.** -/
theorem empty_mem_gdT (h : AD V) : opair ∅ ∅ ∈ gdT (num (e 4)) T κ Ξ f x := by
  have hO := hT.list.isOrd x hx
  have hfO := hO.mem hfx
  have hz := zsq_mem hT hx hfx
  have hC : succ (app f x) ≼ᶜ omega := succ_leC_omega ((leC_of_subset (hO.1 _ hfx)).trans (hT.list.ctbl x hx))
  have ha := num_mem_omega (V := V) (e 4)
  -- the digits that are used do not change if the finite sequence is extended
  have hd : ∀ {t t' N}, N ∈ (omega : V) → N ⊆ dom t → (∀ i, i ∈ dom t → app t i = app t' i) →
      rst (tp4 (num (e 4)) x (ucd t) (zsq Ξ f x)) N = rst (tp4 (num (e 4)) x (ucd t') (zsq Ξ f x)) N := fun {t t' N} hN hNt h1 =>
    rst_tp4_congr hN ha hx hx (ucd_mem _) (ucd_mem _) hz hz (fun _ _ => rfl) (app_ucd_congr hN fun i j hi hj => by rw [h1 i (hNt i hi), h1 j (hNt j hj)]) fun _ _ => rfl
  -- a branch over a function onto `f x + 1`
  have hbr : ∀ k, IsFunc k omega (succ (app f x)) → (∀ c, c ∈ succ (app f x) → ∃ i, i ∈ (omega : V) ∧ app k i = c) →
      ∃ b, IsFunc b omega κ ∧ ∀ n, n ∈ (omega : V) → opair (rst (tp4 (num (e 4)) x (ucd k) (zsq Ξ f x)) n) (rst b n) ∈ T := fun k hk hs =>
    (mem_proj.1 ((hT.list.mem_iff x _ _ hx (ucd_mem k) hz).2 ⟨_, hfx, ordCode_ucd hfO hk hs, rfl⟩)).2
  refine h.empty_mem_kerT hC ⟨_, mem_succ.2 (.inr rfl)⟩ hT.ord hT.inf (fun t t' s hts ht' htt => ?_) (fun p hp => ((mem_sep).1 hp).1) ?_ fun k hk hs => ?_
  · obtain ⟨⟨ht, hs⟩, h1, h2⟩ := opair_mem_nbT.1 hts
    refine opair_mem_nbT.2 ⟨⟨ht', hs⟩, Subset.trans h1 (dom_subset htt), ?_⟩
    rw [← hd (mem_FinSeq_dom hs).1 h1 fun i hi => ?_]; · exact h2
    exact ((mem_FinSeq_dom ht').2.opair_mem_iff (dom_subset htt i hi)).1 (htt _ ((mem_FinSeq_dom ht).2.opair_app_mem hi))
  · obtain ⟨k, hk, -, hs, -⟩ := exists_onto_deciding hC ⟨_, mem_succ.2 (.inr rfl)⟩ (D := ∅) (leC_of_subset fun w hw => (notMem_empty w hw).elim) (empty_mem_FinSeq _)
    obtain ⟨b, -, h1⟩ := hbr k hk hs
    have h2 := h1 ∅ empty_mem_omega
    rw [rst_empty, rst_empty] at h2
    exact opair_mem_nbT.2 ⟨⟨empty_mem_FinSeq _, empty_mem_FinSeq _⟩, Subset.refl _, by rw [dom_empty, rst_empty]; exact h2⟩
  · obtain ⟨b, hb, h1⟩ := hbr k hk hs
    refine ⟨b, hb, fun n hn => ⟨rst k n, rst_subset, opair_mem_nbT.2 ⟨⟨hk.rst_mem_FinSeq hn, hb.rst_mem_FinSeq hn⟩, ?_, ?_⟩⟩⟩
    · rw [(hb.rst (mem_omega_subset hn)).dom_eq, (hk.rst (mem_omega_subset hn)).dom_eq]; exact Subset.refl _
    · have h2 := (hk.rst (mem_omega_subset hn)).dom_eq
      rw [(hb.rst (mem_omega_subset hn)).dom_eq, hd (t := rst k n) (t' := k) hn (by rw [h2]; exact Subset.refl _) fun i hi => ?_]
      · exact h1 n hn
      · rw [h2] at hi; exact hk.app_rst (mem_omega_subset hn) hi

end Nodes

/-! ### Functions given on a condition -/

section Rank

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {κ c f g A w x : V}

/-- The order of the ordinals that represent functions is the order of the values on a cone. -/
theorem IsUltRk.app_subset_iff (h : AD V) (hc : IsUltRk κ c) (hκ : IsOrd κ) (hg : g ∈ Fnd κ) (hf : f ∈ Fnd κ) :
    app c g ⊆ app c f ↔ Cn Dg fun x => app g x ⊆ app f x := by
  have hO : ∀ {f}, f ∈ Fnd κ → ∀ x, x ∈ Rl V → IsOrd (app f x) := fun hf x hx => hκ.mem ((mem_Fnd.1 hf).1.app_mem hx)
  constructor
  · intro h1
    rcases cone_trichotomy h hκ hg hf with h2 | h2 | h2
    · exact h2.mono fun x hx h3 => (hO hf x hx).1 _ h3
    · exact h2.mono fun x _ h3 => h3 ▸ Subset.refl _
    · exact (mem_irrefl _ (h1 _ ((hc.mem_iff hg).2 ⟨f, hf, h2, rfl⟩))).elim
  · intro h1
    rcases (hc.isOrd_app hκ hf).mem_or_subset (hc.isOrd_app hκ hg) with h2 | h2
    · obtain ⟨f', hf', h3, h4⟩ := (hc.mem_iff hg).1 h2
      obtain ⟨x, -, ⟨h5, h6⟩, h7⟩ := (((hc.app_eq_iff h hκ hf hf').1 h4).and isDegree_Dg h3 |>.and isDegree_Dg h1).exists isDegree_Dg
      exact (mem_irrefl _ (h7 _ (h5 ▸ h6))).elim
    · exact h2

/-- The function that is constant on degrees and has the values `app w x` at the members `x` of `A`. -/
noncomputable def extD (κ A w : V) : V := lam (Rl V) fun y => sUnion (sep κ fun v => ∃ x, x ∈ A ∧ Dg x y ∧ Dg y x ∧ v = app w x)

@[defn] protected theorem DT.extD {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => extD (f₁ c) (f₂ c) (f₃ c) := by
  unfold SetModel.extD; prove_def

theorem app_extD (hA : A ⊆ Rl V) (hw : ∀ x, x ∈ A → app w x ∈ κ) (hi : ∀ x y, x ∈ A → y ∈ A → Dg x y → Dg y x → app w x = app w y) (hx : x ∈ A) :
    app (extD κ A w) x = app w x := by
  rw [extD, app_lam (hA x hx)]
  refine SetModel.ext fun z => ?_
  rw [mem_sUnion]
  constructor
  · rintro ⟨v, hv, hz⟩
    obtain ⟨-, y, hy, h1, h2, rfl⟩ := (mem_sep).1 hv
    rwa [hi x y hx hy h2 h1]
  · exact fun hz => ⟨_, (mem_sep).2 ⟨hw x hx, x, hx, .refl x, .refl x, rfl⟩, hz⟩

theorem extD_mem_Fnd (hκ : ∅ ∈ κ) (hw : ∀ x, x ∈ A → app w x ∈ κ) (hi : ∀ x y, x ∈ A → y ∈ A → Dg x y → Dg y x → app w x = app w y) :
    extD κ A w ∈ Fnd κ := by
  refine mem_Fnd.2 ⟨(isFn_lam _).isFunc fun y hy => ?_, fun y hy y' hy' h1 h2 => ?_⟩
  · rw [app_lam hy]
    by_cases h : ∃ x, x ∈ A ∧ Dg x y ∧ Dg y x
    · obtain ⟨x, hx, h1, h2⟩ := h
      have h3 : sUnion (sep κ fun v => ∃ x, x ∈ A ∧ Dg x y ∧ Dg y x ∧ v = app w x) = app w x := SetModel.ext fun z => by
        rw [mem_sUnion]
        constructor
        · rintro ⟨v, hv, hz⟩
          obtain ⟨-, x', hx', h3, h4, rfl⟩ := (mem_sep).1 hv
          rwa [hi x x' hx hx' (h1.trans h4) (h3.trans h2)]
        · exact fun hz => ⟨_, (mem_sep).2 ⟨hw x hx, x, hx, h1, h2, rfl⟩, hz⟩
      rw [h3]; exact hw x hx
    · have h3 : sUnion (sep κ fun v => ∃ x, x ∈ A ∧ Dg x y ∧ Dg y x ∧ v = app w x) = ∅ := eq_empty_iff.2 fun z hz => by
        obtain ⟨v, hv, -⟩ := mem_sUnion.1 hz
        obtain ⟨-, x, hx, h3, h4, -⟩ := (mem_sep).1 hv
        exact h ⟨x, hx, h3, h4⟩
      rw [h3]; exact hκ
  · rw [extD, app_lam hy, app_lam hy']
    congr 1
    refine SetModel.ext fun v => ?_
    rw [mem_sep, mem_sep]
    exact and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ =>
      ⟨fun ⟨h3, h4, h5⟩ => ⟨h3.trans h1, h2.trans h4, h5⟩, fun ⟨h3, h4, h5⟩ => ⟨h3.trans h2, h1.trans h4, h5⟩⟩

theorem dom_evS (H x : V) : dom (evS H x) = dom H := (isFn_lam _).dom_eq

end Rank

/-! ### The step -/

section Step

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {a c T κ Ξ f x s t t' q σ i k 𝔹 : V} {e : Fin 5 → ℕ}

/-- **One more ordinal of the branch.** If `Ap` holds for the condition `q` and the sequences `t` and `σ`, then for each extension `t'` of `t` there are a smaller condition, an extension of `t'`
and an ordinal `v` such that it holds with `σ ⌢ v`. -/
theorem Ap.exists_snoc (h : AD V) (hT : IsGT e κ T Ξ) (hc : IsUltRk κ c) (hcO : ∀ g, g ∈ Fnd κ → app c g ∈ ulO κ) (hB : IsPFam 𝔹) (hf : f ∈ Fnd κ)
    (hap : Ap c a T κ Ξ f q t σ) (hq : q ∈ 𝔹) (ht : t ∈ FinSeq (succ (app c f))) (hσ : σ ∈ FinSeq (ulO κ)) (ht' : t' ∈ FinSeq (succ (app c f))) (htt : t ⊆ t') :
    ∃ q' t'' v, (q' ∈ 𝔹 ∧ q' ⊆ q) ∧ (t'' ∈ FinSeq (succ (app c f)) ∧ t' ⊆ t'') ∧ v ∈ ulO κ ∧ Ap c a T κ Ξ f q' t'' (snoc σ v) := by
  have hκ := hT.ord
  have hκ0 : ∅ ∈ κ := hT.inf _ empty_mem_omega
  have hfm := mem_Fnd.1 hf
  obtain ⟨F, H, ⟨hF, hH⟩, ⟨hFt, hHσ⟩, hG⟩ := hap
  obtain ⟨hdF, hF1⟩ := mem_FinSeq_dom hF
  obtain ⟨hdH, hH1⟩ := mem_FinSeq_dom hH
  obtain ⟨hdt', ht'1⟩ := mem_FinSeq_dom ht'
  obtain ⟨hdt, ht1⟩ := mem_FinSeq_dom ht
  obtain ⟨hdσ, hσ1⟩ := mem_FinSeq_dom hσ
  have hdtt := dom_subset htt
  have htt' : ∀ i, i ∈ dom t → app t i = app t' i := fun i hi => (ht'1.opair_mem_iff (hdtt i hi)).1 (htt _ (ht1.opair_app_mem hi))
  -- functions that represent `t'`
  obtain ⟨F', hF'1, hF'2⟩ := exists_fn_of_mem_omega (R := fun i g => g ∈ Fnd κ ∧ app t' i = app c g) hdt' fun i hi => by
    rcases mem_succ.1 (ht'1.app_mem hi) with h1 | h1
    · obtain ⟨g, hg, -, h2⟩ := (hc.mem_iff hf).1 h1; exact ⟨g, hg, h2⟩
    · exact ⟨f, hf, h1⟩
  have hF'f : IsFunc F' (dom t') (Fnd κ) := hF'1.isFunc fun i hi => (hF'2 i hi).1
  have hdF' : dom F' = dom t' := hF'f.dom_eq
  have h2 : Cn Dg fun x => ∀ i, i ∈ (omega : V) → i ∈ dom t' → app (app F' i) x ⊆ app f x := Cn.all h isDegree_Dg fun i _ => by
    by_cases hi : i ∈ dom t'
    · have h1 : app c (app F' i) ⊆ app c f := by
        rw [← (hF'2 i hi).2]
        rcases mem_succ.1 (ht'1.app_mem hi) with h1 | h1
        · exact (hc.isOrd_app hκ hf).1 _ h1
        · rw [h1]; exact Subset.refl _
      exact ((hc.app_subset_iff h hκ (hF'2 i hi).1 hf).1 h1).mono fun x _ h3 _ => h3
    · exact .of_forall fun x _ h3 => (hi h3).elim
  have h3 : Cn Dg fun x => ∀ i, i ∈ (omega : V) → i ∈ dom t → app (app F i) x = app (app F' i) x := Cn.all h isDegree_Dg fun i _ => by
    by_cases hi : i ∈ dom t
    · exact ((hc.app_eq_iff h hκ (hF1.app_mem (hFt.1 ▸ hi)) (hF'2 i (hdtt i hi)).1).1 (by rw [← hFt.2 i hi, htt' i hi, (hF'2 i (hdtt i hi)).2])).mono fun x _ h3 _ => h3
    · exact .of_forall fun x _ h3 => (hi h3).elim
  obtain ⟨q₁, hq₁, hqq₁, h4⟩ := hB.exists_of_cn hq (h2.and isDegree_Dg h3)
  have hR : ∀ x, x ∈ q₁ → x ∈ Rl V := hB.sub q₁ hq₁
  have hsκ : ∀ x, x ∈ q₁ → succ (app f x) ⊆ κ := fun x hx y hy => by
    have h5 := hfm.1.app_mem (hR x hx)
    rcases mem_succ.1 hy with h6 | rfl
    · exact hκ.1 _ h5 y h6
    · exact h5
  have h5 : ∀ x, x ∈ q₁ → evS F' x ∈ FinSeq (succ (app f x)) ∧ evS F x ⊆ evS F' x := fun x hx => by
    have h6 := isFunc_evS hF'f (hR x hx)
    have h7 := isFunc_evS hF1 (hR x hx)
    refine ⟨mem_FinSeq.2 ⟨_, hdt', h6.isFn.isFunc fun i hi => ?_⟩, fun p hp => ?_⟩
    · rw [app_evS (hdF'.symm ▸ hi)]
      have h8 := (h4 x hx).1 i (mem_omega_subset hdt' i hi) hi
      rcases ((hκ.mem ((mem_Fnd.1 (hF'2 i hi).1).1.app_mem (hR x hx))).subset_iff (hκ.mem (hfm.1.app_mem (hR x hx)))).1 h8 with h9 | h9
      · exact mem_succ.2 (.inl h9)
      · exact mem_succ.2 (.inr h9)
    · obtain ⟨i, y, hi, -, rfl⟩ := mem_prod.1 (h7.1 p hp)
      have hi' : i ∈ dom t := hFt.1 ▸ hi
      rw [(h7.opair_mem_iff hi).1 hp, app_evS hi, (h4 x hx).2 i (mem_omega_subset hdF i hi) hi', ← app_evS (H := F') (x := x) (hdF'.symm ▸ hdtt i hi')]
      exact h6.opair_app_mem (hdtt i hi')
  -- the choice of an extension and of an ordinal at each real
  have hS : prod (FinSeq κ) κ ≼ᶜ κ := (prod_leC (FinSeq_leC_ord hκ hT.inf) (.refl κ)).trans (square_leC_ord hκ hT.inf)
  obtain ⟨W, -, hW⟩ := exists_fn_of_leC_ord hκ hS (R := fun x p => (pfst p ∈ FinSeq (succ (app f x)) ∧ evS F' x ⊆ pfst p) ∧
      opair (pfst p) (snoc (evS H x) (psnd p)) ∈ gdT a T κ Ξ f x) q₁ fun x hx => by
    obtain ⟨t₂, h6, h7, v, hv, h8⟩ := isDenseTree_kerT _ _ (hG x (hqq₁ x hx)) _ (h5 x hx).1 (h5 x hx).2
    refine ⟨opair t₂ v, opair_mem_prod.2 ⟨?_, hv⟩, ?_⟩
    · obtain ⟨h9, h10⟩ := mem_FinSeq_dom h6
      exact mem_FinSeq.2 ⟨_, h9, h10.isFn.isFunc fun i hi => hsκ x hx _ (h10.app_mem hi)⟩
    · rw [pfst_opair, psnd_opair]; exact ⟨⟨h6, h7⟩, h8⟩
  obtain ⟨j, hj, hinj⟩ := hS
  have hjw : ∀ x, x ∈ q₁ → app (lam q₁ fun x => app j (app W x)) x = app j (app W x) := fun x hx => app_lam hx
  obtain ⟨q₂, hq₂, hqq₂, h7⟩ := hB.inv q₁ (lam q₁ fun x => app j (app W x)) hq₁ fun x hx => by
    rw [hjw x hx]; exact hκ.mem (hj.app_mem (hW x hx).1)
  have h7 : ∀ x y, x ∈ q₂ → y ∈ q₂ → Dg x y → Dg y x → app W x = app W y := fun x y hx hy h8 h9 => by
    have h10 := h7 x y hx hy h8 h9
    rw [hjw x (hqq₂ x hx), hjw y (hqq₂ y hy)] at h10
    exact hinj _ _ (hW x (hqq₂ x hx)).1 (hW y (hqq₂ y hy)).1 h10
  obtain ⟨q₃, hq₃, hqq₃, N, h8⟩ := hB.exists_const hq₂ (F := fun x => dom (pfst (app W x))) (fun x hx => (mem_FinSeq_dom (hW x (hqq₂ x hx)).2.1.1).1) (by prove_def)
  have h9 : ∀ x, x ∈ q₃ → x ∈ q₁ := fun x hx => hqq₂ x (hqq₃ x hx)
  obtain ⟨x₀, hx₀⟩ := hB.ne q₃ hq₃
  have hN : N ∈ (omega : V) := h8 x₀ hx₀ ▸ (mem_FinSeq_dom (hW x₀ (h9 x₀ hx₀)).2.1.1).1
  have hWf : ∀ x, x ∈ q₃ → IsFunc (pfst (app W x)) N (succ (app f x)) := fun x hx => h8 x hx ▸ (mem_FinSeq_dom (hW x (h9 x hx)).2.1.1).2
  have hWv : ∀ x, x ∈ q₃ → psnd (app W x) ∈ κ := fun x hx => by
    obtain ⟨y, v, -, hv, h10⟩ := mem_prod.1 (hW x (h9 x hx)).1
    rw [h10, psnd_opair]; exact hv
  have hR3 : q₃ ⊆ Rl V := hB.sub q₃ hq₃
  -- the functions given by the choice
  have hw : ∀ i x, x ∈ q₃ → app (lam q₃ fun x => app (pfst (app W x)) i) x = app (pfst (app W x)) i := fun i x hx => app_lam hx
  have hw' : ∀ x, x ∈ q₃ → app (lam q₃ fun x => psnd (app W x)) x = psnd (app W x) := fun x hx => app_lam hx
  have hwκ : ∀ i, i ∈ N → ∀ x, x ∈ q₃ → app (lam q₃ fun x => app (pfst (app W x)) i) x ∈ κ := fun i hi x hx => by
    rw [hw i x hx]; exact hsκ x (h9 x hx) _ ((hWf x hx).app_mem hi)
  have hwκ' : ∀ x, x ∈ q₃ → app (lam q₃ fun x => psnd (app W x)) x ∈ κ := fun x hx => by rw [hw' x hx]; exact hWv x hx
  have hwi : ∀ i x y, x ∈ q₃ → y ∈ q₃ → Dg x y → Dg y x → app (lam q₃ fun x => app (pfst (app W x)) i) x = app (lam q₃ fun x => app (pfst (app W x)) i) y :=
    fun i x y hx hy h1 h2 => by rw [hw i x hx, hw i y hy, h7 x y (hqq₃ x hx) (hqq₃ y hy) h1 h2]
  have hwi' : ∀ x y, x ∈ q₃ → y ∈ q₃ → Dg x y → Dg y x → app (lam q₃ fun x => psnd (app W x)) x = app (lam q₃ fun x => psnd (app W x)) y :=
    fun x y hx hy h1 h2 => by rw [hw' x hx, hw' y hy, h7 x y (hqq₃ x hx) (hqq₃ y hy) h1 h2]
  let G := lam N fun i => extD κ q₃ (lam q₃ fun x => app (pfst (app W x)) i)
  have hGi : ∀ i, i ∈ N → app G i = extD κ q₃ (lam q₃ fun x => app (pfst (app W x)) i) := fun i hi => app_lam hi
  have hGf : IsFunc G N (Fnd κ) := (isFn_lam _).isFunc fun i hi => by rw [hGi i hi]; exact extD_mem_Fnd hκ0 (hwκ i hi) (hwi i)
  have hGx : ∀ i x, i ∈ N → x ∈ q₃ → app (app G i) x = app (pfst (app W x)) i := fun i x hi hx => by
    rw [hGi i hi, app_extD hR3 (hwκ i hi) (hwi i) hx, hw i x hx]
  have hZ := extD_mem_Fnd hκ0 hwκ' hwi'
  have hZx : ∀ x, x ∈ q₃ → app (extD κ q₃ (lam q₃ fun x => psnd (app W x))) x = psnd (app W x) := fun x hx => by rw [app_extD hR3 hwκ' hwi' hx, hw' x hx]
  have hev : ∀ x, x ∈ q₃ → evS G x = pfst (app W x) := fun x hx => (isFunc_evS hGf (hR3 x hx)).ext (hWf x hx) fun i hi => by
    rw [app_evS (hGf.dom_eq.symm ▸ hi), hGx i x hi hx]
  have hev' : ∀ x, x ∈ q₃ → evS (snoc H (extD κ q₃ (lam q₃ fun x => psnd (app W x)))) x = snoc (evS H x) (psnd (app W x)) := fun x hx => by
    have h10 := isFunc_snoc hH1 hZ
    have h11 := isFunc_evS hH1 (hR3 x hx)
    refine (isFunc_evS h10 (hR3 x hx)).ext (isFunc_snoc h11 (hWv x hx)) fun i hi => ?_
    rw [app_evS (h10.dom_eq.symm ▸ hi)]
    rcases mem_succ.1 hi with hi | rfl
    · rw [app_snoc_of_mem hH1 hZ hi, app_snoc_of_mem h11 (hWv x hx) hi, app_evS hi]
    · rw [app_snoc_last hH1 hZ, app_snoc_last h11 (hWv x hx), hZx x hx]
  -- the finite sequence that is represented
  have hti : ∀ i, i ∈ N → app (lam N fun i => app c (app G i)) i = app c (app G i) := fun i hi => app_lam hi
  have htf : IsFunc (lam N fun i => app c (app G i)) N (succ (app c f)) := (isFn_lam _).isFunc fun i hi => by
    rw [hti i hi]
    have h10 : app c (app G i) ⊆ app c f := (hc.app_subset_iff h hκ (hGf.app_mem hi) hf).2 <| hB.cn_of h hq₃ (fun x hx => by
      rw [hGx i x hi hx]
      rcases mem_succ.1 ((hWf x hx).app_mem hi) with h11 | h11
      · exact (hκ.mem (hfm.1.app_mem (hR3 x hx))).1 _ h11
      · rw [h11]; exact Subset.refl _) fun x y hx hy h11 h12 h13 => by
        rwa [← (mem_Fnd.1 (hGf.app_mem hi)).2 x hx y hy h11 h12, ← hfm.2 x hx y hy h11 h12]
    rcases ((hc.isOrd_app hκ (hGf.app_mem hi)).subset_iff (hc.isOrd_app hκ hf)).1 h10 with h11 | h11
    · exact mem_succ.2 (.inl h11)
    · exact mem_succ.2 (.inr h11)
  have hsub : ∀ x, x ∈ q₃ → dom t' ⊆ N ∧ ∀ i, i ∈ dom t' → app (app F' i) x = app (pfst (app W x)) i := fun x hx => by
    have h10 := isFunc_evS hF'f (hR3 x hx)
    have h11 := (hW x (h9 x hx)).2.1.2
    have h12 : dom t' ⊆ N := by have := dom_subset h11; rwa [h10.dom_eq, (hWf x hx).dom_eq] at this
    refine ⟨h12, fun i hi => ?_⟩
    rw [← app_evS (H := F') (x := x) (hdF'.symm ▸ hi)]
    exact ((hWf x hx).opair_mem_iff (h12 i hi)).1 (h11 _ (h10.opair_app_mem hi))
  have hdN := (hsub x₀ hx₀).1
  refine ⟨q₃, lam N fun i => app c (app G i), app c (extD κ q₃ (lam q₃ fun x => psnd (app W x))), ⟨hq₃, fun x hx => hqq₁ x (h9 x hx)⟩, ⟨mem_FinSeq.2 ⟨N, hN, htf⟩, fun p hp => ?_⟩,
    hcO _ hZ, G, snoc H (extD κ q₃ (lam q₃ fun x => psnd (app W x))), ⟨mem_FinSeq.2 ⟨N, hN, hGf⟩, snoc_mem_FinSeq hH hZ⟩, ⟨⟨by rw [hGf.dom_eq, htf.dom_eq], fun i hi => ?_⟩, ?_, ?_⟩, ?_⟩
  · obtain ⟨i, y, hi, -, rfl⟩ := mem_prod.1 (ht'1.1 p hp)
    refine (htf.opair_mem_iff (hdN i hi)).2 ?_
    rw [(ht'1.opair_mem_iff hi).1 hp, hti i (hdN i hi), (hF'2 i hi).2]
    refine (hc.app_eq_iff h hκ (hF'2 i hi).1 (hGf.app_mem (hdN i hi))).2 (hB.cn_of h hq₃ (P := fun x => app (app F' i) x = app (app G i) x) (fun x hx => ?_) fun x y hx hy h11 h12 h13 => ?_)
    · rw [hGx i x (hdN i hi) hx]; exact (hsub x hx).2 i hi
    · rwa [← (mem_Fnd.1 (hF'2 i hi).1).2 x hx y hy h11 h12, ← (mem_Fnd.1 (hGf.app_mem (hdN i hi))).2 x hx y hy h11 h12]
  · rw [htf.dom_eq] at hi; exact hti i hi
  · rw [(isFunc_snoc hH1 hZ).dom_eq, (isFunc_snoc hσ1 (hcO _ hZ)).dom_eq, hHσ.1]
  · intro i hi
    rw [(isFunc_snoc hσ1 (hcO _ hZ)).dom_eq] at hi
    have hH2 : IsFunc H (dom σ) (Fnd κ) := hHσ.1 ▸ hH1
    rcases mem_succ.1 hi with hi | rfl
    · rw [app_snoc_of_mem hσ1 (hcO _ hZ) hi, app_snoc_of_mem hH2 hZ hi]; exact hHσ.2 i hi
    · rw [app_snoc_last hσ1 (hcO _ hZ), app_snoc_last hH2 hZ]
  · intro x hx
    rw [hev x hx, hev' x hx]
    exact (hW x (h9 x hx)).2.2

/-- The empty sequences are approximations on a condition on which `f x` is below the length of the list `Ξ x`. -/
theorem ap_empty (h : AD V) (hT : IsGT e κ T Ξ) (hq : q ⊆ Rl V) (hfq : ∀ x, x ∈ q → app f x ∈ dom (app Ξ x)) : Ap c (num (e 4)) T κ Ξ f q ∅ ∅ := by
  have h1 : ∀ x : V, evS (∅ : V) x = ∅ := fun x => eq_empty_iff.2 fun z hz => by
    obtain ⟨i, hi, -⟩ := (mem_lam).1 hz
    rw [dom_empty] at hi; exact notMem_empty i hi
  refine ⟨∅, ∅, ⟨empty_mem_FinSeq _, empty_mem_FinSeq _⟩, ⟨⟨rfl, fun i hi => ?_⟩, rfl, fun i hi => ?_⟩, fun x hx => ?_⟩
  · rw [dom_empty] at hi; exact (notMem_empty i hi).elim
  · rw [dom_empty] at hi; exact (notMem_empty i hi).elim
  · rw [h1]; exact empty_mem_gdT hT (hq x hx) (hfq x hx) h

/-- **The approximations are nodes of the ultrapower.** Suppose that `Ap` holds for `q`, `t` and `σ`, and that the first digits of `⟨a, x, ucd t, zsq Ξ f x⟩`, as many as the length of `σ`, are the
finite sequence `s` for all `x ∈ q`. Then `(s, σ)` belongs to the ultrapower of the tree. -/
theorem Ap.mem_ulT (h : AD V) (hT : IsGT e κ T Ξ) (hc : IsUltRk κ c) (hB : IsPFam 𝔹) (hfq : ∀ x, x ∈ q → app f x ∈ dom (app Ξ x))
    (hap : Ap c (num (e 4)) T κ Ξ f q t σ) (hq : q ∈ 𝔹) (ht : t ∈ FinSeq (succ (app c f))) (hσ : σ ∈ FinSeq (ulO κ))
    (hs : ∀ x, x ∈ q → rst (tp4 (num (e 4)) x (ucd t) (zsq Ξ f x)) (dom σ) = s) : opair s σ ∈ ulT κ T := by
  have hκ := hT.ord
  have ha := num_mem_omega (V := V) (e 4)
  obtain ⟨F, H, ⟨hF, hH⟩, ⟨hFt, hHσ⟩, hG⟩ := hap
  obtain ⟨hdF, hF1⟩ := mem_FinSeq_dom hF
  obtain ⟨hdH, hH1⟩ := mem_FinSeq_dom hH
  obtain ⟨hdt, ht1⟩ := mem_FinSeq_dom ht
  obtain ⟨hdσ, hσ1⟩ := mem_FinSeq_dom hσ
  -- the order of the values is the order of the ordinals that are represented
  have h1 : Cn Dg fun x => ∀ i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → i ∈ dom t → j ∈ dom t → (app (app F i) x ⊆ app (app F j) x ↔ app t i ⊆ app t j) := by
    refine Cn.all h isDegree_Dg (P := fun i x => ∀ j, j ∈ (omega : V) → i ∈ dom t → j ∈ dom t → (app (app F i) x ⊆ app (app F j) x ↔ app t i ⊆ app t j)) fun i _ =>
      Cn.all h isDegree_Dg fun j _ => ?_
    by_cases hij : i ∈ dom t ∧ j ∈ dom t
    · obtain ⟨hi, hj⟩ := hij
      have hFi := hF1.app_mem (hFt.1 ▸ hi)
      have hFj := hF1.app_mem (hFt.1 ▸ hj)
      have h2 := hc.app_subset_iff h hκ hFi hFj
      rw [← hFt.2 i hi, ← hFt.2 j hj] at h2
      by_cases h3 : app t i ⊆ app t j
      · exact (h2.1 h3).mono fun x _ h4 _ _ => iff_of_true h4 h3
      · refine ((Cn.not_iff h isDegree_Dg fun x y hx hy hxy hyx h4 => ?_).2 (mt h2.2 h3)).mono fun x _ h4 _ _ => iff_of_false h4 h3
        rwa [← (mem_Fnd.1 hFi).2 x hx y hy hxy hyx, ← (mem_Fnd.1 hFj).2 x hx y hy hxy hyx]
    · exact .of_forall fun x _ hi hj => (hij ⟨hi, hj⟩).elim
  obtain ⟨q₁, hq₁, hqq₁, h2⟩ := hB.exists_of_cn hq h1
  have h3 : ∀ x, x ∈ q₁ → opair s (evS H x) ∈ T := fun x hx => by
    have hxR := hB.sub q₁ hq₁ x hx
    have hz := zsq_mem hT hxR (hfq x (hqq₁ x hx))
    obtain ⟨-, h4, h5⟩ := opair_mem_nbT.1 (kerT_subset _ (hG x (hqq₁ x hx)))
    rw [dom_evS, dom_evS, hHσ.1, hFt.1] at h4
    rw [dom_evS, hHσ.1] at h5
    rw [← hs x (hqq₁ x hx), rst_tp4_congr hdσ ha hxR hxR (ucd_mem t) (ucd_mem (evS F x)) hz hz (fun _ _ => rfl) (app_ucd_congr hdσ fun i j hi hj => ?_) fun _ _ => rfl]
    · exact h5
    · rw [app_evS (hFt.1.symm ▸ h4 i hi), app_evS (hFt.1.symm ▸ h4 j hj)]
      exact (h2 x hx i (mem_omega_subset hdσ i hi) j (mem_omega_subset hdσ j hj) (h4 i hi) (h4 j hj)).symm
  have h4 : Cn Dg fun x => opair s (evS H x) ∈ T := hB.cn_of h hq₁ h3 fun x y hx hy hxy hyx h5 => by
    have h6 : evS H y = evS H x := (isFunc_evS hH1 hy).ext (isFunc_evS hH1 hx) fun i hi => by
      rw [app_evS hi, app_evS hi, (mem_Fnd.1 (hH1.app_mem hi)).2 x hx y hy hxy hyx]
    rwa [h6]
  obtain ⟨x₀, hx₀⟩ := hB.ne q hq
  have h5 := mem_Rl.1 (tp4_mem ha (hB.sub q hq x₀ hx₀) (ucd_mem t) (zsq_mem hT (hB.sub q hq x₀ hx₀) (hfq x₀ hx₀)))
  have h6 : IsFunc s (dom σ) omega := hs x₀ hx₀ ▸ h5.rst (mem_omega_subset hdσ)
  exact opair_mem_ulT.2 ⟨⟨mem_FinSeq.2 ⟨_, hdσ, h6⟩, hσ⟩, h6.dom_eq, c, H, hc, hH, hHσ, h4⟩

end Step

end SetModel
