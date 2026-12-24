module

public import UltimateL.Basic.Determinacy.Cones
public import UltimateL.Basic.Determinacy.WadgeOrder
public import UltimateL.Basic.SetTheory.UniformTerms

/-!
# Reals as codes

Codes of pairs of numbers, of finite sequences, of continuous functions and of pairs of reals, in a model of ZF.

* `pr m n`: the number `2^m (2n + 1)`. Every number other than `0` has exactly one such form (`pr_inj`, `exists_pr`).
* `encn x n`: a code of the first `n` digits of the real `x` (`encn_inj`).
* `cf c x`: the value at `x` of the function with the code `c`. A value `v + 1` of `c` at `pr k ⌜x ↾ n⌝` says that the digit `k` is `v`, and the value `0` says that the first `n` digits
  of the argument do not decide it. Every continuous function has a code (`exists_code_cts`).
* `jn x y`: the real with the halves `x` and `y` (`evn_jn`, `odd_jn`, `jn_evn_odd`).
* `cstR n`: the real with all digits `n`; `mk t d`: the real `d` with the tag `t`; `tg e`: the tag of `e` (`tg_mk`, `odd_mk`).
* `isCts_of_digits`: a function is continuous if each digit of a value depends on finitely many digits of the argument.
* `row n x`: the row `n` of the real `x`. Every sequence of reals is the sequence of the rows of a real (`exists_row`).

One formula defines each of these operations in all models of ZF, and an end embedding of one model of ZF in another one preserves them (`EndEmb.map_cf`, `EndEmb.map_jn`, `EndEmb.map_mk`,
`EndEmb.map_tg`, `EndEmb.map_row`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Pairs of numbers -/

theorem dbl_ne_empty {k : V} (hk : k ∈ (omega : V)) (h : k ≠ ∅) : dbl k ≠ ∅ := fun h' =>
  h (dbl_inj hk empty_mem_omega (h'.trans dbl_empty.symm))

theorem subset_dbl {k : V} (hk : k ∈ (omega : V)) : k ⊆ dbl k := by
  refine omega_induction (P := fun k => k ⊆ dbl k) (by prove_def) (fun z hz => (notMem_empty z hz).elim) (fun k hk ih => ?_) hk
  rw [dbl_succ hk]
  intro z hz
  have h1 : succ k ⊆ succ (dbl k) := (((isOrd_of_mem_omega hk).succ).subset_iff (isOrd_of_mem_omega (dbl_mem hk)).succ).2 (by
    rcases ((isOrd_of_mem_omega hk).subset_iff (isOrd_of_mem_omega (dbl_mem hk))).1 ih with h | h
    · exact .inl (((isOrd_of_mem_omega (succ_mem_omega hk)).mem_succ_iff (isOrd_of_mem_omega (dbl_mem hk))).2 fun w hw => by
        rcases mem_succ.1 hw with hw | rfl
        · exact ih w hw
        · exact h)
    · exact .inr (congrArg succ h))
  exact mem_succ.2 (.inl (h1 z hz))

/-- The number `2^m (2n + 1)`, a code of the pair of `m` and `n`. -/
noncomputable def pr (m n : V) : V := natRec (succ (dbl n)) (fun _ r => dbl r) m

@[defn] protected theorem DT.pr {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => pr (f c) (g c) := by unfold SetModel.pr; prove_def

theorem pr_empty (n : V) : pr ∅ n = succ (dbl n) := natRec_empty (by prove_def)

theorem pr_succ {m : V} (n : V) (hm : m ∈ (omega : V)) : pr (succ m) n = dbl (pr m n) := natRec_succ (H := fun _ r => dbl r) (by prove_def) hm

theorem pr_mem {m n : V} (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) : pr m n ∈ (omega : V) :=
  omega_induction (P := fun m => pr m n ∈ (omega : V)) (by prove_def) (by rw [pr_empty]; exact succ_mem_omega (dbl_mem hn))
    (fun m hm ih => by rw [pr_succ n hm]; exact dbl_mem ih) hm

theorem pr_ne {m n : V} (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) : pr m n ≠ ∅ :=
  omega_induction (P := fun m => pr m n ≠ ∅) (by prove_def) (by rw [pr_empty]; exact succ_ne_empty _)
    (fun m hm ih => by rw [pr_succ n hm]; exact dbl_ne_empty (pr_mem hm hn) ih) hm

theorem pr_inj {m n m' n' : V} (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) (hm' : m' ∈ (omega : V)) (hn' : n' ∈ (omega : V)) (h : pr m n = pr m' n') :
    m = m' ∧ n = n' := by
  refine omega_induction (P := fun m => ∀ m', m' ∈ (omega : V) → pr m n = pr m' n' → m = m' ∧ n = n') (by prove_def) (fun m' hm' h => ?_) (fun m hm ih m' hm' h => ?_) hm m' hm' h
  · rcases omega_cases hm' with rfl | ⟨j, hj, rfl⟩
    · rw [pr_empty, pr_empty] at h
      exact ⟨rfl, dbl_inj hn hn' (succ_inj h)⟩
    · rw [pr_empty, pr_succ _ hj] at h
      exact (dbl_ne (pr_mem hj hn') hn h.symm).elim
  · rcases omega_cases hm' with rfl | ⟨j, hj, rfl⟩
    · rw [pr_empty, pr_succ _ hm] at h
      exact (dbl_ne (pr_mem hm hn) hn' h).elim
    · rw [pr_succ _ hm, pr_succ _ hj] at h
      obtain ⟨rfl, h1⟩ := ih j hj (dbl_inj (pr_mem hm hn) (pr_mem hj hn') h)
      exact ⟨rfl, h1⟩

theorem mem_pr {m n : V} (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) : m ∈ pr m n ∧ n ∈ pr m n := by
  refine omega_induction (P := fun m => m ∈ pr m n ∧ n ∈ pr m n) (by prove_def) ?_ (fun m hm ih => ?_) hm
  · have h1 : n ∈ succ (dbl n) := ((isOrd_of_mem_omega hn).mem_succ_iff (isOrd_of_mem_omega (dbl_mem hn))).2 (subset_dbl hn)
    rw [pr_empty]
    exact ⟨((isOrd_empty).mem_succ_iff (isOrd_of_mem_omega (dbl_mem hn))).2 fun z hz => (notMem_empty z hz).elim, h1⟩
  · have hp := pr_mem hm hn
    have hd := isOrd_of_mem_omega (dbl_mem hp)
    rw [pr_succ n hm]
    refine ⟨(isOrd_of_mem_omega (succ_mem_omega hm)).mem_of_subset_of_mem hd (β := succ (dbl m)) (fun z hz => ?_) (dbl_lt hp m ih.1), subset_dbl hp n ih.2⟩
    rcases mem_succ.1 hz with h | rfl
    · exact mem_succ.2 (.inl (subset_dbl hm z h))
    · exact ((isOrd_of_mem_omega hm).mem_succ_iff (isOrd_of_mem_omega (dbl_mem hm))).2 (subset_dbl hm)

theorem exists_pr {k : V} (hk : k ∈ (omega : V)) (h : k ≠ ∅) : ∃ m n, m ∈ (omega : V) ∧ n ∈ (omega : V) ∧ k = pr m n := by
  refine IsOrd.induction (P := fun k => k ∈ (omega : V) → k ≠ ∅ → ∃ m n, m ∈ (omega : V) ∧ n ∈ (omega : V) ∧ k = pr m n) (fun k _ ih hk h => ?_) (isOrd_of_mem_omega hk) (by prove_def) hk h
  obtain ⟨j, hj, rfl | rfl⟩ := dbl_cases hk
  · have h0 : j ≠ ∅ := fun h' => h (by rw [h', dbl_empty])
    obtain ⟨i, hi, rfl⟩ := (omega_cases hj).resolve_left h0
    have h1 : succ i ∈ dbl (succ i) := by
      rw [dbl_succ hi]
      refine mem_succ.2 ?_
      rcases ((isOrd_of_mem_omega hi).subset_iff (isOrd_of_mem_omega (dbl_mem hi))).1 (subset_dbl hi) with h2 | h2
      · exact .inl (((isOrd_of_mem_omega hj).mem_succ_iff (isOrd_of_mem_omega (dbl_mem hi))).2 fun z hz => by
          rcases mem_succ.1 hz with h3 | rfl
          · exact subset_dbl hi z h3
          · exact h2)
      · exact .inr (congrArg succ h2)
    obtain ⟨m, n, hm, hn, h2⟩ := ih _ h1 hj h0
    exact ⟨succ m, n, succ_mem_omega hm, hn, by rw [pr_succ n hm, ← h2]⟩
  · exact ⟨∅, j, empty_mem_omega, hj, (pr_empty j).symm⟩

/-! ### Codes of finite sequences -/

/-- A code of the first `n` values of `x`. -/
noncomputable def encn (x n : V) : V := natRec ∅ (fun i r => pr r (app x i)) n

@[defn] protected theorem DT.encn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => encn (f c) (g c) := by unfold SetModel.encn; prove_def

theorem encn_empty (x : V) : encn x ∅ = ∅ := natRec_empty (by prove_def)

theorem encn_succ (x : V) {n : V} (hn : n ∈ (omega : V)) : encn x (succ n) = pr (encn x n) (app x n) :=
  natRec_succ (H := fun i r => pr r (app x i)) (by prove_def) hn

theorem encn_mem {x n : V} (hx : x ∈ Rl V) (hn : n ∈ (omega : V)) : encn x n ∈ (omega : V) :=
  omega_induction (P := fun n => encn x n ∈ (omega : V)) (by prove_def) (by rw [encn_empty]; exact empty_mem_omega)
    (fun n hn ih => by rw [encn_succ x hn]; exact pr_mem ih ((mem_Rl.1 hx).app_mem hn)) hn

theorem encn_congr {x y n : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hn : n ∈ (omega : V)) (h : rst x n = rst y n) : encn x n = encn y n := by
  have key : ∀ k, k ∈ (omega : V) → k ⊆ n → encn x k = encn y k := fun k hk => by
    refine omega_induction (P := fun k => k ⊆ n → encn x k = encn y k) (by prove_def) (fun _ => by rw [encn_empty, encn_empty]) (fun k hk ih hkn => ?_) hk
    have hkn' : k ∈ n := hkn k (mem_succ.2 (.inr rfl))
    rw [encn_succ x hk, encn_succ y hk, ih fun z hz => hkn z (mem_succ.2 (.inl hz)), ← (mem_Rl.1 hx).app_rst (mem_omega_subset hn) hkn', h,
      (mem_Rl.1 hy).app_rst (mem_omega_subset hn) hkn']
  exact key n hn (Subset.refl n)

theorem encn_inj {x y n m : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hn : n ∈ (omega : V)) (hm : m ∈ (omega : V)) (h : encn x n = encn y m) :
    n = m ∧ rst x n = rst y n := by
  refine omega_induction (P := fun n => ∀ m, m ∈ (omega : V) → encn x n = encn y m → n = m ∧ rst x n = rst y n) (by prove_def) (fun m hm h => ?_) (fun n hn ih m hm h => ?_) hn m hm h
  · rcases omega_cases hm with rfl | ⟨j, hj, rfl⟩
    · exact ⟨rfl, by rw [rst_empty, rst_empty]⟩
    · rw [encn_empty, encn_succ y hj] at h
      exact (pr_ne (encn_mem hy hj) ((mem_Rl.1 hy).app_mem hj) h.symm).elim
  · rcases omega_cases hm with rfl | ⟨j, hj, rfl⟩
    · rw [encn_empty, encn_succ x hn] at h
      exact (pr_ne (encn_mem hx hn) ((mem_Rl.1 hx).app_mem hn) h).elim
    · rw [encn_succ x hn, encn_succ y hj] at h
      obtain ⟨h1, h2⟩ := pr_inj (encn_mem hx hn) ((mem_Rl.1 hx).app_mem hn) (encn_mem hy hj) ((mem_Rl.1 hy).app_mem hj) h
      obtain ⟨rfl, h3⟩ := ih j hj h1
      exact ⟨rfl, by rw [← (mem_Rl.1 hx).snoc_rst hn, ← (mem_Rl.1 hy).snoc_rst hn, h3, h2]⟩

/-! ### Codes of functions -/

theorem Rl_ext {x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (h : ∀ k, k ∈ (omega : V) → app x k = app y k) : x = y := (mem_Rl.1 hx).ext (mem_Rl.1 hy) h

/-- The least number of digits of `x` that decides the digit `k` of the value at `x` of the function with the code `c`. -/
noncomputable def dcd (c x k : V) : V := lst fun n => n ∈ (omega : V) ∧ app c (pr k (encn x n)) ≠ ∅

@[defn] protected theorem DT.dcd {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => dcd (f c) (g c) (h c) := by
  unfold SetModel.dcd; prove_def

theorem dcd_mem (c x k : V) : dcd c x k ∈ (omega : V) := by
  rcases lst_eq_iff.1 (rfl : dcd c x k = lst fun n => n ∈ (omega : V) ∧ app c (pr k (encn x n)) ≠ ∅) with h | ⟨-, h⟩
  · exact h.2.1.1
  · rw [h]; exact empty_mem_omega

/-- The value at `x` of the function with the code `c`. -/
noncomputable def cf (c x : V) : V := lam omega fun k => sUnion (app c (pr k (encn x (dcd c x k))))

@[defn] protected theorem DT.cf {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => cf (f c) (g c) := by unfold SetModel.cf; prove_def

theorem app_cf {c x k : V} (hk : k ∈ (omega : V)) : app (cf c x) k = sUnion (app c (pr k (encn x (dcd c x k)))) := app_lam hk

theorem sUnion_mem_omega {k : V} (hk : k ∈ (omega : V)) : sUnion k ∈ (omega : V) := by
  rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
  · rw [show sUnion (∅ : V) = ∅ from SetModel.ext fun z => by simp]; exact hk
  · rwa [sUnion_succ (isOrd_of_mem_omega hj).1]

theorem cf_mem {c x : V} (hc : c ∈ Rl V) (hx : x ∈ Rl V) : cf c x ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by
  rw [app_lam hk]; exact sUnion_mem_omega ((mem_Rl.1 hc).app_mem (pr_mem hk (encn_mem hx (dcd_mem c x k)))))

/-- A digit of the value at `x` is read from the code at the first `n` digits of `x` as soon as these decide it, if all entries of the code on `x` agree. -/
theorem app_cf_eq {c x k n v : V} (hk : k ∈ (omega : V)) (hn : n ∈ (omega : V)) (hv : v ∈ (omega : V)) (h : app c (pr k (encn x n)) ≠ ∅)
    (h' : ∀ m, m ∈ (omega : V) → app c (pr k (encn x m)) ≠ ∅ → app c (pr k (encn x m)) = succ v) : app (cf c x) k = v := by
  have h1 := lst_spec (P := fun n => n ∈ (omega : V) ∧ app c (pr k (encn x n)) ≠ ∅) (isOrd_of_mem_omega hn) ⟨hn, h⟩
  rw [app_cf hk, h' _ (dcd_mem c x k) h1.2.1.2, sUnion_succ (isOrd_of_mem_omega hv).1]

/-- Every digit of a value of a continuous function depends on finitely many digits of the argument. -/
theorem IsCts.exists_digits {f x k : V} (hf : IsCts f) (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) :
    ∃ n, n ∈ (omega : V) ∧ ∀ y, y ∈ Rl V → rst y n = rst x n → app (app f y) k = app (app f x) k := by
  have hO : IsOpenR (sep (Rl V) fun y => app y k = app (app f x) k) := by
    refine ⟨fun y hy => ((mem_sep).1 hy).1, fun y hy => ⟨succ k, succ_mem_omega hk, fun z hz h => (mem_sep).2 ⟨hz, ?_⟩⟩⟩
    obtain ⟨hy, h1⟩ := (mem_sep).1 hy
    have h2 := mem_omega_subset (succ_mem_omega hk)
    rw [← h1, ← (mem_Rl.1 hz).app_rst h2 (mem_succ.2 (.inr rfl)), h, (mem_Rl.1 hy).app_rst h2 (mem_succ.2 (.inr rfl))]
  obtain ⟨n, hn, h⟩ := (hf.2 _ hO).2 x (mem_pre.2 ⟨hx, (mem_sep).2 ⟨hf.1.app_mem hx, rfl⟩⟩)
  exact ⟨n, hn, fun y hy hyx => ((mem_sep).1 (mem_pre.1 (h y hy hyx)).2).2⟩

/-- **Every continuous function has a code.** -/
theorem exists_code_cts {f : V} (hf : IsCts f) : ∃ c, c ∈ Rl V ∧ ∀ x, x ∈ Rl V → cf c x = app f x := by
  have hfm : ∀ {x k}, x ∈ Rl V → k ∈ (omega : V) → app (app f x) k ∈ (omega : V) := fun hx hk => (mem_Rl.1 (hf.1.app_mem hx)).app_mem hk
  let Q : V → V → Prop := fun j u => ∃ x, x ∈ Rl V ∧ ∃ n, n ∈ (omega : V) ∧ ∃ k, k ∈ (omega : V) ∧ j = pr k (encn x n) ∧ u = succ (app (app f x) k) ∧
    ∀ y, y ∈ Rl V → rst y n = rst x n → app (app f y) k = app (app f x) k
  have hQ : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => by prove_def
  have hQu : ∀ j u v, Q j u → Q j v → u = v := by
    rintro j u v ⟨x, hx, n, hn, k, hk, rfl, rfl, h⟩ ⟨x', hx', n', hn', k', hk', h1, rfl, h'⟩
    obtain ⟨rfl, h2⟩ := pr_inj hk (encn_mem hx hn) hk' (encn_mem hx' hn') h1
    obtain ⟨rfl, h3⟩ := encn_inj hx hx' hn hn' h2
    rw [h x' hx' h3.symm]
  obtain ⟨c, hc, h1⟩ := exists_fn_of_unique (R := fun j u => Q j u ∨ (∀ v, ¬ Q j v) ∧ u = ∅) (omega : V) (fun j _ => by
      by_cases h : ∃ v, Q j v
      · exact ⟨_, .inl h.choose_spec⟩
      · exact ⟨∅, .inr ⟨fun v hv => h ⟨v, hv⟩, rfl⟩⟩) (fun j _ u v hu hv => by
      rcases hu with hu | ⟨hu, rfl⟩ <;> rcases hv with hv | ⟨hv, rfl⟩
      exacts [hQu j u v hu hv, (hv u hu).elim, (hu v hv).elim, rfl]) (by prove_def)
  have hcR : c ∈ Rl V := mem_Rl.2 (hc.isFunc fun j hj => by
    rcases h1 j hj with ⟨x, hx, n, hn, k, hk, -, h2, -⟩ | ⟨-, h2⟩
    · rw [h2]; exact succ_mem_omega (hfm hx hk)
    · rw [h2]; exact empty_mem_omega)
  refine ⟨c, hcR, fun x hx => Rl_ext (cf_mem hcR hx) (hf.1.app_mem hx) fun k hk => ?_⟩
  obtain ⟨n, hn, h2⟩ := hf.exists_digits hx hk
  refine app_cf_eq hk hn (hfm hx hk) (fun h3 => ?_) fun m hm h3 => ?_
  · rcases h1 _ (pr_mem hk (encn_mem hx hn)) with ⟨_, _, _, _, _, _, -, h4, -⟩ | ⟨h4, -⟩
    · rw [h3] at h4; exact succ_ne_empty _ h4.symm
    · exact h4 _ ⟨x, hx, n, hn, k, hk, rfl, rfl, h2⟩
  · rcases h1 _ (pr_mem hk (encn_mem hx hm)) with ⟨x', hx', n', hn', k', hk', h4, h5, h6⟩ | ⟨-, h4⟩
    · obtain ⟨rfl, h7⟩ := pr_inj hk (encn_mem hx hm) hk' (encn_mem hx' hn') h4
      obtain ⟨rfl, h8⟩ := encn_inj hx hx' hm hn' h7
      rw [h5, h6 x hx h8]
    · exact (h3 h4).elim

theorem lam_cf_eq {f c : V} (hf : IsCts f) (h : ∀ x, x ∈ Rl V → cf c x = app f x) : lam (Rl V) (cf c) = f :=
  (isFn_lam _).ext hf.1.isFn fun x hx => by rw [app_lam hx, h x hx]

/-! ### Pairs of reals and tags -/

/-- The real with the halves `x` and `y`. -/
noncomputable def jn (x y : V) : V := sUnion (sep (Rl V) fun w => evn w = x ∧ odd w = y)

@[defn] protected theorem DT.jn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => jn (f c) (g c) := by unfold SetModel.jn; prove_def

/-- A real is determined by its halves. -/
theorem eq_of_halves {w w' : V} (hw : w ∈ Rl V) (hw' : w' ∈ Rl V) (h : evn w = evn w') (h' : odd w = odd w') : w = w' := by
  refine Rl_ext hw hw' fun k hk => ?_
  obtain ⟨j, hj, rfl | rfl⟩ := dbl_cases hk
  · rw [← app_evn hj, h, app_evn hj]
  · rw [← app_odd hj, h', app_odd hj]

theorem jn_evn_odd {w : V} (hw : w ∈ Rl V) : jn (evn w) (odd w) = w := ext fun z => by
  rw [jn, mem_sUnion]
  constructor
  · rintro ⟨w', hw', hz⟩
    obtain ⟨h1, h2, h3⟩ := (mem_sep).1 hw'
    rwa [← eq_of_halves h1 hw h2 h3]
  · exact fun hz => ⟨w, (mem_sep).2 ⟨hw, rfl, rfl⟩, hz⟩

section

variable {x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V)
include hx hy

theorem jn_mem : jn x y ∈ Rl V := by
  obtain ⟨w, hw, rfl, rfl⟩ := exists_join hx hy
  rwa [jn_evn_odd hw]

theorem evn_jn : evn (jn x y) = x := by
  obtain ⟨w, hw, rfl, rfl⟩ := exists_join hx hy
  rw [jn_evn_odd hw]

theorem odd_jn : odd (jn x y) = y := by
  obtain ⟨w, hw, rfl, rfl⟩ := exists_join hx hy
  rw [jn_evn_odd hw]

theorem app_jn_dbl {k : V} (hk : k ∈ (omega : V)) : app (jn x y) (dbl k) = app x k := by rw [← app_evn hk, evn_jn hx hy]

theorem app_jn_succ_dbl {k : V} (hk : k ∈ (omega : V)) : app (jn x y) (succ (dbl k)) = app y k := by rw [← app_odd hk, odd_jn hx hy]

theorem jn_inj {x' y' : V} (hx' : x' ∈ Rl V) (hy' : y' ∈ Rl V) (h : jn x y = jn x' y') : x = x' ∧ y = y' :=
  ⟨by rw [← evn_jn hx hy, h, evn_jn hx' hy'], by rw [← odd_jn hx hy, h, odd_jn hx' hy']⟩

end

/-- The real with all digits `n`. -/
noncomputable def cstR (n : V) : V := lam omega fun _ => n

@[defn] protected theorem DT.cstR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cstR (f c) := by unfold SetModel.cstR; prove_def

theorem app_cstR {n k : V} (hk : k ∈ (omega : V)) : app (cstR n) k = n := app_lam (F := fun _ => n) hk

theorem cstR_mem {n : V} (hn : n ∈ (omega : V)) : cstR n ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hn)

/-- The real `d` with the tag `t`. -/
noncomputable def mk (t d : V) : V := jn (cstR t) d

@[defn] protected theorem DT.mk {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => mk (f c) (g c) := by unfold SetModel.mk; prove_def

/-- The tag of the real `e`: its first digit. -/
noncomputable def tg (e : V) : V := app e ∅

@[defn] protected theorem DT.tg {f : (Fin n → V) → V} (hf : DT f) : DT fun c => tg (f c) := by unfold SetModel.tg; prove_def

theorem tg_mem {e : V} (he : e ∈ Rl V) : tg e ∈ (omega : V) := (mem_Rl.1 he).app_mem empty_mem_omega

section

variable {t d : V} (ht : t ∈ (omega : V)) (hd : d ∈ Rl V)
include ht hd

theorem mk_mem : mk t d ∈ Rl V := jn_mem (cstR_mem ht) hd
theorem odd_mk : odd (mk t d) = d := odd_jn (cstR_mem ht) hd
theorem evn_mk : evn (mk t d) = cstR t := evn_jn (cstR_mem ht) hd

theorem tg_mk : tg (mk t d) = t := by
  have h := app_jn_dbl (cstR_mem ht) hd empty_mem_omega
  rwa [dbl_empty, app_cstR empty_mem_omega] at h

end

/-! ### Continuity -/

/-- **A function is continuous if every digit of a value depends on finitely many digits of the argument.** -/
theorem isCts_of_digits {F : V → V} (hF : ∀ x, x ∈ Rl V → F x ∈ Rl V)
    (h : ∀ x, x ∈ Rl V → ∀ k, k ∈ (omega : V) → ∃ n, n ∈ (omega : V) ∧ ∀ y, y ∈ Rl V → rst y n = rst x n → app (F y) k = app (F x) k)
    (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsCts (lam (Rl V) F) := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  refine ⟨(isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact hF x hx, fun O hO => ⟨fun x hx => (mem_pre.1 hx).1, fun x hx => ?_⟩⟩
  obtain ⟨hx, hxO⟩ := mem_pre.1 hx
  rw [app_lam hx] at hxO
  obtain ⟨m, hm, h1⟩ := hO.2 _ hxO
  obtain ⟨n, hn, h2⟩ := omega_induction (P := fun m => ∃ n, n ∈ (omega : V) ∧ ∀ y, y ∈ Rl V → rst y n = rst x n → rst (F y) m = rst (F x) m) (by prove_def)
    ⟨∅, empty_mem_omega, fun _ _ _ => by rw [rst_empty, rst_empty]⟩ (fun m hm ⟨n, hn, h2⟩ => by
      obtain ⟨k, hk, h3⟩ := h x hx m hm
      obtain ⟨N, hN, hnN, hkN⟩ := exists_omega_max hn hk
      have hkN' := (isOrd_of_mem_omega hN).1 k hkN
      refine ⟨N, hN, fun y hy hyx => ?_⟩
      rw [← (mem_Rl.1 (hF y hy)).snoc_rst hm, ← (mem_Rl.1 (hF x hx)).snoc_rst hm, h2 y hy (by rw [← rst_rst hnN, hyx, rst_rst hnN]),
        h3 y hy (by rw [← rst_rst hkN', hyx, rst_rst hkN'])] ) hm
  exact ⟨n, hn, fun y hy hyx => mem_pre.2 ⟨hy, by rw [app_lam hy]; exact h1 _ (hF y hy) (h2 y hy hyx)⟩⟩

/-- Digits of reals that agree below `succ k`. -/
theorem app_eq_of_rst {x y k : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hk : k ∈ (omega : V)) (h : rst y (succ k) = rst x (succ k)) : app y k = app x k := by
  have h1 := mem_omega_subset (succ_mem_omega hk)
  rw [← (mem_Rl.1 hy).app_rst h1 (mem_succ.2 (.inr rfl)), h, (mem_Rl.1 hx).app_rst h1 (mem_succ.2 (.inr rfl))]

theorem isCts_id : IsCts (lam (Rl V) fun x => x) :=
  isCts_of_digits (fun _ hx => hx) fun _ hx k hk => ⟨succ k, succ_mem_omega hk, fun _ hy h => app_eq_of_rst hx hy hk h⟩

theorem isCts_const {a : V} (ha : a ∈ Rl V) : IsCts (lam (Rl V) fun _ => a) :=
  isCts_of_digits (fun _ _ => ha) fun _ _ _ _ => ⟨∅, empty_mem_omega, fun _ _ _ => rfl⟩

theorem isCts_evn : IsCts (lam (Rl V) fun x => evn x) := isHalf_dbl.isCts

theorem isCts_odd : IsCts (lam (Rl V) fun x => odd x) := isHalf_succ_dbl.isCts

theorem IsCts.comp {f g : V} (hf : IsCts f) (hg : IsCts g) : IsCts (lam (Rl V) fun x => app f (app g x)) := by
  refine ⟨(isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact hf.1.app_mem (hg.1.app_mem hx), fun O hO => ?_⟩
  rw [show SetModel.pre (Rl V) (lam (Rl V) fun x => app f (app g x)) O = SetModel.pre (Rl V) g (SetModel.pre (Rl V) f O) from SetModel.ext fun x => ?_]
  · exact hg.2 _ (hf.2 O hO)
  · rw [mem_pre, mem_pre, mem_pre]
    refine and_congr_right fun hx => ?_
    rw [app_lam hx, and_iff_right (hg.1.app_mem hx)]

theorem IsCts.jn {f g : V} (hf : IsCts f) (hg : IsCts g) : IsCts (lam (Rl V) fun x => jn (app f x) (app g x)) := by
  refine isCts_of_digits (fun x hx => jn_mem (hf.1.app_mem hx) (hg.1.app_mem hx)) fun x hx k hk => ?_
  obtain ⟨j, hj, rfl | rfl⟩ := dbl_cases hk
  · obtain ⟨n, hn, h⟩ := hf.exists_digits hx hj
    exact ⟨n, hn, fun y hy hyx => by
      rw [app_jn_dbl (hf.1.app_mem hy) (hg.1.app_mem hy) hj, app_jn_dbl (hf.1.app_mem hx) (hg.1.app_mem hx) hj, h y hy hyx]⟩
  · obtain ⟨n, hn, h⟩ := hg.exists_digits hx hj
    exact ⟨n, hn, fun y hy hyx => by
      rw [app_jn_succ_dbl (hf.1.app_mem hy) (hg.1.app_mem hy) hj, app_jn_succ_dbl (hf.1.app_mem hx) (hg.1.app_mem hx) hj, h y hy hyx]⟩

/-- The function `x ↦ jn x y`. -/
theorem isCts_jn_left {y : V} (hy : y ∈ Rl V) : IsCts (lam (Rl V) fun x => jn x y) := by
  have h := isCts_id.jn (isCts_const hy)
  rwa [lam_congr (F' := fun x => SetModel.jn x y) fun x hx => by rw [app_lam hx, app_lam hx] ] at h

/-- The function `x ↦ jn y x`. -/
theorem isCts_jn_right {y : V} (hy : y ∈ Rl V) : IsCts (lam (Rl V) fun x => jn y x) := by
  have h := (isCts_const hy).jn isCts_id
  rwa [lam_congr (F' := fun x => SetModel.jn y x) fun x hx => by rw [app_lam hx, app_lam hx] ] at h

theorem isCts_mk {t : V} (ht : t ∈ (omega : V)) : IsCts (lam (Rl V) fun x => mk t x) := isCts_jn_right (cstR_mem ht)

/-! ### The rows of a real -/

/-- The real that remains after the odd half of `x` is taken `n` times. -/
noncomputable def od (x n : V) : V := natRec x (fun _ r => odd r) n

@[defn] protected theorem DT.od {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => od (f c) (g c) := by unfold SetModel.od; prove_def

/-- The row `n` of the real `x`. -/
noncomputable def row (n x : V) : V := evn (od x n)

@[defn] protected theorem DT.row {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => row (f c) (g c) := by unfold SetModel.row; prove_def

theorem od_empty (x : V) : od x ∅ = x := natRec_empty (by prove_def)

theorem od_succ (x : V) {n : V} (hn : n ∈ (omega : V)) : od x (succ n) = odd (od x n) := natRec_succ (H := fun _ r => odd r) (by prove_def) hn

theorem od_odd (x : V) {n : V} (hn : n ∈ (omega : V)) : od (odd x) n = od x (succ n) := by
  refine omega_induction (P := fun n => od (odd x) n = od x (succ n)) (by prove_def) (by rw [od_empty, od_succ x empty_mem_omega, od_empty]) (fun n hn ih => ?_) hn
  rw [od_succ _ hn, ih, ← od_succ x (succ_mem_omega hn)]

theorem od_mem {x n : V} (hx : x ∈ Rl V) (hn : n ∈ (omega : V)) : od x n ∈ Rl V :=
  omega_induction (P := fun n => od x n ∈ Rl V) (by prove_def) (by rwa [od_empty]) (fun n hn ih => by rw [od_succ x hn]; exact odd_mem ih) hn

theorem row_mem {x n : V} (hx : x ∈ Rl V) (hn : n ∈ (omega : V)) : row n x ∈ Rl V := evn_mem (od_mem hx hn)

theorem row_empty (x : V) : row ∅ x = evn x := by rw [row, od_empty]

theorem row_succ (x : V) {n : V} (hn : n ∈ (omega : V)) : row (succ n) x = row n (odd x) := by rw [row, row, od_odd x hn]

theorem row_empty_jn {x z : V} (hz : z ∈ Rl V) (hx : x ∈ Rl V) : row ∅ (jn z x) = z := by rw [row_empty, evn_jn hz hx]

theorem row_succ_jn {x z n : V} (hz : z ∈ Rl V) (hx : x ∈ Rl V) (hn : n ∈ (omega : V)) : row (succ n) (jn z x) = row n x := by
  rw [row_succ _ hn, odd_jn hz hx]

/-- The digits of the row `n` of `x` are the digits of `x` at the numbers `pr n k - 1`. -/
theorem app_row {n k : V} (hn : n ∈ (omega : V)) (hk : k ∈ (omega : V)) {x j : V} (hj : j ∈ (omega : V)) (h : succ j = pr n k) : app (row n x) k = app x j := by
  refine omega_induction (P := fun n => ∀ x j, j ∈ (omega : V) → succ j = pr n k → app (row n x) k = app x j) (by prove_def) (fun x j _ h => ?_)
    (fun n hn ih x j hj h => ?_) hn x j hj h
  · rw [pr_empty] at h
    rw [row_empty, app_evn hk, succ_inj h]
  · rw [pr_succ k hn] at h
    obtain ⟨i, hi, h1⟩ := (omega_cases (pr_mem hn hk)).resolve_left (pr_ne hn hk)
    rw [h1, dbl_succ hi] at h
    rw [row_succ x hn, ih _ i hi h1.symm, app_odd hi, succ_inj h]

/-- **Every sequence of reals is the sequence of the rows of a real.** -/
theorem exists_row {f : V} (hf : IsFunc f omega (Rl V)) : ∃ r, r ∈ Rl V ∧ ∀ n, n ∈ (omega : V) → row n r = app f n := by
  obtain ⟨r, hr, h⟩ := exists_fn_of_unique (R := fun j y => ∃ n, n ∈ (omega : V) ∧ ∃ k, k ∈ (omega : V) ∧ succ j = pr n k ∧ y = app (app f n) k) (omega : V)
    (fun j hj => by
      obtain ⟨n, k, hn, hk, h⟩ := exists_pr (succ_mem_omega hj) (succ_ne_empty j)
      exact ⟨_, n, hn, k, hk, h, rfl⟩)
    (fun j _ y y' => by
      rintro ⟨n, hn, k, hk, h, rfl⟩ ⟨n', hn', k', hk', h', rfl⟩
      obtain ⟨rfl, rfl⟩ := pr_inj hn hk hn' hk' (h.symm.trans h')
      rfl) (by prove_def)
  have hrR : r ∈ Rl V := mem_Rl.2 (hr.isFunc fun j hj => by
    obtain ⟨n, hn, k, hk, -, h1⟩ := h j hj
    rw [h1]; exact (mem_Rl.1 (hf.app_mem hn)).app_mem hk)
  refine ⟨r, hrR, fun n hn => Rl_ext (row_mem hrR hn) (hf.app_mem hn) fun k hk => ?_⟩
  obtain ⟨j, hj, h1⟩ := (omega_cases (pr_mem hn hk)).resolve_left (pr_ne hn hk)
  obtain ⟨n', hn', k', hk', h2, h3⟩ := h j hj
  obtain ⟨rfl, rfl⟩ := pr_inj hn hk hn' hk' (h1.trans h2)
  rw [app_row hn hk hj h1.symm, h3]

theorem isCts_row {n : V} (hn : n ∈ (omega : V)) : IsCts (lam (Rl V) fun x => row n x) := by
  refine isCts_of_digits (fun x hx => row_mem hx hn) fun x hx k hk => ?_
  obtain ⟨j, hj, h⟩ := (omega_cases (pr_mem hn hk)).resolve_left (pr_ne hn hk)
  exact ⟨succ j, succ_mem_omega hj, fun y hy hyx => by rw [app_row hn hk hj h.symm, app_row hn hk hj h.symm, app_eq_of_rst hx hy hj hyx]⟩

/-! ### Uniform definitions -/

section Uniform

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.pr (hf : UT f) (hg : UT g) : UT fun A c => pr (f A c) (g A c) := by unfold SetModel.pr; prove_up

@[defnu] protected theorem UT.encn (hf : UT f) (hg : UT g) : UT fun A c => encn (f A c) (g A c) := by unfold SetModel.encn; prove_up

@[defnu] protected theorem UT.dcd (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => dcd (f A c) (g A c) (h A c) := by unfold SetModel.dcd; prove_up

@[defnu] protected theorem UT.cf (hf : UT f) (hg : UT g) : UT fun A c => cf (f A c) (g A c) := by unfold SetModel.cf; prove_up

@[defnu] protected theorem UT.jn (hf : UT f) (hg : UT g) : UT fun A c => jn (f A c) (g A c) := by unfold SetModel.jn; prove_up

@[defnu] protected theorem UT.cstR (hf : UT f) : UT fun A c => cstR (f A c) := by unfold SetModel.cstR; prove_up

@[defnu] protected theorem UT.mk (hf : UT f) (hg : UT g) : UT fun A c => mk (f A c) (g A c) := by unfold SetModel.mk; prove_up

@[defnu] protected theorem UT.tg (hf : UT f) : UT fun A c => tg (f A c) := by unfold SetModel.tg; prove_up

@[defnu] protected theorem UT.od (hf : UT f) (hg : UT g) : UT fun A c => od (f A c) (g A c) := by unfold SetModel.od; prove_up

@[defnu] protected theorem UT.row (hf : UT f) (hg : UT g) : UT fun A c => row (f A c) (g A c) := by unfold SetModel.row; prove_up

end Uniform

/-! ### Absoluteness -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem mem_Rl_iff {x : W} : e x ∈ Rl U ↔ x ∈ Rl W := by rw [mem_Rl, mem_Rl, e.isReal_iff]

/-- Operations defined by recursion on the natural numbers from operations that correspond to each other. -/
theorem map_natRec {a : W} {H : W → W → W} {H' : U → U → U} (h : ∀ k r, e (H k r) = H' (e k) (e r)) (n : W)
    (hH : DT fun c : Fin 2 → W => H (c 0) (c 1) := by prove_def) (hH' : DT fun c : Fin 2 → U => H' (c 0) (c 1) := by prove_def) :
    e (natRec a H n) = natRec (e a) H' (e n) := by
  classical
  have h1 : ∀ {n : ℕ} {f g : (Fin n → W) → W}, DT f → DT g → DT fun c => H (f c) (g c) :=
    fun hf hg => hH.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  have h2 : ∀ {n : ℕ} {f g : (Fin n → U) → U}, DT f → DT g → DT fun c => H' (f c) (g c) :=
    fun hf hg => hH'.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  refine e.map_recV (fun x g _ => ?_) n
  by_cases hx : x = ∅
  · rw [ite_eq_left hx, ite_eq_left (by rw [hx, e.map_empty])]
  · rw [ite_eq_right hx, ite_eq_right fun h3 => hx (e.inj (h3.trans e.map_empty.symm)), h, e.map_app, e.map_sUnion]

/-- The least ordinal with a property that has no solution outside the range of the embedding. -/
theorem map_lst {P : W → Prop} {P' : U → Prop} (h : ∀ w, P' (e w) ↔ P w) (h' : ∀ u, P' u → ∃ w, u = e w) : e (lst P) = lst P' := by
  refine lst_eq_iff.2 ?_
  rcases lst_eq_iff.1 (rfl : lst P = lst P) with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact .inl ⟨e.isOrd_iff.2 h1, (h _).2 h2, e.forall_mem.2 fun w hw => mt (h w).1 (h3 w hw)⟩
  · refine .inr ⟨fun β ⟨h3, h4, h5⟩ => ?_, by rw [h2, e.map_empty]⟩
    obtain ⟨w, rfl⟩ := h' β h4
    exact h1 w ⟨e.isOrd_iff.1 h3, (h w).1 h4, fun γ hγ => mt (h γ).2 (h5 _ (e.mem_iff.2 hγ))⟩

@[simp] theorem map_dbl (k : W) : e (dbl k) = dbl (e k) := by
  rw [dbl, e.map_natRec (H' := fun _ r => succ (succ r)) fun k r => by simp, e.map_empty]; rfl

@[simp] theorem map_evn (w : W) : e (evn w) = evn (e w) := by
  rw [evn, e.map_lam (F' := fun k => app (e w) (dbl k)) fun k _ => by simp, e.map_omega]; rfl

@[simp] theorem map_odd (w : W) : e (odd w) = odd (e w) := by
  rw [odd, e.map_lam (F' := fun k => app (e w) (succ (dbl k))) fun k _ => by simp, e.map_omega]; rfl

@[simp] theorem map_pr (m k : W) : e (pr m k) = pr (e m) (e k) := by
  rw [pr, e.map_natRec (H' := fun _ r => dbl r) fun k r => by simp, e.map_succ, e.map_dbl]; rfl

@[simp] theorem map_encn (x k : W) : e (encn x k) = encn (e x) (e k) := by
  rw [encn, e.map_natRec (H' := fun i r => pr r (app (e x) i)) fun k r => by simp, e.map_empty]; rfl

@[simp] theorem map_dcd (c x k : W) : e (dcd c x k) = dcd (e c) (e x) (e k) := by
  refine e.map_lst (fun w => ?_) fun u hu => ?_
  · rw [e.mem_omega_iff, ← e.map_encn, ← e.map_pr, ← e.map_app, ← e.map_empty, Ne, e.eq_iff]
  · obtain ⟨w, -, h⟩ := e.exists_omega hu.1
    exact ⟨w, h⟩

/-- **The value of the function with the code `c` is absolute.** -/
@[simp] theorem map_cf (c x : W) : e (cf c x) = cf (e c) (e x) := by
  rw [cf, e.map_lam (F' := fun k => sUnion (app (e c) (pr k (encn (e x) (dcd (e c) (e x) k))))) fun k _ => by simp, e.map_omega]; rfl

theorem map_jn {x y : W} (hx : x ∈ Rl W) (hy : y ∈ Rl W) : e (jn x y) = jn (e x) (e y) := by
  rw [← jn_evn_odd (e.mem_Rl_iff.2 (jn_mem hx hy)), ← e.map_evn, ← e.map_odd, evn_jn hx hy, odd_jn hx hy]

@[simp] theorem map_cstR (k : W) : e (cstR k) = cstR (e k) := by
  rw [cstR, e.map_lam (F' := fun _ => e k) fun _ _ => rfl, e.map_omega]; rfl

theorem map_mk {t d : W} (ht : t ∈ (omega : W)) (hd : d ∈ Rl W) : e (SetModel.mk t d) = SetModel.mk (e t) (e d) := by
  rw [SetModel.mk, e.map_jn (cstR_mem ht) hd, e.map_cstR]; rfl

@[simp] theorem map_tg (x : W) : e (tg x) = tg (e x) := by rw [tg, e.map_app, e.map_empty]; rfl

@[simp] theorem map_od (x k : W) : e (od x k) = od (e x) (e k) := by
  rw [od, e.map_natRec (H' := fun _ r => odd r) fun k r => by simp]; rfl

@[simp] theorem map_row (k x : W) : e (row k x) = row (e k) (e x) := by rw [row, e.map_evn, e.map_od]; rfl

end EndEmb

end SetModel
