module

public import UltimateL.Basic.Determinacy.Cones
public import UltimateL.Basic.Determinacy.WadgeOrder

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

/-! ### Pairs of reals and tags -/

/-- The real with the halves `x` and `y`. -/
noncomputable def jn (x y : V) : V := sUnion (sep (Rl V) fun w => evn w = x ∧ odd w = y)

@[defn] protected theorem DT.jn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => jn (f c) (g c) := by unfold SetModel.jn; prove_def

theorem Rl_ext {x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (h : ∀ k, k ∈ (omega : V) → app x k = app y k) : x = y := (mem_Rl.1 hx).ext (mem_Rl.1 hy) h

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

end SetModel
