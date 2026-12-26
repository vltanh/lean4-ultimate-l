module

public import UltimateL.Basic.Suslin.PointedFunctions

/-!
# Pointed perfect trees

A finite sequence `s` of natural numbers has the code `cs s`. A real `p` is a perfect tree (`IsPerf p`) if it is the characteristic function of the set of the codes of the nodes of a nonempty tree
in which every node has two incompatible extensions; `br p` is the set of its branches.

* `IsSpl ℓ g a`: a splitting system. Its states are natural numbers, the function `g` gives two successors of each state, and the labels `ℓ q` of the two successors are incompatible finite sequences
  that extend the label of the state. `spB g a w` is the sequence of the states of the branch that is given by a real `w`.
* `LcAt S F x`: near `x`, the value of the function `F` on `S` depends on finitely many digits. This property passes through the recursion that defines the states of a splitting system.
* `perfB p w`: the branch of the perfect tree `p` that is given by the real `w`. The map is injective in `w`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Codes of finite sequences of numbers -/

section Codes

variable {x y s t k m j a b : V}

theorem encn_congr' (hn : m ∈ (omega : V)) (h : ∀ i, i ∈ m → app x i = app y i) : encn x m = encn y m := by
  refine omega_induction (P := fun k => k ⊆ m → encn x k = encn y k) (by prove_def) (fun _ => by rw [encn_empty, encn_empty]) (fun k hk ih hkm => ?_) hn (Subset.refl m)
  rw [encn_succ x hk, encn_succ y hk, ih fun z hz => hkm z (mem_succ.2 (.inl hz)), h k (hkm k (mem_succ.2 (.inr rfl)))]

/-- The code of the finite sequence `s` of numbers. -/
noncomputable def cs (s : V) : V := encn s (dom s)

@[defn] protected theorem DT.cs {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cs (f c) := by unfold SetModel.cs; prove_def

theorem pad_mem (hs : s ∈ FinSeq (omega : V)) : pad s ∈ Rl V ∧ rst (pad s) (dom s) = s := by
  obtain ⟨h1, h2⟩ := mem_nb.1 (pad_mem_nb hs)
  exact ⟨mem_Rl.2 h1, h2⟩

theorem rst_mem_FinSeq_Rl (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) : rst x k ∈ FinSeq (omega : V) ∧ dom (rst x k) = k :=
  ⟨(mem_Rl.1 hx).rst_mem_FinSeq hk, ((mem_Rl.1 hx).rst (mem_omega_subset hk)).dom_eq⟩

theorem cs_rst (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) : cs (rst x k) = encn x k := by
  rw [cs, (rst_mem_FinSeq_Rl hx hk).2]
  exact encn_congr' hk fun i hi => (mem_Rl.1 hx).app_rst (mem_omega_subset hk) hi

theorem cs_eq (hs : s ∈ FinSeq (omega : V)) : cs s = encn (pad s) (dom s) := by
  obtain ⟨h1, h2⟩ := pad_mem hs
  rw [← cs_rst h1 (mem_FinSeq_dom hs).1, h2]

theorem cs_mem (hs : s ∈ FinSeq (omega : V)) : cs s ∈ (omega : V) := by
  rw [cs_eq hs]; exact encn_mem (pad_mem hs).1 (mem_FinSeq_dom hs).1

theorem cs_inj (hs : s ∈ FinSeq (omega : V)) (ht : t ∈ FinSeq (omega : V)) (h : cs s = cs t) : s = t := by
  rw [cs_eq hs, cs_eq ht] at h
  obtain ⟨h1, h2⟩ := encn_inj (pad_mem hs).1 (pad_mem ht).1 (mem_FinSeq_dom hs).1 (mem_FinSeq_dom ht).1 h
  rw [← (pad_mem hs).2, h2, h1, (pad_mem ht).2]

theorem le_encn (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) : k ⊆ encn x k := by
  refine omega_induction (P := fun k => k ⊆ encn x k) (by prove_def) (fun z hz => (notMem_empty z hz).elim) (fun k hk ih => ?_) hk
  have h1 := encn_mem hx hk
  have h2 := (mem_Rl.1 hx).app_mem hk
  rw [encn_succ x hk]
  have h3 := (mem_pr h1 h2).1
  have hO := isOrd_of_mem_omega (pr_mem h1 h2)
  intro z hz
  rcases mem_succ.1 hz with hz | rfl
  · exact hO.trans (ih z hz) h3
  · exact (isOrd_of_mem_omega hk).mem_of_subset_of_mem hO ih h3

theorem dom_subset_cs (hs : s ∈ FinSeq (omega : V)) : dom s ⊆ cs s := by
  rw [cs_eq hs]; exact le_encn (pad_mem hs).1 (mem_FinSeq_dom hs).1

/-- The finite sequence with the code `a`. -/
noncomputable def dcs (a : V) : V := sUnion (sep (FinSeq omega) fun s => cs s = a)

@[defn] protected theorem DT.dcs {f : (Fin n → V) → V} (hf : DT f) : DT fun c => dcs (f c) := by unfold SetModel.dcs; prove_def

theorem dcs_cs (hs : s ∈ FinSeq (omega : V)) : dcs (cs s) = s := SetModel.ext fun z => by
  rw [dcs, mem_sUnion]
  refine ⟨fun ⟨t, ht, hz⟩ => ?_, fun hz => ⟨s, (mem_sep).2 ⟨hs, rfl⟩, hz⟩⟩
  obtain ⟨h1, h2⟩ := (mem_sep).1 ht
  rwa [← cs_inj h1 hs h2]

/-- The code of a pair of numbers is increasing in the second number. -/
theorem pr_lt (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) (hj : j ∈ k) : pr m j ∈ pr m k := by
  have hj' := isOrd_omega.trans hj hk
  refine omega_induction (P := fun m => pr m j ∈ pr m k) (by prove_def) ?_ (fun m hm ih => ?_) hm
  · rw [pr_empty, pr_empty]
    exact ((isOrd_of_mem_omega (succ_mem_omega (dbl_mem hj'))).mem_succ_iff (isOrd_of_mem_omega (dbl_mem hk))).2
      ((isOrd_of_mem_omega (dbl_mem hk)).1 _ (dbl_lt hk j hj))
  · rw [pr_succ j hm, pr_succ k hm]; exact dbl_lt' (pr_mem hm hk) ih

/-- Numbers for the elements of a natural number have a common bound. -/
theorem exists_omega_bound {P : V → V → Prop} (hj : j ∈ (omega : V)) (h : ∀ a, a ∈ j → ∃ k, k ∈ (omega : V) ∧ P a k)
    (hm : ∀ a k k', k ∈ (omega : V) → k' ∈ (omega : V) → k ⊆ k' → P a k → P a k') (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    ∃ K, K ∈ (omega : V) ∧ ∀ a, a ∈ j → P a K := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hP hf hg
  refine omega_induction (P := fun i => i ⊆ j → ∃ K, K ∈ (omega : V) ∧ ∀ a, a ∈ i → P a K) (by prove_def) (fun _ => ⟨∅, empty_mem_omega, fun a ha => (notMem_empty a ha).elim⟩)
    (fun i hi ih hij => ?_) hj (Subset.refl j)
  obtain ⟨K, hK, h1⟩ := ih fun z hz => hij z (mem_succ.2 (.inl hz))
  have hij' := hij i (mem_succ.2 (.inr rfl))
  obtain ⟨k, hk, h2⟩ := h i hij'
  obtain ⟨N, hN, h3, h4⟩ := exists_omega_max hK hk
  refine ⟨N, hN, fun a ha => ?_⟩
  rcases mem_succ.1 ha with ha | rfl
  · exact hm a K N hK hN h3 (h1 a ha)
  · exact hm _ k N hk hN ((isOrd_of_mem_omega hN).1 k h4) h2

/-- The first `k` digits of a value of a continuous function depend on finitely many digits of the argument. -/
theorem IsCts.exists_rst {f : V} (hf : IsCts f) (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) :
    ∃ n, n ∈ (omega : V) ∧ ∀ y, y ∈ Rl V → SetModel.rst y n = SetModel.rst x n → SetModel.rst (app f y) k = SetModel.rst (app f x) k := by
  obtain ⟨n, hn, h⟩ := exists_omega_bound (P := fun i n => ∀ y, y ∈ Rl V → SetModel.rst y n = SetModel.rst x n → app (app f y) i = app (app f x) i) hk
    (fun i hi => hf.exists_digits hx (isOrd_omega.trans hi hk)) fun i m m' _ _ hmm h y hy hyx => h y hy (by rw [← rst_rst hmm, hyx, rst_rst hmm])
  have hkω := mem_omega_subset hk
  refine ⟨n, hn, fun y hy hyx => ((mem_Rl.1 (hf.1.app_mem hy)).rst hkω).ext ((mem_Rl.1 (hf.1.app_mem hx)).rst hkω) fun i hi => ?_⟩
  rw [(mem_Rl.1 (hf.1.app_mem hy)).app_rst hkω hi, (mem_Rl.1 (hf.1.app_mem hx)).app_rst hkω hi, h i hi y hy hyx]

end Codes

/-! ### Functions that depend on finitely many digits -/

section Local

variable {S x k q a : V} {α β γ : Type*}

/-- The function `F` on the set `S` of reals is constant in a neighborhood of `x`: its value depends on finitely many digits. -/
def LcAt (S : V) (F : V → α) (x : V) : Prop := ∃ n, n ∈ (omega : V) ∧ ∀ y, y ∈ S → rst y n = rst x n → F y = F x

theorem LcAt.const (S x : V) (a : α) : LcAt S (fun _ => a) x := ⟨∅, empty_mem_omega, fun _ _ _ => rfl⟩

theorem LcAt.bind {F : V → α} {G : α → V → β} (h : LcAt S F x) (h' : LcAt S (G (F x)) x) : LcAt S (fun y => G (F y) y) x := by
  obtain ⟨n, hn, h1⟩ := h
  obtain ⟨m, hm, h2⟩ := h'
  obtain ⟨N, hN, h3, h4⟩ := exists_omega_max hn hm
  have h4' := (isOrd_of_mem_omega hN).1 m h4
  refine ⟨N, hN, fun y hy hyx => ?_⟩
  change G (F y) y = G (F x) x
  rw [h1 y hy (by rw [← rst_rst h3, hyx, rst_rst h3]), h2 y hy (by rw [← rst_rst h4', hyx, rst_rst h4'])]

theorem LcAt.map {F : V → α} (h : LcAt S F x) (g : α → β) : LcAt S (fun y => g (F y)) x := h.bind (G := fun a _ => g a) (.const S x _)

theorem LcAt.map₂ {F : V → α} {G : V → β} (h : LcAt S F x) (h' : LcAt S G x) (g : α → β → γ) : LcAt S (fun y => g (F y) (G y)) x :=
  h.bind (G := fun a y => g a (G y)) (h'.map (g (F x)))

theorem LcAt.digit (hS : S ⊆ Rl V) (hx : x ∈ S) (hk : k ∈ (omega : V)) : LcAt S (fun y => app y k) x :=
  ⟨succ k, succ_mem_omega hk, fun y hy hyx => app_eq_of_rst (hS x hx) (hS y hy) hk hyx⟩

theorem LcAt.digit_evn (hS : S ⊆ Rl V) (hx : x ∈ S) (hk : k ∈ (omega : V)) : LcAt S (fun y => app (evn y) k) x := by
  obtain ⟨n, hn, h⟩ := LcAt.digit hS hx (dbl_mem hk)
  exact ⟨n, hn, fun y hy hyx => by beta_reduce; rw [app_evn hk, app_evn hk]; exact h y hy hyx⟩

theorem LcAt.digit_odd (hS : S ⊆ Rl V) (hx : x ∈ S) (hk : k ∈ (omega : V)) : LcAt S (fun y => app (odd y) k) x := by
  obtain ⟨n, hn, h⟩ := LcAt.digit hS hx (succ_mem_omega (dbl_mem hk))
  exact ⟨n, hn, fun y hy hyx => by beta_reduce; rw [app_odd hk, app_odd hk]; exact h y hy hyx⟩

/-- Finitely many functions that depend on finitely many digits. -/
theorem LcAt.uniform {Q : V → V → V} (hj : a ∈ (omega : V)) {X : V} (hX : X ⊆ a) (h : ∀ q, q ∈ X → LcAt S (fun y => Q y q) x)
    (hd : DT fun c : Fin 2 → V => Q (c 0) (c 1) := by prove_def) : ∃ n, n ∈ (omega : V) ∧ ∀ y, y ∈ S → rst y n = rst x n → ∀ q, q ∈ X → Q y q = Q x q := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => Q (f c) (g c) := fun hf hg => hd.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  obtain ⟨n, hn, h1⟩ := exists_omega_bound (P := fun q n => q ∈ X → ∀ y, y ∈ S → rst y n = rst x n → Q y q = Q x q) hj (fun q hq => by
    by_cases hqX : q ∈ X
    · obtain ⟨n, hn, h1⟩ := h q hqX; exact ⟨n, hn, fun _ => h1⟩
    · exact ⟨∅, empty_mem_omega, fun h1 => (hqX h1).elim⟩) fun q m m' _ _ hmm h1 hqX y hy hyx => h1 hqX y hy (by rw [← rst_rst hmm, hyx, rst_rst hmm])
  exact ⟨n, hn, fun y hy hyx q hq => h1 q (hX q hq) hq y hy hyx⟩

/-- The least number with a property that depends on finitely many digits. -/
theorem LcAt.lst {Q : V → V → Prop} (hk : k ∈ (omega : V)) (h : Q x k) (h' : ∀ j, j ∈ (omega : V) → LcAt S (fun y => Q y j) x)
    (hd : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by prove_def) : LcAt S (fun y => SetModel.lst (Q y)) x := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hd hf hg
  obtain ⟨h1, h2, h3⟩ := lst_spec (P := Q x) (isOrd_of_mem_omega hk) h
  have hl : SetModel.lst (Q x) ∈ (omega : V) := by
    rcases h1.trichotomy (isOrd_of_mem_omega hk) with h4 | h4 | h4
    · exact isOrd_omega.trans h4 hk
    · exact h4 ▸ hk
    · exact (h3 _ h4 h).elim
  obtain ⟨n, hn, h4⟩ := exists_omega_bound (P := fun j n => ∀ y, y ∈ S → rst y n = rst x n → (Q y j ↔ Q x j)) (succ_mem_omega hl) (fun j hj => by
    obtain ⟨n, hn, h4⟩ := h' j (isOrd_omega.trans hj (succ_mem_omega hl)); exact ⟨n, hn, fun y hy hyx => iff_of_eq (h4 y hy hyx)⟩)
    fun q m m' _ _ hmm h1 y hy hyx => h1 y hy (by rw [← rst_rst hmm, hyx, rst_rst hmm])
  exact ⟨n, hn, fun y hy hyx => (lst_eq_iff.2 (.inl ⟨h1, (h4 _ (mem_succ.2 (.inr rfl)) y hy hyx).2 h2, fun γ hγ => mt (h4 γ (mem_succ.2 (.inl hγ)) y hy hyx).1 (h3 γ hγ)⟩)).symm⟩

end Local

/-! ### Splitting systems -/

section Splitting

variable {s t f g x y w a b q q' i j k m : V} {ℓ : V → V}

/-- Two finite sequences have different values at some place. -/
def Apart (s t : V) : Prop := ∃ i, i ∈ dom s ∧ i ∈ dom t ∧ app s i ≠ app t i

@[defn] protected theorem DP.apart {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => Apart (f c) (g c) := by unfold Apart; prove_def

theorem app_of_subset (hs : s ∈ FinSeq (omega : V)) {D E : V} (hf : IsFunc f D E) (h : s ⊆ f) (hi : i ∈ dom s) : i ∈ D ∧ app f i = app s i := by
  have h1 := h _ ((mem_FinSeq_dom hs).2.opair_app_mem hi)
  have h2 : i ∈ D := hf.dom_eq ▸ mem_dom.2 ⟨_, h1⟩
  exact ⟨h2, ((hf.opair_mem_iff h2).1 h1).symm⟩

theorem Apart.not_subset (h : Apart s t) (hs : s ∈ FinSeq (omega : V)) (ht : t ∈ FinSeq (omega : V)) {D E : V} (hf : IsFunc f D E) (h1 : s ⊆ f) (h2 : t ⊆ f) : False := by
  obtain ⟨i, hi, hi', h⟩ := h
  exact h ((app_of_subset hs hf h1 hi).2.symm.trans (app_of_subset ht hf h2 hi').2)

/-- A common initial segment of two incompatible sequences is shorter than both. -/
theorem Apart.dom_mem {u : V} (h : Apart s t) (hs : s ∈ FinSeq (omega : V)) (ht : t ∈ FinSeq (omega : V)) (hu : u ∈ FinSeq (omega : V)) (h1 : u ⊆ s) (h2 : u ⊆ t) :
    dom u ∈ dom s ∧ dom u ∈ dom t := by
  obtain ⟨i, hi, hi', h⟩ := h
  have hO := isOrd_of_mem_omega (mem_FinSeq_dom hu).1
  have hs' := isOrd_of_mem_omega (mem_FinSeq_dom hs).1
  have ht' := isOrd_of_mem_omega (mem_FinSeq_dom ht).1
  have h3 : dom u ⊆ i := by
    rcases hO.trichotomy (hs'.mem hi) with h4 | h4 | h4
    · exact (hs'.mem hi).1 _ h4
    · exact h4 ▸ Subset.refl _
    · exact (h ((app_of_subset hu (mem_FinSeq_dom hs).2 h1 h4).2.trans (app_of_subset hu (mem_FinSeq_dom ht).2 h2 h4).2.symm)).elim
  exact ⟨hO.mem_of_subset_of_mem hs' h3 hi, hO.mem_of_subset_of_mem ht' h3 hi'⟩

theorem prl_mem_omega (k : V) : prl k ∈ (omega : V) := by
  rcases lst_eq_iff.1 (rfl : prl k = lst _) with ⟨-, ⟨_, _, h, _⟩, -⟩ | ⟨-, h⟩
  · exact h
  · exact h ▸ empty_mem_omega

theorem prr_mem_omega (k : V) : prr k ∈ (omega : V) := by
  rcases lst_eq_iff.1 (rfl : prr k = lst _) with ⟨-, ⟨_, _, h, _⟩, -⟩ | ⟨-, h⟩
  · exact h
  · exact h ▸ empty_mem_omega

/-- The successors of the states in `X`: the number `app g q` codes the pair of the successors of the state `q`. -/
noncomputable def spS (g X : V) : V := sep omega fun b => ∃ q, q ∈ X ∧ (b = prl (app g q) ∨ b = prr (app g q))

@[defn] protected theorem DT.spS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => spS (f c) (g c) := by unfold SetModel.spS; prove_def

theorem mem_spS {X : V} : b ∈ spS g X ↔ ∃ q, q ∈ X ∧ (b = prl (app g q) ∨ b = prr (app g q)) := by
  rw [spS, mem_sep]
  refine and_iff_right_of_imp fun ⟨q, _, h⟩ => ?_
  rcases h with rfl | rfl
  · exact prl_mem_omega _
  · exact prr_mem_omega _

theorem spS_congr {X : V} (h : ∀ q, q ∈ X → app f q = app g q) : spS f X = spS g X := SetModel.ext fun b => by
  rw [mem_spS, mem_spS]
  exact exists_congr fun q => and_congr_right fun hq => by rw [h q hq]

/-- The states on the level `k` above the state `a`. -/
noncomputable def spL (g a k : V) : V := natRec (upair a a) (fun _ X => spS g X) k

@[defn] protected theorem DT.spL {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => spL (f c) (g c) (h c) := by unfold SetModel.spL; prove_def

theorem spL_empty : spL g a ∅ = upair a a := natRec_empty (by prove_def)

theorem spL_succ (hk : k ∈ (omega : V)) : spL g a (succ k) = spS g (spL g a k) := natRec_succ (H := fun _ X => spS g X) (by prove_def) hk

theorem self_mem_spL : a ∈ spL g a ∅ := by rw [spL_empty]; simp

theorem prl_mem_spL (hk : k ∈ (omega : V)) (hq : q ∈ spL g a k) : prl (app g q) ∈ spL g a (succ k) := by rw [spL_succ hk]; exact mem_spS.2 ⟨q, hq, .inl rfl⟩

theorem prr_mem_spL (hk : k ∈ (omega : V)) (hq : q ∈ spL g a k) : prr (app g q) ∈ spL g a (succ k) := by rw [spL_succ hk]; exact mem_spS.2 ⟨q, hq, .inr rfl⟩

/-- A property that passes from a state to its successors holds for all states. -/
theorem spL_induction {P : V → Prop} (h0 : P a) (h1 : ∀ q, P q → P (prl (app g q)) ∧ P (prr (app g q))) (hk : k ∈ (omega : V)) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    ∀ q, q ∈ spL g a k → P q := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  refine omega_induction (P := fun k => ∀ q, q ∈ spL g a k → P q) (by prove_def) (fun q hq => ?_) (fun k hk ih q hq => ?_) hk
  · rw [spL_empty, mem_upair, or_self] at hq; exact hq ▸ h0
  · rw [spL_succ hk] at hq
    obtain ⟨q', hq', rfl | rfl⟩ := mem_spS.1 hq
    · exact (h1 _ (ih _ hq')).1
    · exact (h1 _ (ih _ hq')).2

/-- The levels are finite, so they have a bound. -/
theorem exists_bound_spL (ha : a ∈ (omega : V)) (hk : k ∈ (omega : V)) : ∃ K, K ∈ (omega : V) ∧ spL g a k ⊆ K := by
  refine omega_induction (P := fun k => ∃ K, K ∈ (omega : V) ∧ spL g a k ⊆ K) (by prove_def) ⟨succ a, succ_mem_omega ha, fun q hq => ?_⟩ (fun k hk ⟨K, hK, h⟩ => ?_) hk
  · rw [spL_empty, mem_upair, or_self] at hq; exact hq ▸ mem_succ.2 (.inr rfl)
  · obtain ⟨N, hN, h1⟩ := exists_omega_bound (P := fun q N => prl (app g q) ∈ N ∧ prr (app g q) ∈ N) hK (fun q _ => by
      obtain ⟨N, hN, h1, h2⟩ := exists_omega_max (succ_mem_omega (prl_mem_omega (app g q))) (prr_mem_omega (app g q))
      exact ⟨N, hN, h1 _ (mem_succ.2 (.inr rfl)), h2⟩) fun q m m' _ _ hmm h1 => ⟨hmm _ h1.1, hmm _ h1.2⟩
    refine ⟨N, hN, fun b hb => ?_⟩
    rw [spL_succ hk] at hb
    obtain ⟨q', hq', rfl | rfl⟩ := mem_spS.1 hb
    · exact (h1 _ (h _ hq')).1
    · exact (h1 _ (h _ hq')).2

/-- A splitting system: each state `q` above `a` has the label `ℓ q`, a finite sequence, and the labels of its two successors are incompatible and extend `ℓ q`. -/
structure IsSpl (ℓ : V → V) (g a : V) : Prop where
  root : a ∈ (omega : V)
  lab : ℓ a ∈ FinSeq (omega : V)
  step : ∀ k q, k ∈ (omega : V) → q ∈ spL g a k → (ℓ (prl (app g q)) ∈ FinSeq (omega : V) ∧ ℓ (prr (app g q)) ∈ FinSeq (omega : V)) ∧
    (ℓ q ⊆ ℓ (prl (app g q)) ∧ ℓ q ⊆ ℓ (prr (app g q))) ∧ Apart (ℓ (prl (app g q))) (ℓ (prr (app g q)))

namespace IsSpl

variable (h : IsSpl ℓ g a) (hd : DT fun c : Fin 1 → V => ℓ (c 0))

include h

theorem mem_omega_of_mem (hk : k ∈ (omega : V)) (hq : q ∈ spL g a k) : q ∈ (omega : V) := by
  obtain ⟨K, hK, h1⟩ := exists_bound_spL (g := g) h.root hk
  exact isOrd_omega.trans (h1 q hq) hK

include hd

/-- The labels on the level `k` have at least the length `k`. -/
theorem lab_mem (hk : k ∈ (omega : V)) : ∀ q, q ∈ spL g a k → ℓ q ∈ FinSeq (omega : V) ∧ k ⊆ dom (ℓ q) := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => ℓ (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  refine omega_induction (P := fun k => ∀ q, q ∈ spL g a k → ℓ q ∈ FinSeq (omega : V) ∧ k ⊆ dom (ℓ q)) (by prove_def) (fun q hq => ?_) (fun k hk ih q hq => ?_) hk
  · rw [spL_empty, mem_upair, or_self] at hq; exact hq ▸ ⟨h.lab, fun z hz => (notMem_empty z hz).elim⟩
  · rw [spL_succ hk] at hq
    obtain ⟨q', hq', h1⟩ := mem_spS.1 hq
    obtain ⟨h2, h3⟩ := ih q' hq'
    obtain ⟨⟨h4, h5⟩, ⟨h6, h7⟩, h8⟩ := h.step k q' hk hq'
    obtain ⟨h9, h10⟩ := h8.dom_mem h4 h5 h2 h6 h7
    have key : ∀ r, ℓ r ∈ FinSeq (omega : V) → dom (ℓ q') ∈ dom (ℓ r) → succ k ⊆ dom (ℓ r) := fun r hr h11 z hz => by
      have hO := isOrd_of_mem_omega (mem_FinSeq_dom hr).1
      rcases mem_succ.1 hz with hz | rfl
      · exact hO.trans (h3 z hz) h11
      · exact (isOrd_of_mem_omega hk).mem_of_subset_of_mem hO h3 h11
    rcases h1 with rfl | rfl
    · exact ⟨h4, key _ h4 h9⟩
    · exact ⟨h5, key _ h5 h10⟩

/-- Two states on one level with compatible labels are equal. -/
theorem eq_of_subset {D E : V} (hf : IsFunc f D E) (hk : k ∈ (omega : V)) (hq : q ∈ spL g a k) (hq' : q' ∈ spL g a k) (h1 : ℓ q ⊆ f) (h1' : ℓ q' ⊆ f) : q = q' := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => ℓ (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  refine omega_induction (P := fun k => ∀ q q', q ∈ spL g a k → q' ∈ spL g a k → ℓ q ⊆ f → ℓ q' ⊆ f → q = q') (by prove_def) (fun q q' hq hq' _ _ => ?_)
    (fun k hk ih q q' hq hq' h1 h1' => ?_) hk q q' hq hq' h1 h1'
  · rw [spL_empty, mem_upair, or_self] at hq hq'; exact hq.trans hq'.symm
  · rw [spL_succ hk] at hq hq'
    obtain ⟨r, hr, h2⟩ := mem_spS.1 hq
    obtain ⟨r', hr', h2'⟩ := mem_spS.1 hq'
    have key : ∀ q r, r ∈ spL g a k → (q = prl (app g r) ∨ q = prr (app g r)) → ℓ r ⊆ ℓ q := by
      rintro q r hr (rfl | rfl)
      · exact (h.step k r hk hr).2.1.1
      · exact (h.step k r hk hr).2.1.2
    obtain rfl := ih r r' hr hr' (Subset.trans (key q r hr h2) h1) (Subset.trans (key q' r' hr' h2') h1')
    obtain ⟨⟨h4, h5⟩, -, h8⟩ := h.step k r hk hr
    rcases h2 with rfl | rfl <;> rcases h2' with rfl | rfl
    · rfl
    · exact (h8.not_subset h4 h5 hf h1 h1').elim
    · exact (h8.not_subset h4 h5 hf h1' h1).elim
    · rfl

/-- Each state on a level has a state below it on each lower level. -/
theorem exists_below (hk : k ∈ (omega : V)) (hj : j ∈ (omega : V)) (hjk : j ⊆ k) (hq : q ∈ spL g a k) : ∃ r, r ∈ spL g a j ∧ ℓ r ⊆ ℓ q := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => ℓ (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  refine omega_induction (P := fun k => j ⊆ k → ∀ q, q ∈ spL g a k → ∃ r, r ∈ spL g a j ∧ ℓ r ⊆ ℓ q) (by prove_def) (fun hj0 q hq => ?_) (fun k hk ih hjk q hq => ?_) hk hjk q hq
  · obtain rfl : j = ∅ := eq_empty_iff.2 fun z hz => notMem_empty z (hj0 z hz)
    exact ⟨q, hq, Subset.refl _⟩
  · by_cases h1 : j = succ k
    · exact ⟨q, h1 ▸ hq, Subset.refl _⟩
    have h2 : j ⊆ k := by
      rcases (isOrd_of_mem_omega hj).trichotomy (isOrd_of_mem_omega hk) with h3 | h3 | h3
      · exact (isOrd_of_mem_omega hk).1 _ h3
      · exact h3 ▸ Subset.refl _
      · exact (h1 (Subset.antisymm hjk fun z hz => by
          rcases mem_succ.1 hz with hz | rfl
          · exact (isOrd_of_mem_omega hj).trans hz h3
          · exact h3)).elim
    rw [spL_succ hk] at hq
    obtain ⟨q', hq', h3⟩ := mem_spS.1 hq
    obtain ⟨r, hr, h4⟩ := ih h2 q' hq'
    obtain ⟨-, ⟨h6, h7⟩, -⟩ := h.step k q' hk hq'
    rcases h3 with rfl | rfl
    · exact ⟨r, hr, Subset.trans h4 h6⟩
    · exact ⟨r, hr, Subset.trans h4 h7⟩

/-- Each state on a level has a state above it on each higher level. -/
theorem exists_above (hk : k ∈ (omega : V)) (hj : j ∈ (omega : V)) (hjk : j ⊆ k) (hq : q ∈ spL g a j) : ∃ r, r ∈ spL g a k ∧ ℓ q ⊆ ℓ r := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => ℓ (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  refine omega_induction (P := fun k => j ⊆ k → ∃ r, r ∈ spL g a k ∧ ℓ q ⊆ ℓ r) (by prove_def) (fun hj0 => ?_) (fun k hk ih hjk => ?_) hk hjk
  · obtain rfl : j = ∅ := eq_empty_iff.2 fun z hz => notMem_empty z (hj0 z hz)
    exact ⟨q, hq, Subset.refl _⟩
  · by_cases h1 : j = succ k
    · exact ⟨q, h1 ▸ hq, Subset.refl _⟩
    have h2 : j ⊆ k := by
      rcases (isOrd_of_mem_omega hj).trichotomy (isOrd_of_mem_omega hk) with h3 | h3 | h3
      · exact (isOrd_of_mem_omega hk).1 _ h3
      · exact h3 ▸ Subset.refl _
      · exact (h1 (Subset.antisymm hjk fun z hz => by
          rcases mem_succ.1 hz with hz | rfl
          · exact (isOrd_of_mem_omega hj).trans hz h3
          · exact h3)).elim
    obtain ⟨r, hr, h3⟩ := ih h2
    exact ⟨_, prl_mem_spL hk hr, Subset.trans h3 (h.step k r hk hr).2.1.1⟩

end IsSpl

end Splitting

/-! ### Branches of a splitting system -/

section Branch

variable {s t f g x y w w' a b q i j k m S : V} {ℓ T : V → V}

/-- The union of an increasing sequence of finite sequences `T k`, `k ∈ ω`, where `T k` has at least the length `k`. -/
noncomputable def glu (T : V → V) : V := lam omega fun k => app (T (succ k)) k

@[defn] protected theorem DT.glu {T : (Fin n → V) → V → V} (hT : DT fun c : Fin (n + 1) → V => T (Fin.init c) (c (Fin.last n))) : DT fun c => glu (T c) := by
  have hT' := @DT.closed₁ _ _ _ T hT
  unfold SetModel.glu; prove_def

theorem glu_spec (h1 : ∀ k, k ∈ (omega : V) → T k ∈ FinSeq (omega : V) ∧ k ⊆ dom (T k)) (h2 : ∀ k, k ∈ (omega : V) → T k ⊆ T (succ k)) (hd : DT fun c : Fin 1 → V => T (c 0) := by prove_def) :
    glu T ∈ Rl V ∧ ∀ k, k ∈ (omega : V) → T k ⊆ glu T := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => T (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  have hm : ∀ k, k ∈ (omega : V) → ∀ j, j ∈ k → T j ⊆ T k := fun k hk =>
    omega_induction (P := fun k => ∀ j, j ∈ k → T j ⊆ T k) (by prove_def) (fun j hj => (notMem_empty j hj).elim) (fun k hk ih j hj => by
      rcases mem_succ.1 hj with hj | rfl
      · exact Subset.trans (ih j hj) (h2 k hk)
      · exact h2 _ hk) hk
  have hi : ∀ i, i ∈ (omega : V) → i ∈ dom (T (succ i)) := fun i hi => (h1 _ (succ_mem_omega hi)).2 i (mem_succ.2 (.inr rfl))
  have ha : ∀ i, i ∈ (omega : V) → app (glu T) i = app (T (succ i)) i := fun i hi => app_lam hi
  have hR : IsFunc (glu T) omega (omega : V) := (isFn_lam _).isFunc fun i h => by
    change app (glu T) i ∈ omega
    rw [ha i h]; exact (mem_FinSeq_dom (h1 _ (succ_mem_omega h)).1).2.app_mem (hi i h)
  refine ⟨mem_Rl.2 hR, fun k hk z hz => ?_⟩
  obtain ⟨h3, h4⟩ := mem_FinSeq_dom (h1 k hk).1
  obtain ⟨i, hi', rfl⟩ := (IsFunc.isFn h4).mem_iff.1 hz
  have hiω := isOrd_omega.trans hi' h3
  refine (hR.opair_mem_iff hiω).2 ?_
  obtain ⟨N, hN, h5, h6⟩ := exists_omega_max (succ_mem_omega hk) (succ_mem_omega hiω)
  have h7 := (mem_FinSeq_dom (h1 N hN).1).2
  rw [ha i hiω, ← (app_of_subset (h1 k hk).1 h7 (hm N hN k (h5 k (mem_succ.2 (.inr rfl)))) hi').2,
    ← (app_of_subset (h1 _ (succ_mem_omega hiω)).1 h7 (hm N hN _ h6) (hi i hiω)).2]

/-- The graph of `w`, as a set of numbers. -/
def Bt (w i : V) : Prop := ∃ m, m ∈ (omega : V) ∧ i = pr m (app w m)

@[defn] protected theorem DP.bt {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => Bt (f c) (g c) := by unfold Bt; prove_def

theorem bt_pr (hw : w ∈ Rl V) (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) : Bt w (pr m k) ↔ app w m = k := by
  refine ⟨fun ⟨m', hm', h⟩ => ?_, fun h => ⟨m, hm, h ▸ rfl⟩⟩
  obtain ⟨rfl, h1⟩ := pr_inj hm hk hm' ((mem_Rl.1 hw).app_mem hm') h
  exact h1.symm

theorem eq_of_bt (hw : w ∈ Rl V) (hw' : w' ∈ Rl V) (h : ∀ i, i ∈ (omega : V) → (Bt w i ↔ Bt w' i)) : w = w' :=
  Rl_ext hw hw' fun _ hm => ((bt_pr hw' hm ((mem_Rl.1 hw).app_mem hm)).1 ((h _ (pr_mem hm ((mem_Rl.1 hw).app_mem hm))).1 ((bt_pr hw hm ((mem_Rl.1 hw).app_mem hm)).2 rfl))).symm

theorem LcAt.bt {W : V → V} (hW : ∀ y, y ∈ S → W y ∈ Rl V) (hx : x ∈ S) (h : ∀ m, m ∈ (omega : V) → LcAt S (fun y => app (W y) m) x) (hi : i ∈ (omega : V)) :
    LcAt S (fun y => Bt (W y) i) x := by
  by_cases h1 : ∃ m k, m ∈ (omega : V) ∧ k ∈ (omega : V) ∧ i = pr m k
  · obtain ⟨m, k, hm, hk, rfl⟩ := h1
    obtain ⟨n, hn, h2⟩ := (h m hm).map fun u => u = k
    exact ⟨n, hn, fun y hy hyx => propext ((bt_pr (hW y hy) hm hk).trans ((iff_of_eq (h2 y hy hyx)).trans (bt_pr (hW x hx) hm hk).symm))⟩
  · refine ⟨∅, empty_mem_omega, fun y hy _ => propext (iff_of_false ?_ ?_)⟩
    · exact fun ⟨_, hm, h2⟩ => h1 ⟨_, _, hm, (mem_Rl.1 (hW y hy)).app_mem hm, h2⟩
    · exact fun ⟨_, hm, h2⟩ => h1 ⟨_, _, hm, (mem_Rl.1 (hW x hx)).app_mem hm, h2⟩

open Classical in
/-- The state on the level `k` that is reached from `a` if on the level `i` one goes to the second successor exactly for `i` in the graph of `w`. -/
noncomputable def spB (g a w k : V) : V := natRec a (fun i q => if Bt w i then prr (app g q) else prl (app g q)) k

open Classical in
@[defn] protected theorem DT.spB {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DT fun c => spB (f c) (g c) (h c) (k c) := by
  unfold SetModel.spB
  exact .natRec hg (.ite (by prove_def) (by prove_def) (by prove_def)) hk

theorem spB_empty : spB g a w ∅ = a := by
  classical
  exact natRec_empty (H := fun i q => if Bt w i then prr (app g q) else prl (app g q)) (.ite (by prove_def) (by prove_def) (by prove_def))

open Classical in
theorem spB_succ (hk : k ∈ (omega : V)) : spB g a w (succ k) = if Bt w k then prr (app g (spB g a w k)) else prl (app g (spB g a w k)) :=
  natRec_succ (H := fun i q => if Bt w i then prr (app g q) else prl (app g q)) (.ite (by prove_def) (by prove_def) (by prove_def)) hk

theorem spB_mem_spL (hk : k ∈ (omega : V)) : spB g a w k ∈ spL g a k := by
  classical
  refine omega_induction (P := fun k => spB g a w k ∈ spL g a k) (by prove_def) (by rw [spB_empty]; exact self_mem_spL) (fun k hk ih => ?_) hk
  rw [spB_succ hk]
  split
  · exact prr_mem_spL hk ih
  · exact prl_mem_spL hk ih

namespace IsSpl

theorem lab_spB_subset (h : IsSpl ℓ g a) (hk : k ∈ (omega : V)) : ℓ (spB g a w k) ⊆ ℓ (spB g a w (succ k)) := by
  classical
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := h.step k _ hk (spB_mem_spL (w := w) hk)
  rw [spB_succ hk]
  split
  · exact h2
  · exact h1

/-- The branch decides which numbers are in the graph of `w`. -/
theorem bt_iff (h : IsSpl ℓ g a) (hk : k ∈ (omega : V)) : Bt w k ↔ spB g a w (succ k) = prr (app g (spB g a w k)) := by
  classical
  obtain ⟨⟨h1, h2⟩, -, h3⟩ := h.step k _ hk (spB_mem_spL (w := w) hk)
  rw [spB_succ hk]
  by_cases h4 : Bt w k
  · rw [ite_eq_left h4]; exact iff_of_true h4 rfl
  · rw [ite_eq_right h4]
    refine iff_of_false h4 fun h5 => ?_
    obtain ⟨i, -, -, h6⟩ := h3
    exact h6 (by rw [h5])

/-- The branch that belongs to `w` is a real that extends the labels of its states. -/
theorem glu_spec (h : IsSpl ℓ g a) (hd : DT fun c : Fin 1 → V => ℓ (c 0)) :
    glu (fun k => ℓ (spB g a w k)) ∈ Rl V ∧ ∀ k, k ∈ (omega : V) → ℓ (spB g a w k) ⊆ glu fun k => ℓ (spB g a w k) := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => ℓ (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  exact SetModel.glu_spec (T := fun k => ℓ (spB g a w k)) (fun k hk => h.lab_mem hd hk _ (spB_mem_spL hk)) fun k hk => h.lab_spB_subset hk

end IsSpl

/-- The levels of a system that depends on finitely many digits depend on finitely many digits. -/
theorem LcAt.spL {G : V → V} (ha : a ∈ (omega : V)) (h : ∀ k q, k ∈ (omega : V) → q ∈ spL (G x) a k → LcAt S (fun y => app (G y) q) x) (hk : k ∈ (omega : V))
    (hd : DT fun c : Fin 1 → V => G (c 0) := by prove_def) : LcAt S (fun y => SetModel.spL (G y) a k) x := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  refine omega_induction (P := fun k => LcAt S (fun y => SetModel.spL (G y) a k) x) (by unfold LcAt; prove_def) ?_ (fun k hk ih => ?_) hk
  · simp only [spL_empty]; exact .const S x _
  · obtain ⟨K, hK, h1⟩ := exists_bound_spL (g := G x) ha hk
    obtain ⟨n, hn, h2⟩ := LcAt.uniform (Q := fun y q => app (G y) q) hK h1 fun q hq => h k q hk hq
    simp only [spL_succ hk]
    exact ih.bind (G := fun X y => spS (G y) X) ⟨n, hn, fun y hy hyx => spS_congr (h2 y hy hyx)⟩

theorem LcAt.spB {G W : V → V} (h : ∀ k q, k ∈ (omega : V) → q ∈ SetModel.spL (G x) a k → LcAt S (fun y => app (G y) q) x) (hW : ∀ i, i ∈ (omega : V) → LcAt S (fun y => Bt (W y) i) x)
    (hk : k ∈ (omega : V)) (hd : DT fun c : Fin 1 → V => G (c 0) := by prove_def) (hdW : DT fun c : Fin 1 → V => W (c 0) := by prove_def) :
    LcAt S (fun y => SetModel.spB (G y) a (W y) k) x := by
  classical
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  have hW' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => W (f c) := fun hf => hdW.subst (t := fun _ => _) fun _ => hf
  refine omega_induction (P := fun k => LcAt S (fun y => SetModel.spB (G y) a (W y) k) x) (by unfold LcAt; prove_def) ?_ (fun k hk ih => ?_) hk
  · simp only [spB_empty]; exact .const S x _
  · simp only [spB_succ hk]
    exact ih.bind (G := fun q y => if Bt (W y) k then prr (app (G y) q) else prl (app (G y) q))
      ((hW k hk).map₂ (h k _ hk (spB_mem_spL hk)) fun P u => if P then prr u else prl u)

end Branch

/-! ### Perfect trees -/

section Perfect

variable {p q s t u x y z w w' k m i a : V}

/-- The finite sequence `s` is a node of the tree with the characteristic function `p`. -/
def Nd (p s : V) : Prop := app p (cs s) = succ ∅

@[defn] protected theorem DP.nd {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => Nd (f c) (g c) := by unfold Nd; prove_def

/-- The real `p` is the characteristic function of (the codes of the nodes of) a perfect tree of finite sequences of natural numbers. -/
structure IsPerf (p : V) : Prop where
  mem : p ∈ Rl V
  digit : ∀ k, k ∈ (omega : V) → app p k = ∅ ∨ app p k = succ ∅
  root : Nd p ∅
  down : ∀ s k, s ∈ FinSeq (omega : V) → k ∈ dom s → Nd p s → Nd p (rst s k)
  split : ∀ s, s ∈ FinSeq (omega : V) → Nd p s → ∃ t t', (t ∈ FinSeq (omega : V) ∧ t' ∈ FinSeq (omega : V)) ∧ (Nd p t ∧ Nd p t') ∧ (s ⊆ t ∧ s ⊆ t') ∧ Apart t t'

theorem isPerf_iff : IsPerf p ↔ p ∈ Rl V ∧ (∀ k, k ∈ (omega : V) → app p k = ∅ ∨ app p k = succ ∅) ∧ Nd p ∅ ∧
    (∀ s k, s ∈ FinSeq (omega : V) → k ∈ dom s → Nd p s → Nd p (rst s k)) ∧
    ∀ s, s ∈ FinSeq (omega : V) → Nd p s → ∃ t t', (t ∈ FinSeq (omega : V) ∧ t' ∈ FinSeq (omega : V)) ∧ (Nd p t ∧ Nd p t') ∧ (s ⊆ t ∧ s ⊆ t') ∧ Apart t t' :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

@[defn] protected theorem DP.isPerf {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsPerf (f c) := DP.congr (by prove_def) fun _ => isPerf_iff

/-- The set of the branches of the tree with the characteristic function `p`. -/
noncomputable def br (p : V) : V := sep (Rl V) fun x => ∀ k, k ∈ (omega : V) → app p (encn x k) = succ ∅

@[defn] protected theorem DT.br {f : (Fin n → V) → V} (hf : DT f) : DT fun c => br (f c) := by unfold SetModel.br; prove_def

theorem mem_br : x ∈ br p ↔ x ∈ Rl V ∧ ∀ k, k ∈ (omega : V) → Nd p (rst x k) := by
  rw [br, mem_sep]
  exact and_congr_right fun hx => forall₂_congr fun k hk => by rw [Nd, cs_rst hx hk]

theorem br_subset : br p ⊆ Rl V := fun _ hx => (mem_br.1 hx).1

/-- A restriction of a real to a part of the domain of a finite sequence contained in it. -/
theorem rst_eq_rst_of_subset (hs : s ∈ FinSeq (omega : V)) (hx : x ∈ Rl V) (h : s ⊆ x) (hk : k ⊆ dom s) : rst x k = rst s k := by
  rw [← rst_rst hk, ← (eq_rst_of_subset (mem_Rl.1 hx) (mem_FinSeq_dom hs).2 h).2]

theorem rst_dom_eq_of_subset {D : V} (hs : s ∈ FinSeq (omega : V)) (hx : IsFunc x D (omega : V)) (h : s ⊆ x) : rst x (dom s) = s := (eq_rst_of_subset hx (mem_FinSeq_dom hs).2 h).2.symm

theorem cs_empty : cs (∅ : V) = ∅ := by rw [cs, dom_empty, encn_empty]

theorem dcs_empty : dcs (∅ : V) = ∅ := by
  have h := dcs_cs (empty_mem_FinSeq (omega : V))
  rwa [cs_empty] at h

/-- `k` codes a pair of incompatible extensions of the sequence with the code `q`. -/
def SpR (q k : V) : Prop := ∃ s, s ∈ FinSeq (omega : V) ∧ ∃ t, t ∈ FinSeq (omega : V) ∧ k = pr (cs s) (cs t) ∧ (dcs q ⊆ s ∧ dcs q ⊆ t) ∧ Apart s t

@[defn] protected theorem DP.spR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => SpR (f c) (g c) := by unfold SpR; prove_def

/-- `k` codes a pair of incompatible nodes of the tree `p` that extend the sequence with the code `q`. -/
def QP (p q k : V) : Prop := k ∈ (omega : V) ∧ (app p (prl k) = succ ∅ ∧ app p (prr k) = succ ∅) ∧ SpR q k

@[defn] protected theorem DP.qP {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => QP (f c) (g c) (h c) := by unfold QP; prove_def

/-- The splitting system of a perfect tree: the states are the codes of the nodes, and the successors are given by the least pair of incompatible extensions. -/
noncomputable def gP (p : V) : V := lam omega fun q => lst (QP p q)

@[defn] protected theorem DT.gP {f : (Fin n → V) → V} (hf : DT f) : DT fun c => gP (f c) := by unfold SetModel.gP; prove_def

/-- The branch of the perfect tree `p` that is given by the real `w`. -/
noncomputable def perfB (p w : V) : V := glu fun k => dcs (spB (gP p) ∅ w k)

@[defn] protected theorem DT.perfB {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => perfB (f c) (g c) := by unfold SetModel.perfB; prove_def

namespace IsPerf

variable (hp : IsPerf p)

include hp

theorem down' (hs : s ∈ FinSeq (omega : V)) (h : Nd p s) (hk : k ∈ (omega : V)) (hks : k ⊆ dom s) : Nd p (rst s k) := by
  obtain ⟨h1, h2⟩ := mem_FinSeq_dom hs
  rcases (isOrd_of_mem_omega hk).trichotomy (isOrd_of_mem_omega h1) with h3 | h3 | h3
  · exact hp.down s k hs h3 h
  · rwa [h3, h2.rst_self]
  · exact (mem_irrefl _ (hks _ h3)).elim

theorem exists_qP (hs : s ∈ FinSeq (omega : V)) (h : Nd p s) : ∃ k, k ∈ (omega : V) ∧ QP p (cs s) k := by
  obtain ⟨t, t', ⟨ht, ht'⟩, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hp.split s hs h
  have hk := pr_mem (cs_mem ht) (cs_mem ht')
  exact ⟨_, hk, hk, ⟨by rwa [prl_pr (cs_mem ht) (cs_mem ht')], by rwa [prr_pr (cs_mem ht) (cs_mem ht')]⟩, t, ht, t', ht', rfl, by rw [dcs_cs hs]; exact ⟨h3, h4⟩, h5⟩

theorem gP_spec (hs : s ∈ FinSeq (omega : V)) (h : Nd p s) : ∃ t t', (t ∈ FinSeq (omega : V) ∧ t' ∈ FinSeq (omega : V)) ∧ (prl (app (gP p) (cs s)) = cs t ∧ prr (app (gP p) (cs s)) = cs t') ∧
    (Nd p t ∧ Nd p t') ∧ (s ⊆ t ∧ s ⊆ t') ∧ Apart t t' := by
  obtain ⟨k, hk, h1⟩ := hp.exists_qP hs h
  obtain ⟨-, ⟨-, ⟨h2, h3⟩, t, ht, t', ht', h4, ⟨h5, h6⟩, h7⟩, -⟩ := lst_spec (P := QP p (cs s)) (isOrd_of_mem_omega hk) h1
  rw [gP, app_lam (cs_mem hs)]
  rw [dcs_cs hs] at h5 h6
  have h8 : prl (lst (QP p (cs s))) = cs t := by rw [h4, prl_pr (cs_mem ht) (cs_mem ht')]
  have h9 : prr (lst (QP p (cs s))) = cs t' := by rw [h4, prr_pr (cs_mem ht) (cs_mem ht')]
  exact ⟨t, t', ⟨ht, ht'⟩, ⟨h8, h9⟩, ⟨by rwa [h8] at h2, by rwa [h9] at h3⟩, ⟨h5, h6⟩, h7⟩

theorem states (hs : s ∈ FinSeq (omega : V)) (h : Nd p s) (hk : k ∈ (omega : V)) : ∀ q, q ∈ spL (gP p) (cs s) k → ∃ t, t ∈ FinSeq (omega : V) ∧ q = cs t ∧ Nd p t :=
  spL_induction (P := fun q => ∃ t, t ∈ FinSeq (omega : V) ∧ q = cs t ∧ Nd p t) ⟨s, hs, rfl, h⟩ (fun q ⟨t, ht, h1, h2⟩ => by
    obtain ⟨t', t'', ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩, -⟩ := hp.gP_spec ht h2
    rw [h1]
    exact ⟨⟨t', h3, h5, h7⟩, ⟨t'', h4, h6, h8⟩⟩) hk

/-- A perfect tree gives a splitting system above each of its nodes. -/
theorem isSpl (hs : s ∈ FinSeq (omega : V)) (h : Nd p s) : IsSpl dcs (gP p) (cs s) where
  root := cs_mem hs
  lab := by rwa [dcs_cs hs]
  step k q hk hq := by
    obtain ⟨t, ht, rfl, h1⟩ := hp.states hs h hk q hq
    obtain ⟨t', t'', ⟨h3, h4⟩, ⟨h5, h6⟩, -, ⟨h7, h8⟩, h9⟩ := hp.gP_spec ht h1
    rw [h5, h6, dcs_cs ht, dcs_cs h3, dcs_cs h4]
    exact ⟨⟨h3, h4⟩, ⟨h7, h8⟩, h9⟩

theorem glu_mem_br (hs : s ∈ FinSeq (omega : V)) (h : Nd p s) : glu (fun k => dcs (spB (gP p) (cs s) w k)) ∈ br p ∧ s ⊆ glu fun k => dcs (spB (gP p) (cs s) w k) := by
  have hS := hp.isSpl hs h
  obtain ⟨h1, h2⟩ := hS.glu_spec (w := w) (by prove_def)
  refine ⟨mem_br.2 ⟨h1, fun k hk => ?_⟩, ?_⟩
  · have h3 := spB_mem_spL (g := gP p) (a := cs s) (w := w) hk
    obtain ⟨h4, h5⟩ := hS.lab_mem (by prove_def) hk _ h3
    obtain ⟨t, ht, h6, h7⟩ := hp.states hs h hk _ h3
    rw [rst_eq_rst_of_subset h4 h1 (h2 k hk) h5]
    rw [h6, dcs_cs ht] at h5 ⊢
    exact hp.down' ht h7 hk h5
  · have h3 := h2 ∅ empty_mem_omega
    rwa [spB_empty, dcs_cs hs] at h3

/-- Every node of a perfect tree is on a branch. -/
theorem exists_br (hs : s ∈ FinSeq (omega : V)) (h : Nd p s) : ∃ x, x ∈ br p ∧ s ⊆ x := ⟨_, hp.glu_mem_br (w := ∅) hs h⟩

/-- For a perfect tree `p` the inclusion of the sets of nodes is the inclusion of the sets of branches. -/
theorem br_subset_iff {q : V} : br p ⊆ br q ↔ ∀ s, s ∈ FinSeq (omega : V) → Nd p s → Nd q s := by
  constructor
  · intro h s hs h1
    obtain ⟨x, hx, h2⟩ := hp.exists_br hs h1
    have h3 := (mem_br.1 (h x hx)).2 _ (mem_FinSeq_dom hs).1
    rwa [rst_dom_eq_of_subset hs (mem_Rl.1 (br_subset x hx)) h2] at h3
  · intro h x hx
    obtain ⟨h1, h2⟩ := mem_br.1 hx
    exact mem_br.2 ⟨h1, fun k hk => h _ (rst_mem_FinSeq_Rl h1 hk).1 (h2 k hk)⟩

theorem isSpl₀ : IsSpl dcs (gP p) ∅ := cs_empty (V := V) ▸ hp.isSpl (empty_mem_FinSeq _) hp.root

theorem perfB_mem : perfB p w ∈ br p := by
  have h := (hp.glu_mem_br (w := w) (empty_mem_FinSeq _) hp.root).1
  rwa [cs_empty] at h

theorem state_subset (hk : k ∈ (omega : V)) : dcs (spB (gP p) ∅ w k) ⊆ perfB p w := (hp.isSpl₀.glu_spec (w := w) (by prove_def)).2 k hk

/-- The branch determines the states. -/
theorem state_eq (hk : k ∈ (omega : V)) (hq : q ∈ spL (gP p) ∅ k) (h : dcs q ⊆ perfB p w) : q = spB (gP p) ∅ w k :=
  hp.isSpl₀.eq_of_subset (by prove_def) (mem_Rl.1 (br_subset _ (hp.perfB_mem (w := w)))) hk hq (spB_mem_spL hk) h (hp.state_subset hk)

theorem perfB_inj (hw : w ∈ Rl V) (hw' : w' ∈ Rl V) (h : perfB p w = perfB p w') : w = w' := by
  have h1 : ∀ k, k ∈ (omega : V) → spB (gP p) ∅ w k = spB (gP p) ∅ w' k := fun k hk => hp.state_eq hk (spB_mem_spL hk) (h ▸ hp.state_subset hk)
  exact eq_of_bt hw hw' fun i hi => by rw [hp.isSpl₀.bt_iff hi, hp.isSpl₀.bt_iff hi, h1 i hi, h1 _ (succ_mem_omega hi)]

end IsPerf

end Perfect

end SetModel
