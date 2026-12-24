module

public import UltimateL.Basic.UniversallyBaire.Defs
public import UltimateL.Basic.Determinacy.Games
public import UltimateL.Basic.Determinacy.SequenceRecursion

/-!
# Flip sets

A set of reals `S` such that the change of one digit from `0` to `1` always changes the membership in `S` does not have the property of Baire. So it is not universally Baire
(`IsUB.false_of_flip`).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-! ### The space of the reals -/

/-- The set of the open sets of reals. -/
noncomputable def opR (V : Type u) [L.Structure V] [IsZF V] : V := sep (power (Rl V)) IsOpenR

theorem mem_opR {O : V} : O ∈ opR V ↔ IsOpenR O := by rw [opR, mem_sep, mem_power]; exact and_iff_right_of_imp fun h => h.1

theorem isTop_opR : IsTop (Rl V) (opR V) := by
  refine ⟨fun U hU => (mem_opR.1 hU).1, mem_opR.2 ⟨Subset.refl _, fun _ _ => ⟨∅, empty_mem_omega, fun _ hy _ => hy⟩⟩, fun U W hU hW => mem_opR.2 ⟨fun x hx => ?_, fun x hx => ?_⟩,
    fun S hS => mem_opR.2 ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · exact (mem_opR.1 hU).1 x (mem_inter.1 hx).1
  · obtain ⟨h1, h2⟩ := mem_inter.1 hx
    obtain ⟨n, hn, h3⟩ := (mem_opR.1 hU).2 x h1
    obtain ⟨m, hm, h4⟩ := (mem_opR.1 hW).2 x h2
    obtain ⟨N, hN, hnN, hmN⟩ := exists_omega_max hn hm
    refine ⟨N, hN, fun y hy h => mem_inter.2 ⟨h3 y hy ?_, h4 y hy ?_⟩⟩
    · rw [← rst_rst hnN, h, rst_rst hnN]
    · rw [← rst_rst ((isOrd_of_mem_omega hN).1 m hmN), h, rst_rst ((isOrd_of_mem_omega hN).1 m hmN)]
  · obtain ⟨O, hO, hx⟩ := mem_sUnion.1 hx
    exact (mem_opR.1 (hS O hO)).1 x hx
  · obtain ⟨O, hO, hx⟩ := mem_sUnion.1 hx
    obtain ⟨n, hn, h⟩ := (mem_opR.1 (hS O hO)).2 x hx
    exact ⟨n, hn, fun y hy h' => mem_sUnion.2 ⟨O, hO, h y hy h'⟩⟩

/-- The basic open set of the reals that extend `s`. -/
noncomputable def nb (s : V) : V := sep (Rl V) fun x => rst x (dom s) = s

@[defn] protected theorem DT.nb {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => nb (f c) := by unfold SetModel.nb; prove_def

theorem mem_nb {s x : V} : x ∈ nb s ↔ IsFunc x omega omega ∧ rst x (dom s) = s := by rw [nb, mem_sep, mem_Rl]

theorem nb_mem_opR {s : V} (hs : s ∈ FinSeq (omega : V)) : nb s ∈ opR V :=
  mem_opR.2 ⟨fun _ hx => mem_Rl.2 (mem_nb.1 hx).1, fun _ hx => ⟨dom s, (mem_FinSeq_dom hs).1, fun _ hy h => mem_nb.2 ⟨mem_Rl.1 hy, h.trans (mem_nb.1 hx).2⟩⟩⟩

open Classical in
/-- The extension of a finite sequence of natural numbers by zeros. -/
noncomputable def pad (s : V) : V := lam omega fun k => if k ∈ dom s then app s k else ∅

open Classical in
@[defn] protected theorem DT.pad {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => pad (f c) := by
  unfold SetModel.pad
  exact .lam (by prove_def) (.ite (by prove_def) (by prove_def) (by prove_def))

theorem pad_mem_nb {s : V} (hs : s ∈ FinSeq (omega : V)) : pad s ∈ nb s := by
  classical
  obtain ⟨hn, hsf⟩ := mem_FinSeq_dom hs
  have hd : ∀ k, k ∈ (omega : V) → app (pad s) k = if k ∈ dom s then app s k else ∅ := fun k hk => app_lam hk
  have hf : IsFunc (pad s) omega (omega : V) := IsFn.isFunc (isFn_lam _) fun k hk => by
    change app (pad s) k ∈ omega
    rw [hd k hk]
    split
    · exact hsf.app_mem ‹_›
    · exact empty_mem_omega
  refine mem_nb.2 ⟨hf, (hf.rst (mem_omega_subset hn)).ext hsf fun k hk => ?_⟩
  rw [hf.app_rst (mem_omega_subset hn) hk, hd k (mem_omega_subset hn k hk), ite_eq_left hk]

/-- Every finite sequence is extended by a real. -/
theorem exists_mem_nb {s : V} (hs : s ∈ FinSeq (omega : V)) : ∃ x, x ∈ nb s := ⟨_, pad_mem_nb hs⟩

/-- A nowhere dense set of reals is avoided by all reals that extend a suitable longer sequence. -/
theorem exists_avoid_nb {N t : V} (hN : IsNwd (opR V) N) (ht : t ∈ FinSeq (omega : V)) :
    ∃ t', t' ∈ FinSeq (omega : V) ∧ dom t ∈ dom t' ∧ rst t' (dom t) = t ∧ ∀ z, z ∈ nb t' → z ∉ N := by
  obtain ⟨W, hW, ⟨x, hx⟩, hWt, h1⟩ := hN _ (nb_mem_opR ht) (exists_mem_nb ht)
  obtain ⟨m, hm, h2⟩ := (mem_opR.1 hW).2 x hx
  obtain ⟨hxf, hxt⟩ := mem_nb.1 (hWt x hx)
  have hn := (mem_FinSeq_dom ht).1
  obtain ⟨M, hM, hmM, hnM⟩ := exists_omega_max hm hn
  have hd : dom (rst x M) = M := (hxf.rst (mem_omega_subset hM)).dom_eq
  refine ⟨rst x M, mem_FinSeq.2 ⟨M, hM, hxf.rst (mem_omega_subset hM)⟩, by rwa [hd], ?_, fun z hz => ?_⟩
  · rw [rst_rst ((isOrd_of_mem_omega hM).1 _ hnM), hxt]
  · obtain ⟨hzf, hz⟩ := mem_nb.1 hz
    rw [hd] at hz
    exact h1 z (h2 z (mem_Rl.2 hzf) (by rw [← rst_rst hmM, hz, rst_rst hmM]))

/-- A sequence of finite sequences, each a proper extension of the one before, has a common extension. -/
theorem exists_union {f M : V} (hf : IsFunc f omega (FinSeq M)) (h : ∀ i, i ∈ (omega : V) → dom (app f i) ∈ dom (app f (succ i)) ∧ rst (app f (succ i)) (dom (app f i)) = app f i) :
    ∃ z, IsFunc z omega M ∧ ∀ i, i ∈ (omega : V) → rst z (dom (app f i)) = app f i := by
  have hd := fun i (hi : i ∈ (omega : V)) => mem_FinSeq_dom (hf.app_mem hi)
  have h1 : ∀ i, i ∈ (omega : V) → i ⊆ dom (app f i) := fun i hi => by
    refine omega_induction (P := fun i => i ⊆ dom (app f i)) (by prove_def) (fun z hz => (notMem_empty z hz).elim) (fun i hi ih => ?_) hi
    have h2 := isOrd_of_mem_omega (hd _ (succ_mem_omega hi)).1
    intro z hz
    rcases mem_succ.1 hz with h3 | rfl
    · exact h2.1 _ (h i hi).1 z (ih z h3)
    · rcases ((isOrd_of_mem_omega hi).subset_iff (isOrd_of_mem_omega (hd _ hi).1)).1 ih with h4 | h4
      · exact h2.1 _ (h _ hi).1 _ h4
      · rw [show z = dom (app f z) from h4]
        have h5 := (h _ hi).1
        rw [← h4] at h5 ⊢; exact h5
  have h2 : ∀ j, j ∈ (omega : V) → ∀ i, i ∈ j → dom (app f i) ⊆ dom (app f j) ∧ rst (app f j) (dom (app f i)) = app f i := fun j hj => by
    refine omega_induction (P := fun j => ∀ i, i ∈ j → dom (app f i) ⊆ dom (app f j) ∧ rst (app f j) (dom (app f i)) = app f i) (by prove_def)
      (fun i hi => (notMem_empty i hi).elim) (fun j hj ih i hi => ?_) hj
    have h3 := (isOrd_of_mem_omega (hd _ (succ_mem_omega hj)).1).1 _ (h j hj).1
    rcases mem_succ.1 hi with h4 | rfl
    · obtain ⟨h5, h6⟩ := ih i h4
      exact ⟨fun z hz => h3 z (h5 z hz), by rw [← rst_rst h5, (h j hj).2, h6]⟩
    · exact ⟨h3, (h i hj).2⟩
  have h3 : ∀ i j k, i ∈ (omega : V) → j ∈ (omega : V) → k ∈ dom (app f i) → k ∈ dom (app f j) → app (app f i) k = app (app f j) k := by
    have key : ∀ i j k, i ∈ (omega : V) → j ∈ (omega : V) → i ∈ j → k ∈ dom (app f i) → app (app f i) k = app (app f j) k := fun i j k _ hj hij hk => by
      obtain ⟨h4, h5⟩ := h2 j hj i hij
      have h6 := (hd j hj).2.app_rst h4 hk
      rwa [h5] at h6
    intro i j k hi hj hki hkj
    rcases (isOrd_of_mem_omega hi).trichotomy (isOrd_of_mem_omega hj) with h4 | rfl | h4
    · exact key i j k hi hj h4 hki
    · rfl
    · exact (key j i k hj hi h4 hkj).symm
  have h4 : ∀ k, k ∈ (omega : V) → k ∈ dom (app f (succ k)) := fun k hk => h1 _ (succ_mem_omega hk) k (by simp)
  have hz : IsFunc (lam omega fun k => app (app f (succ k)) k) omega M := (isFn_lam _).isFunc fun k hk => by
    rw [app_lam hk]; exact (hd _ (succ_mem_omega hk)).2.app_mem (h4 k hk)
  refine ⟨_, hz, fun i hi => ?_⟩
  have h5 := mem_omega_subset (hd i hi).1
  refine (hz.rst h5).ext (hd i hi).2 fun k hk => ?_
  rw [hz.app_rst h5 hk, app_lam (h5 k hk)]
  exact h3 _ _ _ (succ_mem_omega (h5 k hk)) hi (h4 k (h5 k hk)) hk

/-! ### The change of a digit -/

open Classical in
/-- The digit `d` with `0` and `1` exchanged. -/
noncomputable def swp (d : V) : V := if d = ∅ then succ ∅ else if d = succ ∅ then ∅ else d

open Classical in
@[defn] protected theorem DT.swp {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => swp (f c) := by
  unfold SetModel.swp
  exact .ite (by prove_def) (by prove_def) (.ite (by prove_def) (by prove_def) hf)

theorem succ_empty_ne : succ (∅ : V) ≠ ∅ := fun h => by
  have h1 : (∅ : V) ∈ succ ∅ := mem_succ.2 (.inr rfl)
  rw [h] at h1; exact notMem_empty _ h1

theorem swp_empty : swp (∅ : V) = succ ∅ := by simp [swp]
theorem swp_one : swp (succ ∅ : V) = ∅ := by simp [swp, succ_empty_ne]

theorem swp_swp (d : V) : swp (swp d) = d := by
  by_cases h : d = ∅
  · rw [h, swp_empty, swp_one]
  · by_cases h1 : d = succ ∅
    · rw [h1, swp_one, swp_empty]
    · simp [swp, h, h1]

theorem swp_mem {d : V} (hd : d ∈ (omega : V)) : swp d ∈ (omega : V) := by
  by_cases h : d = ∅
  · rw [h, swp_empty]; exact succ_mem_omega empty_mem_omega
  · by_cases h1 : d = succ ∅
    · rw [h1, swp_one]; exact empty_mem_omega
    · simpa [swp, h, h1] using hd

open Classical in
/-- The sequence `s` with `0` and `1` exchanged at the digit `n`. -/
noncomputable def flp (n s : V) : V := lam (dom s) fun i => if i = n then swp (app s i) else app s i

open Classical in
@[defn] protected theorem DT.flp {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => flp (f c) (g c) := by
  unfold SetModel.flp
  exact .lam (by prove_def) (.ite (by prove_def) (by prove_def) (by prove_def))

open Classical in
theorem app_flp {n s i : V} (hi : i ∈ dom s) : app (flp n s) i = if i = n then swp (app s i) else app s i := by
  have : DT fun c : Fin 1 → V => if c 0 = n then swp (app s (c 0)) else app s (c 0) := .ite (by prove_def) (by prove_def) (by prove_def)
  exact app_lam (hF := this) hi

theorem app_flp_self {n s : V} (hi : n ∈ dom s) : app (flp n s) n = swp (app s n) := by rw [app_flp hi, ite_eq_left rfl]
theorem app_flp_ne {n s i : V} (hi : i ∈ dom s) (h : i ≠ n) : app (flp n s) i = app s i := by rw [app_flp hi, ite_eq_right h]

theorem isFunc_flp {n s m : V} (hs : IsFunc s m omega) : IsFunc (flp n s) m omega := by
  have h1 : IsFn (flp n s) m := by
    classical
    have h2 : IsFn (flp n s) (dom s) := isFn_lam _ (.ite (by prove_def) (by prove_def) (by prove_def))
    rwa [hs.dom_eq] at h2
  refine h1.isFunc fun i hi => ?_
  have hi' : i ∈ dom s := by rwa [hs.dom_eq]
  by_cases h : i = n
  · subst h; rw [app_flp_self hi']; exact swp_mem (hs.app_mem hi)
  · rw [app_flp_ne hi' h]; exact hs.app_mem hi

theorem flp_flp {n s m : V} (hs : IsFunc s m omega) : flp n (flp n s) = s := by
  have h1 := isFunc_flp (n := n) hs
  refine (isFunc_flp h1).ext hs fun i hi => ?_
  have hi1 : i ∈ dom s := by rwa [hs.dom_eq]
  have hi2 : i ∈ dom (flp n s) := by rwa [h1.dom_eq]
  by_cases h : i = n
  · subst h; rw [app_flp_self hi2, app_flp_self hi1, swp_swp]
  · rw [app_flp_ne hi2 h, app_flp_ne hi1 h]

theorem rst_flp {n s m k : V} (hs : IsFunc s m omega) (hk : k ⊆ m) : rst (flp n s) k = flp n (rst s k) := by
  have h1 := isFunc_flp (n := n) hs
  have h2 := hs.rst hk
  refine (h1.rst hk).ext (isFunc_flp h2) fun i hi => ?_
  have hi1 : i ∈ dom s := by rw [hs.dom_eq]; exact hk i hi
  have hi2 : i ∈ dom (rst s k) := by rwa [h2.dom_eq]
  rw [h1.app_rst hk hi]
  by_cases h : i = n
  · subst h; rw [app_flp_self hi1, app_flp_self hi2, hs.app_rst hk hi]
  · rw [app_flp_ne hi1 h, app_flp_ne hi2 h, hs.app_rst hk hi]

theorem flp_mem_FinSeq {n s : V} (hs : s ∈ FinSeq (omega : V)) : flp n s ∈ FinSeq (omega : V) ∧ dom (flp n s) = dom s := by
  obtain ⟨h1, h2⟩ := mem_FinSeq_dom hs
  exact ⟨mem_FinSeq.2 ⟨_, h1, isFunc_flp h2⟩, (isFunc_flp h2).dom_eq⟩

theorem flp_mem_nb {n s z : V} (hs : s ∈ FinSeq (omega : V)) (hz : z ∈ nb s) : flp n z ∈ nb (flp n s) := by
  obtain ⟨h1, h2⟩ := mem_nb.1 hz
  refine mem_nb.2 ⟨isFunc_flp h1, ?_⟩
  rw [(flp_mem_FinSeq hs).2, rst_flp h1 (mem_omega_subset (mem_FinSeq_dom hs).1), h2]

/-- Countably many nowhere dense sets are avoided by a real together with its change at the digit `n`. -/
theorem exists_avoid_flp {N n t : V} (hN : ∀ k, k ∈ (omega : V) → IsNwd (opR V) (app N k)) (ht : t ∈ FinSeq (omega : V)) :
    ∃ z, z ∈ nb t ∧ ∀ k, k ∈ (omega : V) → z ∉ app N k ∧ flp n z ∉ app N k := by
  obtain ⟨f, hf, hf0, h⟩ := exists_dc_of_leC_ord isOrd_omega (FinSeq_leC (.refl _)) (S := FinSeq (omega : V)) (R := fun k t t' => dom t ∈ dom t' ∧ rst t' (dom t) = t ∧ ∀ z, z ∈ nb t' → z ∉ app N k ∧ flp n z ∉ app N k)
    (by prove_def) ht fun k hk t ht => by
      obtain ⟨t₁, h1, h2, h3, h4⟩ := exists_avoid_nb (hN k hk) ht
      obtain ⟨h1', hd1⟩ := flp_mem_FinSeq (n := n) h1
      obtain ⟨t₂, h5, h6, h7, h8⟩ := exists_avoid_nb (hN k hk) h1'
      obtain ⟨h5', hd2⟩ := flp_mem_FinSeq (n := n) h5
      rw [hd1] at h6 h7
      have ho := (isOrd_of_mem_omega (mem_FinSeq_dom h5).1).1 _ h6
      have h9 : rst (flp n t₂) (dom t₁) = t₁ := by rw [rst_flp (mem_FinSeq_dom h5).2 ho, h7, flp_flp (mem_FinSeq_dom h1).2]
      refine ⟨flp n t₂, h5', ?_, ?_, fun z hz => ⟨?_, ?_⟩⟩
      · rw [hd2]; exact ho _ h2
      · rw [← rst_rst ((isOrd_of_mem_omega (mem_FinSeq_dom h1).1).1 _ h2), h9, h3]
      · obtain ⟨hz1, hz2⟩ := mem_nb.1 hz
        rw [hd2] at hz2
        exact h4 z (mem_nb.2 ⟨hz1, by rw [← rst_rst ho, hz2, h9]⟩)
      · have := flp_mem_nb (n := n) h5' hz
        rw [flp_flp (mem_FinSeq_dom h5).2] at this
        exact h8 _ this
  obtain ⟨z, hz, h1⟩ := exists_union hf fun i hi => ⟨(h i hi).1, (h i hi).2.1⟩
  refine ⟨z, mem_nb.2 ⟨hz, by have := h1 ∅ empty_mem_omega; rwa [hf0] at this⟩, fun k hk => ?_⟩
  exact (h k hk).2.2 z (mem_nb.2 ⟨hz, h1 _ (succ_mem_omega hk)⟩)

/-- **There is no universally Baire flip set.** -/
theorem IsUB.false_of_flip {S : V} (hS : IsUB S)
    (h : ∀ n, n ∈ (omega : V) → ∀ z, IsFunc z omega omega → app z n = ∅ → (z ∈ S ↔ flp n z ∉ S)) : False := by
  have hid : ∀ x, x ∈ Rl V → app (lam (Rl V) fun x => x) x = x := fun x hx => app_lam hx
  have hpre : ∀ O, O ⊆ Rl V → SetModel.pre (Rl V) (lam (Rl V) fun x => x) O = O := fun O hO => SetModel.ext fun x => by
    rw [mem_pre]
    exact ⟨fun ⟨h1, h2⟩ => hid x h1 ▸ h2, fun h1 => ⟨hO x h1, (hid x (hO x h1)).symm ▸ h1⟩⟩
  obtain ⟨U, hU, N, -, hN, h1⟩ := hS.2 _ _ (lam (Rl V) fun x => x) isTop_opR ⟨(isFn_lam _).isFunc fun x hx => by rw [hid x hx]; exact hx, fun O hO => by
    rw [hpre O hO.1]; exact mem_opR.2 hO⟩
  rw [hpre S hS.1] at h1
  -- a basic open set that is contained in `U` or disjoint from it
  obtain ⟨s, hs, b, hb⟩ : ∃ s, s ∈ FinSeq (omega : V) ∧ ∃ b : Prop, ∀ x, x ∈ nb s → (x ∈ U ↔ b) := by
    by_cases hU0 : ∃ x, x ∈ U
    · obtain ⟨x, hx⟩ := hU0
      obtain ⟨n, hn, h2⟩ := (mem_opR.1 hU).2 x hx
      have hxf := mem_Rl.1 ((mem_opR.1 hU).1 x hx)
      refine ⟨_, hxf.rst_mem_FinSeq hn, True, fun y hy => iff_true_intro ?_⟩
      obtain ⟨hyf, hy⟩ := mem_nb.1 hy
      rw [(hxf.rst (mem_omega_subset hn)).dom_eq] at hy
      exact h2 y (mem_Rl.2 hyf) hy
    · exact ⟨∅, empty_mem_FinSeq _, False, fun x _ => iff_false_intro fun hx => hU0 ⟨x, hx⟩⟩
  obtain ⟨hn, hsf⟩ := mem_FinSeq_dom hs
  have hs0 := snoc_mem_FinSeq hs (empty_mem_omega (V := V))
  obtain ⟨z, hz, h2⟩ := exists_avoid_flp (n := dom s) hN hs0
  obtain ⟨hzf, hz⟩ := mem_nb.1 hz
  have hd : dom (snoc s ∅) = succ (dom s) := (isFunc_snoc hsf (empty_mem_omega (V := V))).dom_eq
  rw [hd] at hz
  have hsub : dom s ⊆ succ (dom s) := fun x hx => mem_succ.2 (.inl hx)
  have hzs : rst z (dom s) = s := by rw [← rst_rst hsub, hz, hsf.rst_snoc empty_mem_omega]
  have hz0 : app z (dom s) = ∅ := by
    rw [← hzf.app_rst (mem_omega_subset (succ_mem_omega hn)) (mem_succ.2 (.inr rfl)), hz, app_snoc_last hsf (empty_mem_omega (V := V))]
  have hz1 : flp (dom s) z ∈ nb s := by
    refine mem_nb.2 ⟨isFunc_flp hzf, ?_⟩
    rw [rst_flp hzf (mem_omega_subset hn), hzs]
    refine (isFunc_flp hsf).ext hsf fun i hi => app_flp_ne hi ?_
    rintro rfl; exact mem_irrefl _ hi
  have h3 := h1 z (mem_Rl.2 hzf) fun k hk => (h2 k hk).1
  have h4 := h1 _ (mem_Rl.2 (isFunc_flp hzf)) fun k hk => (h2 k hk).2
  have h5 := h _ hn z hzf hz0
  rw [hb _ (mem_nb.2 ⟨hzf, hzs⟩)] at h3
  rw [hb _ hz1] at h4
  tauto

end ZF

end SetModel
