module

public import UltimateL.Basic.Determinacy.HomogeneousUB
public import UltimateL.Basic.Determinacy.Interleaving
public import UltimateL.Basic.UniversallyBaire.RealQuantifiers
public import UltimateL.Basic.UniversallyBaire.Flip

/-!
# The Wadge lemma for universally Baire sets

In the Wadge game for the sets of reals `A` and `B` two players choose reals `x` and `y` digit by digit, and the second wins if `x ∈ A ↔ y ∈ B`. A play is one real `w`, with
`x = evn w` and `y = odd w`. If there are arbitrarily large Woodin cardinals and `A`, `B` are universally Baire, the game is determined, so `A` is a continuous preimage of `B`
or `B` is a continuous preimage of the complement of `A` (`IsUB.wadge`).

## Reference

* W. W. Wadge, *Reducibility and determinateness on the Baire space*, 1983.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-! ### Plays -/

/-- A rule for the next move determines a play. -/
theorem exists_play {M : V} (F : V → V) (hF : DT fun c : Fin 1 → V => F (c 0)) (h : ∀ s, s ∈ FinSeq M → F s ∈ M) :
    ∃ w, IsFunc w omega M ∧ ∀ n, n ∈ (omega : V) → app w n = F (rst w n) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨c, hc0, hcs⟩ : ∃ c : V, app c ∅ = ∅ ∧ ∀ i, i ∈ (omega : V) → app c (succ i) = snoc (app c i) (F (app c i)) := by
    refine ⟨lam omega fun i => natRec ∅ (fun _ s => snoc s (F s)) i, ?_, fun i hi => ?_⟩
    · rw [app_lam empty_mem_omega]; exact natRec_empty (by prove_def)
    · rw [app_lam (succ_mem_omega hi), app_lam hi]; exact natRec_succ (H := fun _ s => snoc s (F s)) (by prove_def) hi
  have h1 : ∀ i, i ∈ (omega : V) → IsFunc (app c i) i M := fun i hi => by
    refine omega_induction (P := fun i => IsFunc (app c i) i M) (by prove_def) ?_ (fun i hi ih => ?_) hi
    · rw [hc0]; exact ⟨fun z hz => (notMem_empty z hz).elim, fun z hz => (notMem_empty z hz).elim⟩
    · rw [hcs i hi]; exact isFunc_snoc ih (h _ (mem_FinSeq.2 ⟨i, hi, ih⟩))
  obtain ⟨w, hw, h2, -⟩ := exists_glue (c := c) (Y := M) fun i hi => by
    have h3 := (h1 i hi).dom_eq
    have h4 := (h1 _ (succ_mem_omega hi)).dom_eq
    refine ⟨by rwa [h3], by rw [h3]; exact h1 i hi, by rw [h3, h4], ?_⟩
    rw [h3, hcs i hi]; exact ((h1 i hi).rst_snoc (h _ (mem_FinSeq.2 ⟨i, hi, h1 i hi⟩))).symm
  have h3 : ∀ i, i ∈ (omega : V) → app c i = rst w i := fun i hi => by have := h2 i hi; rwa [(h1 i hi).dom_eq] at this
  refine ⟨w, hw, fun n hn => ?_⟩
  have h4 := h3 _ (succ_mem_omega hn)
  rw [hcs n hn, h3 n hn] at h4
  have hs := hw.rst (mem_omega_subset hn)
  have h5 := app_snoc_last hs (h _ (hw.rst_mem_FinSeq hn))
  rw [h4, hw.app_rst (mem_omega_subset (succ_mem_omega hn)) (by simp)] at h5
  exact h5

/-- A play in which one player follows `σ` at the moves of `E` and the other plays the digits of `x`. -/
theorem exists_against {σ E x : V} (hσ : IsFunc σ (FinSeq omega) omega) (hx : IsFunc x omega omega) :
    ∃ w, IsFunc w omega (omega : V) ∧ Follows σ E w ∧ ∀ n, n ∈ (omega : V) → n ∉ E → app w n = app x n := by
  classical
  obtain ⟨w, hw, h⟩ := exists_play (M := (omega : V)) (fun s => if dom s ∈ E then app σ s else app x (dom s)) (.ite (by prove_def) (by prove_def) (by prove_def))
    fun s hs => by
      split
      · exact hσ.app_mem hs
      · exact hx.app_mem (mem_FinSeq_dom hs).1
  have hd : ∀ n, n ∈ (omega : V) → dom (rst w n) = n := fun n hn => (hw.rst (mem_omega_subset hn)).dom_eq
  exact ⟨w, hw, fun n hn hE => by rw [h n hn, hd n hn, ite_eq_left hE], fun n hn hE => by rw [h n hn, hd n hn, ite_eq_right hE]⟩

/-- Two plays that follow `σ` at the moves of `E` agree as long as the other moves agree. -/
theorem Follows.rst_eq {σ E w w' N : V} (h : Follows σ E w) (h' : Follows σ E w') (hw : IsFunc w omega omega) (hw' : IsFunc w' omega omega) (hN : N ∈ (omega : V))
    (hag : ∀ n, n ∈ N → n ∉ E → app w n = app w' n) : rst w N = rst w' N := by
  have key : ∀ K, K ∈ (omega : V) → K ⊆ N → rst w K = rst w' K := fun K hK => by
    refine omega_induction (P := fun K => K ⊆ N → rst w K = rst w' K) (by prove_def) (fun _ => by rw [rst_empty, rst_empty]) (fun K hK ih hKN => ?_) hK
    have h1 := ih fun z hz => hKN z (mem_succ.2 (.inl hz))
    rw [← hw.snoc_rst hK, ← hw'.snoc_rst hK, h1]
    congr 1
    by_cases hE : K ∈ E
    · rw [h K hK hE, h' K hK hE, h1]
    · exact hag K (hKN K (by simp)) hE
  exact key N hN (Subset.refl N)

theorem mem_of_dbl_mem {k n : V} (hk : k ∈ (omega : V)) (hn : n ∈ (omega : V)) (h : dbl k ∈ dbl n) : k ∈ n := by
  rcases (isOrd_of_mem_omega hk).mem_or_subset (isOrd_of_mem_omega hn) with h1 | h1
  · exact h1
  · rcases ((isOrd_of_mem_omega hn).subset_iff (isOrd_of_mem_omega hk)).1 h1 with h2 | rfl
    · exact (mem_irrefl _ ((isOrd_of_mem_omega (dbl_mem hk)).1 _ (dbl_lt' hk h2) _ h)).elim
    · exact (mem_irrefl _ h).elim

/-- `a` lists one half of the numbers: `a` is `k ↦ 2k` or `k ↦ 2k + 1`. -/
structure IsHalf (a : V → V) : Prop where
  dt : DT fun c : Fin 1 → V => a (c 0)
  mem : ∀ k, k ∈ (omega : V) → a k ∈ (omega : V)
  lt : ∀ k n, k ∈ (omega : V) → n ∈ (omega : V) → (a k ∈ dbl n ↔ k ∈ n)
  extend : ∀ x : V, IsFunc x omega omega → ∃ x', IsFunc x' omega (omega : V) ∧ ∀ k, k ∈ (omega : V) → app x' (a k) = app x k

/-- The half of the real `w` that `a` lists. -/
noncomputable def hlf (a : V → V) (w : V) : V := lam omega fun k => app w (a k)

theorem IsHalf.dt_hlf {a : V → V} (ha : IsHalf a) {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => hlf a (f c) := by
  have ha' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => a (f c) := fun hf => ha.dt.subst (t := fun _ => _) fun _ => hf
  unfold hlf; prove_def

theorem IsHalf.isFunc {a : V → V} (ha : IsHalf a) {w : V} (hw : IsFunc w omega omega) : IsFunc (hlf a w) omega omega := by
  have ha' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => a (f c) := fun hf => ha.dt.subst (t := fun _ => _) fun _ => hf
  exact (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hw.app_mem (ha.mem k hk)

theorem IsHalf.app_hlf {a : V → V} (ha : IsHalf a) {w k : V} (hk : k ∈ (omega : V)) : app (hlf a w) k = app w (a k) := by
  have ha' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => a (f c) := fun hf => ha.dt.subst (t := fun _ => _) fun _ => hf
  exact app_lam hk

/-- The halves of a real are continuous functions of it. -/
theorem IsHalf.isCts {a : V → V} (ha : IsHalf a) : IsCts (lam (Rl V) fun w => hlf a w) := by
  have ha' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => hlf a (f c) := ha.dt_hlf
  have hf : ∀ x, x ∈ Rl V → app (lam (Rl V) fun w => hlf a w) x = hlf a x := fun x hx => app_lam hx
  refine ⟨(isFn_lam _).isFunc fun x hx => by rw [hf x hx]; exact mem_Rl.2 (ha.isFunc (mem_Rl.1 hx)), fun O hO => ⟨fun x hx => (mem_pre.1 hx).1, fun x hx => ?_⟩⟩
  obtain ⟨hx, hxO⟩ := mem_pre.1 hx
  rw [hf x hx] at hxO
  obtain ⟨n, hn, h2⟩ := hO.2 _ hxO
  have hnω := mem_omega_subset hn
  have hNω := mem_omega_subset (dbl_mem hn)
  refine ⟨dbl n, dbl_mem hn, fun y hy hyx => mem_pre.2 ⟨hy, ?_⟩⟩
  rw [hf y hy]
  have hx' := mem_Rl.1 hx
  have hy' := mem_Rl.1 hy
  refine h2 _ (mem_Rl.2 (ha.isFunc hy')) (((ha.isFunc hy').rst hnω).ext ((ha.isFunc hx').rst hnω) fun k hk => ?_)
  have hak := (ha.lt k n (hnω k hk) hn).2 hk
  rw [(ha.isFunc hy').app_rst hnω hk, (ha.isFunc hx').app_rst hnω hk, ha.app_hlf (hnω k hk), ha.app_hlf (hnω k hk), ← hy'.app_rst hNω hak, hyx, hx'.app_rst hNω hak]

/-- `f` is a contraction of the reals: the first `k` digits of `x` determine the first `k + 1` digits of `f x`. -/
def IsContr (f : V) : Prop := IsFunc f (Rl V) (Rl V) ∧ ∀ x y k, x ∈ Rl V → y ∈ Rl V → k ∈ (omega : V) → rst x k = rst y k → rst (app f x) (succ k) = rst (app f y) (succ k)

@[defn] protected theorem DP.isContr {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsContr (f c) := by unfold SetModel.IsContr; prove_def

theorem IsContr.isCts {f : V} (hf : IsContr f) : IsCts f := by
  refine ⟨hf.1, fun O hO => ⟨fun x hx => (mem_pre.1 hx).1, fun x hx => ?_⟩⟩
  obtain ⟨hx, hxO⟩ := mem_pre.1 hx
  obtain ⟨n, hn, h⟩ := hO.2 _ hxO
  have hs : n ⊆ succ n := fun z hz => mem_succ.2 (.inl hz)
  exact ⟨n, hn, fun y hy hyx => mem_pre.2 ⟨hy, h _ (hf.1.app_mem hy) (by rw [← rst_rst hs, hf.2 y x n hy hx hn hyx, rst_rst hs])⟩⟩

/-! ### The Wadge game -/

theorem isHalf_dbl : IsHalf (dbl : V → V) where
  dt := by prove_def
  mem _ hk := dbl_mem hk
  lt _ _ hk hn := ⟨mem_of_dbl_mem hk hn, fun h => dbl_lt' hn h⟩
  extend x hx := by
    obtain ⟨w, hw, h1, -⟩ := exists_pairR hx hx
    exact ⟨w, hw, fun k hk => by rw [← h1, evn, app_lam hk]⟩

theorem isHalf_succ_dbl : IsHalf (fun k : V => succ (dbl k)) where
  dt := by prove_def
  mem _ hk := succ_mem_omega (dbl_mem hk)
  lt k n hk hn := ⟨fun h => mem_of_dbl_mem hk hn ((isOrd_of_mem_omega (dbl_mem hn)).1 _ h _ (by simp)), fun h => dbl_lt hn k h⟩
  extend x hx := by
    obtain ⟨w, hw, -, h1⟩ := exists_pairR hx hx
    exact ⟨w, hw, fun k hk => by rw [← h1, odd, app_lam hk]⟩

/-- **A strategy is a continuous function** from the digits of the opponent to those of the player: the player moves at `b k`, the opponent at `a k`. -/
theorem exists_isCts_of_strategy {a b : V → V} (ha : IsHalf a) (hb : IsHalf b) {σ E : V} (hσ : IsFunc σ (FinSeq omega) omega)
    (haE : ∀ k, k ∈ (omega : V) → a k ∉ E) (hE : ∀ n, n ∈ (omega : V) → n ∉ E → ∃ k, k ∈ (omega : V) ∧ n = a k) :
    ∃ f, IsCts f ∧ ∀ x, x ∈ Rl V → ∃ w, IsFunc w omega omega ∧ Follows σ E w ∧ hlf a w = x ∧ hlf b w = app f x := by
  have ha' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => hlf a (f c) := ha.dt_hlf
  have hb' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => hlf b (f c) := hb.dt_hlf
  obtain ⟨f, hf, h1⟩ := exists_fn_of_unique (R := fun x y => ∃ w, IsFunc w omega omega ∧ Follows σ E w ∧ hlf a w = x ∧ hlf b w = y) (Rl V) (fun x hx => by
    obtain ⟨x', hx', h2⟩ := ha.extend x (mem_Rl.1 hx)
    obtain ⟨w, hw, h3, h4⟩ := exists_against (E := E) hσ hx'
    exact ⟨_, w, hw, h3, (ha.isFunc hw).isFn.ext (mem_Rl.1 hx).isFn fun k hk => by rw [ha.app_hlf hk, h4 _ (ha.mem k hk) (haE k hk), h2 k hk], rfl⟩) (fun x hx y y' => by
      rintro ⟨w, hw, h1, h2, rfl⟩ ⟨w', hw', h1', h2', rfl⟩
      rw [hw.eq_of_rst hw' fun N hN => h1.rst_eq h1' hw hw' hN fun m hm hmE => by
        obtain ⟨k, hk, rfl⟩ := hE m (mem_omega_subset hN _ hm) hmE
        rw [← ha.app_hlf hk, ← ha.app_hlf hk, h2, h2']]) (by prove_def)
  have hfR : IsFunc f (Rl V) (Rl V) := hf.isFunc fun x hx => by
    obtain ⟨w, hw, -, -, h2⟩ := h1 x hx
    rw [← h2]; exact mem_Rl.2 (hb.isFunc hw)
  refine ⟨f, ⟨hfR, fun O hO => ⟨fun x hx => (mem_pre.1 hx).1, fun x hx => ?_⟩⟩, h1⟩
  obtain ⟨hx, hxO⟩ := mem_pre.1 hx
  obtain ⟨n, hn, h2⟩ := hO.2 _ hxO
  refine ⟨n, hn, fun y hy hyx => mem_pre.2 ⟨hy, h2 _ (hfR.app_mem hy) ?_⟩⟩
  obtain ⟨w, hw, h3, h4, h5⟩ := h1 x hx
  obtain ⟨w', hw', h3', h4', h5'⟩ := h1 y hy
  have hnω := mem_omega_subset hn
  have h6 := h3'.rst_eq h3 hw' hw (dbl_mem hn) fun m hm hmE => by
    obtain ⟨k, hk, rfl⟩ := hE m (mem_omega_subset (dbl_mem hn) _ hm) hmE
    have hkn := (ha.lt k n hk hn).1 hm
    rw [← ha.app_hlf hk, ← ha.app_hlf hk, h4, h4', ← (mem_Rl.1 hy).app_rst hnω hkn, hyx, (mem_Rl.1 hx).app_rst hnω hkn]
  refine ((mem_Rl.1 (hfR.app_mem hy)).rst hnω).ext ((mem_Rl.1 (hfR.app_mem hx)).rst hnω) fun k hk => ?_
  have hkω := hnω k hk
  have hbk := (hb.lt k n hkω hn).2 hk
  rw [(mem_Rl.1 (hfR.app_mem hy)).app_rst hnω hk, (mem_Rl.1 (hfR.app_mem hx)).app_rst hnω hk, ← h5, ← h5', hb.app_hlf hkω, hb.app_hlf hkω,
    ← hw'.app_rst (mem_omega_subset (dbl_mem hn)) hbk, h6, hw.app_rst (mem_omega_subset (dbl_mem hn)) hbk]

/-- A strategy of the first player is a contraction. -/
theorem exists_isContr_of_strategy {σ E : V} (hσ : IsFunc σ (FinSeq omega) omega) (hE : ∀ n, n ∈ (omega : V) → (n ∈ E ↔ ∃ k, k ∈ (omega : V) ∧ n = dbl k)) :
    ∃ f, IsContr f ∧ ∀ y, y ∈ Rl V → ∃ w, IsFunc w omega omega ∧ Follows σ E w ∧ hlf (fun k => succ (dbl k)) w = y ∧ hlf dbl w = app f y := by
  have h0 := isHalf_dbl (V := V)
  have h1 := isHalf_succ_dbl (V := V)
  have hodd : ∀ n, n ∈ (omega : V) → n ∉ E → ∃ k, k ∈ (omega : V) ∧ n = succ (dbl k) := fun n hn h => by
    obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hn
    · exact (h ((hE _ hn).2 ⟨k, hk, rfl⟩)).elim
    · exact ⟨k, hk, rfl⟩
  obtain ⟨f, hf, h2⟩ := exists_isCts_of_strategy h1 h0 (E := E) hσ (fun k hk h => by
    obtain ⟨m, hm, h⟩ := (hE _ (succ_mem_omega (dbl_mem hk))).1 h
    exact dbl_ne hm hk h.symm) hodd
  refine ⟨f, ⟨hf.1, fun x y k hx hy hk hxy => ?_⟩, h2⟩
  obtain ⟨w, hw, h3, h4, h5⟩ := h2 x hx
  obtain ⟨w', hw', h3', h4', h5'⟩ := h2 y hy
  have hkω := mem_omega_subset hk
  have hN := succ_mem_omega (dbl_mem hk)
  have h6 := h3.rst_eq h3' hw hw' hN fun m hm hmE => by
    obtain ⟨j, hj, rfl⟩ := hodd m (mem_omega_subset hN _ hm) hmE
    have hjk : j ∈ k := by
      rcases mem_succ.1 hm with h | h
      · exact (h1.lt j k hj hk).1 h
      · exact (dbl_ne hk hj h.symm).elim
    rw [← h1.app_hlf hj, ← h1.app_hlf hj, h4, h4', ← (mem_Rl.1 hx).app_rst hkω hjk, hxy, (mem_Rl.1 hy).app_rst hkω hjk]
  have hkω' := mem_omega_subset (succ_mem_omega hk)
  refine ((mem_Rl.1 (hf.1.app_mem hx)).rst hkω').ext ((mem_Rl.1 (hf.1.app_mem hy)).rst hkω') fun j hj => ?_
  have hjω := hkω' j hj
  have hdj : dbl j ∈ succ (dbl k) := by
    rcases mem_succ.1 hj with h | rfl
    · exact mem_succ.2 (.inl (dbl_lt' hk h))
    · exact mem_succ.2 (.inr rfl)
  rw [(mem_Rl.1 (hf.1.app_mem hx)).app_rst hkω' hj, (mem_Rl.1 (hf.1.app_mem hy)).app_rst hkω' hj, ← h5, ← h5', h0.app_hlf hjω, h0.app_hlf hjω,
    ← hw.app_rst (mem_omega_subset hN) hdj, h6, hw'.app_rst (mem_omega_subset hN) hdj]

end ZF

section ZFC

variable [IsZFC V]

/-- The Wadge game for two universally Baire sets is determined, if there are arbitrarily large Woodin cardinals: the second player has a continuous function, or the first player a
contraction. -/
theorem IsUB.wadge_game [Countable V] (hW : ManyWoodin V) {A B : V} (hA : IsUB A) (hB : IsUB B) :
    (∃ f, IsCts f ∧ A = SetModel.pre (Rl V) f B) ∨ ∃ f, IsContr f ∧ ∀ y, y ∈ Rl V → (y ∈ B ↔ app f y ∉ A) := by
  have h0 := isHalf_dbl (V := V)
  have h1 := isHalf_succ_dbl (V := V)
  have h0' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => hlf dbl (f c) := h0.dt_hlf
  have h1' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => hlf (fun k => succ (dbl k)) (f c) := h1.dt_hlf
  obtain ⟨P, hP, hPm⟩ : ∃ P : V, IsUB P ∧ ∀ w, IsFunc w omega omega → (w ∈ P ↔ (hlf dbl w ∈ A ↔ hlf (fun k => succ (dbl k)) w ∈ B)) := by
    have hm : ∀ {a : V → V}, IsHalf a → ∀ (C w : V), IsFunc w omega omega → (w ∈ SetModel.pre (Rl V) (lam (Rl V) fun w => hlf a w) C ↔ hlf a w ∈ C) := fun ha C w hw => by
      have ha' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => hlf _ (f c) := ha.dt_hlf
      rw [mem_pre, and_iff_right (mem_Rl.2 hw), app_lam (mem_Rl.2 hw)]
    refine ⟨_, ((hA.pre h0.isCts).inter (hB.pre h1.isCts)).union ((hA.compl.pre h0.isCts).inter (hB.compl.pre h1.isCts)), fun w hw => ?_⟩
    rw [mem_union, mem_inter, mem_inter, hm h0 _ _ hw, hm h1 _ _ hw, hm h0 _ _ hw, hm h1 _ _ hw, mem_sdiff, mem_sdiff,
      and_iff_right (mem_Rl.2 (h0.isFunc hw)), and_iff_right (mem_Rl.2 (h1.isFunc hw))]
    tauto
  obtain ⟨δ', -, hδ'⟩ := hW ∅ isOrd_empty
  obtain ⟨δ, h2, hδ⟩ := hW δ' hδ'.hasStrongEmb.1.1.1.1
  rcases hP.isDet hδ.hasStrongEmb hδ'.hasStrongEmb h2 (sep omega fun n => ∃ k, k ∈ (omega : V) ∧ n = succ (dbl k)) with ⟨σ, hσ, h3⟩ | ⟨σ, hσ, h3⟩
  · obtain ⟨f, hf, h4⟩ := exists_isCts_of_strategy h0 h1 (E := sep omega fun n => ∃ k, k ∈ (omega : V) ∧ n = succ (dbl k)) hσ
      (fun k hk h => let ⟨_, m, hm, h⟩ := (mem_sep).1 h; dbl_ne hk hm h) fun n hn h => by
        obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hn
        · exact ⟨k, hk, rfl⟩
        · exact (h ((mem_sep).2 ⟨hn, k, hk, rfl⟩)).elim
    refine .inl ⟨f, hf, SetModel.ext fun x => ?_⟩
    rw [mem_pre]
    have key : ∀ x, x ∈ Rl V → (x ∈ A ↔ app f x ∈ B) := fun x hx => by
      obtain ⟨w, hw, h5, h6, h7⟩ := h4 x hx
      have := (hPm w hw).1 (h3 w hw h5)
      rwa [h6, h7] at this
    exact ⟨fun h => ⟨hA.1 x h, (key x (hA.1 x h)).1 h⟩, fun h => (key x h.1).2 h.2⟩
  · obtain ⟨f, hf, h4⟩ := exists_isContr_of_strategy (E := omega \ sep omega fun n => ∃ k, k ∈ (omega : V) ∧ n = succ (dbl k)) hσ fun n hn => by
      rw [mem_sdiff, mem_sep, and_iff_right hn, and_iff_right hn]
      constructor
      · intro h
        obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hn
        · exact ⟨k, hk, rfl⟩
        · exact (h ⟨k, hk, rfl⟩).elim
      · rintro ⟨k, hk, rfl⟩ ⟨m, hm, h⟩
        exact dbl_ne hk hm h
    refine .inr ⟨f, hf, fun y hy => ?_⟩
    obtain ⟨w, hw, h5, h6, h7⟩ := h4 y hy
    have := mt (hPm w hw).2 (mem_sdiff.1 (h3 w hw h5)).2
    rw [h6, h7] at this
    tauto

/-- **The Wadge lemma** for universally Baire sets, if there are arbitrarily large Woodin cardinals. -/
theorem IsUB.wadge [Countable V] (hW : ManyWoodin V) {A B : V} (hA : IsUB A) (hB : IsUB B) :
    (∃ f, IsCts f ∧ A = SetModel.pre (Rl V) f B) ∨ ∃ f, IsCts f ∧ B = SetModel.pre (Rl V) f (Rl V \ A) := by
  refine (hA.wadge_game hW hB).imp_right fun ⟨f, hf, h⟩ => ⟨f, hf.isCts, SetModel.ext fun y => ?_⟩
  rw [mem_pre, mem_sdiff]
  exact ⟨fun hy => ⟨hB.1 y hy, hf.1.app_mem (hB.1 y hy), (h y (hB.1 y hy)).1 hy⟩, fun hy => (h y hy.1).2 hy.2.2⟩

end ZFC

end SetModel
