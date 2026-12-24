module

public import UltimateL.Basic.Determinacy.Wadge

/-!
# The Wadge order of the universally Baire sets is well-founded

If there are arbitrarily large Woodin cardinals, there is no sequence `⟨A_n⟩` of universally Baire sets such that no `A_n` is a continuous preimage of `A_{n+1}` or of its complement
(`IsUB.not_descending`). This is the theorem of Martin and Monk. The first player wins all Wadge games of `A_n` with `A_{n+1}` and with its complement, by contractions. For a real `z` that chooses
one of the two games for each `n`, the contractions have a common fixed point `⟨x_n⟩` (`exists_fixed`), and the set of the `z` with `x_0 ∈ A_0` is a universally Baire flip set.

## Reference

* R. Van Wesep, *Wadge degrees and descriptive set theory*, 1978.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-! ### Addition of natural numbers -/

/-- `n + k`. -/
noncomputable def adn (n k : V) : V := natRec n (fun _ r => succ r) k

@[defn] protected theorem DT.adn {m : ℕ} {f g : (Fin m → V) → V} (hf : DT f) (hg : DT g) : DT fun c => adn (f c) (g c) := by unfold SetModel.adn; prove_def

theorem adn_empty (n : V) : adn n ∅ = n := natRec_empty (by prove_def)
theorem adn_succ (n : V) {k : V} (hk : k ∈ (omega : V)) : adn n (succ k) = succ (adn n k) := natRec_succ (H := fun _ r => succ r) (by prove_def) hk

theorem empty_adn {k : V} (hk : k ∈ (omega : V)) : adn (∅ : V) k = k := by
  refine omega_induction (P := fun k => adn (∅ : V) k = k) (by prove_def) (adn_empty _) (fun k hk ih => ?_) hk
  rw [adn_succ _ hk, ih]

theorem succ_adn (n : V) {k : V} (hk : k ∈ (omega : V)) : adn (succ n) k = succ (adn n k) := by
  refine omega_induction (P := fun k => adn (succ n) k = succ (adn n k)) (by prove_def) (by rw [adn_empty, adn_empty]) (fun k hk ih => ?_) hk
  rw [adn_succ _ hk, adn_succ _ hk, ih]

theorem subset_adn (n : V) {k : V} (hk : k ∈ (omega : V)) : n ⊆ adn n k := by
  refine omega_induction (P := fun k => n ⊆ adn n k) (by prove_def) (by rw [adn_empty]; exact Subset.refl _) (fun k hk ih => ?_) hk
  rw [adn_succ _ hk]; exact fun z hz => mem_succ.2 (.inl (ih z hz))

theorem adn_mem {n k : V} (hn : n ∈ (omega : V)) (hk : k ∈ (omega : V)) : adn n k ∈ (omega : V) := by
  refine omega_induction (P := fun k => adn n k ∈ (omega : V)) (by prove_def) (by rwa [adn_empty]) (fun k hk ih => ?_) hk
  rw [adn_succ _ hk]; exact succ_mem_omega ih

theorem mem_adn_succ {n k : V} (hn : n ∈ (omega : V)) (hk : k ∈ (omega : V)) : n ∈ adn n (succ k) := by
  rw [adn_succ _ hk, mem_succ]
  exact ((isOrd_of_mem_omega hn).subset_iff (isOrd_of_mem_omega (adn_mem hn hk))).1 (subset_adn n hk)

/-! ### Fixed points of sequences of contractions -/

/-- `X` is a fixed point of the sequence `F` of contractions: `X_n = F_n (X_{n+1})`. -/
def IsFix (F X : V) : Prop := IsFunc X omega (Rl V) ∧ ∀ n, n ∈ (omega : V) → app X n = app (app F n) (app X (succ n))

@[defn] protected theorem DP.isFix {m : ℕ} {f g : (Fin m → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsFix (f c) (g c) := by unfold SetModel.IsFix; prove_def

/-- The first `k` digits of the `n`-th member of a fixed point depend only on the contractions with the numbers `n, …, n + k - 1`. -/
theorem IsFix.rst_eq {F F' X X' : V} (h : IsFix F X) (h' : IsFix F' X') (hF : ∀ n, n ∈ (omega : V) → IsContr (app F n)) {k : V} (hk : k ∈ (omega : V)) :
    ∀ n, n ∈ (omega : V) → (∀ i, i ∈ (omega : V) → n ⊆ i → i ∈ adn n k → app F i = app F' i) → rst (app X n) k = rst (app X' n) k := by
  refine omega_induction (P := fun k => ∀ n, n ∈ (omega : V) → (∀ i, i ∈ (omega : V) → n ⊆ i → i ∈ adn n k → app F i = app F' i) → rst (app X n) k = rst (app X' n) k)
    (by prove_def) (fun n _ _ => by rw [rst_empty, rst_empty]) (fun k hk ih n hn hag => ?_) hk
  have hn' := succ_mem_omega hn
  have h1 := ih _ hn' fun i hi hni hik => hag i hi (fun z hz => hni z (mem_succ.2 (.inl hz))) (by rwa [adn_succ _ hk, ← succ_adn _ hk])
  rw [h.2 n hn, h'.2 n hn, ← hag n hn (Subset.refl _) (mem_adn_succ hn hk)]
  exact (hF n hn).2 _ _ k (h.1.app_mem hn') (h'.1.app_mem hn') hk h1

/-! ### The theorem of Martin and Monk -/

theorem swp_empty_ne : swp (∅ : V) ≠ ∅ := by
  classical
  unfold swp
  rw [ite_eq_left rfl]
  exact succ_ne_empty _

theorem exists_fixed {F : V} (hF : ∀ n, n ∈ (omega : V) → IsContr (app F n)) : ∃ X, IsFix F X := by
  obtain ⟨e, h0⟩ : ∃ e : V, ∀ t, t ∈ FinSeq (omega : V) → app e t ∈ nb t :=
    ⟨lam (FinSeq omega) fun t => pad t, fun t ht => by rw [app_lam ht]; exact pad_mem_nb ht⟩
  obtain ⟨P, hP0, hPs⟩ : ∃ P : V, (∀ n, n ∈ (omega : V) → app (app P ∅) n = ∅) ∧ ∀ k, k ∈ (omega : V) → ∀ n, n ∈ (omega : V) →
      app (app P (succ k)) n = rst (app (app F n) (app e (app (app P k) (succ n)))) (succ k) := by
    refine ⟨lam omega fun k => natRec (lam omega fun _ => ∅) (fun k p => lam omega fun n => rst (app (app F n) (app e (app p (succ n)))) (succ k)) k, fun n hn => ?_, fun k hk n hn => ?_⟩
    · rw [app_lam empty_mem_omega, natRec_empty (by prove_def), app_lam hn]
    · rw [app_lam (succ_mem_omega hk), app_lam hk, natRec_succ (H := fun k p => lam omega fun n => rst (app (app F n) (app e (app p (succ n)))) (succ k)) (by prove_def) hk, app_lam hn]
  have hnb : ∀ {t : V}, t ∈ FinSeq (omega : V) → app e t ∈ Rl V ∧ rst (app e t) (dom t) = t := fun ht => ⟨mem_Rl.2 (mem_nb.1 (h0 _ ht)).1, (mem_nb.1 (h0 _ ht)).2⟩
  have h1 : ∀ k, k ∈ (omega : V) → ∀ n, n ∈ (omega : V) → IsFunc (app (app P k) n) k omega := fun k hk => by
    refine omega_induction (P := fun k => ∀ n, n ∈ (omega : V) → IsFunc (app (app P k) n) k omega) (by prove_def) (fun n hn => ?_) (fun k hk ih n hn => ?_) hk
    · rw [hP0 n hn]; exact ⟨fun z hz => (notMem_empty z hz).elim, fun z hz => (notMem_empty z hz).elim⟩
    · rw [hPs k hk n hn]
      have h2 := (hnb (mem_FinSeq.2 ⟨k, hk, ih _ (succ_mem_omega hn)⟩)).1
      exact (mem_Rl.1 ((hF n hn).1.app_mem h2)).rst (mem_omega_subset (succ_mem_omega hk))
  have hq : ∀ k n, k ∈ (omega : V) → n ∈ (omega : V) → app e (app (app P k) n) ∈ Rl V ∧ rst (app e (app (app P k) n)) k = app (app P k) n := fun k n hk hn => by
    have h2 := hnb (mem_FinSeq.2 ⟨k, hk, h1 k hk n hn⟩)
    rwa [(h1 k hk n hn).dom_eq] at h2
  have h2 : ∀ k, k ∈ (omega : V) → ∀ n, n ∈ (omega : V) → rst (app (app P (succ k)) n) k = app (app P k) n := fun k hk => by
    refine omega_induction (P := fun k => ∀ n, n ∈ (omega : V) → rst (app (app P (succ k)) n) k = app (app P k) n) (by prove_def) (fun n hn => ?_) (fun k hk ih n hn => ?_) hk
    · rw [hP0 n hn, rst_empty]
    · have hs := succ_mem_omega hk
      have hn' := succ_mem_omega hn
      have hsub : succ k ⊆ succ (succ k) := fun z hz => mem_succ.2 (.inl hz)
      rw [hPs _ hs n hn, hPs k hk n hn, rst_rst hsub]
      refine (hF n hn).2 _ _ k (hq _ _ hs hn').1 (hq _ _ hk hn').1 hk ?_
      have h6 : rst (rst (app e (app (app P (succ k)) (succ n))) (succ k)) k = rst (app (app P (succ k)) (succ n)) k := congrArg (fun t => rst t k) (hq _ _ hs hn').2
      rw [rst_rst fun z hz => mem_succ.2 (.inl hz), ih _ hn'] at h6
      rw [h6, (hq _ _ hk hn').2]
  obtain ⟨X, hX, h3⟩ := exists_fn_of_unique (R := fun n z => IsFunc z omega omega ∧ ∀ k, k ∈ (omega : V) → rst z k = app (app P k) n) omega (fun n hn => by
    have h4 : ∀ k, k ∈ (omega : V) → app (lam omega fun k => app (app P k) n) k = app (app P k) n := fun k hk => app_lam hk
    obtain ⟨z, hz, h5⟩ := exists_union (f := lam omega fun k => app (app P k) n) (M := omega) ((isFn_lam _).isFunc fun k hk => by
      rw [h4 k hk]; exact mem_FinSeq.2 ⟨k, hk, h1 k hk n hn⟩) fun k hk => by
        rw [h4 k hk, h4 _ (succ_mem_omega hk), (h1 k hk n hn).dom_eq, (h1 _ (succ_mem_omega hk) n hn).dom_eq]
        exact ⟨by simp, h2 k hk n hn⟩
    exact ⟨z, hz, fun k hk => by have := h5 k hk; rwa [h4 k hk, (h1 k hk n hn).dom_eq] at this⟩)
    (fun n _ y z hy hz => hy.1.eq_of_rst hz.1 fun k hk => (hy.2 k hk).trans (hz.2 k hk).symm) (by prove_def)
  have hXR : IsFunc X omega (Rl V) := hX.isFunc fun n hn => mem_Rl.2 (h3 n hn).1
  refine ⟨X, hXR, fun n hn => ?_⟩
  have hn' := succ_mem_omega hn
  have hR := hXR.app_mem hn'
  refine (h3 n hn).1.eq_of_rst (mem_Rl.1 ((hF n hn).1.app_mem hR)) fun k hk => ?_
  have hsub : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
  rw [← rst_rst hsub, (h3 n hn).2 _ (succ_mem_omega hk), hPs k hk n hn, ← rst_rst (f := app (app F n) (app X (succ n))) hsub]
  congr 1
  exact (hF n hn).2 _ _ k (hq _ _ hk hn').1 hR hk (by rw [(hq _ _ hk hn').2, (h3 _ hn').2 k hk])

end ZF

section ZFC

variable [IsZFC V]

/-- **The theorem of Martin and Monk.** There is no sequence of universally Baire sets each of which is neither a continuous preimage of the next one nor of its complement. -/
theorem IsUB.not_descending [Countable V] (hW : ManyWoodin V) {A : V} (hA : ∀ n, n ∈ (omega : V) → IsUB (app A n))
    (h : ∀ n, n ∈ (omega : V) → ∀ f, IsCts f → app A n ≠ SetModel.pre (Rl V) f (app A (succ n)) ∧ app A n ≠ SetModel.pre (Rl V) f (Rl V \ app A (succ n))) : False := by
  obtain ⟨g₀, -, h0⟩ := exists_fn (R := fun n f => IsContr f ∧ ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ app f y ∉ app A n)) (omega : V)
    (fun n hn => ((hA n hn).wadge_game hW (hA _ (succ_mem_omega hn))).resolve_left fun ⟨f, hf, h1⟩ => (h n hn f hf).1 h1) (by prove_def)
  obtain ⟨g₁, -, h1⟩ := exists_fn (R := fun n f => IsContr f ∧ ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ app f y ∈ app A n)) (omega : V)
    (fun n hn => by
      obtain ⟨f, hf, h1⟩ := ((hA n hn).wadge_game hW (hA _ (succ_mem_omega hn)).compl).resolve_left fun ⟨f, hf, h1⟩ => (h n hn f hf).2 h1
      refine ⟨f, hf, fun y hy => ?_⟩
      have h2 := h1 y hy
      rw [mem_sdiff, and_iff_right hy] at h2
      exact not_iff_not.1 h2) (by prove_def)
  -- the contractions that a real chooses
  let C : V → V → Prop := fun z F => ∀ n, n ∈ (omega : V) → (app z n = ∅ → app F n = app g₀ n) ∧ (app z n ≠ ∅ → app F n = app g₁ n)
  have hC : ∀ z F, C z F → ∀ n, n ∈ (omega : V) → IsContr (app F n) := fun z F hF n hn => by
    by_cases h2 : app z n = ∅
    · rw [(hF n hn).1 h2]; exact (h0 n hn).1
    · rw [(hF n hn).2 h2]; exact (h1 n hn).1
  have hCeq : ∀ z z' F F', C z F → C z' F' → ∀ n, n ∈ (omega : V) → app z n = app z' n → app F n = app F' n := fun z z' F F' hF hF' n hn he => by
    by_cases h2 : app z n = ∅
    · rw [(hF n hn).1 h2, (hF' n hn).1 (he ▸ h2)]
    · rw [(hF n hn).2 h2, (hF' n hn).2 (he ▸ h2)]
  obtain ⟨X, -, hX⟩ := exists_fn (R := fun z x => ∃ F, (∀ n, n ∈ (omega : V) → (app z n = ∅ → app F n = app g₀ n) ∧ (app z n ≠ ∅ → app F n = app g₁ n)) ∧ IsFix F x) (Rl V)
    (fun z _ => by
      obtain ⟨F, -, hF⟩ := exists_fn (R := fun n y => (app z n = ∅ → y = app g₀ n) ∧ (app z n ≠ ∅ → y = app g₁ n)) (omega : V) (fun n _ => by
        by_cases h2 : app z n = ∅
        · exact ⟨_, fun _ => rfl, fun h => (h h2).elim⟩
        · exact ⟨_, fun h => (h2 h).elim, fun _ => rfl⟩) (by prove_def)
      obtain ⟨x, hx⟩ := exists_fixed (hC z F hF)
      exact ⟨x, F, hF, hx⟩) (by prove_def)
  have hG : ∀ z, z ∈ Rl V → app (lam (Rl V) fun z => app (app X z) ∅) z = app (app X z) ∅ := fun z hz => app_lam hz
  have hcts : IsCts (lam (Rl V) fun z => app (app X z) ∅) := by
    have h2 : IsFunc (lam (Rl V) fun z => app (app X z) ∅) (Rl V) (Rl V) := (isFn_lam _).isFunc fun z hz => by
      obtain ⟨F, hF, h3⟩ := hX z hz
      rw [hG z hz]; exact h3.1.app_mem empty_mem_omega
    refine ⟨h2, fun O hO => ⟨fun x hx => (mem_pre.1 hx).1, fun x hx => ?_⟩⟩
    obtain ⟨hx, hxO⟩ := mem_pre.1 hx
    obtain ⟨n, hn, h3⟩ := hO.2 _ hxO
    refine ⟨n, hn, fun y hy hyx => mem_pre.2 ⟨hy, h3 _ (h2.app_mem hy) ?_⟩⟩
    obtain ⟨F, hF, h4⟩ := hX y hy
    obtain ⟨F', hF', h4'⟩ := hX x hx
    rw [hG y hy, hG x hx]
    refine h4.rst_eq h4' (hC y F hF) hn ∅ empty_mem_omega fun i hi _ hin => hCeq y x F F' hF hF' i hi ?_
    rw [empty_adn hn] at hin
    rw [← (mem_Rl.1 hy).app_rst (mem_omega_subset hn) hin, hyx, (mem_Rl.1 hx).app_rst (mem_omega_subset hn) hin]
  refine ((hA ∅ empty_mem_omega).pre hcts).false_of_flip fun n hn z hz hzn => ?_
  have hzR := mem_Rl.2 hz
  have hz' := isFunc_flp (n := n) hz
  have hzR' := mem_Rl.2 hz'
  rw [mem_pre, mem_pre, and_iff_right hzR, and_iff_right hzR', hG z hzR, hG _ hzR']
  obtain ⟨F, hF, h2⟩ := hX z hzR
  obtain ⟨F', hF', h2'⟩ := hX _ hzR'
  have hd : ∀ i, i ∈ (omega : V) → i ≠ n → app F i = app F' i := fun i hi hin =>
    hCeq _ _ F F' hF hF' i hi (app_flp_ne (by rwa [hz.dom_eq]) hin).symm
  generalize app X z = x at h2 ⊢
  generalize app X (flp n z) = x' at h2' ⊢
  -- the two fixed points agree above `n`
  have hsn := succ_mem_omega hn
  have h3 : app x (succ n) = app x' (succ n) := (mem_Rl.1 (h2.1.app_mem hsn)).eq_of_rst (mem_Rl.1 (h2'.1.app_mem hsn)) fun k hk =>
    h2.rst_eq h2' (hC z F hF) hk _ hsn fun i hi hni _ => hd i hi fun h => mem_irrefl n (h ▸ hni n (mem_succ.2 (.inr rfl)))
  -- and they differ below
  have h4 : ∀ m, m ∈ (omega : V) → ∀ j, j ∈ (omega : V) → adn j m = n → (app x j ∈ app A j ↔ app x' j ∉ app A j) := fun m hm => by
    refine omega_induction (P := fun m => ∀ j, j ∈ (omega : V) → adn j m = n → (app x j ∈ app A j ↔ app x' j ∉ app A j)) (by prove_def) (fun j hj hjn => ?_) (fun m hm ih j hj hjn => ?_) hm
    · rw [adn_empty] at hjn
      subst hjn
      have h5 := h2'.1.app_mem hsn
      have h6 : app (flp j z) j ≠ ∅ := by rw [app_flp_self (by rwa [hz.dom_eq]), hzn]; exact swp_empty_ne
      rw [h2.2 j hj, h2'.2 j hj, h3, (hF j hj).1 hzn, (hF' j hj).2 h6, ← (h1 j hj).2 _ h5, (h0 j hj).2 _ h5, not_not]
    · have hj' := succ_mem_omega hj
      have h5 := ih _ hj' (by rw [succ_adn _ hm, ← adn_succ _ hm, hjn])
      have h6 : j ≠ n := fun h => mem_irrefl n (by have h7 := mem_adn_succ hj hm; rwa [hjn, h] at h7)
      have h7 := h2.1.app_mem hj'
      have h7' := h2'.1.app_mem hj'
      rw [h2.2 j hj, h2'.2 j hj, ← hd j hj h6]
      by_cases h8 : app z j = ∅
      · rw [(hF j hj).1 h8]
        have h9 := (h0 j hj).2 _ h7
        have h9' := (h0 j hj).2 _ h7'
        tauto
      · rw [(hF j hj).2 h8]
        have h9 := (h1 j hj).2 _ h7
        have h9' := (h1 j hj).2 _ h7'
        tauto
  exact h4 n hn ∅ empty_mem_omega (empty_adn hn)

end ZFC

end SetModel
