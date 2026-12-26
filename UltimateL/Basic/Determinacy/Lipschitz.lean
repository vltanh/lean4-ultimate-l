module

public import UltimateL.Basic.Determinacy.WadgeDeterminacy
public import UltimateL.Basic.Determinacy.ImagesOfReals

/-!
# Lipschitz functions and closed families of sets of reals

A function `f` from the reals to the reals is Lipschitz (`IsLip`) if the first `k` digits of `x` determine the first `k` digits of `f x`. A strategy for the second player in a Wadge game is a
Lipschitz function, and one for the first player is a contraction (`IsDet.lip`, `IsDet.wadge_lip`).

* `IsSegC T`: `T` codes the initial segments of reals by numbers. `lip T y` is the Lipschitz function with the code `y`, and every Lipschitz function has a code (`IsSegC.exists_lip`).
* `IsClFam P`: the family `P` of sets of reals contains the set of all reals and is closed under complements and under preimages by Lipschitz functions. `IsSegC.isClFam_iff` expresses this with
  codes. `Fam B` is the least closed family that contains `B`, an image of the reals (`isImR_Fam`).
* `IsUB.wadge_game_lip`, `IsUB.not_descending_lip`: the Wadge lemma and the theorem of Martin and Monk for universally Baire sets and Lipschitz functions, if there are arbitrarily large Woodin
  cardinals. So the closed families of universally Baire sets are comparable (`IsClFam.subset_or_subset`), and a nonempty set of them has a least element (`exists_least_isClFam`).
* `EndEmb.isClFam_subset_or_subset`, `EndEmb.exists_least_isClFam`: the same in a transitive class with the reals of the universe in which all sets of reals are universally Baire.

## References

* W. W. Wadge, *Reducibility and determinateness on the Baire space*, 1983.
* R. Van Wesep, *Wadge degrees and descriptive set theory*, 1978.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {n : ℕ}

section ZF

variable {V : Type u} [L.Structure V] [IsZF V]

/-! ### Lipschitz functions -/

/-- `f` is a Lipschitz function of the reals: the first `k` digits of `x` determine the first `k` digits of `f x`. -/
def IsLip (f : V) : Prop := IsFunc f (Rl V) (Rl V) ∧ ∀ x y k, x ∈ Rl V → y ∈ Rl V → k ∈ (omega : V) → rst x k = rst y k → rst (app f x) k = rst (app f y) k

@[defn] protected theorem DP.isLip {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsLip (f c) := by unfold SetModel.IsLip; prove_def

theorem IsLip.isCts {f : V} (hf : IsLip f) : IsCts f :=
  isCts_iff.2 ⟨hf.1, fun _ hx k hk => ⟨succ k, succ_mem_omega hk, fun _ hy h => app_eq_of_rst (hf.1.app_mem hx) (hf.1.app_mem hy) hk
    (hf.2 _ _ _ hy hx (succ_mem_omega hk) h)⟩⟩

theorem IsContr.isLip {f : V} (hf : IsContr f) : IsLip f := ⟨hf.1, fun x y k hx hy hk h => by
  have hs : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
  rw [← rst_rst hs, hf.2 x y k hx hy hk h, rst_rst hs]⟩

/-- A function is Lipschitz if each digit of a value is determined by the digits of the argument up to the same place. -/
theorem isLip_of_digits {f : V} (hf : IsFunc f (Rl V) (Rl V)) (h : ∀ x y k, x ∈ Rl V → y ∈ Rl V → k ∈ (omega : V) → rst x (succ k) = rst y (succ k) → app (app f x) k = app (app f y) k) :
    IsLip f := by
  refine ⟨hf, fun x y k hx hy hk hxy => ?_⟩
  have hkω := mem_omega_subset hk
  refine ((mem_Rl.1 (hf.app_mem hx)).rst hkω).ext ((mem_Rl.1 (hf.app_mem hy)).rst hkω) fun i hi => ?_
  have hsub : succ i ⊆ k := fun z hz => (mem_succ.1 hz).elim (fun h => (isOrd_of_mem_omega hk).1 i hi z h) fun h => h ▸ hi
  rw [(mem_Rl.1 (hf.app_mem hx)).app_rst hkω hi, (mem_Rl.1 (hf.app_mem hy)).app_rst hkω hi]
  exact h x y i hx hy (hkω i hi) (by rw [← rst_rst hsub, hxy, rst_rst hsub])

theorem isLip_id : IsLip (lam (Rl V) fun x => x) := by
  refine ⟨(isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact hx, fun x y k hx hy _ h => ?_⟩
  rw [app_lam hx, app_lam hy, h]

theorem isLip_const {a : V} (ha : a ∈ Rl V) : IsLip (lam (Rl V) fun _ => a) := by
  refine ⟨(isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact ha, fun x y k hx hy _ _ => ?_⟩
  rw [app_lam hx, app_lam hy]

theorem IsLip.comp {f g : V} (hf : IsLip f) (hg : IsLip g) : IsLip (lam (Rl V) fun x => app f (app g x)) := by
  refine ⟨(isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact hf.1.app_mem (hg.1.app_mem hx), fun x y k hx hy hk h => ?_⟩
  rw [app_lam hx, app_lam hy]
  exact hf.2 _ _ k (hg.1.app_mem hx) (hg.1.app_mem hy) hk (hg.2 x y k hx hy hk h)

/-! ### The Wadge game with Lipschitz functions -/

/-- **Winning strategies as Lipschitz functions.** In a determined game in which the players choose the even and the odd digits, the first player has a contraction that wins, or the second player
a Lipschitz function. -/
theorem IsDet.lip {A : V} (h : IsDet omega evs A) :
    (∃ f, IsContr f ∧ ∀ y, y ∈ Rl V → jn (app f y) y ∈ A) ∨ ∃ f, IsLip f ∧ ∀ x, x ∈ Rl V → jn x (app f x) ∉ A := by
  rcases h with ⟨σ, hσ, h⟩ | ⟨σ, hσ, h⟩
  · obtain ⟨f, hf, h1⟩ := exists_isContr_of_strategy hσ fun n hn => mem_evs_iff hn
    refine .inl ⟨f, hf, fun y hy => ?_⟩
    obtain ⟨w, hw, h3, h4, h5⟩ := h1 y hy
    have h6 : jn (evn w) (odd w) = w := jn_evn_odd (mem_Rl.2 hw)
    rw [show odd w = y from h4, show evn w = app f y from h5] at h6
    rw [h6]
    exact h w hw h3
  · have hE : ∀ n, n ∈ (omega : V) → n ∉ omega \ evs → ∃ k, k ∈ (omega : V) ∧ n = dbl k := fun n hn h => by
      by_contra hcon
      exact h (mem_sdiff.2 ⟨hn, fun h1 => hcon ((mem_evs_iff hn).1 h1)⟩)
    obtain ⟨f, hf, h1⟩ := exists_isCts_of_strategy isHalf_dbl isHalf_succ_dbl (E := omega \ evs) hσ (fun k hk h => (mem_sdiff.1 h).2 (dbl_mem_evs hk)) hE
    refine .inr ⟨f, ⟨hf.1, fun x y n hx hy hn hxy => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨w, hw, h3, h4, h5⟩ := h1 x hx
      obtain ⟨w', hw', h3', h4', h5'⟩ := h1 y hy
      have hnω := mem_omega_subset hn
      have hNω := mem_omega_subset (dbl_mem hn)
      have h6 := h3.rst_eq h3' hw hw' (dbl_mem hn) fun m hm hmE => by
        obtain ⟨k, hk, rfl⟩ := hE m (hNω _ hm) hmE
        have hkn := (isHalf_dbl.lt k n hk hn).1 hm
        rw [← isHalf_dbl.app_hlf hk, ← isHalf_dbl.app_hlf hk, h4, h4', ← (mem_Rl.1 hx).app_rst hnω hkn, hxy, (mem_Rl.1 hy).app_rst hnω hkn]
      refine ((mem_Rl.1 (hf.1.app_mem hx)).rst hnω).ext ((mem_Rl.1 (hf.1.app_mem hy)).rst hnω) fun k hk => ?_
      have hkω := hnω k hk
      have hbk := (isHalf_succ_dbl.lt k n hkω hn).2 hk
      rw [(mem_Rl.1 (hf.1.app_mem hx)).app_rst hnω hk, (mem_Rl.1 (hf.1.app_mem hy)).app_rst hnω hk, ← h5, ← h5', isHalf_succ_dbl.app_hlf hkω, isHalf_succ_dbl.app_hlf hkω,
        ← hw.app_rst hNω hbk, h6, hw'.app_rst hNω hbk]
    · obtain ⟨w, hw, h3, h4, h5⟩ := h1 x hx
      have h6 : jn (evn w) (odd w) = w := jn_evn_odd (mem_Rl.2 hw)
      rw [show evn w = x from h4, show odd w = app f x from h5] at h6
      rw [h6]
      exact (mem_sdiff.1 (h w hw h3)).2

/-- The payoff for the first player in the Wadge game of `A` with `B`. -/
noncomputable def wdg (A B : V) : V := sep (Rl V) fun w => ¬ (evn w ∈ A ↔ odd w ∈ B)

theorem jn_mem_wdg {A B x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) : jn x y ∈ wdg A B ↔ ¬ (x ∈ A ↔ y ∈ B) := by
  rw [wdg, mem_sep, and_iff_right (jn_mem hx hy), evn_jn hx hy, odd_jn hx hy]

/-- **The Wadge game with Lipschitz functions**, if it is determined: `A` is the preimage of `B` under a Lipschitz function, or the first player has a contraction. -/
theorem IsDet.wadge_lip {A B : V} (hA : A ⊆ Rl V) (h : IsDet omega evs (wdg A B)) :
    (∃ f, IsLip f ∧ A = SetModel.pre (Rl V) f B) ∨ ∃ f, IsContr f ∧ ∀ y, y ∈ Rl V → (y ∈ B ↔ app f y ∉ A) := by
  rcases h.lip with ⟨f, hf, h1⟩ | ⟨f, hf, h1⟩
  · refine .inr ⟨f, hf, fun y hy => ?_⟩
    have h3 := (jn_mem_wdg (hf.1.app_mem hy) hy).1 (h1 y hy)
    tauto
  · refine .inl ⟨f, hf, SetModel.ext fun x => ?_⟩
    have key : ∀ x, x ∈ Rl V → (x ∈ A ↔ app f x ∈ B) := fun x hx => not_not.1 fun h3 => h1 x hx ((jn_mem_wdg hx (hf.1.app_mem hx)).2 h3)
    rw [mem_pre]
    exact ⟨fun hx => ⟨hA x hx, (key x (hA x hx)).1 hx⟩, fun ⟨hx, h3⟩ => (key x hx).2 h3⟩

theorem AD.wadge_game_lip (h : AD V) {A : V} (hA : A ⊆ Rl V) (B : V) :
    (∃ f, IsLip f ∧ A = SetModel.pre (Rl V) f B) ∨ ∃ f, IsContr f ∧ ∀ y, y ∈ Rl V → (y ∈ B ↔ app f y ∉ A) :=
  (h _ fun _ hw => ((mem_sep).1 hw).1).wadge_lip hA

/-! ### Sequences of contractions -/

/-- Suppose that for each `n` the first player wins the Wadge game of `A_n` with `A_{n+1}` by the contraction `g₀(n)`, and the game with the complement of `A_{n+1}` by the contraction `g₁(n)`.
Then some continuous preimage of `A_0` is a flip set. -/
theorem exists_isCts_flip {A g₀ g₁ : V}
    (h0 : ∀ n, n ∈ (omega : V) → IsContr (app g₀ n) ∧ ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ app (app g₀ n) y ∉ app A n))
    (h1 : ∀ n, n ∈ (omega : V) → IsContr (app g₁ n) ∧ ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ app (app g₁ n) y ∈ app A n)) :
    ∃ h, IsCts h ∧ ∀ n, n ∈ (omega : V) → ∀ z, IsFunc z omega omega → app z n = ∅ → (app h z ∈ app A ∅ ↔ app h (flp n z) ∉ app A ∅) := by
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
  have hex : ∀ z, ∃ F X, C z F ∧ IsFix F X := fun z => by
    obtain ⟨F, -, hF⟩ := exists_fn_of_unique (R := fun n y => (app z n = ∅ → y = app g₀ n) ∧ (app z n ≠ ∅ → y = app g₁ n)) (omega : V) (fun n _ => by
      by_cases h2 : app z n = ∅
      · exact ⟨_, fun _ => rfl, fun h => (h h2).elim⟩
      · exact ⟨_, fun h => (h2 h).elim, fun _ => rfl⟩) (fun n _ y y' hy hy' => by
      by_cases h2 : app z n = ∅
      · rw [hy.1 h2, hy'.1 h2]
      · rw [hy.2 h2, hy'.2 h2]) (by prove_def)
    obtain ⟨X, hX⟩ := exists_fixed (hC z F hF)
    exact ⟨F, X, hF, hX⟩
  -- the fixed point is unique
  have huniq : ∀ z F F' X X', C z F → C z F' → IsFix F X → IsFix F' X' → app X ∅ = app X' ∅ := fun z F F' X X' hF hF' hX hX' =>
    (mem_Rl.1 (hX.1.app_mem empty_mem_omega)).eq_of_rst (mem_Rl.1 (hX'.1.app_mem empty_mem_omega)) fun k hk =>
      hX.rst_eq hX' (hC z F hF) hk _ empty_mem_omega fun i hi _ _ => hCeq z z F F' hF hF' i hi rfl
  obtain ⟨g, hg, hgX⟩ := exists_fn_of_unique (R := fun z y => ∃ F X, (∀ n, n ∈ (omega : V) → (app z n = ∅ → app F n = app g₀ n) ∧ (app z n ≠ ∅ → app F n = app g₁ n)) ∧ IsFix F X ∧
    y = app X ∅) (Rl V) (fun z _ => let ⟨F, X, hF, hX⟩ := hex z; ⟨_, F, X, hF, hX, rfl⟩) (fun z _ y y' => by
      rintro ⟨F, X, hF, hX, rfl⟩ ⟨F', X', hF', hX', rfl⟩; exact huniq z F F' X X' hF hF' hX hX') (by prove_def)
  have hS : ∀ z F X, z ∈ Rl V → C z F → IsFix F X → app g z = app X ∅ := fun z F X hz hF hX => by
    obtain ⟨F', X', hF', hX', h2⟩ := hgX z hz
    rw [h2, huniq z F F' X X' hF hF' hX hX']
  have hgR : IsFunc g (Rl V) (Rl V) := hg.isFunc fun z hz => by
    obtain ⟨F, X, -, hX, h2⟩ := hgX z hz
    rw [h2]; exact hX.1.app_mem empty_mem_omega
  refine ⟨g, IsLip.isCts ⟨hgR, fun y x n hy hx hn hyx => ?_⟩, fun n hn z hz hzn => ?_⟩
  · obtain ⟨F, X, hF, h4⟩ := hex y
    obtain ⟨F', X', hF', h4'⟩ := hex x
    rw [hS y F X hy hF h4, hS x F' X' hx hF' h4']
    refine h4.rst_eq h4' (hC y F hF) hn ∅ empty_mem_omega fun i hi _ hin => hCeq y x F F' hF hF' i hi ?_
    rw [empty_adn hn] at hin
    rw [← (mem_Rl.1 hy).app_rst (mem_omega_subset hn) hin, hyx, (mem_Rl.1 hx).app_rst (mem_omega_subset hn) hin]
  have hz' := isFunc_flp (n := n) hz
  obtain ⟨F, x, hF, h2⟩ := hex z
  obtain ⟨F', x', hF', h2'⟩ := hex (flp n z)
  rw [hS z F x (mem_Rl.2 hz) hF h2, hS _ F' x' (mem_Rl.2 hz') hF' h2']
  have hd : ∀ i, i ∈ (omega : V) → i ≠ n → app F i = app F' i := fun i hi hin =>
    hCeq _ _ F F' hF hF' i hi (app_flp_ne (by rwa [hz.dom_eq]) hin).symm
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

/-! ### Codes of Lipschitz functions -/

/-- `T` codes the initial segments of reals: the number `T z k` determines `k` and the first `k + 1` digits of `z`, and is determined by them. -/
def IsSegC (T : V) : Prop :=
  IsFunc T (Rl V) (Rl V) ∧ ∀ z z' k k', z ∈ Rl V → z' ∈ Rl V → k ∈ (omega : V) → k' ∈ (omega : V) →
    (app (app T z) k = app (app T z') k' ↔ k = k' ∧ rst z (succ k) = rst z' (succ k'))

@[defn] protected theorem DP.isSegC {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsSegC (f c) := by unfold SetModel.IsSegC; prove_def

/-- The digits of `z` give a code of its initial segments. -/
noncomputable def sgc (V : Type u) [L.Structure V] [IsZF V] : V := lam (Rl V) fun z => lam omega fun k => encn z (succ k)

@[defn] protected theorem DT.sgc : DT fun _ : Fin n → V => sgc V := by unfold SetModel.sgc; prove_def

theorem app_sgc {z k : V} (hz : z ∈ Rl V) (hk : k ∈ (omega : V)) : app (app (sgc V) z) k = encn z (succ k) := by
  rw [sgc, app_lam hz, app_lam hk]

theorem isSegC_sgc : IsSegC (sgc V) := by
  refine ⟨(isFn_lam _).isFunc fun z hz => ?_, fun z z' k k' hz hz' hk hk' => ?_⟩
  · rw [app_lam hz]
    exact mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact encn_mem hz (succ_mem_omega hk))
  · rw [app_sgc hz hk, app_sgc hz' hk']
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := encn_inj hz hz' (succ_mem_omega hk) (succ_mem_omega hk') h
      have h3 := succ_inj h1
      subst h3
      exact ⟨rfl, h2⟩
    · rintro ⟨rfl, h⟩; exact encn_congr hz hz' (succ_mem_omega hk) h

/-- The value at `z` of the Lipschitz function with the code `y`: its digit `k` is the digit of `y` at the code of the first `k + 1` digits of `z`. -/
noncomputable def lip (T y z : V) : V := lam omega fun k => app y (app (app T z) k)

@[defn] protected theorem DT.lip {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => lip (f c) (g c) (h c) := by unfold SetModel.lip; prove_def

theorem app_lip {T y z k : V} (hk : k ∈ (omega : V)) : app (lip T y z) k = app y (app (app T z) k) := app_lam hk

variable {T y z f : V}

theorem IsSegC.lip_mem (hT : IsSegC T) (hy : y ∈ Rl V) (hz : z ∈ Rl V) : lip T y z ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact (mem_Rl.1 hy).app_mem ((mem_Rl.1 (hT.1.app_mem hz)).app_mem hk))

theorem IsSegC.isLip (hT : IsSegC T) (hy : y ∈ Rl V) : IsLip (lam (Rl V) (lip T y)) := by
  refine isLip_of_digits ((isFn_lam _).isFunc fun z hz => by rw [app_lam hz]; exact hT.lip_mem hy hz) fun z z' k hz hz' hk h => ?_
  rw [app_lam hz, app_lam hz', app_lip hk, app_lip hk, (hT.2 z z' k k hz hz' hk hk).2 ⟨rfl, h⟩]

/-- **Every Lipschitz function has a code.** -/
theorem IsSegC.exists_lip (hT : IsSegC T) (hf : IsLip f) : ∃ y, y ∈ Rl V ∧ ∀ z, z ∈ Rl V → lip T y z = app f z := by
  obtain ⟨y, hy, h⟩ := exists_fn_of_unique (R := fun m d => (∃ z k, z ∈ Rl V ∧ k ∈ (omega : V) ∧ m = app (app T z) k ∧ d = app (app f z) k) ∨
    ((¬ ∃ z k, z ∈ Rl V ∧ k ∈ (omega : V) ∧ m = app (app T z) k) ∧ d = ∅)) (omega : V) (fun m _ => by
      by_cases h : ∃ z k, z ∈ Rl V ∧ k ∈ (omega : V) ∧ m = app (app T z) k
      · obtain ⟨z, k, hz, hk, h⟩ := h; exact ⟨_, .inl ⟨z, k, hz, hk, h, rfl⟩⟩
      · exact ⟨∅, .inr ⟨h, rfl⟩⟩) (fun m _ d d' => by
      rintro (⟨z, k, hz, hk, h1, rfl⟩ | ⟨h1, rfl⟩) (⟨z', k', hz', hk', h2, rfl⟩ | ⟨h2, rfl⟩)
      · obtain ⟨rfl, h3⟩ := (hT.2 z z' k k' hz hz' hk hk').1 (h1.symm.trans h2)
        exact app_eq_of_rst (hf.1.app_mem hz') (hf.1.app_mem hz) hk (hf.2 z z' _ hz hz' (succ_mem_omega hk) h3)
      · exact (h2 ⟨z, k, hz, hk, h1⟩).elim
      · exact (h1 ⟨z', k', hz', hk', h2⟩).elim
      · rfl) (by prove_def)
  have h1 : ∀ z k, z ∈ Rl V → k ∈ (omega : V) → app y (app (app T z) k) = app (app f z) k := fun z k hz hk => by
    rcases h _ ((mem_Rl.1 (hT.1.app_mem hz)).app_mem hk) with ⟨z', k', hz', hk', h1, h2⟩ | ⟨h1, -⟩
    · obtain ⟨rfl, h3⟩ := (hT.2 z z' k k' hz hz' hk hk').1 h1
      rw [h2]; exact app_eq_of_rst (hf.1.app_mem hz) (hf.1.app_mem hz') hk (hf.2 z' z _ hz' hz (succ_mem_omega hk) h3.symm)
    · exact (h1 ⟨z, k, hz, hk, rfl⟩).elim
  have hyR : y ∈ Rl V := mem_Rl.2 (hy.isFunc fun m hm => by
    rcases h m hm with ⟨z, k, hz, hk, -, h2⟩ | ⟨-, h2⟩
    · rw [h2]; exact (mem_Rl.1 (hf.1.app_mem hz)).app_mem hk
    · rw [h2]; exact empty_mem_omega)
  exact ⟨y, hyR, fun z hz => Rl_ext (hT.lip_mem hyR hz) (hf.1.app_mem hz) fun k hk => by rw [app_lip hk, h1 z k hz hk]⟩

/-! ### Closed families -/

/-- `P` is a closed family of sets of reals: it contains `ℝ` and is closed under complements and under preimages by Lipschitz functions. -/
structure IsClFam (P : V) : Prop where
  sub : ∀ B, B ∈ P → B ⊆ Rl V
  univ : Rl V ∈ P
  compl : ∀ B, B ∈ P → Rl V \ B ∈ P
  pre : ∀ B f, B ∈ P → IsLip f → SetModel.pre (Rl V) f B ∈ P

theorem isClFam_iff {P : V} : IsClFam P ↔ (∀ B, B ∈ P → B ⊆ Rl V) ∧ Rl V ∈ P ∧ (∀ B, B ∈ P → Rl V \ B ∈ P) ∧ ∀ B f, B ∈ P → IsLip f → SetModel.pre (Rl V) f B ∈ P :=
  ⟨fun h => ⟨h.sub, h.univ, h.compl, h.pre⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

@[defn] protected theorem DP.isClFam {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsClFam (f c) :=
  DP.congr (by prove_def) fun _ => isClFam_iff

variable {P B : V}

/-- **Closed families in terms of codes**: closure under preimages by Lipschitz functions is closure under preimages by the functions with a code. -/
theorem IsSegC.isClFam_iff (hT : IsSegC T) : IsClFam P ↔ (∀ B, B ∈ P → B ⊆ Rl V) ∧ Rl V ∈ P ∧ (∀ B, B ∈ P → Rl V \ B ∈ P) ∧
    ∀ B y, B ∈ P → y ∈ Rl V → ∃ C, C ∈ P ∧ ∀ z, z ∈ Rl V → (z ∈ C ↔ lip T y z ∈ B) := by
  constructor
  · refine fun h => ⟨h.sub, h.univ, h.compl, fun B y hB hy => ⟨_, h.pre B _ hB (hT.isLip hy), fun z hz => ?_⟩⟩
    rw [mem_pre, and_iff_right hz, app_lam hz]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun B f hB hf => ?_⟩
    obtain ⟨y, hy, h5⟩ := hT.exists_lip hf
    obtain ⟨C, hC, h6⟩ := h4 B y hB hy
    rwa [show SetModel.pre (Rl V) f B = C from SetModel.ext fun z => by
      rw [mem_pre]
      exact ⟨fun h => (h6 z h.1).2 (by rw [h5 z h.1]; exact h.2), fun h => ⟨h1 C hC z h, by rw [← h5 z (h1 C hC z h)]; exact (h6 z (h1 C hC z h)).1 h⟩⟩]

/-- The least closed family that contains the set of reals `B`: the preimages of `B` and of its complement under Lipschitz functions. -/
noncomputable def Fam (B : V) : V := sep (power (Rl V)) fun C => ∃ f, IsLip f ∧ (C = SetModel.pre (Rl V) f B ∨ C = SetModel.pre (Rl V) f (Rl V \ B))

@[defn] protected theorem DT.fam {f : (Fin n → V) → V} (hf : DT f) : DT fun c => Fam (f c) := by unfold SetModel.Fam; prove_def

theorem pre_subset (X f A : V) : SetModel.pre X f A ⊆ X := fun _ h => (mem_pre.1 h).1

theorem mem_Fam {C : V} : C ∈ Fam B ↔ ∃ f, IsLip f ∧ (C = SetModel.pre (Rl V) f B ∨ C = SetModel.pre (Rl V) f (Rl V \ B)) := by
  rw [Fam, mem_sep, mem_power]
  refine and_iff_right_of_imp ?_
  rintro ⟨f, -, rfl | rfl⟩ <;> exact pre_subset _ _ _

theorem compl_compl_Rl (hB : B ⊆ Rl V) : Rl V \ (Rl V \ B) = B := SetModel.ext fun x => by
  rw [mem_sdiff, mem_sdiff]
  exact ⟨fun h => by_contra fun h1 => h.2 ⟨h.1, h1⟩, fun h => ⟨hB x h, fun h1 => h1.2 h⟩⟩

theorem compl_pre (hf : IsFunc f (Rl V) (Rl V)) (B : V) : Rl V \ SetModel.pre (Rl V) f B = SetModel.pre (Rl V) f (Rl V \ B) := SetModel.ext fun x => by
  rw [mem_sdiff, mem_pre, mem_pre, mem_sdiff]
  exact ⟨fun h => ⟨h.1, hf.app_mem h.1, fun h1 => h.2 ⟨h.1, h1⟩⟩, fun h => ⟨h.1, fun h1 => h.2.2 h1.2⟩⟩

theorem pre_pre {f g : V} (hg : IsFunc g (Rl V) (Rl V)) (B : V) : SetModel.pre (Rl V) g (SetModel.pre (Rl V) f B) = SetModel.pre (Rl V) (lam (Rl V) fun x => app f (app g x)) B :=
  SetModel.ext fun x => by
    rw [mem_pre, mem_pre, mem_pre]
    refine and_congr_right fun hx => ?_
    rw [app_lam hx, and_iff_right (hg.app_mem hx)]

theorem pre_id (hB : B ⊆ Rl V) : SetModel.pre (Rl V) (lam (Rl V) fun x => x) B = B := SetModel.ext fun x => by
  rw [mem_pre]
  exact ⟨fun h => by have := h.2; rwa [app_lam h.1] at this, fun h => ⟨hB x h, by rwa [app_lam (hB x h)]⟩⟩

theorem mem_Fam_self (hB : B ⊆ Rl V) : B ∈ Fam B := mem_Fam.2 ⟨_, isLip_id, .inl (pre_id hB).symm⟩

theorem isClFam_Fam (hB : B ⊆ Rl V) : IsClFam (Fam B) where
  sub C hC := by obtain ⟨f, -, rfl | rfl⟩ := mem_Fam.1 hC <;> exact pre_subset _ _ _
  univ := by
    rw [mem_Fam]
    by_cases h : ∃ b, b ∈ B
    · obtain ⟨b, hb⟩ := h
      refine ⟨_, isLip_const (hB b hb), .inl (SetModel.ext fun x => ?_)⟩
      rw [mem_pre]
      exact ⟨fun hx => ⟨hx, by rwa [app_lam hx]⟩, And.left⟩
    · refine ⟨_, isLip_id, .inr ?_⟩
      rw [pre_id fun x hx => (mem_sdiff.1 hx).1]
      exact SetModel.ext fun x => by rw [mem_sdiff]; exact ⟨fun hx => ⟨hx, fun h1 => h ⟨x, h1⟩⟩, And.left⟩
  compl C hC := by
    obtain ⟨f, hf, rfl | rfl⟩ := mem_Fam.1 hC
    · exact mem_Fam.2 ⟨f, hf, .inr (compl_pre hf.1 B)⟩
    · exact mem_Fam.2 ⟨f, hf, .inl (by rw [compl_pre hf.1, compl_compl_Rl hB])⟩
  pre C g hC hg := by
    obtain ⟨f, hf, rfl | rfl⟩ := mem_Fam.1 hC
    · exact mem_Fam.2 ⟨_, hf.comp hg, .inl (pre_pre hg.1 B)⟩
    · exact mem_Fam.2 ⟨_, hf.comp hg, .inr (pre_pre hg.1 _)⟩

theorem IsClFam.fam_subset (hP : IsClFam P) (hB : B ∈ P) : Fam B ⊆ P := fun C hC => by
  obtain ⟨f, hf, rfl | rfl⟩ := mem_Fam.1 hC
  · exact hP.pre B f hB hf
  · exact hP.pre _ f (hP.compl B hB) hf

/-- The least closed family that contains `B` is an image of the reals. -/
theorem isImR_Fam (B : V) : IsImR (Fam B) := by
  have hT := isSegC_sgc (V := V)
  have h0 := empty_mem_omega (V := V)
  have hm : ∀ c x, x ∈ (sep (Rl V) fun x => tg c = ∅ ↔ lip (sgc V) (odd c) x ∈ B) ↔ x ∈ Rl V ∧ (tg c = ∅ ↔ lip (sgc V) (odd c) x ∈ B) := fun c x => mem_sep
  refine isImR_of (F := fun c => sep (Rl V) fun x => tg c = ∅ ↔ lip (sgc V) (odd c) x ∈ B) (fun c hc => mem_Fam.2 ⟨_, hT.isLip (odd_mem hc), ?_⟩) fun C hC => ?_
  · by_cases h : tg c = ∅
    · refine .inl (SetModel.ext fun x => ?_)
      rw [hm, mem_pre]
      exact and_congr_right fun hx => by rw [app_lam hx, iff_true_left h]
    · refine .inr (SetModel.ext fun x => ?_)
      rw [hm, mem_pre]
      exact and_congr_right fun hx => by rw [app_lam hx, iff_false_left h, mem_sdiff, and_iff_right (hT.lip_mem (odd_mem hc) hx)]
  · obtain ⟨f, hf, h⟩ := mem_Fam.1 hC
    obtain ⟨y, hy, h1⟩ := hT.exists_lip hf
    rcases h with rfl | rfl
    · refine ⟨SetModel.mk ∅ y, mk_mem h0 hy, SetModel.ext fun x => ?_⟩
      rw [hm, mem_pre, tg_mk h0 hy, odd_mk h0 hy]
      exact and_congr_right fun hx => by rw [iff_true_left rfl, h1 x hx]
    · have h2 := succ_mem_omega h0
      refine ⟨SetModel.mk (succ ∅) y, mk_mem h2 hy, SetModel.ext fun x => ?_⟩
      rw [hm, mem_pre, tg_mk h2 hy, odd_mk h2 hy]
      exact and_congr_right fun hx => by rw [iff_false_left (succ_ne_empty _), h1 x hx, mem_sdiff, and_iff_right (hf.1.app_mem hx)]

end ZF

section Uniform

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isLip (hf : UT f) : UP fun A c => IsLip (f A c) := by unfold SetModel.IsLip; prove_up

@[defnu] protected theorem UT.sgc : UT fun A (_ : Fin n → A) => sgc A := by unfold SetModel.sgc; prove_up

@[defnu] protected theorem UT.lip (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => lip (f A c) (g A c) (h A c) := by unfold SetModel.lip; prove_up

@[defnu] protected theorem UP.isClFam (hf : UT f) : UP fun A c => IsClFam (f A c) :=
  UP.congr (by unfold SetModel.pre; prove_up) fun _ _ => isClFam_iff

@[defnu] protected theorem UT.fam (hf : UT f) : UT fun A c => Fam (f A c) := by unfold SetModel.Fam SetModel.pre; prove_up

end Uniform

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {A B P P' S : V}

/-- **The Wadge game with Lipschitz functions** for two universally Baire sets is determined, if there are arbitrarily large Woodin cardinals: `A` is the preimage of `B` under a Lipschitz
function, or the first player has a contraction. -/
theorem IsUB.wadge_game_lip [Countable V] (hW : ManyWoodin V) (hA : IsUB A) (hB : IsUB B) :
    (∃ f, IsLip f ∧ A = SetModel.pre (Rl V) f B) ∨ ∃ f, IsContr f ∧ ∀ y, y ∈ Rl V → (y ∈ B ↔ app f y ∉ A) := by
  have h1 : IsUB (wdg A B) := by
    have h2 := (((hA.pre isCts_evn).inter (hB.pre isCts_odd)).union ((hA.compl.pre isCts_evn).inter (hB.compl.pre isCts_odd))).compl
    refine (?_ : wdg A B = _) ▸ h2
    refine SetModel.ext fun w => ?_
    rw [wdg, mem_sep, mem_sdiff, mem_union, mem_inter, mem_inter, mem_pre, mem_pre, mem_pre, mem_pre]
    refine and_congr_right fun hw => ?_
    rw [app_lam hw, app_lam hw, mem_sdiff, mem_sdiff, and_iff_right (evn_mem hw), and_iff_right (odd_mem hw)]
    tauto
  obtain ⟨δ', -, hδ'⟩ := hW ∅ isOrd_empty
  obtain ⟨δ, h2, hδ⟩ := hW δ' hδ'.hasStrongEmb.1.1.1.1
  exact (h1.isDet hδ.hasStrongEmb hδ'.hasStrongEmb h2 evs).wadge_lip hA.1

/-- **The theorem of Martin and Monk for Lipschitz functions.** There is no sequence of universally Baire sets each of which is neither the preimage of the next one nor of its complement under
a Lipschitz function. -/
theorem IsUB.not_descending_lip [Countable V] (hW : ManyWoodin V) (hA : ∀ n, n ∈ (omega : V) → IsUB (app A n))
    (h : ∀ n, n ∈ (omega : V) → ∀ f, IsLip f → app A n ≠ SetModel.pre (Rl V) f (app A (succ n)) ∧ app A n ≠ SetModel.pre (Rl V) f (Rl V \ app A (succ n))) : False := by
  obtain ⟨g₀, -, h0⟩ := exists_fn (R := fun n f => IsContr f ∧ ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ app f y ∉ app A n)) (omega : V)
    (fun n hn => ((hA n hn).wadge_game_lip hW (hA _ (succ_mem_omega hn))).resolve_left fun ⟨f, hf, h1⟩ => (h n hn f hf).1 h1) (by prove_def)
  obtain ⟨g₁, -, h1⟩ := exists_fn (R := fun n f => IsContr f ∧ ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ app f y ∈ app A n)) (omega : V)
    (fun n hn => by
      obtain ⟨f, hf, h1⟩ := ((hA n hn).wadge_game_lip hW (hA _ (succ_mem_omega hn)).compl).resolve_left fun ⟨f, hf, h1⟩ => (h n hn f hf).2 h1
      refine ⟨f, hf, fun y hy => ?_⟩
      have h2 := h1 y hy
      rw [mem_sdiff, and_iff_right hy] at h2
      exact not_iff_not.1 h2) (by prove_def)
  obtain ⟨g, hg, h2⟩ := exists_isCts_flip h0 h1
  refine ((hA ∅ empty_mem_omega).pre hg).false_of_flip fun n hn z hz hzn => ?_
  rw [mem_pre, mem_pre, and_iff_right (mem_Rl.2 hz), and_iff_right (mem_Rl.2 (isFunc_flp hz))]
  exact h2 n hn z hz hzn

/-- **Two closed families of universally Baire sets are comparable.** -/
theorem IsClFam.subset_or_subset [Countable V] (hW : ManyWoodin V) (hP : IsClFam P) (hP' : IsClFam P') (h : ∀ B, B ∈ P → IsUB B) (h' : ∀ B, B ∈ P' → IsUB B) : P ⊆ P' ∨ P' ⊆ P := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨B, hB, hB'⟩ : ∃ B, B ∈ P ∧ B ∉ P' := by by_contra h1; exact hcon.1 fun B hB => by_contra fun h2 => h1 ⟨B, hB, h2⟩
  obtain ⟨C, hC, hC'⟩ : ∃ C, C ∈ P' ∧ C ∉ P := by by_contra h1; exact hcon.2 fun B hB => by_contra fun h2 => h1 ⟨B, hB, h2⟩
  rcases (h B hB).wadge_game_lip hW (h' C hC) with ⟨f, hf, h1⟩ | ⟨f, hf, h1⟩
  · exact hB' (h1 ▸ hP'.pre C f hC hf)
  · refine hC' ((?_ : SetModel.pre (Rl V) f (Rl V \ B) = C) ▸ hP.pre _ f (hP.compl B hB) hf.isLip)
    refine SetModel.ext fun y => ?_
    rw [mem_pre, mem_sdiff]
    exact ⟨fun h2 => (h1 y h2.1).2 h2.2.2, fun h2 => have hy := hP'.sub C hC y h2; ⟨hy, hf.1.app_mem hy, (h1 y hy).1 h2⟩⟩

/-- **A nonempty set of closed families of universally Baire sets has a least element.** -/
theorem exists_least_isClFam [Countable V] (hW : ManyWoodin V) (hS : ∀ P, P ∈ S → IsClFam P ∧ ∀ B, B ∈ P → IsUB B) (h0 : ∃ P, P ∈ S) : ∃ P, P ∈ S ∧ ∀ P', P' ∈ S → P ⊆ P' := by
  by_contra hcon
  obtain ⟨P₀, hP₀⟩ := h0
  have h1 : ∀ P, P ∈ S → ∃ P', P' ∈ S ∧ P' ⊆ P ∧ ∃ B, B ∈ P ∧ B ∉ P' := fun P hP => by
    obtain ⟨P', hP', h2⟩ : ∃ P', P' ∈ S ∧ ¬ P ⊆ P' := by by_contra h2; exact hcon ⟨P, hP, fun P' hP' => by_contra fun h3 => h2 ⟨P', hP', h3⟩⟩
    exact ⟨P', hP', ((hS P hP).1.subset_or_subset hW (hS P' hP').1 (hS P hP).2 (hS P' hP').2).resolve_left h2, by
      by_contra h3; exact h2 fun B hB => by_contra fun h4 => h3 ⟨B, hB, h4⟩⟩
  obtain ⟨F, hF, -, h2⟩ := exists_dc (S := S) (s₀ := P₀) (R := fun _ P P' => P' ⊆ P ∧ ∃ B, B ∈ P ∧ B ∉ P') (by prove_def) hP₀ fun n _ P hP => h1 P hP
  obtain ⟨A, -, hA⟩ := exists_fn (R := fun n B => B ∈ app F n ∧ B ∉ app F (succ n)) (omega : V) (fun n hn => (h2 n hn).2) (by prove_def)
  refine IsUB.not_descending_lip hW (A := A) (fun n hn => (hS _ (hF.app_mem hn)).2 _ (hA n hn).1) fun n hn f hf => ?_
  have h3 := (hS _ (hF.app_mem (succ_mem_omega hn))).1
  have h4 := (hA _ (succ_mem_omega hn)).1
  exact ⟨fun h5 => (hA n hn).2 (h5 ▸ h3.pre _ f h4 hf), fun h5 => (hA n hn).2 (h5 ▸ h3.pre _ f (h3.compl _ h4) hf)⟩

end ZFC

/-! ### Models with the same reals -/

namespace EndEmb

section

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) (hR : e (Rl W) = Rl U)

include hR

theorem map_sgc : e (sgc W) = sgc U := by
  rw [sgc, e.map_lam (F' := fun z => lam omega fun k => encn z (succ k)) fun z _ => by
    rw [e.map_lam (F' := fun k => encn (e z) (succ k)) fun k _ => by simp, e.map_omega], hR]
  rfl

theorem map_lip (y z : W) : e (lip (sgc W) y z) = lip (sgc U) (e y) (e z) := by
  rw [lip, e.map_lam (F' := fun k => app (e y) (app (app (sgc U) (e z)) k)) fun k _ => by simp [e.map_sgc hR], e.map_omega]
  rfl

/-- **Being a closed family is absolute** between models of ZF with the same reals. -/
theorem isClFam_iff {P : W} : IsClFam (e P) ↔ IsClFam P := by
  rw [isSegC_sgc.isClFam_iff, isSegC_sgc.isClFam_iff, ← hR, e.forall_mem, e.mem_iff]
  refine and_congr (forall_congr' fun B => imp_congr_right fun _ => e.subset_iff) (and_congr_right fun _ => and_congr ?_ ?_)
  · rw [e.forall_mem]
    exact forall_congr' fun B => imp_congr_right fun _ => by rw [← e.map_sdiff, e.mem_iff]
  · constructor
    · intro h B y hB hy
      obtain ⟨_, hC, h1⟩ := h (e B) (e y) (e.mem_iff.2 hB) (e.mem_iff.2 hy)
      obtain ⟨C, hC', rfl⟩ := e.mem_map.1 hC
      exact ⟨C, hC', fun z hz => by have := h1 (e z) (e.mem_iff.2 hz); rwa [e.mem_iff, ← e.map_lip hR, e.mem_iff] at this⟩
    · intro h B y hB hy
      obtain ⟨B, hB', rfl⟩ := e.mem_map.1 hB
      obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
      obtain ⟨C, hC, h1⟩ := h B y hB' hy'
      exact ⟨e C, e.mem_iff.2 hC, e.forall_mem.2 fun z hz => by rw [e.mem_iff, ← e.map_lip hR, e.mem_iff]; exact h1 z hz⟩

end

section

variable {W V : Type u} [L.Structure W] [IsZF W] [L.Structure V] [IsZFC V] [Countable V] (e : EndEmb W V) (hR : e (Rl W) = Rl V) (hW : ManyWoodin V)
  (hUB : ∀ B : W, B ⊆ Rl W → IsUB (e B))

include hR hW hUB

/-- Closed families are comparable in every transitive class that has the reals of the universe and only universally Baire sets of reals. -/
theorem isClFam_subset_or_subset {P P' : W} (hP : IsClFam P) (hP' : IsClFam P') : P ⊆ P' ∨ P' ⊆ P := by
  have h : ∀ {P : W}, IsClFam P → ∀ B, B ∈ e P → IsUB B := fun hP => e.forall_mem.2 fun B hB => hUB B (hP.sub B hB)
  exact (((e.isClFam_iff hR).2 hP).subset_or_subset hW ((e.isClFam_iff hR).2 hP') (h hP) (h hP')).imp e.subset_iff.1 e.subset_iff.1

/-- **A nonempty set of closed families has a least element** in every transitive class that has the reals of the universe and only universally Baire sets of reals. -/
theorem exists_least_isClFam {S : W} (hS : ∀ P, P ∈ S → IsClFam P) (h0 : ∃ P, P ∈ S) : ∃ P, P ∈ S ∧ ∀ P', P' ∈ S → P ⊆ P' := by
  obtain ⟨P, hP⟩ := h0
  obtain ⟨_, hQ, h1⟩ := SetModel.exists_least_isClFam (S := e S) hW (e.forall_mem.2 fun P hP => ⟨(e.isClFam_iff hR).2 (hS P hP), e.forall_mem.2 fun B hB => hUB B ((hS P hP).sub B hB)⟩)
    ⟨e P, e.mem_iff.2 hP⟩
  obtain ⟨Q, hQ', rfl⟩ := e.mem_map.1 hQ
  exact ⟨Q, hQ', fun P' hP' => e.subset_iff.1 (h1 _ (e.mem_iff.2 hP'))⟩

end

end EndEmb

end SetModel
