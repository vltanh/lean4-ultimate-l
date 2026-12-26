module

public import UltimateL.Basic.Determinacy.WadgeDeterminacy
public import UltimateL.Basic.Determinacy.ImagesOfReals

/-!
# Lipschitz functions and closed families of sets of reals

A function `f` from the reals to the reals is Lipschitz (`IsLip`) if the first `k` digits of `x` determine the first `k` digits of `f x`.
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

end ZF

end SetModel
