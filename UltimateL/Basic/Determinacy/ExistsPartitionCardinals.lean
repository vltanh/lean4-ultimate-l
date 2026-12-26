module

public import UltimateL.Basic.Determinacy.AdmissibleNorm
public import UltimateL.Basic.Determinacy.PartitionMeasures

/-!
# Partition cardinals are cofinal in `Θ`

Under AD there are partition cardinals (`IsPC`) above every ordinal below `Θ`, and they have the strong partition property `Hom l l` (`AD.exists_isPC`).

Let `f` be an admissible norm onto `κ` (`IsAdm`). A real `x` codes an ordinal below `κ` at some of the ordinals `β < κ` (`CdAt f β x`, with the value `vl f x β`). For an ordinal `ζ ≤ κ` the
pairs in `ζ × ω` are numbered by their ranks in the lexicographic order (`rkB ζ`). In Martin's game for a set `A` of functions on `ζ` the players give the reals `x` and `y`. If there is a least `β`
in the order type of `ζ × ω` at which one of them codes no ordinal, the first player wins if and only if `x` codes one at `β`. If there is none, the two reals give the function `mx f ζ x y` that
sends `ξ` to the supremum of the values of `x` and `y` in the block `ξ`, and the second player wins if and only if it is in `A` (`mPay`).

* `IsAdm.exists_isClub`: suppose that `cf d` sends each real that codes ordinals at the places up to `β`, with a bound below `κ`, to a real that codes one at `β`. Then there is a club `C`
  such that for every increasing `h : ζ × ω → C` with a code `x` the real `y = cf d x` codes ordinals everywhere, and `mx f ζ x y` is the function `bs ζ h` of the block suprema of `h`.
* `IsAdm.hom`: the partition relation `Hom κ ζ` for all ordinals `ζ ≤ κ`.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, Chapter 5.
* A. S. Kechris, E. M. Kleinberg, Y. N. Moschovakis, W. H. Woodin, *The axiom of determinacy, strong partition properties and nonsingular measures*, Cabal Seminar 77–79 (1981).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Values of codes -/

/-- The real `x` codes an ordinal at `β`. -/
def CdAt (f β x : V) : Prop := ∃ γ, x ∈ Rr f β γ

@[defn] protected theorem DP.cdAt {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => CdAt (f c) (g c) (h c) := by
  unfold SetModel.CdAt; prove_def

/-- The ordinal that `x` codes at `β`. -/
noncomputable def vl (f x β : V) : V := bigU (Gs f β x) fun p => app f (odd p)

@[defn] protected theorem DT.vl {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => vl (f c) (g c) (h c) := by
  unfold SetModel.vl; prove_def

theorem vl_eq {f x β γ : V} (h : x ∈ Rr f β γ) : vl f x β = γ := SetModel.ext fun z => by
  obtain ⟨-, ⟨p, hp⟩, h1⟩ := mem_Rr.1 h
  rw [vl, mem_bigU]
  exact ⟨fun ⟨q, hq, hz⟩ => by rwa [(h1 q hq).2] at hz, fun hz => ⟨p, hp, by rwa [(h1 p hp).2]⟩⟩

/-! ### Blocks -/

/-- The lexicographic order of `ζ × ω`. -/
noncomputable def blR (ζ : V) : V := lexR (memR ζ) ζ (memR omega) omega

@[defn] protected theorem DT.blR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => blR (f c) := by unfold SetModel.blR; prove_def

/-- The rank function of the lexicographic order of `ζ × ω`. -/
noncomputable def rkB (ζ : V) : V := wrk (blR ζ) (prod ζ omega)

@[defn] protected theorem DT.rkB {f : (Fin n → V) → V} (hf : DT f) : DT fun c => rkB (f c) := by unfold SetModel.rkB; prove_def

section Blocks

variable {ζ κ v w : V}

theorem isWellOn_blR (hζ : IsOrd ζ) : IsWellOn (blR ζ) (prod ζ omega) := isWellOn_lexR (isWellOn_memR hζ) (isWellOn_memR isOrd_omega)

theorem opair_mem_blR {ξ n ξ' n' : V} (hξ : ξ ∈ ζ) (hn : n ∈ (omega : V)) (hξ' : ξ' ∈ ζ) (hn' : n' ∈ (omega : V)) :
    opair (opair ξ n) (opair ξ' n') ∈ blR ζ ↔ ξ ∈ ξ' ∨ (ξ = ξ' ∧ n ∈ n') := by
  rw [blR, opair_mem_lexR, opair_mem_memR, opair_mem_memR]; simp only [hξ, hn, hξ', hn', true_and]

/-- The ranks of the elements of `ζ × ω` are below `κ`, for an uncountable regular cardinal `κ` and `ζ ≤ κ`. -/
theorem rkB_mem (hκ : SmallCard κ) (hζ : IsOrd ζ) (hζκ : ζ ⊆ κ) (hw : w ∈ prod ζ omega) : app (rkB ζ) w ∈ κ := by
  refine (isWellOn_blR hζ).wrk_mem hκ.1.isCard hw ?_
  obtain ⟨ξ, n, hξ, hn, rfl⟩ := mem_prod.1 hw
  refine SmallCard.subset (y := prod (succ ξ) omega) (fun v hv => ?_) (hκ.prod ⟨_, hκ.succ_mem (hζκ ξ hξ), .refl _⟩ hκ.omega_lt)
  obtain ⟨hv, h1⟩ := (mem_sep).1 hv
  obtain ⟨ξ', n', hξ', hn', rfl⟩ := mem_prod.1 hv
  refine opair_mem_prod.2 ⟨?_, hn'⟩
  rcases (opair_mem_blR hξ' hn' hξ hn).1 h1 with h2 | ⟨rfl, -⟩
  · exact mem_succ.2 (.inl h2)
  · exact mem_succ.2 (.inr rfl)

theorem ran_rkB_subset (hκ : SmallCard κ) (hζ : IsOrd ζ) (hζκ : ζ ⊆ κ) : ran (rkB ζ) ⊆ κ := fun β hβ => by
  obtain ⟨w, hw, rfl⟩ := (isWellOn_blR hζ).mem_ran_wrk.1 hβ
  exact rkB_mem hκ hζ hζκ hw

theorem Inc.app_mem_app {C h : V} (hh : Inc ζ C h) (hv : v ∈ prod ζ omega) (hw : w ∈ prod ζ omega) (h1 : opair v w ∈ blR ζ) : app h v ∈ app h w := by
  obtain ⟨ξ, n, hξ, hn, rfl⟩ := mem_prod.1 hv
  obtain ⟨ξ', n', hξ', hn', rfl⟩ := mem_prod.1 hw
  exact hh.2 ξ n ξ' n' hξ hn hξ' hn' ((opair_mem_blR hξ hn hξ' hn').1 h1)

/-- An increasing function on `ζ × ω` is above the rank function. -/
theorem Inc.rkB_subset {C h : V} (hκ : IsOrd κ) (hC : C ⊆ κ) (hζ : IsOrd ζ) (hh : Inc ζ C h) (hw : w ∈ prod ζ omega) : app (rkB ζ) w ⊆ app h w := by
  have hW := isWellOn_blR hζ
  refine hW.induction (P := fun w => app (rkB ζ) w ⊆ app h w) (fun w hw ih z hz => ?_) hw
  obtain ⟨v, hv, hvw, rfl⟩ := (hW.isRkOn_wrk.mem_iff hw).1 hz
  exact (hW.isOrd_wrk hv).mem_of_subset_of_mem (hκ.mem (hC _ (hh.1.app_mem hw))) (ih v hv hvw) (hh.app_mem_app hv hw hvw)

end Blocks

/-! ### Martin's game -/

/-- The function on `ζ` that sends `ξ` to the supremum of the ordinals that `x` and `y` code in the block `ξ`. -/
noncomputable def mx (f ζ x y : V) : V := lam ζ fun ξ => bigU omega fun n => vl f x (app (rkB ζ) (opair ξ n)) ∪ vl f y (app (rkB ζ) (opair ξ n))

@[defn] protected theorem DT.mx {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DT fun c => mx (f c) (g c) (h c) (k c) := by unfold SetModel.mx; prove_def

theorem mx_comm (f ζ x y : V) : mx f ζ x y = mx f ζ y x :=
  lam_congr fun ξ _ => bigU_congr fun n _ => SetModel.ext fun z => by rw [mem_union, mem_union, or_comm]

/-- The first player wins with the reals `x` and `y`: at the least place where one of them codes no ordinal, `x` codes one, or there is no such place and the function `mx f ζ x y` is not in `A`. -/
def MWin (f ζ A x y : V) : Prop :=
  (∃ β, β ∈ ran (rkB ζ) ∧ (CdAt f β x ∧ ¬ CdAt f β y) ∧ ∀ δ, δ ∈ β → CdAt f δ x ∧ CdAt f δ y) ∨
    ((∀ β, β ∈ ran (rkB ζ) → CdAt f β x ∧ CdAt f β y) ∧ mx f ζ x y ∉ A)

@[defn] protected theorem DP.mWin {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => MWin (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.MWin; prove_def

/-- The payoff of Martin's game. -/
noncomputable def mPay (f ζ A : V) : V := sep (Rl V) fun w => MWin f ζ A (evn w) (odd w)

theorem mPay_subset (f ζ A : V) : mPay f ζ A ⊆ Rl V := fun _ h => ((mem_sep).1 h).1

theorem jn_mem_mPay {f ζ A x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) : jn x y ∈ mPay f ζ A ↔ MWin f ζ A x y := by
  rw [mPay, mem_sep, and_iff_right (jn_mem hx hy), evn_jn hx hy, odd_jn hx hy]

/-- If `x` codes no ordinal at `β`, there is a least place where it codes none, and this place is at most `β`. -/
theorem exists_least_not_cdAt {f β x : V} (hβ : IsOrd β) (h : ¬ CdAt f β x) : ∃ δ, δ ∈ succ β ∧ ¬ CdAt f δ x ∧ ∀ η, η ∈ δ → CdAt f η x := by
  obtain ⟨δ, hδ, h1, h2⟩ := hβ.exists_least (P := fun δ => ¬ CdAt f δ x) h
  exact ⟨δ, (hδ.mem_succ_iff hβ).2 ((hβ.not_mem_iff hδ).1 fun h3 => h2 β h3 h), h1, fun η hη => not_not.1 (h2 η hη)⟩

namespace IsAdm

variable {κ f ζ d : V} (hf : IsAdm κ f)

include hf

/-- **The club of a strategy.** Suppose that `cf d` sends each real in `Sr f β γ` to a real that codes an ordinal at `β`, for all `β` in the order type of `ζ × ω` and all `γ ∈ κ`.
Then there is a club `C` such that for every increasing `h : ζ × ω → C` and every code `x` of `h` the real `y = cf d x` codes ordinals everywhere, and `mx f ζ x y` is the function of the
block suprema of `h`. -/
theorem exists_isClub (hκ : SmallCard κ) (hζ : IsOrd ζ) (hd : d ∈ Rl V)
    (H : ∀ β γ x, β ∈ ran (rkB ζ) → γ ∈ κ → x ∈ Sr f β γ → CdAt f β (cf d x)) :
    ∃ C, IsClub κ C ∧ ∀ h x, Inc ζ C h → x ∈ Rl V → (∀ w, w ∈ prod ζ omega → x ∈ Rr f (app (rkB ζ) w) (app h w)) →
      (∀ β, β ∈ ran (rkB ζ) → CdAt f β (cf d x)) ∧ mx f ζ x (cf d x) = bs ζ h := by
  classical
  have hκO := hf.isOrd
  have hW := isWellOn_blR hζ
  -- a bound for the ordinals that the answers to the reals in `Sr f β γ` code at `β`
  let F : V → V → V := fun β γ => if β ∈ ran (rkB ζ) then bigU (Q₁ f d β γ) fun q => succ (app f q) else ∅
  have hFd : DT fun c : Fin 2 → V => F (c 0) (c 1) := .ite (by prove_def) (by prove_def) (by prove_def)
  have hFd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) := fun {n f g} hf hg =>
    hFd.subst (t := ![f, g]) fun i => by fin_cases i <;> assumption
  have hF : ∀ β γ, β ∈ κ → γ ∈ κ → F β γ ∈ κ := fun β γ hβ hγ => by
    by_cases h1 : β ∈ ran (rkB ζ)
    · have hQ : Q₁ f d β γ ⊆ dom f := fun q hq => by
        obtain ⟨x, hx, p, hp, rfl⟩ := mem_Q₁.1 hq
        obtain ⟨η, hη⟩ := H β γ x h1 hγ hx
        exact ((mem_Rr.1 hη).2.2 p hp).1
      obtain ⟨α, hα, h2⟩ := hf.bound₁ d β γ hd hβ hγ hQ
      simp only [F, ite_eq_left h1]
      refine (isOrd_sUnion fun z hz => ?_).mem_of_subset_of_mem hκO (fun z hz => ?_) hα
      · obtain ⟨q, hq, rfl⟩ := (mem_repl).1 hz
        exact ((hκO.mem hα).mem (h2 q hq)).succ
      · obtain ⟨q, hq, hz⟩ := (mem_bigU).1 hz
        rcases mem_succ.1 hz with hz | rfl
        · exact (hκO.mem hα).trans hz (h2 q hq)
        · exact h2 q hq
    · simp only [F, ite_eq_right h1]; exact hκO.trans empty_mem_omega hκ.2.1
  have hmF : ∀ {β γ q}, β ∈ ran (rkB ζ) → q ∈ Q₁ f d β γ → app f q ∈ F β γ := fun hβ hq => by
    simp only [F, ite_eq_left hβ]; exact (mem_bigU).2 ⟨_, hq, mem_succ.2 (.inr rfl)⟩
  -- the closure points
  have hclub := isClub_closed hκ (F := fun δ => bigU (prod (succ δ) (succ δ)) fun p => succ (F (pfst p) (psnd p))) (by prove_def) fun δ hδ => by
    have h1 : SizeLt (succ δ) κ := ⟨_, hκ.succ_mem hδ, .refl _⟩
    refine hκ.sup_mem (hκ.prod h1 h1) (F := fun p => F (pfst p) (psnd p)) (by prove_def) fun p hp => ?_
    obtain ⟨β, γ, hβ, hγ, rfl⟩ := mem_prod.1 hp
    rw [pfst_opair, psnd_opair]
    exact hF β γ (hκO.trans hβ (hκ.succ_mem hδ)) (hκO.trans hγ (hκ.succ_mem hδ))
  refine ⟨_, hclub, ?_⟩
  have hC : ∀ α, α ∈ sep κ (fun α => (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → bigU (prod (succ β) (succ β)) (fun p => succ (F (pfst p) (psnd p))) ∈ α) →
      α ∈ κ ∧ ∀ β γ, β ∈ α → γ ∈ α → F β γ ∈ α := fun α hα => by
    obtain ⟨hα, -, h1⟩ := (mem_sep).1 hα
    have hαO := hκO.mem hα
    refine ⟨hα, fun β γ hβ hγ => hαO.trans ((mem_bigU).2 ⟨opair β γ, opair_mem_prod.2 ⟨?_, ?_⟩, ?_⟩) (h1 _ (hαO.union_mem hβ hγ))⟩
    · exact ((hαO.mem hβ).mem_succ_iff (hαO.mem (hαO.union_mem hβ hγ))).2 fun z hz => mem_union.2 (.inl hz)
    · exact ((hαO.mem hγ).mem_succ_iff (hαO.mem (hαO.union_mem hβ hγ))).2 fun z hz => mem_union.2 (.inr hz)
    · rw [pfst_opair, psnd_opair]; exact mem_succ.2 (.inr rfl)
  generalize sep κ (fun α => (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → bigU (prod (succ β) (succ β)) (fun p => succ (F (pfst p) (psnd p))) ∈ α) = C at hC
  intro h x hh hx hxh
  have hCκ : C ⊆ κ := fun α hα => (hC α hα).1
  have hhC : ∀ {w}, w ∈ prod ζ omega → app h w ∈ C := fun hw => hh.1.app_mem hw
  have hrh : ∀ {w}, w ∈ prod ζ omega → app (rkB ζ) w ⊆ app h w := fun hw => hh.rkB_subset hκO hCκ hζ hw
  have hran : ∀ {w}, w ∈ prod ζ omega → app (rkB ζ) w ∈ ran (rkB ζ) := fun hw => hW.mem_ran_wrk.2 ⟨_, hw, rfl⟩
  -- at the places up to the rank of `w`, `x` codes ordinals that are at most `h w`
  have hS : ∀ {w}, w ∈ prod ζ omega → x ∈ Sr f (app (rkB ζ) w) (app h w) := fun {w} hw => mem_Sr.2 ⟨hx, fun δ hδ => by
    rcases mem_succ.1 hδ with hδ | rfl
    · obtain ⟨v, hv, hvw, rfl⟩ := (hW.isRkOn_wrk.mem_iff hw).1 hδ
      exact ⟨_, mem_succ.2 (.inl (hh.app_mem_app hv hw hvw)), hxh v hv⟩
    · exact ⟨_, mem_succ.2 (.inr rfl), hxh w hw⟩⟩
  have hy : ∀ {w}, w ∈ prod ζ omega → CdAt f (app (rkB ζ) w) (cf d x) := fun hw => H _ _ x (hran hw) (hCκ _ (hhC hw)) (hS hw)
  refine ⟨fun β hβ => ?_, lam_congr fun ξ hξ => SetModel.ext fun z => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hW.mem_ran_wrk.1 hβ
    exact hy hw
  · rw [mem_bigU, mem_bigU]
    constructor
    · rintro ⟨n, hn, hz⟩
      have hw := opair_mem_prod.2 ⟨hξ, hn⟩
      rcases mem_union.1 hz with hz | hz
      · rw [vl_eq (hxh _ hw)] at hz; exact ⟨n, hn, hz⟩
      · -- the answer is below the next value of `h`
        obtain ⟨γ, hγ⟩ := hy hw
        rw [vl_eq hγ] at hz
        obtain ⟨-, ⟨p, hp⟩, h1⟩ := mem_Rr.1 hγ
        have hγF := hmF (hran hw) (mem_Q₁.2 ⟨x, hS hw, p, hp, rfl⟩)
        rw [(h1 p hp).2] at hγF
        have hn' := succ_mem_omega hn
        have hw' := opair_mem_prod.2 ⟨hξ, hn'⟩
        have h2 := hh.app_mem_app hw hw' ((opair_mem_blR hξ hn hξ hn').2 (.inr ⟨rfl, mem_succ.2 (.inr rfl)⟩))
        have hO := hκO.mem (hCκ _ (hhC hw'))
        have h3 := (hC _ (hhC hw')).2 _ _ ((hW.isOrd_wrk hw).mem_of_subset_of_mem hO (hrh hw) h2) h2
        exact ⟨succ n, hn', hO.trans hz (hO.trans hγF h3)⟩
    · rintro ⟨n, hn, hz⟩
      exact ⟨n, hn, mem_union.2 (.inl (by rwa [vl_eq (hxh _ (opair_mem_prod.2 ⟨hξ, hn⟩))]))⟩

/-- Every increasing function on `ζ × ω` with values below `κ` has a code. -/
theorem exists_code_inc (h : AD V) (hκ : SmallCard κ) (hζ : IsOrd ζ) (hζκ : ζ ⊆ κ) {C g : V} (hC : C ⊆ κ) (hg : Inc ζ C g) :
    ∃ x, x ∈ Rl V ∧ ∀ w, w ∈ prod ζ omega → x ∈ Rr f (app (rkB ζ) w) (app g w) := by
  have hW := isWellOn_blR hζ
  obtain ⟨k, hk, hk'⟩ := exists_fn_of_unique (R := fun β γ => ∃ w, w ∈ prod ζ omega ∧ app (rkB ζ) w = β ∧ γ = app g w) (ran (rkB ζ)) (fun β hβ => by
    obtain ⟨w, hw, h1⟩ := hW.mem_ran_wrk.1 hβ
    exact ⟨_, w, hw, h1, rfl⟩) (by
    rintro β - _ _ ⟨w, hw, h1, rfl⟩ ⟨w', hw', h2, rfl⟩
    rw [hW.wrk_inj hw hw' (h1.trans h2.symm)])
  obtain ⟨x, hx, h1⟩ := hf.exists_code h (ran_rkB_subset hκ hζ hζκ) (hk.isFunc fun β hβ => by
    obtain ⟨w, hw, -, h2⟩ := hk' β hβ
    rw [h2]; exact hC _ (hg.1.app_mem hw))
  refine ⟨x, hx, fun w hw => ?_⟩
  have hβ := hW.mem_ran_wrk.2 ⟨w, hw, rfl⟩
  obtain ⟨v, hv, h2, h3⟩ := hk' _ hβ
  have h4 := h1 _ hβ
  rwa [h3, hW.wrk_inj hv hw h2] at h4

/-- **The partition relation for the range of an admissible norm** (Martin). -/
theorem hom (h : AD V) (hω : omega ∈ κ) (hζ : IsOrd ζ) (hζκ : ζ ⊆ κ) : Hom κ ζ := by
  have hκ := (hf.isReg h).smallCard hω
  have hW := isWellOn_blR hζ
  have hranO : IsOrd (ran (rkB ζ)) := hW.isOrd_ran_wrk
  have hSr : ∀ {β γ x δ}, x ∈ Sr f β γ → δ ∈ succ β → CdAt f δ x := fun hx hδ => by
    obtain ⟨η, -, h1⟩ := (mem_Sr.1 hx).2 _ hδ
    exact ⟨η, h1⟩
  have hle : ∀ {β δ}, β ∈ ran (rkB ζ) → δ ∈ succ β → δ ∈ ran (rkB ζ) := fun hβ hδ => by
    rcases mem_succ.1 hδ with hδ | rfl
    · exact hranO.trans hδ hβ
    · exact hβ
  intro A _
  rcases h.codes (mPay_subset f ζ A) with ⟨d, hd, -, hwin⟩ | ⟨d, hd, -, hwin⟩
  · -- the first player wins
    have hwin' : ∀ y, y ∈ Rl V → MWin f ζ A (cf d y) y := fun y hy => (jn_mem_mPay (cf_mem hd hy) hy).1 (hwin y hy)
    obtain ⟨C, hC, h1⟩ := hf.exists_isClub hκ hζ hd fun β γ y hβ _ hy => by
      by_contra hcon
      obtain ⟨δ, hδ, h2, h3⟩ := exists_least_not_cdAt (hranO.mem hβ) hcon
      have hδr := hle hβ hδ
      rcases hwin' y (mem_Sr.1 hy).1 with ⟨η, hη, ⟨h4, h5⟩, h6⟩ | ⟨h4, -⟩
      · rcases (hranO.mem hη).trichotomy (hranO.mem hδr) with h7 | rfl | h7
        · exact h5 (hSr hy ((hranO.mem hβ).succ.trans h7 hδ))
        · exact h2 h4
        · exact h2 (h6 δ h7).1
      · exact h2 (h4 δ hδr).1
    refine ⟨C, hC, .inr fun g hg => ?_⟩
    obtain ⟨y, hy, h2⟩ := hf.exists_code_inc h hκ hζ hζκ hC.1 hg
    obtain ⟨h3, h4⟩ := h1 g y hg hy h2
    rw [← h4, mx_comm]
    rcases hwin' y hy with ⟨β, hβ, ⟨-, h5⟩, -⟩ | ⟨-, h5⟩
    · obtain ⟨w, hw, rfl⟩ := hW.mem_ran_wrk.1 hβ
      exact (h5 ⟨_, h2 w hw⟩).elim
    · exact h5
  · -- the second player wins
    have hwin' : ∀ x, x ∈ Rl V → ¬ MWin f ζ A x (cf d x) := fun x hx h1 => hwin x hx ((jn_mem_mPay hx (cf_mem hd hx)).2 h1)
    obtain ⟨C, hC, h1⟩ := hf.exists_isClub hκ hζ hd fun β γ x hβ _ hx => by
      by_contra hcon
      obtain ⟨δ, hδ, h2, h3⟩ := exists_least_not_cdAt (hranO.mem hβ) hcon
      exact hwin' x (mem_Sr.1 hx).1 (.inl ⟨δ, hle hβ hδ, ⟨hSr hx hδ, h2⟩, fun η hη => ⟨hSr hx ((hranO.mem hβ).succ.trans hη hδ), h3 η hη⟩⟩)
    refine ⟨C, hC, .inl fun g hg => ?_⟩
    obtain ⟨x, hx, h2⟩ := hf.exists_code_inc h hκ hζ hζκ hC.1 hg
    obtain ⟨h3, h4⟩ := h1 g x hg hx h2
    rw [← h4]
    by_contra hcon
    refine hwin' x hx (.inr ⟨fun β hβ => ⟨?_, h3 β hβ⟩, hcon⟩)
    obtain ⟨w, hw, rfl⟩ := hW.mem_ran_wrk.1 hβ
    exact ⟨_, h2 w hw⟩

/-- The range of an admissible norm is a partition cardinal, under AD. -/
theorem isPC (h : AD V) (hω : omega ∈ κ) : IsPC κ :=
  ⟨hf.isReg h, hω, (hf.isReg h).isCard, fun ζ hζ => hf.hom h hω (hf.isOrd.mem hζ) (hf.isOrd.1 ζ hζ)⟩

end IsAdm

/-- **Partition cardinals are cofinal in `Θ`**, under AD: above every ordinal below `Θ` there is a partition cardinal `l` below `Θ`, and it satisfies `l → (l)^l`. -/
theorem AD.exists_isPC (h : AD V) {θ μ : V} (hθ : IsTheta θ) (hμ : μ ∈ θ) : ∃ l, l ∈ θ ∧ μ ∈ l ∧ IsPC l ∧ Hom l l := by
  obtain ⟨κ, f, hκ, h1, hf⟩ := h.exists_isAdm hθ (hθ.isOrd.union_mem hμ hθ.omega_mem) fun z hz => mem_union.2 (.inr hz)
  have hω : (omega : V) ∈ κ := isOrd_omega.mem_of_subset_of_mem hf.isOrd (fun z hz => mem_union.2 (.inr hz)) h1
  exact ⟨κ, hκ, (hθ.isOrd.mem hμ).mem_of_subset_of_mem hf.isOrd (fun z hz => mem_union.2 (.inl hz)) h1, hf.isPC h hω,
    hf.hom h hω hf.isOrd (Subset.refl _)⟩

end SetModel
