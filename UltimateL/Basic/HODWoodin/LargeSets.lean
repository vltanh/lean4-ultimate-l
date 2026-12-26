module

public import UltimateL.Basic.HODWoodin.ReflectionFunction

/-!
# Large sets for the reflection function

Let `κ`, `F` and the filter of `ReflectionFunction` be given, for an ordinal `λ ∈ Θ`. Two players play reals `x` and `y`. The rows of `x` and `y` have to be codes
of statements that are true about `λ` and `κ` (legal reals), and the player who breaks this rule first loses. The outcome of a run without a fault is the least
`d ∈ κ` such that all these statements are true about `F d` and `d`. A set `T ⊆ κ` is large if some continuous function answers every `x` in such a way that the
outcome belongs to `T`.

## Main results

* `Ans Θ S l T c`: the continuous function with the code `c` answers the game on `T`. `Large Θ S l T`: there is such a code.
* `Large.of_ae`: whether a set is large depends only on its values for almost all `d`.
* `dich_of_cDet`: if the game on `T` is determined, then `T` or `κ \ T` is large (`Dich Θ S l T`).
* `takeControl`: for a relation `Q s λ' δ'` whose negation is `Σ₁`, if the elements `s` of `Q` at `λ` and `κ` are answers, then some `d ∈ κ` belongs to all sets `T`
  that have an answer `s` with `Q s λ κ` and `Q s (F d) d`.
* `Large.exists_nat`: countably many large sets have a common element, for which any given statement about almost all `d` is true. `Large.exists₃` is the case of
  three sets, and `Large.not_compl` says that a set and its complement are not both large.

## References

* [KW] P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory, Sections 4 and 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### The game -/

section Defs

variable [IsZF V]

/-- The outcome of a run of the game. -/
noncomputable def outc (Θ S l x y : V) : V :=
  lst fun d => d ∈ kp Θ S ∧ ∀ i, i ∈ (omega : V) → row i x ∈ Ug Θ S l d ∧ row i y ∈ Ug Θ S l d

@[defn] protected theorem DT.outc {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => outc (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.outc; prove_def

/-- The second player wins the run `x, y` of the game on `T`. -/
def Jg (Θ S l T x y : V) : Prop :=
  (∀ k, k ∈ (omega : V) → (∀ i, i ∈ succ k → row i x ∈ Ug Θ S l (kp Θ S)) → row k y ∈ Ug Θ S l (kp Θ S)) ∧
    ((∀ k, k ∈ (omega : V) → row k x ∈ Ug Θ S l (kp Θ S)) → outc Θ S l x y ∈ T)

@[defn] protected theorem DP.jg {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => Jg (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.Jg; prove_def

/-- The continuous function with the code `s` answers the game on `T`. -/
def Ans (Θ S l T s : V) : Prop := s ∈ Rl V ∧ IsCts (lam (Rl V) (cf s)) ∧ ∀ x, x ∈ Rl V → Jg Θ S l T x (cf s x)

@[defn] protected theorem DP.ans {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => Ans (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.Ans; prove_def

/-- The set `T` is large: some continuous function answers the game on `T`. -/
def Large (Θ S l T : V) : Prop := ∃ s, Ans Θ S l T s

@[defn] protected theorem DP.large {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => Large (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.Large; prove_def

/-- The payoff of the game on `T`, for the first player. -/
noncomputable def gPay (Θ S l T : V) : V := sep (Rl V) fun w => ¬ Jg Θ S l T (evn w) (odd w)

@[defn] protected theorem DT.gPay {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => gPay (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.gPay; prove_def

/-- The set `T` or its complement in `κ` is large. -/
def Dich (Θ S l T : V) : Prop := Large Θ S l T ∨ Large Θ S l (kp Θ S \ T)

@[defn] protected theorem DP.dich {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => Dich (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.Dich; prove_def

theorem outc_symm (Θ S l x y : V) : outc Θ S l x y = outc Θ S l y x := by
  unfold outc
  exact congrArg lst (funext fun d => propext (and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => and_comm))

theorem jn_mem_gPay {Θ S l T x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) : jn x y ∈ gPay Θ S l T ↔ ¬ Jg Θ S l T x y := by
  rw [gPay, mem_sep, and_iff_right (jn_mem hx hy), evn_jn hx hy, odd_jn hx hy]

theorem Ug_subset {Θ S l d z : V} (h : z ∈ Ug Θ S l d) : z ∈ Rl V := (mem_Ug.1 h).1

end Defs

section Uniform

@[defnu] protected theorem UT.outc {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UT fun A c => outc (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.outc; prove_up

@[defnu] protected theorem UP.jg {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UP fun A c => Jg (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by unfold SetModel.Jg; prove_up

@[defnu] protected theorem UP.ans {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => Ans (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.Ans; prove_up

@[defnu] protected theorem UP.large {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UP fun A c => Large (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.Large; prove_up

@[defnu] protected theorem UT.gPay {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => gPay (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.gPay; prove_up

@[defnu] protected theorem UP.dich {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UP fun A c => Dich (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.Dich; prove_up

end Uniform

section Game

variable [IsZFC V] {Θ S l : V} (D : Dat Θ S) (hl : l ∈ Θ)

include D hl

/-- A run without a fault has an outcome below `κ`. -/
theorem outc_spec {x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (h : ∀ i, i ∈ (omega : V) → row i x ∈ Ug Θ S l (kp Θ S))
    (h' : ∀ i, i ∈ (omega : V) → row i y ∈ Ug Θ S l (kp Θ S)) :
    outc Θ S l x y ∈ kp Θ S ∧ (∀ i, i ∈ (omega : V) → row i x ∈ Ug Θ S l (outc Θ S l x y) ∧ row i y ∈ Ug Θ S l (outc Θ S l x y)) ∧
      ∀ d, d ∈ outc Θ S l x y → ¬ ∀ i, i ∈ (omega : V) → row i x ∈ Ug Θ S l d ∧ row i y ∈ Ug Θ S l d := by
  obtain ⟨d, hd, h1, h2⟩ := ((ae_rows D hl hx h).and D hl (ae_rows D hl hy h')).exists D hl
  have hO := (isStg_kp D).isOrd
  obtain ⟨-, ⟨h3, h4⟩, h5⟩ := lst_spec (P := fun d => d ∈ kp Θ S ∧ ∀ i, i ∈ (omega : V) → row i x ∈ Ug Θ S l d ∧ row i y ∈ Ug Θ S l d) (hO.mem hd)
    ⟨hd, fun i hi => ⟨h1 i hi, h2 i hi⟩⟩
  exact ⟨h3, h4, fun d hd h6 => h5 d hd ⟨hO.trans hd h3, h6⟩⟩

/-- There is a legal real. -/
theorem exists_legal : ∃ z, z ∈ Ug Θ S l (kp Θ S) :=
  let ⟨z, hz, _⟩ := ae_of_sg D hl (R := fun a _ => a = a) (.of_dl (.eq D (.var D 0) (.var D 0))) rfl
  ⟨z, hz⟩

omit [IsZFC V] D hl in
theorem isCts_cf_jn [IsZF V] {c z : V} (hc : c ∈ Rl V) (h : IsCts (lam (Rl V) (cf c))) (hz : z ∈ Rl V) : IsCts (lam (Rl V) fun x => jn z (cf c (jn z x))) := by
  have h1 := (isCts_jn_right hz).comp (h.comp (isCts_jn_right hz))
  rwa [lam_congr (F' := fun x => jn z (cf c (jn z x))) fun x hx => by
    rw [app_lam hx, app_lam (F := fun x => jn z x) hx, app_lam (jn_mem hz hx), app_lam (F := fun x => jn z x) (cf_mem hc (jn_mem hz hx))] ] at h1

omit D hl in
theorem mem_sep_Ug {T z d : V} : d ∈ sep T (fun d => z ∈ Ug Θ S l d) ↔ d ∈ T ∧ z ∈ Ug Θ S l d := mem_sep

/-- The statement with the code `z` can be added to the answers. -/
theorem Large.inter_Ug {T z : V} (h : Large Θ S l T) (hz : z ∈ Ug Θ S l (kp Θ S)) : Large Θ S l (sep T fun d => z ∈ Ug Θ S l d) := by
  obtain ⟨c, hc, h1, h2⟩ := h
  have hzR := Ug_subset hz
  obtain ⟨s, hs, h3⟩ := exists_code_cts (isCts_cf_jn hc h1 hzR)
  have h4 : ∀ x, x ∈ Rl V → cf s x = jn z (cf c (jn z x)) := fun x hx => by rw [h3 x hx, app_lam hx]
  refine ⟨s, hs, by rw [lam_cf_eq (isCts_cf_jn hc h1 hzR) h3]; exact isCts_cf_jn hc h1 hzR, fun x hx => ?_⟩
  have hx' := jn_mem hzR hx
  have hy := cf_mem hc hx'
  obtain ⟨h5, h6⟩ := h2 _ hx'
  rw [h4 x hx]
  have h7 : ∀ {w : V}, w ∈ Rl V → ∀ {P : V → Prop}, (∀ i, i ∈ (omega : V) → P (row i (jn z w))) ↔ P z ∧ ∀ i, i ∈ (omega : V) → P (row i w) := fun {w} hw {P} => by
    refine ⟨fun h => ⟨row_empty_jn hzR hw ▸ h ∅ empty_mem_omega, fun i hi => row_succ_jn hzR hw hi ▸ h _ (succ_mem_omega hi)⟩, fun ⟨h, h'⟩ i hi => ?_⟩
    rcases omega_cases hi with rfl | ⟨j, hj, rfl⟩
    · rwa [row_empty_jn hzR hw]
    · rw [row_succ_jn hzR hw hj]; exact h' j hj
  have h8 : ∀ d, (∀ i, i ∈ (omega : V) → row i x ∈ Ug Θ S l d ∧ row i (jn z (cf c (jn z x))) ∈ Ug Θ S l d) ↔
      ∀ i, i ∈ (omega : V) → row i (jn z x) ∈ Ug Θ S l d ∧ row i (cf c (jn z x)) ∈ Ug Θ S l d := fun d => by
    have h9 := h7 hx (P := fun w => w ∈ Ug Θ S l d)
    have h10 := h7 hy (P := fun w => w ∈ Ug Θ S l d)
    constructor
    · exact fun h i hi => ⟨h9.2 ⟨(h10.1 fun i hi => (h i hi).2).1, fun i hi => (h i hi).1⟩ i hi, (h10.1 fun i hi => (h i hi).2).2 i hi⟩
    · exact fun h i hi => ⟨(h9.1 fun i hi => (h i hi).1).2 i hi, h10.2 ⟨(h9.1 fun i hi => (h i hi).1).1, fun i hi => (h i hi).2⟩ i hi⟩
  have h9 : outc Θ S l x (jn z (cf c (jn z x))) = outc Θ S l (jn z x) (cf c (jn z x)) := by
    unfold outc; exact congrArg lst (funext fun d => propext (and_congr_right fun _ => h8 d))
  refine ⟨fun k hk h => ?_, fun h => ?_⟩
  · rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
    · rwa [row_empty_jn hzR hy]
    · rw [row_succ_jn hzR hy hj]
      refine h5 j hj fun i hi => ?_
      rcases omega_cases (mem_omega_subset (succ_mem_omega hj) i hi) with rfl | ⟨i', hi', rfl⟩
      · rwa [row_empty_jn hzR hx]
      · rw [row_succ_jn hzR hx hi']
        exact h i' ((isOrd_of_mem_omega (succ_mem_omega (succ_mem_omega hj))).trans (mem_succ.2 (.inr rfl)) (mem_succ.2 (.inl hi)))
  · have h10 : ∀ i, i ∈ (omega : V) → row i (jn z x) ∈ Ug Θ S l (kp Θ S) := (h7 hx (P := fun w => w ∈ Ug Θ S l (kp Θ S))).2 ⟨hz, h⟩
    obtain ⟨h11, h12, -⟩ := outc_spec D hl hx' hy h10 fun k hk => h5 k hk fun i hi => h10 i (mem_omega_subset (succ_mem_omega hk) i hi)
    have h13 := (h12 ∅ empty_mem_omega).1
    rw [row_empty_jn hzR hx] at h13
    rw [h9]
    exact mem_sep_Ug.2 ⟨h6 h10, h13⟩

/-- A set that contains almost all elements of a large set is large. -/
theorem Large.of_ae {T T' : V} {P : V → Prop} (h : Large Θ S l T) (h' : Ae Θ S l P) (h'' : ∀ d, d ∈ kp Θ S → d ∈ T → P d → d ∈ T') : Large Θ S l T' := by
  obtain ⟨z, hz, h1⟩ := h'
  obtain ⟨s, hs, h2, h3⟩ := h.inter_Ug D hl hz
  refine ⟨s, hs, h2, fun x hx => ⟨(h3 x hx).1, fun h4 => ?_⟩⟩
  have h5 := (outc_spec D hl hx (cf_mem hs hx) h4 fun k hk => (h3 x hx).1 k hk fun i hi => h4 i (mem_omega_subset (succ_mem_omega hk) i hi)).1
  obtain ⟨h6, h7⟩ := mem_sep_Ug.1 ((h3 x hx).2 h4)
  exact h'' _ h5 h6 (h1 _ h5 h7)

theorem Large.mono {T T' : V} (h : Large Θ S l T) (h' : ∀ d, d ∈ kp Θ S → d ∈ T → d ∈ T') : Large Θ S l T' := by
  obtain ⟨z, hz⟩ := exists_legal D hl
  exact h.of_ae D hl (P := fun _ => True) ⟨z, hz, fun _ _ _ => trivial⟩ fun d hd h1 _ => h' d hd h1

/-- The ordinal `κ` is large. -/
theorem large_kp : Large Θ S l (kp Θ S) := by
  obtain ⟨z, hz⟩ := exists_legal D hl
  have hzR := Ug_subset hz
  obtain ⟨w, hw, h⟩ := exists_row (f := lam omega fun _ => z) ((isFn_lam _).isFunc fun i hi => by rwa [app_lam hi])
  obtain ⟨s, hs, h1⟩ := exists_code_cts (isCts_const hw)
  have h2 : ∀ x, x ∈ Rl V → cf s x = w := fun x hx => by rw [h1 x hx, app_lam (F := fun _ => w) hx]
  have h3 : ∀ i, i ∈ (omega : V) → row i w ∈ Ug Θ S l (kp Θ S) := fun i hi => by rwa [h i hi, app_lam (F := fun _ => z) hi]
  refine ⟨s, hs, by rw [lam_cf_eq (isCts_const hw) h1]; exact isCts_const hw, fun x hx => ?_⟩
  rw [h2 x hx]
  exact ⟨fun k hk _ => h3 k hk, fun h => (outc_spec D hl hx hw h h3).1⟩

/-- A set that contains almost all `d` is large. -/
theorem large_of_ae {T : V} (h : Ae Θ S l fun d => d ∈ T) : Large Θ S l T := (large_kp D hl).of_ae D hl h fun _ _ _ h => h

/-- **The dichotomy.** If the game on `T` is determined, then `T` or its complement is large. -/
theorem dich_of_cDet {T : V} (h : CDet (gPay Θ S l T)) : Dich Θ S l T := by
  rcases h with ⟨c, hc, h1, h2⟩ | ⟨c, hc, h1, h2⟩
  · refine .inr ⟨c, hc, h1.isCts, fun y hy => ?_⟩
    have hx := cf_mem hc hy
    have h3 := (jn_mem_gPay hx hy).1 (h2 y hy)
    have hO := isOrd_omega (V := V)
    have h4 : ∀ k, k ∈ (omega : V) → (∀ i, i ∈ succ k → row i y ∈ Ug Θ S l (kp Θ S)) → row k (cf c y) ∈ Ug Θ S l (kp Θ S) := fun k hk h4 => by
      by_contra h5
      refine h3 ⟨fun m hm h6 => ?_, fun h6 => (h5 (h6 k hk)).elim⟩
      have h7 : m ∈ k := by
        rcases (hO.mem hm).trichotomy (hO.mem hk) with h8 | rfl | h8
        · exact h8
        · exact (h5 (h6 m (by simp))).elim
        · exact (h5 (h6 k (mem_succ.2 (.inl h8)))).elim
      exact h4 m (mem_succ.2 (.inl h7))
    refine ⟨h4, fun h5 => ?_⟩
    have h6 : ∀ k, k ∈ (omega : V) → row k (cf c y) ∈ Ug Θ S l (kp Θ S) := fun k hk => h4 k hk fun i hi => h5 i (mem_omega_subset (succ_mem_omega hk) i hi)
    refine mem_sdiff.2 ⟨(outc_spec D hl hy hx h5 h6).1, fun h7 => h3 ⟨fun k hk _ => h5 k hk, fun _ => ?_⟩⟩
    rwa [outc_symm]
  · exact .inl ⟨c, hc, h1, fun x hx => not_not.1 fun h3 => h2 x hx ((jn_mem_gPay hx (cf_mem hc hx)).2 h3)⟩

/-- The dichotomy for `T` depends only on almost all elements. -/
theorem Dich.of_ae {T T' : V} (h : Dich Θ S l T) (h' : Ae Θ S l fun d => d ∈ T ↔ d ∈ T') : Dich Θ S l T' :=
  h.imp (fun h => h.of_ae D hl h' fun _ _ h1 h2 => h2.1 h1) fun h => h.of_ae D hl h' fun _ hd h1 h2 => mem_sdiff.2 ⟨hd, fun h3 => (mem_sdiff.1 h1).2 (h2.2 h3)⟩

/-! ### Taking control -/

omit D hl in
/-- A sequence of reals in which each entry is a function `H` of its number and of a real that has the previous entries as rows. -/
theorem exists_seq_rows {z : V} (hz : z ∈ Rl V) {H : V → V → V} (hH : ∀ k, k ∈ (omega : V) → ∀ w, w ∈ Rl V → H k w ∈ Rl V)
    (hd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => H (f c) (g c)) :
    ∃ x, x ∈ Rl V ∧ row ∅ x = z ∧ ∀ k, k ∈ (omega : V) → ∃ w, w ∈ Rl V ∧ (∀ i, i ∈ succ k → row i w = row i x) ∧ row (succ k) x = H k w := by
  have h1 : ∀ p, p ∈ prod omega (Rl V) → ∃ w', w' ∈ Rl V ∧ ∀ k, k ∈ (omega : V) → ∀ w, p = opair k w → (∀ i, i ∈ succ k → row i w' = row i w) ∧ row (succ k) w' = H k w := by
    intro p hp
    obtain ⟨k, w, hk, hw, rfl⟩ := mem_prod.1 hp
    obtain ⟨f, hf, h1⟩ := exists_fn (R := fun i y => (i ∈ succ k → y = row i w) ∧ (i ∉ succ k → y = H k w)) (omega : V) fun i _ => by
      by_cases hi : i ∈ succ k
      · exact ⟨_, fun _ => rfl, fun h => (h hi).elim⟩
      · exact ⟨_, fun h => (hi h).elim, fun _ => rfl⟩
    obtain ⟨w', hw', h2⟩ := exists_row (hf.isFunc fun i hi => by
      by_cases h : i ∈ succ k
      · rw [(h1 i hi).1 h]; exact row_mem hw hi
      · rw [(h1 i hi).2 h]; exact hH k hk w hw)
    refine ⟨w', hw', fun k' _ w₁ h3 => ?_⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
    have h4 := succ_mem_omega hk
    exact ⟨fun i hi => by rw [h2 i (mem_omega_subset h4 i hi), (h1 i (mem_omega_subset h4 i hi)).1 hi],
      by rw [h2 _ h4, (h1 _ h4).2 (mem_irrefl _)]⟩
  obtain ⟨g, -, h2⟩ := exists_fn (prod omega (Rl V)) h1
  obtain ⟨W, hW, h0, hs⟩ : ∃ W : V → V, (∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => W (f c)) ∧ W ∅ = jn z z ∧
      ∀ k, k ∈ (omega : V) → W (succ k) = app g (opair k (W k)) :=
    ⟨natRec (jn z z) fun k w => app g (opair k w), fun hf => by prove_def, natRec_empty (by prove_def), fun k hk => natRec_succ (H := fun k w => app g (opair k w)) (by prove_def) hk⟩
  have h3 : ∀ k, k ∈ (omega : V) → W k ∈ Rl V := fun k hk => omega_induction (P := fun k => W k ∈ Rl V) (by prove_def) (h0 ▸ jn_mem hz hz)
    (fun k hk ih => by rw [hs k hk]; exact (h2 _ (mem_prod.2 ⟨k, _, hk, ih, rfl⟩)).1) hk
  have h4 : ∀ k, k ∈ (omega : V) → (∀ i, i ∈ succ k → row i (W (succ k)) = row i (W k)) ∧ row (succ k) (W (succ k)) = H k (W k) := fun k hk => by
    rw [hs k hk]; exact (h2 _ (mem_prod.2 ⟨_, _, hk, h3 k hk, rfl⟩)).2 _ hk _ rfl
  have h5 : ∀ k, k ∈ (omega : V) → ∀ i, i ∈ succ k → row i (W k) = row i (W i) := fun k hk =>
    omega_induction (P := fun k => ∀ i, i ∈ succ k → row i (W k) = row i (W i)) (by prove_def)
      (fun i hi => by rcases mem_succ.1 hi with hi | rfl; exacts [(notMem_empty _ hi).elim, rfl])
      (fun k hk ih i hi => by rcases mem_succ.1 hi with hi | rfl; exacts [((h4 k hk).1 i hi).trans (ih i hi), rfl]) hk
  obtain ⟨x, hx, h6⟩ := exists_row (f := lam omega fun k => row k (W k)) ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact row_mem (h3 k hk) hk)
  have h7 : ∀ k, k ∈ (omega : V) → row k x = row k (W k) := fun k hk => by rw [h6 k hk, app_lam hk]
  refine ⟨x, hx, by rw [h7 _ empty_mem_omega, h0, row_empty_jn hz hz], fun k hk => ⟨W k, h3 k hk, fun i hi => ?_, ?_⟩⟩
  · rw [h5 k hk i hi, h7 i (mem_omega_subset (succ_mem_omega hk) i hi)]
  · rw [h7 _ (succ_mem_omega hk), (h4 k hk).2]

/-- **Taking control.** Let the negation of `Q s λ' δ'` be a `Σ₁` relation, and let every `s` with `Q s λ κ` be an answer. For almost all `d` in the sense of a
given statement, there is such a `d` that belongs to all `T` with an answer `s` that satisfies `Q s λ κ` and `Q s (F d) d`. -/
theorem takeControl {Q : V → V → V → Prop} {P : V → Prop}
    (hQ : Sg Θ S (fun c : Fin 3 → V => c 0 ∈ Rl V ∧ Dm Θ S (c 1) (c 2)) fun c => ¬ Q (c 0) (c 1) (c 2))
    (hA : ∀ s, s ∈ Rl V → Q s l (kp Θ S) → ∃ T, Ans Θ S l T s) (h : Ae Θ S l P) :
    ∃ d, d ∈ kp Θ S ∧ P d ∧ ∀ s T, Ans Θ S l T s → Q s l (kp Θ S) → Q s (Fl Θ S l d) d → d ∈ T := by
  obtain ⟨z₀, hz₀, hP⟩ := h
  have hz₀R := Ug_subset hz₀
  let R : V → V → V → Prop := fun y a d => ∀ s, s ∈ Rl V → ∀ x, x ∈ Rl V → ¬ Q s a d ∨ (∃ i, i ∈ succ (tg y) ∧ ¬ row i x = row i (odd y)) ∨ Tr Θ S (row (tg y) (cf s x)) a d
  have hω : ∀ {i y : V}, y ∈ Rl V → i ∈ succ (tg y) → i ∈ (omega : V) := fun hy hi => mem_omega_subset (succ_mem_omega (tg_mem hy)) _ hi
  have hR : Sg Θ S (fun c : Fin 3 → V => c 0 ∈ Rl V ∧ Dm Θ S (c 1) (c 2)) fun c => R (c 0) (c 1) (c 2) :=
    .ball D (.reals D) (fun _ _ _ => D.real) (.ball D (.reals D) (fun _ _ _ => D.real) (.or D
      (hQ.comp₃ D (P := fun s a d => ¬ Q s a d) (N := fun s a d => s ∈ Rl V ∧ Dm Θ S a d) (.var D 3) (.var D 1) (.var D 2) fun _ _ h => ⟨h.1.2, h.1.1.2⟩)
      (.or D (.of_dl (.bex D (.succ D (.tg D (.var D 0))) (fun _ _ h => D.sizeLt (D.card.isOrd.trans (succ_mem_omega (tg_mem h.1.1.1)) D.card.2.1))
        (.not (.eq D (.row D (.var D 5) (.var D 4) fun _ _ h => ⟨hω h.1.1.1.1 h.2, h.1.2⟩)
          (.row D (.var D 5) (.odd D (.var D 0) fun _ _ h => h.1.1.1.1) fun _ _ h => ⟨hω h.1.1.1.1 h.2, odd_mem h.1.1.1.1⟩)))))
        (.tr D (.row D (.tg D (.var D 0)) (.cf D (.var D 3) (.var D 4) fun _ _ h => ⟨h.1.2, h.2⟩) fun _ _ h => ⟨tg_mem h.1.1.1, cf_mem h.1.2 h.2⟩) (.var D 1) (.var D 2)))))
  obtain ⟨m, hm, r, hr, h1⟩ := Sg.exists_code D (N := fun y a d => y ∈ Rl V ∧ Dm Θ S a d) hR
  have hrm : ∀ {k w : V}, k ∈ (omega : V) → w ∈ Rl V → mk m (jn r (mk k w)) ∈ Rl V := fun hk hw => mk_mem hm (jn_mem hr (mk_mem hk hw))
  have h2 : ∀ {k w d : V}, k ∈ (omega : V) → w ∈ Rl V → d ∈ succ (kp Θ S) → (mk m (jn r (mk k w)) ∈ Ug Θ S l d ↔ R (mk k w) (Fl Θ S l d) d) := fun {k w d} hk hw hd => by
    have h3 := dm_Fl D hl hd
    rw [mem_Ug, and_iff_right (hrm hk hw)]
    exact (h1 _ (mk_mem hk hw) _ _ (ord_mem_Vs (Fn.isLim D) h3.1) (ord_mem_Vs (Fn.isLim D) (h3.mem D)) ⟨mk_mem hk hw, h3⟩).symm
  obtain ⟨x, hx, h3, h4⟩ := exists_seq_rows hz₀R (H := fun k w => mk m (jn r (mk k w))) (fun k hk w hw => hrm hk hw) fun hf hg => by prove_def
  have h5 : ∀ {k}, k ∈ (omega : V) → ∀ i, i ∈ succ k → row i x ∈ Ug Θ S l (kp Θ S) := fun hk =>
    omega_induction (P := fun k => ∀ i, i ∈ succ k → row i x ∈ Ug Θ S l (kp Θ S)) (by prove_def)
      (fun i hi => by rcases mem_succ.1 hi with hi | rfl; exacts [(notMem_empty _ hi).elim, h3 ▸ hz₀])
      (fun k hk ih i hi => by
        rcases mem_succ.1 hi with hi | rfl
        · exact ih i hi
        obtain ⟨w, hw, h6, h7⟩ := h4 k hk
        rw [h7, h2 hk hw (by simp), Fl_kp]
        intro s hs y hy
        by_cases h8 : Q s l (kp Θ S)
        · obtain ⟨T, hT⟩ := hA s hs h8
          rw [tg_mk hk hw, odd_mk hk hw]
          by_cases h9 : ∀ i, i ∈ succ k → row i y = row i w
          · have := (mem_Ug.1 ((hT.2.2 y hy).1 k hk fun i hi => by rw [h9 i hi, h6 i hi]; exact ih i hi)).2
            rw [Fl_kp] at this
            exact .inr (.inr this)
          · push Not at h9
            exact .inr (.inl h9)
        · exact .inl h8) hk
  have h6 : ∀ k, k ∈ (omega : V) → row k x ∈ Ug Θ S l (kp Θ S) := fun k hk => h5 hk k (by simp)
  obtain ⟨hd, h7, h8⟩ := outc_spec D hl hx hx h6 h6
  refine ⟨outc Θ S l x x, hd, hP _ hd (h3 ▸ (h7 ∅ empty_mem_omega).1), fun s T hT hQ1 hQ2 => ?_⟩
  have hs := hT.1
  have h9 : ∀ k, k ∈ (omega : V) → row k (cf s x) ∈ Ug Θ S l (outc Θ S l x x) := fun k hk => by
    obtain ⟨w, hw, h10, h11⟩ := h4 k hk
    have h12 := (h7 _ (succ_mem_omega hk)).1
    rw [h11, h2 hk hw (mem_succ.2 (.inl hd))] at h12
    have h13 := h12 s hs x hx
    rw [tg_mk hk hw, odd_mk hk hw] at h13
    exact mem_Ug.2 ⟨row_mem (cf_mem hs hx) hk, (h13.resolve_left fun h => h hQ2).resolve_left fun ⟨i, hi, h⟩ => h (h10 i hi).symm⟩
  have h10 : outc Θ S l x (cf s x) = outc Θ S l x x := by
    have hO := (isStg_kp D).isOrd
    obtain ⟨h11, h12, h13⟩ := outc_spec D hl hx (cf_mem hs hx) h6 fun k hk => (hT.2.2 x hx).1 k hk (h5 hk)
    rcases (hO.mem h11).trichotomy (hO.mem hd) with h | h | h
    · exact (h8 _ h fun i hi => ⟨(h12 i hi).1, (h12 i hi).1⟩).elim
    · exact h
    · exact (h13 _ h fun i hi => ⟨(h7 i hi).1, h9 i hi⟩).elim
  exact h10 ▸ (hT.2.2 x hx).2 h6

/-- Countably many large sets have a common element, for which a given statement about almost all `d` is true. -/
theorem Large.exists_nat {T : V} (h : ∀ k, k ∈ (omega : V) → Large Θ S l (app T k)) {P : V → Prop} (h' : Ae Θ S l P) :
    ∃ d, d ∈ kp Θ S ∧ P d ∧ ∀ k, k ∈ (omega : V) → d ∈ app T k := by
  obtain ⟨g, hg, h1⟩ := exists_fn (R := fun k s => Ans Θ S l (app T k) s) omega h
  obtain ⟨w, hw, h2⟩ := exists_row (hg.isFunc fun k hk => (h1 k hk).1)
  obtain ⟨d, hd, hP, h3⟩ := takeControl D hl (Q := fun s _ _ => ∃ k, k ∈ (omega : V) ∧ s = row k w)
    (.of_dl (.not (.bex D (.omega D) (fun _ _ _ => D.card.omega_lt) (.eq D (.var D 0) (.row D (.var D 3) (.real D hw) fun _ _ h => ⟨h.2, hw⟩)))))
    (fun s _ ⟨k, hk, hs⟩ => ⟨_, hs ▸ h2 k hk ▸ h1 k hk⟩) h'
  exact ⟨d, hd, hP, fun k hk => h3 _ _ (h1 k hk) ⟨k, hk, (h2 k hk).symm⟩ ⟨k, hk, (h2 k hk).symm⟩⟩

theorem Large.exists₃ {T₁ T₂ T₃ : V} (h₁ : Large Θ S l T₁) (h₂ : Large Θ S l T₂) (h₃ : Large Θ S l T₃) {P : V → Prop} (h' : Ae Θ S l P) :
    ∃ d, d ∈ kp Θ S ∧ P d ∧ d ∈ T₁ ∧ d ∈ T₂ ∧ d ∈ T₃ := by
  obtain ⟨T, hT, h1⟩ := exists_fn (R := fun k T => (k = ∅ → T = T₁) ∧ (k = succ ∅ → T = T₂) ∧ (k ≠ ∅ → k ≠ succ ∅ → T = T₃)) (omega : V) fun k _ => by
    by_cases h : k = ∅
    · exact ⟨T₁, fun _ => rfl, fun h' => (succ_ne_empty _ (h'.symm.trans h)).elim, fun h' => (h' h).elim⟩
    by_cases h' : k = succ ∅
    · exact ⟨T₂, fun h1 => (h h1).elim, fun _ => rfl, fun _ h1 => (h1 h').elim⟩
    · exact ⟨T₃, fun h1 => (h h1).elim, fun h1 => (h' h1).elim, fun _ _ => rfl⟩
  have h01 : succ (∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega
  have h02 := succ_mem_omega h01
  have h2 := (h1 _ empty_mem_omega).1 rfl
  have h3 := (h1 _ h01).2.1 rfl
  have h4 := (h1 _ h02).2.2 (succ_ne_empty _) fun h => by
    have h5 : succ (∅ : V) ∈ succ (succ (∅ : V)) := mem_succ.2 (.inr rfl)
    rw [h] at h5; exact mem_irrefl _ h5
  obtain ⟨d, hd, hP, h5⟩ := Large.exists_nat D hl (T := T) (fun k hk => by
    by_cases h : k = ∅
    · rwa [(h1 k hk).1 h]
    by_cases h' : k = succ ∅
    · rwa [(h1 k hk).2.1 h']
    · rwa [(h1 k hk).2.2 h h']) h'
  exact ⟨d, hd, hP, h2 ▸ h5 _ empty_mem_omega, h3 ▸ h5 _ h01, h4 ▸ h5 _ h02⟩

theorem Large.exists₂ {T₁ T₂ : V} (h₁ : Large Θ S l T₁) (h₂ : Large Θ S l T₂) {P : V → Prop} (h' : Ae Θ S l P) : ∃ d, d ∈ kp Θ S ∧ P d ∧ d ∈ T₁ ∧ d ∈ T₂ :=
  let ⟨d, hd, h, h1, h2, _⟩ := h₁.exists₃ D hl h₂ h₂ h'
  ⟨d, hd, h, h1, h2⟩

/-- A set and its complement are not both large. -/
theorem Large.not_compl {T : V} (h : Large Θ S l T) : ¬ Large Θ S l (kp Θ S \ T) := fun h' => by
  obtain ⟨z, hz⟩ := exists_legal D hl
  obtain ⟨d, -, -, h1, h2⟩ := h.exists₂ D hl h' (P := fun _ => True) ⟨z, hz, fun _ _ _ => trivial⟩
  exact (mem_sdiff.1 h2).2 h1

/-- If the dichotomy holds for `T`, and `T` contains almost all common elements of two large sets, then `T` is large. -/
theorem Dich.large {T T₁ T₂ : V} (h : Dich Θ S l T) (h₁ : Large Θ S l T₁) (h₂ : Large Θ S l T₂) {P : V → Prop} (h' : Ae Θ S l P)
    (h'' : ∀ d, d ∈ kp Θ S → P d → d ∈ T₁ → d ∈ T₂ → d ∈ T) : Large Θ S l T := by
  refine h.resolve_right fun h3 => ?_
  obtain ⟨d, hd, h4, h5, h6, h7⟩ := h₁.exists₃ D hl h₂ h3 h'
  exact (mem_sdiff.1 h7).2 (h'' d hd h4 h5 h6)

/-- A large set has an element for which a given statement about almost all `d` is true. -/
theorem Large.exists_ae {T : V} (h : Large Θ S l T) {P : V → Prop} (h' : Ae Θ S l P) : ∃ d, d ∈ kp Θ S ∧ P d ∧ d ∈ T :=
  let ⟨d, hd, h1, h2, _⟩ := h.exists₂ D hl h h'; ⟨d, hd, h1, h2⟩

/-- If the dichotomy holds for `T`, and `T` contains almost all common elements of countably many large sets, then `T` is large. -/
theorem Dich.large_nat {T A : V} (h : Dich Θ S l T) (hA : ∀ k, k ∈ (omega : V) → Large Θ S l (app A k)) {P : V → Prop} (h' : Ae Θ S l P)
    (h'' : ∀ d, d ∈ kp Θ S → P d → (∀ k, k ∈ (omega : V) → d ∈ app A k) → d ∈ T) : Large Θ S l T := by
  refine h.resolve_right fun h3 => ?_
  obtain ⟨B, -, h1⟩ := exists_fn (R := fun k X => (k = ∅ → X = kp Θ S \ T) ∧ ∀ j, j ∈ (omega : V) → k = succ j → X = app A j) (omega : V) fun k hk => by
    rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
    · exact ⟨_, fun _ => rfl, fun j _ h => (succ_ne_empty j h.symm).elim⟩
    · exact ⟨app A j, fun h => (succ_ne_empty j h).elim, fun i hi h => by rw [succ_inj h]⟩
  obtain ⟨d, hd, hP, h2⟩ := Large.exists_nat D hl (T := B) (fun k hk => by
    rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
    · rwa [(h1 _ hk).1 rfl]
    · rw [(h1 _ hk).2 j hj rfl]; exact hA j hj) h'
  have h4 := h2 _ empty_mem_omega
  rw [(h1 _ empty_mem_omega).1 rfl] at h4
  refine (mem_sdiff.1 h4).2 (h'' d hd hP fun k hk => ?_)
  have h5 := h2 _ (succ_mem_omega hk)
  rwa [(h1 _ (succ_mem_omega hk)).2 k hk rfl] at h5

end Game

end SetModel
