module

public import UltimateL.Basic.Determinacy.ConeMeasure
public import UltimateL.Basic.Determinacy.FlipSets
public import UltimateL.Basic.Determinacy.RealFormulas
public import UltimateL.Basic.Determinacy.Systems
public import UltimateL.Basic.Determinacy.Theta
public import UltimateL.Basic.SetTheory.FinSeqOrder
public import UltimateL.Basic.SetTheory.OrderType

/-!
# The ultrafilters on an ordinal as an image of the reals

Let `π` map the reals onto the ordinal `κ`. Under AD every subset of `κ` has a code (`cds κ π y`), so an ultrafilter `μ` on `κ` is given by the set of the codes of its members. The function
`mch κ π μ` sends a real `x` to the real whose digit `e` says whether the subset with the code `sc x e` is in `μ`, and `ach κ π x α` is the same function for the principal ultrafilter at `α`.

* `AD.exists_section_reduction`: if every real has one of countably many properties, there are a property and a continuous function `f`, such that `f(y)` has this property and has `y` as a
  section, for all reals `y`. The proof is a game for each property.
* `AD.isImR_Ults_of_selector`: if some function gives for each real `x` a list of the reals `ach κ π x α`, `α ∈ κ`, then the set `Ults κ` of the ultrafilters on `κ` is an image of the reals.
* `IsImR.ults_of_leC`: the same holds for each nonempty set that injects into `κ`.
* `AD.leC_omega_of_leC_ord`: under AD, a set of reals that injects into an ordinal is countable. So a list as above exists for each `x`.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 13.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Truth values and sequences of truth values -/

/-- The number `1` if `p` is true, and `0` if not. -/
noncomputable def bit (p : Prop) : V := sep (succ ∅) fun _ => p

@[defn] protected theorem DT.bit {P : (Fin n → V) → Prop} (hP : DP P) : DT fun c => bit (V := V) (P c) := by
  have hP' := hP.init
  unfold SetModel.bit; exact .sep (by prove_def) hP'

theorem bit_eq_one {p : Prop} : bit (V := V) p = succ ∅ ↔ p := by
  constructor
  · intro h
    have h1 : (∅ : V) ∈ bit p := h ▸ mem_succ.2 (.inr rfl)
    exact ((mem_sep (.const p)).1 h1).2
  · exact fun h => SetModel.ext fun z => (mem_sep (.const p)).trans (and_iff_left h)

theorem bit_eq_zero {p : Prop} : bit (V := V) p = ∅ ↔ ¬ p := by
  constructor
  · intro h h1
    rw [bit_eq_one.2 h1] at h; exact succ_ne_empty _ h
  · exact fun h => eq_empty_iff.2 fun z hz => h ((mem_sep (.const p)).1 hz).2

theorem bit_mem (p : Prop) : bit (V := V) p ∈ (omega : V) := by
  by_cases h : p
  · rw [bit_eq_one.2 h]; exact succ_mem_omega empty_mem_omega
  · rw [bit_eq_zero.2 h]; exact empty_mem_omega

theorem bit_congr {p q : Prop} (h : p ↔ q) : bit (V := V) p = bit q := by rw [propext h]

/-- The set of the ultrafilters on `Z`. -/
noncomputable def Ults (Z : V) : V := sep (power (power Z)) fun U => IsUltOn Z U

@[defn] protected theorem DT.Ults {f : (Fin n → V) → V} (hf : DT f) : DT fun c => Ults (f c) := by unfold SetModel.Ults; prove_def

theorem mem_Ults {Z U : V} : U ∈ Ults Z ↔ IsUltOn Z U := by
  rw [Ults, mem_sep]
  exact and_iff_right_of_imp fun h => mem_power.2 fun X hX => mem_power.2 (h.sub X hX)

/-- The real whose digit `e` says whether `α` is in the subset of `κ` whose code is the section `e` of `x`. -/
noncomputable def ach (κ π x α : V) : V := lam omega fun e => bit (α ∈ cds κ π (sc x e))

@[defn] protected theorem DT.ach {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => ach (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.ach; prove_def

/-- The real whose digit `e` says whether the subset of `κ` whose code is the section `e` of `x` is in `μ`. -/
noncomputable def mch (κ π μ x : V) : V := lam omega fun e => bit (cds κ π (sc x e) ∈ μ)

@[defn] protected theorem DT.mch {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => mch (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.mch; prove_def

end Defs

@[defnu] protected theorem UT.Ults {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => Ults (f A c) := by unfold SetModel.Ults; prove_up

variable {V : Type u} [L.Structure V] [IsZF V] {κ π μ α x : V}

theorem app_ach {e : V} (he : e ∈ (omega : V)) : app (ach κ π x α) e = bit (α ∈ cds κ π (sc x e)) := app_lam he

theorem ach_mem (κ π x α : V) : ach κ π x α ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun e he => by rw [app_lam he]; exact bit_mem _)

theorem app_mch {e : V} (he : e ∈ (omega : V)) : app (mch κ π μ x) e = bit (cds κ π (sc x e) ∈ μ) := app_lam he

theorem mch_mem (κ π μ x : V) : mch κ π μ x ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun e he => by rw [app_lam he]; exact bit_mem _)

/-! ### A game about sections -/

/-- Let `D` be a sequence of codes of contractions. There is a real `x` such that for each `n` the section `n` of `x` is the value at `x` of the contraction with the code `D(n)`. -/
theorem exists_sections_fixed {D : V} (hD : IsFunc D omega (Rl V)) (hc : ∀ n, n ∈ (omega : V) → IsContr (lam (Rl V) (cf (app D n)))) :
    ∃ x, x ∈ Rl V ∧ ∀ n, n ∈ (omega : V) → sc x n = cf (app D n) x := by
  have hpad : ∀ s, s ∈ FinSeq (omega : V) → pad s ∈ Rl V ∧ rst (pad s) (dom s) = s := fun s hs => ⟨mem_Rl.2 (mem_nb.1 (pad_mem_nb hs)).1, (mem_nb.1 (pad_mem_nb hs)).2⟩
  have hpr : ∀ j, j ∈ (omega : V) → ∃ n k, n ∈ (omega : V) ∧ k ∈ (omega : V) ∧ succ j = pr n k := fun j hj => exists_pr (succ_mem_omega hj) (succ_ne_empty j)
  obtain ⟨x, hx, h1⟩ := exists_play (M := (omega : V)) (fun s => app (cf (app D (prl (succ (dom s)))) (pad s)) (prr (succ (dom s)))) (by prove_def) fun s hs => by
    obtain ⟨n, k, hn, hk, h2⟩ := hpr _ (mem_FinSeq_dom hs).1
    rw [h2, prl_pr hn hk, prr_pr hn hk]
    exact (mem_Rl.1 (cf_mem (hD.app_mem hn) (hpad s hs).1)).app_mem hk
  have hx' := mem_Rl.2 hx
  refine ⟨x, hx', fun n hn => Rl_ext (sc_mem hx' hn) (cf_mem (hD.app_mem hn) hx') fun k hk => ?_⟩
  obtain ⟨j, hj, h2⟩ := (omega_cases (pr_mem hn hk)).resolve_left (pr_ne hn hk)
  have hs := hx.rst_mem_FinSeq hj
  have hdom : dom (rst x j) = j := (hx.rst (mem_omega_subset hj)).dom_eq
  obtain ⟨h3, h4⟩ := hpad _ hs
  rw [hdom] at h4
  have hkj : k ⊆ j := (isOrd_of_mem_omega hk).mem_succ_iff (isOrd_of_mem_omega hj) |>.1 (h2 ▸ (mem_pr hn hk).2)
  have h5 := (hc n hn).2 _ _ k h3 hx' hk (by rw [← rst_rst hkj, h4, rst_rst hkj])
  rw [app_lam h3, app_lam hx'] at h5
  rw [app_sc hn hk hj h2.symm, h1 j hj, hdom, ← h2, prl_pr hn hk, prr_pr hn hk]
  exact app_eq_of_rst (cf_mem (hD.app_mem hn) hx') (cf_mem (hD.app_mem hn) h3) hk h5

/-- Suppose that every real `x` has a property `Q(n, x)` for some number `n`. Under AD, there is one `n` and a code `d` such that for all reals `y` the real `cf d y` has the property `Q(n, ·)` and
`y` is one of its sections. If the second player does not win the corresponding game for any `n`, then the winning contractions of the first player have a common fixed point in the sense of
`exists_sections_fixed`, and this real has none of the properties. -/
theorem AD.exists_section_reduction (h : AD V) {Q : V → V → Prop} (hQ : ∀ x, x ∈ Rl V → ∃ n, n ∈ (omega : V) ∧ Q n x)
    (hd : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by prove_def) :
    ∃ n, n ∈ (omega : V) ∧ ∃ d, d ∈ Rl V ∧ ∀ y, y ∈ Rl V → Q n (cf d y) ∧ ∃ e, e ∈ (omega : V) ∧ sc (cf d y) e = y := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hd hf hg
  by_contra hcon
  obtain ⟨D, hD, h1⟩ := h.exists_seq (P := fun n d => IsContr (lam (Rl V) (cf d)) ∧ ∀ x, x ∈ Rl V → ¬ (Q n x ∧ ∃ e, e ∈ (omega : V) ∧ sc x e = cf d x)) fun n hn => by
    have hm : ∀ {x y}, x ∈ Rl V → y ∈ Rl V → (jn y x ∈ sep (Rl V) (fun w => ¬ (Q n (odd w) ∧ ∃ e, e ∈ (omega : V) ∧ sc (odd w) e = evn w)) ↔
        ¬ (Q n x ∧ ∃ e, e ∈ (omega : V) ∧ sc x e = y)) := fun hx hy => by
      rw [mem_sep, and_iff_right (jn_mem hy hx), evn_jn hy hx, odd_jn hy hx]
    rcases h.codes (A := sep (Rl V) fun w => ¬ (Q n (odd w) ∧ ∃ e, e ∈ (omega : V) ∧ sc (odd w) e = evn w)) fun w hw => ((mem_sep).1 hw).1 with
      ⟨d, hd, h1, h2⟩ | ⟨d, hd, -, h2⟩
    · exact ⟨d, hd, h1, fun x hx => (hm hx (cf_mem hd hx)).1 (h2 x hx)⟩
    · exact (hcon ⟨n, hn, d, hd, fun y hy => not_not.1 fun h3 => h2 y hy ((hm (cf_mem hd hy) hy).2 h3)⟩).elim
  obtain ⟨x, hx, h2⟩ := exists_sections_fixed hD fun n hn => (h1 n hn).1
  obtain ⟨n, hn, h3⟩ := hQ x hx
  exact (h1 n hn).2 x hx ⟨h3, n, hn, h2 n hn⟩

/-! ### Codes of ultrafilters -/

/-- Let `π` map the reals onto the ordinal `κ`, and let `J` be a function that gives for each real `x` a real whose sections list the characteristic functions `ach κ π x α`, for `α ∈ κ`.
Under AD, the set of the ultrafilters on `κ` is an image of the reals. -/
theorem AD.isImR_Ults_of_selector (h : AD V) (hπ : IsNm (Rl V) π κ) (h0 : ∃ α, α ∈ κ) {J : V}
    (hJ : ∀ x, x ∈ Rl V → ∀ α, α ∈ κ → ∃ n, n ∈ (omega : V) ∧ sc (app J x) n = ach κ π x α) : IsImR (Ults κ) := by
  refine (isImR_Rl.prod isImR_omega).of_cover ?_ (F := fun p => sep (power κ) fun B => ∃ y, y ∈ Rl V ∧ ∃ e, e ∈ (omega : V) ∧ cds κ π y = B ∧ sc (cf (pfst p) y) e = y ∧
    app (sc (app J (cf (pfst p) y)) (psnd p)) e = succ ∅) fun μ hμ => ?_
  · exact let ⟨_, hα⟩ := h0; ⟨_, mem_Ults.2 (isUltOn_principal hα)⟩
  have hμ := mem_Ults.1 hμ
  -- the characteristic function of `μ` at `x` is one of the functions that `J(x)` lists
  have h1 : ∀ x, x ∈ Rl V → ∃ n, n ∈ (omega : V) ∧ sc (app J x) n = mch κ π μ x := fun x hx => by
    obtain ⟨α, hα⟩ := hμ.nonempty (h.ult_countable hμ (B := lam omega fun e => sep κ fun α => α ∈ cds κ π (sc x e) ↔ cds κ π (sc x e) ∈ μ) fun e he => by
      rw [app_lam he]
      by_cases h2 : cds κ π (sc x e) ∈ μ
      · exact hμ.up _ _ h2 (fun α hα => (mem_sep).2 ⟨cds_subset _ _ _ α hα, iff_of_true hα h2⟩) fun α hα => ((mem_sep).1 hα).1
      · exact hμ.up _ _ ((hμ.sdiff_mem_iff (cds_subset κ π (sc x e))).2 h2) (fun α hα => (mem_sep).2 ⟨(mem_sdiff.1 hα).1, iff_of_false (mem_sdiff.1 hα).2 h2⟩)
          fun α hα => ((mem_sep).1 hα).1)
    obtain ⟨hα, h2⟩ := (mem_sep).1 hα
    obtain ⟨n, hn, h3⟩ := hJ x hx α hα
    refine ⟨n, hn, h3.trans (Rl_ext (ach_mem _ _ _ _) (mch_mem _ _ _ _) fun e he => ?_)⟩
    have h4 := h2 e he
    rw [app_lam he, mem_sep] at h4
    rw [app_ach he, app_mch he]; exact bit_congr h4.2
  obtain ⟨n, hn, d, hd, h2⟩ := h.exists_section_reduction (Q := fun n x => sc (app J x) n = mch κ π μ x) h1
  have h3 : ∀ y e, y ∈ Rl V → e ∈ (omega : V) → sc (cf d y) e = y → (app (sc (app J (cf d y)) n) e = succ ∅ ↔ cds κ π y ∈ μ) := fun y e hy he h3 => by
    rw [(h2 y hy).1, app_mch he, h3, bit_eq_one]
  refine ⟨opair d n, opair_mem_prod.2 ⟨hd, hn⟩, SetModel.ext fun B => ?_⟩
  rw [pfst_opair, psnd_opair, mem_sep, mem_power]
  constructor
  · rintro ⟨-, y, hy, e, he, rfl, h4, h5⟩
    exact (h3 y e hy he h4).1 h5
  · intro hB
    obtain ⟨y, hy, rfl⟩ := h.exists_cds (Subset.refl _) hπ.1 hπ.2.1 hπ.2.2 (hμ.sub B hB)
    obtain ⟨e, he, h4⟩ := (h2 y hy).2
    exact ⟨hμ.sub _ hB, y, hy, e, he, rfl, h4, (h3 y e hy he h4).2 hB⟩

/-- If `T` injects into `κ` and the ultrafilters on `κ` form an image of the reals, then the ultrafilters on `T` do. -/
theorem IsImR.ults_of_leC {T : V} (hI : IsImR (Ults κ)) (hT : T ≼ᶜ κ) (h0 : ∃ t, t ∈ T) : IsImR (Ults T) := by
  obtain ⟨j, hj, hinj⟩ := hT
  have hP : ∀ {X t : V}, X ⊆ T → t ∈ T → (app j t ∈ repl X (app j) ↔ t ∈ X) := fun hX ht => by
    rw [mem_repl]
    exact ⟨fun ⟨s, hs, h1⟩ => hinj _ _ ht (hX s hs) h1 ▸ hs, fun h1 => ⟨_, h1, rfl⟩⟩
  -- the image of an ultrafilter on `T`
  have key : ∀ U, IsUltOn T U → ∃ U', U' ∈ Ults κ ∧ (sep (power T) fun X => repl X (app j) ∈ U') = U := fun U hU => by
    have hB : ∀ Y t, t ∈ sep T (fun t => app j t ∈ Y) ↔ t ∈ T ∧ app j t ∈ Y := fun Y t => mem_sep
    have hm : ∀ Y, Y ∈ sep (power κ) (fun Y => sep T (fun t => app j t ∈ Y) ∈ U) ↔ Y ⊆ κ ∧ sep T (fun t => app j t ∈ Y) ∈ U := fun Y => by rw [mem_sep, mem_power]
    have hs : ∀ Y, sep T (fun t => app j t ∈ Y) ⊆ T := fun Y t ht => ((hB Y t).1 ht).1
    refine ⟨sep (power κ) fun Y => sep T (fun t => app j t ∈ Y) ∈ U, mem_Ults.2 ⟨fun Y hY => ((hm Y).1 hY).1, fun Y Z hY hYZ hZ => (hm Z).2 ⟨hZ, ?_⟩, fun Y Z hY hZ => (hm _).2 ⟨?_, ?_⟩,
      fun Y hY => ?_, fun h1 => ?_⟩, SetModel.ext fun X => ?_⟩
    · exact hU.up _ _ ((hm Y).1 hY).2 (fun t ht => (hB Z t).2 ⟨((hB Y t).1 ht).1, hYZ _ ((hB Y t).1 ht).2⟩) (hs Z)
    · exact fun w hw => ((hm Y).1 hY).1 w (mem_inter.1 hw).1
    · refine hU.up _ _ (hU.inter _ _ ((hm Y).1 hY).2 ((hm Z).1 hZ).2) (fun t ht => ?_) (hs _)
      obtain ⟨h1, h2⟩ := mem_inter.1 ht
      exact (hB _ t).2 ⟨((hB Y t).1 h1).1, mem_inter.2 ⟨((hB Y t).1 h1).2, ((hB Z t).1 h2).2⟩⟩
    · refine (hU.dich _ (hs Y)).imp (fun h1 => (hm Y).2 ⟨hY, h1⟩) fun h1 => (hm _).2 ⟨fun w hw => (mem_sdiff.1 hw).1, hU.up _ _ h1 (fun t ht => ?_) (hs _)⟩
      obtain ⟨h2, h3⟩ := mem_sdiff.1 ht
      exact (hB _ t).2 ⟨h2, mem_sdiff.2 ⟨hj.app_mem h2, fun h4 => h3 ((hB Y t).2 ⟨h2, h4⟩)⟩⟩
    · obtain ⟨t, ht⟩ := hU.nonempty ((hm ∅).1 h1).2
      exact notMem_empty _ ((hB ∅ t).1 ht).2
    · rw [mem_sep, mem_power, hm]
      have h1 : X ⊆ T → sep T (fun t => app j t ∈ repl X (app j)) = X := fun hX => SetModel.ext fun t => by
        rw [hB]; exact ⟨fun ⟨ht, h1⟩ => (hP hX ht).1 h1, fun ht => ⟨hX t ht, (hP hX (hX t ht)).2 ht⟩⟩
      constructor
      · rintro ⟨hX, -, h2⟩
        rwa [h1 hX] at h2
      · intro hX
        refine ⟨hU.sub X hX, fun w hw => ?_, by rwa [h1 (hU.sub X hX)]⟩
        obtain ⟨t, ht, rfl⟩ := (mem_repl).1 hw
        exact hj.app_mem (hU.sub X hX t ht)
  exact hI.of_cover (let ⟨_, ht⟩ := h0; ⟨_, mem_Ults.2 (isUltOn_principal ht)⟩) (F := fun U' => sep (power T) fun X => repl X (app j) ∈ U') fun U hU => key U (mem_Ults.1 hU)

/-! ### Well-ordered sets of reals -/

/-- **Under AD, a set of reals that injects into an ordinal is countable.** -/
theorem AD.leC_omega_of_leC_ord (h : AD V) {S : V} (hα : IsOrd α) (hS : S ≼ᶜ α) (hR : S ≼ᶜ Rl V) : S ≼ᶜ omega := by
  obtain ⟨κ₁, hκ₁⟩ := exists_omega1 (V := V)
  obtain ⟨j, hj, hinj⟩ := id hS
  have hm : ∀ z, z ∈ repl S (app j) ↔ ∃ s, s ∈ S ∧ z = app j s := fun z => mem_repl
  have hA : ∀ a, a ∈ repl S (app j) → IsOrd a := fun a ha => by
    obtain ⟨s, hs, rfl⟩ := (hm a).1 ha
    exact hα.mem (hj.app_mem hs)
  have hδ := isOrd_otp hA
  have h1 : col (repl S (app j)) (repl S (app j)) ≼ᶜ S := by
    refine (leC_of_subset fun z hz => ?_).trans (repl_leC_of_leC_ord hα hS (F := fun s => col (repl S (app j)) (app j s)))
    obtain ⟨a, ha, -, rfl⟩ := mem_col.1 hz
    obtain ⟨s, hs, rfl⟩ := (hm a).1 ha
    exact mem_repl_of_mem (F := fun s => col (repl S (app j)) (app j s)) hs
  have h2 : S ≼ᶜ col (repl S (app j)) (repl S (app j)) := leC_of (F := fun s => col (repl S (app j)) (app j s))
    (fun s hs => col_mem_col ((hm _).2 ⟨s, hs, rfl⟩) ((hm _).2 ⟨s, hs, rfl⟩)) fun s t hs ht he =>
      hinj s t hs ht ((isExt_of_isOrd hA).col_inj ((hm _).2 ⟨s, hs, rfl⟩) ((hm _).2 ⟨t, ht, rfl⟩) he)
  rcases hδ.mem_or_subset hκ₁.1 with h3 | h3
  · exact h2.trans ((hκ₁.2 _).1 h3).2
  · exact (h.not_omega1_leC hκ₁ ((leC_of_subset h3).trans (h1.trans hR))).elim

end SetModel
