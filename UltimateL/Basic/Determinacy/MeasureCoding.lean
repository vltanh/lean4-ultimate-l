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
* `mem_Un_iff_drvE`: the members of a universal set `Un A C` are the pairs of reals with a finite derivation. For the predicates in `cds κ π y` one real formula in the prewellorder of `π` says
  this, so the coding of the subsets of `κ` belongs to every class that is closed under real formulas and contains this prewellorder (`mem_class_cds`).
* `IsNormed 𝒟 κ`: some map `π` of the reals onto the infinite ordinal `κ` has its prewellorder in the class `𝒟`.
* `AD.isImR_ult`, `AD.isImR_ult_FinSeq`: under AD, the ultrafilters on a `𝒟`-normed ordinal `κ`, and those on the finite sequences of elements of `κ`, form an image of the reals, if `𝒟` is
  good and closed under real formulas. The selector of the lists comes from a uniformization in `𝒟` (`AD.exists_selector`).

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

/-! ### Derivations of the members of a universal set -/

section Derivations

variable {n : ℕ} {A C E X d w w' y : V}

/-- The pair `w'` is the premise of a clause of the definition of the universal set with the conclusion `w`. The first predicate is the set of the `z` such that neither `⟨z, d⟩` nor `⟨d, z⟩`
is in `E`, and the second predicate is the set of the `z` with `⟨d, z⟩ ∈ E`. -/
def StpE (E d w w' : V) : Prop :=
  (tg (evn w) = num 0 ∧ ∃ y, y ∈ Rl V ∧ w' = jn (cf (odd (evn w)) y) (odd w)) ∨
    (tg (evn w) = num 1 ∧ ∃ z, z ∈ Rl V ∧ (jn z d ∉ E ∧ jn d z ∉ E) ∧ w' = jn (cf (odd (evn w)) (mk (num 2) (jn (evn w) z))) (odd w)) ∨
      (tg (evn w) = num 2 ∧ jn d (odd (odd (evn w))) ∈ E ∧ w' = jn (evn (odd (evn w))) (odd w)) ∨
        (tg (evn w) = num 3 ∧ w' = jn (odd (odd (odd (evn w)))) (odd w)) ∨
          (tg (evn w) = num 4 ∧ w' = jn (cf (odd (evn w)) (evn w)) (odd w))

@[defn] protected theorem DP.stpE {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => StpE (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.StpE; prove_def

/-- The pair `w` is in the universal set by the clause without a premise. -/
def FnlE (E d w : V) : Prop :=
  tg (evn w) = num 3 ∧ (jn (evn (odd (evn w))) d ∉ E ∧ jn d (evn (odd (evn w))) ∉ E) ∧ odd w = evn (odd (odd (evn w)))

@[defn] protected theorem DP.fnlE {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => FnlE (f c) (g c) (h c) := by
  unfold SetModel.FnlE; prove_def

/-- The pair `w` has a derivation: a finite sequence of pairs that begins with `w`, in which each pair is a premise for the pair before it and the last one needs no premise. The sequence is given
by the sections of a real. -/
def DrvE (E d w : V) : Prop := ∃ z, z ∈ Rl V ∧ sc z ∅ = w ∧ ∃ k, k ∈ (omega : V) ∧ (∀ i, i ∈ (omega : V) → i ∈ k → StpE E d (sc z i) (sc z (succ i))) ∧ FnlE E d (sc z k)

@[defn] protected theorem DP.drvE {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => DrvE (f c) (g c) (h c) := by
  unfold SetModel.DrvE; prove_def

variable (hA0 : A ⊆ Rl V) (hA : ∀ z, z ∈ Rl V → (z ∈ A ↔ jn z d ∉ E ∧ jn d z ∉ E)) (hC : ∀ z, z ∈ Rl V → (z ∈ C ↔ jn d z ∈ E))

include hA0 hA hC

theorem stC_iff_stpE (hw : w ∈ Rl V) : StC A C X (evn w) (odd w) ↔ FnlE E d w ∨ ∃ w', StpE E d w w' ∧ w' ∈ X := by
  have he := evn_mem hw
  have h1 := odd_mem he
  constructor
  · rintro (⟨h, y, hy, h2⟩ | ⟨h, z, hz, h2⟩ | ⟨h, h2, h3⟩ | ⟨h, ⟨h2, h3⟩ | h2⟩ | ⟨h, h2⟩)
    · exact .inr ⟨_, .inl ⟨h, y, hy, rfl⟩, h2⟩
    · exact .inr ⟨_, .inr (.inl ⟨h, z, hA0 z hz, (hA z (hA0 z hz)).1 hz, rfl⟩), h2⟩
    · exact .inr ⟨_, .inr (.inr (.inl ⟨h, (hC _ (odd_mem h1)).1 h2, rfl⟩)), h3⟩
    · exact .inl ⟨h, (hA _ (evn_mem h1)).1 h2, h3⟩
    · exact .inr ⟨_, .inr (.inr (.inr (.inl ⟨h, rfl⟩))), h2⟩
    · exact .inr ⟨_, .inr (.inr (.inr (.inr ⟨h, rfl⟩))), h2⟩
  · rintro (⟨h, h2, h3⟩ | ⟨w', ⟨h, y, hy, rfl⟩ | ⟨h, z, hz, h2, rfl⟩ | ⟨h, h2, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩, h3⟩)
    · exact .inr (.inr (.inr (.inl ⟨h, .inl ⟨(hA _ (evn_mem h1)).2 h2, h3⟩⟩)))
    · exact .inl ⟨h, y, hy, h3⟩
    · exact .inr (.inl ⟨h, z, (hA z hz).2 h2, h3⟩)
    · exact .inr (.inr (.inl ⟨h, (hC _ (odd_mem h1)).2 h2, h3⟩))
    · exact .inr (.inr (.inr (.inl ⟨h, .inr h3⟩)))
    · exact .inr (.inr (.inr (.inr ⟨h, h3⟩)))

/-- **The members of the universal set are the pairs with a derivation.** -/
theorem mem_Un_iff_drvE : w ∈ Un A C ↔ w ∈ Rl V ∧ DrvE E d w := by
  constructor
  · refine fun hw => (mem_sep (P := fun w => DrvE E d w)).1 (Un_subset (X := sep (Rl V) fun w => DrvE E d w) (fun w hw => ?_) w hw)
    obtain ⟨hw, h1⟩ := mem_St.1 hw
    refine (mem_sep).2 ⟨hw, ?_⟩
    rcases (stC_iff_stpE hA0 hA hC hw).1 h1 with h2 | ⟨w', h2, h3⟩
    · obtain ⟨z, hz, h3⟩ := exists_sc_of (F := fun _ : V => w) fun _ _ => hw
      exact ⟨z, hz, h3 _ empty_mem_omega, ∅, empty_mem_omega, fun i _ hi => (notMem_empty i hi).elim, by rwa [h3 _ empty_mem_omega]⟩
    · obtain ⟨-, z, hz, rfl, k, hk, h4, h5⟩ := (mem_sep).1 h3
      have h6 : sc (jn w z) ∅ = w := row_empty_jn hw hz
      have h7 : ∀ i, i ∈ (omega : V) → sc (jn w z) (succ i) = sc z i := fun i hi => row_succ_jn hw hz hi
      refine ⟨jn w z, jn_mem hw hz, h6, succ k, succ_mem_omega hk, fun i hi hik => ?_, by rwa [h7 k hk]⟩
      rcases omega_cases hi with rfl | ⟨j, hj, rfl⟩
      · rwa [h6, h7 _ empty_mem_omega]
      · rw [h7 j hj, h7 _ hi]
        exact h4 j hj ((isOrd_of_mem_omega hi).mem_succ_iff (isOrd_of_mem_omega hk) |>.1 hik j (mem_succ.2 (.inr rfl)))
  · rintro ⟨-, z, hz, rfl, k, hk, h1, h2⟩
    refine omega_induction (P := fun k => ∀ z, z ∈ Rl V → (∀ i, i ∈ (omega : V) → i ∈ k → StpE E d (sc z i) (sc z (succ i))) → FnlE E d (sc z k) → sc z ∅ ∈ Un A C) (by prove_def)
      (fun z hz _ h2 => ?_) (fun k hk ih z hz h1 h2 => ?_) hk z hz h1 h2
    · have h3 := sc_mem hz empty_mem_omega
      exact mem_Un.2 (mem_St.2 ⟨h3, (stC_iff_stpE hA0 hA hC h3).2 (.inl h2)⟩)
    · have h3 := sc_mem hz empty_mem_omega
      have h4 := ih (odd z) (odd_mem hz) (fun i hi hik => by
        rw [← sc_succ hi, ← sc_succ (succ_mem_omega hi)]
        exact h1 _ (succ_mem_omega hi) (((isOrd_of_mem_omega (succ_mem_omega hi)).mem_succ_iff (isOrd_of_mem_omega hk)).2 fun j hj =>
          (mem_succ.1 hj).elim (fun h => (isOrd_of_mem_omega hk).trans h hik) fun h => h ▸ hik)) (by rwa [← sc_succ hk])
      rw [← sc_succ empty_mem_omega] at h4
      exact mem_Un.2 (mem_St.2 ⟨h3, (stC_iff_stpE hA0 hA hC h3).2 (.inr ⟨_, h1 _ empty_mem_omega (((isOrd_empty).mem_succ_iff (isOrd_of_mem_omega hk)).2 fun j hj =>
        (notMem_empty j hj).elim), h4⟩)⟩)

end Derivations

/-! ### Real formulas for the codes of subsets -/

section Uniform

variable {n : ℕ}

theorem URN.num : ∀ k : ℕ, URN fun A _ (_ : Fin n → A) => (num k : A)
  | 0 => URN.empty
  | k + 1 => (URN.num k).succ

macro_rules | `(tactic| ur_step) => `(tactic| exact URN.num _)
macro_rules | `(tactic| ur_step) => `(tactic| with_reducible refine UR.mem ?_)

/-- One real formula defines the existence of a derivation. -/
theorem UR.drvE : UR fun A E (c : Fin 2 → A) => DrvE E (c 0) (c 1) := by
  unfold DrvE StpE FnlE; prove_ur

/-- The digits of the real `s` say which sections of `x` have the pair with `d` in `M`. -/
def ChrE (M x d s : V) : Prop := ∀ e, e ∈ (omega : V) → (jn d (sc x e) ∈ M ∧ app s e = num 1) ∨ (jn d (sc x e) ∉ M ∧ app s e = num 0)

@[defn] protected theorem DP.chrE {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => ChrE (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.ChrE; prove_def

theorem UR.exists_drvE : UR fun A E (c : Fin 1 → A) => ∃ p, p ∈ Rl A ∧ DrvE E (evn (c 0)) (jn (odd (c 0)) p) := by
  unfold DrvE StpE FnlE; prove_ur

theorem UR.forall_chrE : UR fun A E (c : Fin 1 → A) => ∀ d, d ∈ Rl A → ∃ k, k ∈ (omega : A) ∧ ChrE E (evn (c 0)) d (sc (odd (c 0)) k) := by
  unfold ChrE; prove_ur

end Uniform

/-! ### Normed ordinals -/

section Normed

variable {n : ℕ} {𝒟 : V → Prop} {E M d y s : V}

/-- The infinite ordinal `κ` is `𝒟`-normed: some map `π` of the reals onto `κ` has its strict prewellorder, as a set of reals, in the class `𝒟`. -/
def IsNormed (𝒟 : V → Prop) (κ : V) : Prop := omega ⊆ κ ∧ ∃ π, IsNm (Rl V) π κ ∧ 𝒟 (sep (Rl V) fun w => app π (evn w) ∈ app π (odd w))

theorem IsNormed.isOrd (h : IsNormed 𝒟 κ) : IsOrd κ := let ⟨_, _, h, _⟩ := h; h.1

theorem IsNormed.isImR (h : IsNormed 𝒟 κ) : IsImR κ := let ⟨_, _, h, _⟩ := h; h.isImR

/-- A set that one real formula defines from a set in the class is in the class, if the class is closed under real formulas. -/
theorem mem_class_of_UR (hcl : ∀ E, 𝒟 E → ∀ φ : RF 1, 𝒟 (sep (Rl V) fun y => φ.Real E ![y])) (hE : 𝒟 E) {P : ∀ A : ZModel.{u}, A → A → Prop}
    (h : UR fun A E (c : Fin 1 → A) => P A E (c 0)) (hP : DP fun c : Fin 1 → V => P ⟨V⟩ E (c 0) := by prove_def) : 𝒟 (sep (Rl V) (P ⟨V⟩ E)) := by
  obtain ⟨φ, h1⟩ := h
  rw [show sep (Rl V) (P ⟨V⟩ E) = sep (Rl V) fun y => φ.Real E ![y] from SetModel.ext fun y => by
    rw [mem_sep hP, mem_sep]; exact and_congr_right fun hy => h1 ⟨V⟩ E ![y] fun i => by fin_cases i; exact hy]
  exact hcl E hE φ

/-- **The relation `π(d) ∈ cds κ π y` in terms of derivations.** -/
theorem mem_cds_iff_drvE (hπ : IsNm (Rl V) π κ) (hE : E = sep (Rl V) fun w => app π (evn w) ∈ app π (odd w)) (hd : d ∈ Rl V) (hy : y ∈ Rl V) :
    app π d ∈ cds κ π y ↔ ∃ p, p ∈ Rl V ∧ DrvE E d (jn y p) := by
  have hEm : ∀ {a b}, a ∈ Rl V → b ∈ Rl V → (jn a b ∈ E ↔ app π a ∈ app π b) := fun ha hb => by
    rw [hE, mem_sep, and_iff_right (jn_mem ha hb), evn_jn ha hb, odd_jn ha hb]
  have ho : ∀ {a}, a ∈ Rl V → IsOrd (app π a) := fun ha => hπ.isOrd_app ha
  rw [mem_cds hπ.2.1, and_iff_right (hπ.2.1.app_mem hd)]
  refine exists_congr fun p => ?_
  rw [mem_Uc, mem_Un_iff_drvE (E := E) (d := d) (fib_subset _ _ _) (fun z hz => ?_) fun z hz => ?_]
  · exact and_congr_right fun hp => and_iff_right (jn_mem hy hp)
  · rw [mem_fib, and_iff_right hz, hEm hz hd, hEm hd hz]
    constructor
    · intro h1
      rw [h1]; exact ⟨mem_irrefl _, mem_irrefl _⟩
    · exact fun h1 => (((ho hz).trichotomy (ho hd)).resolve_left h1.1).resolve_right h1.2
  · rw [mem_abv_of_mem (Subset.refl _) hz, hEm hd hz]

/-- **The coding of the subsets of a normed ordinal is in the class**: the set of the reals `⟨d, y⟩` such that `π(d)` is in the subset of `κ` with the code `y`. -/
theorem mem_class_cds (hcl : ∀ E, 𝒟 E → ∀ φ : RF 1, 𝒟 (sep (Rl V) fun y => φ.Real E ![y])) (hπ : IsNm (Rl V) π κ)
    (h : 𝒟 (sep (Rl V) fun w => app π (evn w) ∈ app π (odd w))) : 𝒟 (sep (Rl V) fun w => app π (evn w) ∈ cds κ π (odd w)) := by
  have h1 := mem_class_of_UR (P := fun A E w => ∃ p, p ∈ Rl A ∧ DrvE E (evn w) (jn (odd w) p)) hcl h UR.exists_drvE
  rwa [show sep (Rl V) (fun w => app π (evn w) ∈ cds κ π (odd w)) =
      sep (Rl V) fun w => ∃ p, p ∈ Rl V ∧ DrvE (sep (Rl V) fun w => app π (evn w) ∈ app π (odd w)) (evn w) (jn (odd w) p) from SetModel.ext fun w => by
    rw [mem_sep, mem_sep]; exact and_congr_right fun hw => mem_cds_iff_drvE hπ rfl (evn_mem hw) (odd_mem hw)]

theorem chrE_iff (hM : M = sep (Rl V) fun w => app π (evn w) ∈ cds κ π (odd w)) (hx : x ∈ Rl V) (hd : d ∈ Rl V) (hs : s ∈ Rl V) :
    ChrE M x d s ↔ s = ach κ π x (app π d) := by
  have hMm : ∀ {e}, e ∈ (omega : V) → (jn d (sc x e) ∈ M ↔ app π d ∈ cds κ π (sc x e)) := fun he => by
    rw [hM, mem_sep, and_iff_right (jn_mem hd (sc_mem hx he)), evn_jn hd (sc_mem hx he), odd_jn hd (sc_mem hx he)]
  constructor
  · refine fun h => Rl_ext hs (ach_mem _ _ _ _) fun e he => ?_
    rw [app_ach he]
    rcases h e he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact (bit_eq_one.2 ((hMm he).1 h1)).symm
    · rw [h2]; exact (bit_eq_zero.2 fun h3 => h1 ((hMm he).2 h3)).symm
  · rintro rfl e he
    rw [app_ach he, hMm he]
    by_cases h1 : app π d ∈ cds κ π (sc x e)
    · exact .inl ⟨h1, bit_eq_one.2 h1⟩
    · exact .inr ⟨h1, bit_eq_zero.2 h1⟩

/-- **A list of the characteristic functions.** Under AD, let `κ` be `𝒟`-normed by `π` for a good class `𝒟` that is closed under real formulas. Then some function gives for each real `x` a real
whose sections contain all the reals `ach κ π x α`, `α ∈ κ`. For each `x` there are only countably many of these reals, so such a real exists, and the function comes from a uniformization. -/
theorem AD.exists_selector (h : AD V) (h𝒟 : IsGood 𝒟) (hcl : ∀ E, 𝒟 E → ∀ φ : RF 1, 𝒟 (sep (Rl V) fun y => φ.Real E ![y])) (hπ : IsNm (Rl V) π κ)
    (hE : 𝒟 (sep (Rl V) fun w => app π (evn w) ∈ app π (odd w))) : ∃ J : V, ∀ x, x ∈ Rl V → ∀ α, α ∈ κ → ∃ k, k ∈ (omega : V) ∧ sc (app J x) k = ach κ π x α := by
  have h1 := mem_class_of_UR (P := fun A M v => ∀ d, d ∈ Rl A → ∃ k, k ∈ (omega : A) ∧ ChrE M (evn v) d (sc (odd v) k)) hcl (mem_class_cds hcl hπ hE) UR.forall_chrE
  obtain ⟨F, -, hF, h2⟩ := h𝒟.unif _ h1
  have hm : ∀ {x w}, x ∈ Rl V → w ∈ Rl V → (jn x w ∈ sep (Rl V) (fun v => ∀ d, d ∈ Rl V → ∃ k, k ∈ (omega : V) ∧
      ChrE (sep (Rl V) fun w => app π (evn w) ∈ cds κ π (odd w)) (evn v) d (sc (odd v) k)) ↔ ∀ α, α ∈ κ → ∃ k, k ∈ (omega : V) ∧ sc w k = ach κ π x α) := fun {x w} hx hw => by
    rw [mem_sep, and_iff_right (jn_mem hx hw), evn_jn hx hw, odd_jn hx hw]
    constructor
    · intro h3 α hα
      obtain ⟨d, hd, rfl⟩ := hπ.2.2 α hα
      obtain ⟨k, hk, h4⟩ := h3 d hd
      exact ⟨k, hk, (chrE_iff rfl hx hd (sc_mem hw hk)).1 h4⟩
    · intro h3 d hd
      obtain ⟨k, hk, h4⟩ := h3 _ (hπ.2.1.app_mem hd)
      exact ⟨k, hk, (chrE_iff rfl hx hd (sc_mem hw hk)).2 h4⟩
  have h3 : ∀ x, x ∈ Rl V → ∃ w, w ∈ Rl V ∧ ∀ α, α ∈ κ → ∃ k, k ∈ (omega : V) ∧ sc w k = ach κ π x α := fun x hx => by
    have hS : ∀ s, s ∈ repl κ (fun α => ach κ π x α) ↔ ∃ α, α ∈ κ ∧ s = ach κ π x α := fun s => mem_repl
    have h4 : repl κ (fun α => ach κ π x α) ≼ᶜ omega := h.leC_omega_of_leC_ord hπ.1 (leC_of_surj_ord hπ.1 (F := fun α => ach κ π x α) fun s hs => by
      obtain ⟨α, hα, rfl⟩ := (hS s).1 hs
      exact ⟨α, hα, rfl⟩) (leC_of_subset fun s hs => by
      obtain ⟨α, -, rfl⟩ := (hS s).1 hs
      exact ach_mem _ _ _ _)
    obtain ⟨f, hf, hf1, hf2⟩ := exists_enum_omega (cstR ∅) h4
    obtain ⟨w, hw, h5⟩ := exists_sc (F := f) (hf.isFunc fun k hk => by
      rcases hf1 k hk with h5 | h5
      · obtain ⟨α, -, h6⟩ := (hS _).1 h5
        rw [h6]; exact ach_mem _ _ _ _
      · rw [h5]; exact cstR_mem empty_mem_omega)
    refine ⟨w, hw, fun α hα => ?_⟩
    obtain ⟨k, hk, h6⟩ := hf2 _ ((hS _).2 ⟨α, hα, rfl⟩)
    exact ⟨k, hk, (h5 k hk).trans h6⟩
  obtain ⟨J, -, hJ⟩ := exists_fn_of_unique (R := fun x w => w ∈ Rl V ∧ jn x w ∈ F) (Rl V) (fun x hx => by
    obtain ⟨w, hw, h4⟩ := h3 x hx
    exact (h2 x hx ⟨w, hw, (hm hx hw).2 h4⟩).exists) fun x hx w w' hw hw' => (h2 x hx ⟨w, hw.1, hF _ hw.2⟩).unique hw hw'
  exact ⟨J, fun x hx => (hm hx (hJ x hx).1).1 (hF _ (hJ x hx).2)⟩

/-- **The ultrafilters on a normed ordinal form an image of the reals** under AD. -/
theorem AD.isImR_ult (h : AD V) (h𝒟 : IsGood 𝒟) (hcl : ∀ E, 𝒟 E → ∀ φ : RF 1, 𝒟 (sep (Rl V) fun y => φ.Real E ![y])) (hκ : IsNormed 𝒟 κ) : IsImR (Ults κ) := by
  obtain ⟨hω, π, hπ, hE⟩ := hκ
  obtain ⟨J, hJ⟩ := h.exists_selector h𝒟 hcl hπ hE
  exact h.isImR_Ults_of_selector hπ ⟨∅, hω _ empty_mem_omega⟩ hJ

/-- **The ultrafilters on the finite sequences of elements of a normed ordinal form an image of the reals** under AD. -/
theorem AD.isImR_ult_FinSeq (h : AD V) (h𝒟 : IsGood 𝒟) (hcl : ∀ E, 𝒟 E → ∀ φ : RF 1, 𝒟 (sep (Rl V) fun y => φ.Real E ![y])) (hκ : IsNormed 𝒟 κ) :
    IsImR (Ults (FinSeq κ)) :=
  (h.isImR_ult h𝒟 hcl hκ).ults_of_leC (FinSeq_leC_ord hκ.isOrd hκ.1) ⟨∅, empty_mem_FinSeq κ⟩

end Normed

end SetModel
