module

public import UltimateL.Basic.SetTheory.ClassReflection
public import UltimateL.Basic.SetTheory.Constructible

/-!
# `L(X)` is a model of ZF

The class `L(X)` satisfies the laws of Zermelo-Fraenkel set theory (`isZF_inL`). Above every ordinal there are limit ordinals `Θ` such that `L_Θ(X) = V_Θ ∩ L(X)` and this set reflects a given
formula for the class `L(X)` (`InL.exists_stage`). So a subset of an element of `L(X)` that is definable in `L(X)` is definable over a level of the hierarchy (`InL.exists_sep`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section Z

variable [IsZFC V] {X : V}

/-- Finitely many sets are in one `V_α`. -/
theorem exists_Vs_bound : ∀ {k : ℕ} (c : Fin k → V), ∃ α : V, IsOrd α ∧ ∀ i, c i ∈ Vs α
  | 0, _ => ⟨∅, isOrd_empty, fun i => i.elim0⟩
  | k + 1, c => by
    obtain ⟨α, hα, h⟩ := exists_Vs_bound fun i : Fin k => c i.castSucc
    have h1 := (isOrd_rk (c (Fin.last k))).succ
    have h2 := hα.union h1
    exact ⟨α ∪ succ (rk (c (Fin.last k))), h2, Fin.lastCases (Vs_mono h1 h2 (fun z hz => mem_union.2 (.inr hz)) _ (mem_Vs_succ_rk _)) fun i =>
      Vs_mono hα h2 (fun z hz => mem_union.2 (.inl hz)) _ (h i)⟩

/-- The elements of a set that are in `L(X)` appear before one level. -/
theorem InL.exists_bound (a : V) : ∃ β : V, IsOrd β ∧ ∀ x, x ∈ a → InL X x → x ∈ Lv X β := by
  obtain ⟨b, hb⟩ := exists_collection (F := fun x β => InL X x → IsOrd β ∧ x ∈ Lv X β) a (fun x _ => by
    by_cases h : InL X x
    · obtain ⟨β, hβ, h⟩ := h; exact ⟨β, fun _ => ⟨hβ, h⟩⟩
    · exact ⟨∅, fun h' => (h h').elim⟩) (by prove_def)
  refine ⟨sUnion (sep b IsOrd), isOrd_sUnion fun α hα => ((mem_sep).1 hα).2, fun x hx hxL => ?_⟩
  obtain ⟨β, hβ, h⟩ := hb x hx
  exact Lv_mono (fun z hz => mem_sUnion.2 ⟨β, (mem_sep).2 ⟨hβ, (h hxL).1⟩, hz⟩) x (h hxL).2

/-- **Reflection for `L(X)`.** -/
theorem InL.exists_stage {n k : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin k → V) (hc : ∀ i, InL X (c i)) : ∃ Θ, IsLim Θ ∧ Lv X Θ = sep (Vs Θ) (InL X) ∧
    (∀ i, c i ∈ Lv X Θ) ∧ ∀ e : Fin n → V, (∀ i, e i ∈ Lv X Θ) → (RIn (Lv X Θ) φ e ↔ RC (InL X) φ e) := by
  obtain ⟨G, hG, hGo, h1⟩ := exists_reflecting_op_class (N := InL X) (by prove_def) φ
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf => hG.subst (t := fun _ => _) fun _ => hf
  let Q : V → V → Prop := fun α β => ∀ x, x ∈ Vs α → InL X x → x ∈ Lv X β
  have hQ : ∀ α, IsOrd (lst (Q α)) ∧ Q α (lst (Q α)) := fun α => by
    obtain ⟨β, hβ, h⟩ := InL.exists_bound (X := X) (Vs α)
    have := lst_spec (P := Q α) hβ h
    exact ⟨this.1, this.2.1⟩
  have hQd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => lst (Q (f c)) := fun hf => by prove_def
  obtain ⟨α₀, hα₀, hcα⟩ := exists_Vs_bound c
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  obtain ⟨Θ, hΘ, h2, h3, -⟩ := exists_closed_stage hω₁.smallCard.1 hα₀ (G := fun α => G α ∪ (lst (Q α) ∪ succ (rk (Lv X α)))) (by prove_def)
    fun α hα => (hGo α hα).union ((hQ α).1.union (isOrd_rk _).succ)
  have ho : ∀ α, α ∈ Θ → IsOrd α := fun α hα => hΘ.1.mem hα
  have k1 : ∀ α, α ∈ Θ → G α ∈ Θ := fun α hα => (hGo α (ho α hα)).mem_of_subset_of_mem hΘ.1 (fun z hz => mem_union.2 (.inl hz)) (h3 α hα)
  have k2 : ∀ α, α ∈ Θ → lst (Q α) ∈ Θ := fun α hα => (hQ α).1.mem_of_subset_of_mem hΘ.1 (fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))) (h3 α hα)
  have k3 : ∀ α, α ∈ Θ → succ (rk (Lv X α)) ∈ Θ := fun α hα =>
    (isOrd_rk _).succ.mem_of_subset_of_mem hΘ.1 (fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))) (h3 α hα)
  have key : Lv X Θ = sep (Vs Θ) (InL X) := SetModel.ext fun x => by
    rw [mem_sep]
    constructor
    · intro hx
      refine ⟨?_, Θ, hΘ.1, hx⟩
      rw [Lv_lim hΘ, mem_bigU] at hx
      obtain ⟨α, hα, hx⟩ := hx
      exact (mem_Vs hΘ.1).2 (hΘ.1.trans (rk_mem hx) (hΘ.1.trans (mem_succ.2 (.inr rfl)) (k3 α hα)))
    · rintro ⟨hx, hxL⟩
      have h4 := hΘ.2.2 _ ((mem_Vs hΘ.1).1 hx)
      have h5 := (hQ _).2 x (mem_Vs_succ_rk x) hxL
      rw [Lv_lim hΘ, mem_bigU]
      exact ⟨_, k2 _ h4, h5⟩
  refine ⟨Θ, hΘ, key, fun i => ?_, ?_⟩
  · rw [key, mem_sep]; exact ⟨Vs_mono hα₀ hΘ.1 ((hα₀.subset_iff hΘ.1).2 (.inl h2)) _ (hcα i), hc i⟩
  · rw [key]; exact h1 Θ hΘ k1

/-- A subset of `M` that is definable in the structure `M`. -/
theorem mem_PDef_of_DP {M y : V} (hy : y ⊆ M) {P : setSub M → Prop} (hP : DP fun c : Fin 1 → setSub M => P (c 0)) (h : ∀ x : setSub M, (x : V) ∈ y ↔ P x) : y ∈ PDef M := by
  obtain ⟨n, φ, a, hφ⟩ := hP.exists_formula
  refine mem_PDef_of_formula hy φ (c := fun i => (a i : V)) (fun i => (a i).2) fun x hx => ?_
  have h1 := hφ fun _ => (⟨x, hx⟩ : setSub M)
  rw [h ⟨x, hx⟩, h1, ← rIn_iff]
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]; exact congrArg _ (Fin.append_right a (fun _ => (⟨x, hx⟩ : setSub M)) 0)
  · rw [Fin.snoc_castSucc]; exact congrArg _ (Fin.append_left a (fun _ => (⟨x, hx⟩ : setSub M)) i)

theorem PDef_subset_Lv {α : V} (hα : IsOrd α) : PDef (Lv X α) ⊆ Lv X (succ α) := by rw [Lv_succ hα]; exact Subset.refl _

theorem inL_Lv {α : V} (hα : IsOrd α) : InL X (Lv X α) := by
  refine ⟨succ α, hα.succ, PDef_subset_Lv hα _ ?_⟩
  exact mem_PDef_of_DP (P := fun _ => True) (Subset.refl _) (DP.const True) fun x => iff_true_intro x.2

/-- **Separation in `L(X)`.** -/
theorem InL.exists_sep {P : classSub (InL X) → Prop} (hP : DP fun c : Fin 1 → classSub (InL X) => P (c 0)) (a : classSub (InL X)) :
    ∃ b : classSub (InL X), ∀ x, x ∈ b ↔ x ∈ a ∧ P x := by
  obtain ⟨n, φ, d, hφ⟩ := hP.exists_formula
  obtain ⟨Θ, hΘ, -, h1, h2⟩ := InL.exists_stage φ (Fin.snoc (fun i => (d i : V)) (a : V) : Fin (n + 1) → V) (Fin.lastCases (by rw [Fin.snoc_last]; exact a.2) fun i => by rw [Fin.snoc_castSucc]; exact (d i).2)
  have ha : (a : V) ∈ Lv X Θ := by simpa using h1 (Fin.last n)
  have hd : ∀ i, (d i : V) ∈ Lv X Θ := fun i => by simpa using h1 i.castSucc
  have htr := isTrans_Lv X Θ
  have hin : ∀ {x : V}, x ∈ Lv X Θ → InL X x := fun hx => ⟨Θ, hΘ.1, hx⟩
  -- the truth of the formula at the parameters
  have h3 : ∀ x : classSub (InL X), P x ↔ RC (InL X) φ (Fin.append (fun i => (d i : V)) fun _ => (x : V)) := fun x => by
    rw [hφ fun _ => x, ← rC_iff]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have hdef : ∀ {m : ℕ} (t : (Fin m → V) → V), DT t → DP fun c => RC (InL X) φ (Fin.append (fun i => (d i : V)) fun _ => t c) := fun t ht => by
    refine (DP.rC (N := InL X) (by prove_def) φ (v := Fin.append (fun i _ => (d i : V)) fun _ => t) ?_).congr fun c => iff_of_eq (congrArg _ (funext fun i => ?_))
    · exact Fin.addCases (fun i => by simpa using DT.const _) fun i => by simpa using ht
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have hb : ∀ x, x ∈ sep (a : V) (fun x => RC (InL X) φ (Fin.append (fun i => (d i : V)) fun _ => x)) ↔ x ∈ (a : V) ∧ RC (InL X) φ (Fin.append (fun i => (d i : V)) fun _ => x) :=
    fun x => mem_sep (hdef _ (.var 0))
  have hbL : sep (a : V) (fun x => RC (InL X) φ (Fin.append (fun i => (d i : V)) fun _ => x)) ∈ PDef (Lv X Θ) := by
    refine mem_PDef_of_DP (fun x hx => htr _ ha _ ((hb x).1 hx).1)
      (P := fun x => x ∈ (⟨a, ha⟩ : setSub (Lv X Θ)) ∧ φ.Realize Empty.elim (Fin.append (fun i => (⟨d i, hd i⟩ : setSub (Lv X Θ))) fun _ => x)) ?_ fun x => ?_
    · refine DP.and (.mem (.var 0) (.const _)) (((DP.of_formula φ).subst (t := Fin.append (fun i _ => (⟨d i, hd i⟩ : setSub (Lv X Θ))) fun _ c => c 0) ?_).congr fun c =>
        iff_of_eq (congrArg _ (funext fun i => ?_)))
      · exact Fin.addCases (fun i => by simpa using DT.const _) fun i => by simpa using DT.var _
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    · rw [hb, ← rIn_iff, ← SetModel.coe_mem_coe]
      refine and_congr Iff.rfl ?_
      have h4 : (fun i => ((Fin.append (fun i => (⟨d i, hd i⟩ : setSub (Lv X Θ))) (fun _ => x) : Fin (n + 1) → setSub (Lv X Θ)) i : V)) = Fin.append (fun i => (d i : V)) fun _ => (x : V) := by
        funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      rw [h4]
      exact (h2 _ (Fin.addCases (fun i => by simpa using hd i) fun i => by rw [Fin.append_right]; exact x.2)).symm
  refine ⟨⟨_, succ Θ, hΘ.1.succ, PDef_subset_Lv hΘ.1 _ hbL⟩, fun x => ?_⟩
  rw [← SetModel.coe_mem_coe, h3, ← SetModel.coe_mem_coe]
  exact hb x

theorem inL_of_subset_Lv {α y : V} (hα : IsOrd α) (hy : y ⊆ Lv X α) {P : setSub (Lv X α) → Prop} (hP : DP fun c : Fin 1 → setSub (Lv X α) => P (c 0))
    (h : ∀ x : setSub (Lv X α), (x : V) ∈ y ↔ P x) : y ∈ Lv X (succ α) := PDef_subset_Lv hα _ (mem_PDef_of_DP hy hP h)

theorem empty_mem_Lv_succ {α : V} (hα : IsOrd α) : ∅ ∈ Lv X (succ α) :=
  inL_of_subset_Lv hα (P := fun _ => False) (fun x hx => (notMem_empty x hx).elim) (DP.const False) fun _ => iff_false_intro (notMem_empty _)

theorem succ_mem_Lv_succ {α x : V} (hα : IsOrd α) (hx : x ∈ Lv X α) : succ x ∈ Lv X (succ α) := by
  refine inL_of_subset_Lv hα (P := fun z => z ∈ (⟨x, hx⟩ : setSub (Lv X α)) ∨ z = ⟨x, hx⟩) (fun z hz => ?_) (by prove_def) fun z => ?_
  · rcases mem_succ.1 hz with h | rfl
    · exact isTrans_Lv X α _ hx _ h
    · exact hx
  · rw [mem_succ, ← SetModel.coe_mem_coe, Subtype.ext_iff]

/-- **`L(X)` is a model of ZF.** -/
instance isZF_inL (X : V) : IsZF (classSub (InL X)) := by
  have hN : DP fun c : Fin 1 → V => InL X (c 0) := by prove_def
  have hco : ∀ {x y : classSub (InL X)}, (x : V) ∈ (y : V) ↔ x ∈ y := SetModel.coe_mem_coe
  -- a subset of a level
  have key : ∀ {β : V}, IsOrd β → ∀ P : classSub (InL X) → Prop, DP (fun c : Fin 1 → classSub (InL X) => P (c 0)) → (∀ x, P x → (x : V) ∈ Lv X β) →
      ∃ b : classSub (InL X), ∀ x, x ∈ b ↔ P x := fun {β} hβ P hP h => by
    obtain ⟨b, hb⟩ := InL.exists_sep hP ⟨Lv X β, inL_Lv hβ⟩
    exact ⟨b, fun x => (hb x).trans ⟨fun h1 => h1.2, fun h1 => ⟨hco.1 (h x h1), h1⟩⟩⟩
  have hlim : ∀ x y : classSub (InL X), ∃ β : V, IsOrd β ∧ (x : V) ∈ Lv X β ∧ (y : V) ∈ Lv X β := fun x y => by
    obtain ⟨β, hβ, h⟩ := InL.exists_bound (X := X) (upair (x : V) y)
    exact ⟨β, hβ, h _ (by simp) x.2, h _ (by simp) y.2⟩
  exact {
    ext := fun x y h => Subtype.ext (SetModel.ext fun z => ⟨fun hz => hco.2 ((h ⟨z, x.2.mem hz⟩).1 (hco.1 hz)), fun hz => hco.2 ((h ⟨z, y.2.mem hz⟩).2 (hco.1 hz))⟩)
    pair := fun x y => by
      obtain ⟨β, hβ, hx, hy⟩ := hlim x y
      exact key hβ (fun z => z = x ∨ z = y) (by prove_def) fun z hz => by rcases hz with rfl | rfl <;> assumption
    union := fun x => by
      obtain ⟨β, hβ, hx, -⟩ := hlim x x
      exact key hβ (fun z => ∃ y, y ∈ x ∧ z ∈ y) (by prove_def) fun z ⟨y, hy, hz⟩ => isTrans_Lv X β _ (isTrans_Lv X β _ hx _ (hco.2 hy)) _ (hco.2 hz)
    power := fun x => by
      obtain ⟨β, hβ, h⟩ := InL.exists_bound (X := X) (power (x : V))
      exact key hβ (fun y => ∀ z, z ∈ y → z ∈ x) (by prove_def) fun y hy => h _ (mem_power.2 fun z hz => hco.2 (hy ⟨z, y.2.mem hz⟩ (hco.1 hz))) y.2
    infinity := by
      have hω := isLim_omega (V := V)
      refine ⟨⟨Lv X omega, inL_Lv hω.1⟩, ⟨⟨∅, _, isOrd_empty.succ, empty_mem_Lv_succ isOrd_empty⟩, hco.1 ?_, fun z hz => notMem_empty _ (hco.2 hz)⟩, fun x hx => ?_⟩
      · exact Lv_mono (hω.1.1 _ (hω.2.2 _ empty_mem_omega)) _ (empty_mem_Lv_succ isOrd_empty)
      · have h1 := hco.2 hx
        change (x : V) ∈ Lv X omega at h1
        rw [Lv_lim hω, mem_bigU] at h1
        obtain ⟨α, hα, h1⟩ := h1
        have h2 := succ_mem_Lv_succ (hω.1.mem hα) h1
        refine ⟨⟨succ (x : V), _, (hω.1.mem hα).succ, h2⟩, hco.1 (Lv_mono (hω.1.1 _ (hω.2.2 _ hα)) _ h2), fun z => ?_⟩
        rw [← hco, ← hco, Subtype.ext_iff]
        exact mem_succ
    foundation := fun x ⟨y, hy⟩ => by
      obtain ⟨z, hz, h⟩ := IsZ.foundation (x : V) ⟨y, hco.2 hy⟩
      exact ⟨⟨z, x.2.mem hz⟩, hco.1 hz, fun w hw hw' => h w (hco.2 hw) (hco.2 hw')⟩
    sep := fun P hP a => InL.exists_sep hP a
    replacement := fun F hF a hfun => by
      obtain ⟨F', hF', hFF⟩ := DP.exists_lift hN hF
      have hF2 : ∀ x y : classSub (InL X), F' ![(x : V), (y : V)] ↔ F x y := fun x y => by
        rw [← show (fun i => ((![x, y] : Fin 2 → classSub (InL X)) i : V)) = ![(x : V), (y : V)] from funext fun i => by fin_cases i <;> rfl]
        exact hFF ![x, y]
      have hF3 : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => F' ![f c, g c] := fun {m f g} hf hg => by
        refine (hF'.subst (t := ![f, g]) fun i => ?_).congr fun c => iff_of_eq (congrArg _ (funext fun i => ?_))
        · fin_cases i
          · exact hf
          · exact hg
        · fin_cases i <;> rfl
      obtain ⟨b, hb⟩ := exists_collection (F := fun x y => (∃ y', InL X y' ∧ F' ![x, y']) → InL X y ∧ F' ![x, y]) (a : V) (fun x _ => by
        by_cases h : ∃ y', InL X y' ∧ F' ![x, y']
        · obtain ⟨y', h⟩ := h; exact ⟨y', fun _ => h⟩
        · exact ⟨∅, fun h' => (h h').elim⟩) (by prove_def)
      obtain ⟨β, hβ, h⟩ := InL.exists_bound (X := X) b
      refine key hβ (fun y => ∃ x, x ∈ a ∧ F x y) (by
        have hF4 : ∀ {m : ℕ} {f g : (Fin m → classSub (InL X)) → classSub (InL X)}, DT f → DT g → DP fun c => F (f c) (g c) := fun hf hg => DP.comp₂ hF hf hg
        prove_def) fun y ⟨x, hx, hxy⟩ => ?_
      obtain ⟨y', hy', h1⟩ := hb x (hco.2 hx)
      obtain ⟨h2, h3⟩ := h1 ⟨y, y.2, (hF2 x y).2 hxy⟩
      rw [hfun x hx y ⟨y', h2⟩ hxy ((hF2 x ⟨y', h2⟩).1 h3)]
      exact h y' hy' h2 }

end Z

end SetModel
