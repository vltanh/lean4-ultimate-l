module

public import UltimateL.Basic.SetTheory.ClassStructure
public import UltimateL.Basic.SetTheory.Reflection
public import UltimateL.Basic.SetTheory.SetModels

/-!
# Reflection for definable classes

Let `N` be a definable class. `RC N φ c` is the truth of `φ` at `c` with all quantifiers restricted to `N`; it is the truth of `φ` in the structure `classSub N` (`rC_iff`), and is definable in
`V` (`DP.rC`). For every formula there are arbitrarily large limit ordinals `Θ` such that the structures `V_Θ ∩ N` and `N` agree about the formula at the elements of `V_Θ ∩ N`
(`exists_reflecting_op_class`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

/-- The truth of `φ` with all quantifiers restricted to the class `N`. -/
def RC (N : V → Prop) : ∀ {n : ℕ}, L.BoundedFormula Empty n → (Fin n → V) → Prop
  | _, .falsum, _ => False
  | _, .equal s t, c => tv s c = tv t c
  | _, .rel r ts, c => ARel r fun i => tv (ts i) c
  | _, .imp φ ψ, c => RC N φ c → RC N ψ c
  | _, .all φ, c => ∀ x, N x → RC N φ (Fin.snoc c x)

/-- Truth in the structure `classSub N`. -/
theorem rC_iff {N : V → Prop} {n : ℕ} (φ : L.BoundedFormula Empty n) : ∀ c : Fin n → classSub N, RC N φ (fun i => (c i : V)) ↔ φ.Realize Empty.elim c := by
  have ht : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (c : Fin n → classSub N), tv t (fun i => (c i : V)) = ((tv t c : classSub N) : V) := fun t c => by
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => rfl
    | func f _ => exact f.elim
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t =>
    intro c
    change tv s _ = tv t _ ↔ tv s c = tv t c
    rw [ht, ht]
    exact Subtype.val_injective.eq_iff
  | rel r ts =>
    cases r
    intro c
    change tv (ts 0) _ ∈ tv (ts 1) _ ↔ _
    rw [ht, ht]
    refine SetModel.coe_mem_coe.trans (iff_of_eq (congrArg (Structure.RelMap (L := L) (M := classSub N) Rel.mem) (funext fun i => ?_)))
    match i with
    | 0 => rfl
    | 1 => rfl
  | imp φ ψ ih₁ ih₂ => exact fun c => (imp_congr (ih₁ c) (ih₂ c)).trans BoundedFormula.realize_imp.symm
  | @all n φ ih =>
    intro c
    rw [BoundedFormula.realize_all]
    have hs : ∀ x : classSub N, (Fin.snoc (fun i => (c i : V)) (x : V) : Fin (n + 1) → V) = fun i => ((Fin.snoc c x : Fin (n + 1) → classSub N) i : V) := fun x => by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    exact ⟨fun h x => (ih _).1 (hs x ▸ h x x.2), fun h x hx => by
      have := (ih _).2 (h ⟨x, hx⟩)
      rwa [← hs] at this⟩

/-- Truth in a definable class is definable. -/
theorem DP.rC {N : V → Prop} (hN : DP fun c : Fin 1 → V => N (c 0)) {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∀ {m : ℕ} {v : Fin n → (Fin m → V) → V}, (∀ i, DT (v i)) → DP fun c => RC N φ fun i => v i c := by
  have hN' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := fun hf => hN.subst (t := fun _ => _) fun _ => hf
  induction φ with
  | falsum => exact fun _ => DP.const False
  | equal s t => intro m v hv; exact DP.eq (DT.tv hv s) (DT.tv hv t)
  | rel r ts =>
    cases r
    intro m v hv
    exact DP.mem (DT.tv hv (ts 0)) (DT.tv hv (ts 1))
  | imp φ ψ ih₁ ih₂ => intro m v hv; exact (ih₁ hv).imp (ih₂ hv)
  | @all n φ ih =>
    intro m v hv
    refine DP.all (P := fun c x => N x → RC N φ (Fin.snoc (fun i => v i c) x)) (DP.imp (hN' (.var _)) ?_)
    have := ih (v := Fin.snoc (fun i c => v i (Fin.init c)) fun c => c (Fin.last m)) fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using DT.var _
      · simpa using (hv i).comp_init
    refine this.congr fun c => iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-- A definable relation on a definable class is the restriction of a definable relation. -/
theorem DP.exists_lift {N : V → Prop} (hN : DP fun c : Fin 1 → V => N (c 0)) {k : ℕ} {P : (Fin k → classSub N) → Prop} (hP : DP P) :
    ∃ P' : (Fin k → V) → Prop, DP P' ∧ ∀ c : Fin k → classSub N, P' (fun i => (c i : V)) ↔ P c := by
  obtain ⟨n, φ, d, hφ⟩ := hP.exists_formula
  refine ⟨fun c => RC N φ (Fin.append (fun i => (d i : V)) c), ?_, fun c => ?_⟩
  · refine (DP.rC hN φ (v := Fin.append (fun i _ => (d i : V)) fun i c => c i) ?_).congr fun c => iff_of_eq (congrArg _ (funext fun i => ?_))
    · exact Fin.addCases (fun i => by simpa using DT.const _) fun i => by simpa using DT.var _
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  · rw [hφ c, ← rC_iff]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

section ZF

variable [IsZF V]

/-- **Reflection for a definable class.** For every formula there is a definable operation on ordinals such that, for the limit ordinals `Θ` closed under it, `V_Θ ∩ N` reflects the formula
for the class `N`. -/
theorem exists_reflecting_op_class {N : V → Prop} (hN : DP fun c : Fin 1 → V => N (c 0)) {n : ℕ} (φ : L.BoundedFormula Empty n) : ∃ G : V → V,
    (DT fun c : Fin 1 → V => G (c 0)) ∧ (∀ α : V, IsOrd α → IsOrd (G α)) ∧ ∀ Θ : V, IsLim Θ → (∀ α, α ∈ Θ → G α ∈ Θ) →
      ∀ c : Fin n → V, (∀ i, c i ∈ sep (Vs Θ) N) → (RIn (sep (Vs Θ) N) φ c ↔ RC N φ c) := by
  have hN' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := fun hf => hN.subst (t := fun _ => _) fun _ => hf
  have hsplit : ∀ {G H : V → V}, (∀ α, IsOrd α → IsOrd (G α)) → (∀ α, IsOrd α → IsOrd (H α)) →
      ∀ Θ, IsLim Θ → (∀ α, α ∈ Θ → G α ∪ H α ∈ Θ) → ∀ α, α ∈ Θ → G α ∈ Θ ∧ H α ∈ Θ :=
    fun hG hH Θ hΘ hcl α hα =>
      ⟨(hG α (hΘ.1.mem hα)).mem_of_subset_of_mem hΘ.1 (fun z hz => mem_union.2 (.inl hz)) (hcl α hα),
        (hH α (hΘ.1.mem hα)).mem_of_subset_of_mem hΘ.1 (fun z hz => mem_union.2 (.inr hz)) (hcl α hα)⟩
  have hm : ∀ {Θ x : V}, x ∈ sep (Vs Θ) N ↔ x ∈ Vs Θ ∧ N x := fun {Θ x} => mem_sep (hN' (.var 0))
  induction φ with
  | falsum => exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ c _ => Iff.rfl⟩
  | equal s t => exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ c _ => Iff.rfl⟩
  | rel r ts => exact ⟨fun α => α, .var 0, fun _ h => h, fun Θ _ _ c _ => Iff.rfl⟩
  | imp φ ψ ih₁ ih₂ =>
    obtain ⟨G, hG, hGo, h1⟩ := ih₁
    obtain ⟨H, hH, hHo, h2⟩ := ih₂
    have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf => hG.subst (t := fun _ => _) fun _ => hf
    have hH' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => H (f c) := fun hf => hH.subst (t := fun _ => _) fun _ => hf
    refine ⟨fun α => G α ∪ H α, by prove_def, fun α hα => (hGo α hα).union (hHo α hα), fun Θ hΘ hcl c hc => ?_⟩
    have key := hsplit hGo hHo Θ hΘ hcl
    exact imp_congr (h1 Θ hΘ (fun α hα => (key α hα).1) c hc) (h2 Θ hΘ (fun α hα => (key α hα).2) c hc)
  | @all n φ ih =>
    obtain ⟨G, hG, hGo, h1⟩ := ih
    have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf => hG.subst (t := fun _ => _) fun _ => hf
    -- a bound for the witnesses with parameters in `V_α`
    have hR : ∀ {m : ℕ} {v : Fin (n + 1) → (Fin m → V) → V}, (∀ i, DT (v i)) → DP fun c => N (v (Fin.last n) c) ∧ ¬ RC N φ fun i => v i c :=
      fun hv => (hN' (hv _)).and (DP.rC hN φ hv).not
    let Q : V → V → Prop := fun α β => ∀ c : Fin n → V, (∀ i, c i ∈ Vs α) → (∃ y, N y ∧ ¬ RC N φ (Fin.snoc c y)) → ∃ y, y ∈ Vs β ∧ N y ∧ ¬ RC N φ (Fin.snoc c y)
    have hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by
      have hall : DP fun c : Fin (2 + n) → V => ∀ i : Fin n, c (Fin.natAdd 2 i) ∈ Vs (c (Fin.castAdd n 0)) := by
        have : ∀ j : ℕ, j ≤ n → DP fun c : Fin (2 + n) → V => ∀ i : Fin n, i.1 < j → c (Fin.natAdd 2 i) ∈ Vs (c (Fin.castAdd n 0)) := by
          intro j hj
          induction j with
          | zero => exact (DP.const True).congr fun _ => by simp
          | succ j ih =>
            have h2 : DP fun c : Fin (2 + n) → V => c (Fin.natAdd 2 ⟨j, hj⟩) ∈ Vs (c (Fin.castAdd n 0)) := by prove_def
            refine ((ih (by omega)).and h2).congr fun c => ⟨fun h => ⟨fun i hi => h i (by omega), h ⟨j, hj⟩ (by simp)⟩, fun h i hi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
            · exact h.1 i h'
            · obtain rfl : i = ⟨j, hj⟩ := Fin.ext h'
              exact h.2
        exact (this n le_rfl).congr fun c => by simp
      have hP : DP fun c : Fin (2 + n + 1) → V => N (c (Fin.last _)) ∧ ¬ RC N φ (Fin.snoc (fun i => Fin.init c (Fin.natAdd 2 i)) (c (Fin.last _)) : Fin (n + 1) → V) := by
        refine (hR (v := Fin.snoc (fun i c => c (Fin.natAdd 2 i).castSucc) fun c => c (Fin.last _)) fun i => ?_).congr fun c => ?_
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa using DT.var _
          · simpa using DT.var _
        · rw [Fin.snoc_last]
          refine and_congr Iff.rfl (not_congr (iff_of_eq (congrArg _ (funext fun i => ?_))))
          refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init_def]
      have := DP.all_tuple (m := 2) (k := n) (hall.imp ((DP.ex (P := fun (c : Fin (2 + n) → V) y =>
        N y ∧ ¬ RC N φ (Fin.snoc (fun i => c (Fin.natAdd 2 i)) y : Fin (n + 1) → V)) hP).imp
          (DP.ex (P := fun (c : Fin (2 + n) → V) y => y ∈ Vs (c (Fin.castAdd n 1)) ∧
            N y ∧ ¬ RC N φ (Fin.snoc (fun i => c (Fin.natAdd 2 i)) y : Fin (n + 1) → V)) (DP.and (by prove_def) hP))))
      exact this.congr fun c => by simp [Q]
    have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
    have hex : ∀ α, IsOrd (lst (Q α)) ∧ Q α (lst (Q α)) := fun α => by
      obtain ⟨β, h2, h3⟩ := exists_witness_bound (Vs α) (k := n) (P := fun d => N (d (Fin.last n)) ∧ ¬ RC N φ d) (hR (v := fun i c => c i) fun i => .var i)
      have := lst_spec (P := Q α) h2 fun c hc hy => by simpa using h3 c hc (by simpa using hy)
      exact ⟨this.1, this.2.1⟩
    refine ⟨fun α => G α ∪ lst (Q α), by prove_def, fun α hα => (hGo α hα).union (hex α).1, fun Θ hΘ hcl c hc => ?_⟩
    have key := hsplit hGo (fun α _ => (hex α).1) Θ hΘ hcl
    have hφ := h1 Θ hΘ fun α hα => (key α hα).1
    have hs : ∀ x, x ∈ sep (Vs Θ) N → ∀ i, (Fin.snoc c x : Fin (n + 1) → V) i ∈ sep (Vs Θ) N := fun x hx =>
      Fin.lastCases (by simpa using hx) fun i => by simpa using hc i
    constructor
    · intro h x hxN
      by_contra hx
      obtain ⟨α, hα, h2⟩ := exists_common_stage hΘ c fun i => (hm.1 (hc i)).1
      obtain ⟨y, hy, hyN, h3⟩ := (hex α).2 c h2 ⟨x, hxN, hx⟩
      have hy' : y ∈ sep (Vs Θ) N := hm.2 ⟨Vs_mono (hex α).1 hΘ.1 ((((hex α).1).subset_iff hΘ.1).2 (.inl (key α hα).2)) y hy, hyN⟩
      exact h3 ((hφ _ (hs y hy')).1 (h y hy'))
    · intro h x hx
      exact (hφ _ (hs x hx)).2 (h x (hm.1 hx).2)

end ZF

end SetModel
