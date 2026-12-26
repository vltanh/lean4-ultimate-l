module

public import UltimateL.Basic.SetTheory.Club
public import UltimateL.Basic.SetTheory.ConstructibleCodes
public import UltimateL.Basic.SetTheory.ConstructibleModel
public import UltimateL.Basic.SetTheory.UniformTerms

/-!
# The least level of `L(X)` that is a model of ZF

`IsZFs M` is a formula of set theory that says of a transitive set `M` that `(M, ∈)` is a model of ZF. The schemes of separation and collection are replaced by one statement about all
subsets of `M` that are definable in `(M, ∈)` with parameters.

* `IsZFs.isZF`: the structure `(M, ∈)` satisfies ZF.
* `EndEmb.isZFs_iff`, `EndEmb.isLst_iff`: `IsZFs` and `IsLst` are absolute between transitive models of ZF.
* `IsInacc.isZFs_Lv`: if `μ` is inaccessible and `X ∈ V_μ`, then `L_μ(X)` satisfies ZF. For separation, `IsInacc.exists_reflect` gives a level `L_α(X)` below that satisfies the same formulas.
* `IsLst X γ`: `γ` is the least ordinal such that `L_γ(X)` is a model of ZF.
* `IsZFs.inL`: a level `L_γ(X)` that is a model of ZF satisfies `V = L(X)`.

## References

* K. Kunen, *Set Theory*, North-Holland (1980), Chapters V and VI.
* K. J. Devlin, *Constructibility*, Springer (1984), Chapter II.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The transitive set `M` satisfies ZF. The schemes of separation and collection are stated for the subsets `D` of `M` that are definable
in `(M, ∈)` with parameters. -/
def IsZFs (M : V) : Prop :=
  IsTrans M ∧ (∃ w, w ∈ M ∧ IsInductive w) ∧ (∀ x y, x ∈ M → y ∈ M → upair x y ∈ M) ∧ (∀ x, x ∈ M → sUnion x ∈ M) ∧
    (∀ x, x ∈ M → sep M (fun y => y ⊆ x) ∈ M) ∧ ∀ D, D ∈ PDef M → (∀ a, a ∈ M → a ∩ D ∈ M) ∧
      ∀ a, a ∈ M → (∀ x, x ∈ a → ∃ y, y ∈ M ∧ opair x y ∈ D) → ∃ b, b ∈ M ∧ ∀ x, x ∈ a → ∃ y, y ∈ b ∧ opair x y ∈ D

@[defn] protected theorem DP.isZFs {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsZFs (f c) := by
  unfold IsZFs; prove_def

/-- A predicate that is definable in the structure `M` is given by an element of `PDef M`. -/
theorem exists_mem_PDef {M : V} {P : setSub M → Prop} (hP : DP fun c : Fin 1 → setSub M => P (c 0)) :
    ∃ D, D ∈ PDef M ∧ ∀ x : setSub M, (x : V) ∈ D ↔ P x := by
  obtain ⟨n, φ, d, hφ⟩ := hP.exists_formula
  have h1 : ∀ x : setSub M, P x ↔ RIn M φ (Fin.append (fun i => (d i : V)) fun _ => (x : V)) := fun x => by
    rw [hφ fun _ => x, ← rIn_iff]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have h2 : DP fun c : Fin 1 → V => RIn M φ (Fin.append (fun i => (d i : V)) fun _ => c 0) := by
    refine DP.rIn φ (.const M) (v := fun i c => (Fin.append (fun i => (d i : V)) (fun _ => c 0) : Fin (n + 1) → V) i) fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using DT.const (d i : V)
    · simpa using DT.var 0
  have h3 : ∀ z, z ∈ sep M (fun x => RIn M φ (Fin.append (fun i => (d i : V)) fun _ => x)) ↔
    z ∈ M ∧ RIn M φ (Fin.append (fun i => (d i : V)) fun _ => z) := fun z => mem_sep h2
  have h4 : ∀ x : setSub M, (x : V) ∈ sep M (fun x => RIn M φ (Fin.append (fun i => (d i : V)) fun _ => x)) ↔ P x := fun x => by
    rw [h3, h1]; exact and_iff_right x.2
  exact ⟨_, mem_PDef_of_DP (fun z hz => ((h3 z).1 hz).1) hP h4, h4⟩

/-- A transitive set with `IsZFs` satisfies Zermelo set theory. -/
theorem IsZFs.isZ {M : V} (h : IsZFs M) : IsZ (setSub M) := by
  obtain ⟨hT, ⟨w, hw, hw0, hws⟩, hp, hU, hP, hD⟩ := h
  have hco : ∀ {x y : setSub M}, (x : V) ∈ (y : V) ↔ x ∈ y := SetModel.coe_mem_coe
  have hext : ∀ {x : setSub M} {P : V → Prop}, (∀ z, z ∈ (x : V) ↔ P z) → ∀ z : setSub M, z ∈ x ↔ P z := fun h z => hco.symm.trans (h z)
  refine { ext := fun x y h => Subtype.ext (SetModel.ext fun z => ?_), pair := fun x y => ?_, union := fun x => ?_, power := fun x => ?_,
           infinity := ?_, foundation := fun x h => ?_, sep := fun P hP' a => ?_ }
  · constructor
    · exact fun hz => hco.2 ((h ⟨z, hT _ x.2 z hz⟩).1 (hco.1 hz))
    · exact fun hz => hco.2 ((h ⟨z, hT _ y.2 z hz⟩).2 (hco.1 hz))
  · exact ⟨⟨_, hp _ _ x.2 y.2⟩, fun z => (hext (fun z => mem_upair) z).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)⟩
  · refine ⟨⟨_, hU _ x.2⟩, fun z => (hext (fun z => mem_sUnion) z).trans ?_⟩
    exact ⟨fun ⟨y, hy, hz⟩ => ⟨⟨y, hT _ x.2 y hy⟩, hco.1 hy, hco.1 hz⟩, fun ⟨y, hy, hz⟩ => ⟨y, hco.2 hy, hco.2 hz⟩⟩
  · refine ⟨⟨_, hP _ x.2⟩, fun y => (hext (fun z => mem_sep (P := fun y => y ⊆ (x : V))) y).trans ?_⟩
    exact ⟨fun h z hz => hco.1 (h.2 z (hco.2 hz)), fun h => ⟨y.2, fun z hz => hco.2 (h ⟨z, hT _ y.2 z hz⟩ (hco.1 hz))⟩⟩
  · refine ⟨⟨w, hw⟩, ⟨⟨∅, hT _ hw _ hw0⟩, hco.1 hw0, fun z hz => notMem_empty _ (hco.2 hz)⟩, fun x hx => ?_⟩
    have hx' : succ (x : V) ∈ w := hws _ (hco.2 hx)
    exact ⟨⟨_, hT _ hw _ hx'⟩, hco.1 hx', fun z => (hext (fun z => mem_succ) z).trans (or_congr hco Subtype.ext_iff.symm)⟩
  · obtain ⟨y, hy⟩ := h
    obtain ⟨z, hz, h⟩ := IsZ.foundation (x : V) ⟨y, hco.2 hy⟩
    exact ⟨⟨z, hT _ x.2 z hz⟩, hco.1 hz, fun w hw hw' => h w (hco.2 hw) (hco.2 hw')⟩
  · obtain ⟨D, hDP, h⟩ := exists_mem_PDef hP'
    exact ⟨⟨_, (hD D hDP).1 a a.2⟩, fun x => (hext (fun z => mem_inter) x).trans (and_congr hco (h x))⟩

/-- **A transitive set with `IsZFs` is a model of ZF.** -/
theorem IsZFs.isZF {M : V} (h : IsZFs M) : IsZF (setSub M) := by
  have := h.isZ
  let e := setEmb h.1
  have hco : ∀ {x y : setSub M}, (x : V) ∈ (y : V) ↔ x ∈ y := SetModel.coe_mem_coe
  have hop : ∀ x y : setSub M, ((opair x y : setSub M) : V) = opair (x : V) y := e.map_opair
  refine { replacement := fun F hF a hfun => ?_ }
  have hF' : ∀ {m : ℕ} {f g : (Fin m → setSub M) → setSub M}, DT f → DT g → DP fun c => F (f c) (g c) := fun hf hg => DP.comp₂ hF hf hg
  -- the relation `F`, made total with the value `∅`
  obtain ⟨D, hDP, hD⟩ := exists_mem_PDef (M := M) (P := fun p => ∃ x y, p = opair x y ∧ (F x y ∨ (¬ ∃ y, F x y) ∧ y = ∅)) (by prove_def)
  have hD' : ∀ x y : setSub M, opair (x : V) y ∈ D ↔ F x y ∨ (¬ ∃ y, F x y) ∧ y = ∅ := fun x y => by
    rw [← hop, hD]
    constructor
    · rintro ⟨x', y', h1, h2⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
      exact h2
    · exact fun h => ⟨x, y, rfl, h⟩
  obtain ⟨b, hb, h1⟩ := (h.2.2.2.2.2 D hDP).2 a a.2 fun x hx => by
    have hxM := h.1 _ a.2 x hx
    by_cases h2 : ∃ y, F ⟨x, hxM⟩ y
    · obtain ⟨y, hy⟩ := h2; exact ⟨y, y.2, (hD' ⟨x, hxM⟩ y).2 (.inl hy)⟩
    · exact ⟨(∅ : setSub M), (∅ : setSub M).2, (hD' ⟨x, hxM⟩ ∅).2 (.inr ⟨h2, rfl⟩)⟩
  obtain ⟨c, hc⟩ := IsZ.sep (fun y => ∃ x, x ∈ a ∧ F x y) (by prove_def) (⟨b, hb⟩ : setSub M)
  refine ⟨c, fun y => (hc y).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨x, hx, hxy⟩
  obtain ⟨y', hy', h2⟩ := h1 x (hco.2 hx)
  have h3 : y' ∈ M := h.1 _ hb y' hy'
  rcases (hD' x ⟨y', h3⟩).1 h2 with h4 | ⟨h4, -⟩
  · rw [hfun x hx y _ hxy h4]; exact hco.1 hy'
  · exact (h4 ⟨y, hxy⟩).elim

/-- The ordinals below `α` are in the level `L_α(X)`. -/
theorem ord_subset_Lv (X : V) {α : V} (hα : IsOrd α) : α ⊆ Lv X α := by
  refine mem_induction (P := fun α => IsOrd α → α ⊆ Lv X α) (by prove_def) (fun α ih hα δ hδ => ?_) α hα
  have hδO := hα.mem hδ
  have hT := isTrans_Lv X δ
  refine mem_Lv.2 (.inr ⟨δ, hδ, ?_⟩)
  by_cases h : δ ∈ Lv X δ
  · exact subset_PDef hT δ h
  have hco : ∀ {x y : setSub (Lv X δ)}, (x : V) ∈ (y : V) ↔ x ∈ y := SetModel.coe_mem_coe
  refine mem_PDef_of_DP (P := fun x => (∀ y, y ∈ x → ∀ z, z ∈ y → z ∈ x) ∧ ∀ y, y ∈ x → ∀ z, z ∈ y → ∀ w, w ∈ z → w ∈ y) (ih δ hδ hδO)
    (by prove_def) fun x => ⟨fun hx => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hxO := hδO.mem hx
    exact ⟨fun y hy z hz => hco.1 (hxO.1 y (hco.2 hy) z (hco.2 hz)), fun y hy z hz w hw => hco.1 (hxO.2 y (hco.2 hy) z (hco.2 hz) w (hco.2 hw))⟩
  · have hxO : IsOrd (x : V) := by
      refine ⟨fun y hy z hz => ?_, fun y hy z hz w hw => ?_⟩
      · have hyM := hT _ x.2 y hy
        exact hco.2 (h1 ⟨y, hyM⟩ (hco.1 hy) ⟨z, hT _ hyM z hz⟩ (hco.1 hz))
      · have hyM := hT _ x.2 y hy
        have hzM := hT _ hyM z hz
        exact hco.2 (h2 ⟨y, hyM⟩ (hco.1 hy) ⟨z, hzM⟩ (hco.1 hz) ⟨w, hT _ hzM w hw⟩ (hco.1 hw))
    rcases hxO.trichotomy hδO with h3 | h3 | h3
    · exact h3
    · have h4 : (x : V) ∈ Lv X δ := x.2
      rw [h3] at h4; exact (h h4).elim
    · exact (h (hT _ x.2 δ h3)).elim

theorem ord_mem_Lv_succ (X : V) {α : V} (hα : IsOrd α) : α ∈ Lv X (succ α) := ord_subset_Lv X hα.succ α (mem_succ.2 (.inr rfl))

/-- Every element of a level `L_γ(X)` that is a model of ZF is in the class `L(X)` of the model. -/
theorem IsZFs.inL {X γ : V} (hγ : IsOrd γ) (h : IsZFs (Lv X γ)) (hX : X ∈ Lv X γ) [IsZF (setSub (Lv X γ))] (x : setSub (Lv X γ)) :
    InL (⟨X, hX⟩ : setSub (Lv X γ)) x := by
  let e := setEmb h.1
  rcases mem_Lv.1 x.2 with h1 | ⟨β, hβ, h1⟩
  · exact inL_of_mem_tc (e.mem_iff.1 (by rw [e.map_tc, e.map_upair]; exact h1))
  · have hβO := hγ.mem hβ
    let b : setSub (Lv X γ) := ⟨β, ord_subset_Lv X hγ β hβ⟩
    have hb : IsOrd b := e.isOrd_iff.1 hβO
    refine ⟨succ b, hb.succ, e.mem_iff.1 ?_⟩
    rw [Lv_succ hb, e.map_PDef, e.map_Lv]; exact h1

/-! ### The least level that is a model of ZF -/

/-- `γ` is the least ordinal such that `L_γ(X)` is a model of ZF. -/
def IsLst (X γ : V) : Prop := IsOrd γ ∧ IsZFs (Lv X γ) ∧ ∀ β, β ∈ γ → ¬ IsZFs (Lv X β)

@[defn] protected theorem DP.isLst {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsLst (f c) (g c) := by
  unfold IsLst; prove_def

variable {X : V}

theorem IsLst.unique {γ γ' : V} (h : IsLst X γ) (h' : IsLst X γ') : γ = γ' := by
  rcases h.1.trichotomy h'.1 with h1 | h1 | h1
  · exact (h'.2.2 γ h1 h.2.1).elim
  · exact h1
  · exact (h.2.2 γ' h1 h'.2.1).elim

theorem exists_isLst {γ : V} (hγ : IsOrd γ) (h : IsZFs (Lv X γ)) : ∃ γ', IsLst X γ' ∧ γ' ⊆ γ :=
  ⟨_, lst_spec (P := fun γ => IsZFs (Lv X γ)) hγ h, lst_subset hγ h⟩

theorem self_mem_Lv (X γ : V) : X ∈ Lv X γ := mem_Lv.2 (.inl (subset_tc _ _ (by simp)))

/-- An ordinal whose level is a model of ZF is a limit. -/
theorem IsZFs.isLim {γ : V} (hγ : IsOrd γ) (h : IsZFs (Lv X γ)) : IsLim γ := by
  have := h.isZF
  let e := setEmb h.1
  let X' : setSub (Lv X γ) := ⟨X, self_mem_Lv X γ⟩
  have hX' : e X' = X := rfl
  -- a level is not an element of itself
  have h1 : ∀ x : setSub (Lv X γ), e x ≠ Lv X γ := fun x hx => mem_irrefl (Lv X γ) (by have h2 : (x : V) ∈ Lv X γ := x.2; rwa [show (x : V) = Lv X γ from hx] at h2)
  rcases hγ.cases with rfl | ⟨β, hβ, rfl⟩ | h2
  · exact (h1 (tc (upair X' X')) (by rw [e.map_tc, e.map_upair, hX', Lv_empty])).elim
  · let b : setSub (Lv X (succ β)) := ⟨β, ord_mem_Lv_succ X hβ⟩
    exact (h1 (PDef (Lv X' b)) (by rw [e.map_PDef, e.map_Lv, hX']; exact (Lv_succ hβ).symm)).elim
  · exact h2

/-! ### Closure of the levels -/

theorem inter_mem_Lv_succ {α a d : V} (hα : IsOrd α) (ha : a ∈ Lv X α) (hd : d ∈ Lv X α) : a ∩ d ∈ Lv X (succ α) := by
  refine inL_of_subset_Lv hα (P := fun z => z ∈ (⟨a, ha⟩ : setSub (Lv X α)) ∧ z ∈ (⟨d, hd⟩ : setSub (Lv X α)))
    (fun z hz => isTrans_Lv X α _ ha _ (mem_inter.1 hz).1) (by prove_def) fun z => ?_
  rw [mem_inter, ← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe]

theorem upair_mem_Lv_succ {α x y : V} (hα : IsOrd α) (hx : x ∈ Lv X α) (hy : y ∈ Lv X α) : upair x y ∈ Lv X (succ α) := by
  refine inL_of_subset_Lv hα (P := fun z => z = (⟨x, hx⟩ : setSub (Lv X α)) ∨ z = (⟨y, hy⟩ : setSub (Lv X α))) (fun z hz => ?_) (by prove_def) fun z => ?_
  · rcases mem_upair.1 hz with rfl | rfl
    · exact hx
    · exact hy
  · rw [mem_upair, Subtype.ext_iff, Subtype.ext_iff]

theorem sUnion_mem_Lv_succ {α x : V} (hα : IsOrd α) (hx : x ∈ Lv X α) : sUnion x ∈ Lv X (succ α) := by
  have hT := isTrans_Lv X α
  refine inL_of_subset_Lv hα (P := fun z => ∃ y, y ∈ (⟨x, hx⟩ : setSub (Lv X α)) ∧ z ∈ y) (fun z hz => ?_) (by prove_def) fun z => ?_
  · obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    exact hT _ (hT _ hx _ hy) _ hz
  · rw [mem_sUnion]
    exact ⟨fun ⟨y, hy, hz⟩ => ⟨⟨y, hT _ hx _ hy⟩, SetModel.coe_mem_coe.1 hy, SetModel.coe_mem_coe.1 hz⟩,
      fun ⟨y, hy, hz⟩ => ⟨y, SetModel.coe_mem_coe.2 hy, SetModel.coe_mem_coe.2 hz⟩⟩

theorem Lv_mem_Lv_succ {α : V} (hα : IsOrd α) : Lv X α ∈ Lv X (succ α) :=
  inL_of_subset_Lv hα (P := fun _ => True) (Subset.refl _) (DP.const True) fun x => iff_true_intro x.2

/-- A finite subset of the union of the levels below a limit is a subset of one level. -/
theorem exists_level_of_fins {α s : V} (hα : IsLim α) (hs : s ∈ fins (Lv X α)) : ∃ β, β ∈ α ∧ s ⊆ Lv X β := by
  refine fins_induction (P := fun s => ∃ β, β ∈ α ∧ s ⊆ Lv X β) ?_ (fun s x _ hx ih => ?_) hs (by prove_def)
  · obtain ⟨β, hβ⟩ := hα.2.1
    exact ⟨β, hβ, fun z hz => (notMem_empty z hz).elim⟩
  · obtain ⟨β, hβ, h1⟩ := ih
    rw [Lv_lim hα, mem_bigU] at hx
    obtain ⟨γ, hγ, hx⟩ := hx
    refine ⟨β ∪ γ, hα.1.union_mem hβ hγ, fun z hz => ?_⟩
    rcases mem_union.1 hz with hz | hz
    · exact Lv_mono (fun _ h => mem_union.2 (.inl h)) _ (h1 z hz)
    · rw [mem_upair, or_self] at hz
      exact Lv_mono (fun _ h => mem_union.2 (.inr h)) _ (hz ▸ hx)

theorem exists_level_of_FinSeq {α s : V} (hα : IsLim α) (hs : s ∈ FinSeq (Lv X α)) : ∃ β, β ∈ α ∧ s ∈ FinSeq (Lv X β) := by
  obtain ⟨n, hn, h1⟩ := mem_FinSeq.1 hs
  obtain ⟨β, hβ, h2⟩ := exists_level_of_fins hα (ran_mem_fins hn h1)
  exact ⟨β, hβ, mem_FinSeq.2 ⟨n, hn, h1.isFn.isFunc fun i hi => h2 _ (mem_ran.2 ⟨i, h1.opair_app_mem hi⟩)⟩⟩

theorem FinSeq_mono {M N : V} (h : M ⊆ N) : FinSeq M ⊆ FinSeq N := fun s hs => by
  obtain ⟨n, hn, h1⟩ := mem_FinSeq.1 hs
  exact mem_FinSeq.2 ⟨n, hn, h1.isFn.isFunc fun i hi => h _ (h1.app_mem hi)⟩

/-! ### Agreement of the satisfaction relations of two levels -/

/-- A code that is satisfied by a sequence is the code of a formula that is not false. -/
theorem shape_of_mem_Sat {M c s : V} (h : s ∈ Sat M c) : (∃ i j, c = opair ∅ (opair i j)) ∨ (∃ i j, c = opair (succ ∅) (opair i j)) ∨
    (∃ a b, c = opair (succ (succ ∅)) (opair a b)) ∨ ∃ a, c = opair (succ (succ (succ ∅))) a := by
  rw [Sat, recT_eq, mem_sep] at h
  rcases h.2 with ⟨i, j, h, -⟩ | ⟨i, j, h, -⟩ | ⟨i, j, h, -⟩ | ⟨i, h, -⟩
  · exact .inl ⟨i, j, h⟩
  · exact .inr (.inl ⟨i, j, h⟩)
  · exact .inr (.inr (.inl ⟨i, j, h⟩))
  · exact .inr (.inr (.inr ⟨i, h⟩))

/-- **The Tarski criterion** for the internal satisfaction relation: if `N ⊆ M` contains a counterexample for each universal formula with parameters in `N` that is false in `M`,
then `N` and `M` satisfy the same formulas with parameters in `N`. -/
theorem mem_Sat_iff_of_witness {N M : V} (hNM : N ⊆ M) (h : ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq N → (∃ y, y ∈ M ∧ snoc s y ∉ Sat M c) → ∃ y, y ∈ N ∧ snoc s y ∉ Sat M c)
    (c : V) : c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq N → (s ∈ Sat N c ↔ s ∈ Sat M c) := by
  refine tc_induction (P := fun c => c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq N → (s ∈ Sat N c ↔ s ∈ Sat M c)) (fun c ih hc s hs => ?_) c (by prove_def)
  have hs' := FinSeq_mono hNM s hs
  have ih' : ∀ a, a ∈ tc c → ∀ s, s ∈ FinSeq N → (s ∈ Sat N a ↔ s ∈ Sat M a) := fun a ha =>
    ih a ha (tc_subset (isTrans_Vs isOrd_omega) (isTrans_Vs isOrd_omega _ hc) a ha)
  by_cases hsh : (∃ i j, c = opair ∅ (opair i j)) ∨ (∃ i j, c = opair (succ ∅) (opair i j)) ∨
    (∃ a b, c = opair (succ (succ ∅)) (opair a b)) ∨ ∃ a, c = opair (succ (succ (succ ∅))) a
  · rcases hsh with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
    · rw [mem_Sat_eq hs, mem_Sat_eq hs']
    · rw [mem_Sat_mem hs, mem_Sat_mem hs']
    · rw [mem_Sat_imp hs, mem_Sat_imp hs', ih' _ mem_tc_opair_left s hs, ih' _ mem_tc_opair_right s hs]
    · rw [mem_Sat_all hs, mem_Sat_all hs']
      have ha : a ∈ Vs (omega : V) := tc_subset (isTrans_Vs isOrd_omega) (isTrans_Vs isOrd_omega _ hc) a mem_tc_opair
      constructor
      · intro h1
        by_contra hcon
        push Not at hcon
        obtain ⟨y, hy, h2⟩ := h a ha s hs hcon
        exact h2 ((ih' _ mem_tc_opair _ (snoc_mem_FinSeq hs hy)).1 (h1 y hy))
      · exact fun h1 x hx => (ih' _ mem_tc_opair _ (snoc_mem_FinSeq hs hx)).2 (h1 x (hNM x hx))
  · exact iff_of_false (fun h => hsh (shape_of_mem_Sat h)) fun h => hsh (shape_of_mem_Sat h)

end Defs

/-! ### Inaccessible levels -/

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {μ X : V}

theorem IsInacc.Lv_mem_Vs (hμ : IsInacc μ) (hX : X ∈ Vs μ) : ∀ {β : V}, β ∈ μ → Lv X β ∈ Vs μ := fun {β} => by
  have hO := hμ.1.1.1
  have hS := hμ.smallCard
  refine mem_induction (P := fun β => β ∈ μ → Lv X β ∈ Vs μ) (by prove_def) (fun β ih hβ => ?_) β
  have ih' : ∀ γ, γ ∈ β → Lv X γ ∈ Vs μ := fun γ hγ => ih γ hγ (hO.trans hγ hβ)
  obtain ⟨ξ, hξ, h1⟩ := mem_Vs'.1 hX
  have h2 : tc (upair X X) ∈ Vs μ := by
    refine mem_Vs'.2 ⟨succ ξ, hS.succ_mem hξ, tc_subset (isTrans_Vs (hO.mem hξ).succ) fun z hz => ?_⟩
    rw [mem_upair, or_self] at hz
    rw [hz, Vs_succ (hO.mem hξ), mem_power]; exact h1
  rw [Lv_eq]
  refine hS.mem_Vs (hS.union (hμ.sizeLt_of_mem h2) (hS.bigU ⟨β, hβ, .refl _⟩ (by prove_def) fun γ hγ => ?_)) fun z hz => ?_
  · exact SmallCard.subset (fun y hy => mem_power.2 (mem_PDef.1 hy).1) (hμ.power (hμ.sizeLt_of_mem (ih' γ hγ)))
  · rcases mem_union.1 hz with hz | hz
    · exact isTrans_Vs hO _ h2 z hz
    · obtain ⟨γ, hγ, hz⟩ := (mem_bigU).1 hz
      exact isTrans_mem_Vs hμ.1.1 (mem_PDef.1 hz).1 (ih' γ hγ)

/-- Witnesses in `L_μ(X)` for the elements of a small set are found in one level below `μ`. -/
theorem IsInacc.exists_level (hμ : IsInacc μ) {a : V} (ha : SizeLt a μ) {P : V → V → Prop} (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    ∃ β, β ∈ μ ∧ ∀ x, x ∈ a → (∃ y, y ∈ Lv X μ ∧ P x y) → ∃ y, y ∈ Lv X β ∧ P x y := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hP hf hg
  have hO := hμ.1.1.1
  have h1 : ∀ x, x ∈ a → ∃ γ, γ ∈ μ ∧ ((∃ y, y ∈ Lv X μ ∧ P x y) → ∃ y, y ∈ Lv X γ ∧ P x y) := fun x _ => by
    by_cases h : ∃ y, y ∈ Lv X μ ∧ P x y
    · obtain ⟨y, hy, hxy⟩ := h
      rw [Lv_lim hμ.1.1, mem_bigU] at hy
      obtain ⟨γ, hγ, hy⟩ := hy
      exact ⟨γ, hγ, fun _ => ⟨y, hy, hxy⟩⟩
    · exact ⟨∅, hO.trans empty_mem_omega hμ.2.1, fun h' => (h h').elim⟩
  have h2 : ∀ x, x ∈ a → _ := fun x hx => lst_spec (P := fun γ => γ ∈ μ ∧ ((∃ y, y ∈ Lv X μ ∧ P x y) → ∃ y, y ∈ Lv X γ ∧ P x y))
    (hO.mem (h1 x hx).choose_spec.1) (h1 x hx).choose_spec
  obtain ⟨β, hβ, h3⟩ := hμ.smallCard.bounded ha (F := fun x => lst fun γ => γ ∈ μ ∧ ((∃ y, y ∈ Lv X μ ∧ P x y) → ∃ y, y ∈ Lv X γ ∧ P x y)) (by prove_def)
    fun x hx => (h2 x hx).2.1.1
  refine ⟨β, hβ, fun x hx h => ?_⟩
  obtain ⟨y, hy, hxy⟩ := (h2 x hx).2.1.2 h
  exact ⟨y, Lv_mono ((hO.mem hβ).1 _ (h3 x hx)) _ hy, hxy⟩

/-- **Reflection.** Above each ordinal below `μ` there is a limit `α` such that `L_α(X)` and `L_μ(X)` satisfy the same formulas with parameters in `L_α(X)`. -/
theorem IsInacc.exists_reflect (hμ : IsInacc μ) (hX : X ∈ Vs μ) {β₀ : V} (hβ₀ : β₀ ∈ μ) : ∃ α, α ∈ μ ∧ β₀ ∈ α ∧ IsLim α ∧
    ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq (Lv X α) → (s ∈ Sat (Lv X α) c ↔ s ∈ Sat (Lv X μ) c) := by
  have hO := hμ.1.1.1
  have hS := hμ.smallCard
  have h1 : ∀ β, β ∈ μ → ∃ γ, γ ∈ μ ∧ β₀ ∈ γ ∧ β ∈ γ ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq (Lv X β) → (∃ y, y ∈ Lv X μ ∧ snoc s y ∉ Sat (Lv X μ) c) →
      ∃ y, y ∈ Lv X γ ∧ snoc s y ∉ Sat (Lv X μ) c := fun β hβ => by
    have hA : prod (Vs (omega : V)) (FinSeq (Lv X β)) ∈ Vs μ := prod_mem_Vs hμ.1.1 (mem_Vs'.2 ⟨omega, hμ.2.1, Subset.refl _⟩)
      (mem_Vs'.2 (by
        obtain ⟨ξ, hξ, h⟩ := mem_Vs'.1 (power_mem_Vs hμ.1.1 (prod_mem_Vs hμ.1.1 (ord_mem_Vs hμ.1.1 hμ.2.1) (hμ.Lv_mem_Vs hX hβ)))
        refine ⟨ξ, hξ, fun s hs => h s (mem_power.2 fun p hp => ?_)⟩
        obtain ⟨n, hn, h2⟩ := mem_FinSeq.1 hs
        obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 (h2.1 p hp)
        exact opair_mem_prod.2 ⟨isOrd_omega.trans hi hn, hx⟩))
    obtain ⟨γ, hγ, h⟩ := hμ.exists_level (X := X) (hμ.sizeLt_of_mem hA) (P := fun p y => snoc (psnd p) y ∉ Sat (Lv X μ) (pfst p))
    refine ⟨γ ∪ (succ β₀ ∪ succ β), hO.union_mem hγ (hO.union_mem (hS.succ_mem hβ₀) (hS.succ_mem hβ)), by simp, by simp, fun c hc s hs h3 => ?_⟩
    obtain ⟨y, hy, h4⟩ := h (opair c s) (opair_mem_prod.2 ⟨hc, hs⟩) (by simpa using h3)
    exact ⟨y, Lv_mono (fun _ h => mem_union.2 (.inl h)) _ hy, by simpa using h4⟩
  obtain ⟨f, hf, h2⟩ := exists_fn μ h1
  obtain ⟨α, -, hα, ⟨δ, hδ⟩, h3⟩ := statO_cof hS f (hf.isFunc fun β hβ => (h2 β hβ).1)
  have hαO := hO.mem hα
  have hL : IsLim α := ⟨hαO, ⟨δ, hδ⟩, fun β hβ => by
    have hβμ := hO.trans hβ hα
    refine (hαO.mem hβ).succ.mem_of_subset_of_mem hαO (fun z hz => ?_) (h3 β hβ)
    rcases mem_succ.1 hz with hz | rfl
    · exact (hO.mem (h2 β hβμ).1).trans hz (h2 β hβμ).2.2.1
    · exact (h2 _ hβμ).2.2.1⟩
  refine ⟨α, hα, hαO.trans (h2 δ (hO.trans hδ hα)).2.1 (h3 δ hδ), hL, fun c hc s hs => ?_⟩
  refine mem_Sat_iff_of_witness (Lv_mono (hO.1 _ hα)) (fun c hc s hs h => ?_) c hc s hs
  obtain ⟨β, hβ, hs⟩ := exists_level_of_FinSeq hL hs
  obtain ⟨y, hy, h4⟩ := (h2 β (hO.trans hβ hα)).2.2.2 c hc s hs h
  exact ⟨y, Lv_mono (hαO.1 _ (h3 β hβ)) _ hy, h4⟩

/-- **The level `L_μ(X)` at an inaccessible `μ` is a model of ZF.** -/
theorem IsInacc.isZFs_Lv (hμ : IsInacc μ) (hX : X ∈ Vs μ) : IsZFs (Lv X μ) := by
  have hO := hμ.1.1.1
  have hS := hμ.smallCard
  have hlev : ∀ {x}, x ∈ Lv X μ → ∃ β, β ∈ μ ∧ x ∈ Lv X β := fun hx => by
    rw [Lv_lim hμ.1.1, mem_bigU] at hx; exact hx
  have hup : ∀ {β x}, β ∈ μ → x ∈ Lv X (succ β) → x ∈ Lv X μ := fun hβ hx => Lv_mono (hO.1 _ (hS.succ_mem hβ)) _ hx
  have hjoin : ∀ {x y}, x ∈ Lv X μ → y ∈ Lv X μ → ∃ β, β ∈ μ ∧ x ∈ Lv X β ∧ y ∈ Lv X β := fun hx hy => by
    obtain ⟨β, hβ, hx⟩ := hlev hx
    obtain ⟨γ, hγ, hy⟩ := hlev hy
    exact ⟨β ∪ γ, hO.union_mem hβ hγ, Lv_mono (fun _ h => mem_union.2 (.inl h)) _ hx, Lv_mono (fun _ h => mem_union.2 (.inr h)) _ hy⟩
  refine ⟨isTrans_Lv X μ, ⟨Lv X omega, hup hμ.2.1 (Lv_mem_Lv_succ isOrd_omega), ?_, fun x hx => ?_⟩, fun x y hx hy => ?_, fun x hx => ?_, fun x hx => ?_, fun D hD => ⟨fun a ha => ?_, fun a ha h => ?_⟩⟩
  · exact Lv_mono (isOrd_omega.1 _ (succ_mem_omega empty_mem_omega)) _ (empty_mem_Lv_succ isOrd_empty)
  · rw [Lv_lim isLim_omega, mem_bigU] at hx
    obtain ⟨n, hn, hx⟩ := hx
    exact Lv_mono (isOrd_omega.1 _ (succ_mem_omega hn)) _ (succ_mem_Lv_succ (isOrd_omega.mem hn) hx)
  · obtain ⟨β, hβ, hx, hy⟩ := hjoin hx hy
    exact hup hβ (upair_mem_Lv_succ (hO.mem hβ) hx hy)
  · obtain ⟨β, hβ, hx⟩ := hlev hx
    exact hup hβ (sUnion_mem_Lv_succ (hO.mem hβ) hx)
  · -- power sets
    obtain ⟨β, hβ, hx'⟩ := hlev hx
    have h0 : ∀ y, y ∈ sep (Lv X μ) (fun y => y ⊆ x) ↔ y ∈ Lv X μ ∧ y ⊆ x := fun y => mem_sep
    have h1 : SizeLt (sep (Lv X μ) fun y => y ⊆ x) μ := SmallCard.subset (fun y hy => mem_power.2 ((h0 y).1 hy).2)
      (hμ.power (SmallCard.subset (isTrans_Lv X β _ hx') (hμ.sizeLt_of_mem (hμ.Lv_mem_Vs hX hβ))))
    obtain ⟨γ, hγ, h2⟩ := hμ.exists_level (X := X) h1 (P := fun x y => x = y)
    have hx2 : x ∈ Lv X (β ∪ γ) := Lv_mono (fun _ h => mem_union.2 (.inl h)) _ hx'
    have hβγ := hO.union_mem hβ hγ
    have h3 : ∀ y, y ∈ sep (Lv X μ) (fun y => y ⊆ x) → y ∈ Lv X (β ∪ γ) := fun y hy => by
      obtain ⟨z, hz, rfl⟩ := h2 y hy ⟨y, ((h0 y).1 hy).1, rfl⟩
      exact Lv_mono (fun _ h => mem_union.2 (.inr h)) _ hz
    refine hup hβγ (inL_of_subset_Lv (hO.mem hβγ) (P := fun y => ∀ z, z ∈ y → z ∈ (⟨x, hx2⟩ : setSub (Lv X (β ∪ γ)))) h3 (by prove_def) fun y => ?_)
    rw [h0, and_iff_right (Lv_mono (hO.1 _ hβγ) _ y.2)]
    exact ⟨fun h z hz => SetModel.coe_mem_coe.1 (h z (SetModel.coe_mem_coe.2 hz)),
      fun h z hz => SetModel.coe_mem_coe.2 (h ⟨z, isTrans_Lv X _ _ y.2 z hz⟩ (SetModel.coe_mem_coe.1 hz))⟩
  · -- separation
    obtain ⟨hDM, c, hc, s, hs, h1⟩ := mem_PDef.1 hD
    obtain ⟨β, hβ, ha⟩ := hlev ha
    obtain ⟨γ, hγ, hs⟩ := exists_level_of_FinSeq hμ.1.1 hs
    obtain ⟨α, hα, h2, hL, h3⟩ := hμ.exists_reflect hX (hO.union_mem hβ hγ)
    have hαO := hO.mem hα
    have hs' := FinSeq_mono (Lv_mono fun z hz => hαO.trans (hz : z ∈ γ) ((hO.mem hγ).mem_of_subset_of_mem hαO (fun _ h => mem_union.2 (.inr h)) h2)) s hs
    have ha' := Lv_mono (fun z hz => hαO.trans (hz : z ∈ β) ((hO.mem hβ).mem_of_subset_of_mem hαO (fun _ h => mem_union.2 (.inl h)) h2)) a ha
    have h4 : D ∩ Lv X α ∈ Lv X (succ α) := PDef_subset_Lv hαO _ (mem_PDef.2 ⟨fun z hz => (mem_inter.1 hz).2, c, hc, s, hs', fun x hx => by
      rw [mem_inter, and_iff_left hx, h1 x (Lv_mono (hO.1 _ hα) _ hx), h3 c hc _ (snoc_mem_FinSeq hs' hx)]⟩)
    rw [show a ∩ D = a ∩ (D ∩ Lv X α) from ext fun z => by
      simp only [mem_inter]; exact and_congr_right fun hz => (and_iff_left (isTrans_Lv X α _ ha' z hz)).symm]
    exact hup (hS.succ_mem hα) (inter_mem_Lv_succ hαO.succ (Lv_mono (fun _ h => mem_succ.2 (.inl h)) _ ha') h4)
  · -- collection
    obtain ⟨β, hβ, ha'⟩ := hlev ha
    obtain ⟨γ, hγ, h1⟩ := hμ.exists_level (X := X) (SmallCard.subset (isTrans_Lv X β _ ha') (hμ.sizeLt_of_mem (hμ.Lv_mem_Vs hX hβ))) (P := fun x y => opair x y ∈ D)
    exact ⟨_, hup hγ (Lv_mem_Lv_succ (hO.mem hγ)), fun x hx => h1 x hx (h x hx)⟩

/-- If `μ` is inaccessible and `X ∈ V_μ`, then the least level of `L(X)` that is a model of ZF exists, and it is at most `L_μ(X)`. -/
theorem IsInacc.exists_isLst (hμ : IsInacc μ) (hX : X ∈ Vs μ) : ∃ γ, IsLst X γ ∧ γ ⊆ μ := SetModel.exists_isLst hμ.1.1.1 (hμ.isZFs_Lv hX)

end ZFC

/-! ### Absoluteness -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

@[simp] theorem isInductive_iff {w : W} : IsInductive (e w) ↔ IsInductive w := by
  unfold IsInductive
  rw [← e.map_empty, e.mem_iff, e.forall_mem]; simp only [← e.map_succ, e.mem_iff]

/-- `IsZFs` is absolute between transitive models. -/
@[simp] theorem isZFs_iff {M : W} : IsZFs (e M) ↔ IsZFs M := by
  have h2 : ∀ {P : U → U → Prop}, (∀ x y, x ∈ e M → y ∈ e M → P x y) ↔ ∀ x y, x ∈ M → y ∈ M → P (e x) (e y) := fun {P} =>
    ⟨fun h x y hx hy => h _ _ (e.mem_iff.2 hx) (e.mem_iff.2 hy), fun h x y hx hy => by
      obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
      obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
      exact h x y hx' hy'⟩
  unfold IsZFs
  rw [e.isTrans_iff, e.exists_mem, h2, e.forall_mem, e.forall_mem, ← e.map_PDef, e.forall_mem]
  simp only [e.isInductive_iff, ← e.map_upair, ← e.map_sUnion, e.mem_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · refine forall_congr' fun x => imp_congr_right fun _ => ?_
    rw [← e.map_sep (P := fun y => y ⊆ x) (P' := fun y => y ⊆ e x) fun w _ => e.subset_iff, e.mem_iff]
  · refine forall_congr' fun D => imp_congr_right fun _ => ?_
    rw [e.forall_mem, e.forall_mem]
    refine and_congr ?_ (forall_congr' fun a => imp_congr_right fun _ => ?_)
    · simp only [← e.map_inter, e.mem_iff]
    · rw [e.forall_mem, e.exists_mem]
      refine imp_congr (forall_congr' fun x => imp_congr_right fun _ => ?_) (exists_congr fun b => and_congr_right fun _ => ?_)
      · rw [e.exists_mem]; simp only [← e.map_opair, e.mem_iff]
      · rw [e.forall_mem]
        refine forall_congr' fun x => imp_congr_right fun _ => ?_
        rw [e.exists_mem]; simp only [← e.map_opair, e.mem_iff]

/-- The least level of `L(X)` that is a model of ZF is absolute between transitive models. -/
@[simp] theorem isLst_iff {X γ : W} : IsLst (e X) (e γ) ↔ IsLst X γ := by
  unfold IsLst
  rw [e.isOrd_iff, ← e.map_Lv, e.isZFs_iff, e.forall_mem]
  simp only [← e.map_Lv, e.isZFs_iff]

end EndEmb

/-! ### Uniform definitions -/

section Uniform

variable {n : ℕ}

@[defnu] protected theorem UT.PDef {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => PDef (f A c) := by
  unfold SetModel.PDef; prove_up

@[defnu] protected theorem UP.isZFs {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UP fun A c => IsZFs (f A c) := by
  unfold IsZFs; prove_up

@[defnu] protected theorem UP.isLst {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UP fun A c => IsLst (f A c) (g A c) := by
  unfold IsLst; prove_up

end Uniform

end SetModel
