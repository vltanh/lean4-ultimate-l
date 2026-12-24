module

public import UltimateL.Basic.Determinacy.MartinSteelInV
public import UltimateL.Basic.Determinacy.MeasureChoice
public import UltimateL.Basic.UniversallyBaire.Closure

/-!
# Universally Baire sets below two Woodin cardinals are determined

Let `δ' < δ` be Woodin cardinals and let `A` be a universally Baire set. The measures of `A` (`exists_tree_measures`) are arranged in a system that satisfies the
hypotheses of the theorem of Martin and Steel. An enumeration `D` of triples `(j, (m, n))` gives the node of a finite sequence `s` of length `k + 1` its predecessor `j`,
its measure `σ m` and its length `n`, for `D k = (j, (m, n))`:

* `NOk`: the measure `σ m` contains the section of the tree at `s ↾ n`;
* `NLk`: moreover the node `j` has this property, its length is the predecessor of `n`, and `σ m` projects to its measure.

The nodes without the first property receive a principal measure, and the predecessor of the nodes without the second property is the root.

* `exists_homSys_compl`: for every `κ' ∈ δ'`, the complement of `A` is the projection of a tree with a homogeneity system for `κ'`.
* `IsUB.isDet`: the game with a universally Baire winning set is determined.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* J. R. Steel, *The derived model theorem*, Section 4.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

section Defs

variable (κ T σ D s : V)

/-- The predecessor of the node. -/
noncomputable def ndJ : V := pfst (app D (sUnion (dom s)))

/-- The index of the measure of the node. -/
noncomputable def ndM : V := pfst (psnd (app D (sUnion (dom s))))

/-- The length of the node. -/
noncomputable def ndN : V := psnd (psnd (app D (sUnion (dom s))))

/-- The section of the tree at the node. -/
noncomputable def ndS : V := sep (Vs κ) fun t => opair (rst s (ndN D s)) t ∈ T

end Defs

@[defn] protected theorem DT.ndJ {f₁ f₂ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) : DT fun c => ndJ (f₁ c) (f₂ c) := by unfold SetModel.ndJ; prove_def

@[defn] protected theorem DT.ndM {f₁ f₂ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) : DT fun c => ndM (f₁ c) (f₂ c) := by unfold SetModel.ndM; prove_def

@[defn] protected theorem DT.ndN {f₁ f₂ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) : DT fun c => ndN (f₁ c) (f₂ c) := by unfold SetModel.ndN; prove_def

@[defn] protected theorem DT.ndS {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => ndS (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.ndS; prove_def

/-- The measure of the node contains its section. -/
def NOk (κ T σ D s : V) : Prop := dom s ≠ ∅ ∧ ndN D s ⊆ dom s ∧ ndN D s ∈ (omega : V) ∧ ndM D s ∈ (omega : V) ∧ ndS κ T D s ∈ app σ (ndM D s)

@[defn] protected theorem DP.nOk {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => NOk (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.NOk; prove_def

/-- The measure of the node projects to the measure of its predecessor. -/
def NLk (κ T σ D s : V) : Prop := NOk κ T σ D s ∧ ndJ D s ∈ dom s ∧ ndJ D s ≠ ∅ ∧ NOk κ T σ D (rst s (ndJ D s)) ∧
  ndN D s = succ (ndN D (rst s (ndJ D s))) ∧ ∀ X, X ∈ app σ (ndM D (rst s (ndJ D s))) → sep (Vs κ) (fun t => rst t (ndN D (rst s (ndJ D s))) ∈ X) ∈ app σ (ndM D s)

@[defn] protected theorem DP.nLk {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => NLk (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.NLk; prove_def

section Defs

variable (κ T σ D : V)

open Classical in
/-- The measure of the node, or the principal measure at `∅`. -/
noncomputable def ndU (s : V) : V := if NOk κ T σ D s then app σ (ndM D s) else sep (power (Vs κ)) fun X => ∅ ∈ X

open Classical in
/-- The predecessor of the node, or the root. -/
noncomputable def ndL (s : V) : V := if NLk κ T σ D s then ndJ D s else ∅

@[defn] protected theorem DT.ndU {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => ndU (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  classical
  unfold SetModel.ndU
  exact DT.ite (by prove_def) (by prove_def) (by prove_def)

@[defn] protected theorem DT.ndL {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => ndL (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  classical
  unfold SetModel.ndL
  exact DT.ite (by prove_def) (by prove_def) (by prove_def)

/-- The projections between the nodes. -/
noncomputable def ndG : V := sep (prod (FinSeq omega) (prod (Vs κ) (Vs κ))) fun p => NLk κ T σ D (pfst p) →
  pfst (psnd p) ∈ ndS κ T D (pfst p) ∧ psnd (psnd p) = rst (pfst (psnd p)) (ndN D (rst (pfst p) (ndJ D (pfst p))))

theorem mem_ndG {s f g : V} : opair s (opair f g) ∈ ndG κ T σ D ↔ (s ∈ FinSeq (omega : V) ∧ f ∈ Vs κ ∧ g ∈ Vs κ) ∧
    (NLk κ T σ D s → f ∈ ndS κ T D s ∧ g = rst f (ndN D (rst s (ndJ D s)))) := by
  rw [ndG, mem_sep, opair_mem_prod, opair_mem_prod, pfst_opair, psnd_opair, pfst_opair, psnd_opair]

end Defs

variable {κ T σ D s x A Y₀ : V}

theorem ndL_of (h : NLk κ T σ D s) : ndL κ T σ D s = ndJ D s := by classical exact ite_eq_left h

theorem ndL_of_not (h : ¬ NLk κ T σ D s) : ndL κ T σ D s = ∅ := by classical exact ite_eq_right h

theorem ndU_of (h : NOk κ T σ D s) : ndU κ T σ D s = app σ (ndM D s) := by classical exact ite_eq_left h

theorem ndU_of_not (h : ¬ NOk κ T σ D s) : ndU κ T σ D s = sep (power (Vs κ)) fun X => ∅ ∈ X := by classical exact ite_eq_right h

theorem isCM_ndU (hκ : IsLim κ) (hσ : IsFunc σ omega (cms κ (Vs κ))) (s : V) : IsCM κ (Vs κ) (ndU κ T σ D s) := by
  by_cases h : NOk κ T σ D s
  · rw [ndU_of h]; exact mem_cms.1 (hσ.app_mem h.2.2.2.1)
  · rw [ndU_of_not h]; exact isCM_pr (ord_mem_Vs hκ (empty_mem_lim hκ))

theorem succ_mem_succ_of_mem {α β : V} (hβ : IsOrd β) (h : α ∈ β) : succ α ∈ succ β := by
  refine ((hβ.mem h).succ.mem_succ_iff hβ).2 fun z hz => ?_
  rcases mem_succ.1 hz with hz | rfl
  · exact hβ.trans hz h
  · exact h

theorem ndL_mem (hs : s ∈ FinSeq (omega : V)) (hs0 : dom s ≠ ∅) : ndL κ T σ D s ∈ dom s := by
  by_cases h : NLk κ T σ D s
  · rw [ndL_of h]; exact h.2.1
  · rw [ndL_of_not h]
    obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
    rw [hs.dom_eq] at hs0 ⊢
    exact (isOrd_empty.mem_or_subset (isOrd_of_mem_omega hk)).resolve_right fun h => hs0 (eq_empty_iff.2 fun z hz => notMem_empty z (h z hz))

/-- The measure of a node projects to the measure of its predecessor. -/
theorem exists_ndG (hκ : IsLim κ) (hω : omega ∈ κ) (hσ : IsFunc σ omega (cms κ (Vs κ))) (hs : s ∈ FinSeq (omega : V)) {X : V}
    (hX : X ∈ ndU κ T σ D (rst s (ndL κ T σ D s))) : ∃ Y, Y ∈ ndU κ T σ D s ∧ ∀ f, f ∈ Y → ∃ g, g ∈ X ∧ opair s (opair f g) ∈ ndG κ T σ D := by
  have h0 : (∅ : V) ∈ Vs κ := ord_mem_Vs hκ (empty_mem_lim hκ)
  have hU := isCM_ndU (T := T) (D := D) hκ hσ s
  have hXs := (isCM_ndU (T := T) (D := D) hκ hσ _).sub X hX
  by_cases h : NLk κ T σ D s
  · rw [ndL_of h, ndU_of h.2.2.2.1] at hX
    have h1 := h.2.2.2.2.2 X hX
    rw [← ndU_of h.1] at h1
    have h2 : ndS κ T D s ∈ ndU κ T σ D s := by rw [ndU_of h.1]; exact h.1.2.2.2.2
    refine ⟨_, hU.inter_mem hκ hω h1 h2, fun f hf => ?_⟩
    obtain ⟨h3, h4⟩ := mem_inter.1 hf
    obtain ⟨hfκ, h3⟩ := (mem_sep).1 h3
    exact ⟨_, h3, (mem_ndG κ T σ D).2 ⟨⟨hs, hfκ, isTrans_mem_Vs hκ rst_subset hfκ⟩, fun _ => ⟨h4, rfl⟩⟩⟩
  · obtain ⟨g, hg⟩ := (isCM_ndU (T := T) (D := D) hκ hσ _).exists_mem h0 hX
    exact ⟨Vs κ, hU.self_mem h0, fun f hf => ⟨g, hg, (mem_ndG κ T σ D).2 ⟨⟨hs, hf, hXs g hg⟩, fun h' => (h h').elim⟩⟩⟩

/-- The data of the node of a restriction of a real. -/
theorem nd_rst (hx : IsFunc x omega omega) {i j m k : V} (hi : i ∈ (omega : V)) (h : app D i = opair j (opair m k)) :
    dom (rst x (succ i)) = succ i ∧ ndJ D (rst x (succ i)) = j ∧ ndM D (rst x (succ i)) = m ∧ ndN D (rst x (succ i)) = k := by
  have h1 : dom (rst x (succ i)) = succ i := (hx.rst (mem_omega_subset (succ_mem_omega hi))).dom_eq
  have h2 : sUnion (succ i) = i := sUnion_succ (isOrd_of_mem_omega hi).1
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [ndJ, h1, h2, h, pfst_opair]
  · rw [ndM, h1, h2, h, psnd_opair, pfst_opair]
  · rw [ndN, h1, h2, h, psnd_opair, psnd_opair]

end ZF

section ZFC

variable [IsZFC V]

section

variable {κ T σ D s x A Y₀ : V}

/-- **The nodes of a real in `A` contain a branch**, and no sequence of functions decreases along it almost everywhere. -/
theorem not_decreasing_of_mem (hκ : IsLim κ) (hω : omega ∈ κ) (hσ : IsFunc σ omega (cms κ (Vs κ)))
    (hD : ∀ v : V, v ∈ prod (omega : V) (prod omega omega) → ∀ N, N ∈ (omega : V) → ∃ k, k ∈ (omega : V) ∧ N ⊆ k ∧ app D k = v) (hx : IsFunc x omega omega) {e y : V}
    (he : IsFunc e omega omega) (hcc : CC (lam omega fun n => app σ (app e n)))
    (hZ : ∀ n, n ∈ (omega : V) → ∃ Z, Z ∈ app σ (app e n) ∧ ∀ t, t ∈ Z → opair (rst x n) t ∈ T)
    (h : ∀ i, i ∈ (omega : V) → NLk κ T σ D (rst x (succ i)) → ∃ X, X ∈ ndU κ T σ D (rst x (succ i)) ∧ ∀ f, f ∈ X →
      ∃ g, opair (rst x (succ i)) (opair f g) ∈ ndG κ T σ D ∧ app (app y (succ i)) f ∈ app (app y (ndJ D (rst x (succ i)))) g) : False := by
  have h0κ : (∅ : V) ∈ Vs κ := ord_mem_Vs hκ (empty_mem_lim hκ)
  have hcm : ∀ n, n ∈ (omega : V) → IsCM κ (Vs κ) (app σ (app e n)) := fun n hn => mem_cms.1 (hσ.app_mem (he.app_mem hn))
  have hap : ∀ n, n ∈ (omega : V) → app (lam omega fun n => app σ (app e n)) n = app σ (app e n) := fun n hn => app_lam hn
  obtain ⟨N, hN, hproj⟩ := hcc.exists_projects (Y := Vs κ) hκ hω fun n hn => by rw [hap n hn]; exact hcm n hn
  -- the branch
  obtain ⟨P, hP, -, hP'⟩ := exists_dc (S := omega) (s₀ := ∅) (R := fun n i i' => app D i' = opair (succ i) (opair (app e (succ n)) (succ n)) ∧
      i ∈ i' ∧ succ n ⊆ i') (by prove_def) empty_mem_omega fun n hn i hi => by
    have hi' := succ_mem_omega hi
    have hn' := succ_mem_omega hn
    obtain ⟨k, hk, h1, h2⟩ := hD (opair (succ i) (opair (app e (succ n)) (succ n))) (opair_mem_prod.2 ⟨hi', opair_mem_prod.2 ⟨he.app_mem hn', hn'⟩⟩)
      (succ i ∪ succ n) (isOrd_omega.union_mem hi' hn')
    exact ⟨k, hk, h2, h1 i (mem_union.2 (.inl (mem_succ.2 (.inr rfl)))), fun z hz => h1 z (mem_union.2 (.inr hz))⟩
  -- the nodes of the branch
  have hsec : ∀ n, n ∈ (omega : V) → sep (Vs κ) (fun t => opair (rst x n) t ∈ T) ∈ app σ (app e n) := fun n hn => by
    obtain ⟨Z, h1, h2⟩ := hZ n hn
    exact (hcm n hn).up _ _ h1 (fun t ht => (mem_sep).2 ⟨(hcm n hn).sub Z h1 t ht, h2 t ht⟩) fun t ht => ((mem_sep).1 ht).1
  have hnd : ∀ n, n ∈ (omega : V) → dom (rst x (succ (app P (succ n)))) = succ (app P (succ n)) ∧ ndJ D (rst x (succ (app P (succ n)))) = succ (app P n) ∧
      ndM D (rst x (succ (app P (succ n)))) = app e (succ n) ∧ ndN D (rst x (succ (app P (succ n)))) = succ n := fun n hn =>
    nd_rst hx (hP.app_mem (succ_mem_omega hn)) (hP' n hn).1
  have hok : ∀ n, n ∈ (omega : V) → NOk κ T σ D (rst x (succ (app P (succ n)))) := fun n hn => by
    obtain ⟨h1, -, h2, h3⟩ := hnd n hn
    have h4 : succ n ⊆ succ (app P (succ n)) := fun z hz => mem_succ.2 (.inl ((hP' n hn).2.2 z hz))
    refine ⟨by rw [h1]; exact succ_ne_empty _, by rw [h1, h3]; exact h4, by rw [h3]; exact succ_mem_omega hn, by rw [h2]; exact he.app_mem (succ_mem_omega hn), ?_⟩
    rw [ndS, h2, h3, rst_rst h4]
    exact hsec _ (succ_mem_omega hn)
  have hpre : ∀ n, n ∈ (omega : V) → rst (rst x (succ (app P (succ (succ n))))) (succ (app P (succ n))) = rst x (succ (app P (succ n))) := fun n hn => by
    refine rst_rst ?_
    have h1 := (hP' _ (succ_mem_omega hn)).2.1
    have h2 := hP.app_mem (succ_mem_omega (succ_mem_omega hn))
    intro z hz
    refine mem_succ.2 (.inl ?_)
    rcases mem_succ.1 hz with hz | rfl
    · exact (isOrd_of_mem_omega h2).trans hz h1
    · exact h1
  have hlk : ∀ n, n ∈ (omega : V) → N ⊆ succ n → NLk κ T σ D (rst x (succ (app P (succ (succ n))))) := fun n hn hNn => by
    have hn' := succ_mem_omega hn
    obtain ⟨h1, h2, h3, h4⟩ := hnd _ hn'
    obtain ⟨-, -, h6, h7⟩ := hnd n hn
    have h8 := hproj _ hn' hNn
    rw [hap _ hn', hap _ (succ_mem_omega hn')] at h8
    refine ⟨hok _ hn', by rw [h1, h2]; exact succ_mem_succ_of_mem (isOrd_of_mem_omega (hP.app_mem (succ_mem_omega hn'))) (hP' _ hn').2.1, by rw [h2]; exact succ_ne_empty _, ?_, ?_, ?_⟩
    · rw [h2, hpre n hn]; exact hok n hn
    · rw [h2, hpre n hn, h4, h7]
    · rw [h2, hpre n hn, h3, h6, h7]; exact h8
  -- sets on which the functions decrease
  obtain ⟨B, -, hB⟩ := exists_fn (R := fun m X => X ∈ app σ (app e m) ∧ ∀ n, n ∈ (omega : V) → m = succ (succ n) → N ⊆ succ n → ∀ f, f ∈ X →
      ∃ g, opair (rst x (succ (app P (succ (succ n))))) (opair f g) ∈ ndG κ T σ D ∧
        app (app y (succ (app P (succ (succ n))))) f ∈ app (app y (succ (app P (succ n)))) g) (omega : V) fun m hm => by
    by_cases h1 : ∃ n, n ∈ (omega : V) ∧ m = succ (succ n) ∧ N ⊆ succ n
    · obtain ⟨n, hn, rfl, h1⟩ := h1
      have hn' := succ_mem_omega hn
      obtain ⟨X, hX, h2⟩ := h _ (hP.app_mem (succ_mem_omega hn')) (hlk n hn h1)
      rw [ndU_of (hok _ hn'), (hnd _ hn').2.2.1] at hX
      refine ⟨X, hX, fun n' _ e _ f hf => ?_⟩
      obtain rfl := succ_inj (succ_inj e)
      have h3 := h2 f hf
      rwa [(hnd _ hn').2.1] at h3
    · exact ⟨Vs κ, (hcm m hm).self_mem h0κ, fun n hn e h2 => (h1 ⟨n, hn, e, h2⟩).elim⟩
  obtain ⟨t, -, m, hm, h1⟩ := hcc B fun n hn => by rw [hap n hn]; exact (hB n hn).1
  refine not_descending_from (F := fun n => app (app y (succ (app P (succ n)))) (rst t (succ n))) (by prove_def) (isOrd_omega.union_mem hN hm) fun n hn hmn => ?_
  have hn' := succ_mem_omega hn
  have hNn : N ⊆ succ n := fun z hz => mem_succ.2 (.inl (hmn z (mem_union.2 (.inl hz))))
  have hmn' : m ⊆ succ (succ n) := fun z hz => mem_succ.2 (.inl (mem_succ.2 (.inl (hmn z (mem_union.2 (.inr hz))))))
  obtain ⟨g, h2, h3⟩ := (hB _ (succ_mem_omega hn')).2 n hn rfl hNn _ (h1 _ (succ_mem_omega hn') hmn')
  have h4 := (((mem_ndG κ T σ D).1 h2).2 (hlk n hn hNn)).2
  rw [(hnd _ hn').2.1, hpre n hn, (hnd n hn).2.2.2, rst_rst fun z hz => mem_succ.2 (.inl hz)] at h4
  rwa [h4] at h3

/-- **The complement of a set with such measures is homogeneously Suslin.** -/
theorem exists_homSys_of_measures {δ' κ' : V} (hδ' : HasStrongEmb δ') (hδκ : δ' ∈ κ) (hκ : IsLim κ) (hω : omega ∈ κ) (hκ' : IsOrd κ') (hωκ' : omega ∈ κ') (hκδ : κ' ∈ δ')
    (hT : IsTreeOn T Y₀) (hTA : proj T Y₀ ⊆ A) (hσ : IsFunc σ omega (cms κ (Vs κ)))
    (hA : ∀ x, x ∈ A → ∃ e, IsFunc e omega omega ∧ CC (lam omega fun n => app σ (app e n)) ∧
      ∀ n, n ∈ (omega : V) → ∃ Z, Z ∈ app σ (app e n) ∧ ∀ t, t ∈ Z → opair (rst x n) t ∈ T) :
    ∃ Y T' μ, IsHomSys κ' (FinSeq Y) omega Y T' μ ∧ projM T' omega Y = Rl V \ A := by
  have h0κ : (∅ : V) ∈ Vs κ := ord_mem_Vs hκ (empty_mem_lim hκ)
  obtain ⟨D, -, hD⟩ := exists_enum_inf ((prod_leC (.refl (omega : V)) omega_prod_leC).trans omega_prod_leC)
  obtain ⟨ν, hν⟩ : ∃ ν : V, ∀ s, s ∈ FinSeq (omega : V) → app ν s = ndU κ T σ D s := ⟨lam (FinSeq omega) (ndU κ T σ D), fun s hs => app_lam hs⟩
  obtain ⟨l, hl⟩ : ∃ l : V, ∀ s, s ∈ FinSeq (omega : V) → app l s = ndL κ T σ D s := ⟨lam (FinSeq omega) (ndL κ T σ D), fun s hs => app_lam hs⟩
  have hfs : ∀ {x k : V}, IsFunc x omega omega → k ∈ (omega : V) → rst x k ∈ FinSeq (omega : V) := fun hx hk => mem_FinSeq_of_isFunc hk (hx.rst (mem_omega_subset hk))
  have hprj : ∀ s, s ∈ FinSeq (omega : V) → dom s ≠ ∅ → PrjM (app ν s) (app ν (rst s (app l s))) (ndG κ T σ D) s := fun s hs hs0 X hX => by
    rw [hl s hs, hν _ (rst_mem_FinSeq hs (mem_succ.2 (.inl (ndL_mem hs hs0)))).1] at hX
    rw [hν s hs]
    obtain ⟨Y, hY, h1⟩ := exists_ndG hκ hω hσ hs hX
    exact ⟨Y, hY, fun f hf => (h1 f hf).imp fun g hg => ⟨hg.1, gmW_iff.2 hg.2⟩⟩
  -- the reals outside `A` have rank functions
  have hrk : ∀ x, IsFunc x omega omega → x ∉ A → ∃ ρ, RkO (ndG κ T σ D) (Vs κ) l x ρ := fun x hx hxA => by
    have hBn : ∀ n, n ∈ (omega : V) → app (lam omega fun n => sep (Vs κ) fun t => opair (rst x n) t ∈ T) n = sep (Vs κ) fun t => opair (rst x n) t ∈ T :=
      fun n hn => app_lam hn
    obtain ⟨r, -, -, hr⟩ := exists_ranks (Y := Vs κ) (B := lam omega fun n => sep (Vs κ) fun t => opair (rst x n) t ∈ T) fun h =>
      hxA (hTA _ (mem_proj_of_thr hT hx (fun n hn t ht => by rw [hBn n hn] at ht; exact ((mem_sep).1 ht).2) h))
    obtain ⟨ρ, hρ⟩ : ∃ ρ : V, ∀ p, p ∈ (omega : V) → ∀ f, f ∈ Vs κ → app (app ρ p) f = rk (app (app r (ndN D (rst x p))) f) :=
      ⟨lam omega fun p => lam (Vs κ) fun f => rk (app (app r (ndN D (rst x p))) f), fun p hp f hf => by rw [app_lam hp, app_lam hf]⟩
    refine ⟨ρ, fun k hk f hf => by rw [hρ k hk f hf]; exact isOrd_rk _, fun k hk f g hfg hlk => ?_⟩
    have hk' := succ_mem_omega hk
    have hs := hfs hx hk'
    rw [hl _ hs] at hlk ⊢
    have h1 : NLk κ T σ D (rst x (succ k)) := by_contra fun h1 => hlk (ndL_of_not h1)
    obtain ⟨⟨-, hfκ, hgκ⟩, h2⟩ := (mem_ndG κ T σ D).1 hfg
    obtain ⟨hf, hg⟩ := h2 h1
    have hd : dom (rst x (succ k)) = succ k := (hx.rst (mem_omega_subset hk')).dom_eq
    have hj := h1.2.1
    rw [hd] at hj
    have hjω := mem_omega_subset hk' _ hj
    have hjk : rst (rst x (succ k)) (ndJ D (rst x (succ k))) = rst x (ndJ D (rst x (succ k))) := rst_rst ((isOrd_of_mem_omega hk').1 _ hj)
    have hn := h1.2.2.2.2.1
    have hnω := h1.2.2.2.1.2.2.1
    rw [hjk] at hn hg hnω
    have hN := h1.1.2.1
    rw [hd] at hN
    have hf' := ((mem_sep).1 hf).2
    rw [rst_rst hN] at hf'
    rw [ndL_of h1, hρ _ hk' f hfκ, hρ _ hjω g hgκ]
    generalize ndN D (rst x (ndJ D (rst x (succ k)))) = q at hn hg hnω ⊢
    rw [hn] at hf' ⊢
    have hq' := succ_mem_omega hnω
    obtain ⟨q', -, h3, h4⟩ := hT.exists_of_mem hf'
    have h5 : q' = succ q := h3.dom_eq.symm.trans (hx.rst (mem_omega_subset hq')).dom_eq
    rw [h5] at h4
    have hqs : q ⊆ succ q := fun z hz => mem_succ.2 (.inl hz)
    have h6 := hT.2 _ _ q hf' hnω
    rw [rst_rst hqs, ← hg] at h6
    exact rk_mem (hr q hnω g f (by rw [hBn q hnω]; exact (mem_sep).2 ⟨hgκ, h6⟩) (by rw [hBn _ hq']; exact (mem_sep).2 ⟨hfκ, hf'⟩) hgκ hfκ
      (hg ▸ (h4.rst hqs).isFn) h4.isFn (hg ▸ rst_subset))
  -- the reals in `A` have no decreasing functions
  have hno : ∀ x, IsFunc x omega omega → x ∈ A → ∀ y, (∀ i, i ∈ (omega : V) → NLk κ T σ D (rst x (succ i)) → ∃ X, X ∈ ndU κ T σ D (rst x (succ i)) ∧ ∀ f, f ∈ X →
      ∃ g, opair (rst x (succ i)) (opair f g) ∈ ndG κ T σ D ∧ app (app y (succ i)) f ∈ app (app y (ndJ D (rst x (succ i)))) g) → False := fun x hx hxA y h => by
    obtain ⟨e, he, hcc, hZ⟩ := hA x hxA
    exact not_decreasing_of_mem hκ hω hσ hD hx he hcc hZ h
  obtain ⟨Y, T', μ, hμ, h1⟩ := exists_homSys (S := omega) (Γ := ndG κ T σ D) (Z := Vs κ) (ν := ν) (l := l) hδ' hκ' hωκ' hκδ
    (ord_mem_Vs hδ'.1.1.1 hδ'.1.2.1)
    (fun s hs hs0 => by rw [hl s hs]; exact ndL_mem hs hs0)
    (fun s hs _ X hX F hF => by
      rw [hν s hs] at hX ⊢
      exact (isCM_ndU hκ hσ s).exists_const (Vs_mem_Vs hκ hδκ) hX hF)
    hprj (fun s f g h => ((mem_ndG κ T σ D).1 h).1.2)
    (fun s hs X hX => by
      rw [hν s hs] at hX
      exact ⟨(isCM_ndU hκ hσ s).exists_mem h0κ hX, (isCM_ndU hκ hσ s).sub X hX⟩)
    ⟨∅, h0κ, by
      rw [hν _ (empty_mem_FinSeq _), ndU_of_not fun h => h.1 dom_empty]
      exact (mem_sep).2 ⟨mem_power.2 fun z hz => by rcases mem_upair.1 hz with rfl | rfl <;> exact h0κ, by simp⟩⟩
    fun x hx y c hy hstp => hrk x hx fun hxA => hno x hx hxA y fun i hi h => by
      obtain ⟨X, hX, h2⟩ := hstp _ (succ_mem_omega hi) (succ_ne_empty i)
      have hs := hfs hx (succ_mem_omega hi)
      rw [hν _ hs] at hX
      rw [hl _ hs, ndL_of h] at h2
      exact ⟨X, hX, h2⟩
  refine ⟨Y, T', μ, hμ, SetModel.ext fun x => ?_⟩
  rw [h1, mem_sdiff, mem_Rl]
  refine and_congr_right fun hx => ⟨fun ⟨ρ, hρ⟩ hxA => hno x hx hxA ρ fun i hi h => ?_, hrk x hx⟩
  have hs := hfs hx (succ_mem_omega hi)
  have hU := isCM_ndU (T := T) (D := D) hκ hσ (rst (rst x (succ i)) (ndL κ T σ D (rst x (succ i))))
  obtain ⟨X, hX, h2⟩ := exists_ndG hκ hω hσ hs (hU.self_mem h0κ)
  refine ⟨X, hX, fun f hf => ?_⟩
  obtain ⟨g, -, hg⟩ := h2 f hf
  have h3 := hρ.2 i hi f g hg (by rw [hl _ hs, ndL_of h]; exact h.2.2.1)
  rw [hl _ hs, ndL_of h] at h3
  exact ⟨g, hg, h3⟩

/-- **The complement of a universally Baire set is homogeneously Suslin** below two Woodin cardinals. -/
theorem IsUB.exists_homSys_compl {δ δ' κ' : V} (hA : IsUB A) (hδ : HasStrongEmb δ) (hδ' : HasStrongEmb δ') (h : δ' ∈ δ) (hκ' : IsOrd κ') (hωκ' : omega ∈ κ')
    (hκδ : κ' ∈ δ') : ∃ Y T μ, IsHomSys κ' (FinSeq Y) omega Y T μ ∧ projM T omega Y = Rl V \ A := by
  obtain ⟨κ, T, hδκ, -, hκ, hω, hT, hTA, h1⟩ := exists_tree_measures hδ hA h
  rcases h1 with h1 | ⟨σ, hσ, h1⟩
  · refine exists_homSys_of_measures (σ := lam omega fun _ => sep (power (Vs κ)) fun X => ∅ ∈ X) hδ' hδκ hκ hω hκ' hωκ' hκδ hT hTA
      ((isFn_lam _).isFunc fun n hn => ?_) fun x hx => (h1 x hx).elim
    rw [app_lam hn]
    exact mem_cms.2 (isCM_pr (ord_mem_Vs hκ (empty_mem_lim hκ)))
  · exact exists_homSys_of_measures hδ' hδκ hκ hω hκ' hωκ' hκδ hT hTA hσ h1

/-- **Universally Baire sets are homogeneously Suslin** below two Woodin cardinals. -/
theorem IsUB.exists_homSys {δ δ' κ' : V} (hA : IsUB A) (hδ : HasStrongEmb δ) (hδ' : HasStrongEmb δ') (h : δ' ∈ δ) (hκ' : IsOrd κ') (hωκ' : omega ∈ κ')
    (hκδ : κ' ∈ δ') : ∃ Y T μ, IsHomSys κ' (FinSeq Y) omega Y T μ ∧ projM T omega Y = A := by
  have := hA.compl.exists_homSys_compl hδ hδ' h hκ' hωκ' hκδ
  rwa [sdiff_sdiff_Rl hA.1] at this

/-- **The game with a universally Baire winning set is determined.** -/
theorem IsUB.isDet {δ δ' : V} (hA : IsUB A) (hδ : HasStrongEmb δ) (hδ' : HasStrongEmb δ') (h : δ' ∈ δ) (E : V) : IsDet omega E A := by
  obtain ⟨κ', hκ', hω, hr⟩ := hδ'.exists_isReg hδ'.1.2.1
  obtain ⟨Y, T, μ, h1, h2⟩ := hA.exists_homSys hδ hδ' h hr.1.1 hω hκ'
  exact h2 ▸ h1.isDet hr.1 hω (ord_mem_Vs hr.1 hω) ⟨∅, empty_mem_omega⟩

end

end ZFC

end SetModel
