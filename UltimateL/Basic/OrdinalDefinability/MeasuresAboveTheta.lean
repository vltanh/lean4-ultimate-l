module

public import UltimateL.Basic.Determinacy.Lipschitz
public import UltimateL.Basic.OrdinalDefinability.HODL
public import UltimateL.Basic.OrdinalDefinability.NoMeasure
public import UltimateL.Basic.SetTheory.ModerateMeasures
public import UltimateL.Basic.SetTheory.OrderType

/-!
# No measures of `HOD` above `Θ`

Let `A` be a set of reals, and let all sets of reals of `L(A, ℝ)` be universally Baire. In `L(A, ℝ)`, `Θ` is the least ordinal that is not empty and not an image of the reals. An ordinal with a
moderately complete measure in the model `HOD` of `L(A, ℝ)` is at most `Θ` (`InL.isModMeas_subset_theta`, `IsHODL.isModMeas_subset_theta`).

The proof works in a model of ZF in which every set is definable from a real, the set `A` and ordinals, and in which every nonempty set of closed families of sets of reals has a least element
(`IsModMeas.subset_theta`).

* `IsClFam.isOD`: closed families are ordinal definable, because the least closed family that is not would be definable.
* `IsODMeas κ D`: `D` is a filter base on `κ` with cofinal members, and it measures the ordinal definable functions from `κ` to smaller ordinals. A moderately complete measure of `HOD` has this
  property (`IsModMeas.isODMeas`).
* `IsODMeas.exists_bound_of_isODR`: if `Θ ∈ κ`, then every function from an ordinal `η ⊆ Θ` to `κ` is bounded. Its values are covered by an ordinal definable function whose values are images of the
  reals.
* `IsODMeas.exists_const`: if `Θ ∈ κ`, then every function from `κ` to the sets of reals is constant on a member of `D`. There is an ordinal definable function that determines the given one, and its
  range is bounded, because closed families are well-ordered by inclusion in order type at most `Θ`.

So `D` would be a measure for the functions into the sets of reals, which does not exist (`not_isRMeas`).

## References

* D. S. Scott, *Measurable cardinals and constructible sets*, Bull. Acad. Polon. Sci. 9 (1961), 521-524.
* W. W. Wadge, *Reducibility and determinateness on the Baire space*, 1983.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Closed families are ordinal definable -/

/-- **Closed families are ordinal definable**, if every nonempty set of closed families has a least element. -/
theorem IsClFam.isOD (hF : ∀ S : V, (∀ P, P ∈ S → IsClFam P) → (∃ P, P ∈ S) → ∃ P, P ∈ S ∧ ∀ P', P' ∈ S → P ⊆ P') {P : V} (hP : IsClFam P) : IsOD ∅ P := by
  by_contra hcon
  have hm : ∀ P, P ∈ sep (power (power (Rl V))) (fun P => IsClFam P ∧ ¬ IsOD ∅ P) ↔ IsClFam P ∧ ¬ IsOD ∅ P := fun P => by
    rw [mem_sep, and_iff_right_iff_imp]
    exact fun h => mem_power.2 fun B hB => mem_power.2 (h.1.sub B hB)
  obtain ⟨P₀, h0, h1⟩ := hF _ (fun P hP => ((hm P).1 hP).1) ⟨P, (hm P).2 ⟨hP, hcon⟩⟩
  refine ((hm P₀).1 h0).2 (IsOD.of_UP (Φ := fun _ _ y => (IsClFam y ∧ ¬ IsOD ∅ y) ∧ ∀ y', IsClFam y' ∧ ¬ IsOD ∅ y' → y ⊆ y') (by prove_up) (c := ![]) (fun i => i.elim0) fun y => ?_)
  constructor
  · rintro ⟨h2, h3⟩
    exact Subset.antisymm (h3 P₀ ((hm P₀).1 h0)) (h1 y ((hm y).2 h2))
  · rintro rfl
    exact ⟨(hm _).1 h0, fun y' hy' => h1 y' ((hm y').2 hy')⟩

/-! ### Measures for ordinal definable functions -/

/-- `D` is a filter base on the nonempty ordinal `κ` with cofinal members, and each ordinal definable function from `κ` to an element of `κ` is constant on a member of `D`. -/
structure IsODMeas (κ D : V) : Prop where
  ord : IsOrd κ
  nonempty : ∃ ζ, ζ ∈ κ
  sub : ∀ Z, Z ∈ D → Z ⊆ κ
  inter : ∀ Z, Z ∈ D → ∀ Y, Y ∈ D → ∃ T, T ∈ D ∧ T ⊆ Z ∧ T ⊆ Y
  cofinal : ∀ Z, Z ∈ D → ∀ ζ, ζ ∈ κ → ∃ ξ, ξ ∈ Z ∧ ζ ∈ ξ
  const : ∀ η, η ∈ κ → ∀ f, IsFunc f κ η → IsOD ∅ f → ∃ Z, Z ∈ D ∧ ∃ i, i ∈ η ∧ ∀ ξ, ξ ∈ Z → app f ξ = i

/-- A moderately complete measure of `HOD` is a measure for the ordinal definable functions. -/
theorem IsModMeas.isODMeas {κ D : HM (∅ : V)} (h : IsModMeas κ D) (hκ : IsOrd κ) : IsODMeas (κ : V) (D : V) := by
  let e := HM.emb (∅ : V)
  have hκ' : IsOrd (e κ) := e.isOrd_iff.2 hκ
  refine ⟨hκ', ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ζ, hζ⟩ := h.nonempty
    exact ⟨e ζ, e.mem_iff.2 hζ⟩
  · exact e.forall_mem.2 fun Z hZ => e.subset_iff.2 (h.sub Z hZ)
  · refine e.forall_mem.2 fun Z hZ => e.forall_mem.2 fun Y hY => ?_
    obtain ⟨T, hT, h1, h2⟩ := h.inter Z hZ Y hY
    exact ⟨e T, e.mem_iff.2 hT, e.subset_iff.2 h1, e.subset_iff.2 h2⟩
  · refine e.forall_mem.2 fun Z hZ => e.forall_mem.2 fun ζ hζ => ?_
    obtain ⟨ξ, hξ, h1⟩ := h.cofinal Z hZ ζ hζ
    exact ⟨e ξ, e.mem_iff.2 hξ, e.mem_iff.2 h1⟩
  · refine e.forall_mem.2 fun η hη f hf hfo => ?_
    have hfH : HD ∅ f := HD.of_subset_prod hκ' (hκ'.mem (e.mem_iff.2 hη)) hf.1 hfo
    obtain ⟨Z, hZ, i, hi, h1⟩ := h.const η hη ⟨f, hfH⟩ (e.isFunc_iff.1 hf)
    refine ⟨e Z, e.mem_iff.2 hZ, e i, e.mem_iff.2 hi, e.forall_mem.2 fun ξ hξ => ?_⟩
    have h2 := congrArg e (h1 ξ hξ)
    rwa [e.map_app] at h2

namespace IsODMeas

variable {κ D η f S θ A : V} (h : IsODMeas κ D)

include h

theorem empty_mem : (∅ : V) ∈ κ := by
  obtain ⟨ζ, hζ⟩ := h.nonempty
  exact (h.ord.mem_or_subset isOrd_empty).elim (fun h1 => (notMem_empty _ h1).elim) fun h1 => isOrd_empty.mem_of_subset h.ord h1 fun h2 => notMem_empty ζ (h2 ▸ hζ)

/-- An ordinal definable function from an element of `κ` to `κ` is bounded. -/
theorem exists_bound (hη : η ∈ κ) (hf : IsFunc f η κ) (hfo : IsOD ∅ f) : ∃ ζ, ζ ∈ κ ∧ ∀ i, i ∈ η → app f i ∈ ζ := by
  by_contra hcon
  push Not at hcon
  have hηO := h.ord.mem hη
  have h1 : ∀ ξ, ξ ∈ κ → (lst fun i => i ∈ η ∧ ξ ⊆ app f i) ∈ η ∧ ξ ⊆ app f (lst fun i => i ∈ η ∧ ξ ⊆ app f i) := fun ξ hξ => by
    obtain ⟨i, hi, h1⟩ := hcon ξ hξ
    exact (lst_spec (P := fun i => i ∈ η ∧ ξ ⊆ app f i) (hηO.mem hi) ⟨hi, ((h.ord.mem (hf.app_mem hi)).mem_or_subset (h.ord.mem hξ)).resolve_left h1⟩).2.1
  obtain ⟨Z, hZ, i, hi, h2⟩ := h.const η hη (lam κ fun ξ => lst fun i => i ∈ η ∧ ξ ⊆ app f i) ((isFn_lam _).isFunc fun ξ hξ => by rw [app_lam hξ]; exact (h1 ξ hξ).1)
    (IsOD.of_UT (f := fun _ c => lam (c 0) fun ξ => lst fun i => i ∈ c 1 ∧ ξ ⊆ app (c 2) i) (by prove_up) (c := ![κ, η, f]) fun i => by
      fin_cases i <;> [exact .ord h.ord; exact .ord hηO; exact hfo])
  obtain ⟨ξ, hξ, h3⟩ := h.cofinal Z hZ _ (hf.app_mem hi)
  have h4 := h2 ξ hξ
  rw [app_lam (h.sub Z hZ ξ hξ)] at h4
  exact mem_irrefl _ ((h1 ξ (h.sub Z hZ ξ hξ)).2 _ (by rw [h4]; exact h3))

/-- An ordinal definable subset of `κ` that is an image of the reals is bounded, if `Θ ∈ κ`. -/
theorem exists_bound_of_isOD (hθ : IsTheta θ) (hθκ : θ ∈ κ) (hS : S ⊆ κ) (hSo : IsOD ∅ S) (hSR : IsImR S) : ∃ ζ, ζ ∈ κ ∧ ∀ s, s ∈ S → s ∈ ζ := by
  by_contra hcon
  push Not at hcon
  have hSO : ∀ s, s ∈ S → IsOrd s := fun s hs => h.ord.mem (hS s hs)
  have h0 : ∀ ξ, ξ ∈ κ → ∃ s, s ∈ S ∧ ξ ⊆ s := fun ξ hξ =>
    let ⟨s, hs, h1⟩ := hcon ξ hξ; ⟨s, hs, ((hSO s hs).mem_or_subset (h.ord.mem hξ)).resolve_left h1⟩
  have hoO : IsOrd (col S S) := isOrd_otp hSO
  have ho : col S S ∈ κ := h.ord.trans (hθ.mem_of_isImR hoO (hSR.image (F := col S) (fun s hs => col_mem_col hs hs) fun t ht => by
    obtain ⟨s, hs, -, rfl⟩ := mem_col.1 ht
    exact ⟨s, hs, rfl⟩)) hθκ
  have hmono : ∀ {a b}, a ⊆ b → col S a ⊆ col S b := fun hab z hz => by
    obtain ⟨y, hy, hyS, rfl⟩ := mem_col.1 hz
    exact col_mem_col (hab y hy) hyS
  have hcol : UT fun A (c : Fin 2 → A) => lam (c 0) fun ξ => col (c 1) ξ := by unfold SetModel.col; prove_up
  obtain ⟨Z, hZ, i, -, h2⟩ := h.const _ ho (lam κ fun ξ => col S ξ) ((isFn_lam _).isFunc fun ξ hξ => by
      rw [app_lam hξ]
      obtain ⟨s, hs, h1⟩ := h0 ξ hξ
      exact (h.ord.mem hξ).col.1.mem_of_subset_of_mem hoO (hmono h1) (col_mem_col hs hs))
    (IsOD.of_UT hcol (c := ![κ, S]) fun i => by fin_cases i <;> [exact .ord h.ord; exact hSo])
  have h3 : ∀ ξ, ξ ∈ Z → col S ξ = i := fun ξ hξ => by rw [← h2 ξ hξ, app_lam (h.sub Z hZ ξ hξ)]
  obtain ⟨ξ, hξ, -⟩ := h.cofinal Z hZ _ hθκ
  obtain ⟨s, hs, h4⟩ := h0 ξ (h.sub Z hZ ξ hξ)
  obtain ⟨ξ', hξ', h5⟩ := h.cofinal Z hZ s (hS s hs)
  have h6 := col_mem_col h5 hs
  rw [h3 ξ' hξ', ← h3 ξ hξ] at h6
  exact mem_irrefl _ (hmono h4 _ h6)

/-- The supremum of a bounded subset of `κ` is an element of `κ`. -/
theorem sUnion_mem (hS : S ⊆ κ) (hb : ∃ ζ, ζ ∈ κ ∧ ∀ s, s ∈ S → s ∈ ζ) : sUnion S ∈ κ := by
  obtain ⟨ζ, hζ, h1⟩ := hb
  refine (isOrd_sUnion fun s hs => h.ord.mem (hS s hs)).mem_of_subset_of_mem h.ord (fun z hz => ?_) hζ
  obtain ⟨s, hs, hz⟩ := mem_sUnion.1 hz
  exact (h.ord.mem hζ).trans hz (h1 s hs)

/-- **Covering.** If `Θ ∈ κ`, then every function from an ordinal `η ⊆ Θ` to `κ` that is definable from a real, the set `A` and ordinals is bounded. -/
theorem exists_bound_of_isODR (hθ : IsTheta θ) (hθκ : θ ∈ κ) (hA : A ⊆ Rl V) (hAo : IsOD ∅ (Fam A)) (hη : IsOrd η) (hηθ : η ⊆ θ) {g : V} (hg : IsFunc g η κ) (hgo : IsODR A g) :
    ∃ ζ, ζ ∈ κ ∧ ∀ b, b ∈ η → app g b ∈ ζ := by
  obtain ⟨r, α, β, m, hr, hα, hβ, hm, hge⟩ := hgo.exists_odc
  have hηκ : η ∈ κ := hη.mem_of_subset_of_mem h.ord hηθ hθκ
  let G : V → V := fun b => sep κ fun x => ∃ B r', B ∈ Fam A ∧ r' ∈ Rl V ∧ x = app (odc (opair B r') α β m) b
  have hGm : ∀ b x, x ∈ G b ↔ x ∈ κ ∧ ∃ B r', B ∈ Fam A ∧ r' ∈ Rl V ∧ x = app (odc (opair B r') α β m) b := fun b x => mem_sep
  have hgG : ∀ b, b ∈ η → app g b ∈ G b := fun b hb => (hGm b _).2 ⟨hg.app_mem hb, A, r, mem_Fam_self hA, hr, by rw [← hge]⟩
  have hGκ : ∀ b, G b ⊆ κ := fun b x hx => ((hGm b x).1 hx).1
  have hGU : UT fun A (c : Fin 6 → A) => sep (c 0) fun x => ∃ B r', B ∈ c 1 ∧ r' ∈ Rl A ∧ x = app (odc (opair B r') (c 2) (c 3) (c 4)) (c 5) := by prove_up
  have hGb : ∀ b, b ∈ η → sUnion (G b) ∈ κ := fun b hb => by
    refine h.sUnion_mem (hGκ b) (h.exists_bound_of_isOD hθ hθκ (hGκ b) (IsOD.of_UT hGU (c := ![κ, Fam A, α, β, m, b]) fun i => ?_) ?_)
    · fin_cases i <;> [exact .ord h.ord; exact hAo; exact .ord hα; exact .ord hβ; exact .ord (isOrd_of_mem_omega hm); exact .ord (hη.mem hb)]
    · refine ((isImR_Fam A).prod isImR_Rl).of_cover ⟨_, hgG b hb⟩ (F := fun p => app (odc (opair (pfst p) (psnd p)) α β m) b) fun x hx => ?_
      obtain ⟨-, B, r', hB, hr', rfl⟩ := (hGm b x).1 hx
      exact ⟨opair B r', opair_mem_prod.2 ⟨hB, hr'⟩, by rw [pfst_opair, psnd_opair]⟩
  have hGd : DT fun c : Fin 1 → V => sUnion (G (c 0)) := by prove_def
  obtain ⟨ζ, hζ, h1⟩ := h.exists_bound hηκ (f := lam η fun b => sUnion (G b)) ((isFn_lam _ hGd).isFunc fun b hb => by rw [app_lam hb hGd]; exact hGb b hb)
    (IsOD.of_UT (f := fun A (c : Fin 6 → A) => lam (c 5) fun b => sUnion (sep (c 0) fun x => ∃ B r', B ∈ c 1 ∧ r' ∈ Rl A ∧ x = app (odc (opair B r') (c 2) (c 3) (c 4)) b)) (by prove_up)
      (c := ![κ, Fam A, α, β, m, η]) fun i => by
        fin_cases i <;> [exact .ord h.ord; exact hAo; exact .ord hα; exact .ord hβ; exact .ord (isOrd_of_mem_omega hm); exact .ord hη])
  refine ⟨ζ, hζ, fun b hb => ?_⟩
  have h2 := h1 b hb
  rw [app_lam hb hGd] at h2
  exact (h.ord.mem (hg.app_mem hb)).mem_of_subset_of_mem (h.ord.mem hζ) (fun z hz => mem_sUnion.2 ⟨_, hgG b hb, hz⟩) h2

/-- If `Θ ∈ κ`, then every subset of `κ` that is an image of the reals is bounded. -/
theorem exists_bound_of_isImR (hθ : IsTheta θ) (hθκ : θ ∈ κ) (hA : A ⊆ Rl V) (hAo : IsOD ∅ (Fam A)) (hall : ∀ x : V, IsODR A x) (hS : S ⊆ κ) (hSR : IsImR S) :
    ∃ ζ, ζ ∈ κ ∧ ∀ s, s ∈ S → s ∈ ζ := by
  have hSO : ∀ s, s ∈ S → IsOrd s := fun s hs => h.ord.mem (hS s hs)
  have hoO : IsOrd (col S S) := isOrd_otp hSO
  have ho : col S S ∈ θ := hθ.mem_of_isImR hoO (hSR.image (F := col S) (fun s hs => col_mem_col hs hs) fun t ht => by
    obtain ⟨s, hs, -, rfl⟩ := mem_col.1 ht
    exact ⟨s, hs, rfl⟩)
  have h1 : ∀ s, s ∈ S → (lst fun x => x ∈ S ∧ col S x = col S s) = s := fun s hs => by
    obtain ⟨-, ⟨h2, h3⟩, -⟩ := lst_spec (P := fun x => x ∈ S ∧ col S x = col S s) (hSO s hs) ⟨hs, rfl⟩
    rcases (hSO _ h2).trichotomy (hSO s hs) with h4 | h4 | h4
    · exact (mem_irrefl _ (h3 ▸ col_mem_col h4 h2)).elim
    · exact h4
    · exact (mem_irrefl _ (h3 ▸ col_mem_col h4 hs)).elim
  have hd : DT fun c : Fin 1 → V => lst fun x => x ∈ S ∧ col S x = c 0 := by prove_def
  obtain ⟨ζ, hζ, h2⟩ := h.exists_bound_of_isODR hθ hθκ hA hAo hoO (hθ.isOrd.1 _ ho) (g := lam (col S S) fun i => lst fun x => x ∈ S ∧ col S x = i)
    ((isFn_lam _ hd).isFunc fun i hi => by
      rw [app_lam hi hd]
      obtain ⟨s, hs, -, rfl⟩ := mem_col.1 hi
      rw [h1 s hs]; exact hS s hs) (hall _)
  refine ⟨ζ, hζ, fun s hs => ?_⟩
  have h3 := h2 _ (col_mem_col hs hs)
  rwa [app_lam (col_mem_col hs hs) hd, h1 s hs] at h3

end IsODMeas

/-- The triples `(B, r, y)` with `B ∈ Q` for which the real `y` belongs to the value at `ν` of the function that the ordinals `α, β, m` define from `(B, r)`. -/
noncomputable def trS (Q α β m ν : V) : V := sep (prod Q (prod (Rl V) (Rl V))) fun p => psnd (psnd p) ∈ app (odc (opair (pfst p) (pfst (psnd p))) α β m) ν

@[defn] protected theorem DT.trS {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => trS (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.trS; prove_def

@[defnu] protected theorem UT.trS {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UT fun A c => trS (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.trS; prove_up

theorem opair_mem_trS {Q α β m ν B r y : V} : opair B (opair r y) ∈ trS Q α β m ν ↔ (B ∈ Q ∧ r ∈ Rl V ∧ y ∈ Rl V) ∧ y ∈ app (odc (opair B r) α β m) ν := by
  rw [trS, mem_sep, opair_mem_prod, opair_mem_prod, pfst_opair, psnd_opair, psnd_opair, pfst_opair]

/-- Strict inclusion between the elements of `S`, as a set of pairs. -/
noncomputable def ssR (S : V) : V := sep (prod S S) fun p => pfst p ⊆ psnd p ∧ pfst p ≠ psnd p

@[defn] protected theorem DT.ssR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => ssR (f c) := by unfold SetModel.ssR; prove_def

theorem opair_mem_ssR {S x y : V} : opair x y ∈ ssR S ↔ (x ∈ S ∧ y ∈ S) ∧ x ⊆ y ∧ x ≠ y := by
  rw [ssR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

/-- If each nonempty subset of `S` has a least element under inclusion, then strict inclusion well-orders `S`. -/
theorem isWellOn_ssR {S : V} (h : ∀ B, B ⊆ S → (∃ x, x ∈ B) → ∃ x, x ∈ B ∧ ∀ y, y ∈ B → x ⊆ y) : IsWellOn (ssR S) S := by
  refine ⟨fun x hx y hy z hz h1 h2 => ?_, fun x hx y hy => ?_, fun B hB h0 => ?_⟩
  · rw [opair_mem_ssR] at h1 h2 ⊢
    exact ⟨⟨hx, hz⟩, Subset.trans h1.2.1 h2.2.1, fun h3 => h1.2.2 (Subset.antisymm h1.2.1 (h3 ▸ h2.2.1))⟩
  · by_cases hxy : x = y
    · exact .inr (.inl hxy)
    obtain ⟨z, hz, h1⟩ := h (upair x y) (fun z hz => by rcases mem_upair.1 hz with rfl | rfl <;> assumption) ⟨x, by simp⟩
    rcases mem_upair.1 hz with rfl | rfl
    · exact .inl (opair_mem_ssR.2 ⟨⟨hx, hy⟩, h1 y (by simp), hxy⟩)
    · exact .inr (.inr (opair_mem_ssR.2 ⟨⟨hy, hx⟩, h1 x (by simp), Ne.symm hxy⟩))
  · obtain ⟨x, hx, h1⟩ := h B hB h0
    exact ⟨x, hx, fun y hy h2 => (opair_mem_ssR.1 h2).2.2 (Subset.antisymm (opair_mem_ssR.1 h2).2.1 (h1 y hy))⟩

namespace IsODMeas

variable {κ D θ A : V} (h : IsODMeas κ D)

include h

/-- If `Θ ∈ κ`, then every function from `κ` to the sets of reals is constant on a member of `D`. -/
theorem exists_const (hθ : IsTheta θ) (hθκ : θ ∈ κ) (hA : A ⊆ Rl V) (hall : ∀ x : V, IsODR A x)
    (hF : ∀ S : V, (∀ P, P ∈ S → IsClFam P) → (∃ P, P ∈ S) → ∃ P, P ∈ S ∧ ∀ P', P' ∈ S → P ⊆ P') {g : V} (hg : IsFunc g κ (power (Rl V))) :
    ∃ Z, Z ∈ D ∧ ∀ ξ, ξ ∈ Z → ∀ ξ', ξ' ∈ Z → app g ξ = app g ξ' := by
  have hAo : IsOD ∅ (Fam A) := (isClFam_Fam hA).isOD hF
  obtain ⟨r, α, β, m, hr, hα, hβ, hm, hge⟩ := (hall g).exists_odc
  let t : V → V := trS (Fam A) α β m
  -- the least element of `κ` with the same triples
  let rep : V → V := fun ν => lst fun ν' => t ν' = t ν
  have hrep : ∀ ν, IsOrd ν → IsOrd (rep ν) ∧ t (rep ν) = t ν ∧ ∀ ν', ν' ∈ rep ν → t ν' ≠ t ν := fun ν hν => lst_spec (P := fun ν' => t ν' = t ν) hν rfl
  have hrepκ : ∀ ν, ν ∈ κ → rep ν ∈ κ := fun ν hν =>
    (hrep ν (h.ord.mem hν)).1.mem_of_subset_of_mem h.ord (lst_subset (P := fun ν' => t ν' = t ν) (h.ord.mem hν) rfl) hν
  let R : V := sep κ fun ν => ∀ ν', ν' ∈ ν → t ν' ≠ t ν
  have hR : ∀ ν, ν ∈ R ↔ ν ∈ κ ∧ ∀ ν', ν' ∈ ν → t ν' ≠ t ν := fun ν => mem_sep
  have hRκ : R ⊆ κ := fun ν hν => ((hR ν).1 hν).1
  have hRO : ∀ ν, ν ∈ R → IsOrd ν := fun ν hν => h.ord.mem (hRκ ν hν)
  have hRi : ∀ ν, ν ∈ R → ∀ ν', ν' ∈ R → t ν = t ν' → ν = ν' := fun ν hν ν' hν' h1 => by
    rcases (hRO ν hν).trichotomy (hRO ν' hν') with h2 | h2 | h2
    · exact (((hR ν').1 hν').2 ν h2 h1).elim
    · exact h2
    · exact (((hR ν).1 hν).2 ν' h2 h1.symm).elim
  -- the sets of triples as sets of reals
  obtain ⟨q, hq, hq'⟩ := (isImR_Fam A).prod (isImR_Rl.prod (isImR_Rl (V := V)))
  let T : V → V := fun ν => sep (Rl V) fun x => app q x ∈ t ν
  have hT : ∀ ν x, x ∈ T ν ↔ x ∈ Rl V ∧ app q x ∈ t ν := fun ν x => mem_sep
  have hTR : ∀ ν, T ν ⊆ Rl V := fun ν x hx => ((hT ν x).1 hx).1
  have hTi : ∀ ν, ν ∈ R → ∀ ν', ν' ∈ R → T ν = T ν' → ν = ν' := fun ν hν ν' hν' h1 => hRi ν hν ν' hν' (SetModel.ext fun p => by
    have h2 : ∀ ν p, p ∈ t ν → p ∈ prod (Fam A) (prod (Rl V) (Rl V)) := fun ν p hp => ((mem_sep).1 hp).1
    have h3 : p ∈ prod (Fam A) (prod (Rl V) (Rl V)) → (p ∈ t ν ↔ p ∈ t ν') := fun hp => by
      obtain ⟨x, hx, rfl⟩ := hq' p hp
      rw [← (hT ν x).trans (and_iff_right hx), ← (hT ν' x).trans (and_iff_right hx), h1]
    exact ⟨fun hp => (h3 (h2 ν p hp)).1 hp, fun hp => (h3 (h2 ν' p hp)).2 hp⟩)
  have hTF : ∀ ν, T ν ∈ Fam (T ν) := fun ν => mem_Fam_self (hTR ν)
  -- the closed families generated by them are well-ordered by inclusion, in order type at most `Θ`
  let E : V := repl R fun ν => Fam (T ν)
  have hE : ∀ P, P ∈ E ↔ ∃ ν, ν ∈ R ∧ P = Fam (T ν) := fun P => mem_repl
  have hW : IsWellOn (ssR E) E := isWellOn_ssR fun B hB h0 => hF B (fun P hP => by
    obtain ⟨ν, -, rfl⟩ := (hE P).1 (hB P hP)
    exact isClFam_Fam (hTR ν)) h0
  have hEm : ∀ ν, ν ∈ R → Fam (T ν) ∈ E := fun ν hν => (hE _).2 ⟨ν, hν, rfl⟩
  let ρ : V → V := fun ν => app (wrk (ssR E) E) (Fam (T ν))
  have hρ : ∀ ν, ν ∈ R → ρ ν ∈ θ := fun ν hν => by
    refine (hθ.2 _).2 ⟨hW.isOrd_wrk (hEm ν hν), or_iff_not_imp_left.2 fun h0 => (isImR_Fam (T ν)).of_cover (nonempty_iff.1 h0) (F := fun B => app (wrk (ssR E) E) (Fam B)) fun x hx => ?_⟩
    obtain ⟨P, hP, h1, rfl⟩ := (hW.isRkOn_wrk.mem_iff (hEm ν hν)).1 hx
    obtain ⟨ν', -, rfl⟩ := (hE P).1 hP
    exact ⟨T ν', (opair_mem_ssR.1 h1).2.1 _ (hTF ν'), rfl⟩
  let J : V → V := fun a => sep R fun ν => ρ ν = a
  have hJ : ∀ a ν, ν ∈ J a ↔ ν ∈ R ∧ ρ ν = a := fun a ν => mem_sep
  have hJκ : ∀ a, J a ⊆ κ := fun a ν hν => hRκ ν ((hJ a ν).1 hν).1
  have hJb : ∀ a, sUnion (J a) ∈ κ := fun a => h.sUnion_mem (hJκ a) (by
    by_cases h0 : ∃ ν, ν ∈ J a
    · obtain ⟨ν₀, hν₀⟩ := h0
      refine h.exists_bound_of_isImR hθ hθκ hA hAo hall (hJκ a) ((isImR_Fam (T ν₀)).of_cover ⟨ν₀, hν₀⟩ (F := fun B => lst fun ν => ν ∈ R ∧ T ν = B) fun ν hν => ?_)
      obtain ⟨h1, h2⟩ := (hJ a ν).1 hν
      obtain ⟨h3, h4⟩ := (hJ a ν₀).1 hν₀
      refine ⟨T ν, hW.wrk_inj (hEm ν h1) (hEm ν₀ h3) (h2.trans h4.symm) ▸ hTF ν, ?_⟩
      obtain ⟨-, ⟨h5, h6⟩, -⟩ := lst_spec (P := fun ν' => ν' ∈ R ∧ T ν' = T ν) (hRO ν h1) ⟨h1, rfl⟩
      exact hTi _ h5 ν h1 h6
    · exact ⟨∅, h.empty_mem, fun s hs => (h0 ⟨s, hs⟩).elim⟩)
  have hJd : DT fun c : Fin 1 → V => sUnion (J (c 0)) := by prove_def
  obtain ⟨ζ, hζ, h1⟩ := h.exists_bound_of_isODR hθ hθκ hA hAo hθ.isOrd (Subset.refl θ) (g := lam θ fun a => sUnion (J a))
    ((isFn_lam _ hJd).isFunc fun a ha => by rw [app_lam ha hJd]; exact hJb a) (hall _)
  have h2 : ∀ ν, ν ∈ R → ν ∈ ζ := fun ν hν => by
    have h3 := h1 _ (hρ ν hν)
    rw [app_lam (hρ ν hν) hJd] at h3
    exact (hRO ν hν).mem_of_subset_of_mem (h.ord.mem hζ) (fun z hz => mem_sUnion.2 ⟨ν, (hJ _ ν).2 ⟨hν, rfl⟩, hz⟩) h3
  -- so the function `rep` is constant on a member of `D`
  have hrepR : ∀ ν, ν ∈ κ → rep ν ∈ R := fun ν hν => (hR _).2 ⟨hrepκ ν hν, fun ν' hν' h3 =>
    (hrep ν (h.ord.mem hν)).2.2 ν' hν' (h3.trans (hrep ν (h.ord.mem hν)).2.1)⟩
  obtain ⟨Z, hZ, i, -, h3⟩ := h.const ζ hζ (lam κ rep) ((isFn_lam _).isFunc fun ν hν => by rw [app_lam hν]; exact h2 _ (hrepR ν hν))
    (IsOD.of_UT (f := fun _ c => lam (c 0) fun ν => lst fun ν' => trS (c 1) (c 2) (c 3) (c 4) ν' = trS (c 1) (c 2) (c 3) (c 4) ν) (by prove_up) (c := ![κ, Fam A, α, β, m]) fun i => by
      fin_cases i <;> [exact .ord h.ord; exact hAo; exact .ord hα; exact .ord hβ; exact .ord (isOrd_of_mem_omega hm)])
  have h4 : ∀ ξ, ξ ∈ Z → t ξ = t i := fun ξ hξ => by
    have hξκ := h.sub Z hZ ξ hξ
    rw [← h3 ξ hξ, app_lam hξκ]
    exact (hrep ξ (h.ord.mem hξκ)).2.1.symm
  have h5 : ∀ ξ, ξ ∈ Z → ∀ y, y ∈ app g ξ ↔ y ∈ Rl V ∧ opair A (opair r y) ∈ t i := fun ξ hξ y => by
    rw [← h4 ξ hξ, opair_mem_trS, ← hge]
    have h6 : y ∈ app g ξ → y ∈ Rl V := fun hy => mem_power.1 (hg.app_mem (h.sub Z hZ ξ hξ)) y hy
    exact ⟨fun hy => ⟨h6 hy, ⟨mem_Fam_self hA, hr, h6 hy⟩, hy⟩, fun hy => hy.2.2⟩
  exact ⟨Z, hZ, fun ξ hξ ξ' hξ' => SetModel.ext fun y => (h5 ξ hξ y).trans (h5 ξ' hξ' y).symm⟩

end IsODMeas

/-! ### The theorem -/

/-- **`HOD` has no measures above `Θ`.** Let `V = L(A, ℝ)` for a set `A` of reals, with dependent choice, and let every nonempty set of closed families of sets of reals have a least element. Then
every ordinal with a moderately complete measure in `HOD` is at most `Θ`. -/
theorem IsModMeas.subset_theta {A θ : V} (hDC : DC V) (hA : A ⊆ Rl V) (hL : ∀ x : V, InL (opair A (Rl V)) x)
    (hF : ∀ S : V, (∀ P, P ∈ S → IsClFam P) → (∃ P, P ∈ S) → ∃ P, P ∈ S ∧ ∀ P', P' ∈ S → P ⊆ P') (hθ : IsTheta θ) {κ D : HM (∅ : V)} (hκ : IsOrd κ) (h : IsModMeas κ D) : (κ : V) ⊆ θ := by
  have h1 := h.isODMeas hκ
  exact (hθ.isOrd.mem_or_subset h1.ord).resolve_left fun hθκ => not_isRMeas hDC hA hL κ D
    ⟨h1.ord, h1.nonempty, h1.sub, h1.inter, h1.cofinal, fun _ hg => h1.exists_const hθ hθκ hA (fun x => isODR_of_inL hA (hL x)) hF hg⟩

section InL

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {A : V}

/-- **The model `HOD` of `L(A, ℝ)` has no measures above `Θ`**, if all sets of reals of `L(A, ℝ)` are universally Baire in the countable universe and there are arbitrarily large Woodin cardinals. -/
theorem InL.isModMeas_subset_theta (hW : ManyWoodin V) (hA : A ⊆ Rl V) (hUB : ∀ B, B ⊆ Rl V → InL (opair A (Rl V)) B → IsUB B) {θ : classSub (InL (opair A (Rl V)))} (hθ : IsTheta θ)
    {κ D : HM (∅ : classSub (InL (opair A (Rl V))))} (hκ : IsOrd κ) (h : IsModMeas κ D) : (κ : classSub (InL (opair A (Rl V)))) ⊆ θ := by
  have hR : InL.emb (opair A (Rl V)) (Rl _) = Rl V := InL.coe_Rl A
  refine h.subset_theta (A := InL.set A) (InL.dc hA) ?_ (InL.forall_set A) (fun S hS h0 => ?_) hθ hκ
  · rw [← (InL.emb (opair A (Rl V))).subset_iff, hR]; exact hA
  · refine (InL.emb (opair A (Rl V))).exists_least_isClFam hR hW (fun B hB => hUB _ ?_ B.2) hS h0
    intro x hx
    have h1 := (InL.emb (opair A (Rl V))).subset_iff.2 hB x hx
    rwa [hR] at h1

/-- The same for the class `IsHODL ⟨A, ℝ⟩` of the universe. -/
theorem IsHODL.isModMeas_subset_theta (hW : ManyWoodin V) (hA : A ⊆ Rl V) (hUB : ∀ B, B ⊆ Rl V → InL (opair A (Rl V)) B → IsUB B) {θ : classSub (InL (opair A (Rl V)))} (hθ : IsTheta θ)
    {κ D : classSub (IsHODL (opair A (Rl V)))} (hκ : IsOrd κ) (h : IsModMeas κ D) : (κ : V) ⊆ (θ : V) := by
  let e := (hodlEquiv (opair A (Rl V))).symm
  have h1 : UP fun M (c : Fin 2 → M) => IsOrd (c 0) ∧ IsModMeas (c 0) (c 1) := by prove_up
  obtain ⟨φ, hφ⟩ := h1
  have h2 := (hφ ⟨classSub (IsHODL (opair A (Rl V)))⟩ ![κ, D]).1 ⟨hκ, h⟩
  have h3 := (StrongHomClass.realize_boundedFormula e φ (v := Empty.elim) (xs := ![κ, D])).2 h2
  have h4 : IsOrd (e κ) ∧ IsModMeas (e κ) (e D) := (hφ ⟨HM (∅ : classSub (InL (opair A (Rl V))))⟩ fun i => e (![κ, D] i)).2
    ((iff_of_eq (congrArg₂ _ (funext fun x => x.elim) rfl)).1 h3)
  exact (InL.emb (opair A (Rl V))).subset_iff.2 (InL.isModMeas_subset_theta hW hA hUB hθ h4.1 h4.2)

end InL

end SetModel
