module

public import UltimateL.Basic.SetTheory.Measures
public import UltimateL.Basic.SetTheory.Submodel

/-!
# Magidor's reflection of supercompactness

Let `U` be a normal measure on `Pk δ B`. Almost every `x ∈ Pk δ B` *guesses* its subsets: for every `v ∈ x`, every
subset of `v ∩ x` is `A ∩ x` for some `A ∈ x` (`IsNormalMeasure.ae_guesses`). For an elementary submodel this means
that its collapse is closed under subsets of its members.

So for every `p ∈ V_Θ`, where `Θ` reflects all formulas, there is an elementary submodel `M ∋ p, δ` of the universe
whose collapse is a full end embedding with values in `V_δ`, and is the identity on `V_{δ'}` for
`δ' = M ∩ δ ∈ δ` (`IsSupercompact.exists_reflection`). In particular `δ` is a limit of measurable cardinals
(`Reflection.isMeas`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- Every subset of `v ∩ x`, for `v ∈ x`, is the trace of an element of `x`. -/
def Guesses (x : V) : Prop :=
  ∀ v, v ∈ x → ∀ z, z ⊆ v → z ⊆ x → ∃ A, A ∈ x ∧ A ⊆ v ∧ A ∩ x = z

@[defn] protected theorem DP.guesses {f : (Fin n → V) → V} (hf : DT f) : DP fun c => Guesses (f c) := by
  unfold Guesses; prove_def

/-- An elementary submodel of the universe whose collapse is full, has values in `V_δ`, and is the
identity on `V_{δ'}` for `δ' = m ∩ δ ∈ δ`; here `m` is the set of the elements of the submodel. -/
structure Reflection (δ : V) where
  /-- The submodel. -/
  M : L.ElementarySubstructure V
  /-- The set of its elements. -/
  m : V
  mem_m : ∀ x, x ∈ m ↔ x ∈ M
  sizeLt : SizeLt m δ
  δ_mem : δ ∈ M
  inter_mem : m ∩ δ ∈ δ
  full : (Sub.colEmb m mem_m).Full
  mem_Vs : ∀ x : M, col m x ∈ Vs δ
  Vs_subset : Vs (m ∩ δ) ⊆ m

namespace Reflection

variable {δ : V} (r : Reflection δ)

/-- The collapse, as an end embedding. -/
noncomputable def ι : EndEmb r.M V := Sub.colEmb r.m r.mem_m

theorem ι_apply (x : r.M) : r.ι x = col r.m x := rfl

theorem ι_full : r.ι.Full := r.full

theorem col_self {y : V} (h : y ⊆ Vs (r.m ∩ δ)) (hδ : IsOrd δ) : col r.m y = y :=
  col_eq_self (isTrans_Vs (hδ.mem r.inter_mem)) r.Vs_subset h

theorem col_δ (hδ : IsOrd δ) : col r.m δ = r.m ∩ δ := ext fun z => by
  have h1 : ∀ y, y ∈ δ → y ∈ r.m → col r.m y = y := fun y hy hym => r.col_self (fun w hw => by
    rw [SetModel.mem_Vs (hδ.mem r.inter_mem), rk_ord ((hδ.mem hy).mem hw)]
    exact (hδ.mem r.inter_mem).trans hw (mem_inter.2 ⟨hym, hy⟩)) hδ
  rw [mem_col, mem_inter]
  constructor
  · rintro ⟨y, hy, hym, rfl⟩; rw [h1 y hy hym]; exact ⟨hym, hy⟩
  · rintro ⟨hzm, hz⟩; exact ⟨z, hz, hzm, (h1 z hz hzm).symm⟩

end Reflection

/-- `μ` is inaccessible and carries a normal measure. -/
def IsMeas (μ : V) : Prop := IsInacc μ ∧ ∃ N, IsNormalMeasure N μ μ

@[defn] protected theorem DP.isMeas {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsMeas (f c) := by
  unfold IsMeas; prove_def

end ZF

/-! ### Models of ZFC -/

section ZFC

variable [IsZFC V]

theorem IsNormalMeasure.ae_guesses {U δ B : V} (hU : IsNormalMeasure U δ B) (hω : omega ∈ δ)
    (hB : ∀ x y, x ⊆ y → y ∈ B → x ∈ B) : AEs U δ B Guesses := by
  by_contra hcon
  -- by normality, one `v` is a counterexample almost everywhere
  let N : V → V → V → Prop := fun v x z => z ⊆ v ∧ z ⊆ x ∧ ∀ A, A ∈ x → A ⊆ v → A ∩ x ≠ z
  obtain ⟨v, hv, h1⟩ := hU.ae_normal hω (R := fun v x => ∃ z, N v x z) (by prove_def)
    (hU.ae_mono (by prove_def) (by prove_def) (hU.ae_not (by prove_def) hcon) fun s _ hs => by
      unfold Guesses at hs; push Not at hs; exact hs)
  obtain ⟨Z, hZ, hZ'⟩ := exists_fn (R := fun x z => N v x z ∨ ¬ (∃ z, N v x z) ∧ z = ∅) (Pk δ B) fun x _ => by
    by_cases h : ∃ z, N v x z
    · obtain ⟨z, hz⟩ := h; exact ⟨z, .inl hz⟩
    · exact ⟨∅, .inr ⟨h, rfl⟩⟩
  -- the set guessed by the measure
  let A : V := sep v fun y => AEs U δ B fun x => y ∈ app Z x
  have hA : ∀ y, y ∈ A ↔ y ∈ v ∧ AEs U δ B fun x => y ∈ app Z x := fun y => mem_sep
  have hAB : A ∈ B := hB A v (fun y hy => ((hA y).1 hy).1) hv
  have h2 : AEs U δ B fun x => ∀ y, y ∈ x → y ∈ v → (y ∈ app Z x ↔ y ∈ A) :=
    hU.ae_diag hω (R := fun y x => y ∈ v → (y ∈ app Z x ↔ y ∈ A)) (by prove_def) fun y _ => by
      by_cases hy : y ∈ v
      · by_cases h : AEs U δ B fun x => y ∈ app Z x
        · exact hU.ae_mono (by prove_def) (by prove_def) h fun x _ hx _ =>
            ⟨fun _ => (hA y).2 ⟨hy, h⟩, fun _ => hx⟩
        · exact hU.ae_mono (by prove_def) (by prove_def) (hU.ae_not (by prove_def) h) fun x _ hx _ =>
            ⟨fun h' => (hx h').elim, fun h' => (h ((hA y).1 h').2).elim⟩
      · exact hU.ae_of_forall (by prove_def) fun x _ h => (hy h).elim
  obtain ⟨x, hx, h3, h4, h5⟩ := hU.ae_exists (by prove_def)
    (hU.ae_and hω (by prove_def) (by prove_def) h1 (hU.ae_and hω (by prove_def) (by prove_def) h2 (hU.ae_fine hAB)))
  rcases hZ' x hx with ⟨h6, h7, h8⟩ | h6
  · refine h8 A h5 (fun y hy => ((hA y).1 hy).1) (ext fun y => ?_)
    rw [mem_inter]
    exact ⟨fun ⟨h9, h10⟩ => (h4 y h10 ((hA y).1 h9).1).2 h9, fun h9 => ⟨(h4 y (h7 y h9) (h6 y h9)).1 h9, h7 y h9⟩⟩
  · exact h6.1 h3

/-- Almost every small subset is an elementary submodel. -/
theorem IsNormalMeasure.ae_isElem {U δ B g c : V} (hU : IsNormalMeasure U δ B) (hδ : SmallCard δ)
    (hB : IsAlg B g c) : AEs U δ B (IsElem B g c) := by
  have hω := hδ.2.1
  have h1 : AEs U δ B fun s => ∀ x, x ∈ s → ∀ y, y ∈ s → opair x y ∈ s :=
    hU.ae_diag hω (R := fun x s => ∀ y, y ∈ s → opair x y ∈ s) (by prove_def) fun x hx =>
      hU.ae_diag hω (R := fun y s => opair x y ∈ s) (by prove_def) fun y hy => hU.ae_fine (hB.opair_mem x y hx hy)
  have h2 : AEs U δ B fun s => ∀ f, f ∈ Sk B g c → ∀ x, x ∈ s → app f x ∈ s :=
    hU.ae_ball (sizeLt_Sk hδ) (R := fun f s => ∀ x, x ∈ s → app f x ∈ s) (by prove_def) fun f hf =>
      hU.ae_diag hω (R := fun x s => app f x ∈ s) (by prove_def) fun x hx => hU.ae_fine (Sk.app_mem hB hf hx)
  exact hU.ae_mono (by prove_def) (by prove_def) (hU.ae_and hω (by prove_def) (by prove_def)
    (hU.ae_and hω (by prove_def) (by prove_def) h1 h2) (hU.ae_fine hB.empty_mem)) fun s hs h =>
      ⟨(mem_Pk.1 hs).1, ⟨_, h.2⟩, fun x y hx hy => h.1.1 x hx y hy, h.1.2⟩

/-- **Magidor's reflection.** -/
theorem IsSupercompact.exists_reflection {δ : V} (hδ : IsSupercompact δ) {B g c Θ : V} (hB : IsAlg B g c)
    (hΘ : IsLim Θ) (hΘB : SkF B g c fun _ => Vs Θ) (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ)
    (hδΘ : δ ∈ Θ) {p : V} (hp : p ∈ Vs Θ) : ∃ r : Reflection δ, p ∈ r.M := by
  have hδO := hδ.1
  have hVB : Vs Θ ⊆ B := fun x hx => hB.trans _ (hΘB.mem hB hB.const_mem) x hx
  have hδV : δ ∈ Vs Θ := ord_mem_Vs hΘ hδΘ
  have hδB : δ ⊆ B := fun x hx => hVB x (isTrans_Vs hΘ.1 δ hδV x hx)
  have hBs : ¬ SizeLt B δ := fun ⟨α, hα, h⟩ => hδ.isCard.2 α hα ((leC_of_subset hδB).trans h)
  obtain ⟨U, hU⟩ := hδ.exists_measure hBs
  have hω := hδ.2.1
  obtain ⟨x, hx, ⟨h1, h2⟩, h3, h4, h5⟩ := hU.ae_exists (by prove_def)
    (hU.ae_and hω (by prove_def) (by prove_def)
      (hU.ae_and hω (by prove_def) (by prove_def) (hU.ae_guesses hω hB.subset_mem) (hU.ae_isElem hδ.smallCard hB))
      (hU.ae_and hω (by prove_def) (by prove_def) (hδ.ae_inter_mem hU hδB)
        (hU.ae_and hω (by prove_def) (by prove_def) (hU.ae_fine (hVB p hp)) (hU.ae_fine (hVB δ hδV)))))
  let M := (isElem_iff.1 h2).elementary hB hΘB hr
  have hM : ∀ y, y ∈ x ∩ Vs Θ ↔ y ∈ M := fun y => mem_inter
  have hδM : δ ∈ M := (hM δ).1 (mem_inter.2 ⟨h5, hδV⟩)
  have hxδ : (x ∩ Vs Θ) ∩ δ = x ∩ δ := ext fun z => by
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, isTrans_Vs hΘ.1 δ hδV z h.2⟩, h.2⟩⟩
  have hsz : SizeLt (x ∩ Vs Θ) δ := SmallCard.subset (fun z hz => (mem_inter.1 hz).1) (mem_Pk.1 hx).2
  have hord : ∀ α, α ∈ δ → α ∈ M → ∀ ξ, ξ ∈ α → ξ ∈ M := fun α hα hαM ξ hξ => by
    have h6 : ξ ∈ x ∩ δ := (hδO.mem h3).1 α (mem_inter.2 ⟨((mem_inter.1 ((hM α).2 hαM))).1, hα⟩) ξ hξ
    exact (hM ξ).1 (mem_inter.2 ⟨(mem_inter.1 h6).1, isTrans_Vs hΘ.1 δ hδV ξ (mem_inter.1 h6).2⟩)
  refine ⟨⟨M, x ∩ Vs Θ, hM, hsz, hδM, by rwa [hxδ], ?_, ?_, ?_⟩, (hM p).1 (mem_inter.2 ⟨h4, hp⟩)⟩
  · -- the collapse is full
    intro w u hu
    have hu' : u ⊆ col (x ∩ Vs Θ) w := hu
    obtain ⟨hwx, hwΘ⟩ := mem_inter.1 ((hM w).2 w.2)
    let z : V := sep ((w : V) ∩ (x ∩ Vs Θ)) fun y => col (x ∩ Vs Θ) y ∈ u
    have hz : ∀ y, y ∈ z ↔ (y ∈ (w : V) ∧ y ∈ x ∩ Vs Θ) ∧ col (x ∩ Vs Θ) y ∈ u := fun y => by
      rw [show z = sep ((w : V) ∩ (x ∩ Vs Θ)) fun y => col (x ∩ Vs Θ) y ∈ u from rfl, mem_sep, mem_inter]
    obtain ⟨A, hAx, hAw, hA⟩ := h1 w hwx z (fun y hy => ((hz y).1 hy).1.1)
      fun y hy => (mem_inter.1 ((hz y).1 hy).1.2).1
    have hAM : A ∈ M := (hM A).1 (mem_inter.2 ⟨hAx, isTrans_mem_Vs hΘ hAw hwΘ⟩)
    refine ⟨⟨A, hAM⟩, SetModel.ext fun t => ?_⟩
    change t ∈ u ↔ t ∈ col (x ∩ Vs Θ) A
    rw [mem_col]
    constructor
    · intro ht
      obtain ⟨y, hy, hym, rfl⟩ := mem_col.1 (hu' t ht)
      have : y ∈ A ∩ x := hA ▸ (hz y).2 ⟨⟨hy, hym⟩, ht⟩
      exact ⟨y, (mem_inter.1 this).1, hym, rfl⟩
    · rintro ⟨y, hy, hym, rfl⟩
      have : y ∈ z := hA ▸ mem_inter.2 ⟨hy, (mem_inter.1 hym).1⟩
      exact ((hz y).1 this).2
  · -- the values are small
    rintro ⟨y, -⟩
    change col (x ∩ Vs Θ) y ∈ Vs δ
    generalize x ∩ Vs Θ = m at hsz
    refine mem_induction (P := fun y => col m y ∈ Vs δ) (by prove_def) (fun y ih => ?_) y
    refine hδ.smallCard.mem_Vs ?_ fun z hz => ?_
    · rw [col_eq]
      exact SmallCard.repl (by prove_def) (SmallCard.subset (fun z hz => (mem_inter.1 hz).2) hsz)
    · obtain ⟨w, hw, -, rfl⟩ := mem_col.1 hz
      exact ih w hw
  · rw [hxδ]
    intro y hy
    obtain ⟨ξ, hξ, hy⟩ := mem_Vs'.1 hy
    obtain ⟨hξx, hξδ⟩ := mem_inter.1 hξ
    have hξM : ξ ∈ M := (hM ξ).1 (mem_inter.2 ⟨hξx, isTrans_Vs hΘ.1 δ hδV ξ hξδ⟩)
    have hsδ := hδ.isLim.2.2 ξ hξδ
    exact (hM y).2 (Sub.subset_of_sizeLt hδM hord (Sub.Vs_mem (Sub.succ_mem hξM)) (hδ.isInacc.sizeLt_Vs hsδ) y
      (by rw [Vs_succ (hδO.mem hξδ)]; exact mem_power.2 hy))

theorem IsSupercompact.isMeas {δ : V} (hδ : IsSupercompact δ) : IsMeas δ :=
  ⟨hδ.isInacc, hδ.exists_measure fun ⟨α, hα, h⟩ => hδ.isCard.2 α hα h⟩

/-- Below a supercompact cardinal there are arbitrarily large measurable cardinals. -/
theorem Reflection.isMeas {δ : V} (hδ : IsSupercompact δ) (r : Reflection δ) : IsMeas (r.m ∩ δ) := by
  have h1 : IsMeas (⟨δ, r.δ_mem⟩ : r.M) := ((by
    unfold IsMeas IsInacc IsReg IsLim IsOrd SizeLt LeC IsInj IsFunc app ran prod opair succ; prove_same :
    DP2 (fun c : Fin 1 → r.M => IsMeas (c 0)) fun c : Fin 1 → V => IsMeas (c 0)).map (Sub.inc r.M)
      ![⟨δ, r.δ_mem⟩]).1 hδ.isMeas
  obtain ⟨h2, N, h3⟩ := h1
  have h4 : r.ι ⟨δ, r.δ_mem⟩ = r.m ∩ δ := r.col_δ hδ.1
  rw [← h4]
  exact ⟨r.ι_full.isInacc_iff.2 h2, _, r.ι_full.isNormalMeasure_iff.2 h3⟩

end ZFC

end SetModel
