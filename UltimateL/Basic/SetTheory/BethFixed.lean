module

public import UltimateL.Basic.SetTheory.ClassStructure
public import UltimateL.Basic.SetTheory.LevyAbsoluteness
public import UltimateL.Basic.SetTheory.RankAlgebra
public import UltimateL.Basic.SetTheory.ReflectingExtension
public import UltimateL.Basic.SetTheory.Submodel

/-!
# Beth fixed points and `Σ₁`-reflection

`IsBeth l` says that `l` is a fixed point of the beth function: a limit ordinal above `ω` such that every set in `V_l` has size less than
`l`. There are arbitrarily large ones, closed under any given definable function on the ordinals (`exists_isBeth`).

If `l` is a beth fixed point, then `V_l` is a `Σ₁`-elementary submodel of the universe (`IsBeth.realize_of_sigma1`; Lévy). So `Π₂` formulas
are downward absolute to `V_l` (`IsBeth.realize_of_pi2`), and `Σ₂` formulas are upward absolute. The proof takes the transitive collapse
of a small elementary submodel (`exists_mem_Vs_of_sigma1`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The ordinal `l` is a fixed point of the beth function: a limit ordinal above `ω` that does not inject into any element of `V_l`. -/
def IsBeth (l : V) : Prop := IsLim l ∧ omega ∈ l ∧ ∀ a, a ∈ Vs l → ¬ l ≼ᶜ a

@[defn] protected theorem DP.isBeth {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsBeth (f c) := by
  unfold IsBeth; prove_def

/-- The rank-initial segment `V_l`, as a structure. -/
def seg (l : V) : L.Substructure V := classSub fun x => x ∈ Vs l

@[simp] theorem mem_seg {l x : V} : x ∈ seg l ↔ x ∈ Vs l := Iff.rfl

/-- The inclusion of `V_l` in the universe. -/
def segEmb {l : V} (hl : IsOrd l) : EndEmb (seg l) V := classEmb fun x y hx hy => isTrans_Vs hl x hx y hy

/-- There are arbitrarily large beth fixed points that are closed under a given definable function on the ordinals. -/
theorem exists_isBeth {α₀ : V} (hα₀ : IsOrd α₀) {G : V → V} (hG : DT fun c : Fin 1 → V => G (c 0))
    (hGo : ∀ α, IsOrd α → IsOrd (G α)) : ∃ l : V, IsBeth l ∧ α₀ ∈ l ∧ ∀ α, α ∈ l → G α ∈ l := by
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf => hG.subst (t := fun _ => _) fun _ => hf
  let H : V → V := fun a => lst fun κ : V => ¬ κ ≼ᶜ Vs a
  have hH : ∀ a, IsOrd (H a) ∧ ¬ H a ≼ᶜ Vs a := fun a => by
    obtain ⟨κ, hκ, h⟩ := exists_hartogs (Vs a)
    exact ⟨isOrd_lst _, (lst_spec (V := V) hκ.1 (P := fun κ => ¬ κ ≼ᶜ Vs a) (fun h1 => mem_irrefl κ ((h κ).2 ⟨hκ.1, h1⟩))
      (by prove_def)).2.1⟩
  obtain ⟨l, hl, h1, h2, -⟩ := exists_closed_stage isReg_omega (hα₀.union isOrd_omega) (G := fun a => G a ∪ H a)
    (by prove_def) fun α hα => (hGo α hα).union (hH α).1
  have hsub : ∀ {a b : V}, IsOrd a → a ∪ b ∈ l → a ∈ l := fun {a b} ha h =>
    ha.mem_of_subset_of_mem hl.1 (fun z hz => mem_union.2 (.inl hz)) h
  have hsub' : ∀ {a b : V}, IsOrd b → a ∪ b ∈ l → b ∈ l := fun {a b} ha h =>
    ha.mem_of_subset_of_mem hl.1 (fun z hz => mem_union.2 (.inr hz)) h
  refine ⟨l, ⟨hl, hsub' isOrd_omega h1, fun a ha h => ?_⟩, hsub hα₀ h1, fun α hα => hsub (hGo α (hl.1.mem hα)) (h2 α hα)⟩
  obtain ⟨β, hβ, haβ⟩ := mem_Vs'.1 ha
  have h3 := hsub' (hH β).1 (h2 β hβ)
  exact (hH β).2 ((leC_of_subset (hl.1.1 _ h3)).trans (h.trans (leC_of_subset haβ)))

end ZF

/-! ### Models of ZFC -/

section ZFC

variable [IsZFC V]

namespace IsBeth

variable {l : V}

/-- An element of `V_l`, for a beth fixed point `l`, has size less than some uncountable regular cardinal `κ ≤ l`. -/
theorem exists_smallCard (hl : IsBeth l) {t : V} (ht : t ∈ Vs l) : ∃ κ, SmallCard κ ∧ SizeLt t κ ∧ κ ⊆ l := by
  -- a limit ordinal `k < l` with `t ∈ V_k`
  obtain ⟨hlim, hω, hC⟩ := hl
  obtain ⟨k, hk, hωk, htk, hkl⟩ : ∃ k, IsLim k ∧ omega ∈ k ∧ t ∈ Vs k ∧ k ∈ l := by
    classical
    let α : V := rk t ∪ omega
    have hα : IsOrd α := (isOrd_rk t).union isOrd_omega
    have hαl : α ∈ l := by
      rcases (isOrd_rk t).mem_or_subset isOrd_omega with h | h
      · rwa [show α = omega from ext fun z => by
          rw [mem_union]; exact or_iff_right_of_imp (isOrd_omega.1 _ h z)]
      · rw [show α = rk t from ext fun z => by rw [mem_union]; exact or_iff_left_of_imp (h z)]
        exact (mem_Vs hlim.1).1 ht
    obtain ⟨k, hk, hαk, hcof⟩ := exists_add_omega hα
    refine ⟨k, hk, isOrd_omega.mem_of_subset_of_mem hk.1 (fun z hz => mem_union.2 (.inr hz)) hαk,
      (mem_Vs hk.1).2 ((isOrd_rk t).mem_of_subset_of_mem hk.1 (fun z hz => mem_union.2 (.inl hz)) hαk), ?_⟩
    -- `α + ω` is an image of `(α + 1) × ω`
    refine (hk.1.mem_or_subset hlim.1).resolve_right fun h => ?_
    refine hC _ (prod_mem_Vs hlim (ord_mem_Vs hlim (hlim.2.2 _ hαl)) (ord_mem_Vs hlim hω))
      ((leC_of_subset h).trans (leC_of_surj (F := fun p => if pfst p ∈ α then pfst p else addN α (psnd p)) (fun β hβ => ?_)
        (by unfold addN; prove_def)))
    have key : ∀ j, j ∈ (omega : V) → ∀ β, β ∈ addN α j → β ∈ α ∨ ∃ i, i ∈ (omega : V) ∧ β = addN α i := fun j hj => by
      refine omega_induction (P := fun j => ∀ β, β ∈ addN α j → β ∈ α ∨ ∃ i, i ∈ (omega : V) ∧ β = addN α i)
        (by unfold addN; prove_def) (fun β hβ => .inl (by rwa [addN_zero] at hβ)) (fun j hj ih β hβ => ?_) hj
      rw [addN_succ] at hβ
      rcases mem_succ.1 hβ with h | h
      · exact ih β h
      · exact .inr ⟨j, hj, h⟩
    obtain ⟨j, hj, h1, -⟩ := hcof _ (hk.2.2 _ hβ)
    rcases key j hj β (h1 _ (mem_succ.2 (.inr rfl))) with h2 | ⟨i, hi, rfl⟩
    · exact ⟨opair β ∅, opair_mem_prod.2 ⟨mem_succ.2 (.inl h2), empty_mem_omega⟩, by simp [h2]⟩
    · exact ⟨opair α i, opair_mem_prod.2 ⟨mem_succ.2 (.inr rfl), hi⟩, by simp [mem_irrefl]⟩
  obtain ⟨κ, hκ, h⟩ := exists_hartogs (Vs k)
  have h1 : omega ≼ᶜ Vs k := leC_of_subset fun z hz => ord_mem_Vs hk (hk.1.trans hz hωk)
  have hκ' : SmallCard κ := smallCard_hartogs h1 (leC_of_subset fun p hp => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hp
    exact opair_mem_Vs hk ha hb) hκ.1 h
  obtain ⟨μ, hμ, h2, h3⟩ := exists_card t
  refine ⟨κ, hκ', ⟨μ, (h _).2 ⟨hμ.1, h3.trans (leC_of_subset (isTrans_Vs hk.1 t htk))⟩, h2⟩, ?_⟩
  refine (hlim.1.mem_or_subset hκ.1).resolve_left fun h4 => ?_
  exact hC _ (Vs_mem_Vs hlim hkl) ((h _).1 h4).2

end IsBeth

/-- **`Σ₁`-reflection** at a regular cardinal `κ`, in a model with a stage `V_Θ` that reflects all formulas. -/
theorem exists_mem_Vs_of_sigma1' {Θ κ t : V} (hΘ : IsLim Θ) (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ)
    (hκ : SmallCard κ) (ht : IsTrans t) (hs : SizeLt t κ) (htΘ : t ∈ Vs Θ) {θ : L.BoundedFormula Empty (n + 1)} (hθ : IsSigma1 θ)
    {w : Fin n → V} (hw : ∀ i, w i ∈ t) (h : ∃ x, θ.Realize Empty.elim (Fin.snoc w x)) :
    ∃ x, x ∈ Vs κ ∧ θ.Realize Empty.elim (Fin.snoc w x) := by
  have hΘt := isTrans_Vs hΘ.1
  obtain ⟨l, g, hl, hc, hB⟩ := exists_isAlg_mem (Vs Θ)
  have hΘl := isTrans_Vs hl.1 _ hc
  let S : V := t ∪ upair ∅ ∅
  have hS : S ⊆ Vs l := fun z hz => by
    rcases mem_union.1 hz with h1 | h1
    · exact hΘl z (hΘt t htΘ z h1)
    · rw [mem_upair, or_self] at h1; exact h1 ▸ ord_mem_Vs hl (empty_mem_lim hl)
  -- a small elementary submodel, and its transitive collapse
  let X := Hull (Vs l) g (Vs Θ) S
  have hX : IsElem (Vs l) g (Vs Θ) X := isElem_Hull hB hS ⟨∅, by simp [S]⟩
  have hXs : SizeLt X κ := sizeLt_Hull hκ (hκ.union hs (hκ.singleton _))
  let M := (isElem_iff.1 hX).elementary hB .const hr
  let m := X ∩ Vs Θ
  have hm : ∀ x, x ∈ m ↔ x ∈ M := fun x => mem_inter
  let c := Sub.colEmb (M := M) m hm
  have htm : t ⊆ m := fun z hz => mem_inter.2 ⟨subset_Hull z (mem_union.2 (.inl hz)), hΘt t htΘ z hz⟩
  let w' : Fin n → M := fun i => ⟨w i, (hm _).1 (htm _ (hw i))⟩
  obtain ⟨x, hx⟩ : ∃ x : M, θ.Realize Empty.elim (Fin.snoc w' x) := by
    exact BoundedFormula.realize_ex.1 ((realize_emb (Sub.inc M) (∃' θ) w').1 (BoundedFormula.realize_ex.2 h))
  have h1 := c.realize_sigma1 hθ _ hx
  have h2 : (fun i => c ((Fin.snoc w' x : Fin (n + 1) → M) i)) = Fin.snoc w (c x) := by
    funext i
    refine Fin.lastCases (by simp) (fun i => ?_) i
    simp only [Fin.snoc_castSucc]
    exact col_eq_self ht htm (ht _ (hw i))
  rw [h2] at h1
  refine ⟨c x, ?_, h1⟩
  -- the elements of the collapse are in `V_κ`
  have h3 : ∀ y, y ∈ m → col m y ∈ Vs κ := fun y => by
    refine mem_induction (P := fun y => y ∈ m → col m y ∈ Vs κ) (by prove_def) (fun y ih hy => ?_) y
    refine hκ.mem_Vs ?_ fun z hz => ?_
    · rw [col_eq]
      exact SmallCard.repl (by prove_def) (SmallCard.subset (fun z hz => (mem_inter.1 (mem_inter.1 hz).2).1) hXs)
    · obtain ⟨u, hu, hum, rfl⟩ := mem_col.1 hz
      exact ih u hu hum
  exact h3 x ((hm _).2 x.2)

/-- **`Σ₁`-reflection** at an uncountable regular cardinal `κ`: a `Σ₁` formula with parameters in a transitive set of size less than `κ` that has a
witness has one in `V_κ`. -/
theorem exists_mem_Vs_of_sigma1 [Countable V] {κ t : V} (hκ : SmallCard κ) (ht : IsTrans t) (hs : SizeLt t κ)
    {θ : L.BoundedFormula Empty (n + 1)} (hθ : IsSigma1 θ) {w : Fin n → V} (hw : ∀ i, w i ∈ t)
    (h : ∃ x, θ.Realize Empty.elim (Fin.snoc w x)) : ∃ x, x ∈ Vs κ ∧ θ.Realize Empty.elim (Fin.snoc w x) := by
  obtain ⟨W, _, _, _, e, Θ, hΘ, htΘ, -, hr⟩ := exists_reflecting_extension hκ.1 t
  -- the statement, as one formula with the parameters `w` and `κ`
  let g : Fin (n + 1) → Fin (n + 2) := Fin.lastCases (Fin.last _) fun i => i.castSucc.castSucc
  have hg : ∀ {A : Type u} (v : Fin (n + 1) → A) (x : A), (Fin.snoc v x : Fin (n + 2) → A) ∘ g = Fin.snoc (Fin.init v) x := by
    intro A v x
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [g]
    · simp [g, Fin.init]
  have h1 : DP2 (fun v : Fin (n + 1) → V => ∃ x, x ∈ Vs (v (Fin.last n)) ∧ θ.Realize Empty.elim (Fin.snoc (Fin.init v) x))
      fun v : Fin (n + 1) → W => ∃ x, x ∈ Vs (v (Fin.last n)) ∧ θ.Realize Empty.elim (Fin.snoc (Fin.init v) x) := by
    refine DP2.ex (DP2.and ?_ ?_)
    · prove_same
    · refine (DP2.rename (P := fun c => θ.Realize Empty.elim c) (P' := fun c => θ.Realize Empty.elim c)
        ⟨θ, fun _ => Iff.rfl, fun _ => Iff.rfl⟩ g).congr (fun c => ?_) fun c => ?_
      all_goals
        rw [← Fin.snoc_init_self c, hg]
        simp
  have h2 := (h1.map e (Fin.snoc w κ)).1 (by
    rw [show (fun i => e ((Fin.snoc w κ : Fin (n + 1) → V) i)) = Fin.snoc (fun i => e (w i)) (e κ) from by
      funext i; refine Fin.lastCases (by simp) (fun i => by simp) i]
    rw [Fin.snoc_last, Fin.init_snoc]
    refine exists_mem_Vs_of_sigma1' (t := e t) hΘ hr ?_ ?_ ?_ htΘ hθ (fun i => ?_) ?_
    · exact (Emb.iff₁ e (P := SmallCard) (P' := SmallCard) (by
        unfold SmallCard IsReg IsLim IsOrd SizeLt LeC IsInj IsFunc app ran prod opair succ; prove_same) κ).2 hκ
    · exact (Emb.iff₁ e (P := SetModel.IsTrans) (P' := SetModel.IsTrans) (by unfold SetModel.IsTrans; prove_same) t).2 ht
    · exact (Emb.iff₂ e (P := SizeLt) (P' := SizeLt) (by
        unfold SizeLt LeC IsInj IsFunc app ran prod opair; prove_same) t κ).2 hs
    · exact (Emb.iff₂ e (P := (· ∈ ·)) (P' := (· ∈ ·)) (by prove_same) _ _).2 (hw i)
    · obtain ⟨x, hx⟩ := h
      refine ⟨e x, ?_⟩
      have := (realize_emb e θ (Fin.snoc w x)).2 hx
      rwa [show (fun i => e ((Fin.snoc w x : Fin (n + 1) → V) i)) = Fin.snoc (fun i => e (w i)) (e x) from by
        funext i; refine Fin.lastCases (by simp) (fun i => by simp) i] at this)
  simpa using h2

namespace IsBeth

variable {l : V}

/-- For a beth fixed point `l`, the `Σ₁` formulas true in the universe of elements of `V_l` are true in `V_l` (Lévy). -/
theorem realize_of_sigma1 [Countable V] (hl : IsBeth l) {ψ : L.BoundedFormula Empty n} (hψ : IsSigma1 ψ) :
    ∀ w : Fin n → seg l, ψ.Realize Empty.elim (fun i => (w i : V)) → ψ.Realize Empty.elim w := by
  induction hψ with
  | delta0 h => exact fun w => ((segEmb hl.1.1).realize_delta0 h w).1
  | @ex n θ hθ ih =>
    intro w h
    rw [BoundedFormula.realize_ex] at h ⊢
    -- a transitive set in `V_l` that contains the parameters
    obtain ⟨α, hα, hw⟩ := exists_common_stage hl.1 (fun i => (w i : V)) fun i => (w i).2
    obtain ⟨κ, hκ, hs, hκl⟩ := hl.exists_smallCard (Vs_mem_Vs hl.1 hα)
    obtain ⟨x, hx, h1⟩ := exists_mem_Vs_of_sigma1 hκ (isTrans_Vs (hl.1.1.mem hα)) hs hθ hw h
    let x' : seg l := ⟨x, Vs_mono hκ.isOrd hl.1.1 hκl x hx⟩
    refine ⟨x', ih _ ?_⟩
    rwa [show (fun i => ((Fin.snoc w x' : Fin (n + 1) → seg l) i : V)) = Fin.snoc (fun i => (w i : V)) x from by
      funext i; refine Fin.lastCases (by simp [x']) (fun i => by simp) i]

/-- For a beth fixed point `l`, the `Π₂` formulas true in the universe of elements of `V_l` are true in `V_l`. So a `Σ₂` formula that
is true in `V_l` is true in the universe. -/
theorem realize_of_pi2 [Countable V] (hl : IsBeth l) {φ : L.BoundedFormula Empty n} (hφ : IsPi2 φ) (w : Fin n → seg l)
    (h : φ.Realize Empty.elim fun i => (w i : V)) : φ.Realize Empty.elim w := by
  obtain ⟨m, ι, ψ, hψ, hφψ⟩ := hφ.exists_sigma1
  exact (hφψ _ _).2 fun u hu => hl.realize_of_sigma1 hψ u ((hφψ _ _).1 h _ fun i => congrArg Subtype.val (hu i))

end IsBeth

/-- There are arbitrarily large uncountable regular cardinals. -/
theorem exists_smallCard_mem {α : V} (hα : IsOrd α) : ∃ κ : V, SmallCard κ ∧ α ∈ κ := by
  obtain ⟨k, hk, hαk, -⟩ := exists_add_omega (hα.union isOrd_omega)
  have h1 : omega ⊆ Vs k := fun z hz => ord_mem_Vs hk (hk.1.trans (mem_union.2 (.inr hz)) hαk)
  have h2 : α ⊆ Vs k := fun z hz => ord_mem_Vs hk (hk.1.trans (mem_union.2 (.inl hz)) hαk)
  obtain ⟨κ, hκ, h⟩ := exists_hartogs (Vs k)
  exact ⟨κ, smallCard_hartogs (leC_of_subset h1) (leC_of_subset fun p hp => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hp
    exact opair_mem_Vs hk ha hb) hκ.1 h, (h _).2 ⟨hα, leC_of_subset h2⟩⟩

end ZFC

end SetModel
