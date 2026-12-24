module

public import UltimateL.Basic.Determinacy.UltrapowerModel
public import UltimateL.Basic.SetTheory.WoodinLimit

/-!
# Woodin cardinals with bounded witnesses

`IsWoodinB δ` is the definition of a Woodin cardinal in which the models `N` and the embeddings `j : V_θ → N` belong to `V_δ`.

* `IsWoodinB.isWoodin`: such a cardinal is a Woodin cardinal.
* `EndEmb.FullOn.isWoodinB_iff`: the notion depends on the subsets of the sets of rank below `δ + ω` only. If two models of ZF have the same subsets
  of the sets of rank below a limit ordinal `θ > δ`, then `δ` has the property in both or in none.
* `exists_ultCtx_Vs`, `isWoodinB_witness`: an extender on `V_κ` with the support `V_Λ` that agrees with `A` on `V_Λ` gives, by its ultrapower, a
  witness `θ, N, j` in `V_Θ`.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory, Theorem 5.43.
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- An elementary embedding `j : V_θ → N` in `V_δ` with the critical point `κ` that is `l`-strong for `A`. -/
def HasWitB (δ A κ l : V) : Prop := ∃ θ, θ ∈ δ ∧ ¬ θ ≼ᶜ κ ∧ ∃ N, N ∈ Vs δ ∧ ∃ j, j ∈ Vs δ ∧ IsTrans N ∧ IsElemEmb j (Vs θ) N ∧ IsCrit j κ ∧ l ∈ app j κ ∧
  Vs l ⊆ N ∧ app j (A ∩ Vs κ) ∩ Vs l = A ∩ Vs l

@[defn] protected theorem DP.hasWitB {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => HasWitB (f c) (g c) (h c) (k c) := by unfold HasWitB; prove_def

/-- `δ` is a Woodin cardinal, and the models and the embeddings that show this belong to `V_δ`. -/
def IsWoodinB (δ : V) : Prop := IsInacc δ ∧ ∀ A, A ⊆ Vs δ → ∃ κ, κ ∈ δ ∧ ∀ l, l ∈ δ → HasWitB δ A κ l

@[defn] protected theorem DP.isWoodinB {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsWoodinB (f c) := by unfold IsWoodinB; prove_def

theorem IsWoodinB.isWoodin {δ : V} (h : IsWoodinB δ) : IsWoodin δ :=
  ⟨h.1, fun A hA => let ⟨κ, hκ, h1⟩ := h.2 A hA; ⟨κ, hκ, fun l hl => let ⟨θ, h2, h3, N, _, j, _, h4⟩ := h1 l hl; ⟨θ, h2, h3, N, j, h4⟩⟩⟩

end Defs

theorem UP.isWoodinB : UP.{u} fun _ (c : Fin 1 → _) => IsWoodinB (c 0) := by unfold IsWoodinB HasWitB; prove_up

/-! ### Models with the same subsets of the sets of small rank -/

section Transfer

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U]

/-- The range of `e` contains the subsets of the images of the elements of `R`. -/
def EndEmb.FullOn (e : EndEmb W U) (R : W) : Prop := ∀ w, w ∈ R → ∀ u : U, u ⊆ e w → ∃ w', u = e w'

variable [IsZF W] [IsZF U] {e : EndEmb W U}

omit [IsZF W] [IsZF U] in
theorem EndEmb.Full.fullOn (he : e.Full) (R : W) : e.FullOn R := fun w _ u hu => he w u hu

namespace EndEmb.FullOn

section

variable {R : W} (he : e.FullOn R)

include he

theorem map_power {x : W} (hx : x ∈ R) : e (power x) = power (e x) := e.eq_of fun u => by
  rw [mem_power]
  constructor
  · intro h
    obtain ⟨w, rfl⟩ := he x hx u h
    exact ⟨w, by simpa using h, rfl⟩
  · rintro ⟨w, hw, rfl⟩; simpa using hw

theorem exists_func {f : U} {x y : W} (hxy : prod x y ∈ R) (h : IsFunc f (e x) (e y)) : ∃ w, IsFunc w x y ∧ f = e w := by
  obtain ⟨w, rfl⟩ := he _ hxy f (by simpa using h.1)
  exact ⟨w, by simpa using h, rfl⟩

theorem leC_iff {x y : W} (hxy : prod x y ∈ R) : e x ≼ᶜ e y ↔ x ≼ᶜ y := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨w, -, rfl⟩ := he.exists_func hxy hf.1
    exact ⟨w, by simpa using hf⟩
  · rintro ⟨f, hf⟩; exact ⟨e f, by simpa⟩

end

variable {θ : W} (hθ : IsLim θ) (he : e.FullOn (Vs θ))

include hθ he

theorem sizeLt_iff {x y : W} (hx : x ∈ Vs θ) (hy : y ∈ Vs θ) : SizeLt (e x) (e y) ↔ SizeLt x y := by
  unfold SizeLt; rw [e.exists_mem]
  exact exists_congr fun α => and_congr_right fun hα => he.leC_iff (prod_mem_Vs hθ hx (isTrans_Vs hθ.1 _ hy _ hα))

theorem map_Vs {α : W} (hα : α ∈ θ) : e (Vs α) = Vs (e α) := by
  have h1 : ∀ {β : W}, β ∈ succ α → app (e (lam (succ α) Vs)) (e β) = e (Vs β) := fun hβ => by rw [← e.map_app, app_lam hβ]
  have hO := (hθ.1.mem hα).succ
  have key : ∀ u : U, u ∈ e (succ α) → app (e (lam (succ α) Vs)) u = Vs u := fun u => by
    refine mem_induction (P := fun u => u ∈ e (succ α) → app (e (lam (succ α) Vs)) u = Vs u) (by prove_def) (fun u ih hu => ?_) u
    obtain ⟨β, hβ, rfl⟩ := e.mem_map.1 hu
    rw [h1 hβ, Vs_eq_bigU, Vs_eq_bigU]
    refine e.map_bigU (F' := fun β => power (Vs β)) fun γ hγ => ?_
    have h2 := hO.trans hγ hβ
    have h3 : γ ∈ θ := hθ.1.trans h2 (hθ.2.2 _ hα)
    rw [he.map_power (Vs_mem_Vs hθ h3), ← h1 h2, ih (e γ) (e.mem_iff.2 hγ) (e.mem_iff.2 h2)]
  rw [← h1 (mem_succ.2 (.inr rfl)), key _ (e.mem_iff.2 (mem_succ.2 (.inr rfl)))]

theorem isReg_iff {κ : W} (hκ : κ ∈ θ) : IsReg (e κ) ↔ IsReg κ := by
  have h0 := ord_mem_Vs hθ hκ
  unfold IsReg
  rw [e.isLim_iff, e.forall_mem]
  refine and_congr_right fun _ => forall_congr' fun α => imp_congr_right fun hα => ?_
  constructor
  · intro h f hf
    obtain ⟨β, hβ, h1⟩ := h (e f) (by simpa)
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    exact ⟨β, hβ', fun ξ hξ => by simpa [← EndEmb.map_app] using h1 (e ξ) (by simpa)⟩
  · intro h f hf
    obtain ⟨f, hf', rfl⟩ := he.exists_func (prod_mem_Vs hθ (isTrans_Vs hθ.1 _ h0 _ hα) h0) hf
    obtain ⟨β, hβ, h1⟩ := h f hf'
    exact ⟨e β, by simpa, e.forall_mem.2 fun ξ hξ => by simpa [← EndEmb.map_app] using h1 ξ hξ⟩

theorem isInacc_iff {κ : W} (hκ : κ ∈ θ) : IsInacc (e κ) ↔ IsInacc κ := by
  have h0 := ord_mem_Vs hθ hκ
  unfold IsInacc
  rw [he.isReg_iff hθ hκ, ← e.map_omega, e.mem_iff, e.forall_mem]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun α => imp_congr_right fun hα => ?_
  have h1 := isTrans_Vs hθ.1 _ h0 _ hα
  rw [← he.map_power h1, he.sizeLt_iff hθ (power_mem_Vs hθ h1) h0]

theorem hasWitB_iff {δ A κ l : W} (hδ : δ ∈ θ) (hκ : κ ∈ δ) (hl : l ∈ δ) : HasWitB (e δ) (e A) (e κ) (e l) ↔ HasWitB δ A κ l := by
  have hV : ∀ {α : W}, α ∈ δ → e (Vs α) = Vs (e α) := fun hα => he.map_Vs hθ (hθ.1.trans hα hδ)
  have hel : ∀ {j M N : W}, IsElemEmb (e j) (e M) (e N) ↔ IsElemEmb j M N := fun {j M N} => by
    refine ⟨fun h => ⟨e.isFunc_iff.1 h.1, fun c hc s hs => ?_⟩, e.isElemEmb⟩
    have h1 := h.2 (e c) (by rw [← e.map_Vs_omega]; exact e.mem_iff.2 hc) (e s) (by rw [← e.map_FinSeq]; exact e.mem_iff.2 hs)
    rwa [← e.map_cmp, ← e.map_Sat, ← e.map_Sat, e.mem_iff, e.mem_iff] at h1
  have hp : ∀ {α}, α ∈ δ → (e α ≼ᶜ e κ ↔ α ≼ᶜ κ) := fun hα =>
    he.leC_iff (prod_mem_Vs hθ (ord_mem_Vs hθ (hθ.1.trans hα hδ)) (ord_mem_Vs hθ (hθ.1.trans hκ hδ)))
  have key : ∀ {ϑ N j : W}, ϑ ∈ δ → ((IsTrans (e N) ∧ IsElemEmb (e j) (Vs (e ϑ)) (e N) ∧ IsCrit (e j) (e κ) ∧ e l ∈ app (e j) (e κ) ∧
      Vs (e l) ⊆ e N ∧ app (e j) (e A ∩ Vs (e κ)) ∩ Vs (e l) = e A ∩ Vs (e l)) ↔ IsTrans N ∧ IsElemEmb j (Vs ϑ) N ∧ IsCrit j κ ∧ l ∈ app j κ ∧
      Vs l ⊆ N ∧ app j (A ∩ Vs κ) ∩ Vs l = A ∩ Vs l) := fun {ϑ N j} hϑ => by
    unfold IsCrit
    rw [← hV hϑ, ← hV hκ, ← hV hl, e.isTrans_iff, hel, e.forall_mem, ← e.map_app, e.mem_iff, e.mem_iff, e.subset_iff, ← e.map_inter, ← e.map_app, ← e.map_inter,
      ← e.map_inter, e.eq_iff]
    simp only [← e.map_app, e.eq_iff]
  constructor
  · rintro ⟨ϑ, hϑ, h1, N, hN, j, hj, h2⟩
    rw [← he.map_Vs hθ hδ] at hN hj
    obtain ⟨ϑ, hϑ', rfl⟩ := e.mem_map.1 hϑ
    obtain ⟨N, hN', rfl⟩ := e.mem_map.1 hN
    obtain ⟨j, hj', rfl⟩ := e.mem_map.1 hj
    exact ⟨ϑ, hϑ', fun h => h1 ((hp hϑ').2 h), N, hN', j, hj', (key hϑ').1 h2⟩
  · rintro ⟨ϑ, hϑ, h1, N, hN, j, hj, h2⟩
    refine ⟨e ϑ, e.mem_iff.2 hϑ, fun h => h1 ((hp hϑ).1 h), e N, ?_, e j, ?_, (key hϑ).2 h2⟩ <;> rw [← he.map_Vs hθ hδ] <;> exact e.mem_iff.2 ‹_›

/-- Two models of ZF with the same subsets of the sets of rank below the limit ordinal `θ` have the same Woodin cardinals with bounded witnesses
below `θ`. -/
theorem isWoodinB_iff {δ : W} (hδ : δ ∈ θ) : IsWoodinB (e δ) ↔ IsWoodinB δ := by
  unfold IsWoodinB
  rw [he.isInacc_iff hθ hδ, ← he.map_Vs hθ hδ]
  refine and_congr_right fun _ => ?_
  have key : ∀ A : W, (∃ κ, κ ∈ e δ ∧ ∀ l, l ∈ e δ → HasWitB (e δ) (e A) κ l) ↔ ∃ κ, κ ∈ δ ∧ ∀ l, l ∈ δ → HasWitB δ A κ l := fun A => by
    rw [e.exists_mem]
    refine exists_congr fun κ => and_congr_right fun hκ => ?_
    rw [e.forall_mem]
    exact forall_congr' fun l => imp_congr_right fun hl => he.hasWitB_iff hθ hδ hκ hl
  constructor
  · exact fun h A hA => (key A).1 (h (e A) (e.subset_iff.2 hA))
  · intro h A hA
    obtain ⟨A, rfl⟩ := he _ (Vs_mem_Vs hθ hδ) A hA
    exact (key A).2 (h A (e.subset_iff.1 hA))

end EndEmb.FullOn

end Transfer

/-! ### Witnesses from extenders -/

section ZF

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **Cantor's theorem.** -/
theorem not_power_leC (x : V) : ¬ power x ≼ᶜ x := by
  rintro ⟨f, hf, hinj⟩
  have hD : ∀ a, a ∈ sep x (fun a => ∀ s, s ∈ power x → app f s = a → a ∉ s) ↔ a ∈ x ∧ ∀ s, s ∈ power x → app f s = a → a ∉ s := fun a => mem_sep
  have h1 : sep x (fun a => ∀ s, s ∈ power x → app f s = a → a ∉ s) ∈ power x := mem_power.2 fun a ha => ((hD a).1 ha).1
  have h2 : app f (sep x fun a => ∀ s, s ∈ power x → app f s = a → a ∉ s) ∉ sep x fun a => ∀ s, s ∈ power x → app f s = a → a ∉ s :=
    fun h => ((hD _).1 h).2 _ h1 rfl h
  refine h2 ((hD _).2 ⟨hf.app_mem h1, fun s hs h3 => ?_⟩)
  rwa [hinj s _ hs h1 h3]

/-- The ranks of the elements of a transitive set form an ordinal. -/
theorem IsTrans.exists_rk_eq {N α : V} (hN : IsTrans N) (hα : α ∈ rk N) : ∃ y, y ∈ N ∧ rk y = α := by
  obtain ⟨y, hy, h1⟩ := mem_rk.1 hα
  refine mem_induction (P := fun y => y ∈ N → α ∈ succ (rk y) → ∃ y, y ∈ N ∧ rk y = α) (by prove_def) (fun y ih hy h1 => ?_) y hy h1
  rcases mem_succ.1 h1 with h1 | h1
  · obtain ⟨z, hz, h2⟩ := mem_rk.1 h1
    exact ih z hz (hN y hy z hz) h2
  · exact ⟨y, hy, h1.symm⟩

/-- If every function from `ω` to the limit ordinal `κ` is bounded, `V_κ` is closed under sequences of length `ω`. -/
theorem omCl_Vs_of_bounded {κ : V} (hl : IsLim κ) (hω : omega ∈ κ)
    (h : ∀ f, IsFunc f omega κ → ∃ β, β ∈ κ ∧ ∀ i, i ∈ (omega : V) → app f i ∈ β) : OmCl (Vs κ) := fun s hs => by
  obtain ⟨β, hβ, h1⟩ := h (lam omega fun i => rk (app s i)) ((isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]; exact (SetModel.mem_Vs hl.1).1 (hs.app_mem hi))
  refine isTrans_mem_Vs hl (fun p hp => ?_) (prod_mem_Vs hl (ord_mem_Vs hl hω) (Vs_mem_Vs hl hβ))
  obtain ⟨i, x, hi, -, rfl⟩ := mem_prod.1 (hs.1 p hp)
  have h2 := h1 i hi
  rw [app_lam hi] at h2
  rw [(hs.opair_mem_iff hi).1 hp]
  exact mem_prod.2 ⟨i, _, hi, (SetModel.mem_Vs (hl.1.mem hβ)).2 h2, rfl⟩

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {Θ κ Λ μ l E A : V}

/-- A transitive set of size less than the inaccessible cardinal `Θ` belongs to `V_Θ`. -/
theorem IsInacc.mem_Vs_of_isTrans (hΘ : IsInacc Θ) {N : V} (hN : IsTrans N) (h : SizeLt N Θ) : N ∈ Vs Θ := by
  have hO := hΘ.1.1.1
  refine (SetModel.mem_Vs hO).2 (((isOrd_rk N).mem_or_subset hO).resolve_right fun h1 => ?_)
  obtain ⟨α, hα, h2⟩ := SizeLt.mono (leC_of_surj (F := rk) fun α hα => hN.exists_rk_eq hα) h
  exact hΘ.1.isCard.2 α hα ((leC_of_subset h1).trans h2)

/-- The cardinal successor of an element of an inaccessible cardinal. -/
theorem IsInacc.exists_succCard (hΘ : IsInacc Θ) (hκ : κ ∈ Θ) (hω : omega ⊆ κ) : ∃ μ, μ ∈ Θ ∧ SmallCard μ ∧ κ ∈ μ ∧ ¬ μ ≼ᶜ κ := by
  have hO := hΘ.1.1.1
  obtain ⟨μ, hμ, h1⟩ := SetModel.exists_succCard (leC_of_subset hω)
  refine ⟨μ, (hμ.isOrd.mem_or_subset hO).resolve_right fun h2 => ?_, hμ, (h1 κ).2 ⟨hO.mem hκ, .refl _⟩, fun h2 => ?_⟩
  · obtain ⟨α, hα, h3⟩ := hΘ.2.2 κ hκ
    exact not_power_leC κ (h3.trans ((h1 α).1 (h2 _ hα)).2)
  · exact mem_irrefl μ ((h1 μ).2 ⟨hμ.isOrd, h2⟩)

/-- An extender on `V_κ` with the support `V_Λ` can be applied to `V_μ`. -/
theorem exists_ultCtx_Vs (hΘ : IsLim Θ) (hμ : SmallCard μ) (hμΘ : μ ∈ Θ) (hκμ : κ ∈ μ) (hκ : IsLim κ) (hωκ : omega ∈ κ)
    (hκc : ∀ f, IsFunc f omega κ → ∃ β, β ∈ κ ∧ ∀ i, i ∈ (omega : V) → app f i ∈ β) (hΛ : IsLim Λ) (hκΛ : κ ∈ Λ)
    (hΛc : ∀ f, IsFunc f omega Λ → ∃ β, β ∈ Λ ∧ ∀ i, i ∈ (omega : V) → app f i ∈ β) (hE : IsExtender (Vs Θ) E (power (Vs κ)) (Vs κ) (Vs Λ)) :
    UltCtx (Vs μ) (Vs Θ) E (power (Vs κ)) (Vs κ) (Vs Λ) := by
  have hB := Vs_mem_Vs hμ.1.1 hκμ
  have hBΘ := Vs_mem_Vs hΘ (hΘ.1.trans hκμ hμΘ)
  have hωΘ := ord_mem_Vs hΘ (hΘ.1.trans hωκ (hΘ.1.trans hκμ hμΘ))
  exact {
    mdl := hμ.isMdl
    B_mem := hB
    mem_P := fun X => mem_power.trans ⟨fun h => ⟨isTrans_mem_Vs hμ.1.1 h hB, h⟩, fun h => h.2⟩
    ext := hE
    seqW := fun F hF => isTrans_mem_Vs hΘ hF.1 (prod_mem_Vs hΘ hωΘ (power_mem_Vs hΘ hBΘ))
    funW := fun f _ hf => isTrans_mem_Vs hΘ hf.1 (prod_mem_Vs hΘ hBΘ hBΘ)
    empty_mem := ord_mem_Vs hκ (empty_mem_lim hκ)
    transB := isTrans_Vs hκ.1
    transC := isTrans_Vs hΛ.1
    sub := Vs_mono hκ.1 hΛ.1 (hΛ.1.1 _ hκΛ)
    omB := omCl_Vs_of_bounded hκ hωκ hκc
    omC := omCl_Vs_of_bounded hΛ (hΛ.1.trans hωκ hκΛ) hΛc
    appB := fun u hu i => app_mem_Vs hκ hu
    appC := fun a ha i => app_mem_Vs hΛ ha
    codes := Vs_mem_Vs hκ hωκ
    fullB := fun u hu y _ h => isTrans_mem_Vs hκ h hu
    tcC := fun a ha => ⟨_, Vs_mem_Vs hΛ (hΛ.2.2 _ ((SetModel.mem_Vs hΛ.1).1 ha)), mem_Vs_succ_rk a, isTrans_Vs (isOrd_rk a).succ⟩ }

/-- **Bounded witnesses from an extender.** Let `Θ` be inaccessible and let `E` be an extender on `V_κ` with the support `V_Λ`, where `κ < Λ < Θ`
have uncountable cofinality. If `E(A ∩ V_κ)` agrees with `A` on `V_Λ`, then for `l < Λ` some elementary embedding `j : V_θ → N` in `V_Θ` with the
critical point `κ` is `l`-strong for `A`. -/
theorem isWoodinB_witness (hΘ : IsInacc Θ) (hκ : IsLim κ) (hωκ : omega ∈ κ)
    (hκc : ∀ f, IsFunc f omega κ → ∃ β, β ∈ κ ∧ ∀ i, i ∈ (omega : V) → app f i ∈ β) (hΛ : IsLim Λ) (hκΛ : κ ∈ Λ) (hΛΘ : Λ ∈ Θ)
    (hΛc : ∀ f, IsFunc f omega Λ → ∃ β, β ∈ Λ ∧ ∀ i, i ∈ (omega : V) → app f i ∈ β) (hE : IsExtender (Vs Θ) E (power (Vs κ)) (Vs κ) (Vs Λ))
    (hA : ∀ a, a ∈ Vs Λ → (a ∈ app E (A ∩ Vs κ) ↔ a ∈ A)) (hl : l ∈ Λ) : HasWitB Θ A κ l := by
  have hΘl := hΘ.1.1
  have hκΘ : κ ∈ Θ := hΘl.1.trans hκΛ hΛΘ
  have hωκ' : omega ⊆ κ := hκ.1.1 _ hωκ
  obtain ⟨ρ, hρΘ, hρ, hκρ, hρκ⟩ := hΘ.exists_succCard hκΘ hωκ'
  have hωρ : omega ⊆ ρ := hρ.isOrd.1 _ hρ.2.1
  obtain ⟨μ, hμΘ, hμ, hρμ, -⟩ := hΘ.exists_succCard hρΘ hωρ
  have h := exists_ultCtx_Vs hΘl hμ hμΘ (hμ.isOrd.trans hκρ hρμ) hκ hωκ hκc hΛ hκΛ hΛc hE
  obtain ⟨N₁, v, hU⟩ := h.exists_isUlt
  have hP := h.pEmb hU
  have hρl := hρ.1.1
  have hQ : IsLvl (Vs μ) (Vs ρ) := isLvl_Vs hμ.1.1 hρl hρ.2.1 hρμ
  have hQM := hQ.mem
  have hsub : ∀ {x}, x ∈ Vs ρ → x ∈ Vs μ := fun hx => isTrans_Vs hμ.isOrd _ hQM _ hx
  have hσ : ∀ {x}, x ∈ Vs μ → app (ultEmb (Vs μ) (Vs κ) v) x = iu (Vs κ) v x := fun hx => app_ultEmb hx
  have hmem : ∀ {x y}, x ∈ Vs μ → y ∈ Vs μ → x ∈ y → iu (Vs κ) v x ∈ iu (Vs κ) v y := fun {x y} hx hy hxy =>
    (h.iu_d0 hU (p := fun _ c => c 0 ∈ c 1) (by prove_d0) ![x, y] (forall_vecCons hx (forall_vecCons hy forall_vecEmpty))).2 hxy
  have hNl : IsLvl N₁ (iu (Vs κ) v (Vs ρ)) := h.isLvl_iu hU hQ
  have hj : ∀ {x}, x ∈ Vs ρ → app (lam (Vs ρ) (iu (Vs κ) v)) x = iu (Vs κ) v x := fun hx => app_lam hx
  have hjf : IsFunc (lam (Vs ρ) (iu (Vs κ) v)) (Vs ρ) (iu (Vs κ) v (Vs ρ)) := (isFn_lam _).isFunc fun x hx => by
    rw [app_lam hx]; exact hmem (hsub hx) hQM hx
  have hκV : κ ∈ Vs ρ := ord_mem_Vs hρl hκρ
  have hVκ : Vs κ ∈ Vs ρ := Vs_mem_Vs hρl hκρ
  have hC : ∀ {a}, a ∈ Vs Λ → a ∈ iu (Vs κ) v (Vs κ) := fun ha => h.C_sub_iu hU _ ha
  -- the ordinals in the image of `V_κ` belong to the image of `κ`
  have hord : ∀ {α}, α ∈ Λ → α ∈ iu (Vs κ) v κ := fun {α} hα => by
    have h1 := (h.iu_d0 hU (p := fun _ c => ∀ x, x ∈ c 0 → ((∀ y, y ∈ x → ∀ z, z ∈ y → z ∈ x) ∧ ∀ w, w ∈ x → ∀ y, y ∈ w → ∀ z, z ∈ y → z ∈ w) → x ∈ c 1)
      (by prove_d0) ![Vs κ, κ] (forall_vecCons (hsub hVκ) (forall_vecCons (hsub hκV) forall_vecEmpty))).2 fun x hx h1 => by
        have h2 : IsOrd x := h1
        change x ∈ Vs κ at hx
        rwa [SetModel.mem_Vs hκ.1, rk_ord h2] at hx
    exact h1 α (hC (ord_mem_Vs hΛ hα)) (hΛ.1.mem hα)
  have hN : iu (Vs κ) v (Vs ρ) ∈ Vs Θ := by
    refine hΘ.mem_Vs_of_isTrans hNl.trans (SizeLt.mono (leC_of_surj (x := prod (power (prod (Vs κ) (Vs ρ))) (Vs Λ)) (F := app v) fun x hx => ?_)
      (hΘ.sizeLt_of_mem (prod_mem_Vs hΘl (power_mem_Vs hΘl (prod_mem_Vs hΘl (Vs_mem_Vs hΘl hκΘ) (Vs_mem_Vs hΘl hρΘ))) (Vs_mem_Vs hΘl hΛΘ))))
    obtain ⟨f, -, hf, a, ha, rfl⟩ := h.exists_of_mem_iu hU hQM hx
    exact ⟨_, opair_mem_prod.2 ⟨mem_power.2 hf.1, ha⟩, rfl⟩
  refine ⟨ρ, hρΘ, hρκ, _, hN, lam (Vs ρ) (iu (Vs κ) v), isTrans_mem_Vs hΘl hjf.1 (prod_mem_Vs hΘl (Vs_mem_Vs hΘl hρΘ) hN), hNl.trans, ⟨hjf, fun c hc s hs => ?_⟩,
    ⟨fun α hα => ?_, ?_⟩, ?_, fun x hx => ?_, SetModel.ext fun a => ?_⟩
  · obtain ⟨k, hk, hs'⟩ := mem_FinSeq.1 hs
    have h1 := hP.el _ hQM hQ c hc s (mem_FinSeq.2 ⟨k, hk, hs'.isFn.isFunc fun i hi => hsub (hs'.app_mem hi)⟩) hs
    rw [hσ hQM] at h1
    rw [h1, show cmp (lam (Vs ρ) (iu (Vs κ) v)) s = cmp (ultEmb (Vs μ) (Vs κ) v) s from lam_congr fun i hi => ?_]
    rw [hs'.dom_eq] at hi
    rw [hj (hs'.app_mem hi), hσ (hsub (hs'.app_mem hi))]
  · rw [hj (isTrans_Vs hρl.1 _ hκV _ hα)]; exact h.iu_eq hU (ord_mem_Vs hκ hα)
  · rw [hj hκV]; exact hord hκΛ
  · rw [hj hκV]; exact hord hl
  · exact hNl.trans _ (hmem (hsub hVκ) hQM hVκ) x (hC (isTrans_Vs hΛ.1 _ (Vs_mem_Vs hΛ hl) x hx))
  · have hX : A ∩ Vs κ ∈ Vs ρ := isTrans_mem_Vs hρl (fun z hz => (mem_inter.1 hz).2) hVκ
    rw [hj hX, mem_inter, mem_inter]
    refine and_congr_left fun ha => ?_
    have ha' := isTrans_Vs hΛ.1 _ (Vs_mem_Vs hΛ hl) a ha
    rw [h.mem_iu_iff hU ha' (mem_power.2 fun z hz => (mem_inter.1 hz).2), hA a ha']

end ZFC

end SetModel
