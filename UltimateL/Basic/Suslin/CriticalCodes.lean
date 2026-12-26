module

public import UltimateL.Basic.SetTheory.InnerMeasures
public import UltimateL.Basic.Suslin.CodeParts
public import UltimateL.Basic.Suslin.EvaluatedCodes
public import UltimateL.Basic.Suslin.GoodTreeDefs
public import UltimateL.Basic.Suslin.TraceList

/-!
# Critical nodes of infinitary codes

Let `δ` be an uncountable cardinal.

* `IsCode.exists_isCritNode`: let `i` be a node of an irredundant code that is not in a part of size less than `δ`. Then there is a code with a critical node. The least such node `m` has a set of
  successors that is in no small part, and the least initial segment `T` of this set that is in no small part has the property that its proper initial segments and its single elements are in small
  parts. The least part that contains `T` has size at most `δ` (`IsCode.hlN_leC`), and its collapse with an additional node over `T` is the required code (`IsCdPart.isCritNode_cpN`).
* `EndEmb.exists_isCritNode_of_map`: let the model `W` be a transitive class of a larger model with the same reals and ordinals, and let it contain all subsets of the larger model of its sets of
  size at most `δ`. Then a critical node in the larger model gives one in `W`. The size of the code is absolute because the order of the values of an injection is in `W` (`EndEmb.leC_of_map`).
* `EndEmb.IsLarger.exists_isCritNode`: let `W` be a model of AD with a larger model of AD and DC in which the sets of reals of `W` are Suslin. If some set of reals `B` of `W` is not in the union
  `gdM W` of the good classes, then there is a code in `W` with a critical node for `δ = supNm (gdM W)`. In the larger model `B` has a code. A small part that contains the node for `B` would give
  a code of `B` in `W` on an ordinal below `δ`, and then `B` would be in `gdM W`.

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 11.
-/

@[expose] public section

namespace SetModel

universe u v

section Model

variable {V : Type u} [L.Structure V] [IsZF V] {S l H T Q K δ x i : V}

/-! ### The collapse of a part with an additional node -/

theorem IsCdPart.inter {H' : V} (hH : IsCdPart S l H) (hH' : IsCdPart S l H') : IsCdPart S l (H ∩ H') :=
  ⟨fun z hz => hH.1 z (mem_inter.1 hz).1, fun z hz => mem_inter.2 ⟨hH.2.1 z hz, hH'.2.1 z hz⟩,
    fun i hi j hj => mem_inter.2 ⟨hH.2.2 i (mem_inter.1 hi).1 j hj, hH'.2.2 i (mem_inter.1 hi).2 j hj⟩⟩

/-- The collapse of the part `H` with an additional node over the images of the nodes in `T`. -/
noncomputable def cpN (S H T : V) : V := noC (cpC S H) (col H H) (repl T (col H))

@[defn] protected theorem DT.cpN {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => cpN (f c) (g c) (h c) := by unfold SetModel.cpN; prove_def

namespace IsCdPart

variable (hH : IsCdPart S l H) (h : IsCode S l) (hT : T ⊆ H)

omit hH h in
theorem repl_col_subset (hQ : Q ⊆ H) : repl Q (col H) ⊆ col H H := fun a ha => by
  obtain ⟨j, hj, rfl⟩ := (mem_repl).1 ha
  exact col_mem_col (hQ j hj) (hQ j hj)

include hH h

theorem app_cpN (hi : i ∈ H) : app (cpN S H T) (col H i) = repl (app S i) (col H) := SetModel.ext fun a => by
  rw [cpN, app_noC_old (col_mem_col hi hi), hH.mem_app_cpC h hi, mem_repl]

theorem tru_cpN (hi : i ∈ H) : Tru (cpN S H T) x (col H i) ↔ Tru S x i := by
  rw [cpN, (hH.isCode_cpC h).tru_noC_old (col_mem_col hi hi), hH.tru_cpC h hi]

theorem ird_cpN (hQ : Q ⊆ H) (hi : Ird S Q) : Ird (cpN S H T) (repl Q (col H)) := fun k hk => by
  obtain ⟨j, hj, rfl⟩ := (mem_repl).1 hk
  obtain ⟨x, hx, h1, h2⟩ := hi j hj
  refine ⟨x, hx, (hH.tru_cpN h (hQ j hj)).2 h1, fun a ha h3 h4 => ?_⟩
  obtain ⟨m, hm, rfl⟩ := (mem_repl).1 ha
  exact h2 m hm ((hH.col_mem_iff h (hQ m hm)).1 h3) ((hH.tru_cpN h (hQ m hm)).1 h4)

/-- The images of the nodes in `Q` are contained in a small part of the collapse if and only if the nodes in `Q` are contained in a small part. -/
theorem sml_cpN (hQ : Q ⊆ H) : Sml δ (cpN S H T) (succ (col H H)) (repl Q (col H)) ↔ Sml δ S l Q := by
  constructor
  · rintro ⟨K, hK, h1, h2⟩
    refine ⟨sep H fun j => col H j ∈ K, ⟨fun j hj => hH.1 j ((mem_sep).1 hj).1, fun j hj => ?_, fun i hi j hj => ?_⟩, fun j hj => ?_, h2.mono ?_⟩
    · exact (mem_sep).2 ⟨hH.2.1 j hj, by rw [hH.col_omega hj]; exact hK.2.1 j hj⟩
    · obtain ⟨hi, h3⟩ := (mem_sep).1 hi
      refine (mem_sep).2 ⟨hH.2.2 i hi j hj, hK.2.2 _ h3 _ ?_⟩
      rw [hH.app_cpN h hi]; exact mem_repl_of_mem hj
    · exact (mem_sep).2 ⟨hQ j hj, h1 _ (mem_repl_of_mem hj)⟩
    · exact leC_of (F := col H) (fun j hj => ((mem_sep).1 hj).2) fun a b ha hb => hH.col_inj h ((mem_sep).1 ha).1 ((mem_sep).1 hb).1
  · rintro ⟨K, hK, h1, h2⟩
    have h3 := hK.inter hH
    have h4 : K ∩ H ⊆ H := fun z hz => (mem_inter.1 hz).2
    refine ⟨repl (K ∩ H) (col H), ⟨fun a ha => mem_succ.2 (.inl (repl_col_subset h4 a ha)), fun a ha => ?_, fun a ha b hb => ?_⟩, fun a ha => ?_,
      h2.mono ((repl_leC_of_leC_ord h.isOrd (leC_of_subset h3.1)).trans (leC_of_subset fun z hz => (mem_inter.1 hz).1))⟩
    · rw [← hH.col_omega ha]; exact mem_repl_of_mem (h3.2.1 a ha)
    · obtain ⟨i, hi, rfl⟩ := (mem_repl).1 ha
      rw [hH.app_cpN h (h4 i hi)] at hb
      obtain ⟨j, hj, rfl⟩ := (mem_repl).1 hb
      exact mem_repl_of_mem (h3.2.2 i hi j hj)
    · obtain ⟨j, hj, rfl⟩ := (mem_repl).1 ha
      exact mem_repl_of_mem (mem_inter.2 ⟨h1 j hj, hQ j hj⟩)

include hT

theorem isCode_cpN : IsCode (cpN S H T) (succ (col H H)) := (hH.isCode_cpC h).noC (repl_col_subset hT)

/-- The additional node over a critical set of nodes of an irredundant code is critical. -/
theorem isCritNode_cpN (hδ : H ≼ᶜ δ) (hS : ∀ m, m ∈ l → m ∉ (omega : V) → Ird S (app S m)) (hi : Ird S T) (h1 : ¬ Sml δ S l T) (h2 : ∀ s, s ∈ T → Sml δ S l (T ∩ s))
    (h3 : ∀ s, s ∈ T → Sml δ S l (upair s s)) : IsCritNode δ (cpN S H T) (succ (col H H)) (col H H) := by
  have h0 := (hH.isCode_cpC h).omega_subset
  have hO := hH.isOrd_col h
  have h4 : app (cpN S H T) (col H H) = repl T (col H) := app_noC_last
  refine ⟨hH.isCode_cpN h hT, ?_, mem_succ.2 (.inr rfl), fun h5 => mem_irrefl _ (h0 _ h5), fun m hm hmo => ?_, ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact (succ_leC_square (h0 _ empty_mem_omega) (h0 _ (succ_mem_omega empty_mem_omega))).trans
      ((square_leC_ord hO h0).trans ((leC_col fun _ hi => hH.isOrd h hi).2.trans hδ))
  · rcases mem_succ.1 hm with hm | rfl
    · obtain ⟨i, hi, -, rfl⟩ := mem_col.1 hm
      rw [hH.app_cpN h hi]
      exact hH.ird_cpN h (hH.2.2 i hi) (hS i (hH.1 i hi) fun h5 => hmo ((hH.col_mem_omega_iff h hi).2 h5))
    · rw [h4]; exact hH.ird_cpN h hT hi
  · rw [h4, hH.sml_cpN h hT]; exact h1
  · rw [h4] at hs ⊢
    obtain ⟨j, hj, rfl⟩ := (mem_repl).1 hs
    refine ((hH.sml_cpN h fun z hz => hT z (mem_inter.1 hz).1).2 (h2 j hj)).mono fun a ha => ?_
    obtain ⟨ha, h5⟩ := (mem_sep).1 ha
    obtain ⟨k, hk, rfl⟩ := (mem_repl).1 ha
    exact mem_repl_of_mem (mem_inter.2 ⟨hk, (hH.col_mem_iff h (hT k hk)).1 h5⟩)
  · rw [h4] at hs
    obtain ⟨j, hj, rfl⟩ := (mem_repl).1 hs
    refine ((hH.sml_cpN h fun z hz => ?_).2 (h3 j hj)).mono fun a ha => ?_
    · rcases mem_upair.1 hz with rfl | rfl <;> exact hT _ hj
    · have h5 : a = col H j := (mem_upair.1 ha).elim id id
      rw [h5]; exact mem_repl_of_mem (mem_upair.2 (.inl rfl))

end IsCdPart

/-! ### A critical node -/

/-- The least part that contains a set `T` of nodes has size at most the cardinal `δ`, if the proper initial segments of `T` and its single elements are contained in parts of size less than `δ`. -/
theorem IsCode.hlN_leC (h : IsCode S l) (hδ : IsCard δ) (hω : omega ∈ δ) (hT : T ⊆ l) (h0 : ∃ s, s ∈ T) (h2 : ∀ s, s ∈ T → Sml δ S l (T ∩ s))
    (h3 : ∀ s, s ∈ T → Sml δ S l (upair s s)) : hlN S l T ≼ᶜ δ := by
  have hs : ∀ s, s ∈ T → upair s s ⊆ l := fun s hs z hz => (mem_upair.1 hz).elim (fun h => h ▸ hT s hs) fun h => h ▸ hT s hs
  have hP : IsCdPart S l (bigU T fun s => hlN S l (upair s s)) := by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun i hi j hj => ?_⟩
    · obtain ⟨s, -, hz⟩ := (mem_bigU).1 hz; exact (h.isPart_hlN _).1 z hz
    · obtain ⟨s, hs⟩ := h0; exact (mem_bigU).2 ⟨s, hs, (h.isPart_hlN _).2.1 z hz⟩
    · obtain ⟨s, hs, hi⟩ := (mem_bigU).1 hi; exact (mem_bigU).2 ⟨s, hs, (h.isPart_hlN _).2.2 i hi j hj⟩
  have h4 : ∀ z, z ∈ hlN S l T → lst (fun s => s ∈ T ∧ z ∈ hlN S l (upair s s)) ∈ T ∧ z ∈ hlN S l (upair (lst fun s => s ∈ T ∧ z ∈ hlN S l (upair s s)) (lst fun s => s ∈ T ∧ z ∈ hlN S l (upair s s))) :=
    fun z hz => by
      obtain ⟨s, hs', h5⟩ := (mem_bigU).1 (hlN_subset hP (fun s hs' => (mem_bigU).2 ⟨s, hs', subset_hlN (hs s hs') s (mem_upair.2 (.inl rfl))⟩) z hz)
      exact (lst_spec (P := fun s => s ∈ T ∧ z ∈ hlN S l (upair s s)) (h.isOrd.mem (hT s hs')) ⟨hs', h5⟩).2.1
  refine (leC_of (F := fun z => opair (col T (lst fun s => s ∈ T ∧ z ∈ hlN S l (upair s s)))
    (col (hlN S l (upair (lst fun s => s ∈ T ∧ z ∈ hlN S l (upair s s)) (lst fun s => s ∈ T ∧ z ∈ hlN S l (upair s s)))) z)) (y := prod δ δ) (fun z hz => ?_) fun a b ha hb h5 => ?_).trans
      (square_leC_ord hδ.1 (hδ.1.1 _ hω))
  · obtain ⟨h5, h6⟩ := h4 z hz
    generalize lst (fun s => s ∈ T ∧ z ∈ hlN S l (upair s s)) = s at h5 h6
    refine opair_mem_prod.2 ⟨?_, ?_⟩
    · rw [(h.isOrd.mem (hT s h5)).col_eq_otp]
      exact (hδ.sizeLt_iff_col fun a ha => h.isOrd.mem (hT a (mem_inter.1 ha).1)).1 (h2 s h5).sizeLt
    · exact hδ.1.trans (col_mem_col h6 h6) ((hδ.sizeLt_iff_col fun a ha => h.isOrd.mem ((h.isPart_hlN _).1 a ha)).1 ((sml_iff h (hs s h5)).1 (h3 s h5)))
  · obtain ⟨h6, h7⟩ := h4 a ha
    obtain ⟨h8, h9⟩ := h4 b hb
    generalize lst (fun s => s ∈ T ∧ a ∈ hlN S l (upair s s)) = s at h5 h6 h7
    generalize lst (fun s => s ∈ T ∧ b ∈ hlN S l (upair s s)) = t at h5 h8 h9
    obtain ⟨h10, h11⟩ := opair_inj.1 h5
    obtain rfl := (isExt_of_isOrd fun a ha => h.isOrd.mem (hT a ha)).col_inj h6 h8 h10
    exact (h.isPart_hlN _).col_inj h h7 h9 h11

/-- **A critical node.** If a node of an irredundant code is in no part of size less than the uncountable cardinal `δ`, then there is a code with a critical node. -/
theorem IsCode.exists_isCritNode (h : IsCode S l) (hδ : IsCard δ) (hω : omega ∈ δ) (hS : ∀ m, m ∈ l → m ∉ (omega : V) → Ird S (app S m)) (hi : i ∈ l) (hn : ¬ Sml δ S l (upair i i)) :
    ∃ S' l' i', IsCritNode δ S' l' i' := by
  have hω' : ∀ Q, Q ⊆ (omega : V) → Sml δ S l Q := fun Q hQ => ⟨_, h.isPart_omega, hQ, sizeLt_of_mem hω⟩
  -- the least node that is in no small part
  obtain ⟨m, -, ⟨hm, h1⟩, h2⟩ := (h.isOrd.mem hi).exists_least (P := fun m => m ∈ l ∧ ¬ Sml δ S l (upair m m)) ⟨hi, hn⟩
  have hmo : m ∉ (omega : V) := fun h3 => h1 (hω' _ fun z hz => (mem_upair.1 hz).elim (fun h => h ▸ h3) fun h => h ▸ h3)
  have h3 : ∀ s, s ∈ app S m → Sml δ S l (upair s s) := fun s hs => by_contra fun h4 => h2 s (h.sub m hm s hs) ⟨h.mem_of_mem hm hs, h4⟩
  have h4 : ¬ Sml δ S l (app S m) := fun ⟨K, hK, h5, h6⟩ => h1 ⟨K ∪ upair m m, ⟨fun z hz => (mem_union.1 hz).elim (hK.1 z) fun h7 => (mem_upair.1 h7).elim (fun h => h ▸ hm) fun h => h ▸ hm,
    fun z hz => mem_union.2 (.inl (hK.2.1 z hz)), fun i hi j hj => mem_union.2 (.inl ((mem_union.1 hi).elim (fun h7 => hK.2.2 i h7 j hj) fun h7 => by
      obtain rfl : i = m := (mem_upair.1 h7).elim id id
      exact h5 j hj))⟩, fun z hz => mem_union.2 (.inr hz), hδ.sizeLt_union hω h6 ⟨omega, hω, leC_of (F := fun _ => ∅) (fun _ _ => empty_mem_omega) fun a b ha hb _ =>
        ((mem_upair.1 ha).elim id id).trans ((mem_upair.1 hb).elim id id).symm⟩⟩
  -- the least initial segment of its successors that is in no small part
  obtain ⟨s, -, h5, h6⟩ := (h.isOrd.mem hm).exists_least (P := fun s => ¬ Sml δ S l (app S m ∩ s)) fun h5 => h4 (h5.mono fun z hz => mem_inter.2 ⟨hz, h.sub m hm z hz⟩)
  have h7 : app S m ∩ s ⊆ app S m := fun z hz => (mem_inter.1 hz).1
  have h8 : app S m ∩ s ⊆ l := fun z hz => h.mem_of_mem hm (h7 z hz)
  have h9 : ∀ t, t ∈ app S m ∩ s → Sml δ S l ((app S m ∩ s) ∩ t) := fun t ht => (not_not.1 (h6 t (mem_inter.1 ht).2)).mono fun z hz =>
    mem_inter.2 ⟨h7 z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩
  have h10 : ∀ t, t ∈ app S m ∩ s → Sml δ S l (upair t t) := fun t ht => h3 t (h7 t ht)
  have h11 : ∃ t, t ∈ app S m ∩ s := by
    by_contra h12
    exact h5 (hω' _ fun z hz => (h12 ⟨z, hz⟩).elim)
  exact ⟨_, _, _, (h.isPart_hlN (app S m ∩ s)).isCritNode_cpN h (subset_hlN h8) (h.hlN_leC hδ hω h8 h11 h9 h10) hS ((hS m hm hmo).mono h7) h5 h9 h10⟩

end Model

/-! ### Codes in a submodel that contains the small sets of a larger model -/

section Sub

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {δ : W} (hδ : IsOrd δ) (hω : omega ⊆ δ)
  (hP : ∀ (Y : W) (X : U), Y ≼ᶜ δ → X ⊆ e Y → ∃ X', X' ⊆ Y ∧ X = e X')

include hδ hω hP

/-- An injection of `α` into an ordinal `β` in the larger model gives one in the submodel, because the order of the values is in the submodel. -/
theorem EndEmb.leC_of_map {α β : W} (hα : IsOrd α) (hβ : β ≼ᶜ δ) (h : e α ≼ᶜ e β) : α ≼ᶜ β := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨h1, h2⟩ := hj.isWellOn (e.isOrd_iff.2 hα)
  have h3 : repl (e α) (app j) ⊆ e β := fun z hz => by
    obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hz; exact hj.1.app_mem ha
  obtain ⟨A, hA, h4⟩ := hP β _ hβ h3
  have h3' : sep (prod (e β) (e β)) (fun p => ∃ ξ η, ξ ∈ η ∧ η ∈ e α ∧ p = opair (app j ξ) (app j η)) ⊆ e (prod β β) := by
    rw [e.map_prod]; exact fun p hp => ((mem_sep).1 hp).1
  obtain ⟨R, -, h5⟩ := hP (prod β β) _ ((prod_leC hβ hβ).trans (square_leC_ord hδ hω)) h3'
  rw [h4, h5] at h1 h2
  have h6 : IsWellOn R A := by
    refine ⟨fun x hx y hy z hz h7 h8 => ?_, fun x hx y hy => ?_, fun B hB ⟨b, hb⟩ => ?_⟩
    · have := h1.1 (e x) (e.mem_iff.2 hx) (e y) (e.mem_iff.2 hy) (e z) (e.mem_iff.2 hz)
      simp only [← e.map_opair, e.mem_iff] at this
      exact this h7 h8
    · have := h1.2.1 (e x) (e.mem_iff.2 hx) (e y) (e.mem_iff.2 hy)
      simpa only [← e.map_opair, e.mem_iff, e.eq_iff] using this
    · obtain ⟨x, hx, h7⟩ := h1.2.2 (e B) (e.subset_iff.2 hB) ⟨e b, e.mem_iff.2 hb⟩
      obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
      exact ⟨x, hx', fun y hy h8 => h7 (e y) (e.mem_iff.2 hy) (by rw [← e.map_opair]; exact e.mem_iff.2 h8)⟩
  have h7 : ran (wrk R A) = α := e.eq_iff.1 (by rw [e.map_ran, e.map_wrk_of_isWellOn h6, h2])
  refine (leC_of_bij (F := app (wrk R A)) (fun a ha => ?_) fun a b ha hb => h6.wrk_inj ha hb).trans (leC_of_subset hA)
  exact h6.mem_ran_wrk.1 (h7 ▸ ha)

theorem EndEmb.isCard_map (h : IsCard δ) : IsCard (e δ) := ⟨e.isOrd_iff.2 hδ, fun a ha h1 => by
  obtain ⟨α, hα, rfl⟩ := e.mem_map.1 ha
  exact h.2 α hα (e.leC_of_map hδ hω hP hδ (leC_of_subset (hδ.1 α hα)) h1)⟩

/-- A code of size at most `δ` in the larger model is in the submodel. -/
theorem EndEmb.exists_eq_isCode {l : W} {S : U} (hl : l ≼ᶜ δ) (hS : IsCode S (e l)) : ∃ S', S = e S' ∧ IsCode S' l := by
  obtain ⟨G, -, hG⟩ := hP (prod l l) (sep (e (prod l l)) fun p => psnd p ∈ app S (pfst p)) ((prod_leC hl hl).trans (square_leC_ord hδ hω)) fun p hp => ((mem_sep).1 hp).1
  have h1 : ∀ i j, i ∈ l → j ∈ l → (opair i j ∈ G ↔ e j ∈ app S (e i)) := fun i j hi hj => by
    rw [← e.mem_iff, ← hG, mem_sep, e.mem_iff, and_iff_right (opair_mem_prod.2 ⟨hi, hj⟩), e.map_opair, pfst_opair, psnd_opair]
  have h2 : ∀ i, i ∈ l → e (sep l fun j => opair i j ∈ G) = app S (e i) := fun i hi => e.eq_of fun u => by
    constructor
    · intro hu
      obtain ⟨j, hj, rfl⟩ := e.mem_map.1 (hS.mem_of_mem (e.mem_iff.2 hi) hu)
      exact ⟨j, (mem_sep).2 ⟨hj, (h1 i j hi hj).2 hu⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hj, h3⟩ := (mem_sep).1 hj
      exact (h1 i j hi hj).1 h3
  have h3 : S = e (lam l fun i => sep l fun j => opair i j ∈ G) := by
    refine hS.isFn.ext (e.isFn_iff.2 (isFn_lam _)) fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := e.mem_map.1 ha
    rw [← e.map_app, app_lam hi, h2 i hi]
  exact ⟨_, h3, e.isCode_iff.1 (h3 ▸ hS)⟩

omit [IsZF U] hδ hω hP in
theorem EndEmb.isCdPart_iff [IsZF U] {S l H : W} : IsCdPart (e S) (e l) (e H) ↔ IsCdPart S l H := by
  unfold IsCdPart
  rw [e.subset_iff, ← e.map_omega, e.subset_iff, e.forall_mem]
  simp only [← e.map_app, e.subset_iff]

/-- A set of nodes is contained in a small part in the larger model if and only if it is contained in one in the submodel. -/
theorem EndEmb.sml_iff (h : IsCard δ) {S l Q : W} (hS : IsCode S l) (hl : l ≼ᶜ δ) : Sml (e δ) (e S) (e l) (e Q) ↔ Sml δ S l Q := by
  have h0 := e.isCard_map hδ hω hP h
  constructor
  · rintro ⟨K, hK, h1, h2⟩
    obtain ⟨K, h3, rfl⟩ := hP l K hl hK.1
    exact ⟨K, e.isCdPart_iff.1 hK, e.subset_iff.1 h1, (e.sizeLt_iff_of_ord (fun a ha => hS.isOrd.mem (h3 a ha)) h0).1 h2⟩
  · rintro ⟨K, hK, h1, h2⟩
    exact ⟨e K, e.isCdPart_iff.2 hK, e.subset_iff.2 h1, (e.sizeLt_iff_of_ord (fun a ha => hK.isOrd hS ha) h0).2 h2⟩

/-- A critical node of the larger model is a critical node of a code in the submodel. -/
theorem EndEmb.exists_isCritNode_of_map (h : IsCard δ) (hR : e (Rl W) = Rl U) (hO : ∀ α : U, IsOrd α → ∃ β, e β = α) {S l i : U} (hc : IsCritNode (e δ) S l i) :
    ∃ S' l' i' : W, IsCritNode δ S' l' i' := by
  obtain ⟨l, rfl⟩ := hO l hc.code.isOrd
  obtain ⟨i, hi, rfl⟩ := e.mem_map.1 hc.mem
  have hl : l ≼ᶜ δ := e.leC_of_map hδ hω hP (e.isOrd_iff.1 hc.code.isOrd) (.refl δ) hc.size
  obtain ⟨S, rfl, hS⟩ := e.exists_eq_isCode hδ hω hP hl hc.code
  have h1 : ∀ Q, Sml (e δ) (e S) (e l) (e Q) ↔ Sml δ S l Q := fun Q => e.sml_iff hδ hω hP h hS hl
  refine ⟨S, l, i, hS, hl, hi, fun h2 => hc.notMem (by rw [← e.map_omega]; exact e.mem_iff.2 h2), fun m hm hmo k hk => ?_, fun h2 => hc.large ?_, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨x, hx, h3, h4⟩ := hc.ird (e m) (e.mem_iff.2 hm) (by rw [← e.map_omega, e.mem_iff]; exact hmo) (e k) (by rw [← e.map_app]; exact e.mem_iff.2 hk)
    rw [← hR] at hx
    obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
    refine ⟨x, hx', e.tru_iff.1 h3, fun j hj hjk h5 => h4 (e j) (by rw [← e.map_app]; exact e.mem_iff.2 hj) (e.mem_iff.2 hjk) (e.tru_iff.2 h5)⟩
  · rw [← e.map_app]; exact (h1 _).2 h2
  · rw [← h1, e.map_sep (P' := fun k => k ∈ e s) fun k _ => e.mem_iff, e.map_app]
    exact hc.init _ (by rw [← e.map_app]; exact e.mem_iff.2 hs)
  · rw [← h1, e.map_upair]; exact hc.node _ (by rw [← e.map_app]; exact e.mem_iff.2 hs)

end Sub

/-- **A set of reals that is not in the class of the evaluated codes gives a critical node.** Let `W` be a model of AD with a larger model of AD and DC with the same reals and ordinals, in which all
sets of reals of `W` are Suslin. If some set of reals of `W` is not in the union `gdM W` of the good classes, then a code of `W` has a critical node for the supremum of the lengths of the
prewellorders in `gdM W`. -/
theorem EndEmb.IsLarger.exists_isCritNode {W : Type u} {W' : Type v} [L.Structure W] [L.Structure W'] [IsZF W] [IsZF W'] {e : EndEmb W W'} (he : e.IsLarger) (h : AD W)
    (hD : DCon (power (Rl W))) {B : W} (hB : B ⊆ Rl W) (hn : B ∉ gdM W) : ∃ S l i : W, IsCritNode (supNm (gdM W)) S l i := by
  have hΓ : IsSdPtCl (gdM W) := (h.isGoodCl_gdM hD).1
  have hδ := h.isCard_supNm hΓ
  have hω : omega ∈ supNm (gdM W) := omega_mem_supNm hΓ.toIsPtCl
  have hω' := hδ.1.1 _ hω
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := W)
  obtain ⟨g, hg, hg'⟩ := hθ.isImR (h.supNm_mem_theta hΓ hθ hB hn) (nonempty_iff.2 ⟨_, hω⟩)
  have hP : ∀ (Y : W) (X : W'), Y ≼ᶜ supNm (gdM W) → X ⊆ e Y → ∃ X', X' ⊆ Y ∧ X = e X' := fun Y X hY hX =>
    e.exists_eq_of_subset_of_AD' he.rl he.ad (Subset.refl _) ⟨hδ.1, hg, hg'⟩ hY hX
  generalize hd : supNm (gdM W) = δ at *
  have hδ' := e.isCard_map hδ.1 hω' hP hδ
  have hωe : omega ∈ e δ := by rw [← e.map_omega]; exact e.mem_iff.2 hω
  obtain ⟨S, l, i, hS, hi, h1⟩ := (he.scs B hB).1.exists_code
  have hS' := hS.irr
  refine Exists.elim (hS'.exists_isCritNode hδ' hωe (fun m hm _ k hk => hS.exists_of_mem_irr hm hk) hi fun ⟨H, hH, h2, h3⟩ => hn ?_) fun S₁ ⟨l₁, i₁, hc⟩ =>
    e.exists_isCritNode_of_map hδ.1 hω' hP hδ he.rl he.ord hc
  -- a small part that contains the node gives a code of the set on an ordinal below `δ`
  have hiH : i ∈ H := h2 i (mem_upair.2 (.inl rfl))
  obtain ⟨η, hη, h4⟩ := e.mem_map.1 ((hδ'.sizeLt_iff_col fun a ha => hH.isOrd hS' ha).1 h3)
  have h5 := hH.isCode_cpC hS'
  have h6 := col_mem_col (m := H) hiH hiH
  rw [h4] at h5 h6
  obtain ⟨j, hj, h7⟩ := e.mem_map.1 h6
  obtain ⟨C, h8, hC⟩ := e.exists_eq_isCode hδ.1 hω' hP (leC_of_subset (hδ.1.1 η hη)) h5
  have h9 : cdA C j = B := e.eq_iff.1 (by rw [e.map_cdA he.rl, ← h8, ← h7, hH.cdA_cpC hS' hiH, hS.cdA_irr hi, h1])
  exact h9 ▸ h.cdA_mem_of_supNm hΓ hC (hd.symm ▸ hη) hj

end SetModel
