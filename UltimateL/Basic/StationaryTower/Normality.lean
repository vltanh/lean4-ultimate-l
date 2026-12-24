module

public import UltimateL.Basic.StationaryTower.WoodinCapturing

/-!
# Normality of the countable stationary sets

A stationary set `a` of countable sets has an element that is the trace on `⋃ a` of a countable set `Y` with strong closure properties
(`IsStat.exists_closed`). It follows that the nonstationary ideal is normal (`IsStat.fodor`): if every element `x` of `a` has the relation `R` to one of its
elements, to one of its finite subsets, or to a natural number, then one `b` has the relation `R` to stationarily many elements of `a`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-- The restriction of a condition of the countable tower to a stationary subset with the same union is a condition. -/
theorem mem_condQ_of_subset {δ a b : V} (hδ : IsLim δ) (ha : a ∈ condQ δ) (hba : b ⊆ a) (hb : IsStat b) : b ∈ condQ δ := by
  obtain ⟨h1, -, h2⟩ := mem_condQ.1 ha
  exact mem_condQ.2 ⟨isTrans_mem_Vs hδ hba h1, hb, fun x hx => h2 x (hba x hx)⟩

theorem Pr.of_subset {a b : V} (hba : b ⊆ a) (h : sUnion b = sUnion a) : Pr b a :=
  ⟨h ▸ Subset.refl _, fun x hx => by rw [inter_eq_left_of (subset_sUnion (hba x hx))]; exact hba x hx⟩

end ZF

section ZFC

variable [IsZFC V]

/-- A countable stationary set has an element that is the trace of a countable set `Y` that contains `P` and the natural numbers and is closed under pairs, components,
the functions in `Y`, and the finite subsets of `V_{κ+1}`. -/
theorem IsStat.exists_closed {a : V} (ha : IsStat a) (hω : ∀ x, x ∈ a → x ≼ᶜ omega) (κ P : V) :
    ∃ Y, Y ≼ᶜ omega ∧ Y ∩ sUnion a ∈ a ∧ omega ⊆ Y ∧ P ∈ Y ∧ (∀ f x, f ∈ Y → x ∈ Y → app f x ∈ Y) ∧ (∀ x y, x ∈ Y → y ∈ Y → opair x y ∈ Y) ∧
      (∀ x, x ∈ Y → pfst x ∈ Y ∧ psnd x ∈ Y) ∧ ∀ s, s ∈ fins Y → s ⊆ Vs (succ κ) → s ∈ Y := by
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  let σ : V := lam (Vs κ) fun z => succ (rk z)
  let u : V := lam (prod (fins (Vs (succ κ))) (Vs (succ κ))) fun q => pfst q ∪ upair (psnd q) (psnd q)
  let t : V := lam omega succ
  let c : V := opair (opair (opair ∅ (Vs κ)) (opair σ u)) (opair (opair t P) a)
  obtain ⟨Λ, g, hΛ, hcΛ, hB⟩ := exists_isAlg_mem c
  have hpar : ∀ {X : V}, IsElem (Vs Λ) g c X → Tools κ X σ u t ∧ P ∈ X ∧ a ∈ X := fun {X} hX => by
    have hsk := isElem_iff.1 hX
    have h0 : c ∈ X := hsk.const
    have h1 : opair (opair ∅ (Vs κ)) (opair σ u) ∈ X := by simpa [c] using hsk.fst hB h0
    have h2 : opair (opair t P) a ∈ X := by simpa [c] using hsk.snd hB h0
    have h3 : opair ∅ (Vs κ) ∈ X := by simpa using hsk.fst hB h1
    have h4 : opair σ u ∈ X := by simpa using hsk.snd hB h1
    have h5 : opair t P ∈ X := by simpa using hsk.fst hB h2
    exact ⟨⟨by simpa using hsk.fst hB h3, by simpa using hsk.snd hB h3, by simpa using hsk.fst hB h4, fun z hz => app_lam hz,
      by simpa using hsk.snd hB h4, fun s x hs hx => by rw [app_lam (opair_mem_prod.2 ⟨hs, hx⟩)]; simp, by simpa using hsk.fst hB h5,
      fun k hk => app_lam hk⟩, by simpa using hsk.snd hB h5, by simpa using hsk.snd hB h2⟩
  have hBB : IsElem (Vs Λ) g c (Vs Λ) := ⟨Subset.refl _, ⟨c, hB.const_mem⟩, hB.opair_mem, fun f hf x hx => Sk.app_mem hB hf hx⟩
  obtain ⟨Y, hY, -, hYω, hYa⟩ := ha.exists_isElem hB hω₁.smallCard (fun x hx => hω₁.sizeLt_iff.2 (hω x hx))
    (hB.trans _ (sUnion_mem_Vs hΛ (hpar hBB).2.2)) (S := upair c c)
    (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hB.const_mem)
    ⟨c, by simp⟩ (fins_leC_omega (singleton_mem_fins (X := upair c c) (by simp)))
  obtain ⟨hT, hP, -⟩ := hpar hY
  have hsk := isElem_iff.1 hY
  refine ⟨Y, hω₁.sizeLt_iff.1 hYω, hYa, hT.omega_sub hΛ hB hY, hP, fun f x hf hx => hsk.app_mem hΛ hB hf hx, hsk.opair,
    fun x hx => ⟨hsk.fst hB hx, hsk.snd hB hx⟩, fun s hs hsV => ?_⟩
  exact hT.fins_mem hΛ hB hY (Y := Y ∩ Vs (succ κ)) (fun z hz => (mem_inter.1 hz).1) (fun z hz => (mem_inter.1 hz).2)
    (mem_fins_of_subset hs fun z hz => mem_inter.2 ⟨fins_subset hs z hz, hsV z hz⟩)

/-- **The normality of the nonstationary ideal on countable sets.** -/
theorem IsStat.fodor {a : V} (ha : IsStat a) (hω : ∀ x, x ∈ a → x ≼ᶜ omega) {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (h : ∀ x, x ∈ a → ∃ b, (b ∈ x ∨ b ∈ (omega : V) ∨ b ∈ fins x) ∧ R b x) :
    ∃ b, IsStat (sep a (R b)) ∧ sUnion (sep a (R b)) = sUnion a := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) := fun hf hg => DP.comp₂ hR hf hg
  by_contra hcon
  obtain ⟨H, -, hH⟩ := exists_fn (R := fun b h => ∀ x, x ∈ a → R b x → ¬ ∀ s, s ∈ fins x → ∀ k, k ∈ (omega : V) → app (app h s) k ∈ sUnion a →
    app (app h s) k ∈ x) (sUnion a ∪ omega ∪ fins (sUnion a)) fun b _ => by
      obtain ⟨F, hF, hF'⟩ := exists_avoid (a := a) (E := R b) (hR' (.const _) (.var 0)) fun h => hcon ⟨b, h⟩
      obtain ⟨h, hh⟩ := exists_fins_enum hF
      refine ⟨h, fun x hx hb hcl => hF' x hx hb fun s hs y hy => ?_⟩
      have hs' := fins_mono (subset_sUnion hx) s hs
      obtain ⟨k, hk, rfl⟩ := (hh s hs').2 y hy
      exact hcl s hs k hk (fins_subset (hF.app_mem hs') _ hy)
  obtain ⟨Y, -, hYa, hωY, hHY, happ, -, -, hfin⟩ := ha.exists_closed hω (rk (sUnion a)) H
  have hU : sUnion a ⊆ Vs (succ (rk (sUnion a))) := fun z hz => (mem_Vs (isOrd_rk _).succ).2 (mem_succ.2 (.inl (rk_mem hz)))
  have hfY : ∀ s, s ∈ fins (Y ∩ sUnion a) → s ∈ Y := fun s hs => hfin s (fins_mono (fun z hz => (mem_inter.1 hz).1) s hs)
    fun z hz => hU z (mem_inter.1 (fins_subset hs z hz)).2
  obtain ⟨b, hb, hbR⟩ := h _ hYa
  have h1 : b ∈ Y ∧ b ∈ sUnion a ∪ omega ∪ fins (sUnion a) := by
    rcases hb with hb | hb | hb
    · exact ⟨(mem_inter.1 hb).1, mem_union.2 (.inl (mem_union.2 (.inl (mem_inter.1 hb).2)))⟩
    · exact ⟨hωY b hb, mem_union.2 (.inl (mem_union.2 (.inr hb)))⟩
    · exact ⟨hfY b hb, mem_union.2 (.inr (fins_mono (fun z hz => (mem_inter.1 hz).2) b hb))⟩
  exact hH b h1.2 _ hYa hbR fun s hs k hk hkU => mem_inter.2
    ⟨happ _ _ (happ _ _ (happ _ _ hHY h1.1) (hfY s hs)) (hωY k hk), hkU⟩

/-- **Fodor's lemma for the countable tower.** -/
theorem exists_condQ_const {δ a : V} (hδ : IsLim δ) (ha : a ∈ condQ δ) {R : V → V → Prop} (hR : DP fun c : Fin 2 → V => R (c 0) (c 1))
    (h : ∀ x, x ∈ a → ∃ b, (b ∈ x ∨ b ∈ (omega : V) ∨ b ∈ fins x) ∧ R b x) :
    ∃ b d, d ∈ condQ δ ∧ d ⊆ a ∧ sUnion d = sUnion a ∧ ∀ x, x ∈ d → R b x := by
  obtain ⟨-, h1, h2⟩ := mem_condQ.1 ha
  obtain ⟨b, h3, h4⟩ := h1.fodor h2 hR h
  have hm : ∀ x, x ∈ sep a (R b) ↔ x ∈ a ∧ R b x := fun x => mem_sep (DP.comp₂ hR (.const _) (.var 0))
  have hsub : sep a (R b) ⊆ a := fun x hx => ((hm x).1 hx).1
  exact ⟨b, _, mem_condQ_of_subset hδ ha hsub h3, hsub, h4, fun x hx => ((hm x).1 hx).2⟩

end ZFC

end SetModel
