module

public import UltimateL.Basic.UniversallyBaire.MeasureSystem

/-!
# The measures of a universally Baire set

Let `δ` be a Woodin cardinal and let `A` be a universally Baire set. `exists_tree_measures`: for every `α ∈ δ` there are `κ` with `α ∈ κ ∈ δ` and a tree `T` whose
projection is contained in `A`, and, if `A` is not empty, a sequence `σ` of ultrafilters on `V_κ` that are closed under intersections of families that are indexed by
elements of `V_κ`, with the following property: a real `x` is in `A` if and only if for some `e : ω → ω` the sequence `σ ∘ e` is countably complete and each `σ (e n)`
contains a subset of the section of `T` at `x ↾ n`.

This is the form without forcing of the theorem in `MeasureSystem.lean`.

## References

* W. H. Woodin, *The Axiom of Determinacy, Forcing Axioms, and the Nonstationary Ideal*, Section 2.2.
* J. R. Steel, *The derived model theorem*, Theorem 4.1.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **The measures of a branch.** The ultrafilters that the restrictions of a branch `g` of `T` over `x` generate are countably complete as a sequence, and each one
contains the section of `T`. -/
theorem StrongEmb.good_of_branch {T x g κ l₀ l μ N j : V} (h : StrongEmb T κ l μ N j) (hl : IsLim l) (hωl : omega ∈ l) (hl₀ : l₀ ∈ l)
    (hx : IsFunc x omega omega) (hg : IsFunc g omega l₀) (hT : ∀ n, n ∈ (omega : V) → opair (rst x n) (rst g n) ∈ T) :
    (∀ n, n ∈ (omega : V) → app (lam (Vs l) (der j (Vs κ))) (rst g n) ∈ cms κ (Vs κ)) ∧
      CC (lam omega fun n => app (lam (Vs l) (der j (Vs κ))) (rst g n)) ∧
        ∀ n, n ∈ (omega : V) → ∃ Z, Z ∈ app (lam (Vs l) (der j (Vs κ))) (rst g n) ∧ ∀ t, t ∈ Z → opair (rst x n) t ∈ T := by
  have hμl := h.card.1.1
  have := h.isZT
  have hsub : ∀ {Z}, Z ⊆ Vs κ → Z ∈ Vs μ := fun hZ => h.mem_of_subset hZ
  have hseq : ∀ {n Y s : V}, n ∈ (omega : V) → Y ∈ l → IsFunc s n Y → s ∈ Vs l := fun hn hY hs =>
    isTrans_mem_Vs hl hs.1 (prod_mem_Vs hl (ord_mem_Vs hl (hl.1.trans hn hωl)) (ord_mem_Vs hl hY))
  have hu : ∀ n, n ∈ (omega : V) → rst g n ∈ Vs l ∧ IsFn (rst g n) n := fun n hn =>
    ⟨hseq hn hl₀ (hg.rst (mem_omega_subset hn)), (hg.rst (mem_omega_subset hn)).isFn⟩
  have hE : ∀ {n}, n ∈ (omega : V) → app (lam (Vs l) (der j (Vs κ))) (rst g n) = der j (Vs κ) (rst g n) := fun hn => app_lam (hu _ hn).1
  have hnκ : ∀ {n}, n ∈ (omega : V) → n ∈ Vs κ := fun hn => ord_mem_Vs h.lim (h.omega_sub _ hn)
  refine ⟨fun n hn => ?_, fun B hB => ?_, fun n hn => ?_⟩
  · rw [hE hn]
    exact mem_cms.2 (h.isCM_der (h.Vs_sub _ (hu n hn).1))
  · by_contra hcon
    have hBn : ∀ n, n ∈ (omega : V) → app B n ⊆ Vs κ ∧ rst g n ∈ app j (app B n) := fun n hn => by
      have h2 := hB n hn
      rw [app_lam hn, hE hn] at h2
      exact mem_der.1 h2
    obtain ⟨r, -, hr, hr'⟩ := exists_ranks (Y := Vs κ) hcon
    have hrμ := hr μ h.card h.Vsκ_mem h.sizeLt_Vsκ
    refine not_descending_from (F := fun n => app (app j (app r n)) (rst g n)) (by prove_def) empty_mem_omega fun n hn _ => ?_
    have hs' := succ_mem_omega hn
    obtain ⟨hZ, huZ⟩ := hBn n hn
    obtain ⟨hZ', huZ'⟩ := hBn _ hs'
    have h1 := (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ s, s ∈ c 0 → ∀ s', s' ∈ c 1 → IsFn s (c 2) → IsFn s' (c 3) →
      (∀ x, x ∈ s → x ∈ s') → app (c 4) s' ∈ app (c 5) s) (by prove_d0) ![app B n, app B (succ n), n, succ n, app r (succ n), app r n]
      (by simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
          exact ⟨hsub hZ, hsub hZ', h.mem_of_mem (hnκ hn), h.mem_of_mem (hnκ hs'), hrμ _ hs', hrμ _ hn, trivial⟩)).2
      (fun s hs s' hs' h2 h3 h4 => hr' _ hn s s' hs hs' (hZ _ hs) (hZ' _ hs') h2 h3 h4)
      (rst g n) huZ (rst g (succ n)) huZ'
      (by change IsFn (rst g n) (app j n); rw [h.app_eq_self (hnκ hn)]; exact (hu n hn).2)
      (by change IsFn (rst g (succ n)) (app j (succ n)); rw [h.app_eq_self (hnκ hs')]; exact (hu _ hs').2)
      (rst_mono fun z hz => mem_succ.2 (.inl hz))
    exact h1
  · have hs := hx.rst (mem_omega_subset hn)
    have hsκ : rst x n ∈ Vs κ := isTrans_mem_Vs h.lim hs.1 (prod_mem_Vs h.lim (hnκ hn) (ord_mem_Vs h.lim h.omega_mem))
    have hsl : rst x n ∈ Vs l := isTrans_mem_Vs hl hs.1 (prod_mem_Vs hl (ord_mem_Vs hl (hl.1.trans hn hωl)) (ord_mem_Vs hl hωl))
    let Z : V := sep (Vs κ) fun c => opair (rst x n) c ∈ T
    have hZ : ∀ {c}, c ∈ Z ↔ c ∈ Vs κ ∧ opair (rst x n) c ∈ T := mem_sep
    have hZκ : Z ⊆ Vs κ := fun c hc => (hZ.1 hc).1
    have hTκ : T ∩ Vs κ ∈ Vs μ := hsub fun z hz => (mem_inter.1 hz).2
    have huT : opair (rst x n) (rst g n) ∈ app j (T ∩ Vs κ) := by
      have h1 : opair (rst x n) (rst g n) ∈ T ∩ Vs l := mem_inter.2 ⟨hT n hn, opair_mem_Vs hl hsl (hu n hn).1⟩
      rw [← h.agree] at h1; exact (mem_inter.1 h1).1
    have h1 := (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => ∀ x, x ∈ c 0 → opair (c 1) x ∈ c 2 → x ∈ c 3) (by prove_d0)
      ![Vs κ, rst x n, T ∩ Vs κ, Z]
      (by simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
          exact ⟨h.Vsκ_mem, h.mem_of_mem hsκ, hTκ, hsub hZκ, trivial⟩)).2 (fun c hc h1 => hZ.2 ⟨hc, (mem_inter.1 h1).1⟩)
      (rst g n) (h.Vs_sub _ (hu n hn).1) (by change opair (app j (rst x n)) (rst g n) ∈ app j _; rw [h.app_eq_self hsκ]; exact huT)
    exact ⟨Z, by rw [hE hn]; exact mem_der.2 ⟨hZκ, h1⟩, fun t ht => (hZ.1 ht).2⟩

/-- **A universally Baire set from countably many measures.** -/
theorem exists_tree_measures {δ α A : V} (hδ : HasStrongEmb δ) (hA : IsUB A) (hα : α ∈ δ) :
    ∃ κ T, α ∈ κ ∧ κ ∈ δ ∧ IsLim κ ∧ omega ∈ κ ∧ IsTreeOn T δ ∧ proj T δ ⊆ A ∧ ((∀ x, x ∉ A) ∨ ∃ σ, IsFunc σ omega (cms κ (Vs κ)) ∧
      ∀ x, x ∈ A → ∃ e, IsFunc e omega omega ∧ CC (lam omega fun n => app σ (app e n)) ∧
        ∀ n, n ∈ (omega : V) → ∃ Z, Z ∈ app σ (app e n) ∧ ∀ t, t ∈ Z → opair (rst x n) t ∈ T) := by
  have hlδ : IsLim δ := hδ.1.1.1
  have hδO := hlδ.1
  obtain ⟨T, hT, hTA, hsys⟩ := exists_countable_system hδ hA
  obtain ⟨κ, hκ, hακ, hemb⟩ := hδ.2 T α hα
  obtain ⟨μ₀, N₀, j₀, h₀⟩ := hemb ∅ (empty_mem_lim hlδ)
  refine ⟨κ, T, hακ, hκ, h₀.lim, h₀.omega_mem, hT, hTA, ?_⟩
  by_cases hAe : ∀ x, x ∉ A
  · exact .inl hAe
  push Not at hAe
  obtain ⟨x₀, hx₀⟩ := hAe
  obtain ⟨S, hS⟩ : ∃ S : V, S = cms κ (Vs κ) := ⟨_, rfl⟩
  have hSV : S ∈ Vs δ := hS ▸ isTrans_mem_Vs hlδ (fun U hU => ((mem_sep).1 hU).1) (power_mem_Vs hlδ (power_mem_Vs hlδ (Vs_mem_Vs hlδ hκ)))
  obtain ⟨s, hsS, hsω, hs⟩ := hsys S (fun x h => CC h ∧ ∀ n, n ∈ (omega : V) → ∃ Z, Z ∈ app h n ∧ ∀ t, t ∈ Z → opair (rst x n) t ∈ T) (by prove_def) hSV
    fun l₀ hl₀ => by
      obtain ⟨l, hl, hl₁, hlr⟩ := hδ.exists_isReg (hδO.union_mem hl₀ hκ)
      have hlO := hδO.mem hl
      have h1 : l₀ ∈ l := (hδO.mem hl₀).mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inl hz)) hl₁
      have h2 : κ ∈ l := h₀.lim.1.mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inr hz)) hl₁
      obtain ⟨μ, N, j, h⟩ := hemb l hl
      refine ⟨lam (Vs l) (der j (Vs κ)), fun x g hx hg hbr => ?_⟩
      obtain ⟨h3, h4, h5⟩ := h.good_of_branch hlr.1 (hlO.trans h₀.omega_mem h2) h1 hx hg hbr
      exact ⟨fun n hn => hS ▸ h3 n hn, h4, fun n hn => by rw [app_lam hn]; exact h5 n hn⟩
  -- an enumeration of the countable set of measures
  obtain ⟨h₁, hh₁, -⟩ := hs x₀ hx₀
  obtain ⟨σ, hσ, hσs, hσ'⟩ := exists_enum_omega (app h₁ ∅) hsω
  refine .inr ⟨σ, hσ.isFunc fun k hk => hS ▸ hsS _ ((hσs k hk).elim id fun h => h ▸ hh₁.app_mem empty_mem_omega), fun x hx => ?_⟩
  obtain ⟨h, hh, hCC, hZ⟩ := hs x hx
  obtain ⟨e, he, he'⟩ := exists_fn (R := fun n k => k ∈ (omega : V) ∧ app σ k = app h n) omega fun n hn => hσ' _ (hh.app_mem hn)
  exact ⟨e, he.isFunc fun n hn => (he' n hn).1, hCC.congr fun n hn => by rw [app_lam hn]; exact (he' n hn).2.symm, fun n hn => (he' n hn).2 ▸ hZ n hn⟩

end SetModel
