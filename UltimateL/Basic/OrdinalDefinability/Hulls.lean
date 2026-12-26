module

public import UltimateL.Basic.Determinacy.DependentChoice
public import UltimateL.Basic.OrdinalDefinability.InL

/-!
# Hulls of the size of the reals

Assume that every set is definable from `A`, a real and ordinals, as in `L(A, ℝ)`. Let `N` be a set and `P ⊆ N` an image of the reals. Then there is a set `M` with `P ⊆ M ⊆ N` that is an
image of the reals and satisfies the same formulas as `N` with parameters in `M` (`exists_hull_of_isImR`). The axiom of choice is not used: for a code `c` of a formula, a finite sequence `s` and
a real `r`, the first `y` in the order of `pick ⟨A, r⟩` for which the formula fails in `N` at `s ⌢ y` is a function of `(c, s, r)`, and `M` is the closure of `P` under this function. `exists_real_hull` is
the case where `P` consists of the hereditarily finite sets and the reals.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **Hulls of the size of the reals.** If every set is definable from `A`, a real and ordinals, then each image `P ⊆ N` of the reals is contained in an elementary submodel `M` of `N`
that is an image of the reals. The satisfaction relation is the internal one. -/
theorem exists_hull_of_isImR {A N P : V} (hP : IsImR P) (hA : ∀ x : V, IsODR A x) (hPN : P ⊆ N) :
    ∃ M, P ⊆ M ∧ M ⊆ N ∧ IsImR M ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M → (s ∈ Sat M c ↔ s ∈ Sat N c) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hP.nonempty
  obtain ⟨u, hu, hu'⟩ := hP
  obtain ⟨v, hv, hv'⟩ := isImR_Vs_omega (V := V)
  -- the witness for the code `c` and the sequence `s` that is defined from the real `r`
  obtain ⟨Wit, hWd, hWN, hW⟩ : ∃ Wit : V → V → V → V, (∀ {m : ℕ} {f g h : (Fin m → V) → V}, DT f → DT g → DT h → DT fun c => Wit (f c) (g c) (h c)) ∧
      (∀ c s r, Wit c s r ∈ N) ∧ ∀ c s, (∃ y, y ∈ N ∧ snoc s y ∉ Sat N c) → ∃ r, r ∈ Rl V ∧ snoc s (Wit c s r) ∉ Sat N c := by
    let w : V → V → V → V := fun c s r => pick (opair A r) fun y => y ∈ N ∧ snoc s y ∉ Sat N c
    have hw : ∀ {m : ℕ} {f g h : (Fin m → V) → V}, DT f → DT g → DT h → DT fun c => w (f c) (g c) (h c) := fun hf hg hh => by prove_def
    refine ⟨fun c s r => if w c s r ∈ N then w c s r else a₀, fun hf hg hh => .ite (.mem (hw hf hg hh) (.const _)) (hw hf hg hh) (.const _), fun c s r => ?_, fun c s ⟨y, hy, hy'⟩ => ?_⟩
    · by_cases h : w c s r ∈ N
      · simp [h]
      · simpa [h] using hPN _ ha₀
    · obtain ⟨r, hr, h1⟩ := hA y
      have h2 := (pick_spec (P := opair A r) (𝒜 := fun y => y ∈ N ∧ snoc s y ∉ Sat N c) ⟨y, h1, hy, hy'⟩).1
      have h3 : w c s r ∈ N := h2.1
      exact ⟨r, hr, by simpa [h3] using h2.2⟩
  -- the sequence with the code `x`, for the enumeration `g`
  let sq' : V → V → V := fun g x => lam (tg (evn x)) fun i => app g (row i (odd x))
  let St : V → V → V := fun g x => if tg x = ∅ then app g (odd x) else
    Wit (app v (evn (odd x))) (sq' g (evn (odd (odd x)))) (odd (odd (odd x)))
  have hSt : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DT fun c => St (f c) (g c) := fun hf hg =>
    .ite (by prove_def) (by prove_def) (hWd (by prove_def) (by prove_def) (by prove_def))
  let H : V → V := fun k => natRec u (fun _ g => lam (Rl V) (St g)) k
  have hHd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => H (f c) := fun hf => by prove_def
  have hH0 : H ∅ = u := natRec_empty (by prove_def)
  have hHs : ∀ {k}, k ∈ (omega : V) → H (succ k) = lam (Rl V) (St (H k)) := fun hk => natRec_succ (H := fun _ g => lam (Rl V) (St g)) (by prove_def) hk
  have hHf : ∀ k, k ∈ (omega : V) → IsFunc (H k) (Rl V) N := fun k hk => by
    refine omega_induction (P := fun k => IsFunc (H k) (Rl V) N) (by prove_def) ?_ (fun k hk ih => ?_) hk
    · rw [hH0]; exact hu.isFn.isFunc fun x hx => hPN _ (hu.app_mem hx)
    · rw [hHs hk]
      refine (isFn_lam _).isFunc fun x hx => ?_
      rw [app_lam hx]
      by_cases h : tg x = ∅
      · simpa only [St, ite_eq_left h] using ih.app_mem (odd_mem hx)
      · simpa only [St, ite_eq_right h] using hWN _ _ _
  -- the sets that are enumerated in `k` steps
  let Mk : V → V := fun k => repl (Rl V) (app (H k))
  have hMk : ∀ k z, z ∈ Mk k ↔ ∃ y, y ∈ Rl V ∧ z = app (H k) y := fun k z => mem_repl
  have hMkd : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DT fun c => Mk (f c) := fun hf => by prove_def
  have hsucc : ∀ {k}, k ∈ (omega : V) → Mk k ⊆ Mk (succ k) := fun {k} hk z hz => by
    obtain ⟨y, hy, rfl⟩ := (hMk k z).1 hz
    have h1 := mk_mem empty_mem_omega hy
    refine (hMk _ _).2 ⟨mk ∅ y, h1, ?_⟩
    rw [hHs hk, app_lam h1]
    simp only [St, ite_eq_left (tg_mk empty_mem_omega hy), odd_mk empty_mem_omega hy]
  have hmono : ∀ {k k'}, k ∈ (omega : V) → k' ∈ (omega : V) → k ⊆ k' → Mk k ⊆ Mk k' := fun {k k'} hk hk' => by
    refine omega_induction (P := fun k' => k ⊆ k' → Mk k ⊆ Mk k') (by prove_def) (fun h => ?_) (fun k' hk' ih h => ?_) hk'
    · rw [show k = ∅ from eq_empty_iff.2 fun z hz => notMem_empty z (h z hz)]; exact Subset.refl _
    · rcases (isOrd_of_mem_omega hk').mem_or_subset (isOrd_of_mem_omega hk) with h1 | h1
      · rw [show k = succ k' from Subset.antisymm h fun z hz => by
          rcases mem_succ.1 hz with hz | rfl
          · exact (isOrd_of_mem_omega hk).1 _ h1 _ hz
          · exact h1]
        exact Subset.refl _
      · exact fun z hz => hsucc hk' _ (ih h1 z hz)
  let M : V := sep N fun z => ∃ k, k ∈ (omega : V) ∧ z ∈ Mk k
  have hM : ∀ z, z ∈ M ↔ ∃ k, k ∈ (omega : V) ∧ z ∈ Mk k := fun z => by
    refine (mem_sep).trans (and_iff_right_of_imp ?_)
    rintro ⟨k, hk, h⟩
    obtain ⟨y, hy, rfl⟩ := (hMk k z).1 h
    exact (hHf k hk).app_mem hy
  have hMN : M ⊆ N := fun z hz => ((mem_sep).1 hz).1
  -- a finite sequence is enumerated at some step
  have hfin : ∀ s, s ∈ FinSeq M → ∃ k, k ∈ (omega : V) ∧ s ∈ FinSeq (Mk k) := fun s hs => by
    refine FinSeq_induction (Q := fun s => ∃ k, k ∈ (omega : V) ∧ s ∈ FinSeq (Mk k)) ⟨∅, empty_mem_omega, empty_mem_FinSeq _⟩ (fun s x hx ⟨k, hk, hs⟩ => ?_) hs
    obtain ⟨k', hk', hx⟩ := (hM x).1 hx
    obtain ⟨K, hK, h1, h2⟩ := exists_omega_max hk hk'
    exact ⟨K, hK, snoc_mem_FinSeq (FinSeq_mono (hmono hk hK h1) _ hs) (hmono hk' hK ((isOrd_of_mem_omega hK).1 _ h2) _ hx)⟩
  refine ⟨M, fun z hz => ?_, hMN, ?_, mem_Sat_iff_of_witness hMN fun c hc s hs hy => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hu' z hz
    exact (hM _).2 ⟨∅, empty_mem_omega, (hMk _ _).2 ⟨y, hy, by rw [hH0]⟩⟩
  · refine isImR_of (F := fun y => app (H (tg y)) (odd y)) (fun y hy => ?_) (fun z hz => ?_) (by prove_def)
    · exact (hM _).2 ⟨tg y, tg_mem hy, (hMk _ _).2 ⟨odd y, odd_mem hy, rfl⟩⟩
    · obtain ⟨k, hk, hz⟩ := (hM z).1 hz
      obtain ⟨y, hy, rfl⟩ := (hMk _ _).1 hz
      exact ⟨mk k y, mk_mem hk hy, by rw [tg_mk hk hy, odd_mk hk hy]⟩
  · obtain ⟨r, hr, h1⟩ := hW c s hy
    refine ⟨_, ?_, h1⟩
    obtain ⟨k, hk, hs⟩ := hfin s hs
    obtain ⟨n, hn, hs⟩ := mem_FinSeq.1 hs
    obtain ⟨t, ht, h2⟩ := exists_row_fin (R := fun i x => app (H k) x = app s i) hn (fun i hi => by
      obtain ⟨y, hy, h3⟩ := (hMk _ _).1 (hs.app_mem hi)
      exact ⟨y, hy, h3.symm⟩) (by prove_def)
    obtain ⟨b, hb, rfl⟩ := hv' c hc
    have hq := jn_mem (cstR_mem hn) ht
    have h3 : sq' (H k) (jn (cstR n) t) = s := by
      simp only [sq']
      rw [evn_jn (cstR_mem hn) ht, odd_jn (cstR_mem hn) ht, tg, app_cstR empty_mem_omega]
      exact (isFn_lam n).ext hs.isFn fun i hi => by rw [app_lam hi, h2 i hi]
    have h1ω : succ ∅ ∈ (omega : V) := succ_mem_omega empty_mem_omega
    have hx1 := jn_mem hq hr
    have hx2 := jn_mem hb hx1
    have hx := mk_mem h1ω hx2
    refine (hM _).2 ⟨succ k, succ_mem_omega hk, (hMk _ _).2 ⟨mk (succ ∅) (jn b (jn (jn (cstR n) t) r)), hx, ?_⟩⟩
    rw [hHs hk, app_lam hx]
    have h4 : tg (mk (succ ∅) (jn b (jn (jn (cstR n) t) r))) ≠ ∅ := by
      rw [tg_mk h1ω hx2]; exact succ_ne_empty ∅
    simp only [St, ite_eq_right h4, odd_mk h1ω hx2, evn_jn hb hx1, odd_jn hb hx1, evn_jn hq hr, odd_jn hq hr, h3]

/-- The hull for the sets that contain `V_ω` and the reals, and for the formulas of the language of set theory. -/
theorem exists_real_hull {A N : V} (hA : ∀ x : V, IsODR A x) (hω : Vs omega ⊆ N) (hR : Rl V ⊆ N) :
    ∃ M, M ⊆ N ∧ Vs omega ⊆ M ∧ Rl V ⊆ M ∧ IsImR M ∧ ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) {c : Fin n → V}, (∀ i, c i ∈ M) → (RIn M φ c ↔ RIn N φ c) := by
  obtain ⟨M, h1, h2, h3, h4⟩ := exists_hull_of_isImR (isImR_Vs_omega.union isImR_Rl) hA fun z hz => (mem_union.1 hz).elim (hω z) (hR z)
  exact ⟨M, h2, fun z hz => h1 z (mem_union.2 (.inl hz)), fun z hz => h1 z (mem_union.2 (.inr hz)), h3, fun φ c hc => by
    rw [← sq_mem_Sat φ hc, ← sq_mem_Sat φ fun i => h2 _ (hc i)]; exact h4 _ (code_mem_Vs φ) _ (sq_mem_FinSeq hc)⟩

end SetModel
