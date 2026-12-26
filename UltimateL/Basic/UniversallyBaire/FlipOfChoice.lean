module

public import UltimateL.Basic.UniversallyBaire.Flip

/-!
# A flip set from a choice function for sets of reals

If a definable function `G` picks an element of each nonempty set of reals, there is a set `S` of reals such that the change of a digit from `0` to `1` always changes the membership in `S`
(`exists_flip_of_pick`). Two reals are equivalent if they differ at finitely many digits. The function `G` picks one real in each class, and `S` is the set of the reals that differ from the
real of their class in an even number of places. This holds in every model of ZF for functions `G` that are definable in the model.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The set of the reals that differ from `z` at finitely many digits. -/
noncomputable def fcl (z : V) : V := sep (Rl V) fun z' => ∃ m, m ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → m ⊆ k → app z' k = app z k

@[defn] protected theorem DT.fcl {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => fcl (f c) := by unfold SetModel.fcl; prove_def

theorem mem_fcl {z z' : V} : z' ∈ fcl z ↔ z' ∈ Rl V ∧ ∃ m, m ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → m ⊆ k → app z' k = app z k := mem_sep

/-- The change of one digit does not change the class. -/
theorem fcl_flp {n z : V} (hn : n ∈ (omega : V)) (hz : IsFunc z omega omega) : fcl (flp n z) = fcl z := by
  have h : ∀ k, k ∈ (omega : V) → succ n ⊆ k → app (flp n z) k = app z k := fun k hk hnk =>
    app_flp_ne (by rwa [hz.dom_eq]) fun h => mem_irrefl n (h ▸ hnk n (mem_succ.2 (.inr rfl)))
  refine SetModel.ext fun z' => ?_
  rw [mem_fcl, mem_fcl]
  refine and_congr_right fun _ => ?_
  constructor <;>
  · rintro ⟨m, hm, h1⟩
    obtain ⟨N, hN, hmN, hnN⟩ := exists_omega_max hm (succ_mem_omega hn)
    refine ⟨N, hN, fun k hk hNk => ?_⟩
    have h2 := h k hk fun x hx => hNk x ((isOrd_of_mem_omega hN).1 _ hnN x hx)
    have h3 := h1 k hk fun x hx => hNk x (hmN x hx)
    rw [h3, h2]

open Classical in
/-- The parity of the number of the places below `k` at which one of `m`, `z` has the digit `0` and the other not. -/
noncomputable def parC (m z k : V) : V := natRec ∅ (fun i r => if app z i = ∅ ↔ app m i = ∅ then r else swp r) k

open Classical in
@[defn] protected theorem DT.parC {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => parC (f c) (g c) (h c) := by
  unfold SetModel.parC
  exact .natRec (by prove_def) (.ite (by prove_def) (by prove_def) (by prove_def)) hh

section

variable {m z : V}

theorem parC_empty : parC m z ∅ = ∅ := by
  classical
  exact natRec_empty (.ite (by prove_def) (by prove_def) (by prove_def))

open Classical in
theorem parC_succ {k : V} (hk : k ∈ (omega : V)) : parC m z (succ k) = if app z k = ∅ ↔ app m k = ∅ then parC m z k else swp (parC m z k) :=
  natRec_succ (H := fun i r => if app z i = ∅ ↔ app m i = ∅ then r else swp r) (.ite (by prove_def) (by prove_def) (by prove_def)) hk

theorem parC_cases {k : V} (hk : k ∈ (omega : V)) : parC m z k = ∅ ∨ parC m z k = succ ∅ := by
  classical
  refine omega_induction (P := fun k => parC m z k = ∅ ∨ parC m z k = succ ∅) (by prove_def) (.inl parC_empty) (fun k hk ih => ?_) hk
  rw [parC_succ hk]
  split
  · exact ih
  · rcases ih with h | h
    · rw [h, swp_empty]; exact .inr rfl
    · rw [h, swp_one]; exact .inl rfl

/-- The parity is constant above the last difference. -/
theorem parC_eq {N k : V} (hN : N ∈ (omega : V)) (hk : k ∈ (omega : V)) (h : ∀ i, i ∈ (omega : V) → N ⊆ i → app z i = app m i) (hNk : N ⊆ k) : parC m z k = parC m z N := by
  classical
  refine omega_induction (P := fun k => N ⊆ k → parC m z k = parC m z N) (by prove_def) (fun h1 => ?_) (fun k hk ih h1 => ?_) hk hNk
  · rw [show N = ∅ from SetModel.ext fun x => iff_of_false (fun hx => notMem_empty x (h1 x hx)) (notMem_empty x)]
  · rcases ((isOrd_of_mem_omega hN).subset_iff (isOrd_of_mem_omega (succ_mem_omega hk))).1 h1 with h2 | rfl
    · have h3 : N ⊆ k := (mem_succ.1 h2).elim (fun h4 => (isOrd_of_mem_omega hk).1 N h4) fun h4 => h4 ▸ Subset.refl N
      rw [parC_succ hk, ite_eq_left (by rw [h k hk h3]), ih h3]
    · rfl

/-- The change of the digit `n` of `z` from `0` to `1` changes the parities above `n`. -/
theorem parC_flp {n k : V} (hz : IsFunc z omega omega) (h0 : app z n = ∅) (hk : k ∈ (omega : V)) :
    (k ⊆ n → parC m (flp n z) k = parC m z k) ∧ (n ∈ k → parC m (flp n z) k = swp (parC m z k)) := by
  classical
  have hne : ∀ i, i ∈ (omega : V) → i ≠ n → app (flp n z) i = app z i := fun i hi h => app_flp_ne (by rwa [hz.dom_eq]) h
  refine omega_induction (P := fun k => (k ⊆ n → parC m (flp n z) k = parC m z k) ∧ (n ∈ k → parC m (flp n z) k = swp (parC m z k))) (by prove_def)
    ⟨fun _ => by rw [parC_empty, parC_empty], fun h => (notMem_empty _ h).elim⟩ (fun k hk ih => ⟨fun h => ?_, fun h => ?_⟩) hk
  · have h1 : k ∈ n := h k (mem_succ.2 (.inr rfl))
    rw [parC_succ hk, parC_succ hk, hne k hk fun h2 => mem_irrefl k (by rwa [← h2] at h1), ih.1 fun x hx => h x (mem_succ.2 (.inl hx))]
  · rcases mem_succ.1 h with h1 | rfl
    · rw [parC_succ hk, parC_succ hk, hne k hk fun h2 => mem_irrefl k (by rwa [← h2] at h1), ih.2 h1]
      split <;> rfl
    · rw [parC_succ hk, parC_succ hk, ih.1 (Subset.refl _), app_flp_self (by rwa [hz.dom_eq]), h0, swp_empty]
      by_cases h1 : app m n = ∅
      · rw [ite_eq_right fun h2 => succ_empty_ne (h2.2 h1), ite_eq_left (iff_of_true rfl h1)]
      · rw [ite_eq_left (iff_of_false succ_empty_ne h1), ite_eq_right fun h2 => h1 (h2.1 rfl), swp_swp]

end

/-- **A definable choice function for the sets of reals gives a flip set.** -/
theorem exists_flip_of_pick {G : V → V} (h : ∀ C, C ⊆ Rl V → (∃ x, x ∈ C) → G C ∈ C) (hG : DT fun c : Fin 1 → V => G (c 0) := by prove_def) :
    ∃ S, S ⊆ Rl V ∧ ∀ n, n ∈ (omega : V) → ∀ z, IsFunc z omega omega → app z n = ∅ → (z ∈ S ↔ flp n z ∉ S) := by
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf => hG.subst (t := fun _ => _) fun _ => hf
  have hS : ∀ z, z ∈ sep (Rl V) (fun z => ∃ N, N ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → N ⊆ k → parC (G (fcl z)) z k = ∅) ↔
      z ∈ Rl V ∧ ∃ N, N ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → N ⊆ k → parC (G (fcl z)) z k = ∅ := fun z => mem_sep
  refine ⟨_, fun z hz => ((hS z).1 hz).1, fun n hn z hz h0 => ?_⟩
  have hz' := isFunc_flp (n := n) hz
  rw [hS, hS, and_iff_right (mem_Rl.2 hz), and_iff_right (mem_Rl.2 hz'), fcl_flp hn hz]
  obtain ⟨-, M, hM, h1⟩ := mem_fcl.1 (h (fcl z) (fun x hx => (mem_fcl.1 hx).1) ⟨z, mem_fcl.2 ⟨mem_Rl.2 hz, ∅, empty_mem_omega, fun _ _ _ => rfl⟩⟩)
  generalize G (fcl z) = m at h1 ⊢
  obtain ⟨N, hN, hMN, hnN⟩ := exists_omega_max hM hn
  have h2 : ∀ i, i ∈ (omega : V) → N ⊆ i → app z i = app m i := fun i hi hNi => (h1 i hi fun x hx => hNi x (hMN x hx)).symm
  have h3 : ∀ i, i ∈ (omega : V) → N ⊆ i → app (flp n z) i = app m i := fun i hi hNi => by
    rw [app_flp_ne (i := i) (n := n) (by rwa [hz.dom_eq]) fun h4 => mem_irrefl i (by have h5 := hNi n hnN; rwa [← h4] at h5), h2 i hi hNi]
  have key : ∀ y, (∀ i, i ∈ (omega : V) → N ⊆ i → app y i = app m i) → ((∃ N, N ∈ (omega : V) ∧ ∀ k, k ∈ (omega : V) → N ⊆ k → parC m y k = ∅) ↔ parC m y N = ∅) := fun y hy => by
    constructor
    · rintro ⟨N', hN', h4⟩
      obtain ⟨k, hk, h5, h6⟩ := exists_omega_max hN' hN
      rw [← parC_eq hN hk hy ((isOrd_of_mem_omega hk).1 N h6)]; exact h4 k hk h5
    · exact fun h4 => ⟨N, hN, fun k hk hNk => by rw [parC_eq hN hk hy hNk, h4]⟩
  rw [key z h2, key _ h3, (parC_flp hz h0 hN).2 hnN]
  rcases parC_cases (m := m) (z := z) hN with h4 | h4
  · rw [h4, swp_empty]; exact iff_of_true rfl succ_empty_ne
  · rw [h4, swp_one]; exact iff_of_false succ_empty_ne (not_not.2 rfl)

end SetModel
