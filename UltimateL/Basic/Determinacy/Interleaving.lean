module

public import UltimateL.Basic.Determinacy.InductiveSets

/-!
# Interleaved sequences

* `dbl n`: the double of the number `n`.
* `odi l`: the number `0` for `l = 0`, and `2l - 1` for `l ≠ 0`.
* `exists_interleave`: two definable sequences are the values of one sequence at the even and at the odd numbers.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The double of a number. -/
noncomputable def dbl (k : V) : V := natRec ∅ (fun _ r => succ (succ r)) k

@[defn] protected theorem DT.dbl {f : (Fin n → V) → V} (hf : DT f) : DT fun c => dbl (f c) := by unfold SetModel.dbl; prove_def

theorem dbl_empty : dbl (∅ : V) = ∅ := natRec_empty (by prove_def)

theorem dbl_succ {k : V} (hk : k ∈ (omega : V)) : dbl (succ k) = succ (succ (dbl k)) := natRec_succ (H := fun _ r => succ (succ r)) (by prove_def) hk

theorem dbl_mem {k : V} (hk : k ∈ (omega : V)) : dbl k ∈ (omega : V) :=
  omega_induction (P := fun k => dbl k ∈ (omega : V)) (by prove_def) (by rw [dbl_empty]; exact empty_mem_omega)
    (fun k hk ih => by rw [dbl_succ hk]; exact succ_mem_omega (succ_mem_omega ih)) hk

/-- `m < k` implies `2m + 1 < 2k`. -/
theorem dbl_lt {k : V} (hk : k ∈ (omega : V)) : ∀ m, m ∈ k → succ (dbl m) ∈ dbl k :=
  omega_induction (P := fun k => ∀ m, m ∈ k → succ (dbl m) ∈ dbl k) (by prove_def) (fun m hm => (notMem_empty m hm).elim)
    (fun k hk ih m hm => by
      rw [dbl_succ hk]
      rcases mem_succ.1 hm with h1 | rfl
      · exact mem_succ.2 (.inl (mem_succ.2 (.inl (ih m h1))))
      · exact mem_succ.2 (.inr rfl)) hk

theorem dbl_lt' {k m : V} (hk : k ∈ (omega : V)) (hm : m ∈ k) : dbl m ∈ dbl k :=
  (isOrd_of_mem_omega (dbl_mem hk)).1 _ (dbl_lt hk m hm) _ (mem_succ.2 (.inr rfl))

theorem dbl_inj {k m : V} (hk : k ∈ (omega : V)) (hm : m ∈ (omega : V)) (h : dbl k = dbl m) : k = m := by
  rcases (isOrd_of_mem_omega hk).trichotomy (isOrd_of_mem_omega hm) with h1 | h1 | h1
  · exact (mem_irrefl _ (h ▸ dbl_lt' hm h1)).elim
  · exact h1
  · exact (mem_irrefl _ (h ▸ dbl_lt' hk h1)).elim

theorem dbl_ne {k m : V} (hk : k ∈ (omega : V)) (hm : m ∈ (omega : V)) : dbl k ≠ succ (dbl m) := fun h => by
  rcases (isOrd_of_mem_omega hk).trichotomy (isOrd_of_mem_omega hm) with h1 | rfl | h1
  · have h2 := dbl_lt' hm h1
    rw [h] at h2
    exact mem_irrefl _ ((isOrd_of_mem_omega (dbl_mem hm)).1 _ h2 _ (mem_succ.2 (.inr rfl)))
  · exact mem_irrefl (dbl k) (by have : dbl k ∈ succ (dbl k) := mem_succ.2 (.inr rfl); rwa [← h] at this)
  · have h2 := dbl_lt hk m h1
    rw [h] at h2
    exact mem_irrefl _ h2

theorem dbl_cases {m : V} (hm : m ∈ (omega : V)) : ∃ k, k ∈ (omega : V) ∧ (m = dbl k ∨ m = succ (dbl k)) :=
  omega_induction (P := fun m => ∃ k, k ∈ (omega : V) ∧ (m = dbl k ∨ m = succ (dbl k))) (by prove_def) ⟨∅, empty_mem_omega, .inl dbl_empty.symm⟩
    (fun m _ ⟨k, hk, h⟩ => by
      rcases h with rfl | rfl
      · exact ⟨k, hk, .inr rfl⟩
      · exact ⟨succ k, succ_mem_omega hk, .inl (dbl_succ hk).symm⟩) hm

/-- The number `0` for `l = 0`, and `2l - 1` for `l ≠ 0`. -/
noncomputable def odi (l : V) : V := natRec ∅ (fun m _ => succ (dbl m)) l

@[defn] protected theorem DT.odi {f : (Fin n → V) → V} (hf : DT f) : DT fun c => odi (f c) := by unfold SetModel.odi; prove_def

theorem odi_empty : odi (∅ : V) = ∅ := natRec_empty (by prove_def)

theorem odi_succ {k : V} (hk : k ∈ (omega : V)) : odi (succ k) = succ (dbl k) := natRec_succ (H := fun m _ => succ (dbl m)) (by prove_def) hk

/-- Two definable sequences are interleaved in one sequence. -/
theorem exists_interleave (F G : V → V) (hF : DT fun c : Fin 1 → V => F (c 0)) (hG : DT fun c : Fin 1 → V => G (c 0)) :
    ∃ q : V, ∀ k, k ∈ (omega : V) → app q (dbl k) = F k ∧ app q (succ (dbl k)) = G k := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf => hG.subst (t := fun _ => _) fun _ => hf
  obtain ⟨q, -, hq⟩ := exists_fn_of_unique (R := fun m y => ∀ k, k ∈ (omega : V) → (m = dbl k → y = F k) ∧ (m = succ (dbl k) → y = G k)) (omega : V) (fun m hm => by
    obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hm
    · exact ⟨F k, fun k' hk' => ⟨fun h => by rw [dbl_inj hk hk' h], fun h => (dbl_ne hk hk' h).elim⟩⟩
    · exact ⟨G k, fun k' hk' => ⟨fun h => (dbl_ne hk' hk h.symm).elim, fun h => by rw [dbl_inj hk hk' (succ_inj h)]⟩⟩) (fun m hm y z hy hz => by
    obtain ⟨k, hk, h | h⟩ := dbl_cases hm
    · rw [(hy k hk).1 h, (hz k hk).1 h]
    · rw [(hy k hk).2 h, (hz k hk).2 h]) (by prove_def)
  exact ⟨q, fun k hk => ⟨(hq _ (dbl_mem hk) k hk).1 rfl, (hq _ (succ_mem_omega (dbl_mem hk)) k hk).2 rfl⟩⟩

end SetModel
