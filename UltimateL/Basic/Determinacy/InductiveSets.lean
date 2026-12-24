module

public import UltimateL.Basic.SetTheory.Reflection
public import UltimateL.Basic.UniversallyBaire.Trees

/-!
# Inductively defined sets and recursion on the natural numbers

* `exists_inductive_set`: a monotone operator on the subsets of a set has a fixed point `W` with a rank function into the ordinals, for which each element of `W` is obtained
  from elements of `W` of smaller rank.
* `natRec a H n`: the value at `n ∈ ω` of the function with the value `a` at `∅` and the value `H n x` at `n + 1`, where `x` is the value at `n`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **Inductively defined sets.** Let `Φ p X` be monotone in `X`. There are a subset `W` of `S` and a function `r` on `W` to the ordinals such that every `p ∈ W`
satisfies `Φ p X` for the set `X` of the elements of `W` of smaller rank, and every `p ∈ S` with `Φ p W` belongs to `W`. -/
theorem exists_inductive_set (S : V) {Φ : V → V → Prop} (hΦ : DP fun c : Fin 2 → V => Φ (c 0) (c 1)) (hm : ∀ p X Y, X ⊆ Y → Φ p X → Φ p Y) :
    ∃ W r, W ⊆ S ∧ (∀ p, p ∈ W → IsOrd (app r p) ∧ Φ p (sep W fun q => app r q ∈ app r p)) ∧ ∀ p, p ∈ S → Φ p W → p ∈ W := by
  have hΦ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Φ (f c) (g c) := fun hf hg => DP.comp₂ hΦ hf hg
  let F : V → V := recV fun α g => sep S fun p => Φ p (bigU α (app g))
  have hF : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => by prove_def
  have hFm : ∀ α p, p ∈ F α ↔ p ∈ S ∧ Φ p (bigU α F) := fun α p => by
    change p ∈ recV _ α ↔ _
    rw [recV_eq, mem_sep, bigU_congr (F := app (lam α F)) (F' := F) fun y hy => app_lam hy]
  let r : V → V := fun p => lst fun α => p ∈ F α
  have hr : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => r (f c) := fun hf => by prove_def
  let W : V := sep S fun p => ∃ α, IsOrd α ∧ p ∈ F α
  have hW : ∀ p, p ∈ W ↔ p ∈ S ∧ ∃ α, IsOrd α ∧ p ∈ F α := fun p => mem_sep
  have hF1 : ∀ α, IsOrd α → ∀ p, p ∈ F α → p ∈ W := fun α hα p hp => (hW p).2 ⟨((hFm α p).1 hp).1, α, hα, hp⟩
  have hrs : ∀ p, p ∈ W → IsOrd (r p) ∧ p ∈ F (r p) := fun p hp => by
    obtain ⟨-, α, hα, h⟩ := (hW p).1 hp
    exact ⟨(lst_spec (P := fun α => p ∈ F α) hα h).1, (lst_spec (P := fun α => p ∈ F α) hα h).2.1⟩
  refine ⟨W, lam W r, fun p hp => ((hW p).1 hp).1, fun p hp => ?_, fun p hp h => ?_⟩
  · rw [app_lam hp]
    refine ⟨(hrs p hp).1, hm p _ _ (fun q hq => ?_) ((hFm _ p).1 (hrs p hp).2).2⟩
    obtain ⟨β, hβ, hq⟩ := (mem_bigU).1 hq
    have hβ' := (hrs p hp).1.mem hβ
    have hqW := hF1 β hβ' q hq
    refine (mem_sep).2 ⟨hqW, ?_⟩
    rw [app_lam hqW]
    exact (hrs q hqW).1.mem_of_subset_of_mem (hrs p hp).1 (lst_subset (P := fun α => q ∈ F α) hβ' hq) hβ
  · have hO : IsOrd (bigU W fun q => succ (r q)) := isOrd_sUnion fun β hβ => by
      obtain ⟨q, hq, rfl⟩ := (mem_repl).1 hβ
      exact (hrs q hq).1.succ
    refine hF1 _ hO p ((hFm _ p).2 ⟨hp, hm p _ _ (fun q hq => ?_) h⟩)
    exact (mem_bigU).2 ⟨r q, (mem_bigU).2 ⟨q, hq, mem_succ.2 (.inr rfl)⟩, (hrs q hq).2⟩

open Classical in
/-- Recursion on the natural numbers. -/
noncomputable def natRec (a : V) (H : V → V → V) (n : V) : V :=
  recV (fun n g => if n = ∅ then a else H (sUnion n) (app g (sUnion n))) n

open Classical in
@[defn] protected theorem DT.natRec {n : ℕ} {a f : (Fin n → V) → V} {H : (Fin n → V) → V → V → V} (ha : DT a)
    (hH : DT fun c : Fin (n + 2) → V => H (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) (hf : DT f) :
    DT fun c => natRec (a c) (H c) (f c) := by
  have hH' := @DT.closed₂ _ _ _ H hH
  unfold SetModel.natRec; prove_def

section

variable {a : V} {H : V → V → V} (hH : DT fun c : Fin 2 → V => H (c 0) (c 1))
include hH

open Classical in
theorem natRec_empty : natRec a H ∅ = a := by
  have hH' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => H (f c) (g c) :=
    fun hf hg => hH.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  rw [natRec, recV_eq, ite_eq_left rfl]

open Classical in
theorem natRec_succ {n : V} (hn : n ∈ (omega : V)) : natRec a H (succ n) = H n (natRec a H n) := by
  have hH' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => H (f c) (g c) :=
    fun hf hg => hH.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  rw [natRec, recV_eq, ite_eq_right (succ_ne_empty n), sUnion_succ (isOrd_of_mem_omega hn).1, app_lam (by simp)]
  rfl

end

end SetModel
