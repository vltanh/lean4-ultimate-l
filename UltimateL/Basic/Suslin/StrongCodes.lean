module

public import UltimateL.Basic.Suslin.CodeClasses
public import UltimateL.Basic.Suslin.ConeGame
public import UltimateL.Basic.Suslin.LargerModel
public import UltimateL.Basic.Suslin.LocalConditions
public import UltimateL.Basic.Suslin.SecondPeriodicity
public import UltimateL.Basic.Suslin.SuslinDescent

/-!
# Suslin representations from infinitary codes

Let `app S α`, for `α ∈ ρ`, be codes with the nodes `app R α` and the indexings `app I α` of the classes of their nodes at a real.

* `ixC`, `VlC`, `NrC`, `MmC`: the number of a node at a real `x`, and relations between numbers.
* `QsC S L R I x w a i b`: the questions about a sequence `w` of pairs `⟨⟨αᵢ, ξᵢ⟩, uᵢ⟩`, where `uᵢ` is a number of a node of the code with the tag `αᵢ` at the real `x`.
* `RlC a i y`: the real `y` is described by the list `a` of answers at the tag of the `i`-th term.
* `IsCodeSys.tru_of_rlC`: if `w` contains the numbers of all nodes of a code, then the root of this code is true at each real that is described by the answers. `IsCodeSys.rlC_of_tru` is a converse for
  the reals computed from `x`, if `w` contains the numbers of the atoms and of witnesses for the nodes that are not true.
* `uuC κ c ρ L I`: the set of the moves, pairs of a tag and an ordinal of the ultrapower by the cone filter. `bbC κ c ρ S L R I`: the finite sequences of moves with a positive answer in the ultrapower;
  `asR (bbC κ c ρ S L R I) p` lists the answers for the sequence `p` of moves (`app_asR_bbC`).
* `IsCodeSys.not_wins_second`: in the game with these moves in which the first player has to produce a list of answers that describe only elements of the union `ddC ρ S R` of the sets with the given
  codes, the second player has no winning strategy.
* `EndEmb.SusOfCodes`: a set of reals of a submodel that is a union of sets with codes in the larger model is Suslin in the submodel, with a bound for the ordinal of the tree. This is a
  proposition; the theorems that use it take it as a hypothesis.

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 11.
-/

@[expose] public section

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Relations between the classes of nodes at a real -/

/-- The number at the real `x` of the node `j` of the code with the index `α`, for the sequence `I` of indexings. -/
noncomputable def ixC (I α x j : V) : V := app (app I α) (opair x j)

@[defn] protected theorem DT.ixC {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DT fun c => ixC (f c) (g c) (h c) (k c) := by
  unfold SetModel.ixC; prove_def

/-- The number `u` belongs to a node of the code `app S α` that is true at `z`. -/
def VlC (S L I x α u z : V) : Prop := ∃ j, j ∈ app L α ∧ ixC I α x j = u ∧ Tru (app S α) z j

/-- The number `u` belongs to a node of the code `app S α` that is not an atom. -/
def NrC (L I x α u : V) : Prop := ∃ j, j ∈ app L α ∧ j ∉ (omega : V) ∧ ixC I α x j = u

/-- The number `u` belongs to a node `j`, not an atom, of the code `app S α`, and `v` belongs to a node with the trace of a successor of `j`. -/
def MmC (S L I x α u v : V) : Prop := ∃ j a b, (j ∈ app L α ∧ j ∉ (omega : V) ∧ ixC I α x j = u) ∧ a ∈ app (app S α) j ∧ (b ∈ app L α ∧ ixC I α x b = v) ∧
  trN (app S α) x a = trN (app S α) x b

/-- The tag of the `i`-th term of the sequence `w` of pairs `⟨⟨α, ξ⟩, u⟩`. -/
noncomputable def tgC (w i : V) : V := pfst (pfst (app w i))

@[defn] protected theorem DP.vlC {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => VlC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.VlC; prove_def

@[defn] protected theorem DP.nrC {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => NrC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.NrC; prove_def

@[defn] protected theorem DP.mmC {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => MmC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.MmC; prove_def

@[defn] protected theorem DT.tgC {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => tgC (f c) (g c) := by unfold SetModel.tgC; prove_def

/-- The first `k` truth values of the real `G`, where `b` is a code of them, are realized at the terms of `w` with the tag of the `i`-th term, by one real computed from `x`. -/
def CnC (S L I x w i b : V) : Prop := ∃ G k, G ∈ Rl V ∧ k ∈ (omega : V) ∧ b = encn G k ∧ ∃ z, z ∈ sgR x ∧
  ∀ j, j ∈ k → tgC w j = tgC w i → (app G j = succ ∅ ↔ VlC S L I x (tgC w j) (psnd (app w j)) z)

@[defn] protected theorem DP.cnC {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => CnC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.CnC; prove_def

/-- The questions about the sequence `w` of pairs `⟨⟨αᵢ, ξᵢ⟩, uᵢ⟩` at the real `x`: do the terms `i` and `b` have the same tag; is `uᵢ` the number of the atom `b`; is it the number of the root; does
it belong to a node that is not an atom; does it belong to a node with a successor that has the trace of `u_b`; is the pattern `b` of truth values consistent. -/
def QsC (S L R I x w a i b : V) : Prop := (a = num 0 ∧ tgC w i = tgC w b) ∨ (a = num 1 ∧ psnd (app w i) = ixC I (tgC w i) x b) ∨
  (a = num 2 ∧ psnd (app w i) = ixC I (tgC w i) x (app R (tgC w i))) ∨ (a = num 3 ∧ NrC L I x (tgC w i) (psnd (app w i))) ∨
    (a = num 4 ∧ tgC w i = tgC w b ∧ MmC S L I x (tgC w i) (psnd (app w i)) (psnd (app w b))) ∨ (a = num 5 ∧ CnC S L I x w i b)

@[defn] protected theorem DP.qsC {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇)
    (h₈ : DT f₈) (h₉ : DT f₉) : DP fun c => QsC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) (f₉ c) := by unfold SetModel.QsC; prove_def

/-- The conditions with the number `t` for the reals `G`, `h`, `h'` to show that `y` is described by the list `a` of answers at the tag of the `i`-th term: the pattern `G` of truth values is
consistent, a term that is not an atom and has the value `0` has a successor `h(t)` with the value `1`, the atom `t` occurs as the term `h'(t)` with the value that `y` requires, and the `i`-th term is
the root and has the value `1`. -/
def RwC (a i y G h h' t : V) : Prop := app a (pr (num 5) (pr i (encn G t))) = succ ∅ ∧
  (app a (pr (num 0) (pr i t)) = succ ∅ → app a (pr (num 3) (pr t ∅)) = succ ∅ → app G t ≠ succ ∅ → app a (pr (num 4) (pr t (app h t))) = succ ∅ ∧ app G (app h t) = succ ∅) ∧
    (app a (pr (num 0) (pr i (app h' t))) = succ ∅ ∧ app a (pr (num 1) (pr (app h' t) t)) = succ ∅ ∧ (app G (app h' t) = succ ∅ ↔ Atm y t)) ∧
      app a (pr (num 2) (pr i ∅)) = succ ∅ ∧ app G i = succ ∅

@[defn] protected theorem DP.rwC {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => RwC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.RwC; prove_def

/-- The real `y` is described by the list `a` of answers at the tag of the `i`-th term. -/
def RlC (a i y : V) : Prop := ∃ G h h', G ∈ Rl V ∧ h ∈ Rl V ∧ h' ∈ Rl V ∧ ∀ t, t ∈ (omega : V) → RwC a i y G h h' t

@[defn] protected theorem DP.rlC {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => RlC (f c) (g c) (h c) := by unfold SetModel.RlC; prove_def

/-- The codes `app S α` on the ordinals `app L α` with the nodes `app R α` and the indexings `app I α`, for `α ∈ ρ`. -/
def IsCodeSys (κ ρ S L R g I : V) : Prop := ∀ α, α ∈ ρ → IsCode (app S α) (app L α) ∧ app R α ∈ app L α ∧ IsIndexing κ (app S α) (app L α) (app g α) (app I α)

@[defn] protected theorem DP.isCodeSys {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => IsCodeSys (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.IsCodeSys; prove_def

/-- A function on `ω` that chooses witnesses in `ω`. -/
theorem exists_least_fn {P : V → V → Prop} (h : ∀ t, t ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ P t m) (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    ∃ f, f ∈ Rl V ∧ ∀ t, t ∈ (omega : V) → P t (app f t) := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hP hf hg
  obtain ⟨f, hf, h1⟩ := exists_fn_ord (R := fun t m => m ∈ (omega : V) ∧ P t m) (omega : V) (fun t ht => by
    obtain ⟨m, hm, h1⟩ := h t ht; exact ⟨m, isOrd_of_mem_omega hm, hm, h1⟩) (by prove_def)
  exact ⟨f, mem_Rl.2 (hf.isFunc fun t ht => (h1 t ht).2.1.1), fun t ht => (h1 t ht).2.1.2⟩

section Real

variable {κ ρ S L R g I x y z w α u j k a i G h h' : V}

theorem trN_eq_iff {S x i j : V} : trN S x i = trN S x j ↔ ∀ z, z ∈ sgR x → (Tru S z i ↔ Tru S z j) := by
  constructor
  · intro h z hz
    have h1 : z ∈ trN S x i ↔ z ∈ trN S x j := by rw [h]
    rwa [mem_trN, mem_trN, and_iff_right hz, and_iff_right hz] at h1
  · intro h
    exact SetModel.ext fun z => by rw [mem_trN, mem_trN]; exact and_congr_right (h z)

variable (hS : IsCodeSys κ ρ S L R g I) (hα : α ∈ ρ) (hx : x ∈ Rl V)

include hS hα hx

/-- The truth values of a number at the reals computed from `x` are those of each node with this number. -/
theorem IsCodeSys.vlC_iff (hj : j ∈ app L α) (hz : z ∈ sgR x) : VlC S L I x α (ixC I α x j) z ↔ Tru (app S α) z j := by
  obtain ⟨-, -, h1⟩ := hS α hα
  refine ⟨fun ⟨k, hk, h2, h3⟩ => ?_, fun h2 => ⟨j, hj, rfl, h2⟩⟩
  exact ((trN_eq_iff.1 (opair_inj.1 (h1.cls x k j hx hk hj h2)).1) z hz).1 h3

theorem IsCodeSys.vlC_iff_of_trN {b : V} (hj : j ∈ app L α) (hb : b ∈ app L α) (h : trN (app S α) x j = trN (app S α) x b) (hz : z ∈ sgR x) :
    VlC S L I x α (ixC I α x j) z ↔ VlC S L I x α (ixC I α x b) z := by
  rw [hS.vlC_iff hα hx hj hz, hS.vlC_iff hα hx hb hz]; exact trN_eq_iff.1 h z hz

omit hS hα hx in
/-- The answers to consistent patterns. -/
theorem cnC_encn {t : V} (hG : G ∈ Rl V) (ht : t ∈ (omega : V)) : CnC S L I x w i (encn G t) ↔ ∃ z, z ∈ sgR x ∧
    ∀ j, j ∈ t → tgC w j = tgC w i → (app G j = succ ∅ ↔ VlC S L I x (tgC w j) (psnd (app w j)) z) := by
  constructor
  · rintro ⟨G', k, hG', hk, h, z, hz, h1⟩
    obtain ⟨rfl, h2⟩ := encn_inj hG hG' ht hk h
    refine ⟨z, hz, fun j hj => ?_⟩
    rw [← (mem_Rl.1 hG).app_rst (mem_omega_subset ht) hj, h2, (mem_Rl.1 hG').app_rst (mem_omega_subset ht) hj]
    exact h1 j hj
  · rintro ⟨z, hz, h⟩; exact ⟨G, t, hG, ht, rfl, z, hz, h⟩

omit hS hα hx in
theorem qsC_iff {k : ℕ} {R b : V} : QsC S L R I x w (num k) i b ↔ (k = 0 ∧ tgC w i = tgC w b) ∨ (k = 1 ∧ psnd (app w i) = ixC I (tgC w i) x b) ∨
    (k = 2 ∧ psnd (app w i) = ixC I (tgC w i) x (app R (tgC w i))) ∨ (k = 3 ∧ NrC L I x (tgC w i) (psnd (app w i))) ∨
      (k = 4 ∧ tgC w i = tgC w b ∧ MmC S L I x (tgC w i) (psnd (app w i)) (psnd (app w b))) ∨ (k = 5 ∧ CnC S L I x w i b) := by
  simp only [QsC, num_eq_iff]

omit hα in
/-- **Only elements are described.** Let `a` list the answers for the sequence `w` at `x`, and suppose that the numbers of all nodes of the code with the tag of the `i`-th term occur with this tag.
If `y` is described by `a` at the tag of the `i`-th term, then the root of this code is true at `y`. -/
theorem IsCodeSys.tru_of_rlC (ha : ∀ k i b, k ∈ (omega : V) → i ∈ (omega : V) → b ∈ (omega : V) → (app a (pr k (pr i b)) = succ ∅ ↔ QsC S L R I x w k i b)) (hi : i ∈ (omega : V))
    (hα : tgC w i ∈ ρ) (hw : ∀ j, j ∈ app L (tgC w i) → ∃ m, m ∈ (omega : V) ∧ tgC w m = tgC w i ∧ psnd (app w m) = ixC I (tgC w i) x j) (h : RlC a i y) :
    Tru (app S (tgC w i)) y (app R (tgC w i)) := by
  obtain ⟨G, h, h', hG, hh, hh', h1⟩ := h
  obtain ⟨hC, hR, hI⟩ := hS _ hα
  have ho := empty_mem_omega (V := V)
  have hhm : ∀ t, t ∈ (omega : V) → app h t ∈ (omega : V) := fun t ht => (mem_Rl.1 hh).app_mem ht
  have hhm' : ∀ t, t ∈ (omega : V) → app h' t ∈ (omega : V) := fun t ht => (mem_Rl.1 hh').app_mem ht
  have hq : ∀ (k : ℕ) {i b : V}, i ∈ (omega : V) → b ∈ (omega : V) → (app a (pr (num k) (pr i b)) = succ ∅ ↔ QsC S L R I x w (num k) i b) := fun k _ _ hi hb => ha _ _ _ (num_mem_omega k) hi hb
  -- two terms are realized by one real computed from `x`
  have key : ∀ m m', m ∈ (omega : V) → m' ∈ (omega : V) → tgC w m = tgC w i → tgC w m' = tgC w i → ∃ z, z ∈ sgR x ∧
      (app G m = succ ∅ ↔ VlC S L I x (tgC w i) (psnd (app w m)) z) ∧ (app G m' = succ ∅ ↔ VlC S L I x (tgC w i) (psnd (app w m')) z) := fun m m' hm hm' h2 h3 => by
    obtain ⟨N, hN, h4, h5⟩ := exists_omega_max (succ_mem_omega hm) hm'
    have h6 := (hq 5 hi (encn_mem hG hN)).1 (h1 N hN).1
    rw [qsC_iff] at h6
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and, Nat.reduceEqDiff, true_and, false_or, cnC_encn hG hN] at h6
    obtain ⟨z, hz, h7⟩ := h6
    have h8 := h7 m (h4 m (mem_succ.2 (.inr rfl))) h2
    have h9 := h7 m' h5 h3
    rw [h2] at h8; rw [h3] at h9
    exact ⟨z, hz, h8, h9⟩
  have hroot : psnd (app w i) = ixC I (tgC w i) x (app R (tgC w i)) ∧ app G i = succ ∅ := by
    obtain ⟨-, -, -, h2, h3⟩ := h1 ∅ ho
    rw [hq 2 hi ho, qsC_iff] at h2
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and, Nat.reduceEqDiff, true_and, false_or, or_false] at h2
    exact ⟨h2, h3⟩
  have main : ∀ j, j ∈ app L (tgC w i) → ∀ m, m ∈ (omega : V) → tgC w m = tgC w i → psnd (app w m) = ixC I (tgC w i) x j → (Tru (app S (tgC w i)) y j ↔ app G m = succ ∅) := fun j => by
    refine mem_induction (P := fun j => j ∈ app L (tgC w i) → ∀ m, m ∈ (omega : V) → tgC w m = tgC w i → psnd (app w m) = ixC I (tgC w i) x j →
      (Tru (app S (tgC w i)) y j ↔ app G m = succ ∅)) (by prove_def) (fun j ih hj m hm hmt hmj => ?_) j
    by_cases hjo : j ∈ (omega : V)
    · -- atoms
      obtain ⟨-, -, ⟨h2, h3, h4⟩, -⟩ := h1 j hjo
      rw [hq 0 hi (hhm' j hjo), qsC_iff] at h2
      rw [hq 1 (hhm' j hjo) hjo, qsC_iff] at h3
      simp only [OfNat.zero_ne_ofNat, zero_ne_one, false_and, true_and, or_false] at h2
      simp only [one_ne_zero, OfNat.one_ne_ofNat, false_and, true_and, or_false, false_or] at h3
      obtain ⟨z, hz, h5, h6⟩ := key m _ hm (hhm' j hjo) hmt h2.symm
      rw [← h2] at h3
      rw [tru_omega hjo, ← h4, h5, h6, h3, hmj]
    · rw [hC.tru_iff hj hjo]
      constructor
      · intro h2
        by_contra h3
        have h4 := (h1 m hm).2.1 ((hq 0 hi hm).2 (qsC_iff.2 (.inl ⟨rfl, hmt.symm⟩)))
          ((hq 3 hm ho).2 (qsC_iff.2 (.inr (.inr (.inr (.inl ⟨rfl, j, by rw [hmt]; exact hj, hjo, by rw [hmt, hmj]⟩)))))) h3
        obtain ⟨h4, h5⟩ := h4
        rw [hq 4 hm (hhm m hm), qsC_iff] at h4
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and, Nat.reduceEqDiff, true_and, false_or, or_false] at h4
        obtain ⟨h4, j', c, b, ⟨h6, h7, h8⟩, hc, ⟨hb, h9⟩, h10⟩ := h4
        rw [hmt] at h4 h6 h8 hc hb h9 h10
        -- the node `j` has a successor with the same trace as `c`
        have h11 := (opair_inj.1 (hI.cls x j' j hx h6 hj (h8.trans hmj))).2
        have h12 : trN (app S (tgC w i)) x c ∈ faN (app S (tgC w i)) x j := by rw [← h11]; exact mem_faN.2 ⟨h7, c, hc, rfl⟩
        obtain ⟨-, d, hd, h13⟩ := mem_faN.1 h12
        have hdL := hC.mem_of_mem hj hd
        obtain ⟨m', hm', h14, h15⟩ := hw d hdL
        obtain ⟨z, hz, h16, h17⟩ := key _ _ (hhm m hm) hm' h4.symm h14
        rw [← h9, hS.vlC_iff_of_trN hα hx hb hdL (h10.symm.trans h13) hz, ← h15, ← h17] at h16
        exact h2 d hd ((ih d (hC.sub j hj d hd) hdL m' hm' h14 h15).2 (h16.1 h5))
      · intro h2 d hd h3
        have hdL := hC.mem_of_mem hj hd
        obtain ⟨m', hm', h14, h15⟩ := hw d hdL
        have h4 := (ih d (hC.sub j hj d hd) hdL m' hm' h14 h15).1 h3
        obtain ⟨z, hz, h5, h6⟩ := key _ _ hm hm' hmt h14
        rw [hmj, hS.vlC_iff hα hx hj hz] at h5
        rw [h15, hS.vlC_iff hα hx hdL hz] at h6
        exact (hC.tru_iff hj hjo).1 (h5.1 h2) d hd (h6.1 h4)
  exact (main _ hR i hi rfl hroot.1).2 hroot.2

/-- **Elements are described.** Suppose that `y` is computed from `x`, that the first term of `w` with the tag `α` is the number of the root, which is true at `y`, that the numbers of all atoms occur with
this tag, and that a number that is not the one of an atom and not true at `y` has a successor among the terms that is true at `y`. Then `y` is described by the answers. -/
theorem IsCodeSys.rlC_of_tru (ha : ∀ k i b, k ∈ (omega : V) → i ∈ (omega : V) → b ∈ (omega : V) → (app a (pr k (pr i b)) = succ ∅ ↔ QsC S L R I x w k i b)) (hi : i ∈ (omega : V))
    (hiα : tgC w i = α) (hroot : psnd (app w i) = ixC I α x (app R α)) (hy : y ∈ sgR x) (hyR : Tru (app S α) y (app R α))
    (hatom : ∀ k, k ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ tgC w m = α ∧ psnd (app w m) = ixC I α x k)
    (hwit : ∀ m, m ∈ (omega : V) → tgC w m = α → NrC L I x α (psnd (app w m)) → ¬ VlC S L I x α (psnd (app w m)) y →
      ∃ m', m' ∈ (omega : V) ∧ tgC w m' = α ∧ MmC S L I x α (psnd (app w m)) (psnd (app w m')) ∧ VlC S L I x α (psnd (app w m')) y) : RlC a i y := by
  subst hiα
  have ho := empty_mem_omega (V := V)
  have hq : ∀ (k : ℕ) {i b : V}, i ∈ (omega : V) → b ∈ (omega : V) → (app a (pr (num k) (pr i b)) = succ ∅ ↔ QsC S L R I x w (num k) i b) := fun k _ _ hi hb => ha _ _ _ (num_mem_omega k) hi hb
  obtain ⟨hC, hR, hI⟩ := hS _ hα
  obtain ⟨h, hh, h1⟩ := exists_least_fn (P := fun m m' => tgC w m = tgC w i → NrC L I x (tgC w i) (psnd (app w m)) → ¬ VlC S L I x (tgC w i) (psnd (app w m)) y →
    tgC w m' = tgC w i ∧ MmC S L I x (tgC w i) (psnd (app w m)) (psnd (app w m')) ∧ VlC S L I x (tgC w i) (psnd (app w m')) y) fun m hm => by
      by_cases h : tgC w m = tgC w i ∧ NrC L I x (tgC w i) (psnd (app w m)) ∧ ¬ VlC S L I x (tgC w i) (psnd (app w m)) y
      · obtain ⟨m', hm', h1⟩ := hwit m hm h.1 h.2.1 h.2.2
        exact ⟨m', hm', fun _ _ _ => h1⟩
      · exact ⟨∅, ho, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  obtain ⟨h', hh', h2⟩ := exists_least_fn (P := fun k m => tgC w m = tgC w i ∧ psnd (app w m) = ixC I (tgC w i) x k) hatom
  obtain ⟨G, hG⟩ : ∃ G, G = lam omega fun m => bit (V := V) (tgC w m = tgC w i ∧ VlC S L I x (tgC w i) (psnd (app w m)) y) := ⟨_, rfl⟩
  have hGR : G ∈ Rl V := mem_Rl.2 (hG ▸ (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact bit_mem _)
  have hGa : ∀ m, m ∈ (omega : V) → (app G m = succ ∅ ↔ tgC w m = tgC w i ∧ VlC S L I x (tgC w i) (psnd (app w m)) y) := fun m hm => by rw [hG, app_lam hm]; exact bit_eq_one
  refine ⟨G, h, h', hGR, hh, hh', fun t ht => ⟨?_, fun h3 h4 h5 => ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · rw [hq 5 hi (encn_mem hGR ht), qsC_iff]
    refine .inr (.inr (.inr (.inr (.inr ⟨rfl, (cnC_encn hGR ht).2 ⟨y, hy, fun j hj hji => ?_⟩⟩))))
    rw [hGa j (mem_omega_subset ht j hj), hji]; exact and_iff_right rfl
  · rw [hq 0 hi ht, qsC_iff] at h3
    rw [hq 3 ht ho, qsC_iff] at h4
    simp only [OfNat.zero_ne_ofNat, zero_ne_one, false_and, true_and, or_false] at h3
    simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, false_and, Nat.reduceEqDiff, true_and, false_or, or_false] at h4
    rw [Ne, hGa t ht, not_and] at h5
    rw [← h3] at h4
    obtain ⟨h6, h7, h8⟩ := h1 t ht h3.symm h4 (h5 h3.symm)
    have h9 := (mem_Rl.1 hh).app_mem ht
    refine ⟨?_, (hGa _ h9).2 ⟨h6, h8⟩⟩
    rw [hq 4 ht h9, qsC_iff]
    exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h3.symm.trans h6.symm, h3 ▸ h7⟩))))
  · rw [hq 0 hi ((mem_Rl.1 hh').app_mem ht), qsC_iff]; exact .inl ⟨rfl, (h2 t ht).1.symm⟩
  · rw [hq 1 ((mem_Rl.1 hh').app_mem ht) ht, qsC_iff]; exact .inr (.inl ⟨rfl, by rw [(h2 t ht).1]; exact (h2 t ht).2⟩)
  · rw [hGa _ ((mem_Rl.1 hh').app_mem ht), and_iff_right (h2 t ht).1, (h2 t ht).2, hS.vlC_iff hα hx (hC.omega_subset _ ht) hy]; exact tru_omega ht
  · rw [hq 2 hi ho, qsC_iff]; exact .inr (.inr (.inl ⟨rfl, hroot⟩))
  · rw [hGa i hi, and_iff_right rfl, hroot, hS.vlC_iff hα hx hR hy]; exact hyR


end Real

/-! ### The questions as a set of pairs of a real and a finite sequence -/

section Questions

variable {κ ρ S L R g I x y z w w' α u j a i b t U q : V}

/-- The questions depend only on the terms with the numbers `i` and `b` and below. -/
theorem qsC_congr (hi : app w i = app w' i) (hb : app w b = app w' b) (h : ∀ j, j ∈ b → app w j = app w' j) : QsC S L R I x w a i b ↔ QsC S L R I x w' a i b := by
  have h1 : tgC w i = tgC w' i := by rw [tgC, tgC, hi]
  have h2 : tgC w b = tgC w' b := by rw [tgC, tgC, hb]
  have h3 : CnC S L I x w i b ↔ CnC S L I x w' i b := by
    refine exists_congr fun G => exists_congr fun k => and_congr_right fun hG => and_congr_right fun hk => and_congr_right fun hbk => exists_congr fun z => and_congr_right fun _ =>
      forall₂_congr fun j hj => ?_
    have h4 := h j (hbk ▸ subset_encn hG hk j hj)
    rw [tgC, tgC, tgC, tgC, h4, hi]
  rw [QsC, QsC, h1, h2, hi, hb, h3]

variable (hS : IsCodeSys κ ρ S L R g I)

include hS

section Congr

variable (hx : x ∈ Rl V) (hy : y ∈ Rl V) (h : Dg x y) (h' : Dg y x)

include hx hy h h'

theorem IsCodeSys.ixC_congr (hα : α ∈ ρ) (hj : j ∈ app L α) : ixC I α x j = ixC I α y j := (hS α hα).2.2.inv x y j hx hy h h' hj

theorem IsCodeSys.vlC_congr (hα : α ∈ ρ) : VlC S L I x α u z ↔ VlC S L I y α u z :=
  exists_congr fun j => and_congr_right fun hj => by rw [hS.ixC_congr hx hy h h' hα hj]

theorem IsCodeSys.nrC_congr (hα : α ∈ ρ) : NrC L I x α u ↔ NrC L I y α u :=
  exists_congr fun j => and_congr_right fun hj => by rw [hS.ixC_congr hx hy h h' hα hj]

theorem IsCodeSys.mmC_congr (hα : α ∈ ρ) {v : V} : MmC S L I x α u v ↔ MmC S L I y α u v := by
  refine exists_congr fun j => exists_congr fun a => exists_congr fun b => and_congr (and_congr_right fun hj => ?_) (and_congr_right fun _ => and_congr (and_congr_right fun hb => ?_) ?_)
  · rw [hS.ixC_congr hx hy h h' hα hj]
  · rw [hS.ixC_congr hx hy h h' hα hb]
  · rw [trN_congr h h', trN_congr h h']

/-- Reals of the same degree give the same answers. -/
theorem IsCodeSys.qsC_congr (hα : tgC w i ∈ ρ) (hb : b ∈ (omega : V)) : QsC S L R I x w a i b ↔ QsC S L R I y w a i b := by
  obtain ⟨hC, hR, -⟩ := hS _ hα
  have h1 : CnC S L I x w i b ↔ CnC S L I y w i b := by
    unfold CnC
    rw [sgR_congr h h']
    refine exists_congr fun G => exists_congr fun k => and_congr_right fun hG => and_congr_right fun hk => and_congr_right fun hbk => exists_congr fun z => and_congr_right fun _ =>
      forall₂_congr fun j hj => forall_congr' fun hji => ?_
    rw [hS.vlC_congr hx hy h h' (hji ▸ hα)]
  rw [QsC, QsC, h1, hS.ixC_congr hx hy h h' hα hR, hS.ixC_congr hx hy h h' hα (hC.omega_subset _ hb), hS.nrC_congr hx hy h h' hα, hS.mmC_congr hx hy h h' hα]

end Congr

end Questions

/-- The set of the pairs of a real `x` and a finite sequence `q` such that the question with the number `dom q` about `q` has a positive answer at `x`. -/
noncomputable def tqC (κ U S L R I : V) : V := sep (prod (Rl V) (FinSeq (prod U κ))) fun z => ∃ a i b, a ∈ (omega : V) ∧ i ∈ (omega : V) ∧ b ∈ (omega : V) ∧ dom (psnd z) = pr a (pr i b) ∧
  QsC S L R I (pfst z) (psnd z) a i b

@[defn] protected theorem DT.tqC {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => tqC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.tqC; prove_def

/-- The numbers of the nodes of the code with the index `α` at the real `x`, as a function of the pair `⟨x, α⟩`. -/
noncomputable def dmC (ρ L I : V) : V := lam (prod (Rl V) ρ) fun p => repl (app L (psnd p)) fun j => ixC I (psnd p) (pfst p) j

@[defn] protected theorem DT.dmC {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => dmC (f₁ c) (f₂ c) (f₃ c) := by unfold SetModel.dmC; prove_def

section System

variable {κ c ρ S L R g I x y z w α u j a i b t U q : V}

theorem mem_dmC (hx : x ∈ Rl V) (hα : α ∈ ρ) : u ∈ app (dmC ρ L I) (opair x α) ↔ ∃ j, j ∈ app L α ∧ u = ixC I α x j := by
  rw [dmC, app_lam (opair_mem_prod.2 ⟨hx, hα⟩), mem_repl, pfst_opair, psnd_opair]

theorem mem_tqC (hx : x ∈ Rl V) (hw : IsFunc w omega (prod U κ)) (ha : a ∈ (omega : V)) (hi : i ∈ (omega : V)) (hb : b ∈ (omega : V)) :
    opair x (rst w (pr a (pr i b))) ∈ tqC κ U S L R I ↔ QsC S L R I x w a i b := by
  have h1 := pr_mem hi hb
  have h2 := pr_mem ha h1
  have h3 := hw.rst (mem_omega_subset h2)
  have h4 := isOrd_of_mem_omega h2
  have h5 := (mem_pr ha h1).2
  have h6 := h4.trans (mem_pr hi hb).1 h5
  have h7 := h4.trans (mem_pr hi hb).2 h5
  have h8 : QsC S L R I x (rst w (pr a (pr i b))) a i b ↔ QsC S L R I x w a i b :=
    SetModel.qsC_congr (hw.app_rst (mem_omega_subset h2) h6) (hw.app_rst (mem_omega_subset h2) h7) fun j hj => hw.app_rst (mem_omega_subset h2) (h4.trans hj h7)
  rw [tqC, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, h3.dom_eq, ← h8]
  constructor
  · rintro ⟨-, a', i', b', ha', hi', hb', h9, h10⟩
    obtain ⟨rfl, h11⟩ := pr_inj ha h1 ha' (pr_mem hi' hb') h9
    obtain ⟨rfl, rfl⟩ := pr_inj hi hb hi' hb' h11
    exact h10
  · exact fun h9 => ⟨⟨hx, mem_FinSeq.2 ⟨_, h2, h3⟩⟩, a, i, b, ha, hi, hb, rfl, h9⟩

variable (hS : IsCodeSys κ ρ S L R g I)

include hS

/-- Positive answers depend only on the degree of the real. -/
theorem IsCodeSys.tqC_congr (hU : ∀ p, p ∈ U → pfst p ∈ ρ) (x y q : V) (hx : x ∈ Rl V) (hy : y ∈ Rl V) (h : Dg x y) (h' : Dg y x) (h1 : opair x q ∈ tqC κ U S L R I) : opair y q ∈ tqC κ U S L R I := by
  rw [tqC, mem_sep, opair_mem_prod, pfst_opair, psnd_opair] at h1 ⊢
  obtain ⟨⟨-, hq⟩, a, i, b, ha, hi, hb, h2, h3⟩ := h1
  obtain ⟨hd, hqf⟩ := mem_FinSeq_dom hq
  have h4 : i ∈ dom q := h2 ▸ (isOrd_of_mem_omega (pr_mem ha (pr_mem hi hb))).trans (mem_pr hi hb).1 (mem_pr ha (pr_mem hi hb)).2
  have h5 : tgC q i ∈ ρ := by
    obtain ⟨p, u, hp, -, h5⟩ := mem_prod.1 (hqf.app_mem h4)
    rw [tgC, h5, pfst_opair]; exact hU p hp
  exact ⟨⟨hy, hq⟩, a, i, b, ha, hi, hb, h2, (hS.qsC_congr hx hy h h' h5 hb).1 h3⟩

/-- **The system of the game** for a nonempty set of codes. -/
theorem IsCodeSys.isConeSys (h : AD V) (hκ : IsOmega1 κ) (hc : IsUltRk κ c) (h0 : ∃ α, α ∈ ρ) :
    IsConeSys κ c ρ (mvU κ c ρ (dmC ρ L I)) (dmC ρ L I) (mtP κ c (mvU κ c ρ (dmC ρ L I)) (tqC κ (mvU κ c ρ (dmC ρ L I)) S L R I)) := by
  have h1 : ∀ x α, x ∈ Rl V → α ∈ ρ → app (dmC ρ L I) (opair x α) ⊆ app (app g α) x ∧ app (app g α) x ∈ κ := fun x α hx hα => by
    have hI := (hS α hα).2.2
    refine ⟨fun u hu => ?_, (mem_Fnd.1 hI.bd).1.app_mem hx⟩
    obtain ⟨j, hj, rfl⟩ := (mem_dmC hx hα).1 hu
    exact hI.val x j hx hj
  have h2 := hS.tqC_congr (U := mvU κ c ρ (dmC ρ L I)) fun p hp => by
    obtain ⟨α, f, ⟨hα, -, -⟩, rfl⟩ := (mem_mvU hc).1 hp
    rwa [pfst_opair]
  exact
    { ord := hκ.1
      rkf := hc
      tag := h0
      mem_U := fun p => mem_mvU hc
      sub := fun x α hx hα u hu => hκ.1.trans ((h1 x α hx hα).1 u hu) (h1 x α hx hα).2
      ctb := fun x α hx hα => (leC_of_subset (h1 x α hx hα).1).trans ((hκ.2 _).1 (h1 x α hx hα).2).2
      ne := fun x α hx hα => ⟨_, (mem_dmC hx hα).2 ⟨∅, (hS α hα).1.omega_subset _ empty_mem_omega, rfl⟩⟩
      invD := fun x y α hx hy h3 h4 hα => SetModel.ext fun u => by
        rw [mem_dmC hx hα, mem_dmC hy hα]
        exact exists_congr fun j => and_congr_right fun hj => by rw [hS.ixC_congr hx hy h3 h4 hα hj]
      invM := mtP_congr h2
      rep := fun s hs h3 => h.cn_mtP hκ.1 hc h2 hs h3 }

end System

/-! ### The game -/

/-- The set of the moves: the pairs of a tag `α ∈ ρ` and an ordinal that is represented by a function whose values are numbers of nodes of the code with the index `α` on a cone. -/
noncomputable def uuC (κ c ρ L I : V) : V := mvU κ c ρ (dmC ρ L I)

@[defn] protected theorem DT.uuC {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) : DT fun c => uuC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  unfold SetModel.uuC; prove_def

/-- The set of the finite sequences of moves for which the question with the number of its length has a positive answer in the ultrapower. -/
noncomputable def bbC (κ c ρ S L R I : V) : V := asP κ c (uuC κ c ρ L I) (tqC κ (uuC κ c ρ L I) S L R I)

@[defn] protected theorem DT.bbC {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DT fun c => bbC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.bbC; prove_def

/-- The set of the pairs of a real `x` and a finite sequence at which the question has the same answer at `x` and in the ultrapower. -/
noncomputable def mmC (κ c ρ S L R I : V) : V := mtP κ c (uuC κ c ρ L I) (tqC κ (uuC κ c ρ L I) S L R I)

@[defn] protected theorem DT.mmC {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DT fun c => mmC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.mmC; prove_def

/-- The union of the sets with the codes `app S α` and the nodes `app R α`. -/
noncomputable def ddC (ρ S R : V) : V := bigU ρ fun α => cdA (app S α) (app R α)

@[defn] protected theorem DT.ddC {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => ddC (f₁ c) (f₂ c) (f₃ c) := by unfold SetModel.ddC; prove_def

/-- The set of the lists of answers that describe, at each term, only elements of `E`. -/
noncomputable def wwC (E : V) : V := sep (Rl V) fun a => ∀ i, i ∈ (omega : V) → ∀ y, y ∈ Rl V → RlC a i y → y ∈ E

@[defn] protected theorem DT.wwC {f : (Fin n → V) → V} (hf : DT f) : DT fun c => wwC (f c) := by unfold SetModel.wwC; prove_def

section Game

variable {κ c ρ S L R g I x y z w α u j a i b t U q : V}

theorem mem_ddC : y ∈ ddC ρ S R ↔ ∃ α, α ∈ ρ ∧ y ∈ Rl V ∧ Tru (app S α) y (app R α) := by
  rw [ddC, mem_bigU]; exact exists_congr fun α => and_congr_right fun _ => mem_cdA

/-- **The answers in a run.** If the initial segments of `w` have the same answers at `x` and in the ultrapower, then the list of answers for the moves of `w` is the list of the answers at `x`. -/
theorem app_asR_bbC (hx : x ∈ Rl V) (hw : IsFunc w omega (prod (uuC κ c ρ L I) κ)) (hM : ∀ k, k ∈ (omega : V) → opair x (rst w k) ∈ mmC κ c ρ S L R I) (k i b : V) (hk : k ∈ (omega : V))
    (hi : i ∈ (omega : V)) (hb : b ∈ (omega : V)) : app (asR (bbC κ c ρ S L R I) (fsq w)) (pr k (pr i b)) = succ ∅ ↔ QsC S L R I x w k i b := by
  have h1 := pr_mem hk (pr_mem hi hb)
  rw [bbC, app_asR_fsq hw h1 (hM _ h1), mem_tqC hx hw hk hi hb]

/-- **The second player has no winning strategy** in the game in which the first player has to produce a list of answers that describe only elements of the union of the sets with the given codes. -/
theorem IsCodeSys.not_wins_second (hS : IsCodeSys κ ρ S L R g I) (h : AD V) (hDC : DC V) (hκ : IsOmega1 κ) (hc : IsUltRk κ c) (h0 : ∃ α, α ∈ ρ) :
    ¬ ∃ σ, Wins (uuC κ c ρ L I) σ (omega \ evs) (funcs omega (uuC κ c ρ L I) \
      sep (funcs omega (uuC κ c ρ L I)) fun p => app (lam (funcs omega (uuC κ c ρ L I)) (asR (bbC κ c ρ S L R I))) p ∈ wwC (ddC ρ S R)) := by
  obtain ⟨α₀, hα₀⟩ := h0
  refine (hS.isConeSys h hκ hc ⟨α₀, hα₀⟩).not_wins_second hα₀ h hDC fun x w hx hw hM hex => ?_
  have h1 : fsq w ∈ funcs omega (uuC κ c ρ L I) := mem_funcs.2 (isFunc_fsq hw)
  rw [mem_sep, app_lam h1]
  refine ⟨h1, (mem_sep).2 ⟨asR_mem _ _, fun i hi y hy h2 => ?_⟩⟩
  have hα : tgC w i ∈ ρ := by
    obtain ⟨p, u, hp, -, h3⟩ := mem_prod.1 (hw.app_mem hi)
    obtain ⟨α, f, ⟨hα, -, -⟩, rfl⟩ := (mem_mvU hc).1 hp
    rwa [tgC, h3, pfst_opair, pfst_opair]
  exact mem_ddC.2 ⟨_, hα, hy, hS.tru_of_rlC hx (app_asR_bbC hx hw hM) hi hα (fun j hj => hex i _ hi ((mem_dmC hx hα).2 ⟨j, hj, rfl⟩)) h2⟩

end Game

end Defs

section Sub

variable {W : Type u} [L.Structure W] [IsZF W] {W' : Type v} [L.Structure W'] [IsZF W']

/-- Let `D` be a set of reals of `W` that is, in `W'`, the union over `α ∈ ρ` of the sets with the codes `app S α` and the nodes `app R α`. Let `κ` be an infinite ordinal less than `Θ` of `W` such
that `ρ` has at most the size of `κ` in `W'`, and the bounds `app G α` of indexings of the codes represent ordinals at most `κ` in the ultrapower by the cone filter. Then `D` is the projection of a
tree on `κ` in `W`. -/
def EndEmb.SusOfCodes (e : EndEmb W W') : Prop := ∀ {θ κ D : W} {κ₁ c ρ S l R G I : W'}, IsTheta θ → κ ∈ θ → omega ⊆ κ → D ⊆ Rl W → IsOmega1 κ₁ → IsUltRk κ₁ c → ρ ≼ᶜ e κ →
  (∀ α, α ∈ ρ → IsCode (app S α) (app l α) ∧ app R α ∈ app l α ∧ IsIndexing κ₁ (app S α) (app l α) (app G α) (app I α) ∧ app c (app G α) ⊆ e κ) →
    e D = bigU ρ (fun α => cdA (app S α) (app R α)) → IsSus κ D

end Sub

end SetModel
