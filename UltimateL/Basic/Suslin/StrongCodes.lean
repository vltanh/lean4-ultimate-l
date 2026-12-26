module

public import UltimateL.Basic.Suslin.CodeClasses
public import UltimateL.Basic.Suslin.ConeGame
public import UltimateL.Basic.Suslin.LargerModel

/-!
# Suslin representations from infinitary codes

Let `app S α`, for `α ∈ ρ`, be codes with the nodes `app R α` and the indexings `app I α` of the classes of their nodes at a real.

* `ixC`, `VlC`, `NrC`, `MmC`: the number of a node at a real `x`, and relations between numbers.
* `QsC S L R I x w a i b`: the questions about a sequence `w` of pairs `⟨⟨αᵢ, ξᵢ⟩, uᵢ⟩`, where `uᵢ` is a number of a node of the code with the tag `αᵢ` at the real `x`.
* `RlC a i y`: the real `y` is described by the list `a` of answers at the tag of the `i`-th term.
* `IsCodeSys.tru_of_rlC`: if `w` contains the numbers of all nodes of a code, then the root of this code is true at each real that is described by the answers.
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
