module

public import UltimateL.Basic.Determinacy.RepresentedOrdinals
public import UltimateL.Basic.Suslin.SuslinTrees
public import UltimateL.Basic.UniversallyBaire.HomogeneousTrees
public import UltimateL.Basic.UniversallyBaire.SuslinSets

/-!
# The ordinals of a homogeneous tree

An *ordinal system* `(l, j)` consists of ordinals `l_s`, for the finite sequences `s` of natural numbers, and of functions `j_s : l_{s ↾ n} → l_s` for `s` of length `n + 1` (`IsOrdSys`). A *tail* of
the system over a real `x` from level `n` on is a sequence of ordinals `α_i ∈ l_{x ↾ i}` with `α_{i+1} ∈ j_{x ↾ (i+1)}(α_i)` for all `i ≥ n` (`IsOTail`).

* `oTree l j`: the tree of the attempts to build a real with a tail from level `0` on. Its projection is the set of the reals with such a tail, also in outer models (`EndEmb.mem_proj_oTree`,
  `mem_proj_oTree`).
* `rhO l j x n`: the least ordinal at which a tail over `x` from level `n` on starts. `IsOrdSys.rhO_succ_mem`: the ordinals `rhO l j x n` form a tail.
* `IsOrdSys.isSemiscale`: the functions `x ↦ rhO l j x n` form a semiscale `rkH l j B` on the set `B` of the reals with tails. The set of the reals that satisfy `RankLe l j` codes the relations
  `rhO l j x n ≤ rhO l j y n` on `B` (`mem_rankLe_iff`).
* `RankLe l j v`: the real `v` codes a triple `⟨n, x, y⟩` such that `x` and `y` have tails and `rhO l j x n ≤ rhO l j y n`. This is the same in all outer models (`EndEmb.rankLe_iff`), and in another
  system that extends `(l, j)` and has the same reals with tails (`IsOrdSys.rankLe_iff_of_le`).

Let `μ` be a homogeneity system for a tree `T` on `ω × Y`, with ultrafilters on a set `Z`, and let `χ` be an ordinal.

* `olF Z χ μ`, `ojF Z χ μ`: the ordinal system with `l_s` the ordinal of the functions from `Z` to `χ` modulo `μ_s`, and `j_s` the map that is given by the restriction `u ↦ u ↾ n`
  (`IsHomSys.isOrdSys`).
* `IsHomSys.isCompl_oTree`: let the ultrafilters be closed under intersections of families that are indexed by elements of `V_κ`, and let `χ` be a regular cardinal above the sizes of `Z` and
  `V_κ`. Then the tree of this system and `T` project to complements in the generic extensions by the forcing notions in `V_κ`.
* `IsUB.exists_isHomSys`: every universally Baire set is the set of the reals with tails of such a system, below two Woodin cardinals.

## References

* J. R. Steel, *The derived model theorem*, Section 4.
* D. A. Martin and R. M. Solovay, *A basis theorem for Σ¹₃ sets of reals*, Ann. of Math. 89 (1969).
-/

@[expose] public section

namespace SetModel

universe u v

/-! ### Ordinal systems and tails -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- `l` assigns an ordinal to each finite sequence of natural numbers, and `j` assigns to each `s` of length `n + 1` a function from the ordinal of `s ↾ n` to the ordinal of `s`. -/
structure IsOrdSys (l j : V) : Prop where
  ord : ∀ s, s ∈ FinSeq (omega : V) → IsOrd (app l s)
  map : ∀ n s α, n ∈ (omega : V) → IsFunc s (succ n) omega → α ∈ app l (rst s n) → app (app j s) α ∈ app l s

theorem isOrdSys_iff {l j : V} : IsOrdSys l j ↔ (∀ s, s ∈ FinSeq (omega : V) → IsOrd (app l s)) ∧
    ∀ n s α, n ∈ (omega : V) → IsFunc s (succ n) omega → α ∈ app l (rst s n) → app (app j s) α ∈ app l s :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

@[defn] protected theorem DP.isOrdSys {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsOrdSys (f c) (g c) := by
  simp only [isOrdSys_iff]; prove_def

/-- The sequence `a` is a tail of the system `(l, j)` over the real `x`, from level `n` on. -/
def IsOTail (l j x n a : V) : Prop := IsFn a omega ∧ ∀ i, i ∈ (omega : V) → n ⊆ i →
  app a i ∈ app l (rst x i) ∧ app a (succ i) ∈ app (app j (rst x (succ i))) (app a i)

@[defn] protected theorem DP.isOTail {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => IsOTail (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.IsOTail; prove_def

/-- A tail over `x` from level `n` on starts at `α`. -/
def OTailAt (l j x n α : V) : Prop := ∃ a, IsOTail l j x n a ∧ app a n = α

@[defn] protected theorem DP.oTailAt {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => OTailAt (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.OTailAt; prove_def

/-- The real `x` has a tail from level `0` on. -/
def HasOTail (l j x : V) : Prop := ∃ a, IsOTail l j x ∅ a

@[defn] protected theorem DP.hasOTail {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => HasOTail (f c) (g c) (h c) := by
  unfold SetModel.HasOTail; prove_def

/-- The least ordinal at which a tail over `x` from level `n` on starts. -/
noncomputable def rhO (l j x n : V) : V := lst (OTailAt l j x n)

@[defn] protected theorem DT.rhO {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => rhO (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.rhO; prove_def

/-- The real `v` codes a triple `⟨n, x, y⟩` such that `x` and `y` have tails from level `0` on, and the first ordinal of the tails over `x` from level `n` on is at most that of the tails over `y`. -/
def RankLe (l j v : V) : Prop := (v ∈ Rl V ∧ evn v = cstR (tg v)) ∧ (HasOTail l j (evn (odd v)) ∧ HasOTail l j (odd (odd v))) ∧
  rhO l j (evn (odd v)) (tg v) ⊆ rhO l j (odd (odd v)) (tg v)

@[defn] protected theorem DP.rankLe {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => RankLe (f c) (g c) (h c) := by
  unfold SetModel.RankLe; prove_def

/-- The supremum of the ordinals of the system. -/
noncomputable def olS (l : V) : V := bigU (FinSeq omega) fun s => app l s

@[defn] protected theorem DT.olS {f : (Fin n → V) → V} (hf : DT f) : DT fun c => olS (f c) := by unfold SetModel.olS; prove_def

/-- The condition of the tree of the attempts to build a real and a tail over it from level `n` on that starts at an element of `A`. The sequence `t` is arbitrary below `n`. -/
def CondT (l j n A k s t : V) : Prop := ∀ i, i ∈ succ k → (i = n → app t i ∈ A) ∧
  (n ⊆ i → app t i ∈ app l (rst s i) ∧ (succ i ∈ succ k → app t (succ i) ∈ app (app j (rst s (succ i))) (app t i)))

@[defn] protected theorem DP.condT {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => CondT (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.CondT; prove_def

/-- The tree of the attempts to build a real and a tail over it from level `n` on that starts at an element of `A`. -/
noncomputable def tailT (l j n A : V) : V := iniTree (olS l) (CondT l j n A)

/-- The tree of the attempts to build a real and a tail over it from level `0` on. -/
noncomputable def oTree (l j : V) : V := tailT l j ∅ (olS l)

theorem isTreeOn_tailT (l j n A : V) : IsTreeOn (tailT l j n A) (olS l) := isTreeOn_iniTree (by prove_def)

theorem isTreeOn_oTree (l j : V) : IsTreeOn (oTree l j) (olS l) := isTreeOn_tailT l j ∅ (olS l)

end Defs

section Uniform

variable {n : ℕ} {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isOrdSys (h₁ : UT f₁) (h₂ : UT f₂) : UP fun A c => IsOrdSys (f₁ A c) (f₂ A c) := by simp only [isOrdSys_iff]; prove_up

@[defnu] protected theorem UP.isOTail (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => IsOTail (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.IsOTail; prove_up

@[defnu] protected theorem UP.oTailAt (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => OTailAt (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.OTailAt; prove_up

@[defnu] protected theorem UP.hasOTail (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UP fun A c => HasOTail (f₁ A c) (f₂ A c) (f₃ A c) := by
  unfold SetModel.HasOTail; prove_up

@[defnu] protected theorem UT.rhO (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => rhO (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold SetModel.rhO; prove_up

@[defnu] protected theorem UP.rankLe (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UP fun A c => RankLe (f₁ A c) (f₂ A c) (f₃ A c) := by
  unfold SetModel.RankLe; prove_up

@[defnu] protected theorem UT.olS (h₁ : UT f₁) : UT fun A c => olS (f₁ A c) := by unfold SetModel.olS; prove_up

@[defnu] protected theorem UT.tailT (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => tailT (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold SetModel.tailT SetModel.iniTree SetModel.CondT; prove_up

@[defnu] protected theorem UT.oTree (h₁ : UT f₁) (h₂ : UT f₂) : UT fun A c => oTree (f₁ A c) (f₂ A c) := by unfold SetModel.oTree; prove_up

end Uniform

section DefT

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

@[defn] protected theorem DT.tailT {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => tailT (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.tailT SetModel.iniTree; prove_def

@[defn] protected theorem DT.oTree {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => oTree (f c) (g c) := by unfold SetModel.oTree; prove_def

end DefT

/-! ### Tails -/

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {l j l' j' x y n m i α β a v s A : V}

/-- An initial segment of a real is a finite sequence of natural numbers. -/
theorem isFunc_rst_succ (hx : IsFunc x omega omega) (hn : n ∈ (omega : V)) : IsFunc (rst x (succ n)) (succ n) omega := hx.rst (mem_omega_subset (succ_mem_omega hn))

theorem subset_succ_self (n : V) : n ⊆ succ n := fun _ hz => mem_succ.2 (.inl hz)

theorem IsOTail.mono (h : IsOTail l j x n a) (hnm : n ⊆ m) : IsOTail l j x m a := ⟨h.1, fun i hi hmi => h.2 i hi (Subset.trans hnm hmi)⟩

theorem HasOTail.oTailAt (h : HasOTail l j x) (n : V) : ∃ α, OTailAt l j x n α := by
  obtain ⟨a, ha⟩ := h
  exact ⟨_, a, ha.mono fun z hz => (notMem_empty z hz).elim, rfl⟩

theorem OTailAt.mem (h : OTailAt l j x n α) (hn : n ∈ (omega : V)) : α ∈ app l (rst x n) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact (ha.2 n hn (Subset.refl n)).1

/-- A tail from level `n` on gives a tail from level `n + 1` on that starts below the image of the first ordinal. -/
theorem OTailAt.succ (h : OTailAt l j x n α) (hn : n ∈ (omega : V)) : ∃ β, OTailAt l j x (succ n) β ∧ β ∈ app (app j (rst x (succ n))) α := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨_, ⟨a, ha.mono (subset_succ_self n), rfl⟩, (ha.2 n hn (Subset.refl n)).2⟩

theorem mem_olS : α ∈ olS l ↔ ∃ s, s ∈ FinSeq (omega : V) ∧ α ∈ app l s := mem_bigU

namespace IsOrdSys

variable (h : IsOrdSys l j)
include h

theorem isOrd_olS : IsOrd (olS l) := isOrd_sUnion fun α hα => by
  obtain ⟨s, hs, rfl⟩ := (mem_repl).1 hα
  exact h.ord s hs

theorem isOrd_of_oTailAt (hx : IsFunc x omega omega) (hn : n ∈ (omega : V)) (h1 : OTailAt l j x n α) : IsOrd α := (h.ord _ (hx.rst_mem_FinSeq hn)).mem (h1.mem hn)

/-- A tail over `x` from level `n` on starts at the ordinal `rhO l j x n`. -/
theorem oTailAt_rhO (hx : IsFunc x omega omega) (hn : n ∈ (omega : V)) (h1 : OTailAt l j x n α) : OTailAt l j x n (rhO l j x n) :=
  (lst_spec (P := OTailAt l j x n) (h.isOrd_of_oTailAt hx hn h1) h1).2.1

theorem rhO_subset (hx : IsFunc x omega omega) (hn : n ∈ (omega : V)) (h1 : OTailAt l j x n α) : rhO l j x n ⊆ α := by
  have h2 := h.isOrd_of_oTailAt hx hn h1
  obtain ⟨h3, -, h4⟩ := lst_spec (P := OTailAt l j x n) h2 h1
  exact (h2.not_mem_iff h3).1 fun h5 => h4 _ h5 h1

theorem rhO_mem (hx : IsFunc x omega omega) (hn : n ∈ (omega : V)) (h1 : HasOTail l j x) : rhO l j x n ∈ app l (rst x n) := by
  obtain ⟨α, h2⟩ := h1.oTailAt n
  exact (h.oTailAt_rhO hx hn h2).mem hn

/-- The ordinals `rhO l j x n` decrease along the maps of the system. -/
theorem rhO_succ_mem (hx : IsFunc x omega omega) (hn : n ∈ (omega : V)) (h1 : HasOTail l j x) : rhO l j x (succ n) ∈ app (app j (rst x (succ n))) (rhO l j x n) := by
  obtain ⟨α, h2⟩ := h1.oTailAt n
  have h3 := h.oTailAt_rhO hx hn h2
  obtain ⟨β, h4, h5⟩ := h3.succ hn
  have h6 := h.map n _ _ hn (isFunc_rst_succ hx hn) (by rw [rst_rst (subset_succ_self n)]; exact h3.mem hn)
  have h7 := (h.ord _ (hx.rst_mem_FinSeq (succ_mem_omega hn))).mem h6
  exact (h.isOrd_of_oTailAt hx (succ_mem_omega hn) (h.oTailAt_rhO hx (succ_mem_omega hn) h4)).mem_of_subset_of_mem h7 (h.rhO_subset hx (succ_mem_omega hn) h4) h5

end IsOrdSys

theorem rankLe_mk (hn : n ∈ (omega : V)) (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    RankLe l j (jn (cstR n) (jn x y)) ↔ (HasOTail l j x ∧ HasOTail l j y) ∧ rhO l j x n ⊆ rhO l j y n := by
  have h1 := jn_mem hx hy
  have h2 : tg (jn (cstR n) (jn x y)) = n := tg_mk hn h1
  rw [RankLe, h2, evn_jn (cstR_mem hn) h1, odd_jn (cstR_mem hn) h1, evn_jn hx hy, odd_jn hx hy, and_iff_right ⟨jn_mem (cstR_mem hn) h1, rfl⟩]

/-- **Two systems.** If the system `(l', j')` extends `(l, j)`, and the reals coded by `v` that have tails of `(l', j')` have tails of `(l, j)`, then `v` satisfies `RankLe` for both or for neither. -/
theorem IsOrdSys.rankLe_iff_of_le (h : IsOrdSys l j) (h' : IsOrdSys l' j') (hl : ∀ s, s ∈ FinSeq (omega : V) → app l s ⊆ app l' s)
    (hj : ∀ n s α, n ∈ (omega : V) → IsFunc s (succ n) omega → α ∈ app l (rst s n) → app (app j' s) α = app (app j s) α)
    (hv : ∀ x, x = evn (odd v) ∨ x = odd (odd v) → HasOTail l' j' x → HasOTail l j x) : RankLe l' j' v ↔ RankLe l j v := by
  -- the tails of `(l, j)` are the tails of `(l', j')` that start in `l`
  have key : ∀ {x n α}, IsFunc x omega omega → n ∈ (omega : V) → (OTailAt l j x n α ↔ OTailAt l' j' x n α ∧ α ∈ app l (rst x n)) := fun {x n α} hx hn => by
    have hj' : ∀ {i β}, i ∈ (omega : V) → β ∈ app l (rst x i) → app (app j' (rst x (succ i))) β = app (app j (rst x (succ i))) β := fun {i β} hi hβ =>
      hj i _ β hi (isFunc_rst_succ hx hi) (by rwa [rst_rst (subset_succ_self i)])
    constructor
    · intro h1
      refine ⟨?_, h1.mem hn⟩
      obtain ⟨a, ha, h2⟩ := h1
      refine ⟨a, ⟨ha.1, fun i hi hni => ?_⟩, h2⟩
      obtain ⟨h3, h4⟩ := ha.2 i hi hni
      exact ⟨hl _ (hx.rst_mem_FinSeq hi) _ h3, by rwa [hj' hi h3]⟩
    · rintro ⟨⟨a, ha, rfl⟩, h2⟩
      have h3 : ∀ i, i ∈ (omega : V) → n ⊆ i → app a i ∈ app l (rst x i) := fun i hi => by
        refine omega_induction (P := fun i => n ⊆ i → app a i ∈ app l (rst x i)) (by prove_def) (fun h0 => ?_) (fun i hi ih hni => ?_) hi
        · rwa [show n = ∅ from eq_empty_iff.2 fun z hz => notMem_empty z (h0 z hz)] at h2
        · rcases ((isOrd_of_mem_omega hn).subset_iff (isOrd_of_mem_omega hi).succ).1 hni with h4 | rfl
          · have h5 := ((isOrd_of_mem_omega hn).mem_succ_iff (isOrd_of_mem_omega hi)).1 h4
            have h6 := (ha.2 i hi h5).2
            rw [hj' hi (ih h5)] at h6
            exact (h.ord _ (hx.rst_mem_FinSeq (succ_mem_omega hi))).trans h6 (h.map i _ _ hi (isFunc_rst_succ hx hi) (by rw [rst_rst (subset_succ_self i)]; exact ih h5))
          · exact h2
      exact ⟨a, ⟨ha.1, fun i hi hni => ⟨h3 i hi hni, by rw [← hj' hi (h3 i hi hni)]; exact (ha.2 i hi hni).2⟩⟩, rfl⟩
  have h0 : (∅ : V) ∈ omega := empty_mem_omega
  have h1 : ∀ {x}, IsFunc x omega omega → HasOTail l j x → HasOTail l' j' x := fun hx h1 => by
    obtain ⟨α, h2⟩ := h1.oTailAt ∅
    obtain ⟨⟨a, ha, -⟩, -⟩ := (key hx h0).1 h2
    exact ⟨a, ha⟩
  have h2 : ∀ {x n}, IsFunc x omega omega → n ∈ (omega : V) → HasOTail l j x → rhO l' j' x n = rhO l j x n := fun {x n} hx hn h2 => by
    obtain ⟨α, h3⟩ := h2.oTailAt n
    have h4 := (key hx hn).1 (h.oTailAt_rhO hx hn h3)
    have h5 := h'.rhO_subset hx hn h4.1
    have h6 := h'.oTailAt_rhO hx hn h4.1
    refine Subset.antisymm h5 (h.rhO_subset hx hn ((key hx hn).2 ⟨h6, ?_⟩))
    exact (h'.isOrd_of_oTailAt hx hn h6).mem_of_subset_of_mem (h.ord _ (hx.rst_mem_FinSeq hn)) h5 h4.2
  unfold RankLe
  refine and_congr_right fun ⟨hv1, _⟩ => ?_
  have hn := tg_mem hv1
  have hx := mem_Rl.1 (evn_mem (odd_mem hv1))
  have hy := mem_Rl.1 (odd_mem (odd_mem hv1))
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    have h3 := hv _ (.inl rfl) h3
    have h4 := hv _ (.inr rfl) h4
    rw [h2 hx hn h3, h2 hy hn h4] at h5
    exact ⟨⟨h3, h4⟩, h5⟩
  · rintro ⟨⟨h3, h4⟩, h5⟩
    exact ⟨⟨h1 hx h3, h1 hy h4⟩, by rwa [h2 hx hn h3, h2 hy hn h4]⟩

/-! ### The semiscale of the ranks -/

/-- The initial segments of the members of a convergent sequence of reals are eventually those of the limit. -/
theorem ConvR.exists_rst_sys (hsx : ConvR s x) (hs : ∀ i, i ∈ (omega : V) → IsFunc (app s i) omega omega) (hx : IsFunc x omega omega) (hn : n ∈ (omega : V)) :
    ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → rst (app s i) n = rst x n := by
  obtain ⟨N, hN, h1⟩ : ∃ N, N ∈ (omega : V) ∧ ∀ k, k ∈ n → ∀ i, i ∈ (omega : V) → N ⊆ i → app (app s i) k = app x k := by
    refine omega_induction (P := fun n => ∃ N, N ∈ (omega : V) ∧ ∀ k, k ∈ n → ∀ i, i ∈ (omega : V) → N ⊆ i → app (app s i) k = app x k) (by prove_def)
      ⟨∅, empty_mem_omega, fun k hk => (notMem_empty k hk).elim⟩ (fun n hn ⟨N, hN, ih⟩ => ?_) hn
    obtain ⟨M, hM, h1⟩ := hsx n hn
    obtain ⟨K, hK, h2, h3⟩ := exists_omega_max hN hM
    refine ⟨K, hK, fun k hk i hi hKi => ?_⟩
    rcases mem_succ.1 hk with h4 | rfl
    · exact ih k h4 i hi (Subset.trans h2 hKi)
    · exact h1 i hi (Subset.trans ((isOrd_of_mem_omega hK).1 _ h3) hKi)
  have h2 := mem_omega_subset hn
  exact ⟨N, hN, fun i hi hNi => ((hs i hi).rst h2).ext (hx.rst h2) fun k hk => by rw [(hs i hi).app_rst h2 hk, hx.app_rst h2 hk, h1 k hk i hi hNi]⟩

/-- Let the reals `x_i` with tails converge to `x`, and let the values `rhO l j x_i n` be eventually constant for each `n`. Then these constant values form a tail over
`x`. -/
theorem IsOrdSys.hasOTail_of_conv (h : IsOrdSys l j) (hs : ∀ i, i ∈ (omega : V) → IsFunc (app s i) omega omega) (hst : ∀ i, i ∈ (omega : V) → HasOTail l j (app s i))
    (hx : IsFunc x omega omega) (hsx : ConvR s x)
    (hc : ∀ n, n ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → rhO l j (app s i) n = rhO l j (app s N) n) : HasOTail l j x := by
  obtain ⟨a, ha, h1⟩ := exists_fn_of_unique (R := fun n β => ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → rhO l j (app s i) n = β) (omega : V)
    (fun n hn => (hc n hn).elim fun N hN => ⟨_, N, hN⟩) fun n _ β γ ⟨N, hN, h1⟩ ⟨M, hM, h2⟩ => by
      obtain ⟨K, hK, h3, h4⟩ := exists_omega_max hN hM
      rw [← h1 K hK h3, ← h2 K hK ((isOrd_of_mem_omega hK).1 _ h4)]
  refine ⟨a, ha, fun n hn _ => ?_⟩
  have hn1 := succ_mem_omega hn
  obtain ⟨N₁, hN₁, h2⟩ := h1 n hn
  obtain ⟨N₂, hN₂, h3⟩ := h1 _ hn1
  obtain ⟨N₃, hN₃, h4⟩ := hsx.exists_rst_sys hs hx hn1
  obtain ⟨M, hM, h5, h6⟩ := exists_omega_max hN₁ hN₂
  obtain ⟨K, hK, h7, h8⟩ := exists_omega_max hM hN₃
  have h9 := h4 K hK ((isOrd_of_mem_omega hK).1 _ h8)
  have h10 : rst (app s K) n = rst x n := by rw [← rst_rst (subset_succ_self n), h9, rst_rst (subset_succ_self n)]
  rw [← h2 K hK (Subset.trans h5 h7), ← h3 K hK (Subset.trans ((isOrd_of_mem_omega hM).1 _ h6) h7), ← h9, ← h10]
  exact ⟨h.rhO_mem (hs K hK) hn (hst K hK), h.rhO_succ_mem (hs K hK) hn (hst K hK)⟩

/-- The sequence of the functions `x ↦ rhO l j x m` on `B`. -/
noncomputable def rkH (l j B : V) : V := lam omega fun m => lam B fun x => rhO l j x m

@[defn] protected theorem DT.rkH {k : ℕ} {f g h : (Fin k → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => rkH (f c) (g c) (h c) := by unfold SetModel.rkH; prove_def

@[defnu] protected theorem UT.rkH {k : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => rkH (f A c) (g A c) (h A c) := by
  unfold SetModel.rkH; prove_up

variable {B : V}

theorem app_rkH (hn : n ∈ (omega : V)) (hx : x ∈ B) : app (app (rkH l j B) n) x = rhO l j x n := by rw [rkH, app_lam hn, app_lam hx]

/-- **The ranks form a semiscale** on the set `B` of the reals with tails. -/
theorem IsOrdSys.isSemiscale (h : IsOrdSys l j) (hB : B ⊆ Rl V) (hBt : ∀ x, IsFunc x omega omega → (HasOTail l j x ↔ x ∈ B)) : IsSemiscale (rkH l j B) B where
  sub := hB
  isFn m hm := by rw [rkH, app_lam hm]; exact isFn_lam _
  isOrd m x hm hx := by rw [app_rkH hm hx]; exact isOrd_lst _
  lim s x hs hx hsx hc := by
    have hs' : ∀ i, i ∈ (omega : V) → IsFunc (app s i) omega omega := fun i hi => mem_Rl.1 (hB _ (hs.app_mem hi))
    refine (hBt x (mem_Rl.1 hx)).1 (h.hasOTail_of_conv hs' (fun i hi => (hBt _ (hs' i hi)).2 (hs.app_mem hi)) (mem_Rl.1 hx) hsx fun n hn => ?_)
    obtain ⟨N, hN, h1⟩ := hc n hn
    refine ⟨N, hN, fun i hi hNi => ?_⟩
    rw [← app_rkH hn (hs.app_mem hi), ← app_rkH hn (hs.app_mem hN)]; exact h1 i hi hNi

/-- The set of the reals that satisfy `RankLe` codes the comparison of the ranks. -/
theorem mem_rankLe_iff (hB : B ⊆ Rl V) (hBt : ∀ x, IsFunc x omega omega → (HasOTail l j x ↔ x ∈ B)) (hn : n ∈ (omega : V)) (hx : x ∈ B) (hy : y ∈ B) :
    jn (cstR n) (jn x y) ∈ sep (Rl V) (RankLe l j) ↔ app (app (rkH l j B) n) x ⊆ app (app (rkH l j B) n) y := by
  have hx' := hB x hx
  have hy' := hB y hy
  rw [mem_sep, and_iff_right (jn_mem (cstR_mem hn) (jn_mem hx' hy')), rankLe_mk hn hx' hy', app_rkH hn hx, app_rkH hn hy,
    and_iff_right ⟨(hBt x (mem_Rl.1 hx')).2 hx, (hBt y (mem_Rl.1 hy')).2 hy⟩]

end ZF

/-! ### Outer models -/

namespace EndEmb

section ZF

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {l j n A : W}

theorem map_olS (l : W) : e (olS l) = olS (e l) := by
  rw [olS, olS, e.map_bigU (F' := fun s => app (e l) s) fun s _ => e.map_app l s, e.map_FinSeq, e.map_omega]

theorem isOrdSys_iff : IsOrdSys (e l) (e j) ↔ IsOrdSys l j := by
  constructor
  · refine fun h => ⟨fun s hs => ?_, fun n s α hn hs hα => ?_⟩
    · rw [← e.isOrd_iff, e.map_app]; exact h.ord _ (by rw [← e.map_omega, ← e.map_FinSeq, e.mem_iff]; exact hs)
    · rw [← e.mem_iff, e.map_app, e.map_app, e.map_app]
      refine h.map (e n) _ _ (e.mem_omega_iff.2 hn) (by rw [← e.map_succ, ← e.map_omega, e.isFunc_iff]; exact hs) ?_
      rw [← e.map_rst, ← e.map_app, e.mem_iff]; exact hα
  · refine fun h => ⟨fun s hs => ?_, fun n s α hn hs hα => ?_⟩
    · rw [← e.map_omega, ← e.map_FinSeq] at hs
      obtain ⟨s, hs', rfl⟩ := e.mem_map.1 hs
      rw [← e.map_app, e.isOrd_iff]; exact h.ord s hs'
    · obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
      rw [← e.map_succ, ← e.map_omega] at hs
      obtain ⟨s, hs', rfl⟩ := e.exists_fin_func (succ_mem_omega hn') hs
      rw [← e.map_rst, ← e.map_app] at hα
      obtain ⟨α, hα', rfl⟩ := e.mem_map.1 hα
      rw [← e.map_app, ← e.map_app, ← e.map_app, e.mem_iff]; exact h.map n s α hn' hs' hα'

/-- The projection of the tree of the tails, in an outer model. -/
theorem mem_proj_tailT (hn : n ∈ (omega : W)) {x : U} : x ∈ proj (e (tailT l j n A)) (e (olS l)) ↔
    IsFunc x omega omega ∧ ∃ a, IsOTail (e l) (e j) x (e n) a ∧ app a (e n) ∈ e A := by
  classical
  rw [tailT, e.mem_proj_iniTree_iff (by prove_def)]
  refine and_congr_right fun hx => ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨a, ha, hA⟩ => ?_⟩
  · -- the values of a branch
    have key : ∀ i, i ∈ (omega : W) → (i = n → app y (e i) ∈ e A) ∧ (n ⊆ i → app y (e i) ∈ app (e l) (rst x (e i)) ∧
        app y (succ (e i)) ∈ app (app (e j) (rst x (succ (e i)))) (app y (e i))) := fun i hi => by
      have hi1 := succ_mem_omega hi
      have hi2 := mem_omega_subset (succ_mem_omega hi1)
      obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hx hi1
      obtain ⟨t, ht, ht'⟩ := e.exists_rst hy hi1
      have h1 : i ∈ succ (succ i) := mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))
      have h2 : succ i ∈ succ (succ i) := mem_succ.2 (.inr rfl)
      have h3 : ∀ m, m ∈ succ (succ i) → e (app t m) = app y (e m) := fun m hm => by
        rw [e.map_app, ht', hy.app_rst (mem_omega_subset (e.mem_omega_iff.2 (succ_mem_omega hi1))) (e.mem_iff.2 hm)]
      have h4 : ∀ m, m ∈ succ (succ i) → e (rst s m) = rst x (e m) := fun m hm => by
        rw [e.map_rst, hs', rst_rst (e.subset_iff.2 ((isOrd_of_mem_omega (succ_mem_omega hi1)).1 _ hm))]
      have h5 := h _ s t hi1 hs ht hs' ht' i h1
      rw [← e.map_succ, ← h3 i h1, ← h3 _ h2, ← h4 i h1, ← h4 _ h2, ← e.map_app, ← e.map_app, ← e.map_app, e.mem_iff, e.mem_iff, e.mem_iff]
      exact ⟨h5.1, fun hni => ⟨(h5.2 hni).1, (h5.2 hni).2 h2⟩⟩
    refine ⟨y, ⟨hy.isFn, fun i hi hni => ?_⟩, (key n hn).1 rfl⟩
    obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
    exact (key i hi').2 (e.subset_iff.1 hni)
  · -- a tail with a constant value below level `n`
    have hn' := e.mem_omega_iff.2 hn
    have hl : ∀ i, i ∈ (omega : U) → e n ⊆ i → app a i ∈ e (olS l) := fun i hi hni => by
      rw [e.map_olS]; exact mem_olS.2 ⟨_, hx.rst_mem_FinSeq hi, (ha.2 i hi hni).1⟩
    let y : U := lam omega fun i => if e n ⊆ i then app a i else app a (e n)
    have hy1 : ∀ i, i ∈ (omega : U) → e n ⊆ i → app y i = app a i := fun i hi hni => by
      rw [show app y i = _ from app_lam hi, ite_eq_left hni]
    have hy : IsFunc y omega (e (olS l)) := (isFn_lam _).isFunc fun i hi => by
      rw [app_lam hi]
      split_ifs with h1
      · exact hl i hi h1
      · exact hl _ hn' (Subset.refl _)
    refine ⟨y, hy, fun k s t hk hs ht hs' ht' i hi => ?_⟩
    have hk1 := succ_mem_omega hk
    have hiω := mem_omega_subset hk1 i hi
    have h3 : ∀ m, m ∈ succ k → e (app t m) = app y (e m) := fun m hm => by
      rw [e.map_app, ht', hy.app_rst (mem_omega_subset (e.mem_omega_iff.2 hk1)) (e.mem_iff.2 hm)]
    have h4 : ∀ m, m ∈ succ k → e (rst s m) = rst x (e m) := fun m hm => by
      rw [e.map_rst, hs', rst_rst (e.subset_iff.2 ((isOrd_of_mem_omega hk1).1 _ hm))]
    refine ⟨fun h => ?_, fun hni => ?_⟩
    · subst h
      rw [← e.mem_iff, h3 _ hi, hy1 _ hn' (Subset.refl _)]; exact hA
    · have h5 := ha.2 _ (e.mem_omega_iff.2 hiω) (e.subset_iff.2 hni)
      refine ⟨?_, fun hi1 => ?_⟩
      · rw [← e.mem_iff, h3 _ hi, hy1 _ (e.mem_omega_iff.2 hiω) (e.subset_iff.2 hni), e.map_app, h4 _ hi]; exact h5.1
      · rw [← e.mem_iff, h3 _ hi1, hy1 _ (e.mem_omega_iff.2 (succ_mem_omega hiω)) (e.subset_iff.2 (Subset.trans hni (subset_succ_self i))), e.map_app, e.map_app, h4 _ hi1, h3 _ hi,
          hy1 _ (e.mem_omega_iff.2 hiω) (e.subset_iff.2 hni), e.map_succ]
        exact h5.2

/-- The projection of the tree of an ordinal system, in an outer model. -/
theorem mem_proj_oTree {x : U} : x ∈ proj (e (oTree l j)) (e (olS l)) ↔ IsFunc x omega omega ∧ HasOTail (e l) (e j) x := by
  rw [oTree, e.mem_proj_tailT empty_mem_omega, e.map_empty]
  refine and_congr_right fun hx => ⟨fun ⟨a, ha, _⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, ha, ?_⟩⟩
  rw [e.map_olS]; exact mem_olS.2 ⟨_, hx.rst_mem_FinSeq empty_mem_omega, (ha.2 _ empty_mem_omega (Subset.refl _)).1⟩

end ZF

section ZFC

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZFC W] [IsZF U] (e : EndEmb W U) {l j n x α v : W}

/-- **Absoluteness of tails.** -/
theorem oTailAt_iff (hx : IsFunc x omega omega) (hn : n ∈ (omega : W)) : OTailAt (e l) (e j) (e x) (e n) (e α) ↔ OTailAt l j x n α := by
  have h1 := e.mem_proj_iff (x := x) (isTreeOn_tailT l j n (upair α α))
  have h2 := (EndEmb.id W).mem_proj_tailT (l := l) (j := j) (A := upair α α) hn (x := x)
  simp only [id_apply] at h2
  rw [h2, e.mem_proj_tailT hn, and_iff_right hx, and_iff_right (e.isReal_iff.2 hx)] at h1
  simp only [e.map_upair, mem_upair, or_self] at h1
  exact h1

theorem hasOTail_iff (hx : IsFunc x omega omega) : HasOTail (e l) (e j) (e x) ↔ HasOTail l j x := by
  constructor
  · rintro ⟨a, ha⟩
    have h1 := (ha.2 _ empty_mem_omega (Subset.refl _)).1
    rw [← e.map_empty, ← e.map_rst, ← e.map_app] at h1
    obtain ⟨α, -, h2⟩ := e.mem_map.1 h1
    obtain ⟨b, hb, -⟩ := (e.oTailAt_iff (l := l) (j := j) (α := α) hx empty_mem_omega).1 ⟨a, by rwa [e.map_empty], h2⟩
    exact ⟨b, hb⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb, -⟩ := (e.oTailAt_iff (l := l) (j := j) (α := app a ∅) hx empty_mem_omega).2 ⟨a, ha, rfl⟩
    exact ⟨b, by rwa [e.map_empty] at hb⟩

theorem map_rhO (hx : IsFunc x omega omega) (hn : n ∈ (omega : W)) : e (rhO l j x n) = rhO (e l) (e j) (e x) (e n) :=
  e.map_lst (fun _ => e.oTailAt_iff hx hn) fun β hβ => by
    have h1 := hβ.mem (e.mem_omega_iff.2 hn)
    rw [← e.map_rst, ← e.map_app] at h1
    obtain ⟨α, -, h2⟩ := e.mem_map.1 h1
    exact ⟨α, h2⟩

/-- **Absoluteness of the comparison of the ranks.** -/
theorem rankLe_iff : RankLe (e l) (e j) (e v) ↔ RankLe l j v := by
  unfold RankLe
  rw [e.mem_Rl_iff, ← e.map_evn, ← e.map_tg, ← e.map_cstR, e.eq_iff, ← e.map_odd, ← e.map_evn, ← e.map_odd]
  refine and_congr_right fun ⟨hv, _⟩ => ?_
  have hx := mem_Rl.1 (evn_mem (odd_mem hv))
  have hy := mem_Rl.1 (odd_mem (odd_mem hv))
  rw [e.hasOTail_iff hx, e.hasOTail_iff hy, ← e.map_rhO hx (tg_mem hv), ← e.map_rhO hy (tg_mem hv), e.subset_iff]

end ZFC

end EndEmb

/-! ### The ordinals of a system of ultrafilters -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The function that assigns to a finite sequence `s` of natural numbers the ordinal of the functions from `Z` to `χ` modulo the ultrafilter `μ_s`. -/
noncomputable def olF (Z χ μ : V) : V := lam (FinSeq omega) fun s => jO Z χ (app μ s)

@[defn] protected theorem DT.olF {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => olF (f c) (g c) (h c) := by unfold SetModel.olF; prove_def

/-- The function that assigns to a finite sequence `s` of length `k + 1` the map from the ordinal of `s ↾ k` to the ordinal of `s` that is given by the restriction `u ↦ u ↾ k` on `Z`. -/
noncomputable def ojF (Z χ μ : V) : V := lam (FinSeq omega) fun s =>
  lam (jO Z χ (app μ (rst s (sUnion (dom s))))) fun α => jj Z χ (app μ (rst s (sUnion (dom s)))) (app μ s) (sUnion (dom s)) α

@[defn] protected theorem DT.ojF {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => ojF (f c) (g c) (h c) := by unfold SetModel.ojF; prove_def

variable {Z χ μ s k α : V}

theorem app_olF (hs : s ∈ FinSeq (omega : V)) : app (olF Z χ μ) s = jO Z χ (app μ s) := app_lam hs

theorem app_ojF (hk : k ∈ (omega : V)) (hs : IsFunc s (succ k) omega) (hα : α ∈ jO Z χ (app μ (rst s k))) :
    app (app (ojF Z χ μ) s) α = jj Z χ (app μ (rst s k)) (app μ s) k α := by
  have h1 : sUnion (dom s) = k := by rw [hs.dom_eq, sUnion_succ (isOrd_of_mem_omega hk).1]
  rw [ojF, app_lam (mem_FinSeq.2 ⟨_, succ_mem_omega hk, hs⟩), h1, app_lam hα]

end Defs

section Uniform

variable {n : ℕ} {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.olF (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UT fun A c => olF (f₁ A c) (f₂ A c) (f₃ A c) := by unfold SetModel.olF; prove_up

@[defnu] protected theorem UT.ojF (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UT fun A c => ojF (f₁ A c) (f₂ A c) (f₃ A c) := by unfold SetModel.ojF; prove_up

end Uniform

section Ultrafilters

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Z U : V}

theorem IsCM.isUltOn (h : IsCM κ Z U) (hκ : IsLim κ) (hω : omega ∈ κ) : IsUltOn Z U where
  sub := h.sub
  up := h.up
  inter _ _ := h.inter_mem hκ hω
  dich _ hX := or_iff_not_imp_left.2 (h.compl_mem hκ hω hX)
  ne h0 := (h.exists_mem (ord_mem_Vs hκ (empty_mem_lim hκ)) h0).elim fun z hz => notMem_empty z hz

/-- The functions from `Z` to an ordinal are prewellordered modulo an ultrafilter that is closed under countable intersections. -/
theorem IsCM.isUlp (h : IsCM κ Z U) (hκ : IsLim κ) (hω : omega ∈ κ) {l : V} (hl : IsOrd l) : IsUlp Z l U := by
  have hU := h.isUltOn hκ hω
  have hO : ∀ {f u}, f ∈ funcs Z l → u ∈ Z → IsOrd (app f u) := fun hf hu => hl.mem ((mem_funcs.1 hf).app_mem hu)
  have hm : ∀ {f g u}, u ∈ sep Z (fun u => app f u ⊆ app g u) ↔ u ∈ Z ∧ app f u ⊆ app g u := mem_sep
  refine ⟨hU, hl, exists_norm (X := funcs Z l) (R := fun f g => sep Z (fun u => app f u ⊆ app g u) ∈ U) (fun f g hf hg => ?_) (fun f g k _ _ _ h1 h2 => ?_) fun B hB ⟨x₀, hx₀⟩ => ?_⟩
  · refine hU.of_cover hU.top_mem (fun u hu => (hm.1 hu).1) (fun u hu => (hm.1 hu).1) fun u hu => ?_
    rcases (hO hf hu).trichotomy (hO hg hu) with h1 | h1 | h1
    · exact .inl (hm.2 ⟨hu, (hO hg hu).1 _ h1⟩)
    · exact .inl (hm.2 ⟨hu, h1 ▸ Subset.refl _⟩)
    · exact .inr (hm.2 ⟨hu, (hO hf hu).1 _ h1⟩)
  · refine hU.sep_of (hU.inter _ _ h1 h2) (by prove_def) fun u hu => ?_
    obtain ⟨h3, h4⟩ := mem_inter.1 hu
    exact fun z hz => (hm.1 h4).2 z ((hm.1 h3).2 z hz)
  · by_contra hcon
    push Not at hcon
    have hDB : ∀ x, x ∈ B → ∃ y, y ∈ B ∧ sep Z (fun u => app y u ∈ app x u) ∈ U := fun x hx => by
      obtain ⟨y, hy, h1⟩ := hcon x hx
      refine ⟨y, hy, hU.sep_of ((hU.sdiff_mem_iff fun u hu => (hm.1 hu).1).2 h1) (by prove_def) fun u hu => ?_⟩
      obtain ⟨h2, h3⟩ := mem_sdiff.1 hu
      by_contra h4
      exact h3 (hm.2 ⟨h2, ((hO (hB y hy) h2).not_mem_iff (hO (hB x hx) h2)).1 h4⟩)
    obtain ⟨F, hF, -, hF1⟩ := exists_dc (S := B) (R := fun _ x y => sep Z (fun u => app y u ∈ app x u) ∈ U) (by prove_def) hx₀ fun _ _ x hx => hDB x hx
    have hB1 : ∀ m, m ∈ (omega : V) → app (lam omega fun m => sep Z fun u => app (app F (succ m)) u ∈ app (app F m) u) m = sep Z fun u => app (app F (succ m)) u ∈ app (app F m) u :=
      fun m hm => app_lam hm
    obtain ⟨u, hu⟩ := hU.nonempty (h.inter omega _ (ord_mem_Vs hκ hω) fun m hm => (hB1 m hm).symm ▸ hF1 m hm)
    obtain ⟨hu, h1⟩ := (mem_sep).1 hu
    refine not_descending_from (F := fun m => app (app F m) u) (by prove_def) empty_mem_omega fun m hm _ => ?_
    have h2 := h1 m hm
    rw [hB1 m hm] at h2
    exact ((mem_sep).1 h2).2

end Ultrafilters

/-! ### The ordinals of a homogeneity system -/

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {κ Z Y T μ χ x s k f g : V}

section

variable (h : IsHomSys κ Z omega Y T μ) (hκ : IsLim κ) (hω : omega ∈ κ) (hZ : ∀ u k, u ∈ Z → k ∈ (omega : V) → rst u k ∈ Z) (hχ : IsOrd χ)
include h hκ hω hχ

theorem IsHomSys.isUlp (hs : s ∈ FinSeq (omega : V)) : IsUlp Z χ (app μ s) := (h.cm s hs).isUlp hκ hω hχ

include hZ

/-- The comparison of functions along the restriction of a finite sequence. -/
theorem IsHomSys.ur_mem_ojF_iff (hk : k ∈ (omega : V)) (hs : IsFunc s (succ k) omega) (hf : f ∈ funcs Z χ) (hg : g ∈ funcs Z χ) :
    ur Z χ (app μ s) g ∈ app (app (ojF Z χ μ) s) (ur Z χ (app μ (rst s k)) f) ↔ sep Z (fun u => app g u ∈ app f (rst u k)) ∈ app μ s := by
  have hs1 : s ∈ FinSeq (omega : V) := mem_FinSeq.2 ⟨_, succ_mem_omega hk, hs⟩
  have hs2 : rst s k ∈ FinSeq (omega : V) := rst_mem_FinSeq_of_mem_omega hs1 hk
  have h1 := h.isUlp hκ hω hχ hs2
  rw [app_ojF hk hs (h1.ur_mem_jO hf), h1.ur_mem_jj_iff (h.isUlp hκ hω hχ hs1) (fun u hu => hZ u k hu hk) (h.coh s hs1 k (hs.dom_eq ▸ mem_succ.2 (.inr rfl))) hf hg]

/-- The ordinals and the maps of a homogeneity system form an ordinal system. -/
theorem IsHomSys.isOrdSys : IsOrdSys (olF Z χ μ) (ojF Z χ μ) where
  ord s hs := by rw [app_olF hs]; exact (h.isUlp hκ hω hχ hs).isOrd_jO
  map k s α hk hs hα := by
    have hs1 : s ∈ FinSeq (omega : V) := mem_FinSeq.2 ⟨_, succ_mem_omega hk, hs⟩
    have hs2 : rst s k ∈ FinSeq (omega : V) := rst_mem_FinSeq_of_mem_omega hs1 hk
    rw [app_olF hs2] at hα
    rw [app_olF hs1, app_ojF hk hs hα]
    exact (h.isUlp hκ hω hχ hs2).jj_mem_jO (h.isUlp hκ hω hχ hs1) (fun u hu => hZ u k hu hk) (h.coh s hs1 k (hs.dom_eq ▸ mem_succ.2 (.inr rfl))) hα

/-- A real with a tail of the ordinals is not in the projection of the tree. -/
theorem IsHomSys.not_mem_proj (hx : IsFunc x omega omega) (hxt : HasOTail (olF Z χ μ) (ojF Z χ μ) x) : x ∉ proj T Y := by
  obtain ⟨a, -, ha⟩ := hxt
  have h0 : ∀ i, i ∈ (omega : V) → (∅ : V) ⊆ i := fun _ _ z hz => (notMem_empty z hz).elim
  -- functions that represent the ordinals of the tail
  obtain ⟨F, -, hF⟩ := exists_fn (R := fun n f => f ∈ funcs Z χ ∧ ur Z χ (app μ (rst x n)) f = app a n) omega fun n hn => by
    have h1 := (ha n hn (h0 n hn)).1
    rw [app_olF (hx.rst_mem_FinSeq hn)] at h1
    exact (h.isUlp hκ hω hχ (hx.rst_mem_FinSeq hn)).mem_jO.1 h1
  have hy1 : ∀ n, n ∈ (omega : V) → app (lam omega fun n => n) n = n := fun n hn => app_lam hn
  have hy : IsFunc (lam (omega : V) fun n => n) omega omega := (isFn_lam _).isFunc fun n hn => by rwa [hy1 n hn]
  refine h.not_mem_projM (π := F) (α := omega) ((mem_proj_iniTree_iff (by prove_def)).2 ⟨hx, _, hy, fun k hk n hn => ?_⟩)
  have hk1 := succ_mem_omega hk
  have hk2 := mem_omega_subset hk1
  have hnω := mem_omega_subset hk n hn
  have hn1 : succ n ∈ succ k := ((isOrd_of_mem_omega (succ_mem_omega hnω)).mem_succ_iff (isOrd_of_mem_omega hk)).2 (succ_subset_of_mem hk hn)
  have h2 := (ha n hnω (h0 n hnω)).2
  have h3 := isFunc_rst_succ hx hnω
  have h4 : rst (rst x (succ n)) n = rst x n := rst_rst (subset_succ_self n)
  rw [← (hF n hnω).2, ← (hF _ (succ_mem_omega hnω)).2, ← h4, h.ur_mem_ojF_iff hκ hω hZ hχ hnω h3 (hF n hnω).1 (hF _ (succ_mem_omega hnω)).1] at h2
  rwa [hy.app_rst hk2 hn1, hy.app_rst hk2 (mem_succ.2 (.inl hn)), hy1 _ (succ_mem_omega hnω), hy1 n hnω, rst_rst ((isOrd_of_mem_omega hk1).1 _ hn1)]

end

/-- **Tails in small extensions.** A real of `V[G]` that is not in the projection of `T` has a tail of the ordinals of the homogeneity system. -/
theorem IsHomSys.hasOTail_chk {ℙ : ForcingNotion V} (G : Generic ℙ) (h : IsHomSys κ Z omega Y T μ) (hκ : IsLim κ) (hω : omega ∈ κ)
    (hZ : ∀ u k, u ∈ Z → k ∈ (omega : V) → rst u k ∈ Z) (hP : ℙ.P ∈ Vs κ) (hχ : SmallCard χ) (hZχ : SizeLt Z χ) (hPχ : SizeLt ℙ.P χ) {x : G.Ext}
    (hx : IsFunc x omega omega) (hxT : x ∉ proj (G.chkEmb T) (G.chkEmb Y)) : HasOTail (G.chkEmb (olF Z χ μ)) (G.chkEmb (ojF Z χ μ)) x := by
  let e := G.chkEmb
  obtain ⟨α, π, -, hπ, hran, -⟩ := exists_ordinal_enum (funcs Z χ)
  have hπ' : ∀ ξ, ξ ∈ α → app π ξ ∈ funcs Z χ := fun ξ hξ => hran ▸ mem_ran.2 ⟨ξ, hπ.opair_app_mem hξ⟩
  obtain ⟨ρ, -, hρ⟩ := exists_fn (R := fun z ξ => ξ ∈ α ∧ app π ξ = z) (funcs Z χ) fun z hz => by
    obtain ⟨ξ, hξ⟩ := mem_ran.1 (hran ▸ hz)
    obtain ⟨ξ', hξ', h1⟩ := hπ.mem_iff.1 hξ
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    exact ⟨ξ, hξ', rfl⟩
  obtain ⟨-, y, hy, h1⟩ := (e.mem_proj_iniTree_iff (Y := α) (C := CondD Z μ π) (by prove_def)).1 (h.mem_proj_chk G hκ hω hP hχ hZχ hPχ hρ hx hxT)
  -- the ordinals of the functions
  obtain ⟨R, hR⟩ : ∃ R : V, ∀ s ξ, s ∈ FinSeq (omega : V) → ξ ∈ α → app R (opair s ξ) = ur Z χ (app μ s) (app π ξ) :=
    ⟨lam (prod (FinSeq omega) α) fun p => ur Z χ (app μ (pfst p)) (app π (psnd p)), fun s ξ hs hξ => by rw [app_lam (opair_mem_prod.2 ⟨hs, hξ⟩), pfst_opair, psnd_opair]⟩
  have ha1 : ∀ i, i ∈ (omega : G.Ext) → app (lam omega fun i => app (e R) (opair (rst x i) (app y i))) i = app (e R) (opair (rst x i) (app y i)) := fun i hi => app_lam hi
  refine ⟨lam omega fun i => app (e R) (opair (rst x i) (app y i)), isFn_lam _, fun i hi _ => ?_⟩
  obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
  have hi1 := succ_mem_omega hi'
  obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hx hi1
  obtain ⟨t, ht, ht'⟩ := e.exists_rst hy hi1
  have h2 : i ∈ succ (succ i) := mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))
  have h3 : succ i ∈ succ (succ i) := mem_succ.2 (.inr rfl)
  have h4 : ∀ m, m ∈ succ (succ i) → app y (e m) = e (app t m) := fun m hm => by
    rw [e.map_app, ht', hy.app_rst (mem_omega_subset (e.mem_omega_iff.2 (succ_mem_omega hi1))) (e.mem_iff.2 hm)]
  have h5 : ∀ m, m ∈ succ (succ i) → rst x (e m) = e (rst s m) := fun m hm => by
    rw [e.map_rst, hs', rst_rst (e.subset_iff.2 ((isOrd_of_mem_omega (succ_mem_omega hi1)).1 _ hm))]
  have h6 : ∀ m, m ∈ succ (succ i) → rst s m ∈ FinSeq (omega : V) := fun m hm =>
    mem_FinSeq.2 ⟨m, mem_omega_subset (succ_mem_omega hi1) m hm, hs.rst ((isOrd_of_mem_omega (succ_mem_omega hi1)).1 _ hm)⟩
  have h7 : ∀ m, m ∈ succ (succ i) → app (e R) (opair (rst x (e m)) (app y (e m))) = e (ur Z χ (app μ (rst s m)) (app π (app t m))) := fun m hm => by
    rw [h4 m hm, h5 m hm, ← e.map_opair, ← e.map_app, hR _ _ (h6 m hm) (ht.app_mem hm)]
  have hf : ∀ m, m ∈ succ (succ i) → app π (app t m) ∈ funcs Z χ := fun m hm => hπ' _ (ht.app_mem hm)
  have h8 := h1 _ s t hi1 hs ht hs' ht' i (mem_succ.2 (.inr rfl))
  rw [ha1 _ hi, ← e.map_succ, ha1 _ (e.mem_omega_iff.2 hi1), h7 i h2, h7 _ h3, h5 i h2, h5 _ h3, ← e.map_app, ← e.map_app, ← e.map_app, e.mem_iff, e.mem_iff, app_olF (h6 i h2)]
  refine ⟨(h.isUlp hκ hω hχ.isOrd (h6 i h2)).ur_mem_jO (hf i h2), ?_⟩
  have h9 := (h.ur_mem_ojF_iff hκ hω hZ hχ.isOrd hi' (hs.rst ((isOrd_of_mem_omega (succ_mem_omega hi1)).1 _ h3)) (hf i h2) (hf _ h3)).2 h8
  rwa [rst_rst (subset_succ_self i)] at h9

/-- **The tree of the ordinals complements the homogeneous tree.** One tree `T₀`, with the projection of `T`, and the tree of the ordinals of the homogeneity system are complementing trees for all
forcing notions in `V_κ`. -/
theorem IsHomSys.isCompl_oTree [Countable V] (h : IsHomSys κ Z omega Y T μ) (hκ : IsLim κ) (hω : omega ∈ κ) (hZ : ∀ u k, u ∈ Z → k ∈ (omega : V) → rst u k ∈ Z)
    (hχ : SmallCard χ) (hZχ : SizeLt Z χ) (hκχ : SizeLt (Vs κ) χ) :
    ∃ T₀ α, olS (olF Z χ μ) ⊆ α ∧ ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs κ → IsCompl ℙ (Rl V \ proj T Y) (oTree (olF Z χ μ) (ojF Z χ μ)) T₀ α := by
  -- the pairs in `T`
  obtain ⟨T', hT', hT⟩ : ∃ T', (∀ s u, opair s u ∈ T' ↔ opair s u ∈ T) ∧ ∀ z, z ∈ T' → ∃ s u, z = opair s u :=
    ⟨sep T fun z => ∃ s u, z = opair s u, fun s u => (mem_sep).trans (and_iff_left ⟨s, u, rfl⟩), fun z hz => ((mem_sep).1 hz).2⟩
  have hpr : proj T Y = proj T' Y := ext fun x => by simp only [mem_proj, IsBranch, hT']
  rw [hpr]
  replace h := h.congr hT'
  clear hT' hpr
  have hTY := h.isTreeOn hT
  obtain ⟨β, hβ, ⟨f, hf⟩, -⟩ := exists_card Y
  have hsys := h.isOrdSys hκ hω hZ hχ.isOrd
  have hL : olS (olF Z χ μ) ⊆ olS (olF Z χ μ) ∪ β := fun z hz => mem_union.2 (.inl hz)
  have hR : β ⊆ olS (olF Z χ μ) ∪ β := fun z hz => mem_union.2 (.inr hz)
  have hO := isTreeOn_oTree (olF Z χ μ) (ojF Z χ μ)
  have hT₀ := isTreeOn_ordTree f T' Y β
  refine ⟨ordTree f T' Y β, olS (olF Z χ μ) ∪ β, hL, fun ℙ hP => IsCompl.of_forall (fun x hx => (mem_sdiff.1 hx).1) (hsys.isOrd_olS.union hβ.1) (hO.mono hL) (hT₀.mono hR)
    (fun x hx => ?_) (fun x hx => ?_) fun G x hx => ?_⟩
  · rw [hO.proj_eq hL] at hx
    obtain ⟨hx, h1⟩ := ((EndEmb.id V).mem_proj_oTree).1 hx
    exact mem_sdiff.2 ⟨mem_Rl.2 hx, h.not_mem_proj hκ hω hZ hχ.isOrd hx h1⟩
  · rw [hT₀.proj_eq hR] at hx
    exact fun h1 => (mem_sdiff.1 h1).2 (((EndEmb.id V).proj_ordTree hTY hf) ▸ hx)
  · rw [(G.chkEmb.isTreeOn hO).proj_eq (G.chkEmb.subset_iff.2 hL), (G.chkEmb.isTreeOn hT₀).proj_eq (G.chkEmb.subset_iff.2 hR), G.chkEmb.proj_ordTree hTY hf, G.chkEmb.mem_proj_oTree]
    by_cases hxT : x ∈ proj (G.chkEmb T') (G.chkEmb Y)
    · exact .inr hxT
    · exact .inl ⟨hx, h.hasOTail_chk G hκ hω hZ hP hχ hZχ (SmallCard.subset (SetModel.isTrans_Vs hκ.1 _ hP) hκχ) hx hxT⟩

/-- The forcing notion with one condition. -/
noncomputable def oneF (V : Type u) [L.Structure V] [IsZF V] : ForcingNotion V where
  P := upair ∅ ∅
  R := upair (opair ∅ ∅) (opair ∅ ∅)
  isPoset := by
    have h1 : ∀ p : V, p ∈ upair (∅ : V) ∅ → p = ∅ := fun p hp => by rwa [mem_upair, or_self] at hp
    have h2 : Le (upair (∅ : V) ∅) (upair (opair ∅ ∅) (opair ∅ ∅)) ∅ ∅ := ⟨by simp, by simp, by simp⟩
    exact ⟨⟨∅, by simp⟩, fun p hp => by rw [h1 p hp]; exact h2, fun p q r hpq hqr => by rw [h1 p hpq.1, h1 r hqr.2.1]; exact h2⟩

/-- The reals outside the projection of the homogeneous tree are the reals with a tail of the ordinals. -/
theorem IsHomSys.hasOTail_iff [Countable V] (h : IsHomSys κ Z omega Y T μ) (hκ : IsLim κ) (hω : omega ∈ κ) (hZ : ∀ u k, u ∈ Z → k ∈ (omega : V) → rst u k ∈ Z)
    (hχ : SmallCard χ) (hZχ : SizeLt Z χ) (hκχ : SizeLt (Vs κ) χ) (hx : IsFunc x omega omega) : HasOTail (olF Z χ μ) (ojF Z χ μ) x ↔ x ∉ proj T Y := by
  have h0 : (∅ : V) ∈ Vs κ := ord_mem_Vs hκ (empty_mem_lim hκ)
  obtain ⟨T₀, α, h1, h2⟩ := h.isCompl_oTree hκ hω hZ hχ hZχ hκχ
  have h3 := (h2 (oneF V) (upair_mem_Vs hκ h0 h0)).proj₀
  rw [(isTreeOn_oTree _ _).proj_eq h1] at h3
  have h4 := (EndEmb.id V).mem_proj_oTree (l := olF Z χ μ) (j := ojF Z χ μ) (x := x)
  simp only [EndEmb.id_apply] at h4
  rw [h3, mem_sdiff, and_iff_right (mem_Rl.2 hx), and_iff_right hx] at h4
  exact h4.symm

/-- **The ordinal system of a universally Baire set.** Let `B` be universally Baire, `δ' < δ` Woodin cardinals and `κ < δ'` a limit ordinal. The complement of `B` is the projection of a tree with a
homogeneity system `μ` for `κ`, and `B` is the set of the reals with a tail of the ordinals of `μ`. -/
theorem IsUB.exists_isHomSys [Countable V] {δ δ' B : V} (hB : IsUB B) (hδ : HasStrongEmb δ) (hδ' : HasStrongEmb δ') (hδδ : δ' ∈ δ) (hκ : IsLim κ) (hω : omega ∈ κ)
    (hκδ : κ ∈ δ') : ∃ Y T μ χ, IsHomSys κ (FinSeq Y) omega Y T μ ∧ proj T Y = Rl V \ B ∧ (SmallCard χ ∧ SizeLt (FinSeq Y) χ ∧ SizeLt (Vs κ) χ) ∧
      IsOrdSys (olF (FinSeq Y) χ μ) (ojF (FinSeq Y) χ μ) ∧ ∀ x, IsFunc x omega omega → (HasOTail (olF (FinSeq Y) χ μ) (ojF (FinSeq Y) χ μ) x ↔ x ∈ B) := by
  obtain ⟨Y, T, μ, h1, h2⟩ := hB.exists_homSys_compl hδ hδ' hδδ hκ.1 hω hκδ
  rw [projM_omega] at h2
  obtain ⟨χ, hχ, h3, h4⟩ := exists_smallCard_above (FinSeq Y) (Vs κ)
  have hZ : ∀ u k, u ∈ FinSeq Y → k ∈ (omega : V) → rst u k ∈ FinSeq Y := fun _ _ hu hk => rst_mem_FinSeq_of_mem_omega hu hk
  refine ⟨Y, T, μ, χ, h1, h2, ⟨hχ, h3, h4⟩, h1.isOrdSys hκ hω hZ hχ.isOrd, fun x hx => ?_⟩
  rw [h1.hasOTail_iff hκ hω hZ hχ h3 h4 hx, h2, mem_sdiff, and_iff_right (mem_Rl.2 hx), not_not]

end ZFC

end SetModel
