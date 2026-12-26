module

public import UltimateL.Basic.Suslin.SuslinTrees

/-!
# Infinitary codes for sets of reals

A *code* `S` on an ordinal `l` (`IsCode S l`) is a well-founded boolean circuit whose nodes are the elements of `l`. The natural numbers are the atoms: the atom `k` is true at the real `x` if
`k = pr n (app x n)` for some `n`, that is, `x` has the value coded by `k` (`Atm`). Every other node `i` has a set `app S i ⊆ i` of successors, and it is true at `x` if no successor of it is
true at `x` (`Tru`, `IsCode.tru_iff`). So the nodes express negations, and conjunctions and disjunctions of any length. `cdA S i` is the set of the reals at which the node `i` is true.

* `xC S l R N K C`: the code `S` with new nodes `xn l R N p` for the elements `p` of a well-ordered set `N`; the successors of the new node of `p` are the old nodes `j` with `⟨p, j⟩ ∈ K`, and
  the new nodes of the elements `q` with `⟨p, q⟩ ∈ C` (`isCode_xC`, `tru_xC_old`, `tru_xC_new`).
* `IsCode.exists_or`, `exists_joC`, `exists_code_bigU`: the codes of a sequence are parts of one code, and the union of the sets coded by them has a code.
* `IsSuslin.exists_code`: every Suslin set is `cdA S i` for a code `S` and a node `i`.
* `irr S l`: the code in which a successor `j` of a node is omitted if every real at which `j` is true makes an earlier successor of this node true. The nodes have the same truth values
  (`IsCode.tru_irr`), and each remaining successor is true at some real at which no earlier one is (`IsCode.exists_of_mem_irr`).
* `EndEmb.tru_iff`, `EndEmb.map_cdA`: truth is absolute between transitive models.

Everything is proved in ZF.

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 11.
-/

@[expose] public section

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Codes and truth -/

/-- The set `S` is a code on the ordinal `l`: the natural numbers are elements of `l`, and `S` is a function on `l` that sends each `i` to a subset of `i`. -/
structure IsCode (S l : V) : Prop where
  isOrd : IsOrd l
  omega_subset : omega ⊆ l
  isFn : IsFn S l
  sub : ∀ i, i ∈ l → app S i ⊆ i

theorem isCode_iff {S l : V} : IsCode S l ↔ IsOrd l ∧ omega ⊆ l ∧ IsFn S l ∧ ∀ i, i ∈ l → app S i ⊆ i :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

@[defn] protected theorem DP.isCode {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsCode (f c) (g c) := by simp only [isCode_iff]; prove_def

/-- The atom `k` is true at the real `x`: `k` codes a pair of a number `n` and the value of `x` at `n`. -/
def Atm (x k : V) : Prop := ∃ n, n ∈ (omega : V) ∧ k = pr n (app x n)

@[defn] protected theorem DP.atm {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => Atm (f c) (g c) := by unfold SetModel.Atm; prove_def

open Classical in
/-- The truth value of the node `i` of the code `S` at the real `x`. -/
noncomputable def evc (S x i : V) : V :=
  recV (fun i g => if (i ∈ (omega : V) ∧ Atm x i) ∨ (i ∉ (omega : V) ∧ ∀ j, j ∈ i → j ∈ app S i → app g j = ∅) then succ ∅ else ∅) i

open Classical in
@[defn] protected theorem DT.evc {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => evc (f c) (g c) (h c) := by
  unfold SetModel.evc; prove_def

/-- The node `i` of the code `S` is true at the real `x`. -/
def Tru (S x i : V) : Prop := evc S x i ≠ ∅

@[defn] protected theorem DP.tru {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => Tru (f c) (g c) (h c) := by
  unfold SetModel.Tru; prove_def

variable {S S' l l' x y i j k : V}

open Classical in
theorem tru_iff' : Tru S x i ↔ (i ∈ (omega : V) ∧ Atm x i) ∨ (i ∉ (omega : V) ∧ ∀ j, j ∈ i → j ∈ app S i → ¬ Tru S x j) := by
  have h1 : evc S x i = if (i ∈ (omega : V) ∧ Atm x i) ∨ (i ∉ (omega : V) ∧ ∀ j, j ∈ i → j ∈ app S i → app (lam i (evc S x)) j = ∅) then succ ∅ else ∅ :=
    recV_eq (H := fun i g => if (i ∈ (omega : V) ∧ Atm x i) ∨ (i ∉ (omega : V) ∧ ∀ j, j ∈ i → j ∈ app S i → app g j = ∅) then succ ∅ else ∅) i
  have h2 : (∀ j, j ∈ i → j ∈ app S i → app (lam i (evc S x)) j = ∅) ↔ ∀ j, j ∈ i → j ∈ app S i → ¬ Tru S x j :=
    forall_congr' fun j => imp_congr_right fun hj => imp_congr_right fun _ => by rw [app_lam hj, Tru, not_not]
  rw [h2] at h1
  rw [Tru, h1]
  split_ifs with h
  · exact iff_of_true (succ_ne_empty _) h
  · exact iff_of_false (fun h' => h' rfl) h

/-- An atom is true at the reals that have the value coded by it. -/
theorem tru_omega (hi : i ∈ (omega : V)) : Tru S x i ↔ Atm x i := by
  rw [tru_iff']; exact ⟨fun h => h.elim (·.2) fun h => (h.1 hi).elim, fun h => .inl ⟨hi, h⟩⟩

/-- A node that is not an atom is true if and only if its successors are not true. -/
theorem IsCode.tru_iff (h : IsCode S l) (hi : i ∈ l) (hi' : i ∉ (omega : V)) : Tru S x i ↔ ∀ j, j ∈ app S i → ¬ Tru S x j := by
  rw [tru_iff']
  exact ⟨fun h1 j hj => h1.elim (fun h2 => (hi' h2.1).elim) fun h2 => h2.2 j (h.sub i hi j hj) hj, fun h1 => .inr ⟨hi', fun j _ hj => h1 j hj⟩⟩

theorem IsCode.mem_of_mem (h : IsCode S l) (hi : i ∈ l) (hj : j ∈ app S i) : j ∈ l := h.isOrd.trans (h.sub i hi j hj) hi

/-- The real `x` has the value `m` at `n` if and only if the atom that codes this is true. -/
theorem atm_pr {n m : V} (hx : x ∈ Rl V) (hn : n ∈ (omega : V)) (hm : m ∈ (omega : V)) : Atm x (pr n m) ↔ app x n = m := by
  constructor
  · rintro ⟨n', hn', h⟩
    obtain ⟨rfl, rfl⟩ := pr_inj hn hm hn' ((mem_Rl.1 hx).app_mem hn') h
    rfl
  · rintro rfl; exact ⟨n, hn, rfl⟩

/-- The set of the reals at which the node `i` of the code `S` is true. -/
noncomputable def cdA (S i : V) : V := sep (Rl V) fun x => Tru S x i

@[defn] protected theorem DT.cdA {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => cdA (f c) (g c) := by unfold SetModel.cdA; prove_def

theorem mem_cdA : x ∈ cdA S i ↔ x ∈ Rl V ∧ Tru S x i := mem_sep

/-- Codes with the same successors below a node have the same truth values there. -/
theorem tru_congr {a : V} (ha : IsTrans a) (h : ∀ i, i ∈ a → i ∉ (omega : V) → ∀ j, j ∈ i → (j ∈ app S i ↔ j ∈ app S' i)) (hi : i ∈ a) : Tru S x i ↔ Tru S' x i := by
  refine mem_induction (P := fun i => i ∈ a → (Tru S x i ↔ Tru S' x i)) (by prove_def) (fun i ih hi => ?_) i hi
  rw [tru_iff', tru_iff']
  refine or_congr_right (and_congr_right fun hio => forall_congr' fun j => imp_congr_right fun hj => ?_)
  rw [h i hi hio j hj, ih j hj (ha i hi j hj)]

/-! ### New nodes -/

@[defn] protected theorem DT.addN {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => addN (f c) (g c) := by unfold SetModel.addN; prove_def

theorem mem_addN_iff {z : V} : z ∈ addN l k ↔ z ∈ l ∨ ∃ j, j ∈ k ∧ z ∈ succ (addN l j) := by rw [addN_eq, mem_union, mem_bigU]

theorem subset_addN (l k : V) : l ⊆ addN l k := fun _ hz => mem_addN_iff.2 (.inl hz)

theorem addN_mem_addN (hj : j ∈ k) : addN l j ∈ addN l k := mem_addN_iff.2 (.inr ⟨j, hj, mem_succ.2 (.inr rfl)⟩)

/-- The sum of two ordinals is an ordinal. Its elements are those of the first ordinal, and the sums of the first with the elements of the second. -/
theorem IsOrd.addN (hl : IsOrd l) (hk : IsOrd k) : IsOrd (SetModel.addN l k) ∧ ∀ z, z ∈ SetModel.addN l k ↔ z ∈ l ∨ ∃ j, j ∈ k ∧ z = SetModel.addN l j := by
  refine mem_induction (P := fun k => IsOrd k → IsOrd (SetModel.addN l k) ∧ ∀ z, z ∈ SetModel.addN l k ↔ z ∈ l ∨ ∃ j, j ∈ k ∧ z = SetModel.addN l j) (by prove_def)
    (fun k ih hk => ⟨?_, fun z => ⟨fun hz => ?_, ?_⟩⟩) k hk
  · refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
    · rcases mem_addN_iff.1 hy with h | ⟨j, hj, h⟩
      · exact mem_addN_iff.2 (.inl (hl.trans hz h))
      · exact mem_addN_iff.2 (.inr ⟨j, hj, (ih j hj (hk.mem hj)).1.succ.trans hz h⟩)
    · rcases mem_addN_iff.1 hy with h | ⟨j, hj, h⟩
      · exact hl.2 y h
      · exact (ih j hj (hk.mem hj)).1.succ.2 y h
  · rcases mem_addN_iff.1 hz with h | ⟨j, hj, h⟩
    · exact .inl h
    · rcases mem_succ.1 h with h | rfl
      · exact ((ih j hj (hk.mem hj)).2 z).1 h |>.imp_right fun ⟨i, hi, h⟩ => ⟨i, hk.trans hi hj, h⟩
      · exact .inr ⟨j, hj, rfl⟩
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact subset_addN _ _ _ h
    · exact addN_mem_addN hj

theorem addN_notMem (l k : V) : addN l k ∉ l := fun h => mem_irrefl _ (subset_addN l k _ h)

theorem addN_inj (hj : IsOrd j) (hk : IsOrd k) (h : addN l j = addN l k) : j = k := by
  rcases hj.trichotomy hk with h' | h' | h'
  · exact (mem_irrefl _ (h ▸ addN_mem_addN (l := l) h')).elim
  · exact h'
  · exact (mem_irrefl _ (h ▸ addN_mem_addN (l := l) h')).elim

/-- The new node of `p ∈ N` over a code on `l`, where `N` is well-ordered by `R`. -/
noncomputable def xn (l R N p : V) : V := addN l (app (wrk R N) p)

@[defn] protected theorem DT.xn {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DT fun c => xn (f c) (g c) (h c) (k c) := by
  unfold SetModel.xn; prove_def

/-- The ordinal of the code `S` on `l` with new nodes for the elements of `N`. -/
noncomputable def xl (l R N : V) : V := addN l (ran (wrk R N))

@[defn] protected theorem DT.xl {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => xl (f c) (g c) (h c) := by
  unfold SetModel.xl; prove_def

open Classical in
/-- The code `S` on `l` with new nodes for the elements of `N`. The successors of the node of `p` are the old nodes `j` with `⟨p, j⟩ ∈ K` and the nodes of the `q` with `⟨p, q⟩ ∈ C`. -/
noncomputable def xC (S l R N K C : V) : V := lam (xl l R N) fun i => if i ∈ l then app S i else
  sep i fun j => ∃ p, p ∈ N ∧ i = xn l R N p ∧ ((j ∈ l ∧ opair p j ∈ K) ∨ ∃ q, q ∈ N ∧ opair p q ∈ C ∧ j = xn l R N q)

open Classical in
@[defn] protected theorem DT.xC {f g h k a b : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (ha : DT a) (hb : DT b) :
    DT fun c => xC (f c) (g c) (h c) (k c) (a c) (b c) := by unfold SetModel.xC; prove_def

section New

variable {R N K C p q : V}

theorem mem_xl_iff (hl : IsOrd l) (hR : IsWellOn R N) : i ∈ xl l R N ↔ i ∈ l ∨ ∃ p, p ∈ N ∧ i = xn l R N p := by
  rw [xl, (hl.addN hR.isOrd_ran_wrk).2]
  refine or_congr_right ⟨fun ⟨j, hj, h⟩ => ?_, fun ⟨p, hp, h⟩ => ⟨_, hR.isFunc_wrk.app_mem hp, h⟩⟩
  obtain ⟨p, hp, rfl⟩ := hR.mem_ran_wrk.1 hj
  exact ⟨p, hp, h⟩

theorem xn_mem_xl (hR : IsWellOn R N) (hp : p ∈ N) : xn l R N p ∈ xl l R N := addN_mem_addN (hR.isFunc_wrk.app_mem hp)

theorem xn_notMem (l R N p : V) : xn l R N p ∉ l := addN_notMem _ _

theorem xn_inj (hR : IsWellOn R N) (hp : p ∈ N) (hq : q ∈ N) (h : xn l R N p = xn l R N q) : p = q :=
  hR.wrk_inj hp hq (addN_inj (hR.isOrd_wrk hp) (hR.isOrd_wrk hq) h)

theorem app_xC_old (hi : i ∈ l) : app (xC S l R N K C) i = app S i := by
  classical rw [xC, app_lam (show i ∈ xl l R N from subset_addN _ _ i hi), ite_eq_left hi]

/-- The successors of a new node. -/
theorem mem_app_xC_new (hR : IsWellOn R N) (hp : p ∈ N) (hC : ∀ q, q ∈ N → opair p q ∈ C → opair q p ∈ R) :
    j ∈ app (xC S l R N K C) (xn l R N p) ↔ (j ∈ l ∧ opair p j ∈ K) ∨ ∃ q, q ∈ N ∧ opair p q ∈ C ∧ j = xn l R N q := by
  classical
  rw [xC, app_lam (xn_mem_xl hR hp), ite_eq_right (xn_notMem _ _ _ _), mem_sep]
  constructor
  · rintro ⟨-, p', hp', h, h1⟩
    rwa [xn_inj hR hp hp' h]
  · refine fun h => ⟨?_, p, hp, rfl, h⟩
    rcases h with ⟨h, -⟩ | ⟨q, hq, h, rfl⟩
    · exact subset_addN _ _ j h
    · exact addN_mem_addN ((hR.wrk_mem_iff hq hp).2 (hC q hq h))

/-- **New nodes.** The code with the new nodes is a code. -/
theorem isCode_xC (hS : IsCode S l) (hR : IsWellOn R N) : IsCode (xC S l R N K C) (xl l R N) := by
  classical
  refine ⟨(hS.isOrd.addN hR.isOrd_ran_wrk).1, fun z hz => subset_addN _ _ z (hS.omega_subset z hz), isFn_lam _, fun i hi => ?_⟩
  by_cases h : i ∈ l
  · rw [app_xC_old h]; exact hS.sub i h
  · rw [xC, app_lam hi, ite_eq_right h]; exact fun z hz => ((mem_sep).1 hz).1

/-- The old nodes keep their truth values. -/
theorem tru_xC_old (hl : IsOrd l) (hi : i ∈ l) : Tru (xC S l R N K C) x i ↔ Tru S x i :=
  tru_congr hl.1 (fun i hi _ j _ => by rw [app_xC_old hi]) hi

/-- The truth value of a new node. -/
theorem tru_xC_new (hS : IsCode S l) (hR : IsWellOn R N) (hp : p ∈ N) (hC : ∀ q, q ∈ N → opair p q ∈ C → opair q p ∈ R) :
    Tru (xC S l R N K C) x (xn l R N p) ↔ (∀ j, j ∈ l → opair p j ∈ K → ¬ Tru S x j) ∧ ∀ q, q ∈ N → opair p q ∈ C → ¬ Tru (xC S l R N K C) x (xn l R N q) := by
  rw [(isCode_xC hS hR).tru_iff (xn_mem_xl hR hp) fun h => xn_notMem _ _ _ _ (hS.omega_subset _ h)]
  constructor
  · intro h
    exact ⟨fun j hj h1 h2 => h j ((mem_app_xC_new hR hp hC).2 (.inl ⟨hj, h1⟩)) ((tru_xC_old hS.isOrd hj).2 h2),
      fun q hq h1 => h _ ((mem_app_xC_new hR hp hC).2 (.inr ⟨q, hq, h1, rfl⟩))⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases (mem_app_xC_new hR hp hC).1 hj with ⟨h3, h4⟩ | ⟨q, hq, h3, rfl⟩
    · exact fun h => h1 j h3 h4 ((tru_xC_old hS.isOrd h3).1 h)
    · exact h2 q hq h3

end New

variable (V) in
/-- The code that has only the atoms. -/
noncomputable def atC : V := lam omega fun _ => ∅

theorem isCode_atC : IsCode (atC V) omega := ⟨isOrd_omega, fun _ h => h, isFn_lam _, fun i hi => by rw [atC, app_lam hi]; exact fun z hz => (notMem_empty z hz).elim⟩

/-! ### Projections of trees -/

section Projection

variable {T κ μ β γ s t u : V}

/-- The nodes `⟨β, k, t⟩` for `β ≤ μ`, `k < 4` and `t ∈ κ^{<ω}` of the code `pjC μ κ T`. -/
noncomputable def pjN (μ κ : V) : V := prod (succ μ) (prod (num 4) (FinSeq κ))

/-- The order of these nodes: lexicographic. -/
noncomputable def pjR (μ κ : V) : V := lexR (memR (succ μ)) (succ μ) (lexR (memR (num 4)) (num 4) (seqR κ) (FinSeq κ)) (prod (num 4) (FinSeq κ))

/-- The atoms at the nodes `⟨β, 0, t⟩`: the conditions `x(n) = m` that contradict `t ⊆ x`. -/
noncomputable def pjK (μ κ : V) : V := sep (prod (pjN μ κ) omega) fun z => ∃ β t n m, n ∈ dom t ∧ m ∈ (omega : V) ∧ m ≠ app t n ∧ z = opair (opair β (opair (num 0) t)) (pr n m)

/-- The successors of the other nodes. -/
noncomputable def pjS (μ κ T : V) : V := sep (prod (pjN μ κ) (pjN μ κ)) fun z => ∃ β t γ s, (opair s t ∈ T ∧ z = opair (opair β (opair (num 1) t)) (opair ∅ (opair (num 0) s))) ∨
  z = opair (opair β (opair (num 2) t)) (opair ∅ (opair (num 1) t)) ∨ (γ ∈ β ∧ z = opair (opair β (opair (num 2) t)) (opair γ (opair (num 3) t))) ∨
    ((∃ ξ, ξ ∈ κ ∧ s = snoc t ξ) ∧ z = opair (opair β (opair (num 3) t)) (opair β (opair (num 2) s)))

/-- The code of the projection of the tree `T` on `ω × κ`. At a real `x` the node `⟨β, 2, t⟩` says that `t` has rank at least `β` in the tree of the `t` with `⟨x ↾ |t|, t⟩ ∈ T`. -/
noncomputable def pjC (μ κ T : V) : V := xC (atC V) omega (pjR μ κ) (pjN μ κ) (pjK μ κ) (pjS μ κ T)

/-- The node `⟨β, k, t⟩` of the code `pjC μ κ T`. -/
noncomputable def pjn (μ κ β k t : V) : V := xn omega (pjR μ κ) (pjN μ κ) (opair β (opair k t))

theorem mem_pjN : opair β (opair k t) ∈ pjN μ κ ↔ β ∈ succ μ ∧ k ∈ (num 4 : V) ∧ t ∈ FinSeq κ := by rw [pjN, opair_mem_prod, opair_mem_prod]

theorem isWellOn_pjR (hμ : IsOrd μ) (hκ : IsOrd κ) : IsWellOn (pjR μ κ) (pjN μ κ) :=
  isWellOn_lexR (isWellOn_memR hμ.succ) (isWellOn_lexR (isWellOn_memR (isOrd_of_mem_omega (num_mem_omega 4))) (isWellOn_seqR hκ))

theorem opair_mem_pjR {k' : V} (h : opair β (opair k t) ∈ pjN μ κ) (h' : opair γ (opair k' s) ∈ pjN μ κ) (h1 : β ∈ γ ∨ (β = γ ∧ k ∈ k')) :
    opair (opair β (opair k t)) (opair γ (opair k' s)) ∈ pjR μ κ := by
  obtain ⟨h2, h3, h4⟩ := mem_pjN.1 h
  obtain ⟨h2', h3', h4'⟩ := mem_pjN.1 h'
  refine opair_mem_lexR.2 ⟨⟨⟨h2, opair_mem_prod.2 ⟨h3, h4⟩⟩, h2', opair_mem_prod.2 ⟨h3', h4'⟩⟩, h1.imp (fun h => opair_mem_memR.2 ⟨h2, h2', h⟩) fun h => ⟨h.1, ?_⟩⟩
  exact opair_mem_lexR.2 ⟨⟨⟨h3, h4⟩, h3', h4'⟩, .inl (opair_mem_memR.2 ⟨h3, h3', h.2⟩)⟩

theorem empty_mem_or_eq (hβ : IsOrd β) : ∅ ∈ β ∨ ∅ = β := by
  rcases isOrd_empty.trichotomy hβ with h | h | h
  · exact .inl h
  · exact .inr h
  · exact (notMem_empty _ h).elim

theorem pjS_lt (hμ : IsOrd μ) {p q : V} (h : opair p q ∈ pjS μ κ T) : opair q p ∈ pjR μ κ := by
  obtain ⟨h1, β, t, γ, s, h2⟩ := (mem_sep).1 h
  obtain ⟨hp, hq⟩ := opair_mem_prod.1 h1
  have ho : ∀ {β k t : V}, opair β (opair k t) ∈ pjN μ κ → IsOrd β := fun h => hμ.succ.mem (mem_pjN.1 h).1
  rcases h2 with ⟨-, h2⟩ | h2 | ⟨h3, h2⟩ | ⟨-, h2⟩ <;> obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
  · exact opair_mem_pjR hq hp ((empty_mem_or_eq (ho hp)).imp_right fun h => ⟨h, num_mem_num (by decide)⟩)
  · exact opair_mem_pjR hq hp ((empty_mem_or_eq (ho hp)).imp_right fun h => ⟨h, num_mem_num (by decide)⟩)
  · exact opair_mem_pjR hq hp (.inl h3)
  · exact opair_mem_pjR hq hp (.inr ⟨rfl, num_mem_num (by decide)⟩)

theorem opair_mem_pjS {q : V} : opair (opair β (opair k t)) q ∈ pjS μ κ T ↔ (opair β (opair k t) ∈ pjN μ κ ∧ q ∈ pjN μ κ) ∧
    ((k = num 1 ∧ ∃ s, opair s t ∈ T ∧ q = opair ∅ (opair (num 0) s)) ∨ (k = num 2 ∧ (q = opair ∅ (opair (num 1) t) ∨ ∃ γ, γ ∈ β ∧ q = opair γ (opair (num 3) t))) ∨
      (k = num 3 ∧ ∃ ξ, ξ ∈ κ ∧ q = opair β (opair (num 2) (snoc t ξ)))) := by
  rw [pjS, mem_sep, opair_mem_prod]
  refine and_congr_right fun _ => ?_
  simp only [opair_inj]
  constructor
  · rintro ⟨β', t', γ, s, ⟨h, ⟨rfl, rfl, rfl⟩, h2⟩ | ⟨⟨rfl, rfl, rfl⟩, h2⟩ | ⟨h, ⟨rfl, rfl, rfl⟩, h2⟩ | ⟨⟨ξ, hξ, rfl⟩, ⟨rfl, rfl, rfl⟩, h2⟩⟩
    · exact .inl ⟨rfl, s, h, h2⟩
    · exact .inr (.inl ⟨rfl, .inl h2⟩)
    · exact .inr (.inl ⟨rfl, .inr ⟨γ, h, h2⟩⟩)
    · exact .inr (.inr ⟨rfl, ξ, hξ, h2⟩)
  · rintro (⟨rfl, s, h, h2⟩ | ⟨rfl, h2 | ⟨γ, h, h2⟩⟩ | ⟨rfl, ξ, hξ, h2⟩)
    · exact ⟨β, t, ∅, s, .inl ⟨h, ⟨rfl, rfl, rfl⟩, h2⟩⟩
    · exact ⟨β, t, ∅, ∅, .inr (.inl ⟨⟨rfl, rfl, rfl⟩, h2⟩)⟩
    · exact ⟨β, t, γ, ∅, .inr (.inr (.inl ⟨h, ⟨rfl, rfl, rfl⟩, h2⟩))⟩
    · exact ⟨β, t, ∅, _, .inr (.inr (.inr ⟨⟨ξ, hξ, rfl⟩, ⟨rfl, rfl, rfl⟩, h2⟩))⟩

theorem opair_mem_pjK : opair (opair β (opair k t)) j ∈ pjK μ κ ↔ (opair β (opair k t) ∈ pjN μ κ ∧ j ∈ (omega : V)) ∧
    k = num 0 ∧ ∃ n m, n ∈ dom t ∧ m ∈ (omega : V) ∧ m ≠ app t n ∧ j = pr n m := by
  rw [pjK, mem_sep, opair_mem_prod]
  refine and_congr_right fun _ => ?_
  simp only [opair_inj]
  constructor
  · rintro ⟨β', t', n, m, hn, hm, hne, ⟨rfl, rfl, rfl⟩, h⟩; exact ⟨rfl, n, m, hn, hm, hne, h⟩
  · rintro ⟨rfl, n, m, hn, hm, hne, h⟩; exact ⟨β, t, n, m, hn, hm, hne, ⟨rfl, rfl, rfl⟩, h⟩

theorem empty_mem_succ_ord (hμ : IsOrd μ) : ∅ ∈ succ μ := (empty_mem_or_eq hμ.succ).resolve_right fun h => (succ_ne_empty _ h.symm).elim

variable (hμ : IsOrd μ) (hκ : IsOrd κ)

include hμ hκ

theorem isCode_pjC : IsCode (pjC μ κ T) (xl omega (pjR μ κ) (pjN μ κ)) := isCode_xC isCode_atC (isWellOn_pjR hμ hκ)

theorem tru_pjn (hp : opair β (opair k t) ∈ pjN μ κ) : Tru (pjC μ κ T) x (pjn μ κ β k t) ↔ (∀ j, j ∈ (omega : V) → opair (opair β (opair k t)) j ∈ pjK μ κ → ¬ Atm x j) ∧
    ∀ q, q ∈ pjN μ κ → opair (opair β (opair k t)) q ∈ pjS μ κ T → ¬ Tru (pjC μ κ T) x (xn omega (pjR μ κ) (pjN μ κ) q) := by
  rw [pjn, pjC, tru_xC_new isCode_atC (isWellOn_pjR hμ hκ) hp fun q _ h => pjS_lt hμ h]
  exact and_congr_left' (forall_congr' fun j => imp_congr_right fun hj => imp_congr_right fun _ => by rw [tru_omega hj])

/-- The node `⟨β, 0, s⟩` says that `s` is an initial segment of the real. -/
theorem tru_pjn_zero (hx : x ∈ Rl V) (hβ : β ∈ succ μ) (hs : s ∈ FinSeq κ) : Tru (pjC μ κ T) x (pjn μ κ β (num 0) s) ↔ rst x (dom s) = s := by
  have hp : opair β (opair (num 0) s) ∈ pjN μ κ := mem_pjN.2 ⟨hβ, num_mem_num (by decide), hs⟩
  obtain ⟨hd, hs'⟩ := mem_FinSeq_dom hs
  have hxs := (mem_Rl.1 hx).rst (mem_omega_subset hd)
  rw [tru_pjn hμ hκ hp]
  constructor
  · rintro ⟨h, -⟩
    refine hxs.isFn.ext hs'.isFn fun n hn => ?_
    have hno := mem_omega_subset hd n hn
    rw [(mem_Rl.1 hx).app_rst (mem_omega_subset hd) hn]
    by_contra hne
    have hm := (mem_Rl.1 hx).app_mem hno
    exact h _ (pr_mem hno hm) (opair_mem_pjK.2 ⟨⟨hp, pr_mem hno hm⟩, rfl, _, _, hn, hm, hne, rfl⟩) ⟨n, hno, rfl⟩
  · intro h
    refine ⟨fun j _ hj h1 => ?_, fun q _ hq => ?_⟩
    · obtain ⟨-, -, n, m, hn, hm, hne, rfl⟩ := opair_mem_pjK.1 hj
      have hno := mem_omega_subset hd n hn
      rw [atm_pr hx hno hm] at h1
      exact hne (by rw [← h1, ← (mem_Rl.1 hx).app_rst (mem_omega_subset hd) hn, h])
    · simp [opair_mem_pjS, num_eq_iff] at hq

/-- The node `⟨β, 1, t⟩` says that `t` is not in the section of the tree at the real. -/
theorem tru_pjn_one (hT : IsTreeOn T κ) (hω : omega ⊆ κ) (hx : x ∈ Rl V) (hβ : β ∈ succ μ) (ht : t ∈ FinSeq κ) :
    Tru (pjC μ κ T) x (pjn μ κ β (num 1) t) ↔ opair (rst x (dom t)) t ∉ T := by
  have h0 := empty_mem_succ_ord hμ
  have hp : opair β (opair (num 1) t) ∈ pjN μ κ := mem_pjN.2 ⟨hβ, num_mem_num (by decide), ht⟩
  have hs : ∀ s, opair s t ∈ T → s ∈ FinSeq κ ∧ dom s = dom t := fun s hs => by
    obtain ⟨n, hn, hs, ht⟩ := hT.exists_of_mem hs
    exact ⟨mem_FinSeq.2 ⟨n, hn, hs.isFn.isFunc fun i hi => hω _ (hs.app_mem hi)⟩, hs.dom_eq.trans ht.dom_eq.symm⟩
  rw [tru_pjn hμ hκ hp]
  constructor
  · rintro ⟨-, h⟩ h1
    obtain ⟨h2, h3⟩ := hs _ h1
    have hq : opair ∅ (opair (num 0) (rst x (dom t))) ∈ pjN μ κ := mem_pjN.2 ⟨h0, num_mem_num (by decide), h2⟩
    exact h _ hq (opair_mem_pjS.2 ⟨⟨hp, hq⟩, .inl ⟨rfl, _, h1, rfl⟩⟩) ((tru_pjn_zero hμ hκ hx h0 h2).2 (by rw [h3]))
  · intro h
    refine ⟨fun j _ hj => by simp [opair_mem_pjK, num_eq_iff] at hj, fun q _ hq h1 => ?_⟩
    simp only [opair_mem_pjS, num_eq_iff, true_and, OfNat.one_ne_ofNat, false_and, or_false] at hq
    obtain ⟨-, s, hs1, rfl⟩ := hq
    have h2 := (tru_pjn_zero hμ hκ hx h0 (hs s hs1).1).1 h1
    rw [(hs s hs1).2] at h2
    exact h (h2.symm ▸ hs1)

/-- The node `⟨β, 2, t⟩` says that `t` is in the section of the tree at the real, and that for each `γ < β` some `⟨γ, 2, t⌢ξ⟩` is true. -/
theorem tru_pjn_two (hT : IsTreeOn T κ) (hω : omega ⊆ κ) (hx : x ∈ Rl V) (hβ : β ∈ succ μ) (ht : t ∈ FinSeq κ) :
    Tru (pjC μ κ T) x (pjn μ κ β (num 2) t) ↔ opair (rst x (dom t)) t ∈ T ∧ ∀ γ, γ ∈ β → ∃ ξ, ξ ∈ κ ∧ Tru (pjC μ κ T) x (pjn μ κ γ (num 2) (snoc t ξ)) := by
  have h0 := empty_mem_succ_ord hμ
  have hp : opair β (opair (num 2) t) ∈ pjN μ κ := mem_pjN.2 ⟨hβ, num_mem_num (by decide), ht⟩
  have hp1 : opair ∅ (opair (num 1) t) ∈ pjN μ κ := mem_pjN.2 ⟨h0, num_mem_num (by decide), ht⟩
  have hp3 : ∀ γ, γ ∈ β → opair γ (opair (num 3) t) ∈ pjN μ κ := fun γ hγ => mem_pjN.2 ⟨hμ.succ.trans hγ hβ, num_mem_num (by decide), ht⟩
  have hp2 : ∀ γ ξ, γ ∈ β → ξ ∈ κ → opair γ (opair (num 2) (snoc t ξ)) ∈ pjN μ κ := fun γ ξ hγ hξ => mem_pjN.2 ⟨hμ.succ.trans hγ hβ, num_mem_num (by decide), snoc_mem_FinSeq ht hξ⟩
  have h3 : ∀ γ, γ ∈ β → (Tru (pjC μ κ T) x (pjn μ κ γ (num 3) t) ↔ ∀ ξ, ξ ∈ κ → ¬ Tru (pjC μ κ T) x (pjn μ κ γ (num 2) (snoc t ξ))) := fun γ hγ => by
    rw [tru_pjn hμ hκ (hp3 γ hγ)]
    constructor
    · rintro ⟨-, h⟩ ξ hξ
      exact h _ (hp2 γ ξ hγ hξ) (opair_mem_pjS.2 ⟨⟨hp3 γ hγ, hp2 γ ξ hγ hξ⟩, .inr (.inr ⟨rfl, ξ, hξ, rfl⟩)⟩)
    · intro h
      refine ⟨fun j _ hj => by simp [opair_mem_pjK, num_eq_iff] at hj, fun q _ hq => ?_⟩
      simp only [opair_mem_pjS, num_eq_iff, OfNat.ofNat_ne_one, Nat.reduceEqDiff, false_and, false_or, true_and] at hq
      obtain ⟨-, ξ, hξ, rfl⟩ := hq
      exact h ξ hξ
  rw [tru_pjn hμ hκ hp]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨?_, fun γ hγ => ?_⟩
    · have := h _ hp1 (opair_mem_pjS.2 ⟨⟨hp, hp1⟩, .inr (.inl ⟨rfl, .inl rfl⟩)⟩)
      exact not_not.1 fun h1 => this ((tru_pjn_one hμ hκ hT hω hx h0 ht).2 h1)
    · have := h _ (hp3 γ hγ) (opair_mem_pjS.2 ⟨⟨hp, hp3 γ hγ⟩, .inr (.inl ⟨rfl, .inr ⟨γ, hγ, rfl⟩⟩)⟩)
      rw [← pjn, h3 γ hγ] at this
      push Not at this
      exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun j _ hj => by simp [opair_mem_pjK, num_eq_iff] at hj, fun q _ hq => ?_⟩
    simp only [opair_mem_pjS, num_eq_iff, OfNat.ofNat_ne_one, Nat.reduceEqDiff, false_and, false_or, true_and, or_false] at hq
    obtain ⟨-, rfl | ⟨γ, hγ, rfl⟩⟩ := hq
    · exact fun h => (tru_pjn_one hμ hκ hT hω hx h0 ht).1 h h1
    · intro h
      obtain ⟨ξ, hξ, h4⟩ := h2 γ hγ
      exact (h3 γ hγ).1 h ξ hξ h4

/-- **The code of a projection.** Let `μ` be an ordinal that does not inject into `κ^{<ω}`. Then the node `⟨μ, 2, ∅⟩` codes the projection of the tree `T`. -/
theorem cdA_pjC (hT : IsTreeOn T κ) (hω : omega ⊆ κ) (h : ¬ μ ≼ᶜ FinSeq κ) : cdA (pjC μ κ T) (pjn μ κ μ (num 2) ∅) = proj T κ := by
  have hμμ : μ ∈ succ μ := mem_succ.2 (.inr rfl)
  have hz := empty_mem_FinSeq κ
  refine SetModel.ext fun x => ?_
  rw [mem_cdA, mem_proj, mem_Rl]
  refine and_congr_right fun hx => ?_
  have hx' := mem_Rl.2 hx
  constructor
  · intro h1
    -- `Z β` is the set of the `t` of rank at least `β`
    let Z : V → V := fun β => sep (FinSeq κ) fun t => Tru (pjC μ κ T) x (pjn μ κ β (num 2) t)
    have hZd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => Z (f c) := fun hf => by unfold Z pjn; prove_def
    have hZ : ∀ β t, t ∈ Z β ↔ t ∈ FinSeq κ ∧ Tru (pjC μ κ T) x (pjn μ κ β (num 2) t) := fun β t => mem_sep (by unfold pjn; prove_def)
    have hanti : ∀ β γ, β ∈ succ μ → IsOrd γ → γ ⊆ β → Z β ⊆ Z γ := fun β γ hβ hγo hγ t ht => by
      obtain ⟨ht, h2⟩ := (hZ _ _).1 ht
      obtain ⟨h3, h4⟩ := (tru_pjn_two hμ hκ hT hω hx' hβ ht).1 h2
      exact (hZ _ _).2 ⟨ht, (tru_pjn_two hμ hκ hT hω hx' (hγo.mem_of_subset_of_mem hμ.succ hγ hβ) ht).2 ⟨h3, fun δ hδ => h4 δ (hγ δ hδ)⟩⟩
    have hs : ∀ β, β ∈ μ → succ β ∈ succ μ := fun β hβ => by
      refine mem_succ.2 (((hμ.mem hβ).succ.trichotomy hμ).imp_right fun h2 => h2.resolve_right fun h2 => ?_)
      rcases mem_succ.1 h2 with h2 | h2
      · exact mem_asymm hβ h2
      · exact mem_irrefl _ (h2 ▸ hβ)
    -- some step does not make `Z` smaller, since `μ` does not inject into the finite sequences
    obtain ⟨β, hβ, hβZ⟩ : ∃ β, β ∈ μ ∧ Z β ⊆ Z (succ β) := by
      by_contra hcon
      push Not at hcon
      have h2 : ∀ β, β ∈ μ → leastSeq (Z β \ Z (succ β)) ∈ Z β \ Z (succ β) := fun β hβ => by
        refine leastSeq_mem hκ (fun t ht => ((hZ _ _).1 (mem_sdiff.1 ht).1).1) fun h2 => hcon β hβ fun t ht => ?_
        by_contra h3
        exact notMem_empty t (h2 ▸ mem_sdiff.2 ⟨ht, h3⟩)
      have h3 : ∀ β γ, β ∈ μ → γ ∈ μ → γ ∈ β → leastSeq (Z β \ Z (succ β)) ≠ leastSeq (Z γ \ Z (succ γ)) := fun β γ hβ hγ hγβ h4 => by
        refine (mem_sdiff.1 (h2 γ hγ)).2 (hanti β _ (mem_succ.2 (.inl hβ)) (hμ.mem hγ).succ (fun z hz => ?_) _ (h4 ▸ (mem_sdiff.1 (h2 β hβ)).1))
        rcases mem_succ.1 hz with hz | rfl
        · exact (hμ.mem hβ).trans hz hγβ
        · exact hγβ
      refine h (leC_of (F := fun β => leastSeq (Z β \ Z (succ β))) (fun β hβ => ((hZ _ _).1 (mem_sdiff.1 (h2 β hβ)).1).1) fun β γ hβ hγ h4 => ?_)
      rcases (hμ.mem hβ).trichotomy (hμ.mem hγ) with h5 | h5 | h5
      · exact (h3 γ β hγ hβ h5 h4.symm).elim
      · exact h5
      · exact (h3 β γ hβ hγ h5 h4).elim
    obtain ⟨α, hα, hFα⟩ := (WellOrderable.of_ord hκ).finSeq
    obtain ⟨f, hf, -, hf1⟩ := exists_dc_of_leC_ord (S := Z β) (s₀ := ∅) (R := fun _ s t => ∃ ξ, ξ ∈ κ ∧ t = snoc s ξ) hα
      ((leC_of_subset fun t ht => ((hZ _ _).1 ht).1).trans hFα) (by prove_def)
      (hanti μ β hμμ (hμ.mem hβ) (hμ.1 β hβ) _ ((hZ _ _).2 ⟨hz, h1⟩)) fun _ _ t ht => by
        obtain ⟨ht', h2⟩ := (hZ _ _).1 (hβZ t ht)
        obtain ⟨ξ, hξ, h3⟩ := ((tru_pjn_two hμ hκ hT hω hx' (hs β hβ) ht').1 h2).2 β (mem_succ.2 (.inr rfl))
        exact ⟨_, (hZ _ _).2 ⟨snoc_mem_FinSeq ht' hξ, h3⟩, ξ, hξ, rfl⟩
    have hfT : ∀ n, n ∈ (omega : V) → app f n ∈ FinSeq κ ∧ opair (rst x (dom (app f n))) (app f n) ∈ T := fun n hn => by
      obtain ⟨h2, h3⟩ := (hZ _ _).1 (hf.app_mem hn)
      exact ⟨h2, ((tru_pjn_two hμ hκ hT hω hx' (mem_succ.2 (.inl hβ)) h2).1 h3).1⟩
    refine (mem_proj.1 ((mem_proj_iff_desc hT hx).2 ⟨f, hf.isFn, fun n hn => mem_stepR.2 ?_⟩)).2
    obtain ⟨ξ, hξ, h2⟩ := hf1 n hn
    obtain ⟨h3, h4⟩ := hfT n hn
    obtain ⟨h5, h6⟩ := hfT _ (succ_mem_omega hn)
    obtain ⟨h7, h8⟩ := mem_FinSeq_dom h3
    exact ⟨h7, h2 ▸ (isFunc_snoc h8 hξ).dom_eq, by rw [h2, h8.rst_snoc hξ], h4, h6⟩
  · rintro ⟨y, hy, hb⟩
    have h1 : ∀ β, β ∈ succ μ → ∀ n, n ∈ (omega : V) → Tru (pjC μ κ T) x (pjn μ κ β (num 2) (rst y n)) := fun β => by
      refine mem_induction (P := fun β => β ∈ succ μ → ∀ n, n ∈ (omega : V) → Tru (pjC μ κ T) x (pjn μ κ β (num 2) (rst y n))) (by unfold pjn; prove_def) (fun β ih hβ n hn => ?_) β
      have hyn := hy.rst (mem_omega_subset hn)
      refine (tru_pjn_two hμ hκ hT hω hx' hβ (hy.rst_mem_FinSeq hn)).2 ⟨by rw [hyn.dom_eq]; exact hb n hn, fun γ hγ => ⟨app y n, hy.app_mem hn, ?_⟩⟩
      rw [hy.snoc_rst hn]
      exact ih γ hγ (hμ.succ.trans hγ hβ) _ (succ_mem_omega hn)
    rw [← rst_empty y]; exact h1 μ hμμ ∅ empty_mem_omega

end Projection

/-- **Every Suslin set has a code.** -/
theorem IsSuslin.exists_code {E : V} (hE : IsSuslin E) : ∃ S l i, IsCode S l ∧ i ∈ l ∧ cdA S i = E := by
  obtain ⟨l, hl, h⟩ := isSuslin_iff_exists_isSus.1 hE
  obtain ⟨κ, hκ, hω, h1, -⟩ := (WellOrderable.of_ord hl).exists_large (.of_ord hl)
  obtain ⟨T, hT, rfl⟩ := h.mono h1
  obtain ⟨μ, hμ, h2⟩ := exists_hartogs (FinSeq κ)
  refine ⟨_, _, _, isCode_pjC hμ.1 hκ, xn_mem_xl (isWellOn_pjR hμ.1 hκ) (mem_pjN.2 ⟨mem_succ.2 (.inr rfl), num_mem_num (by decide), empty_mem_FinSeq κ⟩),
    cdA_pjC hμ.1 hκ hT hω fun h => mem_irrefl μ ((h2 μ).2 ⟨hμ.1, h⟩)⟩

/-! ### Irredundant codes -/

/-- The code `S` on `l` without the successors `j` of nodes for which every real that makes `j` true makes an earlier successor of the same node true. -/
noncomputable def irr (S l : V) : V := lam l fun i => sep (app S i) fun j => ∃ x, x ∈ Rl V ∧ Tru S x j ∧ ∀ k, k ∈ app S i → k ∈ j → ¬ Tru S x k

@[defn] protected theorem DT.irr {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => irr (f c) (g c) := by unfold SetModel.irr; prove_def

theorem mem_app_irr (hi : i ∈ l) : j ∈ app (irr S l) i ↔ j ∈ app S i ∧ ∃ x, x ∈ Rl V ∧ Tru S x j ∧ ∀ k, k ∈ app S i → k ∈ j → ¬ Tru S x k := by
  rw [irr, app_lam hi, mem_sep]

theorem IsCode.irr (h : IsCode S l) : IsCode (irr S l) l :=
  ⟨h.isOrd, h.omega_subset, isFn_lam _, fun i hi j hj => h.sub i hi j ((mem_app_irr hi).1 hj).1⟩

/-- The nodes keep their truth values. -/
theorem IsCode.tru_irr (h : IsCode S l) (hx : x ∈ Rl V) (hi : i ∈ l) : Tru (SetModel.irr S l) x i ↔ Tru S x i := by
  refine mem_induction (P := fun i => i ∈ l → (Tru (SetModel.irr S l) x i ↔ Tru S x i)) (by prove_def) (fun i ih hi => ?_) i hi
  by_cases hio : i ∈ (omega : V)
  · rw [tru_omega hio, tru_omega hio]
  rw [h.irr.tru_iff hi hio, h.tru_iff hi hio]
  constructor
  · intro h1 j hj h2
    obtain ⟨k, -, ⟨hk, h3⟩, h4⟩ := (h.isOrd.mem (h.mem_of_mem hi hj)).exists_least (P := fun j => j ∈ app S i ∧ Tru S x j) ⟨hj, h2⟩
    have hki := h.sub i hi k hk
    exact h1 k ((mem_app_irr hi).2 ⟨hk, x, hx, h3, fun m hm hmk h5 => h4 m hmk ⟨hm, h5⟩⟩) ((ih k hki (h.mem_of_mem hi hk)).2 h3)
  · intro h1 j hj h2
    have hj' := ((mem_app_irr hi).1 hj).1
    exact h1 j hj' ((ih j (h.sub i hi j hj') (h.mem_of_mem hi hj')).1 h2)

theorem IsCode.cdA_irr (h : IsCode S l) (hi : i ∈ l) : cdA (SetModel.irr S l) i = cdA S i :=
  SetModel.ext fun x => by rw [mem_cdA, mem_cdA]; exact and_congr_right fun hx => h.tru_irr hx hi

/-- Each successor of a node of the irredundant code is true at some real at which no earlier successor is true. -/
theorem IsCode.exists_of_mem_irr (h : IsCode S l) (hi : i ∈ l) (hj : j ∈ app (SetModel.irr S l) i) :
    ∃ x, x ∈ Rl V ∧ Tru (SetModel.irr S l) x j ∧ ∀ k, k ∈ app (SetModel.irr S l) i → k ∈ j → ¬ Tru (SetModel.irr S l) x k := by
  obtain ⟨hj, x, hx, h1, h2⟩ := (mem_app_irr hi).1 hj
  refine ⟨x, hx, (h.tru_irr hx (h.mem_of_mem hi hj)).2 h1, fun k hk hkj h3 => ?_⟩
  have hk := ((mem_app_irr hi).1 hk).1
  exact h2 k hk hkj ((h.tru_irr hx (h.mem_of_mem hi hk)).1 h3)

/-! ### One more node -/

open Classical in
/-- The code `S` on `l` with the additional node `l`, which has the set `A ⊆ l` of successors. -/
noncomputable def noC (S l A : V) : V := lam (succ l) fun i => if i = l then A else app S i

open Classical in
@[defn] protected theorem DT.noC {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => noC (f c) (g c) (h c) := by
  unfold SetModel.noC; prove_def

section Node

variable {A : V}

theorem app_noC_last : app (noC S l A) l = A := by classical rw [noC, app_lam (mem_succ.2 (.inr rfl)), ite_eq_left rfl]

theorem app_noC_old (hi : i ∈ l) : app (noC S l A) i = app S i := by
  classical
  have h : i ≠ l := fun h => mem_irrefl l (by rwa [h] at hi)
  rw [noC, app_lam (mem_succ.2 (.inl hi)), ite_eq_right h]

theorem IsCode.noC (h : IsCode S l) (hA : A ⊆ l) : IsCode (noC S l A) (succ l) := by
  classical
  refine ⟨h.isOrd.succ, fun z hz => mem_succ.2 (.inl (h.omega_subset z hz)), isFn_lam _, fun i hi => ?_⟩
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_noC_old hi]; exact h.sub i hi
  · rw [app_noC_last]; exact hA

theorem IsCode.tru_noC_old (h : IsCode S l) (hi : i ∈ l) : Tru (SetModel.noC S l A) x i ↔ Tru S x i :=
  tru_congr h.isOrd.1 (fun i hi _ j _ => by rw [app_noC_old hi]) hi

/-- The new node is true if no element of `A` is. -/
theorem IsCode.tru_noC_last (h : IsCode S l) (hA : A ⊆ l) : Tru (SetModel.noC S l A) x l ↔ ∀ j, j ∈ A → ¬ Tru S x j := by
  rw [(h.noC hA).tru_iff (mem_succ.2 (.inr rfl)) fun h' => mem_irrefl l (h.omega_subset l h'), app_noC_last]
  exact forall_congr' fun j => imp_congr_right fun hj => not_congr (h.tru_noC_old (hA j hj))

/-- The union of the sets that are coded by a set of nodes has a code. -/
theorem IsCode.exists_or (h : IsCode S l) (hA : A ⊆ l) : ∃ S' l' i, IsCode S' l' ∧ i ∈ l' ∧ l ⊆ l' ∧ (∀ x j, j ∈ l → (Tru S' x j ↔ Tru S x j)) ∧ ∀ x, Tru S' x i ↔ ∃ j, j ∈ A ∧ Tru S x j := by
  have h1 := h.noC hA
  have hA' : upair l l ⊆ succ l := fun z hz => by rw [mem_upair, or_self] at hz; exact mem_succ.2 (.inr hz)
  refine ⟨_, _, succ l, h1.noC hA', mem_succ.2 (.inr rfl), fun z hz => mem_succ.2 (.inl (mem_succ.2 (.inl hz))), fun x j hj => ?_, fun x => ?_⟩
  · rw [h1.tru_noC_old (mem_succ.2 (.inl hj)), h.tru_noC_old hj]
  · rw [h1.tru_noC_last hA']
    simp only [mem_upair, or_self, forall_eq, h.tru_noC_last hA]
    push Not; rfl

end Node

/-! ### The codes of a sequence -/

section Join

variable {ρ 𝒮 α : V}

/-- The code that contains the codes `app 𝒮 α` for `α < ρ`, which are codes on ordinals not above `l`. -/
noncomputable def joC (ρ l 𝒮 : V) : V := xC (atC V) omega (lexR (memR ρ) ρ (memR l) l) (prod ρ l)
  (sep (prod (prod ρ l) omega) fun z => ∃ α i j, j ∈ app (app 𝒮 α) i ∧ z = opair (opair α i) j)
  (sep (prod (prod ρ l) (prod ρ l)) fun z => ∃ α i j, j ∈ app (app 𝒮 α) i ∧ j ∈ i ∧ j ∉ (omega : V) ∧ z = opair (opair α i) (opair α j))

open Classical in
/-- The node of `joC ρ l 𝒮` for the node `i` of the code `app 𝒮 α`. -/
noncomputable def jon (ρ l α i : V) : V := if i ∈ (omega : V) then i else xn omega (lexR (memR ρ) ρ (memR l) l) (prod ρ l) (opair α i)

@[defn] protected theorem DT.joC {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => joC (f c) (g c) (h c) := by
  unfold SetModel.joC SetModel.atC; prove_def

open Classical in
@[defn] protected theorem DT.jon {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DT fun c => jon (f c) (g c) (h c) (k c) := by
  unfold SetModel.jon; prove_def

/-- **The codes of a sequence are parts of one code.** -/
theorem exists_joC (hρ : IsOrd ρ) (hl : IsOrd l) : ∃ m, IsCode (joC ρ l 𝒮) m ∧ (∀ α i, α ∈ ρ → i ∈ l → jon ρ l α i ∈ m) ∧
    ∀ α l' x i, α ∈ ρ → IsCode (app 𝒮 α) l' → l' ⊆ l → i ∈ l' → (Tru (joC ρ l 𝒮) x (jon ρ l α i) ↔ Tru (app 𝒮 α) x i) := by
  classical
  have hR := isWellOn_lexR (isWellOn_memR hρ) (isWellOn_memR hl)
  refine ⟨_, isCode_xC isCode_atC hR, fun α i hα hi => ?_, fun α l' x i hα hS hl' hi => ?_⟩
  · unfold jon
    split_ifs with h
    · exact (mem_xl_iff isOrd_omega hR).2 (.inl h)
    · exact xn_mem_xl hR (opair_mem_prod.2 ⟨hα, hi⟩)
  · refine mem_induction (P := fun i => i ∈ l' → (Tru (joC ρ l 𝒮) x (jon ρ l α i) ↔ Tru (app 𝒮 α) x i)) (by prove_def) (fun i ih hi => ?_) i hi
    by_cases hio : i ∈ (omega : V)
    · rw [jon, ite_eq_left hio, joC, tru_xC_old isOrd_omega hio, tru_omega hio, tru_omega hio]
    have hp : opair α i ∈ prod ρ l := opair_mem_prod.2 ⟨hα, hl' i hi⟩
    rw [hS.tru_iff hi hio, jon, ite_eq_right hio, joC, tru_xC_new isCode_atC hR hp fun q hq h => ?_]
    · constructor
      · rintro ⟨h1, h2⟩ j hj h3
        have hjl := hS.mem_of_mem hi hj
        by_cases hjo : j ∈ (omega : V)
        · refine h1 j hjo ((mem_sep).2 ⟨opair_mem_prod.2 ⟨hp, hjo⟩, α, i, j, hj, rfl⟩) ?_
          rw [tru_omega hjo] at h3 ⊢; exact h3
        · have h4 := (ih j (hS.sub i hi j hj) hjl).2 h3
          rw [jon, ite_eq_right hjo] at h4
          have hq : opair α j ∈ prod ρ l := opair_mem_prod.2 ⟨hα, hl' j hjl⟩
          exact h2 _ hq ((mem_sep).2 ⟨opair_mem_prod.2 ⟨hp, hq⟩, α, i, j, hj, hS.sub i hi j hj, hjo, rfl⟩) h4
      · intro h1
        refine ⟨fun j hjo hj h2 => ?_, fun q hq h2 h3 => ?_⟩
        · obtain ⟨-, α', i', j', hj, he⟩ := (mem_sep).1 hj
          rw [opair_inj, opair_inj] at he
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
          rw [tru_omega hjo] at h2
          exact h1 _ hj ((tru_omega hjo).2 h2)
        · obtain ⟨-, α', i', j, hj, hji, hjo, he⟩ := (mem_sep).1 h2
          rw [opair_inj, opair_inj] at he
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
          have h4 := ih j hji (hS.mem_of_mem hi hj)
          rw [jon, ite_eq_right hjo] at h4
          exact h1 j hj (h4.1 h3)
    · obtain ⟨-, α', i', j, hj, hji, hjo, he⟩ := (mem_sep).1 h
      rw [opair_inj, opair_inj] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      obtain ⟨h1, h2⟩ := opair_mem_prod.1 hq
      exact opair_mem_lexR.2 ⟨⟨⟨h1, h2⟩, opair_mem_prod.1 hp⟩, .inr ⟨rfl, opair_mem_memR.2 ⟨h2, hl' _ hi, hji⟩⟩⟩

/-- The union of the sets coded by the nodes `app r α` of the codes `app 𝒮 α` has a code. -/
theorem exists_code_bigU {r : V} (hρ : IsOrd ρ) (hl : IsOrd l) (h : ∀ α, α ∈ ρ → ∃ l', IsCode (app 𝒮 α) l' ∧ l' ⊆ l ∧ app r α ∈ l') :
    ∃ S m i, IsCode S m ∧ i ∈ m ∧ cdA S i = bigU ρ fun α => cdA (app 𝒮 α) (app r α) := by
  obtain ⟨m, h1, h2, h3⟩ := exists_joC (𝒮 := 𝒮) hρ hl
  obtain ⟨S, m', i, h4, hi, -, -, h5⟩ := h1.exists_or (A := repl ρ fun α => jon ρ l α (app r α)) fun z hz => by
    obtain ⟨α, hα, rfl⟩ := (mem_repl).1 hz
    obtain ⟨l', -, hl', hr⟩ := h α hα
    exact h2 α _ hα (hl' _ hr)
  refine ⟨S, m', i, h4, hi, SetModel.ext fun x => ?_⟩
  rw [mem_cdA, h5, mem_bigU]
  constructor
  · rintro ⟨hx, j, hj, h6⟩
    obtain ⟨α, hα, rfl⟩ := (mem_repl).1 hj
    obtain ⟨l', hS, hl', hr⟩ := h α hα
    exact ⟨α, hα, mem_cdA.2 ⟨hx, (h3 α l' x _ hα hS hl' hr).1 h6⟩⟩
  · rintro ⟨α, hα, h6⟩
    obtain ⟨hx, h6⟩ := mem_cdA.1 h6
    obtain ⟨l', hS, hl', hr⟩ := h α hα
    exact ⟨hx, _, (mem_repl).2 ⟨α, hα, rfl⟩, (h3 α l' x _ hα hS hl' hr).2 h6⟩

end Join

end Defs

/-! ### Uniform definitions and absoluteness -/

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.atm (hf : UT f) (hg : UT g) : UP fun A c => Atm (f A c) (g A c) := by unfold SetModel.Atm; prove_up

open Classical in
@[defnu] protected theorem UT.evc (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => evc (f A c) (g A c) (h A c) := by unfold SetModel.evc; prove_up

@[defnu] protected theorem UP.tru (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => Tru (f A c) (g A c) (h A c) := by unfold SetModel.Tru; prove_up

@[defnu] protected theorem UT.cdA (hf : UT f) (hg : UT g) : UT fun A c => cdA (f A c) (g A c) := by unfold SetModel.cdA; prove_up

@[defnu] protected theorem UP.isCode (hf : UT f) (hg : UT g) : UP fun A c => IsCode (f A c) (g A c) := by simp only [isCode_iff]; prove_up

end Uniform

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {S l x i : W}

theorem atm_iff : Atm (e x) (e i) ↔ Atm x i := by
  unfold Atm
  rw [← e.map_omega, e.exists_mem]
  exact exists_congr fun n => and_congr_right fun _ => by rw [← e.map_app, ← e.map_pr, e.eq_iff]

open Classical in
theorem map_evc : e (evc S x i) = evc (e S) (e x) (e i) := by
  refine e.map_recV (H' := fun i g => if (i ∈ (omega : U) ∧ Atm (e x) i) ∨ (i ∉ (omega : U) ∧ ∀ j, j ∈ i → j ∈ app (e S) i → app g j = ∅) then succ ∅ else ∅) (fun i g _ => ?_) i
  have h : ((e i ∈ (omega : U) ∧ Atm (e x) (e i)) ∨ (e i ∉ (omega : U) ∧ ∀ j, j ∈ e i → j ∈ app (e S) (e i) → app (e g) j = ∅)) ↔
      ((i ∈ (omega : W) ∧ Atm x i) ∨ (i ∉ (omega : W) ∧ ∀ j, j ∈ i → j ∈ app S i → app g j = ∅)) := by
    rw [e.atm_iff, ← e.map_omega, e.mem_iff, e.forall_mem]
    simp only [← e.map_app, e.mem_iff, ← e.map_empty, e.eq_iff]
  by_cases h1 : (i ∈ (omega : W) ∧ Atm x i) ∨ (i ∉ (omega : W) ∧ ∀ j, j ∈ i → j ∈ app S i → app g j = ∅)
  · rw [ite_eq_left h1, ite_eq_left (h.2 h1), e.map_succ, e.map_empty]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (h.1 h2), e.map_empty]

/-- **Truth is absolute.** -/
theorem tru_iff : Tru (e S) (e x) (e i) ↔ Tru S x i := by
  rw [Tru, Tru, ← e.map_evc, ← e.map_empty, Ne, e.eq_iff]

theorem isCode_iff : IsCode (e S) (e l) ↔ IsCode S l := by
  rw [SetModel.isCode_iff, SetModel.isCode_iff, e.isOrd_iff, ← e.map_omega, e.subset_iff, e.isFn_iff, e.forall_mem]
  simp only [← e.map_app, e.subset_iff]

/-- The set coded by a node is the same in two models with the same reals. -/
theorem map_cdA (hR : e (Rl W) = Rl U) : e (cdA S i) = cdA (e S) (e i) := by
  rw [cdA, cdA, ← hR]; exact e.map_sep fun x _ => e.tru_iff

end EndEmb

end SetModel
