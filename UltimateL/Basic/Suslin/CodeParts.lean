module

public import UltimateL.Basic.Suslin.InfinitaryCodes
public import UltimateL.Basic.SetTheory.OrderType
public import UltimateL.Basic.SetTheory.Hessenberg

/-!
# Parts of infinitary codes

* `IsCdPart S l H`: the set `H` of nodes of the code `S` on `l` contains the atoms and the successors of its elements. `hlN S l Q` is the least part that contains the set `Q` of nodes.
* `cpC S H`: the code on the order type of a part `H` with the same truth values (`IsCdPart.isCode_cpC`, `IsCdPart.tru_cpC`).
* `Sml δ S l Q`: the set `Q` of nodes is contained in a part of size less than `δ`.
* `IsCode.exists_layer`: a code with a new node for each element of a well-ordered set, which is true if none of a given set of old nodes is true.
* `IsCode.exists_copies`: a code that contains copies of `S` for the reals `trD D t w`, whose digits are digits of `w`.
* `IsCode.exists_flat`: a code that contains, for each `i ∈ I`, a node that is true at `w` if given sets of literals of the copies are true.
* `Ird S Q`: each node in `Q` is true at some real at which no smaller node in `Q` is true. `IsCritNode δ S l i`: an irredundant code of size at most `δ` with a node `i` such that the set of the
  successors of `i` is not in a part of size less than `δ`, but its proper initial segments and the single successors are.

Everything is proved in ZF.

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 11.
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Sets of size less than an uncountable cardinal -/

section Size

variable {δ x y α : V}

theorem IsCard.exists_square (hδ : IsCard δ) (hω : omega ∈ δ) (hx : SizeLt x δ) (hy : SizeLt y δ) :
    ∃ γ, γ ∈ δ ∧ IsOrd γ ∧ omega ⊆ γ ∧ x ≼ᶜ γ ∧ y ≼ᶜ γ ∧ prod γ γ ≼ᶜ γ := by
  obtain ⟨α, hα, h1⟩ := hx
  obtain ⟨β, hβ, h2⟩ := hy
  have h3 := hδ.1.union_mem (hδ.1.union_mem hα hβ) hω
  have h4 : (omega : V) ⊆ α ∪ β ∪ omega := fun z hz => mem_union.2 (.inr hz)
  exact ⟨_, h3, hδ.1.mem h3, h4, h1.trans (leC_of_subset fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))),
    h2.trans (leC_of_subset fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz)))), square_leC_ord (hδ.1.mem h3) h4⟩

theorem IsCard.sizeLt_prod (hδ : IsCard δ) (hω : omega ∈ δ) (hx : SizeLt x δ) (hy : SizeLt y δ) : SizeLt (prod x y) δ := by
  obtain ⟨γ, hγ, -, -, h1, h2, h3⟩ := hδ.exists_square hω hx hy
  exact ⟨γ, hγ, (prod_leC h1 h2).trans h3⟩

theorem IsCard.sizeLt_union (hδ : IsCard δ) (hω : omega ∈ δ) (hx : SizeLt x δ) (hy : SizeLt y δ) : SizeLt (x ∪ y) δ := by
  classical
  obtain ⟨γ, hγ, -, h0, ⟨f, hf⟩, ⟨g, hg⟩, h3⟩ := hδ.exists_square hω hx hy
  refine ⟨γ, hγ, (leC_of (F := fun z => if z ∈ x then opair (num 0) (app f z) else opair (num 1) (app g z)) (fun z hz => ?_) fun a b ha hb h => ?_ : x ∪ y ≼ᶜ prod γ γ).trans h3⟩
  · split_ifs with h
    · exact opair_mem_prod.2 ⟨h0 _ (num_mem_omega 0), hf.1.app_mem h⟩
    · exact opair_mem_prod.2 ⟨h0 _ (num_mem_omega 1), hg.1.app_mem ((mem_union.1 hz).resolve_left h)⟩
  · split_ifs at h with h1 h2 h2
    · exact hf.2 a b h1 h2 (opair_inj.1 h).2
    · exact absurd (opair_inj.1 h).1 (by simp [num_eq_iff])
    · exact absurd (opair_inj.1 h).1 (by simp [num_eq_iff])
    · exact hg.2 a b ((mem_union.1 ha).resolve_left h1) ((mem_union.1 hb).resolve_left h2) (opair_inj.1 h).2

theorem SizeLt.of_subset (h : x ⊆ y) (hy : SizeLt y δ) : SizeLt x δ := hy.mono (leC_of_subset h)

theorem sizeLt_of_mem (h : α ∈ δ) : SizeLt α δ := ⟨α, h, LeC.refl α⟩

/-- A set of ordinals and its order type have the same size. -/
theorem leC_col {A : V} (hA : ∀ a, a ∈ A → IsOrd a) : A ≼ᶜ col A A ∧ col A A ≼ᶜ A := by
  have h1 := (isExt_of_isOrd hA)
  exact ⟨leC_of (F := col A) (fun a ha => col_mem_col ha ha) fun a b ha hb h => h1.col_inj ha hb h,
    leC_of_bij (F := col A) (fun b hb => let ⟨a, ha, _, h⟩ := mem_col.1 hb; ⟨a, ha, h.symm⟩) fun a b ha hb h => h1.col_inj ha hb h⟩

/-- A set of ordinals has size less than the cardinal `δ` if and only if its order type is below `δ`. -/
theorem IsCard.sizeLt_iff_col (hδ : IsCard δ) {A : V} (hA : ∀ a, a ∈ A → IsOrd a) : SizeLt A δ ↔ col A A ∈ δ := by
  obtain ⟨h1, h2⟩ := leC_col hA
  constructor
  · rintro ⟨α, hα, h⟩
    refine ((isOrd_otp hA).mem_or_subset hδ.1).resolve_right fun h3 => ?_
    exact hδ.2 α hα (((leC_of_subset h3).trans h2).trans h)
  · exact fun h => ⟨_, h, h1⟩

end Size

/-! ### Parts of a code -/

/-- The set `H` of nodes of the code `S` contains the atoms and the successors of its elements. -/
def IsCdPart (S l H : V) : Prop := H ⊆ l ∧ omega ⊆ H ∧ ∀ i, i ∈ H → app S i ⊆ H

@[defn] protected theorem DP.isCdPart {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => IsCdPart (f c) (g c) (h c) := by
  unfold SetModel.IsCdPart; prove_def

/-- The least part of the code `S` that contains the set `Q` of nodes. -/
noncomputable def hlN (S l Q : V) : V := sep l fun j => ∀ H, IsCdPart S l H → Q ⊆ H → j ∈ H

@[defn] protected theorem DT.hlN {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => hlN (f c) (g c) (h c) := by
  unfold SetModel.hlN; prove_def

/-- The set `Q` of nodes is contained in a part of size less than `δ`. -/
def Sml (δ S l Q : V) : Prop := ∃ H, IsCdPart S l H ∧ Q ⊆ H ∧ SizeLt H δ

@[defn] protected theorem DP.sml {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => Sml (f c) (g c) (h c) (k c) := by
  unfold SetModel.Sml; prove_def

/-- The code on the order type of the part `H` with the same successors. -/
noncomputable def cpC (S H : V) : V := lam (col H H) fun a => repl (sep H fun j => ∃ i, i ∈ H ∧ col H i = a ∧ j ∈ app S i) (col H)

@[defn] protected theorem DT.cpC {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => cpC (f c) (g c) := by unfold SetModel.cpC; prove_def

section Parts

variable {S l H Q Q' δ x i j : V}

theorem IsCdPart.isOrd (hH : IsCdPart S l H) (h : IsCode S l) (hi : i ∈ H) : IsOrd i := h.isOrd.mem (hH.1 i hi)

theorem mem_hlN : j ∈ hlN S l Q ↔ j ∈ l ∧ ∀ H, IsCdPart S l H → Q ⊆ H → j ∈ H := mem_sep

theorem IsCode.isPart_self (h : IsCode S l) : IsCdPart S l l := ⟨Subset.refl l, h.omega_subset, fun _ hi _ hj => h.mem_of_mem hi hj⟩

theorem IsCode.isPart_omega (h : IsCode S l) : IsCdPart S l omega := ⟨h.omega_subset, Subset.refl _, fun i hi j hj => isOrd_omega.1 i hi j (h.sub i (h.omega_subset i hi) j hj)⟩

theorem IsCode.isPart_hlN (h : IsCode S l) (Q : V) : IsCdPart S l (hlN S l Q) :=
  ⟨fun _ hj => (mem_hlN.1 hj).1, fun j hj => mem_hlN.2 ⟨h.omega_subset j hj, fun _ hH _ => hH.2.1 j hj⟩,
    fun _ hi j hj => mem_hlN.2 ⟨h.mem_of_mem (mem_hlN.1 hi).1 hj, fun H hH hQ => hH.2.2 _ ((mem_hlN.1 hi).2 H hH hQ) j hj⟩⟩

theorem subset_hlN (hQ : Q ⊆ l) : Q ⊆ hlN S l Q := fun j hj => mem_hlN.2 ⟨hQ j hj, fun _ _ h => h j hj⟩

theorem hlN_subset (hH : IsCdPart S l H) (hQ : Q ⊆ H) : hlN S l Q ⊆ H := fun _ hj => (mem_hlN.1 hj).2 H hH hQ

theorem sml_iff (h : IsCode S l) (hQ : Q ⊆ l) : Sml δ S l Q ↔ SizeLt (hlN S l Q) δ :=
  ⟨fun ⟨_, hH, h1, h2⟩ => h2.of_subset (hlN_subset hH h1), fun h1 => ⟨_, h.isPart_hlN Q, subset_hlN hQ, h1⟩⟩

theorem Sml.mono (h : Sml δ S l Q) (hQ : Q' ⊆ Q) : Sml δ S l Q' := let ⟨H, h1, h2, h3⟩ := h; ⟨H, h1, Subset.trans hQ h2, h3⟩

theorem Sml.sizeLt (h : Sml δ S l Q) : SizeLt Q δ := let ⟨_, _, h2, h3⟩ := h; h3.of_subset h2

theorem IsCdPart.union {H' : V} (hH : IsCdPart S l H) (hH' : IsCdPart S l H') : IsCdPart S l (H ∪ H') :=
  ⟨fun z hz => (mem_union.1 hz).elim (hH.1 z) (hH'.1 z), fun z hz => mem_union.2 (.inl (hH.2.1 z hz)),
    fun i hi j hj => mem_union.2 ((mem_union.1 hi).imp (fun h => hH.2.2 i h j hj) fun h => hH'.2.2 i h j hj)⟩

theorem Sml.union (hδ : IsCard δ) (hω : omega ∈ δ) (h : Sml δ S l Q) (h' : Sml δ S l Q') : Sml δ S l (Q ∪ Q') := by
  obtain ⟨H, h1, h2, h3⟩ := h
  obtain ⟨H', h1', h2', h3'⟩ := h'
  exact ⟨_, h1.union h1', fun z hz => mem_union.2 ((mem_union.1 hz).imp (h2 z) (h2' z)), hδ.sizeLt_union hω h3 h3'⟩

namespace IsCdPart

variable (hH : IsCdPart S l H) (h : IsCode S l)

include hH h

theorem isOrd_col : IsOrd (col H H) := isOrd_otp fun _ hi => hH.isOrd h hi

omit h in
theorem col_omega (hi : i ∈ (omega : V)) : col H i = i := col_eq_self isOrd_omega.1 hH.2.1 (isOrd_omega.1 i hi)

theorem col_inj (hi : i ∈ H) (hj : j ∈ H) (he : col H i = col H j) : i = j := (isExt_of_isOrd fun _ hi => hH.isOrd h hi).col_inj hi hj he

theorem col_mem_iff (hi : i ∈ H) : col H i ∈ col H j ↔ i ∈ j := (isExt_of_isOrd fun _ hi => hH.isOrd h hi).col_mem_iff hi

theorem col_mem_omega_iff (hi : i ∈ H) : col H i ∈ (omega : V) ↔ i ∈ (omega : V) := by
  refine ⟨fun h1 => ?_, fun h1 => by rwa [hH.col_omega h1]⟩
  have h2 := hH.col_omega h1
  rwa [hH.col_inj h hi (hH.2.1 _ h1) h2.symm]

/-- The successors in the collapse of a part. -/
theorem mem_app_cpC (hi : i ∈ H) {a : V} : a ∈ app (cpC S H) (col H i) ↔ ∃ j, j ∈ app S i ∧ a = col H j := by
  rw [cpC, app_lam (col_mem_col hi hi), mem_repl]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨-, i', hi', he, hj⟩ := (mem_sep).1 hj
    exact ⟨j, hH.col_inj h hi' hi he ▸ hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (mem_sep).2 ⟨hH.2.2 i hi j hj, i, hi, rfl, hj⟩, rfl⟩

/-- **The collapse of a part of a code is a code.** -/
theorem isCode_cpC : IsCode (cpC S H) (col H H) := by
  refine ⟨hH.isOrd_col h, fun i hi => ?_, isFn_lam _, fun a ha b hb => ?_⟩
  · rw [← hH.col_omega hi]; exact col_mem_col (hH.2.1 i hi) (hH.2.1 i hi)
  · obtain ⟨i, hi, -, rfl⟩ := mem_col.1 ha
    obtain ⟨j, hj, rfl⟩ := (hH.mem_app_cpC h hi).1 hb
    exact (hH.col_mem_iff h (hH.2.2 i hi j hj)).2 (h.sub i (hH.1 i hi) j hj)

/-- The nodes of a part keep their truth values in the collapse. -/
theorem tru_cpC (hi : i ∈ H) : Tru (cpC S H) x (col H i) ↔ Tru S x i := by
  refine mem_induction (P := fun i => i ∈ H → (Tru (cpC S H) x (col H i) ↔ Tru S x i)) (by prove_def) (fun i ih hi => ?_) i hi
  by_cases hio : i ∈ (omega : V)
  · rw [hH.col_omega hio, tru_omega hio, tru_omega hio]
  rw [(hH.isCode_cpC h).tru_iff (col_mem_col hi hi) (fun h1 => hio ((hH.col_mem_omega_iff h hi).1 h1)), h.tru_iff (hH.1 i hi) hio]
  constructor
  · intro h1 j hj h2
    exact h1 _ ((hH.mem_app_cpC h hi).2 ⟨j, hj, rfl⟩) ((ih j (h.sub i (hH.1 i hi) j hj) (hH.2.2 i hi j hj)).2 h2)
  · intro h1 a ha h2
    obtain ⟨j, hj, rfl⟩ := (hH.mem_app_cpC h hi).1 ha
    exact h1 j hj ((ih j (h.sub i (hH.1 i hi) j hj) (hH.2.2 i hi j hj)).1 h2)

theorem cdA_cpC (hi : i ∈ H) : cdA (cpC S H) (col H i) = cdA S i := SetModel.ext fun x => by rw [mem_cdA, mem_cdA, hH.tru_cpC h hi]

end IsCdPart

end Parts

/-! ### Irredundant sets of nodes -/

/-- Each node in the set `Q` is true at some real at which no smaller node in `Q` is true. -/
def Ird (S Q : V) : Prop := ∀ k, k ∈ Q → ∃ x, x ∈ Rl V ∧ Tru S x k ∧ ∀ j, j ∈ Q → j ∈ k → ¬ Tru S x j

@[defn] protected theorem DP.ird {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => Ird (f c) (g c) := by unfold SetModel.Ird; prove_def

/-- The code `S` on `l` has size at most `δ` and is irredundant, and `i` is a node for which the set of the successors is not contained in a part of size less than `δ`, but each proper initial segment
of this set and each single successor is. -/
structure IsCritNode (δ S l i : V) : Prop where
  code : IsCode S l
  size : l ≼ᶜ δ
  mem : i ∈ l
  notMem : i ∉ (omega : V)
  ird : ∀ m, m ∈ l → m ∉ (omega : V) → Ird S (app S m)
  large : ¬ Sml δ S l (app S i)
  init : ∀ s, s ∈ app S i → Sml δ S l (sep (app S i) fun k => k ∈ s)
  node : ∀ s, s ∈ app S i → Sml δ S l (upair s s)

theorem Ird.mono {S Q Q' : V} (h : Ird S Q) (hQ : Q' ⊆ Q) : Ird S Q' := fun k hk =>
  let ⟨x, hx, h1, h2⟩ := h k (hQ k hk); ⟨x, hx, h1, fun j hj => h2 j (hQ j hj)⟩

/-! ### New nodes over the parts of a code -/

section Layers

variable {S l H R N K J D I K₁ K₂ x w t k i j p : V}

/-- **One layer of new nodes.** The code `S` with a new node for each element `p` of a well-ordered set `N`. This node is true if and only if no old node `j` with `⟨p, j⟩ ∈ K` is true. A part of the
old code with the new nodes over it is a part of the new code. -/
theorem IsCode.exists_layer (hS : IsCode S l) (hR : IsWellOn R N) (K : V) : ∃ S' l' ν : V, IsCode S' l' ∧ l ⊆ l' ∧ (∀ x j, j ∈ l → (Tru S' x j ↔ Tru S x j)) ∧
    (∀ p, p ∈ N → app ν p ∈ l' ∧ app ν p ∉ (omega : V) ∧ ∀ x, Tru S' x (app ν p) ↔ ∀ j, j ∈ l → opair p j ∈ K → ¬ Tru S x j) ∧
      ∀ H P, IsCdPart S l H → P ⊆ N → (∀ p j, p ∈ P → j ∈ l → opair p j ∈ K → j ∈ H) → IsCdPart S' l' (H ∪ repl P (app ν)) := by
  have h0 : ∀ p, p ∈ N → app (lam N (xn l R N)) p = xn l R N p := fun p hp => app_lam hp
  have hC : ∀ p q, q ∈ N → opair p q ∈ (∅ : V) → opair q p ∈ R := fun _ _ _ h => (notMem_empty _ h).elim
  refine ⟨xC S l R N K ∅, xl l R N, lam N (xn l R N), isCode_xC hS hR, fun z hz => (mem_xl_iff hS.isOrd hR).2 (.inl hz), fun x j hj => tru_xC_old hS.isOrd hj, fun p hp => ?_, fun H P hH hP h => ?_⟩
  · rw [h0 p hp]
    refine ⟨xn_mem_xl hR hp, fun h => xn_notMem _ _ _ _ (hS.omega_subset _ h), fun x => ?_⟩
    rw [tru_xC_new hS hR hp (hC p)]
    exact and_iff_left fun q _ h => (notMem_empty _ h).elim
  · refine ⟨fun z hz => ?_, fun z hz => mem_union.2 (.inl (hH.2.1 z hz)), fun i hi j hj => ?_⟩
    · rcases mem_union.1 hz with hz | hz
      · exact (mem_xl_iff hS.isOrd hR).2 (.inl (hH.1 z hz))
      · obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hz
        rw [h0 p (hP p hp)]; exact xn_mem_xl hR (hP p hp)
    · rcases mem_union.1 hi with hi | hi
      · rw [app_xC_old (hH.1 i hi)] at hj
        exact mem_union.2 (.inl (hH.2.2 i hi j hj))
      · obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hi
        rw [h0 p (hP p hp)] at hj
        rcases (mem_app_xC_new hR (hP p hp) (hC p)).1 hj with ⟨h1, h2⟩ | ⟨q, -, h1, -⟩
        · exact mem_union.2 (.inl (h p j hp h1 h2))
        · exact (notMem_empty _ h1).elim

/-- The real whose digit at `n` is the digit of `w` at `app D ⟨t, n⟩`. -/
noncomputable def trD (D t w : V) : V := lam omega fun n => app w (app D (opair t n))

@[defn] protected theorem DT.trD {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => trD (f c) (g c) (h c) := by unfold SetModel.trD; prove_def

/-- The atom for the digit of `w` that is the digit of `trD D t w` in the atom `k`. The number `∅` is an atom that is not true at any real. -/
noncomputable def dgA (D t k : V) : V := lst fun a => (k = ∅ ∧ a = ∅) ∨ ∃ n m, n ∈ (omega : V) ∧ m ∈ (omega : V) ∧ k = pr n m ∧ a = pr (app D (opair t n)) m

@[defn] protected theorem DT.dgA {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => dgA (f c) (g c) (h c) := by unfold SetModel.dgA; prove_def

theorem not_atm_empty (hx : x ∈ Rl V) : ¬ Atm x ∅ := fun ⟨_, hn, h⟩ => pr_ne hn ((mem_Rl.1 hx).app_mem hn) h.symm

theorem dgA_spec (hD : ∀ n, n ∈ (omega : V) → app D (opair t n) ∈ (omega : V)) (hk : k ∈ (omega : V)) : dgA D t k ∈ (omega : V) ∧ (k = ∅ ∧ dgA D t k = ∅ ∨
    ∃ n m, n ∈ (omega : V) ∧ m ∈ (omega : V) ∧ k = pr n m ∧ dgA D t k = pr (app D (opair t n)) m) := by
  have h1 : ∃ a, a ∈ (omega : V) ∧ ((k = ∅ ∧ a = ∅) ∨ ∃ n m, n ∈ (omega : V) ∧ m ∈ (omega : V) ∧ k = pr n m ∧ a = pr (app D (opair t n)) m) := by
    by_cases h : k = ∅
    · exact ⟨∅, empty_mem_omega, .inl ⟨h, rfl⟩⟩
    · obtain ⟨n, m, hn, hm, h⟩ := exists_pr hk h
      exact ⟨_, pr_mem (hD n hn) hm, .inr ⟨n, m, hn, hm, h, rfl⟩⟩
  obtain ⟨a, ha, h⟩ := h1
  have h2 := (lst_spec (P := fun a => (k = ∅ ∧ a = ∅) ∨ ∃ n m, n ∈ (omega : V) ∧ m ∈ (omega : V) ∧ k = pr n m ∧ a = pr (app D (opair t n)) m) (isOrd_of_mem_omega ha) h).2.1
  refine ⟨?_, h2⟩
  rcases h2 with ⟨-, h2⟩ | ⟨n, m, hn, hm, -, h2⟩
  · rw [dgA, h2]; exact empty_mem_omega
  · rw [dgA, h2]; exact pr_mem (hD n hn) hm

theorem trD_mem (hD : ∀ n, n ∈ (omega : V) → app D (opair t n) ∈ (omega : V)) (hw : w ∈ Rl V) : trD D t w ∈ Rl V :=
  mem_Rl.2 ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact (mem_Rl.1 hw).app_mem (hD n hn))

theorem atm_dgA (hD : ∀ n, n ∈ (omega : V) → app D (opair t n) ∈ (omega : V)) (hw : w ∈ Rl V) (hk : k ∈ (omega : V)) : Atm w (dgA D t k) ↔ Atm (trD D t w) k := by
  rcases (dgA_spec hD hk).2 with ⟨rfl, h⟩ | ⟨n, m, hn, hm, rfl, h⟩
  · rw [h]; exact iff_of_false (not_atm_empty hw) (not_atm_empty (trD_mem hD hw))
  · rw [h, atm_pr hw (hD n hn) hm, atm_pr (trD_mem hD hw) hn hm, trD, app_lam hn]

/-- **Copies of a code.** A code that contains, for each `t ∈ J`, a copy of the code `S` in which a node is true at `w` if and only if it is true in `S` at `trD D t w`. -/
theorem IsCode.exists_copies (hS : IsCode S l) (hR : IsWellOn R J) (hD : ∀ t n, t ∈ J → n ∈ (omega : V) → app D (opair t n) ∈ (omega : V)) :
    ∃ S' l' ν : V, IsCode S' l' ∧ (∀ t i, t ∈ J → i ∈ l → app ν (opair t i) ∈ l' ∧ ∀ w, w ∈ Rl V → (Tru S' w (app ν (opair t i)) ↔ Tru S (trD D t w) i)) ∧
      ∀ H, IsCdPart S l H → IsCdPart S' l' (omega ∪ repl (prod J H) (app ν)) := by
  classical
  let N := prod J l
  let R' := lexR R J (memR l) l
  let K := sep (prod N omega) fun z => ∃ t i j, j ∈ app S i ∧ j ∈ (omega : V) ∧ z = opair (opair t i) (dgA D t j)
  let C := sep (prod N N) fun z => ∃ t i j, j ∈ app S i ∧ j ∈ i ∧ j ∉ (omega : V) ∧ z = opair (opair t i) (opair t j)
  let F : V → V := fun p => if psnd p ∈ (omega : V) then dgA D (pfst p) (psnd p) else xn omega R' N p
  have hF : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => by prove_def
  have hR' : IsWellOn R' N := isWellOn_lexR hR (isWellOn_memR hS.isOrd)
  have hN : ∀ {t i}, t ∈ J → i ∈ l → opair t i ∈ N := fun ht hi => opair_mem_prod.2 ⟨ht, hi⟩
  have h0 : ∀ t i, t ∈ J → i ∈ l → i ∈ (omega : V) → app (lam N F) (opair t i) = dgA D t i := fun t i ht hi hio => by
    rw [app_lam (hN ht hi) (hF (by prove_def))]; simp only [F, psnd_opair, pfst_opair]; exact ite_eq_left hio
  have h0' : ∀ t i, t ∈ J → i ∈ l → i ∉ (omega : V) → app (lam N F) (opair t i) = xn omega R' N (opair t i) := fun t i ht hi hio => by
    rw [app_lam (hN ht hi) (hF (by prove_def))]; simp only [F, psnd_opair]; exact ite_eq_right hio
  have hC : ∀ p q, q ∈ N → opair p q ∈ C → opair q p ∈ R' := fun p q hq h => by
    obtain ⟨h1, t, i, j, hj, hji, -, h2⟩ := (mem_sep).1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    exact opair_mem_lexR.2 ⟨⟨opair_mem_prod.1 hq, opair_mem_prod.1 (opair_mem_prod.1 h1).1⟩, .inr ⟨rfl, opair_mem_memR.2 ⟨(opair_mem_prod.1 hq).2, (opair_mem_prod.1 (opair_mem_prod.1 h1).1).2, hji⟩⟩⟩
  have hK : ∀ t i a, opair (opair t i) a ∈ K → ∃ j, j ∈ app S i ∧ j ∈ (omega : V) ∧ a = dgA D t j := fun t i a h => by
    obtain ⟨-, t', i', j, hj, hjo, h2⟩ := (mem_sep).1 h
    rw [opair_inj, opair_inj] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
    exact ⟨j, hj, hjo, rfl⟩
  have hC' : ∀ t i q, opair (opair t i) q ∈ C → ∃ j, j ∈ app S i ∧ j ∉ (omega : V) ∧ q = opair t j := fun t i a h => by
    obtain ⟨-, t', i', j, hj, -, hjo, h2⟩ := (mem_sep).1 h
    rw [opair_inj, opair_inj] at h2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
    exact ⟨j, hj, hjo, rfl⟩
  have hmem : ∀ t i, t ∈ J → i ∈ l → app (lam N F) (opair t i) ∈ xl omega R' N := fun t i ht hi => by
    by_cases hio : i ∈ (omega : V)
    · rw [h0 t i ht hi hio]; exact (mem_xl_iff isOrd_omega hR').2 (.inl (dgA_spec (fun n hn => hD t n ht hn) hio).1)
    · rw [h0' t i ht hi hio]; exact xn_mem_xl hR' (hN ht hi)
  refine ⟨xC (atC V) omega R' N K C, xl omega R' N, lam N F, isCode_xC isCode_atC hR', fun t i ht hi => ⟨hmem t i ht hi, fun w hw => ?_⟩, fun H hH => ?_⟩
  · have hD' := fun n hn => hD t n ht hn
    refine mem_induction (P := fun i => i ∈ l → (Tru (xC (atC V) omega R' N K C) w (app (lam N F) (opair t i)) ↔ Tru S (trD D t w) i)) (by prove_def) (fun i ih hi => ?_) i hi
    by_cases hio : i ∈ (omega : V)
    · rw [h0 t i ht hi hio, tru_omega (dgA_spec hD' hio).1, tru_omega hio, atm_dgA hD' hw hio]
    rw [h0' t i ht hi hio, tru_xC_new isCode_atC hR' (hN ht hi) (hC _), hS.tru_iff hi hio]
    constructor
    · rintro ⟨h1, h2⟩ j hj h3
      have hjl := hS.mem_of_mem hi hj
      have h4 := (ih j (hS.sub i hi j hj) hjl).2 h3
      by_cases hjo : j ∈ (omega : V)
      · have h5 := (dgA_spec hD' hjo).1
        rw [h0 t j ht hjl hjo, tru_omega h5] at h4
        exact h1 _ h5 ((mem_sep).2 ⟨opair_mem_prod.2 ⟨hN ht hi, h5⟩, t, i, j, hj, hjo, rfl⟩) ((tru_omega h5).2 h4)
      · rw [h0' t j ht hjl hjo] at h4
        exact h2 _ (hN ht hjl) ((mem_sep).2 ⟨opair_mem_prod.2 ⟨hN ht hi, hN ht hjl⟩, t, i, j, hj, hS.sub i hi j hj, hjo, rfl⟩) h4
    · intro h1
      refine ⟨fun a hao ha h2 => ?_, fun q _ hq h2 => ?_⟩
      · obtain ⟨j, hj, hjo, rfl⟩ := hK t i a ha
        have hjl := hS.mem_of_mem hi hj
        refine h1 j hj ((ih j (hS.sub i hi j hj) hjl).1 ?_)
        rw [h0 t j ht hjl hjo, tru_omega hao]; exact (tru_omega hao).1 h2
      · obtain ⟨j, hj, hjo, rfl⟩ := hC' t i q hq
        have hjl := hS.mem_of_mem hi hj
        refine h1 j hj ((ih j (hS.sub i hi j hj) hjl).1 ?_)
        rwa [h0' t j ht hjl hjo]
  · have hJH : ∀ z, z ∈ repl (prod J H) (app (lam N F)) ↔ ∃ t i, t ∈ J ∧ i ∈ H ∧ z = app (lam N F) (opair t i) := fun z => by
      rw [mem_repl]
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨t, i, ht, hi, rfl⟩ := mem_prod.1 hp
        exact ⟨t, i, ht, hi, rfl⟩
      · rintro ⟨t, i, ht, hi, rfl⟩; exact ⟨_, opair_mem_prod.2 ⟨ht, hi⟩, rfl⟩
    refine ⟨fun z hz => ?_, fun z hz => mem_union.2 (.inl hz), fun a ha b hb => ?_⟩
    · rcases mem_union.1 hz with hz | hz
      · exact (mem_xl_iff isOrd_omega hR').2 (.inl hz)
      · obtain ⟨t, i, ht, hi, rfl⟩ := (hJH z).1 hz
        exact hmem t i ht (hH.1 i hi)
    · by_cases hao : a ∈ (omega : V)
      · rw [app_xC_old hao, atC, app_lam hao] at hb; exact (notMem_empty _ hb).elim
      rcases mem_union.1 ha with ha | ha
      · exact (hao ha).elim
      obtain ⟨t, i, ht, hi, rfl⟩ := (hJH a).1 ha
      have hil := hH.1 i hi
      by_cases hio : i ∈ (omega : V)
      · rw [h0 t i ht hil hio] at hao; exact (hao (dgA_spec (fun n hn => hD t n ht hn) hio).1).elim
      rw [h0' t i ht hil hio] at hb
      rcases (mem_app_xC_new hR' (hN ht hil) (hC _)).1 hb with ⟨h1, -⟩ | ⟨q, hq, h1, rfl⟩
      · exact mem_union.2 (.inl h1)
      · obtain ⟨j, hj, hjo, rfl⟩ := hC' t i q h1
        have hjH := hH.2.2 i hi j hj
        exact mem_union.2 (.inr ((hJH _).2 ⟨t, j, ht, hjH, (h0' t j ht (hH.1 j hjH) hjo).symm⟩))

end Layers

/-! ### Flat combinations of literals -/

variable (V) in
open Classical in
/-- The positions of the digits of the components of a real `w = jn z (jn a b)`: these are `z`, `a`, `b`, `jn a b` and `w`. -/
noncomputable def trI : V := lam (prod (num 5) omega) fun p => if pfst p = num 0 then dbl (psnd p) else if pfst p = num 1 then succ (dbl (dbl (psnd p))) else
  if pfst p = num 2 then succ (dbl (succ (dbl (psnd p)))) else if pfst p = num 3 then succ (dbl (psnd p)) else psnd p

/-- The component number `t < 5` of the real `w = jn z (jn a b)`, that is, `z`, `a`, `b`, `jn a b` or `w`. -/
noncomputable def cmR (t w : V) : V := trD (trI V) t w

@[defn] protected theorem DT.cmR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => cmR (f c) (g c) := by
  classical unfold SetModel.cmR SetModel.trI; prove_def

/-- The literals for `i` are true at `w`: the nodes `k` with `⟨i, t, k⟩ ∈ A` are true at the component `t` of `w`, and the nodes `k` with `⟨i, t, k⟩ ∈ B` are not. -/
def Flt (S A B i w : V) : Prop := (∀ t k, opair i (opair t k) ∈ A → Tru S (cmR t w) k) ∧ ∀ t k, opair i (opair t k) ∈ B → ¬ Tru S (cmR t w) k

@[defn] protected theorem DP.flt {f g h k j : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hj : DT j) : DP fun c => Flt (f c) (g c) (h c) (k c) (j c) := by
  unfold SetModel.Flt; prove_def

section Flat

variable {S l R I A B t w x i j k δ : V}

theorem app_trI {n : V} (ht : t ∈ (num 5 : V)) (hn : n ∈ (omega : V)) [Decidable (t = num 0)] [Decidable (t = num 1)] [Decidable (t = num 2)] [Decidable (t = num 3)] :
    app (trI V) (opair t n) = if t = num 0 then dbl n else if t = num 1 then succ (dbl (dbl n)) else if t = num 2 then succ (dbl (succ (dbl n))) else if t = num 3 then succ (dbl n) else n := by
  classical
  rw [trI, app_lam (opair_mem_prod.2 ⟨ht, hn⟩), pfst_opair, psnd_opair]
  split_ifs <;> rfl

theorem trI_mem {n : V} (ht : t ∈ (num 5 : V)) (hn : n ∈ (omega : V)) : app (trI V) (opair t n) ∈ (omega : V) := by
  classical
  rw [app_trI ht hn]
  split_ifs
  · exact dbl_mem hn
  · exact succ_mem_omega (dbl_mem (dbl_mem hn))
  · exact succ_mem_omega (dbl_mem (succ_mem_omega (dbl_mem hn)))
  · exact succ_mem_omega (dbl_mem hn)
  · exact hn

theorem cmR_mem (ht : t ∈ (num 5 : V)) (hw : w ∈ Rl V) : cmR t w ∈ Rl V := trD_mem (fun _ hn => trI_mem ht hn) hw

theorem cmR_eq {m : V → V} {y : V} (hy : IsFn y omega) (hm : ∀ n, n ∈ (omega : V) → app (trI V) (opair t n) = m n) (h : ∀ n, n ∈ (omega : V) → app y n = app w (m n)) : cmR t w = y := by
  have h1 : IsFn (cmR t w) omega := isFn_lam _
  exact h1.ext hy fun n hn => by rw [cmR, trD, app_lam hn, hm n hn, h n hn]

theorem cmR_zero (w : V) : cmR (num 0) w = evn w := by
  classical
  exact cmR_eq (m := dbl) (isFn_lam _) (fun n hn => by rw [app_trI (num_mem_num (by decide)) hn, ite_eq_left rfl]) fun n hn => app_evn hn

theorem cmR_one (w : V) : cmR (num 1) w = evn (odd w) := by
  classical
  exact cmR_eq (m := fun n => succ (dbl (dbl n))) (isFn_lam _) (fun n hn => by
    rw [app_trI (num_mem_num (by decide)) hn, ite_eq_right (by simp [num_eq_iff]), ite_eq_left rfl]) fun n hn => by rw [app_evn hn, app_odd (dbl_mem hn)]

theorem cmR_two (w : V) : cmR (num 2) w = odd (odd w) := by
  classical
  exact cmR_eq (m := fun n => succ (dbl (succ (dbl n)))) (isFn_lam _) (fun n hn => by
    rw [app_trI (num_mem_num (by decide)) hn, ite_eq_right (by simp [num_eq_iff]), ite_eq_right (by simp [num_eq_iff]), ite_eq_left rfl]) fun n hn => by
      rw [app_odd hn, app_odd (succ_mem_omega (dbl_mem hn))]

theorem cmR_three (w : V) : cmR (num 3) w = odd w := by
  classical
  exact cmR_eq (m := fun n => succ (dbl n)) (isFn_lam _) (fun n hn => by
    rw [app_trI (num_mem_num (by decide)) hn, ite_eq_right (by simp [num_eq_iff]), ite_eq_right (by simp [num_eq_iff]), ite_eq_right (by simp [num_eq_iff]), ite_eq_left rfl]) fun n hn => app_odd hn

theorem cmR_four (hw : w ∈ Rl V) : cmR (num 4) w = w := by
  classical
  exact cmR_eq (m := fun n => n) (mem_Rl.1 hw).isFn (fun n hn => by
    rw [app_trI (num_mem_num (by decide)) hn, ite_eq_right (by simp [num_eq_iff]), ite_eq_right (by simp [num_eq_iff]), ite_eq_right (by simp [num_eq_iff]), ite_eq_right (by simp [num_eq_iff])])
    fun n _ => rfl

/-- **Flat combinations of literals.** For sets `A` and `B` of triples `⟨i, t, k⟩` with `i ∈ I` there is a code with a node for each `i ∈ I` that is true at `w` if and only if the literals for `i` are
true at `w`. If the nodes `k` for `i ∈ P` are in one small part, then the new nodes for `i ∈ P` are in one small part. -/
theorem IsCode.exists_flat (hS : IsCode S l) (hR : IsWellOn R I) (hA : A ⊆ prod I (prod (num 5) l)) (hB : B ⊆ prod I (prod (num 5) l)) :
    ∃ S' l' ν : V, IsCode S' l' ∧ (∀ i, i ∈ I → app ν i ∈ l' ∧ ∀ w, w ∈ Rl V → (Tru S' w (app ν i) ↔ Flt S A B i w)) ∧
      ∀ δ Q P, IsCard δ → omega ∈ δ → Sml δ S l Q → P ⊆ I → (∀ i t k, i ∈ P → opair i (opair t k) ∈ A ∨ opair i (opair t k) ∈ B → k ∈ Q) → SizeLt P δ → Sml δ S' l' (repl P (app ν)) := by
  have h3 : IsWellOn (memR (num 5)) (num 5 : V) := isWellOn_memR (isOrd_of_mem_omega (num_mem_omega 5))
  obtain ⟨S₁, l₁, ν₁, hS₁, h1, h1'⟩ := hS.exists_copies h3 (D := trI V) fun t n ht hn => trI_mem ht hn
  let N := prod (num 5) l
  let K₂ := sep (prod N l₁) fun z => ∃ p, z = opair p (app ν₁ p)
  have hN : ∀ {t k}, t ∈ (num 5 : V) → k ∈ l → opair t k ∈ N := fun ht hk => opair_mem_prod.2 ⟨ht, hk⟩
  have hK₂ : ∀ p j, opair p j ∈ K₂ ↔ (p ∈ N ∧ j ∈ l₁) ∧ j = app ν₁ p := fun p j => by
    refine (mem_sep).trans (and_congr opair_mem_prod ⟨fun ⟨p', h⟩ => ?_, fun h => ⟨p, by rw [h]⟩⟩)
    obtain ⟨rfl, h⟩ := opair_inj.1 h; exact h
  obtain ⟨S₂, l₂, ν₂, hS₂, hl₂, h2, h2n, h2'⟩ := hS₁.exists_layer (isWellOn_lexR h3 (isWellOn_memR hS.isOrd) : IsWellOn _ N) K₂
  let K₃ := sep (prod I l₂) fun z => ∃ i t k, (opair i (opair t k) ∈ A ∧ z = opair i (app ν₂ (opair t k))) ∨ (opair i (opair t k) ∈ B ∧ z = opair i (app ν₁ (opair t k)))
  have hK₃ : ∀ i j, opair i j ∈ K₃ ↔ (i ∈ I ∧ j ∈ l₂) ∧ ∃ t k, (opair i (opair t k) ∈ A ∧ j = app ν₂ (opair t k)) ∨ (opair i (opair t k) ∈ B ∧ j = app ν₁ (opair t k)) := fun i j => by
    refine (mem_sep).trans (and_congr opair_mem_prod ⟨fun ⟨i', t, k, h⟩ => ⟨t, k, ?_⟩, fun ⟨t, k, h⟩ => ⟨i, t, k, h.imp (fun h => ⟨h.1, by rw [h.2]⟩) fun h => ⟨h.1, by rw [h.2]⟩⟩⟩)
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> obtain ⟨rfl, h1⟩ := opair_inj.1 h'
    · exact .inl ⟨h, h1⟩
    · exact .inr ⟨h, h1⟩
  obtain ⟨S₃, l₃, ν₃, hS₃, hl₃, h3o, h3n, h3'⟩ := hS₂.exists_layer hR K₃
  have hA' : ∀ {i t k}, opair i (opair t k) ∈ A → t ∈ (num 5 : V) ∧ k ∈ l := fun h => opair_mem_prod.1 (opair_mem_prod.1 (hA _ h)).2
  have hB' : ∀ {i t k}, opair i (opair t k) ∈ B → t ∈ (num 5 : V) ∧ k ∈ l := fun h => opair_mem_prod.1 (opair_mem_prod.1 (hB _ h)).2
  have hpos : ∀ t k w, t ∈ (num 5 : V) → k ∈ l → w ∈ Rl V → (Tru S₂ w (app ν₁ (opair t k)) ↔ Tru S (cmR t w) k) := fun t k w ht hk hw => by
    rw [h2 _ _ (h1 t k ht hk).1]; exact (h1 t k ht hk).2 w hw
  have hneg : ∀ t k w, t ∈ (num 5 : V) → k ∈ l → w ∈ Rl V → (Tru S₂ w (app ν₂ (opair t k)) ↔ ¬ Tru S (cmR t w) k) := fun t k w ht hk hw => by
    rw [(h2n _ (hN ht hk)).2.2 w, cmR, ← (h1 t k ht hk).2 w hw]
    constructor
    · exact fun h => h _ (h1 t k ht hk).1 ((hK₂ _ _).2 ⟨⟨hN ht hk, (h1 t k ht hk).1⟩, rfl⟩)
    · rintro h j - hj; rw [((hK₂ _ _).1 hj).2]; exact h
  refine ⟨S₃, l₃, ν₃, hS₃, fun i hi => ⟨(h3n i hi).1, fun w hw => ?_⟩, fun δ Q P hδ hω hQ hP hPQ hPδ => ?_⟩
  · rw [(h3n i hi).2.2 w]
    constructor
    · refine fun h => ⟨fun t k h4 => ?_, fun t k h4 => ?_⟩
      · obtain ⟨ht, hk⟩ := hA' h4
        have h5 := (h2n _ (hN ht hk)).1
        have h6 := h _ h5 ((hK₃ _ _).2 ⟨⟨hi, h5⟩, t, k, .inl ⟨h4, rfl⟩⟩)
        rwa [hneg t k w ht hk hw, not_not] at h6
      · obtain ⟨ht, hk⟩ := hB' h4
        have h5 := hl₂ _ (h1 t k ht hk).1
        have h6 := h _ h5 ((hK₃ _ _).2 ⟨⟨hi, h5⟩, t, k, .inr ⟨h4, rfl⟩⟩)
        rwa [hpos t k w ht hk hw] at h6
    · rintro ⟨h4, h5⟩ j - hj
      obtain ⟨-, t, k, ⟨h6, rfl⟩ | ⟨h6, rfl⟩⟩ := (hK₃ _ _).1 hj
      · obtain ⟨ht, hk⟩ := hA' h6
        rw [hneg t k w ht hk hw, not_not]; exact h4 t k h6
      · obtain ⟨ht, hk⟩ := hB' h6
        rw [hpos t k w ht hk hw]; exact h5 t k h6
  · obtain ⟨H, hH, hQH, hHδ⟩ := hQ
    have h4 := h2' _ (prod (num 5) H) (h1' H hH) (fun z hz => by
        obtain ⟨t, k, ht, hk, rfl⟩ := mem_prod.1 hz
        exact hN ht (hH.1 k hk)) fun p j hp _ hj => by
          rw [((hK₂ _ _).1 hj).2]; exact mem_union.2 (.inr ((mem_repl).2 ⟨p, hp, rfl⟩))
    have h5 := h3' _ P h4 hP fun i j hi _ hj => by
      obtain ⟨-, t, k, ⟨h6, rfl⟩ | ⟨h6, rfl⟩⟩ := (hK₃ _ _).1 hj
      · exact mem_union.2 (.inr ((mem_repl).2 ⟨_, opair_mem_prod.2 ⟨(hA' h6).1, hQH k (hPQ i t k hi (.inl h6))⟩, rfl⟩))
      · exact mem_union.2 (.inl (mem_union.2 (.inr ((mem_repl).2 ⟨_, opair_mem_prod.2 ⟨(hB' h6).1, hQH k (hPQ i t k hi (.inr h6))⟩, rfl⟩))))
    have h6 : SizeLt (prod (num 5) H) δ := hδ.sizeLt_prod hω (sizeLt_of_mem (hδ.1.trans (num_mem_omega 5) hω)) hHδ
    refine ⟨_, h5, fun z hz => mem_union.2 (.inr hz), ?_⟩
    exact hδ.sizeLt_union hω (hδ.sizeLt_union hω (hδ.sizeLt_union hω (sizeLt_of_mem hω) (h6.repl hδ.1)) (h6.repl hδ.1)) (hPδ.repl hδ.1)

end Flat

end SetModel
