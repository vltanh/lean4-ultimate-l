module

public import UltimateL.Basic.Suslin.CodeParts
public import UltimateL.Basic.Suslin.SuslinCoreDefs
public import UltimateL.Basic.Suslin.NotCoSuslin
public import UltimateL.Basic.Suslin.CriticalCodes
public import UltimateL.Basic.Suslin.SuslinStructure
public import UltimateL.Basic.Suslin.SuslinOfCodes

/-!
# The largest class of Suslin sets

Let `δ` be an uncountable cardinal and `Λ` a class of sets of reals that is closed under projective operations, such that `SmallCodes δ Λ`: a node in a part of size less than `δ` of an infinitary code
codes a set in `Λ`, and unions of at most `δ` such sets are projections of trees on `ω × δ`.

* `LeQ S Q a b`, `LtQ S Q a b`: the two relations of the norm that is given by a set `Q` of nodes, which sends a real to the first node in `Q` that is true at it.
* `SmallCodes.isSus_fltU`, `SmallCodes.fltU_mem`: unions of sets that are given by small sets of literals.
* `SmallCodes.isSus_lgE`: a small family of norms, each given by a small set of nodes, is coded by a set of reals such that this set and its complement are projections of trees on `ω × δ`.
* `SmallCodes.mem_supNm_of_lgE`: each larger class that contains this set has a norm of length `δ`, if the lengths of the norms of the family are unbounded in `δ`.

Let AD and dependent choice for sets of reals hold, and let `δ = supNm (gdM V)` be the length of the largest good class.

* `AD.not_unbounded`: the lengths of the norms of a small family are bounded below `δ`.
* `IsCritNode.exists_col_eq`: in a code with a critical node, each ordinal below `δ` is the order type of a small initial segment of the successors of some node.
* `AD.isReg_supNm_gdM`: `δ` is regular if there is a critical node. `IsCritNode.otp_eq`: the set of the successors of the critical node has the order type `δ`.
* `AD.exists_isSuslinCore`: the reals at which some successor of the critical node is true, with the norm given by the first such successor, are a Suslin core (`IsSuslinCore`).

Let `W` be a model of AD and DC in which some set of reals is not Suslin, with a larger model (`EndEmb.IsLarger`).

* `EndEmb.IsLarger.smallCodes`: the assumptions `SmallCodes` hold in `W` for the largest good class and its length.
* `EndEmb.IsLarger.exists_isSuslinCore`: `W` has a Suslin core.
* `AD.nonempty_suslinTop`: **the Suslin sets of `W` have the structure `SuslinTop`**.

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 11.
* A. S. Kechris, W. H. Woodin and others, *Scales and Suslin cardinals*, Cabal Seminar.
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The first true node in a set of nodes -/

section First

/-- The least node in the set `Q` that is true at `x`. -/
noncomputable def fsQ (S Q x : V) : V := lst fun k => k ∈ Q ∧ Tru S x k

@[defn] protected theorem DT.fsQ {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => fsQ (f c) (g c) (h c) := by unfold SetModel.fsQ; prove_def

/-- Some node in the set `Q` is true at `x`. -/
def TrQ (S Q x : V) : Prop := ∃ k, k ∈ Q ∧ Tru S x k

@[defn] protected theorem DP.trQ {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => TrQ (f c) (g c) (h c) := by unfold SetModel.TrQ; prove_def

/-- Some node in `Q` is true at `a` and no smaller node in `Q` is true at `b`. -/
def LeQ (S Q a b : V) : Prop := ∃ k, k ∈ Q ∧ Tru S a k ∧ ∀ j, j ∈ Q → j ∈ k → ¬ Tru S b j

@[defn] protected theorem DP.leQ {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => LeQ (f c) (g c) (h c) (k c) := by
  unfold SetModel.LeQ; prove_def

/-- Some node `k ∈ Q` is true at `a` and no node `j ∈ Q` with `j ≤ k` is true at `b`. -/
def LtQ (S Q a b : V) : Prop := ∃ k, k ∈ Q ∧ Tru S a k ∧ ∀ j, j ∈ Q → j ∈ k ∨ j = k → ¬ Tru S b j

@[defn] protected theorem DP.ltQ {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => LtQ (f c) (g c) (h c) (k c) := by
  unfold SetModel.LtQ; prove_def

variable {S Q x a b k : V} (hQ : ∀ k, k ∈ Q → IsOrd k)

include hQ

theorem TrQ.spec (h : TrQ S Q x) : fsQ S Q x ∈ Q ∧ Tru S x (fsQ S Q x) ∧ ∀ j, j ∈ Q → j ∈ fsQ S Q x → ¬ Tru S x j := by
  obtain ⟨k, hk, h1⟩ := h
  obtain ⟨-, ⟨h2, h3⟩, h4⟩ := lst_spec (P := fun k => k ∈ Q ∧ Tru S x k) (hQ k hk) ⟨hk, h1⟩
  exact ⟨h2, h3, fun j hj h5 h6 => h4 j h5 ⟨hj, h6⟩⟩

theorem fsQ_eq (hk : k ∈ Q) (h : Tru S x k) (h' : ∀ j, j ∈ Q → j ∈ k → ¬ Tru S x j) : fsQ S Q x = k := by
  obtain ⟨h1, h2, h3⟩ := TrQ.spec hQ ⟨k, hk, h⟩
  rcases (hQ _ h1).trichotomy (hQ k hk) with h4 | h4 | h4
  · exact (h' _ h1 h4 h2).elim
  · exact h4
  · exact (h3 k hk h4 h).elim

theorem leQ_iff : LeQ S Q a b ↔ TrQ S Q a ∧ (TrQ S Q b → fsQ S Q a ⊆ fsQ S Q b) := by
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    refine ⟨⟨k, hk, h1⟩, fun hb => ?_⟩
    obtain ⟨h3, -, h4⟩ := TrQ.spec hQ ⟨k, hk, h1⟩
    obtain ⟨h5, h6, -⟩ := TrQ.spec hQ hb
    refine ((hQ _ h5).mem_or_subset (hQ _ h3)).resolve_left fun h7 => h2 _ h5 ?_ h6
    rcases (hQ _ h3).trichotomy (hQ k hk) with h8 | h8 | h8
    · exact (hQ k hk).trans h7 h8
    · rwa [← h8]
    · exact (h4 k hk h8 h1).elim
  · rintro ⟨ha, h⟩
    obtain ⟨h1, h2, -⟩ := TrQ.spec hQ ha
    refine ⟨_, h1, h2, fun j hj hja h3 => ?_⟩
    have hb : TrQ S Q b := ⟨j, hj, h3⟩
    obtain ⟨h4, -, h5⟩ := TrQ.spec hQ hb
    exact h5 j hj (h hb j hja) h3

theorem ltQ_iff : LtQ S Q a b ↔ TrQ S Q a ∧ (TrQ S Q b → fsQ S Q a ∈ fsQ S Q b) := by
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    refine ⟨⟨k, hk, h1⟩, fun hb => ?_⟩
    have h0 : LeQ S Q a b := ⟨k, hk, h1, fun j hj hjk => h2 j hj (.inl hjk)⟩
    obtain ⟨h3, -, h4⟩ := TrQ.spec hQ ⟨k, hk, h1⟩
    obtain ⟨h5, h6, -⟩ := TrQ.spec hQ hb
    refine (((hQ _ h3).subset_iff (hQ _ h5)).1 (((leQ_iff hQ).1 h0).2 hb)).resolve_right fun h7 => ?_
    rcases (hQ _ h3).trichotomy (hQ k hk) with h8 | h8 | h8
    · exact h2 _ h5 (.inl (h7 ▸ h8)) h6
    · exact h2 _ h5 (.inr (h7 ▸ h8)) h6
    · exact h4 k hk h8 h1
  · rintro ⟨ha, h⟩
    obtain ⟨h1, h2, -⟩ := TrQ.spec hQ ha
    refine ⟨_, h1, h2, fun j hj hja h3 => ?_⟩
    have hb : TrQ S Q b := ⟨j, hj, h3⟩
    obtain ⟨h4, -, h5⟩ := TrQ.spec hQ hb
    rcases hja with hja | rfl
    · exact h5 j hj ((hQ _ h4).trans hja (h hb)) h3
    · exact h5 _ hj (h hb) h3

theorem not_leQ_iff : ¬ LeQ S Q a b ↔ ¬ TrQ S Q a ∨ LtQ S Q b a := by
  rw [leQ_iff hQ, ltQ_iff hQ]
  constructor
  · intro h
    by_cases ha : TrQ S Q a
    · refine .inr ⟨by_contra fun hb => h ⟨ha, fun h1 => (hb h1).elim⟩, fun _ => ?_⟩
      have hb : TrQ S Q b := by_contra fun hb => h ⟨ha, fun h1 => (hb h1).elim⟩
      exact ((hQ _ (TrQ.spec hQ hb).1).mem_or_subset (hQ _ (TrQ.spec hQ ha).1)).resolve_right fun h1 => h ⟨ha, fun _ => h1⟩
    · exact .inl ha
  · rintro (h | ⟨hb, h⟩) ⟨ha, h'⟩
    · exact h ha
    · exact mem_irrefl _ (h' hb _ (h ha))

end First

/-! ### Unions of flat sets -/

/-- The assumptions on codes in a model with the ordinal `δ` and the class `Λ` of sets of reals: a node that is in a part of size less than `δ` codes a set in `Λ`, and a union of at most `δ` sets that
are coded by such nodes is the projection of a tree on `ω × δ`. -/
structure SmallCodes (δ Λ : V) : Prop where
  card : IsCard δ
  unc : omega ∈ δ
  sd : IsSdPtCl Λ
  mem : ∀ S l i, IsCode S l → i ∈ l → Sml δ S l (upair i i) → cdA S i ∈ Λ
  sus : ∀ S l I ν, IsCode S l → I ≼ᶜ δ → (∀ i, i ∈ I → app ν i ∈ l ∧ Sml δ S l (upair (app ν i) (app ν i))) → IsSus δ (bigU I fun i => cdA S (app ν i))

section FlatSets

variable {δ Λ S l I : V} {P N : V → V → V → Prop}

theorem exists_isWellOn {α : V} (hα : IsOrd α) (hI : I ≼ᶜ α) : ∃ R, IsWellOn R I := by
  obtain ⟨f, hf⟩ := hI
  refine ⟨sep (prod I I) fun z => app f (pfst z) ∈ app f (psnd z), (isWellOn_memR hα).of_inj (F := app f) (fun x hx => hf.1.app_mem hx) hf.2 fun x y hx hy => ?_⟩
  rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair, opair_mem_memR]
  exact ⟨fun h => ⟨hf.1.app_mem hx, hf.1.app_mem hy, h.2⟩, fun h => ⟨⟨hx, hy⟩, h.2.2⟩⟩

/-- The set of the reals `w` such that for some `i ∈ I` the literals given by `P i` and `N i` are true at the components of `w`. -/
noncomputable def fltU (S l I : V) (P N : V → V → V → Prop) : V := sep (Rl V) fun w => ∃ i, i ∈ I ∧ (∀ t k, t ∈ (num 5 : V) → k ∈ l → P i t k → Tru S (cmR t w) k) ∧
  ∀ t k, t ∈ (num 5 : V) → k ∈ l → N i t k → ¬ Tru S (cmR t w) k

variable (hP : DP fun c : Fin 3 → V => P (c 0) (c 1) (c 2)) (hN : DP fun c : Fin 3 → V => N (c 0) (c 1) (c 2))

include hP hN

theorem mem_fltU {w : V} : w ∈ fltU S l I P N ↔ w ∈ Rl V ∧ ∃ i, i ∈ I ∧ (∀ t k, t ∈ (num 5 : V) → k ∈ l → P i t k → Tru S (cmR t w) k) ∧
    ∀ t k, t ∈ (num 5 : V) → k ∈ l → N i t k → ¬ Tru S (cmR t w) k := by
  have hP' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => P (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hP hf hg hh
  have hN' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => N (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hN hf hg hh
  rw [fltU, mem_sep]

/-- The nodes for the elements of `I` in one code. -/
theorem exists_fltU (hS : IsCode S l) {R : V} (hR : IsWellOn R I) :
    ∃ S' l' ν : V, IsCode S' l' ∧ (∀ i, i ∈ I → app ν i ∈ l') ∧ bigU I (fun i => cdA S' (app ν i)) = fltU S l I P N ∧
      ∀ δ Q J, IsCard δ → omega ∈ δ → Sml δ S l Q → J ⊆ I → (∀ i t k, i ∈ J → t ∈ (num 5 : V) → k ∈ l → P i t k ∨ N i t k → k ∈ Q) → SizeLt J δ → Sml δ S' l' (repl J (app ν)) := by
  let A : (V → V → V → Prop) → V := fun P => sep (prod I (prod (num 5) l)) fun z => P (pfst z) (pfst (psnd z)) (psnd (psnd z))
  have hd : ∀ {P : V → V → V → Prop}, (DP fun c : Fin 3 → V => P (c 0) (c 1) (c 2)) → DP fun c : Fin 1 → V => P (pfst (c 0)) (pfst (psnd (c 0))) (psnd (psnd (c 0))) :=
    fun hP => DP.comp₃ hP (by prove_def) (by prove_def) (by prove_def)
  have hA : ∀ {P : V → V → V → Prop}, (DP fun c : Fin 3 → V => P (c 0) (c 1) (c 2)) → ∀ i t k, opair i (opair t k) ∈ A P ↔ (i ∈ I ∧ t ∈ (num 5 : V) ∧ k ∈ l) ∧ P i t k := fun {P} hP i t k => by
    refine (mem_sep (hd hP)).trans ?_
    rw [opair_mem_prod, opair_mem_prod, psnd_opair, pfst_opair, pfst_opair, psnd_opair]
  have hA' : ∀ {P : V → V → V → Prop}, (DP fun c : Fin 3 → V => P (c 0) (c 1) (c 2)) → A P ⊆ prod I (prod (num 5) l) := fun {P} hP z hz => ((mem_sep (hd hP)).1 hz).1
  obtain ⟨S', l', ν, hS', h1, h2⟩ := hS.exists_flat hR (hA' hP) (hA' hN)
  refine ⟨S', l', ν, hS', fun i hi => (h1 i hi).1, SetModel.ext fun w => ?_, fun δ Q J hδ hω hQ hJ h3 h4 => h2 δ Q J hδ hω hQ hJ (fun i t k hi h5 => ?_) h4⟩
  · rw [mem_bigU, mem_fltU hP hN]
    constructor
    · rintro ⟨i, hi, h3⟩
      obtain ⟨hw, h3⟩ := mem_cdA.1 h3
      obtain ⟨h4, h5⟩ := ((h1 i hi).2 w hw).1 h3
      exact ⟨hw, i, hi, fun t k ht hk h => h4 t k ((hA hP i t k).2 ⟨⟨hi, ht, hk⟩, h⟩), fun t k ht hk h => h5 t k ((hA hN i t k).2 ⟨⟨hi, ht, hk⟩, h⟩)⟩
    · rintro ⟨hw, i, hi, h4, h5⟩
      refine ⟨i, hi, mem_cdA.2 ⟨hw, ((h1 i hi).2 w hw).2 ⟨fun t k h => ?_, fun t k h => ?_⟩⟩⟩
      · obtain ⟨⟨-, ht, hk⟩, h⟩ := (hA hP i t k).1 h; exact h4 t k ht hk h
      · obtain ⟨⟨-, ht, hk⟩, h⟩ := (hA hN i t k).1 h; exact h5 t k ht hk h
  · rcases h5 with h5 | h5
    · obtain ⟨⟨-, ht, hk⟩, h⟩ := (hA hP i t k).1 h5; exact h3 i t k hi ht hk (.inl h)
    · obtain ⟨⟨-, ht, hk⟩, h⟩ := (hA hN i t k).1 h5; exact h3 i t k hi ht hk (.inr h)

omit hP hN in
theorem sizeLt_singleton (hδ : IsOrd δ) (hω : omega ∈ δ) (x : V) : SizeLt (upair x x) δ := by
  refine ⟨succ ∅, hδ.trans (succ_mem_omega empty_mem_omega) hω, leC_of (F := fun _ => ∅) (fun _ _ => mem_succ.2 (.inr rfl)) fun a b ha hb _ => ?_⟩
  rw [mem_upair, or_self] at ha hb; rw [ha, hb]

/-- **A union of at most `δ` flat sets is the projection of a tree on `ω × δ`** if the nodes in the literals of each of these sets are in a part of size less than `δ`. -/
theorem SmallCodes.isSus_fltU (h : SmallCodes δ Λ) (hS : IsCode S l) (hI : I ≼ᶜ δ)
    (hQ : ∀ i, i ∈ I → ∃ Q, Sml δ S l Q ∧ ∀ t k, t ∈ (num 5 : V) → k ∈ l → P i t k ∨ N i t k → k ∈ Q) : IsSus δ (fltU S l I P N) := by
  obtain ⟨R, hR⟩ := exists_isWellOn h.card.1 hI
  obtain ⟨S', l', ν, hS', h1, h2, h3⟩ := exists_fltU hP hN hS hR
  rw [← h2]
  refine h.sus S' l' I ν hS' hI fun i hi => ⟨h1 i hi, ?_⟩
  obtain ⟨Q, hQ1, hQ2⟩ := hQ i hi
  refine (h3 δ Q (upair i i) h.card h.unc hQ1 (fun z hz => ?_) (fun j t k hj ht hk h4 => ?_) (sizeLt_singleton h.card.1 h.unc i)).mono fun z hz => ?_
  · rw [mem_upair, or_self] at hz; exact hz ▸ hi
  · rw [mem_upair, or_self] at hj; subst hj; exact hQ2 t k ht hk h4
  · rw [mem_upair, or_self] at hz; exact (mem_repl).2 ⟨i, mem_upair.2 (.inl rfl), hz⟩

/-- **A union of fewer than `δ` flat sets is in `Λ`** if the nodes in the literals of all these sets are in one part of size less than `δ`. -/
theorem SmallCodes.fltU_mem (h : SmallCodes δ Λ) (hS : IsCode S l) (hI : SizeLt I δ) {Q : V} (hQ : Sml δ S l Q)
    (hQ' : ∀ i t k, i ∈ I → t ∈ (num 5 : V) → k ∈ l → P i t k ∨ N i t k → k ∈ Q) : fltU S l I P N ∈ Λ := by
  obtain ⟨α, hα, hIα⟩ := hI
  obtain ⟨R, hR⟩ := exists_isWellOn (h.card.1.mem hα) hIα
  obtain ⟨S', l', ν, hS', h1, h2, h3⟩ := exists_fltU hP hN hS hR
  obtain ⟨H, hH, h4, h5⟩ := h3 δ Q I h.card h.unc hQ (Subset.refl I) hQ' ⟨α, hα, hIα⟩
  obtain ⟨S₂, l₂, ν₂, hS₂, hl₂, -, h7, h8⟩ := hS'.exists_layer (isWellOn_memR (isOrd_of_mem_omega (num_mem_omega 1))) (prod (num 1) (repl I (app ν)))
  have h0 : ∅ ∈ (num 1 : V) := num_mem_num (i := 0) (by decide)
  obtain ⟨h9, -, h10⟩ := h7 ∅ h0
  have h11 := h.mem S₂ l₂ (app ν₂ ∅) hS₂ h9 ⟨_, h8 H (num 1) hH (Subset.refl _) fun p j _ _ hj => h4 j (opair_mem_prod.1 hj).2, fun z hz => by
    rw [mem_upair, or_self] at hz; exact mem_union.2 (.inr ((mem_repl).2 ⟨∅, h0, hz⟩)), h.card.sizeLt_union h.unc h5 ((sizeLt_of_mem (h.card.1.trans (num_mem_omega 1) h.unc)).repl h.card.1)⟩
  have h12 := h.sd.compl _ h11
  rwa [show Rl V \ cdA S₂ (app ν₂ ∅) = fltU S l I P N from ?_] at h12
  rw [← h2]
  refine SetModel.ext fun w => ?_
  rw [mem_sdiff, mem_cdA, mem_bigU, h10]
  constructor
  · rintro ⟨hw, h13⟩
    by_contra h14
    refine h13 ⟨hw, fun j _ hj hw' => h14 ?_⟩
    obtain ⟨i, hi, rfl⟩ := (mem_repl).1 (opair_mem_prod.1 hj).2
    exact ⟨i, hi, mem_cdA.2 ⟨hw, hw'⟩⟩
  · rintro ⟨i, hi, h13⟩
    obtain ⟨hw, h13⟩ := mem_cdA.1 h13
    exact ⟨hw, fun h14 => h14.2 _ (h1 i hi) (opair_mem_prod.2 ⟨h0, (mem_repl).2 ⟨i, hi, rfl⟩⟩) h13⟩

end FlatSets

/-! ### Families of norms of unbounded length -/

section Literals

variable {l a : V} {A B R : V → V → Prop} {q r : V → Prop}

theorem lit_or : (∀ t k, t ∈ (num 5 : V) → k ∈ l → A t k ∨ B t k → R t k) ↔ (∀ t k, t ∈ (num 5 : V) → k ∈ l → A t k → R t k) ∧ ∀ t k, t ∈ (num 5 : V) → k ∈ l → B t k → R t k :=
  ⟨fun h => ⟨fun t k ht hk h1 => h t k ht hk (.inl h1), fun t k ht hk h1 => h t k ht hk (.inr h1)⟩, fun ⟨h, h'⟩ t k ht hk h1 => h1.elim (h t k ht hk) (h' t k ht hk)⟩

theorem lit_num {m : ℕ} (hm : m < 5) : (∀ t k, t ∈ (num 5 : V) → k ∈ l → t = num m ∧ q k → R t k) ↔ ∀ k, k ∈ l → q k → R (num m) k :=
  ⟨fun h k hk h1 => h _ k (num_mem_num hm) hk ⟨rfl, h1⟩, fun h _ k _ hk ⟨h1, h2⟩ => h1 ▸ h k hk h2⟩

omit [IsZF V] in
theorem lit_eq (ha : a ∈ l) : (∀ k, k ∈ l → k = a → r k) ↔ r a := ⟨fun h => h a ha rfl, fun h _ _ h1 => h1 ▸ h⟩

end Literals

/-- The set of the reals `jn z (jn a b)` such that, for the first node `ζ ∈ M` that is true at `z`, some node in `app 𝒬 ζ` is true at `a` and no smaller node in `app 𝒬 ζ` is true at `b`. -/
noncomputable def lgE (S M 𝒬 : V) : V := sep (Rl V) fun w => ∃ ζ, ζ ∈ M ∧ (Tru S (evn w) ζ ∧ ∀ j, j ∈ M → j ∈ ζ → ¬ Tru S (evn w) j) ∧ LeQ S (app 𝒬 ζ) (evn (odd w)) (odd (odd w))

section Long

variable {δ Λ Γ S l M 𝒬 Q w z a b i : V}

theorem mem_lgE : w ∈ lgE S M 𝒬 ↔ w ∈ Rl V ∧ ∃ ζ, ζ ∈ M ∧ (Tru S (evn w) ζ ∧ ∀ j, j ∈ M → j ∈ ζ → ¬ Tru S (evn w) j) ∧ LeQ S (app 𝒬 ζ) (evn (odd w)) (odd (odd w)) := mem_sep

theorem Sml.subset (h : Sml δ S l Q) : Q ⊆ l := let ⟨_, hH, h1, _⟩ := h; Subset.trans h1 hH.1

/-- The relation of the norm that is given by a small set of nodes is in `Λ`. -/
theorem SmallCodes.leQ_mem (h : SmallCodes δ Λ) (hS : IsCode S l) (hQ : Sml δ S l Q) : sep (Rl V) (fun w => LeQ S Q (evn w) (odd w)) ∈ Λ := by
  have h1 := h.fltU_mem (I := Q) (P := fun i t k => t = num 0 ∧ k = i) (N := fun i t k => t = num 3 ∧ k ∈ Q ∧ k ∈ i) (by prove_def) (by prove_def) hS hQ.sizeLt hQ
    fun i t k hi _ _ h1 => h1.elim (fun h1 => h1.2 ▸ hi) fun h1 => h1.2.1
  rwa [show fltU S l Q (fun i t k => t = num 0 ∧ k = i) (fun i t k => t = num 3 ∧ k ∈ Q ∧ k ∈ i) = sep (Rl V) fun w => LeQ S Q (evn w) (odd w) from SetModel.ext fun w => ?_] at h1
  rw [mem_fltU (by prove_def) (by prove_def), mem_sep]
  refine and_congr_right fun hw => exists_congr fun i => and_congr_right fun hi => ?_
  rw [lit_num (by decide), lit_num (by decide), lit_eq (hQ.subset i hi), cmR_zero, cmR_three]
  exact and_congr_right fun _ => ⟨fun h2 j hj hji => h2 j (hQ.subset j hj) ⟨hj, hji⟩, fun h2 j _ hj => h2 j hj.1 hj.2⟩

/-- The pairs `⟨ζ, k⟩` with `ζ ∈ M` and `k ∈ app 𝒬 ζ`. -/
noncomputable def lgI (l M 𝒬 : V) : V := sep (prod l l) fun p => pfst p ∈ M ∧ psnd p ∈ app 𝒬 (pfst p)

theorem opair_mem_lgI {ζ k : V} (hM : M ⊆ l) (hQ : ∀ ζ, ζ ∈ M → app 𝒬 ζ ⊆ l) : opair ζ k ∈ lgI l M 𝒬 ↔ ζ ∈ M ∧ k ∈ app 𝒬 ζ := by
  rw [lgI, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact and_iff_right_of_imp fun h => ⟨hM _ h.1, hQ _ h.1 _ h.2⟩

theorem exists_mem_lgI {P : V → V → Prop} (hM : M ⊆ l) (hQ : ∀ ζ, ζ ∈ M → app 𝒬 ζ ⊆ l) : (∃ i, i ∈ lgI l M 𝒬 ∧ P (pfst i) (psnd i)) ↔ ∃ ζ, ζ ∈ M ∧ ∃ k, k ∈ app 𝒬 ζ ∧ P ζ k := by
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨ζ, k, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hi).1
    rw [pfst_opair, psnd_opair] at h
    obtain ⟨h1, h2⟩ := (opair_mem_lgI hM hQ).1 hi
    exact ⟨ζ, h1, k, h2, h⟩
  · rintro ⟨ζ, h1, k, h2, h⟩
    exact ⟨_, (opair_mem_lgI hM hQ).2 ⟨h1, h2⟩, by rwa [pfst_opair, psnd_opair]⟩

/-- **The set `lgE S M 𝒬` and its complement are projections of trees on `ω × δ`.** Both are unions of at most `δ` flat sets. -/
theorem SmallCodes.isSus_lgE (h : SmallCodes δ Λ) (hS : IsCode S l) (hl : l ≼ᶜ δ) (hM : Sml δ S l M) (hQ : ∀ ζ, ζ ∈ M → Sml δ S l (app 𝒬 ζ)) :
    IsSus δ (lgE S M 𝒬) ∧ IsSus δ (Rl V \ lgE S M 𝒬) := by
  have hωδ : (omega : V) ⊆ δ := h.card.1.1 _ h.unc
  have hMl := hM.subset
  have hQl : ∀ ζ, ζ ∈ M → app 𝒬 ζ ⊆ l := fun ζ hζ => (hQ ζ hζ).subset
  have hMo : ∀ k, k ∈ M → IsOrd k := fun k hk => hS.isOrd.mem (hMl k hk)
  have hQo : ∀ ζ, ζ ∈ M → ∀ k, k ∈ app 𝒬 ζ → IsOrd k := fun ζ hζ k hk => hS.isOrd.mem (hQl ζ hζ k hk)
  have hI : lgI l M 𝒬 ≼ᶜ δ := (leC_of_subset fun z hz => ((mem_sep).1 hz).1).trans ((prod_leC hl hl).trans (square_leC_ord h.card.1 hωδ))
  have hI' : ∀ i, i ∈ lgI l M 𝒬 → pfst i ∈ M ∧ psnd i ∈ app 𝒬 (pfst i) := fun i hi => ((mem_sep).1 hi).2
  have hU : ∀ ζ, ζ ∈ M → Sml δ S l (M ∪ app 𝒬 ζ) := fun ζ hζ => hM.union h.card h.unc (hQ ζ hζ)
  constructor
  · have h1 := h.isSus_fltU (I := lgI l M 𝒬) (P := fun i t k => (t = num 0 ∧ k = pfst i) ∨ (t = num 1 ∧ k = psnd i))
      (N := fun i t k => (t = num 0 ∧ k ∈ M ∧ k ∈ pfst i) ∨ (t = num 2 ∧ k ∈ app 𝒬 (pfst i) ∧ k ∈ psnd i)) (by prove_def) (by prove_def) hS hI fun i hi => by
        obtain ⟨h2, h3⟩ := hI' i hi
        refine ⟨_, hU _ h2, fun t k _ _ h4 => mem_union.2 ?_⟩
        rcases h4 with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, h4, -⟩ | ⟨-, h4, -⟩
        · exact .inl h2
        · exact .inr h3
        · exact .inl h4
        · exact .inr h4
    convert h1 using 1
    refine SetModel.ext fun w => ?_
    rw [mem_lgE, mem_fltU (by prove_def) (by prove_def)]
    refine and_congr_right fun hw => ?_
    refine Iff.trans ?_ ((exists_mem_lgI (P := fun ζ k => (Tru S (evn w) ζ ∧ ∀ j, j ∈ M → j ∈ ζ → ¬ Tru S (evn w) j) ∧ Tru S (evn (odd w)) k ∧ ∀ j, j ∈ app 𝒬 ζ → j ∈ k → ¬ Tru S (odd (odd w)) j)
      hMl hQl).symm.trans (exists_congr fun i => and_congr_right fun hi => ?_))
    · constructor
      · rintro ⟨ζ, hζ, h2, k, hk, h3⟩; exact ⟨ζ, hζ, k, hk, h2, h3⟩
      · rintro ⟨ζ, hζ, k, hk, h2, h3⟩; exact ⟨ζ, hζ, h2, k, hk, h3⟩
    · obtain ⟨h2, h3⟩ := hI' i hi
      rw [lit_or, lit_or, lit_num (by decide), lit_num (by decide), lit_num (by decide), lit_num (by decide), lit_eq (hMl _ h2), lit_eq (hQl _ h2 _ h3), cmR_zero, cmR_one, cmR_two]
      constructor
      · rintro ⟨⟨h4, h5⟩, h6, h7⟩; exact ⟨⟨h4, h6⟩, fun k _ hk => h5 k hk.1 hk.2, fun k _ hk => h7 k hk.1 hk.2⟩
      · rintro ⟨⟨h4, h6⟩, h5, h7⟩; exact ⟨⟨h4, fun j hj hj' => h5 j (hMl j hj) ⟨hj, hj'⟩⟩, h6, fun j hj hj' => h7 j (hQl _ h2 j hj) ⟨hj, hj'⟩⟩
  · have h1 := h.isSus_fltU (I := upair ∅ ∅) (P := fun _ _ _ => False) (N := fun _ t k => t = num 0 ∧ k ∈ M) (by prove_def) (by prove_def) hS
      (leC_of (F := fun _ => ∅) (fun _ _ => h.card.1.trans empty_mem_omega h.unc) fun a b ha hb _ => by rw [mem_upair, or_self] at ha hb; rw [ha, hb]) fun i _ =>
        ⟨M, hM, fun t k _ _ h4 => (h4.resolve_left id).2⟩
    have h2 := h.isSus_fltU (I := lgI l M 𝒬) (P := fun i t k => (t = num 0 ∧ k = pfst i) ∨ (t = num 2 ∧ k = psnd i))
      (N := fun i t k => (t = num 0 ∧ k ∈ M ∧ k ∈ pfst i) ∨ (t = num 1 ∧ k ∈ app 𝒬 (pfst i) ∧ (k ∈ psnd i ∨ k = psnd i))) (by prove_def) (by prove_def) hS hI fun i hi => by
        obtain ⟨h2, h3⟩ := hI' i hi
        refine ⟨_, hU _ h2, fun t k _ _ h4 => mem_union.2 ?_⟩
        rcases h4 with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, h4, -⟩ | ⟨-, h4, -⟩
        · exact .inl h2
        · exact .inr h3
        · exact .inl h4
        · exact .inr h4
    have h3 := h.isSus_fltU (I := M) (P := fun i t k => t = num 0 ∧ k = i) (N := fun i t k => (t = num 0 ∧ k ∈ M ∧ k ∈ i) ∨ (t = num 1 ∧ k ∈ app 𝒬 i)) (by prove_def) (by prove_def) hS
      ((leC_of_subset hMl).trans hl) fun i hi => by
        refine ⟨_, hU _ hi, fun t k _ _ h4 => mem_union.2 ?_⟩
        rcases h4 with ⟨-, rfl⟩ | ⟨-, h4, -⟩ | ⟨-, h4⟩
        · exact .inl hi
        · exact .inl h4
        · exact .inr h4
    convert (h1.union h.card.1 hωδ h2).union h.card.1 hωδ h3 using 1
    refine SetModel.ext fun w => ?_
    rw [mem_sdiff, mem_lgE, mem_union, mem_union, mem_fltU (by prove_def) (by prove_def), mem_fltU (by prove_def) (by prove_def), mem_fltU (by prove_def) (by prove_def), ← and_or_left, ← and_or_left]
    refine and_congr_right fun hw => ?_
    rw [and_iff_right hw]
    have e1 : (∃ i, i ∈ upair (∅ : V) ∅ ∧ (∀ t k, t ∈ (num 5 : V) → k ∈ l → False → Tru S (cmR t w) k) ∧ ∀ t k, t ∈ (num 5 : V) → k ∈ l → t = num 0 ∧ k ∈ M → ¬ Tru S (cmR t w) k) ↔
        ¬ TrQ S M (evn w) := by
      rw [lit_num (by decide), cmR_zero]
      constructor
      · rintro ⟨-, -, -, h4⟩ ⟨k, hk, h5⟩; exact h4 k (hMl k hk) hk h5
      · intro h4; exact ⟨∅, mem_upair.2 (.inl rfl), fun _ _ _ _ h => h.elim, fun k _ hk h5 => h4 ⟨k, hk, h5⟩⟩
    have e2 : (∃ i, i ∈ lgI l M 𝒬 ∧ (∀ t k, t ∈ (num 5 : V) → k ∈ l → (t = num 0 ∧ k = pfst i) ∨ (t = num 2 ∧ k = psnd i) → Tru S (cmR t w) k) ∧
        ∀ t k, t ∈ (num 5 : V) → k ∈ l → (t = num 0 ∧ k ∈ M ∧ k ∈ pfst i) ∨ (t = num 1 ∧ k ∈ app 𝒬 (pfst i) ∧ (k ∈ psnd i ∨ k = psnd i)) → ¬ Tru S (cmR t w) k) ↔
        ∃ ζ, ζ ∈ M ∧ (Tru S (evn w) ζ ∧ ∀ j, j ∈ M → j ∈ ζ → ¬ Tru S (evn w) j) ∧ LtQ S (app 𝒬 ζ) (odd (odd w)) (evn (odd w)) := by
      refine Iff.trans (exists_congr fun i => and_congr_right fun hi => ?_) ((exists_mem_lgI (P := fun ζ k => (Tru S (evn w) ζ ∧ ∀ j, j ∈ M → j ∈ ζ → ¬ Tru S (evn w) j) ∧
        Tru S (odd (odd w)) k ∧ ∀ j, j ∈ app 𝒬 ζ → j ∈ k ∨ j = k → ¬ Tru S (evn (odd w)) j) hMl hQl).trans ?_)
      · obtain ⟨h2, h3⟩ := hI' i hi
        rw [lit_or, lit_or, lit_num (by decide), lit_num (by decide), lit_num (by decide), lit_num (by decide), lit_eq (hMl _ h2), lit_eq (hQl _ h2 _ h3), cmR_zero, cmR_one, cmR_two]
        constructor
        · rintro ⟨⟨h4, h6⟩, h5, h7⟩; exact ⟨⟨h4, fun j hj hj' => h5 j (hMl j hj) ⟨hj, hj'⟩⟩, h6, fun j hj hj' => h7 j (hQl _ h2 j hj) ⟨hj, hj'⟩⟩
        · rintro ⟨⟨h4, h5⟩, h6, h7⟩; exact ⟨⟨h4, h6⟩, fun k _ hk => h5 k hk.1 hk.2, fun k _ hk => h7 k hk.1 hk.2⟩
      · constructor
        · rintro ⟨ζ, hζ, k, hk, h2, h3⟩; exact ⟨ζ, hζ, h2, k, hk, h3⟩
        · rintro ⟨ζ, hζ, h2, k, hk, h3⟩; exact ⟨ζ, hζ, k, hk, h2, h3⟩
    have e3 : (∃ i, i ∈ M ∧ (∀ t k, t ∈ (num 5 : V) → k ∈ l → t = num 0 ∧ k = i → Tru S (cmR t w) k) ∧
        ∀ t k, t ∈ (num 5 : V) → k ∈ l → (t = num 0 ∧ k ∈ M ∧ k ∈ i) ∨ (t = num 1 ∧ k ∈ app 𝒬 i) → ¬ Tru S (cmR t w) k) ↔
        ∃ ζ, ζ ∈ M ∧ (Tru S (evn w) ζ ∧ ∀ j, j ∈ M → j ∈ ζ → ¬ Tru S (evn w) j) ∧ ¬ TrQ S (app 𝒬 ζ) (evn (odd w)) := by
      refine exists_congr fun i => and_congr_right fun hi => ?_
      rw [lit_or, lit_num (by decide), lit_num (by decide), lit_num (by decide), lit_eq (hMl _ hi), cmR_zero, cmR_one]
      constructor
      · rintro ⟨h4, h5, h6⟩; exact ⟨⟨h4, fun j hj hj' => h5 j (hMl j hj) ⟨hj, hj'⟩⟩, fun ⟨k, hk, h7⟩ => h6 k (hQl _ hi k hk) hk h7⟩
      · rintro ⟨⟨h4, h5⟩, h6⟩; exact ⟨h4, fun k _ hk => h5 k hk.1 hk.2, fun k _ hk h7 => h6 ⟨k, hk, h7⟩⟩
    rw [e1, e2, e3]
    by_cases hz : TrQ S M (evn w)
    · obtain ⟨h4, h5, h6⟩ := TrQ.spec hMo hz
      have h7 : ∀ {P : V → Prop}, (∃ ζ, ζ ∈ M ∧ (Tru S (evn w) ζ ∧ ∀ j, j ∈ M → j ∈ ζ → ¬ Tru S (evn w) j) ∧ P ζ) ↔ P (fsQ S M (evn w)) := fun {P} =>
        ⟨fun ⟨ζ, hζ, h8, h9⟩ => fsQ_eq hMo hζ h8.1 h8.2 ▸ h9, fun h8 => ⟨_, h4, ⟨h5, h6⟩, h8⟩⟩
      rw [h7, h7, h7, not_leQ_iff (hQo _ h4)]
      tauto
    · have h7 : ∀ {P : V → Prop}, ¬ ∃ ζ, ζ ∈ M ∧ (Tru S (evn w) ζ ∧ ∀ j, j ∈ M → j ∈ ζ → ¬ Tru S (evn w) j) ∧ P ζ := fun {P} ⟨ζ, hζ, h8, _⟩ => hz ⟨ζ, hζ, h8.1⟩
      exact iff_of_true h7 (.inl (.inl hz))

end Long

/-! ### The length of the norm of a family -/

section LongNorm

variable {δ Λ Γ S l M 𝒬 Q w z a b v : V}

/-- The pair of the first node `ζ ∈ M` that is true at the even part of `v` and the first node in `app 𝒬 ζ` that is true at the odd part of `v`. -/
noncomputable def lgF (S M 𝒬 v : V) : V := opair (fsQ S M (evn v)) (fsQ S (app 𝒬 (fsQ S M (evn v))) (odd v))

@[defn] protected theorem DT.lgF {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DT fun c => lgF (f c) (g c) (h c) (k c) := by
  unfold SetModel.lgF; prove_def

/-- The set of the reals at which the two nodes of `lgF` exist. -/
noncomputable def lgY (S M 𝒬 : V) : V := sep (Rl V) fun v => TrQ S M (evn v) ∧ TrQ S (app 𝒬 (fsQ S M (evn v))) (odd v)

theorem mem_lgY : v ∈ lgY S M 𝒬 ↔ v ∈ Rl V ∧ TrQ S M (evn v) ∧ TrQ S (app 𝒬 (fsQ S M (evn v))) (odd v) := mem_sep

theorem jn_mem_lgE (hM : ∀ k, k ∈ M → IsOrd k) (hz : z ∈ Rl V) (ha : a ∈ Rl V) (hb : b ∈ Rl V) :
    jn z (jn a b) ∈ lgE S M 𝒬 ↔ TrQ S M z ∧ LeQ S (app 𝒬 (fsQ S M z)) a b := by
  rw [mem_lgE, and_iff_right (jn_mem hz (jn_mem ha hb)), evn_jn hz (jn_mem ha hb), odd_jn hz (jn_mem ha hb), evn_jn ha hb, odd_jn ha hb]
  constructor
  · rintro ⟨ζ, hζ, h1, h2⟩
    rw [fsQ_eq hM hζ h1.1 h1.2]; exact ⟨⟨ζ, hζ, h1.1⟩, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := TrQ.spec hM h1
    exact ⟨_, h3, h4, h2⟩

theorem leQ_self (hQ : ∀ k, k ∈ Q → IsOrd k) : LeQ S Q a a ↔ TrQ S Q a := by rw [leQ_iff hQ]; exact and_iff_left fun _ => Subset.refl _

/-- **A class that contains the set of a small irredundant family of norms has a norm at least as long as the supremum of the lengths of the norms of the family.** -/
theorem SmallCodes.mem_supNm_of_lgE (h : SmallCodes δ Λ) (hS : IsCode S l) (hM : Sml δ S l M) (hMi : Ird S M) (hQ : ∀ ζ, ζ ∈ M → Sml δ S l (app 𝒬 ζ)) (hQi : ∀ ζ, ζ ∈ M → Ird S (app 𝒬 ζ))
    (hU : ∀ β, β ∈ δ → ∃ ζ, ζ ∈ M ∧ β ∈ col (app 𝒬 ζ) (app 𝒬 ζ)) (hΓ : IsSdPtCl Γ) (hΛ : Λ ⊆ Γ) (hE : lgE S M 𝒬 ∈ Γ) : δ ∈ supNm Γ := by
  have hMl := hM.subset
  have hQl : ∀ ζ, ζ ∈ M → app 𝒬 ζ ⊆ l := fun ζ hζ => (hQ ζ hζ).subset
  have hMo : ∀ k, k ∈ M → IsOrd k := fun k hk => hS.isOrd.mem (hMl k hk)
  have hQo : ∀ ζ, ζ ∈ M → ∀ k, k ∈ app 𝒬 ζ → IsOrd k := fun ζ hζ k hk => hS.isOrd.mem (hQl ζ hζ k hk)
  let I := lgI l M 𝒬
  let W := lexR (memR l) l (memR l) l
  have hW : IsWellOn W I := (isWellOn_lexR (isWellOn_memR hS.isOrd) (isWellOn_memR hS.isOrd)).mono fun z hz => ((mem_sep).1 hz).1
  have hI : ∀ {ζ k}, opair ζ k ∈ I ↔ ζ ∈ M ∧ k ∈ app 𝒬 ζ := opair_mem_lgI hMl hQl
  have hWi : ∀ {ζ k ζ' k'}, opair ζ k ∈ I → opair ζ' k' ∈ I → (opair (opair ζ k) (opair ζ' k') ∈ W ↔ ζ ∈ ζ' ∨ (ζ = ζ' ∧ k ∈ k')) := fun {ζ k ζ' k'} h1 h2 => by
    have h1' := hI.1 h1
    have h2' := hI.1 h2
    have e1 := hMl _ h1'.1
    have e2 := hMl _ h2'.1
    have e3 := hQl _ h1'.1 _ h1'.2
    have e4 := hQl _ h2'.1 _ h2'.2
    rw [opair_mem_lexR, opair_mem_memR, opair_mem_memR]; tauto
  let Y := lgY S M 𝒬
  let g := lam Y fun v => app (wrk W I) (lgF S M 𝒬 v)
  let α := ran (wrk W I)
  have hF : ∀ v, v ∈ Y → lgF S M 𝒬 v ∈ I := fun v hv => by
    obtain ⟨-, h1, h2⟩ := mem_lgY.1 hv
    have h3 := (TrQ.spec hMo h1).1
    exact hI.2 ⟨h3, (TrQ.spec (hQo _ h3) h2).1⟩
  have hg0 : ∀ {v}, v ∈ Y → app g v = app (wrk W I) (lgF S M 𝒬 v) := fun hv => app_lam hv
  have hg : IsNm Y g α := by
    refine ⟨hW.isOrd_ran_wrk, (isFn_lam _).isFunc fun v hv => by rw [hg0 hv]; exact hW.mem_ran_wrk.2 ⟨_, hF v hv, rfl⟩, fun β hβ => ?_⟩
    obtain ⟨p, hp, rfl⟩ := hW.mem_ran_wrk.1 hβ
    obtain ⟨ζ, k, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hp).1
    obtain ⟨h1, h2⟩ := hI.1 hp
    obtain ⟨z, hz, h3, h4⟩ := hMi ζ h1
    obtain ⟨a, ha, h5, h6⟩ := hQi ζ h1 k h2
    have e1 : fsQ S M z = ζ := fsQ_eq hMo h1 h3 h4
    have e2 : fsQ S (app 𝒬 ζ) a = k := fsQ_eq (hQo ζ h1) h2 h5 h6
    have h7 : jn z a ∈ Y := mem_lgY.2 ⟨jn_mem hz ha, by rw [evn_jn hz ha, odd_jn hz ha, e1]; exact ⟨⟨ζ, h1, h3⟩, k, h2, h5⟩⟩
    exact ⟨_, h7, by rw [hg0 h7, lgF, evn_jn hz ha, odd_jn hz ha, e1, e2]⟩
  have h1 : ∀ ζ, ζ ∈ M → ∀ k, k ∈ app 𝒬 ζ → col (app 𝒬 ζ) k ⊆ app (wrk W I) (opair ζ k) := fun ζ hζ k hk => by
    refine mem_induction (P := fun k => k ∈ app 𝒬 ζ → col (app 𝒬 ζ) k ⊆ app (wrk W I) (opair ζ k)) (by prove_def) (fun k ih hk y hy => ?_) k hk
    obtain ⟨j, hj, hjQ, rfl⟩ := mem_col.1 hy
    have h2 := (hW.wrk_mem_iff (hI.2 ⟨hζ, hjQ⟩) (hI.2 ⟨hζ, hk⟩)).2 ((hWi (hI.2 ⟨hζ, hjQ⟩) (hI.2 ⟨hζ, hk⟩)).2 (.inr ⟨rfl, hj⟩))
    exact ((IsOrd.col (hQo ζ hζ j hjQ)).1.subset_iff (hW.isOrd_wrk (hI.2 ⟨hζ, hjQ⟩))).1 (ih j hj hjQ) |>.elim (fun h3 => (hW.isOrd_wrk (hI.2 ⟨hζ, hk⟩)).trans h3 h2) fun h3 => h3 ▸ h2
  have hδα : δ ⊆ α := fun β hβ => by
    obtain ⟨ζ, hζ, h2⟩ := hU β hβ
    obtain ⟨k, hk, -, rfl⟩ := mem_col.1 h2
    have h3 := hI.2 ⟨hζ, hk⟩
    exact ((IsOrd.col (hQo ζ hζ k hk)).1.subset_iff (hW.isOrd_wrk h3)).1 (h1 ζ hζ k hk) |>.elim (fun h4 => hg.1.trans h4 (hW.mem_ran_wrk.2 ⟨_, h3, rfl⟩)) fun h4 => h4 ▸ hW.mem_ran_wrk.2 ⟨_, h3, rfl⟩
  have hYR : Y ⊆ Rl V := fun v hv => (mem_lgY.1 hv).1
  let L := sep (Rl V) fun w => LeQ S M (evn w) (odd w)
  have hL : L ∈ Γ := hΛ _ (h.leQ_mem hS hM)
  have hL' : ∀ {a b}, a ∈ Rl V → b ∈ Rl V → (jn a b ∈ L ↔ LeQ S M a b) := fun {a b} ha hb => (mem_sep).trans (by rw [and_iff_right (jn_mem ha hb), evn_jn ha hb, odd_jn ha hb])
  have hYE : ∀ {v}, v ∈ Rl V → (jn (evn v) (jn (odd v) (odd v)) ∈ lgE S M 𝒬 ↔ v ∈ Y) := fun {v} hv => by
    rw [jn_mem_lgE hMo (evn_mem hv) (odd_mem hv) (odd_mem hv), mem_lgY, and_iff_right hv]
    exact and_congr_right fun h2 => leQ_self (hQo _ (TrQ.spec hMo h2).1)
  have hR : pwR Y g ∈ Γ := by
    refine InP.sep_mem hΓ.toIsPtCl (InP.congr (P := fun w => jn (evn (evn w)) (jn (odd (evn w)) (odd (evn w))) ∈ lgE S M 𝒬 ∧ jn (evn (odd w)) (jn (odd (odd w)) (odd (odd w))) ∈ lgE S M 𝒬 ∧
      jn (evn (evn w)) (evn (odd w)) ∈ L ∧ (jn (evn (odd w)) (evn (evn w)) ∈ L → jn (evn (evn w)) (jn (odd (evn w)) (odd (odd w))) ∈ lgE S M 𝒬)) (by prove_inp) fun w hw => ?_)
    have hx := evn_mem hw
    have hy := odd_mem hw
    rw [hYE hx, hYE hy, hL' (evn_mem hx) (evn_mem hy), hL' (evn_mem hy) (evn_mem hx), jn_mem_lgE hMo (evn_mem hx) (odd_mem hx) (odd_mem hy)]
    refine and_congr_right fun hvY => and_congr_right fun hvY' => ?_
    obtain ⟨-, h2, h3⟩ := mem_lgY.1 hvY
    obtain ⟨-, h2', h3'⟩ := mem_lgY.1 hvY'
    have h4 := (TrQ.spec hMo h2).1
    have h4' := (TrQ.spec hMo h2').1
    have h5 := (TrQ.spec (hQo _ h4) h3).1
    have h5' := (TrQ.spec (hQo _ h4') h3').1
    rw [hg0 hvY, hg0 hvY', and_iff_right h2, leQ_iff hMo, leQ_iff hMo, leQ_iff (hQo _ h4), and_iff_right h2, and_iff_right h2', and_iff_right h3, imp_iff_right h2, imp_iff_right h2']
    have e1 : app (wrk W I) (lgF S M 𝒬 (evn w)) ⊆ app (wrk W I) (lgF S M 𝒬 (odd w)) ↔ ¬ opair (lgF S M 𝒬 (odd w)) (lgF S M 𝒬 (evn w)) ∈ W := by
      rw [← hW.wrk_mem_iff (hF _ hvY') (hF _ hvY)]
      exact ⟨fun h6 h7 => mem_irrefl _ (h6 _ h7), fun h6 => ((hW.isOrd_wrk (hF _ hvY')).mem_or_subset (hW.isOrd_wrk (hF _ hvY))).resolve_left h6⟩
    rw [e1, lgF, lgF, hWi (hF _ hvY') (hF _ hvY)]
    have o1 := hMo _ h4
    have o2 := hMo _ h4'
    rw [iff_comm]
    constructor
    · rintro ⟨h6, h7⟩ (h8 | ⟨h8, h9⟩)
      · exact mem_irrefl _ (h6 _ h8)
      · rw [h8] at h9 h3'
        exact mem_irrefl _ (h7 (h8 ▸ Subset.refl _) h3' _ h9)
    · intro h6
      have h7 := (o2.mem_or_subset o1).resolve_left fun h7 => h6 (.inl h7)
      refine ⟨h7, fun h8 _ => ?_⟩
      have h9 : fsQ S M (evn (odd w)) = fsQ S M (evn (evn w)) := SetModel.ext fun z => ⟨h8 z, h7 z⟩
      rw [h9] at h5' h6
      exact ((hQo _ h4 _ h5').mem_or_subset (hQo _ h4 _ h5)).resolve_left fun h10 => h6 (.inr ⟨rfl, h10⟩)
  have h0 : α ≠ ∅ := fun h2 => notMem_empty _ (h2 ▸ hδα _ h.unc)
  have h2 := (HasNm.of_isNm hΓ hYR hg h0 hR).mem_supNm hΓ.toIsPtCl
  rcases ((isOrd_supNm Γ).mem h2 |> h.card.1.subset_iff).1 hδα with h3 | h3
  · exact (isOrd_supNm Γ).trans h3 h2
  · rw [h3]; exact h2

end LongNorm

/-- **The order types of the members of a small irredundant family are bounded** below the length of the largest good class. Otherwise the set of the family and its complement are Suslin, so the set
is in the largest good class, but this class has no norm of length `supNm (gdM V)`. -/
theorem AD.not_unbounded (h : AD V) (hD : DCon (power (Rl V))) {S l M 𝒬 : V} (hs : SmallCodes (supNm (gdM V)) (gdM V)) (hS : IsCode S l) (hl : l ≼ᶜ supNm (gdM V))
    (hM : Sml (supNm (gdM V)) S l M) (hMi : Ird S M) (hQ : ∀ ζ, ζ ∈ M → Sml (supNm (gdM V)) S l (app 𝒬 ζ)) (hQi : ∀ ζ, ζ ∈ M → Ird S (app 𝒬 ζ)) :
    ¬ ∀ β, β ∈ supNm (gdM V) → ∃ ζ, ζ ∈ M ∧ β ∈ col (app 𝒬 ζ) (app 𝒬 ζ) := fun hU => by
  let E := lgE S M 𝒬
  have hG := h.isGoodCl_gdM hD
  have hE : E ⊆ Rl V := fun w hw => (mem_lgE.1 hw).1
  have hA : upair E E ⊆ power (Rl V) := fun A hA => by rw [mem_upair, or_self] at hA; exact mem_power.2 (hA ▸ hE)
  have hA' : gdM V ∪ upair E E ⊆ sdCl (gdM V ∪ upair E E) := subset_sdCl fun A hA' => (mem_union.1 hA').elim (hG.subset_power A) (hA A)
  have h1 := hs.mem_supNm_of_lgE hS hM hMi hQ hQi hU (isSdPtCl_sdCl _) (fun A hA => hA' A (mem_union.2 (.inl hA))) (hA' E (mem_union.2 (.inr (mem_upair.2 (.inl rfl)))))
  have h2 := hs.isSus_lgE hS hl hM hQ
  have h3 := h.subset_gdM hD hA (fun A hA => by rw [mem_upair, or_self] at hA; rw [hA]; exact ⟨⟨_, h1, h2.1⟩, _, h1, h2.2⟩) E (mem_upair.2 (.inl rfl))
  exact mem_irrefl _ (hs.mem_supNm_of_lgE hS hM hMi hQ hQi hU hG.1 (Subset.refl _) h3)

/-! ### Order types in a critical code -/

/-- **A critical code has small initial segments of successors of each order type below `δ`.** If the order type `β` does not occur, then all sets of successors of nodes below the critical node have
order types at most `β`, and the paths from the critical node, given by the positions of their nodes, show that all these nodes are in one part of size less than `δ`. -/
theorem IsCritNode.exists_col_eq {δ S l i β : V} (hc : IsCritNode δ S l i) (hδ : IsCard δ) (hω : omega ∈ δ) (hL : IsLim δ) (hβ : β ∈ δ) :
    ∃ m s, m ∈ l ∧ m ∉ (omega : V) ∧ s ∈ app S m ∧ Sml δ S l (sep (app S m) fun k => k ∈ s) ∧ col (app S m) s = β := by
  by_contra hn
  have hS := hc.code
  have hAl : ∀ m, m ∈ l → app S m ⊆ l := fun m hm k hk => hS.mem_of_mem hm hk
  have hAo : ∀ m, m ∈ l → ∀ k, k ∈ app S m → IsOrd k := fun m hm k hk => hS.isOrd.mem (hAl m hm k hk)
  have h1 : ∀ m, m ∈ l → m ∉ (omega : V) → (∀ s, s ∈ app S m → Sml δ S l (sep (app S m) fun k => k ∈ s)) → ∀ s, s ∈ app S m → col (app S m) s ∈ β := fun m hm hmo h2 s hs => by
    have h3 := isOrd_otp (hAo m hm)
    have h4 := col_mem_col hs hs
    rcases (h3.mem h4).trichotomy (hL.1.mem hβ) with h5 | h5 | h5
    · exact h5
    · exact (hn ⟨m, s, hm, hmo, hs, h2 s hs, h5⟩).elim
    · obtain ⟨t, ht, -, h6⟩ := mem_col.1 (h3.trans h5 h4)
      exact (hn ⟨m, t, hm, hmo, ht, h2 t ht, h6.symm⟩).elim
  let γ := succ (β ∪ omega)
  have hγ : γ ∈ δ := hL.2.2 _ (hL.1.union_mem hβ hω)
  have hγo := hL.1.mem hγ
  have hωγ : (omega : V) ⊆ γ := fun z hz => mem_succ.2 (.inl (mem_union.2 (.inr hz)))
  have h2 : ∀ m, m ∈ l → (m = i ∨ Sml δ S l (upair m m)) → ∀ s, s ∈ app S m → Sml δ S l (upair s s) ∧ col (app S m) s ∈ γ := fun m hm hG s hs => by
    refine ⟨?_, mem_succ.2 (.inl (mem_union.2 ?_))⟩
    · rcases hG with rfl | ⟨H, hH, h4, h5⟩
      · exact hc.node s hs
      · refine ⟨H, hH, fun z hz => ?_, h5⟩
        rw [mem_upair, or_self] at hz; rw [hz]; exact hH.2.2 m (h4 m (mem_upair.2 (.inl rfl))) s hs
    · by_cases hmo : m ∈ (omega : V)
      · have h4 := isOrd_omega.trans (hS.sub m hm s hs) hmo
        obtain ⟨h5, h6⟩ := (isOrd_of_mem_omega h4).col (A := app S m)
        exact .inr (((h5.subset_iff (isOrd_of_mem_omega h4)).1 h6).elim (fun h7 => isOrd_omega.trans h7 h4) fun h7 => h7.symm ▸ h4)
      · refine .inl (h1 m hm hmo ?_ s hs)
        rcases hG with rfl | ⟨H, hH, h4, h5⟩
        · exact hc.init
        · exact fun s _ => ⟨H, hH, fun k hk => hH.2.2 m (h4 m (mem_upair.2 (.inl rfl))) k ((mem_sep).1 hk).1, h5⟩
  have hs0 : sUnion (∅ : V) = ∅ := SetModel.ext fun z => by simp
  have hs1 : ∀ {k}, k ∈ (omega : V) → sUnion (succ k) = k := fun hk => sUnion_succ (isOrd_of_mem_omega hk).1
  -- the paths from the critical node
  let P := sep (FinSeq l) fun q => ∅ ∈ dom q ∧ app q ∅ = i ∧ ∀ n, succ n ∈ dom q → app q (succ n) ∈ app S (app q n)
  have hP : ∀ {q}, q ∈ P ↔ q ∈ FinSeq l ∧ ∅ ∈ dom q ∧ app q ∅ = i ∧ ∀ n, succ n ∈ dom q → app q (succ n) ∈ app S (app q n) := mem_sep
  have h3 : ∀ q, q ∈ P → ∀ n, n ∈ (omega : V) → n ∈ dom q → app q n ∈ l ∧ (app q n = i ∨ Sml δ S l (upair (app q n) (app q n))) := fun q hq n hn => by
    obtain ⟨h4, h5, h6, h7⟩ := hP.1 hq
    refine omega_induction (P := fun n => n ∈ dom q → app q n ∈ l ∧ (app q n = i ∨ Sml δ S l (upair (app q n) (app q n)))) (by prove_def) (fun _ => by rw [h6]; exact ⟨hc.mem, .inl rfl⟩)
      (fun k hk ih h8 => ?_) hn
    have h9 := ih ((isOrd_of_mem_omega (mem_FinSeq_dom h4).1).trans (mem_succ.2 (.inr rfl)) h8)
    exact ⟨hAl _ h9.1 _ (h7 k h8), .inr (h2 _ h9.1 h9.2 _ (h7 k h8)).1⟩
  let F : V → V := fun q => lam (dom q) fun n => col (app S (app q (sUnion n))) (app q n)
  have hdF : ∀ q, dom (F q) = dom q := fun q => (isFn_lam _).dom_eq
  have h4 : ∀ q, q ∈ P → F q ∈ FinSeq γ := fun q hq => by
    obtain ⟨h4, h5, h6, h7⟩ := hP.1 hq
    have hd := (mem_FinSeq_dom h4).1
    refine mem_FinSeq.2 ⟨dom q, hd, (isFn_lam _).isFunc fun n hn => ?_⟩
    rw [app_lam hn]
    rcases omega_cases (isOrd_omega.trans hn hd) with rfl | ⟨k, hk, rfl⟩
    · rw [hs0, h6]
      have h8 : col (app S i) i ⊆ β := fun y hy => by
        obtain ⟨t, -, ht, rfl⟩ := mem_col.1 hy
        exact h1 i hc.mem hc.notMem hc.init t ht
      exact (((hS.isOrd.mem hc.mem).col (A := app S i)).1.subset_iff (hL.1.mem (hL.1.union_mem hβ hω))).1 (fun y hy => mem_union.2 (.inl (h8 y hy))) |> mem_succ.2
    · rw [hs1 hk]
      have h8 := h3 q hq k hk ((isOrd_of_mem_omega hd).trans (mem_succ.2 (.inr rfl)) hn)
      exact (h2 _ h8.1 h8.2 _ (h7 k hn)).2
  have h5 : P ≼ᶜ γ := by
    refine (leC_of (F := F) h4 fun q q' hq hq' he => ?_).trans (FinSeq_leC_ord hγo hωγ)
    obtain ⟨h5, h6, h7, h8⟩ := hP.1 hq
    obtain ⟨h5', h6', h7', h8'⟩ := hP.1 hq'
    have hd : dom q = dom q' := (hdF q).symm.trans ((congrArg dom he).trans (hdF q'))
    have hdω := (mem_FinSeq_dom h5).1
    have hf := (mem_FinSeq_dom h5).2
    have hf' := (mem_FinSeq_dom h5').2
    rw [← hd] at hf' h8'
    refine IsFunc.ext hf.isFn hf'.isFn fun n hn => ?_
    refine omega_induction (P := fun n => n ∈ dom q → app q n = app q' n) (by prove_def) (fun _ => by rw [h7, h7']) (fun k hk ih h9 => ?_) (isOrd_omega.trans hn hdω) hn
    have h10 := (isOrd_of_mem_omega hdω).trans (mem_succ.2 (.inr rfl)) h9
    have h11 := ih h10
    have h12 := congrArg (fun f => app f (succ k)) he
    simp only [F] at h12
    rw [app_lam h9, app_lam (hd ▸ h9), hs1 hk, ← h11] at h12
    have h13 := h8' k h9
    rw [← h11] at h13
    exact (isExt_of_isOrd (hAo _ (h3 q hq k hk h10).1)).col_inj (h8 k h9) h13 h12
  let N := repl P fun q => app q (sUnion (dom q))
  have hN : ∀ {a}, a ∈ N ↔ ∃ q, q ∈ P ∧ a = app q (sUnion (dom q)) := mem_repl
  have h6 : ∀ {q}, q ∈ P → ∃ k, k ∈ (omega : V) ∧ dom q = succ k := fun {q} hq => by
    obtain ⟨h5, h6, -, -⟩ := hP.1 hq
    exact (omega_cases (mem_FinSeq_dom h5).1).resolve_left fun h7 => notMem_empty _ (h7 ▸ h6)
  have h7 : ∀ {q b k}, q ∈ P → k ∈ (omega : V) → dom q = succ k → b ∈ app S (app q k) → b ∈ N := fun {q b k} hq hk hd hb => by
    obtain ⟨h5, h8, h9, h10⟩ := hP.1 hq
    have hkd : k ∈ dom q := hd ▸ mem_succ.2 (.inr rfl)
    have hbl := hAl _ (h3 q hq k hk hkd).1 b hb
    have hf := (mem_FinSeq_dom h5).2
    have hd' := dom_snoc h5 hbl
    refine hN.2 ⟨snoc q b, hP.2 ⟨snoc_mem_FinSeq h5 hbl, ?_, ?_, fun n hn => ?_⟩, ?_⟩
    · rw [hd']; exact mem_succ.2 (.inl h8)
    · rw [app_snoc_of_mem hf hbl h8, h9]
    · rw [hd'] at hn
      rcases mem_succ.1 hn with hn | hn
      · have h11 := (isOrd_of_mem_omega (mem_FinSeq_dom h5).1).trans (mem_succ.2 (.inr rfl)) hn
        rw [app_snoc_of_mem hf hbl hn, app_snoc_of_mem hf hbl h11]; exact h10 n hn
      · obtain rfl := succ_inj (hn.trans hd)
        rw [hn, app_snoc_last hf hbl, app_snoc_of_mem hf hbl hkd]; exact hb
    · rw [hd', sUnion_succ (isOrd_of_mem_omega (mem_FinSeq_dom h5).1).1, app_snoc_last hf hbl]
  have h8 : app S i ⊆ N := fun b hb => by
    have h9 := (mem_FinSeq_dom (empty_mem_FinSeq l)).2
    rw [dom_empty] at h9
    have h10 : dom (snoc ∅ i) = succ ∅ := by rw [dom_snoc (empty_mem_FinSeq l) hc.mem, dom_empty]
    have h11 : app (snoc ∅ i) ∅ = i := app_snoc_last h9 hc.mem
    refine h7 (q := snoc ∅ i) (hP.2 ⟨snoc_mem_FinSeq (empty_mem_FinSeq l) hc.mem, ?_, h11, fun n hn => ?_⟩) empty_mem_omega h10 (by rwa [h11])
    · rw [h10]; exact mem_succ.2 (.inr rfl)
    · rw [h10] at hn
      exact ((mem_succ.1 hn).elim (notMem_empty _) (succ_ne_empty _)).elim
  refine hc.large ⟨omega ∪ N, ⟨fun a ha => ?_, fun a ha => mem_union.2 (.inl ha), fun a ha b hb => ?_⟩, fun b hb => mem_union.2 (.inr (h8 b hb)),
    hδ.sizeLt_union hω (sizeLt_of_mem hω) ⟨γ, hγ, (repl_leC_of_leC_ord hγo h5).trans h5⟩⟩
  · rcases mem_union.1 ha with ha | ha
    · exact hS.omega_subset a ha
    · obtain ⟨q, hq, rfl⟩ := hN.1 ha
      obtain ⟨k, hk, hd⟩ := h6 hq
      rw [hd, hs1 hk]; exact (h3 q hq k hk (hd ▸ mem_succ.2 (.inr rfl))).1
  · rcases mem_union.1 ha with ha | ha
    · exact mem_union.2 (.inl (isOrd_omega.trans (hS.sub a (hS.omega_subset a ha) b hb) ha))
    · obtain ⟨q, hq, rfl⟩ := hN.1 ha
      obtain ⟨k, hk, hd⟩ := h6 hq
      rw [hd, hs1 hk] at hb
      exact mem_union.2 (.inr (h7 hq hk hd hb))

/-! ### The norm of a critical node -/

section Core

variable {δ S l i s A : V}

theorem col_sep (A : V) (hs : IsOrd s) : col (sep A fun k => k ∈ s) (sep A fun k => k ∈ s) = col A s := by
  rw [hs.col_eq_otp, show sep A (fun k => k ∈ s) = A ∩ s from SetModel.ext fun k => by rw [mem_sep, mem_inter]]

/-- **The length of the largest good class is a regular cardinal** if there is a critical code. -/
theorem AD.isReg_supNm_gdM (h : AD V) (hD : DCon (power (Rl V))) (hs : SmallCodes (supNm (gdM V)) (gdM V)) (hc : IsCritNode (supNm (gdM V)) S l i) : IsReg (supNm (gdM V)) := by
  have hL := isLim_supNm (h.isGoodCl_gdM hD).1
  have hωδ : (omega : V) ⊆ supNm (gdM V) := hL.1.1 _ hs.unc
  refine ⟨hL, fun μ hμ f hf => ?_⟩
  by_contra hn
  have hU : ∀ β, β ∈ supNm (gdM V) → ∃ ξ, ξ ∈ μ ∧ β ∈ app f ξ := fun β hβ => by
    by_contra h1
    exact hn ⟨succ β, hL.2.2 β hβ, fun ξ hξ => ((hL.1.mem (hf.app_mem hξ)).mem_or_subset (hL.1.mem (hL.2.2 β hβ))).resolve_right fun h2 => h1 ⟨ξ, hξ, h2 β (mem_succ.2 (.inr rfl))⟩⟩
  obtain ⟨g, -, hg⟩ := exists_fn_of_leC_ord (S := prod l l) hL.1 ((prod_leC hc.size hc.size).trans (square_leC_ord hL.1 hωδ))
    (R := fun ξ p => pfst p ∈ l ∧ pfst p ∉ (omega : V) ∧ psnd p ∈ app S (pfst p) ∧ Sml (supNm (gdM V)) S l (sep (app S (pfst p)) fun k => k ∈ psnd p) ∧ col (app S (pfst p)) (psnd p) = app f ξ) μ
    (fun ξ hξ => by
      obtain ⟨m, t, hm, hmo, ht, h1, h2⟩ := hc.exists_col_eq hs.card hs.unc hL (hf.app_mem hξ)
      exact ⟨opair m t, opair_mem_prod.2 ⟨hm, hc.code.mem_of_mem hm ht⟩, by rw [pfst_opair, psnd_opair]; exact ⟨hm, hmo, ht, h1, h2⟩⟩)
  obtain ⟨m, t, hm, hmo, ht, h1, h2⟩ := hc.exists_col_eq hs.card hs.unc hL hμ
  let Q := lam (sep (app S m) fun k => k ∈ t) fun ζ => sep (app S (pfst (app g (col (app S m) ζ)))) fun k => k ∈ psnd (app g (col (app S m) ζ))
  have hQ0 : ∀ ζ, ζ ∈ sep (app S m) (fun k => k ∈ t) → app Q ζ = sep (app S (pfst (app g (col (app S m) ζ)))) fun k => k ∈ psnd (app g (col (app S m) ζ)) := fun ζ hζ => app_lam hζ
  have h3 : ∀ ζ, ζ ∈ sep (app S m) (fun k => k ∈ t) → col (app S m) ζ ∈ μ := fun ζ hζ => h2 ▸ col_mem_col ((mem_sep).1 hζ).2 ((mem_sep).1 hζ).1
  refine h.not_unbounded hD (M := sep (app S m) fun k => k ∈ t) (𝒬 := Q) hs hc.code hc.size h1 ((hc.ird m hm hmo).mono fun k hk => ((mem_sep).1 hk).1)
    (fun ζ hζ => by rw [hQ0 ζ hζ]; exact (hg _ (h3 ζ hζ)).2.2.2.2.1)
    (fun ζ hζ => by rw [hQ0 ζ hζ]; exact (hc.ird _ (hg _ (h3 ζ hζ)).2.1 (hg _ (h3 ζ hζ)).2.2.1).mono fun k hk => ((mem_sep).1 hk).1) fun β hβ => ?_
  obtain ⟨ξ, hξ, h4⟩ := hU β hβ
  have h5 := hξ
  rw [← h2] at h5
  obtain ⟨ζ, hζ, hζ', rfl⟩ := mem_col.1 h5
  have h6 : ζ ∈ sep (app S m) (fun k => k ∈ t) := (mem_sep).2 ⟨hζ', hζ⟩
  obtain ⟨-, h7, h8, h9, -, h10⟩ := hg _ hξ
  exact ⟨ζ, h6, by rw [hQ0 ζ h6, col_sep _ (hc.code.isOrd.mem (hc.code.mem_of_mem h7 h9)), h10]; exact h4⟩

/-- The set of the successors of a critical node has the order type `δ`, if `δ` is regular. -/
theorem IsCritNode.otp_eq (hc : IsCritNode δ S l i) (hR : IsReg δ) (hδ : IsCard δ) (hω : omega ∈ δ) : col (app S i) (app S i) = δ := by
  have hS := hc.code
  have hTl : app S i ⊆ l := fun k hk => hS.mem_of_mem hc.mem hk
  have hTo : ∀ k, k ∈ app S i → IsOrd k := fun k hk => hS.isOrd.mem (hTl k hk)
  have h1 : col (app S i) (app S i) ⊆ δ := fun y hy => by
    obtain ⟨t, ht, -, rfl⟩ := mem_col.1 hy
    rw [← col_sep _ (hTo t ht)]
    exact (hδ.sizeLt_iff_col fun k hk => hTo k ((mem_sep).1 hk).1).1 (hc.init t ht).sizeLt
  refine (((isOrd_otp hTo).subset_iff hδ.1).1 h1).resolve_left fun h2 => ?_
  have hT := (leC_col hTo).1
  let H : V → V := fun t => hlN S l (upair t t)
  have hu : ∀ t, t ∈ app S i → upair t t ⊆ l := fun t ht z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hTl t ht
  have hH : ∀ t, t ∈ app S i → SizeLt (H t) δ := fun t ht => (sml_iff hS (hu t ht)).1 (hc.node t ht)
  have hHo : ∀ t k, k ∈ H t → IsOrd k := fun t k hk => hS.isOrd.mem (mem_hlN.1 hk).1
  obtain ⟨β, hβ, h3⟩ := hR.exists_bound h2 hT (F := fun t => col (H t) (H t)) fun t ht => (hδ.sizeLt_iff_col (hHo t)).1 (hH t ht)
  have h4 : ∀ {x}, x ∈ bigU (app S i) H → (lst fun t => t ∈ app S i ∧ x ∈ H t) ∈ app S i ∧ x ∈ H (lst fun t => t ∈ app S i ∧ x ∈ H t) := fun {x} hx => by
    obtain ⟨t, ht, h5⟩ := (mem_bigU).1 hx
    exact (lst_spec (P := fun t => t ∈ app S i ∧ x ∈ H t) (hTo t ht) ⟨ht, h5⟩).2.1
  have h5 : bigU (app S i) H ≼ᶜ prod (app S i) β := by
    refine leC_of (F := fun x => opair (lst fun t => t ∈ app S i ∧ x ∈ H t) (col (H (lst fun t => t ∈ app S i ∧ x ∈ H t)) x)) (fun x hx => ?_) fun x y hx hy he => ?_
    · obtain ⟨h6, h7⟩ := h4 hx
      exact opair_mem_prod.2 ⟨h6, (hδ.1.mem hβ).trans (col_mem_col h7 h7) (h3 _ h6)⟩
    · obtain ⟨h6, h7⟩ := h4 hx
      obtain ⟨h6', h7'⟩ := h4 hy
      obtain ⟨h8, h9⟩ := opair_inj.1 he
      rw [← h8] at h7' h9
      exact (isExt_of_isOrd (hHo _)).col_inj h7 h7' h9
  refine hc.large ⟨omega ∪ bigU (app S i) H, ⟨fun a ha => ?_, fun a ha => mem_union.2 (.inl ha), fun a ha b hb => ?_⟩,
    fun t ht => mem_union.2 (.inr ((mem_bigU).2 ⟨t, ht, subset_hlN (hu t ht) t (mem_upair.2 (.inl rfl))⟩)),
    hδ.sizeLt_union hω (sizeLt_of_mem hω) ((hδ.sizeLt_prod hω ⟨_, h2, hT⟩ (sizeLt_of_mem hβ)).mono h5)⟩
  · rcases mem_union.1 ha with ha | ha
    · exact hS.omega_subset a ha
    · obtain ⟨t, -, ha⟩ := (mem_bigU).1 ha; exact (mem_hlN.1 ha).1
  · rcases mem_union.1 ha with ha | ha
    · exact mem_union.2 (.inl (isOrd_omega.trans (hS.sub a (hS.omega_subset a ha) b hb) ha))
    · obtain ⟨t, ht, ha⟩ := (mem_bigU).1 ha
      exact mem_union.2 (.inr ((mem_bigU).2 ⟨t, ht, (hS.isPart_hlN _).2.2 a ha b hb⟩))

/-- **A critical code gives a Suslin core.** The set `X` consists of the reals at which some successor of the critical node is true, and the norm sends a real to the position of the first such
successor. The hypothesis `hN` is that the complement of the projection of a tree on `ω × δ` is not Suslin, if this projection gives a norm of length `δ` in each larger class. -/
theorem AD.exists_isSuslinCore (h : AD V) (hD : DCon (power (Rl V))) (hs : SmallCodes (supNm (gdM V)) (gdM V)) (hc : IsCritNode (supNm (gdM V)) S l i)
    (hN : ∀ T, IsTreeOn T (supNm (gdM V)) → proj T (supNm (gdM V)) ∉ gdM V → (∀ Γ, IsSdPtCl Γ → gdM V ⊆ Γ → proj T (supNm (gdM V)) ∈ Γ → supNm (gdM V) ∈ supNm Γ) →
      ¬ IsSuslin (Rl V \ proj T (supNm (gdM V)))) : ∃ X φ : V, IsSuslinCore X φ := by
  have hR := h.isReg_supNm_gdM hD hs hc
  have hT := hc.otp_eq hR hs.card hs.unc
  have hG := h.isGoodCl_gdM hD
  have hS := hc.code
  have hTl : app S i ⊆ l := fun k hk => hS.mem_of_mem hc.mem hk
  have hTo : ∀ k, k ∈ app S i → IsOrd k := fun k hk => hS.isOrd.mem (hTl k hk)
  have hTδ : app S i ≼ᶜ supNm (gdM V) := (leC_of_subset hTl).trans hc.size
  have hex := isExt_of_isOrd hTo
  let X := sep (Rl V) fun x => TrQ S (app S i) x
  let φ := lam X fun x => col (app S i) (fsQ S (app S i) x)
  have hX : ∀ {x}, x ∈ X ↔ x ∈ Rl V ∧ TrQ S (app S i) x := mem_sep
  have hφ : ∀ {x}, x ∈ X → app φ x = col (app S i) (fsQ S (app S i) x) := fun hx => app_lam hx
  have hsp : ∀ {x}, x ∈ X → fsQ S (app S i) x ∈ app S i ∧ Tru S x (fsQ S (app S i) x) ∧ ∀ j, j ∈ app S i → j ∈ fsQ S (app S i) x → ¬ Tru S x j := fun hx => TrQ.spec hTo (hX.1 hx).2
  have hφδ : ∀ {x}, x ∈ X → app φ x ∈ supNm (gdM V) := fun hx => by rw [hφ hx, ← hT]; exact col_mem_col (hsp hx).1 (hsp hx).1
  have hlt : ∀ {x y}, x ∈ X → y ∈ X → (app φ x ∈ app φ y ↔ fsQ S (app S i) x ∈ fsQ S (app S i) y) := fun hx hy => by rw [hφ hx, hφ hy]; exact hex.col_mem_iff (hsp hx).1
  have hle : ∀ {x y}, x ∈ X → y ∈ X → (app φ x ⊆ app φ y ↔ fsQ S (app S i) x ⊆ fsQ S (app S i) y) := fun hx hy => by
    rw [← hs.card.1.mem (hφδ hy) |>.not_mem_iff (hs.card.1.mem (hφδ hx)), hlt hy hx, (hTo _ (hsp hy).1).not_mem_iff (hTo _ (hsp hx).1)]
  have hnm : IsNm X φ (supNm (gdM V)) := by
    refine ⟨hs.card.1, (isFn_lam _).isFunc fun x hx => hφδ hx, fun β hβ => ?_⟩
    rw [← hT] at hβ
    obtain ⟨k, hk, -, rfl⟩ := mem_col.1 hβ
    obtain ⟨x, hx, h1, h2⟩ := hc.ird i hc.mem hc.notMem k hk
    have h3 : x ∈ X := hX.2 ⟨hx, k, hk, h1⟩
    exact ⟨x, h3, by rw [hφ h3, fsQ_eq hTo hk h1 h2]⟩
  -- the relations of the norm
  let Y := sep (Rl V) fun w => LeQ S (app S i) (evn w) (odd w)
  let Z := sep (Rl V) fun w => LtQ S (app S i) (evn w) (odd w)
  have hY : ∀ {w}, w ∈ Y ↔ w ∈ Rl V ∧ LeQ S (app S i) (evn w) (odd w) := mem_sep
  have hZ : ∀ {w}, w ∈ Z ↔ w ∈ Rl V ∧ LtQ S (app S i) (evn w) (odd w) := mem_sep
  have hYe : sep (Rl V) (fun w => evn w ∈ X ∧ (odd w ∉ X ∨ app φ (evn w) ⊆ app φ (odd w))) = Y := SetModel.ext fun w => by
    rw [mem_sep, hY]
    refine and_congr_right fun hw => ?_
    have h1 : evn w ∈ X ↔ TrQ S (app S i) (evn w) := hX.trans (and_iff_right (evn_mem hw))
    have h2 : odd w ∈ X ↔ TrQ S (app S i) (odd w) := hX.trans (and_iff_right (odd_mem hw))
    rw [leQ_iff hTo, ← h1, ← h2]
    refine and_congr_right fun h3 => ?_
    rw [← imp_iff_not_or]
    exact forall_congr' fun h4 => hle h3 h4
  have hZe : sep (Rl V) (fun w => evn w ∈ X ∧ (odd w ∉ X ∨ app φ (evn w) ∈ app φ (odd w))) = Z := SetModel.ext fun w => by
    rw [mem_sep, hZ]
    refine and_congr_right fun hw => ?_
    have h1 : evn w ∈ X ↔ TrQ S (app S i) (evn w) := hX.trans (and_iff_right (evn_mem hw))
    have h2 : odd w ∈ X ↔ TrQ S (app S i) (odd w) := hX.trans (and_iff_right (odd_mem hw))
    rw [ltQ_iff hTo, ← h1, ← h2]
    refine and_congr_right fun h3 => ?_
    rw [← imp_iff_not_or]
    exact forall_congr' fun h4 => hlt h3 h4
  have hQ : ∀ k, k ∈ app S i → Sml (supNm (gdM V)) S l (sep (app S i) (fun j => j ∈ k) ∪ upair k k) := fun k hk => (hc.init k hk).union hs.card hs.unc (hc.node k hk)
  have hYs : IsSus (supNm (gdM V)) Y := by
    have h1 := hs.isSus_fltU (I := app S i) (P := fun i t k => t = num 0 ∧ k = i) (N := fun j t k => t = num 3 ∧ k ∈ app S i ∧ k ∈ j) (by prove_def) (by prove_def) hS hTδ fun j hj =>
      ⟨_, hQ j hj, fun t k _ _ h1 => mem_union.2 (h1.elim (fun h1 => .inr (mem_upair.2 (.inl h1.2))) fun h1 => .inl ((mem_sep).2 h1.2))⟩
    convert h1 using 1
    refine SetModel.ext fun w => ?_
    rw [hY, mem_fltU (by prove_def) (by prove_def)]
    refine and_congr_right fun hw => exists_congr fun k => and_congr_right fun hk => ?_
    rw [lit_num (by decide), lit_num (by decide), lit_eq (hTl k hk), cmR_zero, cmR_three]
    exact and_congr_right fun _ => ⟨fun h2 j _ hj => h2 j hj.1 hj.2, fun h2 j hj hjk => h2 j (hTl j hj) ⟨hj, hjk⟩⟩
  have hZs : IsSus (supNm (gdM V)) Z := by
    have h1 := hs.isSus_fltU (I := app S i) (P := fun i t k => t = num 0 ∧ k = i) (N := fun j t k => t = num 3 ∧ k ∈ app S i ∧ (k ∈ j ∨ k = j)) (by prove_def) (by prove_def) hS hTδ fun j hj =>
      ⟨_, hQ j hj, fun t k _ _ h1 => mem_union.2 (h1.elim (fun h1 => .inr (mem_upair.2 (.inl h1.2))) fun h1 => h1.2.2.imp (fun h2 => (mem_sep).2 ⟨h1.2.1, h2⟩) fun h2 => mem_upair.2 (.inl h2))⟩
    convert h1 using 1
    refine SetModel.ext fun w => ?_
    rw [hZ, mem_fltU (by prove_def) (by prove_def)]
    refine and_congr_right fun hw => exists_congr fun k => and_congr_right fun hk => ?_
    rw [lit_num (by decide), lit_num (by decide), lit_eq (hTl k hk), cmR_zero, cmR_three]
    exact and_congr_right fun _ => ⟨fun h2 j _ hj => h2 j hj.1 hj.2, fun h2 j hj hjk => h2 j (hTl j hj) ⟨hj, hjk⟩⟩
  have hYd : ∀ {x}, x ∈ Rl V → (jn x x ∈ Y ↔ x ∈ X) := fun hx => by
    rw [hY, and_iff_right (jn_mem hx hx), evn_jn hx hx, odd_jn hx hx, leQ_self hTo, hX, and_iff_right hx]
  have hlen : ∀ Γ, IsSdPtCl Γ → gdM V ⊆ Γ → Y ∈ Γ → supNm (gdM V) ∈ supNm Γ := fun Γ hΓ _ hYΓ => by
    refine (HasNm.of_isNm hΓ (fun x hx => (hX.1 hx).1) hnm (fun h1 => notMem_empty _ (h1 ▸ hs.unc)) ?_).mem_supNm hΓ.toIsPtCl
    refine InP.sep_mem hΓ.toIsPtCl (InP.congr (P := fun w => jn (evn w) (evn w) ∈ Y ∧ jn (odd w) (odd w) ∈ Y ∧ w ∈ Y) (by prove_inp) fun w hw => ?_)
    rw [hYd (evn_mem hw), hYd (odd_mem hw)]
    refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    rw [← hYe, mem_sep, and_iff_right hw, and_iff_right h1, or_iff_right (not_not.2 h2)]
  refine ⟨X, φ, fun x hx => (hX.1 hx).1, hR, hnm, fun α hα => ?_, hYe ▸ hYs, hZe ▸ hZs, fun hXs => ?_⟩
  · -- the initial segments
    rw [← hT] at hα
    obtain ⟨t, ht, -, rfl⟩ := mem_col.1 hα
    have h1 := hs.fltU_mem (I := sep (app S i) fun k => k ∈ t) (P := fun i t k => t = num 4 ∧ k = i) (N := fun _ _ _ => False) (by prove_def) (by prove_def) hS (hc.init t ht).sizeLt (hc.init t ht)
      fun j t' k hj _ _ h1 => h1.elim (fun h1 => h1.2 ▸ hj) False.elim
    convert h1 using 1
    refine SetModel.ext fun x => ?_
    rw [mem_sep, mem_fltU (by prove_def) (by prove_def)]
    constructor
    · rintro ⟨hx, h2⟩
      rw [hφ hx, hex.col_mem_iff (hsp hx).1] at h2
      refine ⟨(hX.1 hx).1, _, (mem_sep).2 ⟨(hsp hx).1, h2⟩, ?_, fun _ _ _ _ h3 => h3.elim⟩
      rw [lit_num (by decide), lit_eq (hTl _ (hsp hx).1), cmR_four (hX.1 hx).1]
      exact (hsp hx).2.1
    · rintro ⟨hx, k, hk, h2, -⟩
      obtain ⟨hk, hkt⟩ := (mem_sep).1 hk
      rw [lit_num (by decide), lit_eq (hTl k hk), cmR_four hx] at h2
      have hx' : x ∈ X := hX.2 ⟨hx, k, hk, h2⟩
      refine ⟨hx', ?_⟩
      rw [hφ hx', hex.col_mem_iff (hsp hx').1]
      rcases (hTo _ (hsp hx').1).trichotomy (hTo k hk) with h3 | h3 | h3
      · exact (hTo t ht).trans h3 hkt
      · exact h3 ▸ hkt
      · exact ((hsp hx').2.2 k hk h3 h2).elim
  · -- the complement
    obtain ⟨T, hT', hYT⟩ := hYs
    refine hN T hT' (by rw [← hYT]; exact fun h1 => mem_irrefl _ (hlen _ hG.1 (Subset.refl _) h1)) (by rw [← hYT]; exact hlen) ?_
    rw [← hYT]
    have hP := h.isPtCl_susC hD
    have h1 : Rl V \ X ∈ susC V := mem_susC.2 hXs
    have h2 : Z ∈ susC V := mem_susC.2 (hZs.isSuslin hs.card.1)
    have h3 := InP.sep_mem (P := fun w => evn w ∈ Rl V \ X ∨ jn (odd w) (evn w) ∈ Z) hP (by prove_inp)
    rw [show sep (Rl V) (fun w => evn w ∈ Rl V \ X ∨ jn (odd w) (evn w) ∈ Z) = Rl V \ Y from SetModel.ext fun w => ?_] at h3
    · exact mem_susC.1 h3
    · rw [mem_sep, mem_sdiff, mem_sdiff]
      refine and_congr_right fun hw => ?_
      have hx := evn_mem hw
      have hy := odd_mem hw
      rw [hY, and_iff_right hw, not_leQ_iff hTo, and_iff_right hx, hX, and_iff_right hx, hZ, and_iff_right (jn_mem hy hx), evn_jn hy hx, odd_jn hy hx]

end Core

/-! ### A model with a larger model -/

section Larger

variable {W : Type u} {W' : Type v} [L.Structure W] [L.Structure W'] [IsZF W] [IsZF W'] {e : EndEmb W W'}

/-- **The largest good class of a model with a larger model satisfies the assumptions on small codes**, if it does not contain all sets of reals. A node in a small part is evaluated in the collapse of
the part, which is a code on an ordinal below `supNm (gdM W)`. The unions of the coded sets are Suslin by `EndEmb.IsLarger.susOfCodes`. -/
theorem EndEmb.IsLarger.smallCodes (he : e.IsLarger) (h : AD W) (hD : DCon (power (Rl W))) {B : W} (hB : B ⊆ Rl W) (hn : B ∉ gdM W) : SmallCodes (supNm (gdM W)) (gdM W) := by
  have hG := h.isGoodCl_gdM hD
  have hδ := h.isCard_supNm hG.1
  have hω := omega_mem_supNm hG.1.toIsPtCl
  have hu : ∀ {l i : W}, i ∈ l → upair i i ⊆ l := fun hi z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hi
  -- the collapse of the least part that contains a node
  have h0 : ∀ {S l i : W}, IsCode S l → i ∈ l → Sml (supNm (gdM W)) S l (upair i i) → let H := hlN S l (upair i i)
      IsCode (cpC S H) (col H H) ∧ col H i ∈ col H H ∧ col H H ∈ supNm (gdM W) ∧ cdA (cpC S H) (col H i) = cdA S i := fun {S l i} hS hi h1 => by
    have hH := hS.isPart_hlN (upair i i)
    have hi' : i ∈ hlN S l (upair i i) := subset_hlN (hu hi) i (mem_upair.2 (.inl rfl))
    exact ⟨hH.isCode_cpC hS, col_mem_col hi' hi', (hδ.sizeLt_iff_col fun k hk => hH.isOrd hS hk).1 ((SetModel.sml_iff hS (hu hi)).1 h1), hH.cdA_cpC hS hi'⟩
  refine ⟨hδ, hω, hG.1, fun S l i hS hi h1 => ?_, fun S l I ν hS hI h1 => ?_⟩
  · obtain ⟨h2, h3, h4, h5⟩ := h0 hS hi h1
    rw [← h5]; exact h.cdA_mem_of_supNm hG.1 h2 h4 h3
  · obtain ⟨θ, hθ⟩ := exists_isTheta (V := W)
    obtain ⟨κ₁, hκ₁⟩ := exists_omega1 (V := W')
    obtain ⟨c, hc⟩ := exists_isUltRk (l := κ₁) he.ad (he.dc _)
    let H : W → W := fun i => hlN S l (upair (app ν i) (app ν i))
    let C := lam I fun i => cpC S (H i)
    let L := lam I fun i => col (H i) (H i)
    let R := lam I fun i => col (H i) (app ν i)
    have h2 : ∀ {i}, i ∈ I → app C i = cpC S (H i) ∧ app L i = col (H i) (H i) ∧ app R i = col (H i) (app ν i) := fun hi => ⟨app_lam hi, app_lam hi, app_lam hi⟩
    refine EndEmb.SusOfCodes.std he.susOfCodes he.ad hθ (h.supNm_mem_theta hG.1 hθ hB hn) (hδ.1.1 _ hω) (fun x hx => ?_) hκ₁ hc (ρ := e I) (S := e C) (l := e L) (R := e R) ?_
      (e.forall_mem.2 fun i hi => ?_) ?_
    · obtain ⟨i, -, hx⟩ := (mem_bigU).1 hx; exact (mem_cdA.1 hx).1
    · obtain ⟨f, hf⟩ := hI; exact ⟨e f, e.isInj_iff.2 hf⟩
    · obtain ⟨h3, h4, h5, -⟩ := h0 hS (h1 i hi).1 (h1 i hi).2
      obtain ⟨h6, h7, h8⟩ := h2 hi
      rw [← e.map_app, ← e.map_app, ← e.map_app, h6, h7, h8]
      exact ⟨e.isCode_iff.2 h3, e.mem_iff.2 h4, (e.isOrd_iff.2 hδ.1).1 _ (e.app_gmN_mem_supNm he.rl h he.ad hG h3 h5 hκ₁ hc)⟩
    · refine e.map_bigU fun i hi => ?_
      obtain ⟨-, -, -, h5⟩ := h0 hS (h1 i hi).1 (h1 i hi).2
      obtain ⟨h6, -, h8⟩ := h2 hi
      rw [← e.map_app, ← e.map_app, h6, h8, ← e.map_cdA he.rl, h5]

/-- **A Suslin set with a complement that is not Suslin and with a norm onto the length of the largest good class.** Let `W` be a model of AD and of dependent choice for sets of reals that has a
larger model of AD and DC with the same reals and ordinals in which all sets of reals of `W` are Suslin and co-Suslin. If some set of reals is not in the largest good class of `W`, then `W` has a
Suslin core. -/
theorem EndEmb.IsLarger.exists_isSuslinCore (he : e.IsLarger) (h : AD W) (hD : DCon (power (Rl W))) {B : W} (hB : B ⊆ Rl W) (hn : B ∉ gdM W) : ∃ X φ : W, IsSuslinCore X φ :=
  let ⟨_, _, _, hc⟩ := he.exists_isCritNode h hD hB hn
  h.exists_isSuslinCore hD (he.smallCodes h hD hB hn) hc fun _ hT hY hL => he.not_isSuslin_compl h hD hT hY hL

/-- **The largest class of Suslin sets.** Let `W` be a model of AD and DC in which some set of reals is not Suslin, with a larger model of AD and DC that has the same reals and ordinals and in which
all sets of reals of `W` are Suslin and co-Suslin. Then the Suslin sets of `W` have the structure `SuslinTop`. -/
theorem AD.nonempty_suslinTop (h : AD W) (hDC : DC W) (hL : e.IsLarger) (hE : ∃ E : W, E ⊆ Rl W ∧ ¬ IsSuslin E) : Nonempty (SuslinTop W) := by
  have hD := hDC (power (Rl W))
  obtain ⟨E, hE, hn⟩ := hE
  obtain ⟨X, φ, hX⟩ := hL.exists_isSuslinCore h hD hE fun h1 => hn ((h.isGoodCl_gdM hD).scs h1).1
  exact ⟨hX.suslinTop h hD⟩

end Larger

end SetModel
