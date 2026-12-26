module

public import UltimateL.Basic.Suslin.CodeParts
public import UltimateL.Basic.Suslin.SuslinCoreDefs

/-!
# The largest class of Suslin sets

Let `δ` be an uncountable cardinal and `Λ` a class of sets of reals that is closed under projective operations, such that `SmallCodes δ Λ`: a node in a part of size less than `δ` of an infinitary code
codes a set in `Λ`, and unions of at most `δ` such sets are projections of trees on `ω × δ`.

* `LeQ S Q a b`, `LtQ S Q a b`: the two relations of the norm that is given by a set `Q` of nodes, which sends a real to the first node in `Q` that is true at it.
* `SmallCodes.isSus_fltU`, `SmallCodes.fltU_mem`: unions of sets that are given by small sets of literals.
* `SmallCodes.isSus_lgE`: a small family of norms, each given by a small set of nodes, is coded by a set of reals such that this set and its complement are projections of trees on `ω × δ`.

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
    have e1 : (∃ i, i ∈ upair (∅ : V) ∅ ∧ (∀ t k, t ∈ (num 5 : V) → k ∈ l → False → Tru S (cmR t w) k) ∧ ∀ t k, t ∈ (num 5 : V) → k ∈ l → t = num 0 ∧ k ∈ M → ¬ Tru S (cmR t w) k) ↔ ¬ TrQ S M (evn w) := by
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

end SetModel
