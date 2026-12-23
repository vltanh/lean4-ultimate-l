module

public import UltimateL.Basic.SetTheory.Sets

/-!
# Natural numbers of a model, transitive closures, and induction on membership

`ω` is the least set that contains `∅` and is closed under `x ↦ x ∪ {x}`. Recursion along `ω` and
replacement show that in a model of ZFC every set is an element of a transitive set, so that a model
of ZFC satisfies the laws of `IsZT`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section Z

variable [IsZ V]

/-- The successor `x ∪ {x}`. -/
noncomputable def succ (x : V) : V := x ∪ upair x x

@[simp] theorem mem_succ {x y : V} : y ∈ succ x ↔ y ∈ x ∨ y = x := by simp [succ]

@[defn] protected theorem DT.succ {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => succ (f c) := hf.union (hf.upair hf)

theorem succ_inj {x y : V} (h : succ x = succ y) : x = y := by
  rcases mem_succ.1 (h ▸ mem_succ.2 (.inr rfl) : x ∈ succ y) with h2 | h2
  · rcases mem_succ.1 (h ▸ mem_succ.2 (.inr rfl) : y ∈ succ x) with h3 | h3
    · exact (mem_asymm h2 h3).elim
    · exact h3.symm
  · exact h2

theorem succ_ne_empty (x : V) : succ x ≠ ∅ := nonempty_iff.2 ⟨x, mem_succ.2 (.inr rfl)⟩

/-- A set is inductive when it contains `∅` and is closed under successors. -/
def IsInductive (w : V) : Prop := ∅ ∈ w ∧ ∀ x, x ∈ w → succ x ∈ w

@[defn] protected theorem DP.isInductive {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsInductive (f c) :=
  DP.comp₁ (P := IsInductive)
    ((by prove_def : DP fun c : Fin 1 → V => ∅ ∈ c 0 ∧ ∀ x, x ∈ c 0 → succ x ∈ c 0).congr
      fun _ => Iff.rfl) hf

/-- The set of natural numbers. -/
noncomputable def omega : V :=
  sep (IsZ.infinity (V := V)).choose fun x => ∀ w : V, IsInductive w → x ∈ w

theorem exists_inductive : ∃ w : V, IsInductive w ∧ w = (IsZ.infinity (V := V)).choose := by
  obtain ⟨⟨e, he, hee⟩, hs⟩ := (IsZ.infinity (V := V)).choose_spec
  refine ⟨_, ⟨eq_empty_iff.2 hee ▸ he, fun x hx => ?_⟩, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hs x hx
  have : succ x = y := ext fun z => by simp [hyx]
  exact this ▸ hy

theorem mem_omega {x : V} : x ∈ (omega : V) ↔ ∀ w : V, IsInductive w → x ∈ w := by
  rw [omega, mem_sep, and_iff_right_iff_imp]
  obtain ⟨w, hw, h⟩ := exists_inductive (V := V)
  exact fun hx => h ▸ hx w hw

theorem empty_mem_omega : (∅ : V) ∈ (omega : V) := mem_omega.2 fun _ hw => hw.1

theorem succ_mem_omega {x : V} (h : x ∈ (omega : V)) : succ x ∈ (omega : V) :=
  mem_omega.2 fun w hw => hw.2 x (mem_omega.1 h w hw)

/-- Induction on the natural numbers of the model, for definable predicates. -/
theorem omega_induction {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0)) (h0 : P ∅)
    (hs : ∀ n, n ∈ (omega : V) → P n → P (succ n)) {n : V} (hn : n ∈ (omega : V)) : P n := by
  have hmem : ∀ z, z ∈ sep omega P ↔ z ∈ (omega : V) ∧ P z := fun z => mem_sep hP
  refine ((hmem n).1 (mem_omega.1 hn _ ⟨(hmem _).2 ⟨empty_mem_omega, h0⟩, fun x hx => ?_⟩)).2
  obtain ⟨h1, h2⟩ := (hmem x).1 hx
  exact (hmem _).2 ⟨succ_mem_omega h1, hs x h1 h2⟩

end Z

section Closure

variable [IsZFC V]

/-- `t` is the `n`th iterated union of `{x}`, as witnessed by a set `f` of pairs. -/
def IterUnion (x n t : V) : Prop :=
  ∃ f : V, opair n t ∈ f ∧ ∀ m u, opair m u ∈ f →
    (m = ∅ ∧ u = upair x x) ∨ ∃ k v, m = succ k ∧ opair k v ∈ f ∧ u = sUnion v

@[defn] protected theorem DP.iterUnion {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DP fun c => IterUnion (f c) (g c) (h c) :=
  DP.comp₃ (P := IterUnion) ((by prove_def : DP fun c : Fin 3 → V => ∃ f, opair (c 1) (c 2) ∈ f ∧
    ∀ m, ∀ u, opair m u ∈ f → (m = ∅ ∧ u = upair (c 0) (c 0)) ∨
      ∃ k, ∃ v, m = succ k ∧ opair k v ∈ f ∧ u = sUnion v).congr fun _ => Iff.rfl) hf hg hh

theorem iterUnion_zero (x : V) : IterUnion x ∅ (upair x x) := by
  refine ⟨upair (opair ∅ (upair x x)) (opair ∅ (upair x x)), by simp, fun m u h => .inl ?_⟩
  simpa using h

theorem IterUnion.succ {x n t : V} (h : IterUnion x n t) : IterUnion x (succ n) (sUnion t) := by
  obtain ⟨f, hf, hr⟩ := h
  refine ⟨f ∪ upair (opair (SetModel.succ n) (sUnion t)) (opair (SetModel.succ n) (sUnion t)),
    by simp, fun m u h => ?_⟩
  simp only [mem_union, mem_upair, or_self, opair_inj] at h ⊢
  rcases h with h | ⟨rfl, rfl⟩
  · rcases hr m u h with h | ⟨k, v, h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨k, v, h1, .inl h2, h3⟩
  · exact .inr ⟨n, t, rfl, .inl hf, rfl⟩

theorem IterUnion.unique {x n : V} (hn : n ∈ (omega : V)) :
    ∀ t t', IterUnion x n t → IterUnion x n t' → t = t' := by
  refine omega_induction (P := fun n => ∀ t t', IterUnion x n t → IterUnion x n t' → t = t')
    (by prove_def) ?_ ?_ hn
  · have key : ∀ t, IterUnion x ∅ t → t = upair x x := by
      rintro t ⟨f, hf, hr⟩
      rcases hr _ _ hf with h | ⟨k, v, h, -⟩
      · exact h.2
      · exact (succ_ne_empty k h.symm).elim
    exact fun t t' h h' => (key t h).trans (key t' h').symm
  · intro n _ ih
    have key : ∀ t, IterUnion x (SetModel.succ n) t → ∃ v, IterUnion x n v ∧ t = sUnion v := by
      rintro t ⟨f, hf, hr⟩
      rcases hr _ _ hf with h | ⟨k, v, h, hv, ht⟩
      · exact (succ_ne_empty n h.1).elim
      · obtain rfl := succ_inj h
        exact ⟨v, ⟨f, hv, hr⟩, ht⟩
    intro t t' h h'
    obtain ⟨v, hv, rfl⟩ := key t h
    obtain ⟨v', hv', rfl⟩ := key t' h'
    rw [ih v v' hv hv']

/-- In a model of ZFC every set is an element of a transitive set. -/
instance (priority := 100) IsZFC.isZT : IsZT V where
  trans x := by
    obtain ⟨b, hb⟩ := IsZFC.replacement (fun n t => IterUnion x n t) (by prove_def) omega
      fun n hn t t' => IterUnion.unique hn t t'
    refine ⟨sUnion b, mem_sUnion.2 ⟨upair x x, (hb _).2 ⟨∅, empty_mem_omega, iterUnion_zero x⟩,
      by simp⟩, fun y hy z hz => ?_⟩
    obtain ⟨t, ht, hyt⟩ := mem_sUnion.1 hy
    obtain ⟨n, hn, h⟩ := (hb _).1 ht
    exact mem_sUnion.2 ⟨sUnion t, (hb _).2 ⟨_, succ_mem_omega hn, h.succ⟩,
      mem_sUnion.2 ⟨y, hyt, hz⟩⟩

end Closure

section Induction

variable [IsZT V]

theorem exists_trans (x : V) : ∃ t : V, x ∈ t ∧ IsTrans t := IsZT.trans x

/-- Induction on membership, for definable predicates. -/
theorem mem_induction {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0))
    (h : ∀ x, (∀ y, y ∈ x → P y) → P x) (x : V) : P x := by
  by_contra hx
  obtain ⟨t, hxt, ht⟩ := exists_trans x
  have hmem : ∀ z, z ∈ sep t (fun z => ¬ P z) ↔ z ∈ t ∧ ¬ P z := fun z => mem_sep hP.not
  obtain ⟨y, hy, hmin⟩ := exists_disjoint (nonempty_iff.2 ⟨x, (hmem x).2 ⟨hxt, hx⟩⟩)
  obtain ⟨hyt, hPy⟩ := (hmem y).1 hy
  refine hPy (h y fun z hz => ?_)
  by_contra hPz
  exact hmin z hz ((hmem z).2 ⟨ht y hyt z hz, hPz⟩)

/-- `z` belongs to every transitive set that contains `x`: it is in the transitive closure of
`{x}`. -/
def InTC (z x : V) : Prop := ∀ t : V, IsTrans t → x ∈ t → z ∈ t

omit [IsZT V] in
@[defn] protected theorem DP.inTC {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => InTC (f c) (g c) :=
  DP.comp₂ (P := InTC)
    ((by prove_def : DP fun c : Fin 2 → V => ∀ t, IsTrans t → c 1 ∈ t → c 0 ∈ t).congr
      fun _ => Iff.rfl) hf hg

omit [IsZT V] in
theorem InTC.refl (x : V) : InTC x x := fun _ _ h => h

omit [IsZT V] in
theorem InTC.of_mem {z y x : V} (h : InTC z y) (hy : y ∈ x) : InTC z x :=
  fun t ht hx => h t ht (ht x hx y hy)

theorem inTC_iff {z x : V} : InTC z x ↔ z = x ∨ ∃ y, y ∈ x ∧ InTC z y := by
  constructor
  · intro h
    obtain ⟨T, hxT, hT⟩ := exists_trans x
    have hmem : ∀ w, w ∈ sep T (fun w => w = x ∨ ∃ y, y ∈ x ∧ InTC w y) ↔
        w ∈ T ∧ (w = x ∨ ∃ y, y ∈ x ∧ InTC w y) := fun w => mem_sep
    refine ((hmem z).1 (h _ (fun w hw v hv => ?_) ((hmem x).2 ⟨hxT, .inl rfl⟩))).2
    obtain ⟨hwT, hw⟩ := (hmem w).1 hw
    refine (hmem v).2 ⟨hT w hwT v hv, .inr ?_⟩
    rcases hw with rfl | ⟨y, hy, hwy⟩
    · exact ⟨v, hv, .refl v⟩
    · exact ⟨y, hy, fun t ht hyt => ht w (hwy t ht hyt) v hv⟩
  · rintro (rfl | ⟨y, hy, h⟩)
    · exact .refl z
    · exact h.of_mem hy

/-- Induction on the transitive closure, for definable predicates. -/
theorem inTC_induction {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0))
    (h : ∀ x, (∀ y, y ∈ x → ∀ z, InTC z y → P z) → P x) (x : V) : P x := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) :=
    fun hf => DP.comp₁ hP hf
  refine mem_induction (P := fun x => ∀ z, InTC z x → P z) (by prove_def) (fun x ih z hz => ?_) x x
    (.refl x)
  rcases inTC_iff.1 hz with rfl | ⟨y, hy, hzy⟩
  · exact h z ih
  · exact ih y hy z hzy

end Induction

end SetModel
