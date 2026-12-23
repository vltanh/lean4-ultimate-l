module

public import UltimateL.Basic.SetTheory.Recursion

/-!
# Ordinals, ranks and the cumulative hierarchy of a model

An ordinal is a transitive set of transitive sets. The file proves that the ordinals are linearly
ordered by membership, defines the rank `rk x` and the levels `Vs α` of the cumulative hierarchy in a
model of ZFC, and derives the collection schema (`exists_collection`).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Defs

/-- `x` is an ordinal: a transitive set of transitive sets. -/
def IsOrd (x : V) : Prop := IsTrans x ∧ ∀ y, y ∈ x → IsTrans y

@[defn] protected theorem DP.isOrd {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsOrd (f c) :=
  DP.comp₁ (P := IsOrd) ((by prove_def : DP fun c : Fin 1 → V => IsTrans (c 0) ∧
    ∀ y, y ∈ c 0 → IsTrans y).congr fun _ => Iff.rfl) hf

theorem IsOrd.mem {α β : V} (hα : IsOrd α) (h : β ∈ α) : IsOrd β :=
  ⟨hα.2 β h, fun γ hγ => hα.2 γ (hα.1 β h γ hγ)⟩

theorem IsOrd.trans {α β γ : V} (hα : IsOrd α) (h : γ ∈ β) (h' : β ∈ α) : γ ∈ α := hα.1 β h' γ h

end Defs

section Z

variable [IsZ V]

theorem isOrd_empty : IsOrd (∅ : V) :=
  ⟨fun y hy => (notMem_empty y hy).elim, fun y hy => (notMem_empty y hy).elim⟩

theorem IsOrd.succ {α : V} (hα : IsOrd α) : IsOrd (succ α) := by
  refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
  · rcases mem_succ.1 hy with h | rfl
    · exact mem_succ.2 (.inl (hα.trans hz h))
    · exact mem_succ.2 (.inl hz)
  · rcases mem_succ.1 hy with h | rfl
    · exact hα.2 y h
    · exact hα.1

/-- The union of a set of ordinals is an ordinal. -/
theorem isOrd_sUnion {x : V} (h : ∀ α, α ∈ x → IsOrd α) : IsOrd (sUnion x) := by
  refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
  · obtain ⟨α, hα, hyα⟩ := mem_sUnion.1 hy
    exact mem_sUnion.2 ⟨α, hα, (h α hα).trans hz hyα⟩
  · obtain ⟨α, hα, hyα⟩ := mem_sUnion.1 hy
    exact (h α hα).2 y hyα

/-- A definable property of some element of a set holds of an element with no smaller one. -/
theorem exists_minimal {x : V} {P : V → Prop} (h : ∃ y, y ∈ x ∧ P y)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    ∃ y, y ∈ x ∧ P y ∧ ∀ z, z ∈ y → z ∈ x → ¬ P z := by
  have hmem : ∀ z, z ∈ sep x P ↔ z ∈ x ∧ P z := fun z => mem_sep hP
  obtain ⟨y, hy, hP'⟩ := h
  obtain ⟨m, hm, hmin⟩ := exists_disjoint (nonempty_iff.2 ⟨y, (hmem y).2 ⟨hy, hP'⟩⟩)
  exact ⟨m, ((hmem m).1 hm).1, ((hmem m).1 hm).2, fun z hz hzx hPz =>
    hmin z hz ((hmem z).2 ⟨hzx, hPz⟩)⟩

/-- Every definable class that contains an ordinal has a least one. -/
theorem IsOrd.exists_least {α : V} {P : V → Prop} (hα : IsOrd α) (h : P α)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    ∃ β, IsOrd β ∧ P β ∧ ∀ γ, γ ∈ β → ¬ P γ := by
  obtain ⟨β, hβ, h1, h2⟩ := exists_minimal (x := SetModel.succ α) ⟨α, mem_succ.2 (.inr rfl), h⟩ hP
  exact ⟨β, hα.succ.mem hβ, h1, fun γ hγ => h2 γ hγ (hα.succ.trans hγ hβ)⟩

/-- The ordinals are linearly ordered by membership. -/
theorem IsOrd.trichotomy {α β : V} (hα : IsOrd α) (hβ : IsOrd β) : α ∈ β ∨ α = β ∨ β ∈ α := by
  by_contra hcon
  obtain ⟨a, ha, ⟨b, hb, hab⟩, h1⟩ := hα.exists_least
    (P := fun a => ∃ b, IsOrd b ∧ ¬ (a ∈ b ∨ a = b ∨ b ∈ a)) ⟨β, hβ, hcon⟩
  obtain ⟨c, hc, hac, h2⟩ := hb.exists_least (P := fun b => ¬ (a ∈ b ∨ a = b ∨ b ∈ a)) hab
  push Not at h1 h2
  refine hac (.inr (.inl (ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)))
  · rcases h1 z hz c hc with h | rfl | h
    · exact h
    · exact (hac (.inr (.inr hz))).elim
    · exact (hac (.inr (.inr (ha.trans h hz)))).elim
  · rcases h2 z hz with h | rfl | h
    · exact (hac (.inl (hc.trans h hz))).elim
    · exact (hac (.inl hz)).elim
    · exact h

theorem IsOrd.mem_or_subset {α β : V} (hα : IsOrd α) (hβ : IsOrd β) : α ∈ β ∨ β ⊆ α := by
  rcases hα.trichotomy hβ with h | rfl | h
  · exact .inl h
  · exact .inr (Subset.refl _)
  · exact .inr (hα.1 β h)

/-- An ordinal that is a proper subset of another is an element of it. -/
theorem IsOrd.mem_of_subset {α β : V} (hα : IsOrd α) (hβ : IsOrd β) (h : α ⊆ β) (hne : α ≠ β) :
    α ∈ β := by
  rcases hα.trichotomy hβ with h' | h' | h'
  · exact h'
  · exact (hne h').elim
  · exact (mem_irrefl β (h β h')).elim

theorem IsOrd.subset_iff {α β : V} (hα : IsOrd α) (hβ : IsOrd β) : α ⊆ β ↔ α ∈ β ∨ α = β := by
  refine ⟨fun h => ?_, ?_⟩
  · by_cases h' : α = β
    · exact .inr h'
    · exact .inl (hα.mem_of_subset hβ h h')
  · rintro (h | rfl)
    · exact hβ.1 α h
    · exact Subset.refl _

theorem IsOrd.mem_of_subset_of_mem {α β γ : V} (hα : IsOrd α) (hγ : IsOrd γ) (h : α ⊆ β) (hβ : β ∈ γ) :
    α ∈ γ := by
  rcases (hα.subset_iff (hγ.mem hβ)).1 h with h | rfl
  · exact hγ.trans h hβ
  · exact hβ

theorem IsOrd.mem_succ_iff {α β : V} (hα : IsOrd α) (hβ : IsOrd β) : α ∈ SetModel.succ β ↔ α ⊆ β := by
  rw [mem_succ, hα.subset_iff hβ]

theorem IsOrd.not_mem_iff {α β : V} (hα : IsOrd α) (hβ : IsOrd β) : α ∉ β ↔ β ⊆ α :=
  ⟨fun h => (hα.mem_or_subset hβ).resolve_left h, fun h h' => mem_irrefl α (h α h')⟩

/-- Induction on ordinals, for definable predicates. -/
theorem IsOrd.induction {P : V → Prop} (h : ∀ α, IsOrd α → (∀ β, β ∈ α → P β) → P α) {α : V}
    (hα : IsOrd α) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : P α := by
  by_contra hcon
  obtain ⟨β, hβ, h1, h2⟩ := hα.exists_least (P := fun a => ¬ P a) hcon hP.not
  exact h1 (h β hβ fun γ hγ => not_not.1 (h2 γ hγ))

theorem isOrd_of_mem_omega {n : V} (hn : n ∈ (omega : V)) : IsOrd n :=
  omega_induction (P := IsOrd) (by prove_def) isOrd_empty (fun _ _ h => h.succ) hn

theorem isOrd_omega : IsOrd (omega : V) := by
  refine ⟨fun y hy => ?_, fun y hy => (isOrd_of_mem_omega hy).1⟩
  refine omega_induction (P := fun y => y ⊆ omega) (by prove_def)
    (fun z hz => (notMem_empty z hz).elim) (fun n hn ih z hz => ?_) hy
  rcases mem_succ.1 hz with h | rfl
  · exact ih z h
  · exact hn

/-- A limit ordinal: nonempty and without a largest element. -/
def IsLim (α : V) : Prop := IsOrd α ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → SetModel.succ β ∈ α

@[defn] protected theorem DP.isLim {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsLim (f c) :=
  DP.comp₁ (P := IsLim) ((by prove_def : DP fun c : Fin 1 → V => IsOrd (c 0) ∧
    (∃ β, β ∈ c 0) ∧ ∀ β, β ∈ c 0 → SetModel.succ β ∈ c 0).congr fun _ => Iff.rfl) hf

theorem isLim_omega : IsLim (omega : V) :=
  ⟨isOrd_omega, ⟨∅, empty_mem_omega⟩, fun _ => succ_mem_omega⟩

theorem IsOrd.cases {α : V} (hα : IsOrd α) :
    α = ∅ ∨ (∃ β, IsOrd β ∧ α = SetModel.succ β) ∨ IsLim α := by
  by_cases h0 : α = ∅
  · exact .inl h0
  by_cases h : ∃ β, β ∈ α ∧ SetModel.succ β ∉ α
  · obtain ⟨β, hβ, h⟩ := h
    have hβ' := hα.mem hβ
    refine .inr (.inl ⟨β, hβ', ?_⟩)
    refine Subset.antisymm ((hβ'.succ.not_mem_iff hα).1 h) fun z hz => ?_
    rcases mem_succ.1 hz with h | rfl
    · exact hα.trans h hβ
    · exact hβ
  · push Not at h
    exact .inr (.inr ⟨hα, nonempty_iff.1 h0, h⟩)

end Z

/-! ### Rank and the cumulative hierarchy -/

section ZFC

variable [IsZFC V]

/-- The union of the `F y` for `y ∈ x`. -/
noncomputable def bigU (x : V) (F : V → V) : V := sUnion (repl x F)

@[defn] protected theorem DT.bigU {f : (Fin n → V) → V} {F : (Fin n → V) → V → V} (hf : DT f)
    (hF : DT fun c : Fin (n + 1) → V => F (Fin.init c) (c (Fin.last n))) :
    DT fun c => bigU (f c) (F c) := (DT.repl hf hF).sUnion

theorem mem_bigU {x z : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    z ∈ bigU x F ↔ ∃ y, y ∈ x ∧ z ∈ F y := by
  rw [bigU, mem_sUnion]
  constructor
  · rintro ⟨w, hw, hz⟩
    obtain ⟨y, hy, rfl⟩ := (mem_repl hF).1 hw
    exact ⟨y, hy, hz⟩
  · rintro ⟨y, hy, hz⟩; exact ⟨F y, mem_repl_of_mem hy hF, hz⟩

/-- Recursion on membership from the restriction to `x` of the operation being defined, given as a
function applied to the elements of `x`. -/
theorem bigU_congr {x : V} {F F' : V → V} (h : ∀ y, y ∈ x → F y = F' y)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def)
    (hF' : DT fun c : Fin 1 → V => F' (c 0) := by prove_def) : bigU x F = bigU x F' :=
  ext fun z => by
    rw [mem_bigU hF, mem_bigU hF']
    exact exists_congr fun y => and_congr_right fun hy => by rw [h y hy]

/-- The rank of a set: the least ordinal above the ranks of its elements. -/
noncomputable def rk (x : V) : V := recV (fun x g => bigU x fun y => succ (app g y)) x

@[defn] protected theorem DT.rk {f : (Fin n → V) → V} (hf : DT f) : DT fun c => rk (f c) :=
  DT.recV (H := fun _ x g => bigU x fun y => succ (app g y)) (by prove_def) hf

theorem rk_eq (x : V) : rk x = bigU x fun y => succ (rk y) := by
  have h := recV_eq (H := fun x g : V => bigU x fun y => succ (app g y)) x
  refine h.trans (bigU_congr fun y hy => ?_)
  rw [app_lam hy]; rfl

theorem mem_rk {x α : V} : α ∈ rk x ↔ ∃ y, y ∈ x ∧ α ∈ succ (rk y) := by
  rw [rk_eq, mem_bigU]

theorem isOrd_rk (x : V) : IsOrd (rk x) := by
  refine mem_induction (P := fun x => IsOrd (rk x)) (by prove_def) (fun x ih => ?_) x
  rw [rk_eq, bigU]
  refine isOrd_sUnion fun α hα => ?_
  obtain ⟨y, hy, rfl⟩ := (mem_repl).1 hα
  exact (ih y hy).succ

theorem rk_mem {x y : V} (h : y ∈ x) : rk y ∈ rk x := mem_rk.2 ⟨y, h, mem_succ.2 (.inr rfl)⟩

theorem rk_subset {x α : V} (hα : IsOrd α) (h : ∀ y, y ∈ x → rk y ∈ α) : rk x ⊆ α := by
  intro β hβ
  obtain ⟨y, hy, hβ⟩ := mem_rk.1 hβ
  rcases mem_succ.1 hβ with h' | rfl
  · exact hα.trans h' (h y hy)
  · exact h y hy

theorem rk_mono {x y : V} (h : x ⊆ y) : rk x ⊆ rk y :=
  rk_subset (isOrd_rk y) fun z hz => rk_mem (h z hz)

theorem rk_ord {α : V} (hα : IsOrd α) : rk α = α := by
  refine IsOrd.induction (P := fun α => rk α = α) (fun α hα ih => ?_) hα
  refine Subset.antisymm (rk_subset hα fun y hy => by rwa [ih y hy]) fun β hβ => ?_
  rw [← ih β hβ]; exact rk_mem hβ

/-- The level `V_α` of the cumulative hierarchy. -/
noncomputable def Vs (α : V) : V := recV (fun α g => bigU α fun β => power (app g β)) α

@[defn] protected theorem DT.Vs {f : (Fin n → V) → V} (hf : DT f) : DT fun c => Vs (f c) :=
  DT.recV (H := fun _ α g => bigU α fun β => power (app g β)) (by prove_def) hf

theorem mem_Vs' {α x : V} : x ∈ Vs α ↔ ∃ β, β ∈ α ∧ x ⊆ Vs β := by
  have h := recV_eq (H := fun α g : V => bigU α fun β => power (app g β)) α
  rw [Vs, h, mem_bigU]
  refine exists_congr fun β => and_congr_right fun hβ => ?_
  rw [app_lam hβ, mem_power]; rfl

/-- `V_α` consists of the sets of rank below `α`. -/
theorem mem_Vs {α x : V} (hα : IsOrd α) : x ∈ Vs α ↔ rk x ∈ α := by
  refine IsOrd.induction (P := fun α => ∀ x : V, x ∈ Vs α ↔ rk x ∈ α) (fun α hα ih x => ?_) hα
    (by prove_def) x
  rw [mem_Vs']
  constructor
  · rintro ⟨β, hβ, h⟩
    have h1 : rk x ⊆ β := rk_subset (hα.mem hβ) fun y hy => (ih β hβ y).1 (h y hy)
    rcases ((isOrd_rk x).subset_iff (hα.mem hβ)).1 h1 with h2 | h2
    · exact hα.trans h2 hβ
    · exact h2 ▸ hβ
  · intro h
    exact ⟨rk x, h, fun y hy => (ih _ h y).2 (rk_mem hy)⟩

theorem mem_Vs_succ_rk (x : V) : x ∈ Vs (succ (rk x)) :=
  (mem_Vs (isOrd_rk x).succ).2 (mem_succ.2 (.inr rfl))

theorem isTrans_Vs {α : V} (hα : IsOrd α) : IsTrans (Vs α) := fun _ hy _ hz =>
  (mem_Vs hα).2 (hα.trans (rk_mem hz) ((mem_Vs hα).1 hy))

theorem Vs_mono {α β : V} (hα : IsOrd α) (hβ : IsOrd β) (h : α ⊆ β) : Vs α ⊆ Vs β := fun _ hx =>
  (mem_Vs hβ).2 (h _ ((mem_Vs hα).1 hx))

theorem Vs_succ {α : V} (hα : IsOrd α) : Vs (succ α) = power (Vs α) := ext fun x => by
  rw [mem_Vs hα.succ, (isOrd_rk x).mem_succ_iff hα, mem_power]
  exact ⟨fun h y hy => (mem_Vs hα).2 (h _ (rk_mem hy)),
    fun h => rk_subset hα fun y hy => (mem_Vs hα).1 (h y hy)⟩

/-- **Collection.** If every element of `a` is related to some set, then a set contains, for every
element of `a`, a set that it is related to. -/
theorem exists_collection {F : V → V → Prop} (a : V) (h : ∀ x, x ∈ a → ∃ y, F x y)
    (hF : DP fun c : Fin 2 → V => F (c 0) (c 1) := by prove_def) :
    ∃ b : V, ∀ x, x ∈ a → ∃ y, y ∈ b ∧ F x y := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => F (f c) (g c) :=
    fun hf hg => DP.comp₂ hF hf hg
  obtain ⟨A, hA⟩ := IsZFC.replacement (fun x α => IsOrd α ∧ (∃ y, rk y = α ∧ F x y) ∧
    ∀ β, β ∈ α → ¬ ∃ y, rk y = β ∧ F x y) (by prove_def) a (by
      rintro x - α β ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
      rcases h1.trichotomy h4 with h | h | h
      · exact (h6 α h h2).elim
      · exact h
      · exact (h3 β h h5).elim)
  refine ⟨Vs (succ (sUnion A)), fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := h x hx
  obtain ⟨α, hα, ⟨z, rfl, hz⟩, h1⟩ := (isOrd_rk y).exists_least
    (P := fun α => ∃ y, rk y = α ∧ F x y) ⟨y, rfl, hy⟩
  have hO : IsOrd (sUnion A) := isOrd_sUnion fun β hβ => by
    obtain ⟨_, -, h, -⟩ := (hA β).1 hβ; exact h
  refine ⟨z, (mem_Vs hO.succ).2 (((isOrd_rk z).mem_succ_iff hO).2 fun β hβ => ?_), hz⟩
  exact mem_sUnion.2 ⟨rk z, (hA _).2 ⟨x, hx, hα, ⟨z, rfl, hz⟩, h1⟩, hβ⟩

/-- No set contains every ordinal. -/
theorem rk_notMem (A : V) : rk A ∉ A := fun h => by
  have := rk_mem h
  rw [rk_ord (isOrd_rk A)] at this
  exact mem_irrefl _ this

end ZFC

end SetModel
