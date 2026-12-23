module

public import UltimateL.Basic.SetTheory.Axioms

/-!
# Sets, pairs, relations and functions in a model of Zermelo set theory

Operations on the elements of a model `V` of `ZT`: subsets, unordered and ordered pairs, unions,
power sets, separation, products, domains, ranges, functions and their values. Each operation comes
with its membership rule and with a rule for the tactic `prove_def`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

instance instHasSubset : HasSubset V := ⟨fun x y => ∀ z, z ∈ x → z ∈ y⟩

theorem subset_def {x y : V} : x ⊆ y ↔ ∀ z, z ∈ x → z ∈ y := Iff.rfl

theorem Subset.refl (x : V) : x ⊆ x := fun _ h => h

theorem Subset.trans {x y z : V} (h : x ⊆ y) (h' : y ⊆ z) : x ⊆ z := fun w hw => h' w (h w hw)

@[defn] protected theorem DP.subset {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => f c ⊆ g c :=
  DP.comp₂ (P := fun x y => x ⊆ y)
    ((by prove_def : DP fun c : Fin 2 → V => ∀ z, z ∈ c 0 → z ∈ c 1).congr fun _ => Iff.rfl) hf hg

/-- A definable predicate stays definable when its first variables are fixed. -/
theorem DP.fix {n : ℕ} {P : (Fin n → V) → V → Prop}
    (hP : DP fun c : Fin (n + 1) → V => P (Fin.init c) (c (Fin.last n))) (a : Fin n → V) :
    DP fun c : Fin 1 → V => P a (c 0) := by
  have h := hP.subst (n := 1) (t := Fin.snoc (fun i _ => a i) fun c => c 0) fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using DT.var 0
    · simpa using DT.const (a j)
  refine h.congr fun c => ?_
  have h1 : (Fin.init fun i => (Fin.snoc (fun i _ => a i) (fun c => c 0) :
      Fin (n + 1) → (Fin 1 → V) → V) i c) = a := by ext i; simp [Fin.init]
  rw [h1]; simp

variable [IsZ V]

theorem ext {x y : V} (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := IsZ.ext x y h

theorem Subset.antisymm {x y : V} (h : x ⊆ y) (h' : y ⊆ x) : x = y :=
  ext fun z => ⟨h z, h' z⟩

/-! ### Separation -/

open Classical in
/-- The set of the elements of `a` that satisfy `P`, when `P` is definable. -/
noncomputable def sep (a : V) (P : V → Prop) : V :=
  if h : DP fun c : Fin 1 → V => P (c 0) then (IsZ.sep P h a).choose else a

theorem mem_sep {a x : V} {P : V → Prop}
    (h : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : x ∈ sep a P ↔ x ∈ a ∧ P x := by
  rw [sep, dite_eq_left h]; exact (IsZ.sep P h a).choose_spec x

/-- A function of the variables is definable when membership in its values is. -/
theorem DT.of_mem {n : ℕ} {f : (Fin n → V) → V}
    (h : DP fun c : Fin (n + 1) → V => c (Fin.last n) ∈ f (Fin.init c)) : DT f := by
  refine DT.of_graph ?_
  have h2 : DP fun c : Fin (n + 1 + 1) → V =>
      c (Fin.last (n + 1)) ∈ f (Fin.init (Fin.init c)) := by
    refine (h.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n + 1)))).congr
      fun c => ?_
    have h3 : Fin.init (c ∘ Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n + 1))) =
        Fin.init (Fin.init c) := by ext i; simp [Fin.init]
    rw [h3]; simp
  have h4 : DP fun c : Fin (n + 1) → V => ∀ z, z ∈ c (Fin.last n) ↔ z ∈ f (Fin.init c) :=
    DP.all (P := fun c z => z ∈ c (Fin.last n) ↔ z ∈ f (Fin.init c))
      ((DP.mem (DT.var _) (DT.init_var _)).iff h2)
  exact h4.congr fun c => ⟨fun e z => by rw [e], fun e => ext e⟩

@[defn] protected theorem DT.sep {n : ℕ} {f : (Fin n → V) → V} {P : (Fin n → V) → V → Prop} (hf : DT f)
    (hP : DP fun c : Fin (n + 1) → V => P (Fin.init c) (c (Fin.last n))) :
    DT fun c => sep (f c) (P c) := by
  refine DT.of_mem ?_
  have hf' : DT fun c : Fin (n + 1) → V => f (Fin.init c) :=
    hf.preimage_comp (Option.map Fin.castSucc)
  exact ((DP.mem (DT.var (Fin.last n)) hf').and hP).congr fun c => mem_sep (hP.fix _)

/-- An operation of one variable is definable when membership in its values is. -/
theorem DT.op₁ {n : ℕ} {F : V → V} {f : (Fin n → V) → V}
    (h : DP fun c : Fin 2 → V => c 1 ∈ F (c 0)) (hf : DT f) : DT fun c => F (f c) :=
  Set.DefinableFun.comp (g := fun c (_ : Fin 1) => f c) (fun _ => hf)
    (DT.of_mem (f := fun c : Fin 1 → V => F (c 0)) h)

/-- An operation of two variables is definable when membership in its values is. -/
theorem DT.op₂ {n : ℕ} {F : V → V → V} {f g : (Fin n → V) → V}
    (h : DP fun c : Fin 3 → V => c 2 ∈ F (c 0) (c 1)) (hf : DT f) (hg : DT g) :
    DT fun c => F (f c) (g c) :=
  Set.DefinableFun.comp (g := fun c => ![f c, g c])
    (fun i => by fin_cases i <;> [exact hf; exact hg])
    (DT.of_mem (f := fun c : Fin 2 → V => F (c 0) (c 1)) h)

/-! ### Basic operations -/

noncomputable instance instEmptyCollection : EmptyCollection V :=
  ⟨(IsZ.infinity (V := V)).choose_spec.1.choose⟩

@[simp] theorem notMem_empty (x : V) : x ∉ (∅ : V) :=
  (IsZ.infinity (V := V)).choose_spec.1.choose_spec.2 x

theorem eq_empty_iff {x : V} : x = ∅ ↔ ∀ z, z ∉ x :=
  ⟨fun h z => h ▸ notMem_empty z, fun h => ext fun z => by simp [h z]⟩

theorem nonempty_iff {x : V} : x ≠ ∅ ↔ ∃ z, z ∈ x := by simp [eq_empty_iff]

/-- The unordered pair. -/
noncomputable def upair (x y : V) : V := (IsZ.pair x y).choose

@[simp] theorem mem_upair {x y z : V} : z ∈ upair x y ↔ z = x ∨ z = y :=
  (IsZ.pair x y).choose_spec z

/-- The union of the elements of `x`. -/
noncomputable def sUnion (x : V) : V := (IsZ.union x).choose

@[simp] theorem mem_sUnion {x z : V} : z ∈ sUnion x ↔ ∃ y, y ∈ x ∧ z ∈ y :=
  (IsZ.union x).choose_spec z

/-- The power set. -/
noncomputable def power (x : V) : V := (IsZ.power x).choose

@[simp] theorem mem_power {x y : V} : y ∈ power x ↔ y ⊆ x := (IsZ.power x).choose_spec y

noncomputable instance instUnion : Union V := ⟨fun x y => sUnion (upair x y)⟩

@[simp] theorem mem_union {x y z : V} : z ∈ x ∪ y ↔ z ∈ x ∨ z ∈ y := by
  change z ∈ sUnion (upair x y) ↔ _
  simp

noncomputable instance instInter : Inter V := ⟨fun x y => sep x (· ∈ y)⟩

@[simp] theorem mem_inter {x y z : V} : z ∈ x ∩ y ↔ z ∈ x ∧ z ∈ y := mem_sep (P := (· ∈ y))

noncomputable instance instSDiff : SDiff V := ⟨fun x y => sep x (· ∉ y)⟩

@[simp] theorem mem_sdiff {x y z : V} : z ∈ x \ y ↔ z ∈ x ∧ z ∉ y := mem_sep (P := (· ∉ y))

section Defn

variable {n : ℕ} {f g : (Fin n → V) → V}

@[defn] protected theorem DT.upair (hf : DT f) (hg : DT g) : DT fun c => upair (f c) (g c) :=
  DT.op₂ ((by prove_def : DP fun c : Fin 3 → V => c 2 = c 0 ∨ c 2 = c 1).congr
    fun _ => mem_upair) hf hg

@[defn] protected theorem DT.sUnion (hf : DT f) : DT fun c => sUnion (f c) :=
  DT.op₁ ((by prove_def : DP fun c : Fin 2 → V => ∃ y, y ∈ c 0 ∧ c 1 ∈ y).congr
    fun _ => mem_sUnion) hf

@[defn] protected theorem DT.power (hf : DT f) : DT fun c => power (f c) :=
  DT.op₁ ((by prove_def : DP fun c : Fin 2 → V => c 1 ⊆ c 0).congr fun _ => mem_power) hf

@[defn] protected theorem DT.union (hf : DT f) (hg : DT g) : DT fun c => f c ∪ g c :=
  DT.op₂ (F := (· ∪ ·)) ((by prove_def : DP fun c : Fin 3 → V => c 2 ∈ c 0 ∨ c 2 ∈ c 1).congr
    fun _ => mem_union) hf hg

@[defn] protected theorem DT.inter (hf : DT f) (hg : DT g) : DT fun c => f c ∩ g c :=
  DT.op₂ (F := (· ∩ ·)) ((by prove_def : DP fun c : Fin 3 → V => c 2 ∈ c 0 ∧ c 2 ∈ c 1).congr
    fun _ => mem_inter) hf hg

@[defn] protected theorem DT.sdiff (hf : DT f) (hg : DT g) : DT fun c => f c \ g c :=
  DT.op₂ (F := (· \ ·)) ((by prove_def : DP fun c : Fin 3 → V => c 2 ∈ c 0 ∧ c 2 ∉ c 1).congr
    fun _ => mem_sdiff) hf hg

end Defn

/-! ### Foundation and transitive sets -/

theorem exists_disjoint {x : V} (h : x ≠ ∅) : ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x :=
  IsZ.foundation x (nonempty_iff.1 h)

/-- A set is transitive when it contains the elements of its elements. -/
def IsTrans (t : V) : Prop := ∀ y, y ∈ t → y ⊆ t

omit [IsZ V] in
@[defn] protected theorem DP.isTrans {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsTrans (f c) :=
  DP.comp₁ (P := IsTrans)
    ((by prove_def : DP fun c : Fin 1 → V => ∀ y, y ∈ c 0 → y ⊆ c 0).congr fun _ => Iff.rfl) hf

theorem mem_asymm {x y : V} (h : x ∈ y) : y ∉ x := by
  intro h'
  obtain ⟨z, hz, hmin⟩ := exists_disjoint (nonempty_iff.2 ⟨x, mem_upair.2 (.inl rfl)⟩ :
    upair x y ≠ ∅)
  rcases mem_upair.1 hz with rfl | rfl
  · exact hmin y h' (mem_upair.2 (.inr rfl))
  · exact hmin x h (mem_upair.2 (.inl rfl))

theorem mem_irrefl (x : V) : x ∉ x := fun h => mem_asymm h h

/-! ### Ordered pairs, products and functions -/

/-- The ordered pair of Kuratowski. -/
noncomputable def opair (x y : V) : V := upair (upair x x) (upair x y)

@[defn] protected theorem DT.opair {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => opair (f c) (g c) := (hf.upair hf).upair (hf.upair hg)

theorem upair_eq_iff {a b c d : V} :
    upair a b = upair c d ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  constructor
  · intro h
    have key : ∀ z, (z = a ∨ z = b) ↔ (z = c ∨ z = d) := fun z => by
      rw [← mem_upair, ← mem_upair, h]
    have h1 := (key a).1 (.inl rfl); have h2 := (key b).1 (.inr rfl)
    have h3 := (key c).2 (.inl rfl); have h4 := (key d).2 (.inr rfl)
    grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact ext fun z => by simp [or_comm]

@[simp] theorem opair_inj {a b c d : V} : opair a b = opair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    simp only [opair, upair_eq_iff] at h
    grind
  · rintro ⟨rfl, rfl⟩; rfl

/-- The product of two sets. -/
noncomputable def prod (x y : V) : V :=
  sep (power (power (x ∪ y))) fun p => ∃ a, ∃ b, a ∈ x ∧ b ∈ y ∧ p = opair a b

theorem mem_prod {x y p : V} : p ∈ prod x y ↔ ∃ a b, a ∈ x ∧ b ∈ y ∧ p = opair a b := by
  rw [prod, mem_sep, and_iff_right_iff_imp]
  rintro ⟨a, b, ha, hb, rfl⟩
  rw [opair, mem_power]
  intro z hz
  rw [mem_power]
  intro w hw
  rcases mem_upair.1 hz with rfl | rfl <;> rcases mem_upair.1 hw with rfl | rfl <;>
    simp [ha, hb]

@[simp] theorem opair_mem_prod {x y a b : V} : opair a b ∈ prod x y ↔ a ∈ x ∧ b ∈ y := by
  rw [mem_prod]
  constructor
  · rintro ⟨a', b', ha, hb, h⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩; exact ⟨a, b, ha, hb, rfl⟩

@[defn] protected theorem DT.prod {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => prod (f c) (g c) :=
  DT.op₂ ((by prove_def : DP fun c : Fin 3 → V =>
    ∃ a, ∃ b, a ∈ c 0 ∧ b ∈ c 1 ∧ c 2 = opair a b).congr fun _ => mem_prod) hf hg

theorem mem_sUnion_sUnion_left {r a b : V} (h : opair a b ∈ r) : a ∈ sUnion (sUnion r) :=
  mem_sUnion.2 ⟨upair a b, mem_sUnion.2 ⟨_, h, mem_upair.2 (.inr rfl)⟩, mem_upair.2 (.inl rfl)⟩

theorem mem_sUnion_sUnion_right {r a b : V} (h : opair a b ∈ r) : b ∈ sUnion (sUnion r) :=
  mem_sUnion.2 ⟨upair a b, mem_sUnion.2 ⟨_, h, mem_upair.2 (.inr rfl)⟩, mem_upair.2 (.inr rfl)⟩

/-- The domain of a relation. -/
noncomputable def dom (r : V) : V := sep (sUnion (sUnion r)) fun a => ∃ b, opair a b ∈ r

@[simp] theorem mem_dom {r a : V} : a ∈ dom r ↔ ∃ b, opair a b ∈ r := by
  rw [dom, mem_sep, and_iff_right_iff_imp]
  rintro ⟨b, hb⟩; exact mem_sUnion_sUnion_left hb

/-- The range of a relation. -/
noncomputable def ran (r : V) : V := sep (sUnion (sUnion r)) fun b => ∃ a, opair a b ∈ r

@[simp] theorem mem_ran {r b : V} : b ∈ ran r ↔ ∃ a, opair a b ∈ r := by
  rw [ran, mem_sep, and_iff_right_iff_imp]
  rintro ⟨a, ha⟩; exact mem_sUnion_sUnion_right ha

@[defn] protected theorem DT.dom {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => dom (f c) :=
  DT.op₁ ((by prove_def : DP fun c : Fin 2 → V => ∃ b, opair (c 1) b ∈ c 0).congr
    fun _ => mem_dom) hf

@[defn] protected theorem DT.ran {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DT fun c => ran (f c) :=
  DT.op₁ ((by prove_def : DP fun c : Fin 2 → V => ∃ a, opair a (c 1) ∈ c 0).congr
    fun _ => mem_ran) hf

/-- The value at `x` of the function `f`: the union of all `y` with `⟨x, y⟩ ∈ f`. -/
noncomputable def app (f x : V) : V := sUnion (sep (ran f) fun y => opair x y ∈ f)

@[defn] protected theorem DT.app {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => app (f c) (g c) :=
  DT.op₂ (F := app) ((by prove_def : DP fun c : Fin 3 → V =>
    ∃ y, (y ∈ ran (c 0) ∧ opair (c 1) y ∈ c 0) ∧ c 2 ∈ y).congr fun c => by
      simp only [app, mem_sUnion]
      exact exists_congr fun y => and_congr_left fun _ => mem_sep) hf hg

/-- `f` is a function from `x` to `y`. -/
def IsFunc (f x y : V) : Prop :=
  f ⊆ prod x y ∧ ∀ a, a ∈ x → ∃ b, opair a b ∈ f ∧ ∀ b', opair a b' ∈ f → b' = b

@[defn] protected theorem DP.isFunc {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsFunc (f c) (g c) (h c) :=
  DP.comp₃ (P := IsFunc) ((by prove_def : DP fun c : Fin 3 → V => c 0 ⊆ prod (c 1) (c 2) ∧
    ∀ a, a ∈ c 1 → ∃ b, opair a b ∈ c 0 ∧ ∀ b', opair a b' ∈ c 0 → b' = b).congr
      fun _ => Iff.rfl) hf hg hh

namespace IsFunc

variable {f x y a b : V}

theorem opair_mem_iff (hf : IsFunc f x y) (ha : a ∈ x) : opair a b ∈ f ↔ b = app f a := by
  obtain ⟨b₀, hb₀, huniq⟩ := hf.2 a ha
  have hmem : ∀ z, z ∈ sep (ran f) (fun y => opair a y ∈ f) ↔ z = b₀ := fun z => by
    rw [mem_sep]
    exact ⟨fun h => huniq z h.2, fun h => h ▸ ⟨mem_ran.2 ⟨a, hb₀⟩, hb₀⟩⟩
  have happ : app f a = b₀ := ext fun z => by simp [app, hmem]
  rw [happ]; exact ⟨huniq b, fun h => h ▸ hb₀⟩

theorem opair_app_mem (hf : IsFunc f x y) (ha : a ∈ x) : opair a (app f a) ∈ f :=
  (hf.opair_mem_iff ha).2 rfl

theorem app_mem (hf : IsFunc f x y) (ha : a ∈ x) : app f a ∈ y :=
  (opair_mem_prod.1 (hf.1 _ (hf.opair_app_mem ha))).2

theorem dom_eq (hf : IsFunc f x y) : dom f = x := ext fun _ =>
  ⟨fun h => (opair_mem_prod.1 (hf.1 _ (mem_dom.1 h).choose_spec)).1,
    fun h => mem_dom.2 ⟨_, hf.opair_app_mem h⟩⟩

/-- Functions with the same domain and the same values are equal. -/
theorem ext {g z : V} (hf : IsFunc f x y) (hg : IsFunc g x z)
    (h : ∀ a, a ∈ x → app f a = app g a) : f = g := by
  refine SetModel.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (hf.1 p hp)
    rw [(hf.opair_mem_iff ha).1 hp, h a ha]; exact hg.opair_app_mem ha
  · obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (hg.1 p hp)
    rw [(hg.opair_mem_iff ha).1 hp, ← h a ha]; exact hf.opair_app_mem ha

end IsFunc

end SetModel
