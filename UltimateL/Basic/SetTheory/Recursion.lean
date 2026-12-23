module

public import UltimateL.Basic.SetTheory.Naturals

/-!
# Replacement and recursion on membership

In a model of ZFC, for operations `F` on the model that are definable with parameters:

* `repl x F` is the set of the `F y`, `y ∈ x`, and `lam x F` the function `y ↦ F y` on `x`;
* `recV H` is the operation defined by recursion on membership from `H`:
  `recV H x = H x (lam x (recV H))`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### Functions with a given domain -/

section Z

variable [IsZ V]

/-- `g` is a function with domain `x`. -/
def IsFn (g x : V) : Prop := IsFunc g x (ran g)

@[defn] protected theorem DP.isFn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsFn (f c) (g c) :=
  DP.comp₂ (P := IsFn) ((by prove_def : DP fun c : Fin 2 → V => IsFunc (c 0) (c 1) (ran (c 0))).congr
    fun _ => Iff.rfl) hf hg

theorem IsFunc.isFn {f x y : V} (h : IsFunc f x y) : IsFn f x := by
  refine ⟨fun p hp => ?_, h.2⟩
  obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (h.1 p hp)
  exact opair_mem_prod.2 ⟨ha, mem_ran.2 ⟨a, hp⟩⟩

theorem IsFn.isFunc {f x y : V} (h : IsFn f x) (hy : ∀ a, a ∈ x → app f a ∈ y) : IsFunc f x y := by
  refine ⟨fun p hp => ?_, h.2⟩
  obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (h.1 p hp)
  exact opair_mem_prod.2 ⟨ha, (h.opair_mem_iff ha).1 hp ▸ hy a ha⟩

theorem IsFn.ext {f g x : V} (hf : IsFn f x) (hg : IsFn g x)
    (h : ∀ a, a ∈ x → app f a = app g a) : f = g := IsFunc.ext hf hg h

/-- Membership in a function: its elements are the pairs of an argument and its value. -/
theorem IsFn.mem_iff {f x p : V} (hf : IsFn f x) :
    p ∈ f ↔ ∃ a, a ∈ x ∧ p = opair a (app f a) := by
  constructor
  · intro hp
    obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (hf.1 p hp)
    exact ⟨a, ha, by rw [← (hf.opair_mem_iff ha).1 hp]⟩
  · rintro ⟨a, ha, rfl⟩; exact hf.opair_app_mem ha

theorem isFn_of {g x : V} (h1 : ∀ p, p ∈ g → ∃ a b, a ∈ x ∧ p = opair a b)
    (h2 : ∀ a, a ∈ x → ∃ b, opair a b ∈ g ∧ ∀ b', opair a b' ∈ g → b' = b) : IsFn g x := by
  refine ⟨fun p hp => ?_, h2⟩
  obtain ⟨a, b, ha, rfl⟩ := h1 p hp
  exact opair_mem_prod.2 ⟨ha, mem_ran.2 ⟨a, hp⟩⟩

end Z

variable [IsZFC V]

/-! ### Replacement -/

open Classical in
/-- The set of the values `F y` for `y ∈ x`, when `F` is definable. -/
noncomputable def repl (x : V) (F : V → V) : V :=
  if h : ∃ b : V, ∀ z, z ∈ b ↔ ∃ y, y ∈ x ∧ z = F y then h.choose else ∅

theorem mem_repl {x : V} {F : V → V} {z : V}
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    z ∈ repl x F ↔ ∃ y, y ∈ x ∧ z = F y := by
  have h : ∃ b : V, ∀ z, z ∈ b ↔ ∃ y, y ∈ x ∧ z = F y := by
    obtain ⟨b, hb⟩ := IsZFC.replacement (fun y z => z = F y)
      (DP.eq (.var 1) (DT.subst hF (t := fun _ c => c 0) fun _ => .var 0)) x fun y _ z z' h h' => h.trans h'.symm
    exact ⟨b, hb⟩
  rw [repl, dite_eq_left h]; exact h.choose_spec z

theorem mem_repl_of_mem {x y : V} {F : V → V} (hy : y ∈ x)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : F y ∈ repl x F :=
  (mem_repl hF).2 ⟨y, hy, rfl⟩

@[defn] protected theorem DT.repl {f : (Fin n → V) → V} {F : (Fin n → V) → V → V} (hf : DT f)
    (hF : DT fun c : Fin (n + 1) → V => F (Fin.init c) (c (Fin.last n))) :
    DT fun c => repl (f c) (F c) := by
  have hF' := @DT.closed₁ _ _ _ F hF
  exact DT.of_mem ((by prove_def : DP fun c : Fin (n + 1) → V => ∃ y, y ∈ f (Fin.init c) ∧
    c (Fin.last n) = F (Fin.init c) y).congr fun c => mem_repl (hF' (fun _ => .const _) (.var 0)))

/-- The function `y ↦ F y` on `x`. -/
noncomputable def lam (x : V) (F : V → V) : V := repl x fun y => opair y (F y)

@[defn] protected theorem DT.lam {f : (Fin n → V) → V} {F : (Fin n → V) → V → V} (hf : DT f)
    (hF : DT fun c : Fin (n + 1) → V => F (Fin.init c) (c (Fin.last n))) :
    DT fun c => lam (f c) (F c) :=
  DT.repl (F := fun c y => opair y (F c y)) hf ((DT.var _).opair hF)

theorem mem_lam {x p : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    p ∈ lam x F ↔ ∃ y, y ∈ x ∧ p = opair y (F y) := mem_repl ((DT.var 0).opair hF)

theorem isFn_lam (x : V) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    IsFn (lam x F) x := by
  refine isFn_of (fun p hp => ?_) fun a ha => ⟨F a, (mem_lam hF).2 ⟨a, ha, rfl⟩, fun b hb => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (mem_lam hF).1 hp; exact ⟨y, F y, hy, rfl⟩
  · obtain ⟨y, hy, h⟩ := (mem_lam hF).1 hb
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h; rfl

theorem app_lam {x y : V} {F : V → V} (hy : y ∈ x)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : app (lam x F) y = F y :=
  (((isFn_lam x hF).opair_mem_iff hy).1 ((mem_lam hF).2 ⟨y, hy, rfl⟩)).symm

theorem lam_congr {x : V} {F F' : V → V} (h : ∀ y, y ∈ x → F y = F' y)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def)
    (hF' : DT fun c : Fin 1 → V => F' (c 0) := by prove_def) : lam x F = lam x F' :=
  (isFn_lam x hF).ext (isFn_lam x hF') fun y hy => by rw [app_lam hy hF, app_lam hy hF', h y hy]

/-! ### Recursion -/

section Recursion

variable (H : V → V → V)

/-- `f` is a set of correct steps of the recursion given by `H`. -/
def IsAttempt (f : V) : Prop :=
  ∀ x v, opair x v ∈ f → ∃ g, IsFn g x ∧ g ⊆ f ∧ v = H x g

/-- `v` is the value at `x` of the recursion given by `H`. -/
def RecRel (x v : V) : Prop := ∃ f, IsAttempt H f ∧ opair x v ∈ f

variable {H}

theorem DP.recRel {H : (Fin n → V) → V → V → V}
    (hH : DT fun c : Fin (n + 2) → V =>
      H (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))))
    {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => RecRel (H c) (f c) (g c) := by
  have hH' := @DT.closed₂ _ _ _ H hH
  unfold RecRel IsAttempt
  prove_def

variable (hH : DT fun c : Fin 2 → V => H (c 0) (c 1))
include hH

theorem RecRel.unique (x : V) : ∀ v v', RecRel H x v → RecRel H x v' → v = v' := by
  have hH' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => RecRel H (f c) (g c) :=
    fun hf hg => DP.recRel (H := fun _ => H)
      (hH.subst (t := ![fun c => Fin.init c (Fin.last _), fun c => c (Fin.last _)])
        fun i => by fin_cases i <;> [exact DT.init_var _; exact DT.var _]) hf hg
  refine mem_induction (P := fun x => ∀ v v', RecRel H x v → RecRel H x v' → v = v')
    (by prove_def) (fun x ih v v' h h' => ?_) x
  obtain ⟨f, hf, hxv⟩ := h
  obtain ⟨f', hf', hxv'⟩ := h'
  obtain ⟨g, hg, hgf, rfl⟩ := hf x v hxv
  obtain ⟨g', hg', hgf', rfl⟩ := hf' x v' hxv'
  rw [hg.ext hg' fun a ha => ih a ha _ _ ⟨f, hf, hgf _ (hg.opair_app_mem ha)⟩
    ⟨f', hf', hgf' _ (hg'.opair_app_mem ha)⟩]

omit hH in
/-- The elements of an attempt are values of the recursion. -/
theorem RecRel.exists_unfold {x v : V} (h : RecRel H x v) :
    ∃ g, IsFn g x ∧ (∀ y, y ∈ x → RecRel H y (app g y)) ∧ v = H x g := by
  obtain ⟨f, hf, hxv⟩ := h
  obtain ⟨g, hg, hgf, hv⟩ := hf x v hxv
  exact ⟨g, hg, fun y hy => ⟨f, hf, hgf _ (hg.opair_app_mem hy)⟩, hv⟩

theorem RecRel.exists (x : V) : ∃ v, RecRel H x v := by
  have hH' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => RecRel H (f c) (g c) :=
    fun hf hg => DP.recRel (H := fun _ => H)
      (hH.subst (t := ![fun c => Fin.init c (Fin.last _), fun c => c (Fin.last _)])
        fun i => by fin_cases i <;> [exact DT.init_var _; exact DT.var _]) hf hg
  refine mem_induction (P := fun x => ∃ v, RecRel H x v) (by prove_def) (fun x ih => ?_) x
  obtain ⟨T, hxT, hT⟩ := exists_trans x
  -- the set of all pairs of the relation with first component in `T`
  obtain ⟨S, hS⟩ := IsZFC.replacement (fun z p => ∃ v, p = opair z v ∧ RecRel H z v)
    (by prove_def) T (by
      rintro z - p q ⟨v, rfl, hv⟩ ⟨w, rfl, hw⟩
      rw [RecRel.unique hH z v w hv hw])
  have hS' : ∀ z v, opair z v ∈ S ↔ z ∈ T ∧ RecRel H z v := fun z v => by
    rw [hS]
    constructor
    · rintro ⟨z', hz', v', h, hv'⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h
      exact ⟨hz', hv'⟩
    · rintro ⟨hz, hv⟩; exact ⟨z, hz, v, rfl, hv⟩
  have hSa : IsAttempt H S := by
    intro z v hz
    obtain ⟨hzT, hv⟩ := (hS' z v).1 hz
    obtain ⟨g, hg, hg', rfl⟩ := hv.exists_unfold
    refine ⟨g, hg, fun p hp => ?_, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hg.mem_iff.1 hp
    exact (hS' _ _).2 ⟨hT z hzT y hy, hg' y hy⟩
  -- the restriction of `S` to `x` is a function
  have hmem : ∀ p, p ∈ sep S (fun p => ∃ y, ∃ v, y ∈ x ∧ p = opair y v) ↔
      p ∈ S ∧ ∃ y, ∃ v, y ∈ x ∧ p = opair y v := fun p => mem_sep
  have hg : IsFn (sep S fun p => ∃ y, ∃ v, y ∈ x ∧ p = opair y v) x := by
    refine isFn_of (fun p hp => ((hmem p).1 hp).2) fun y hy => ?_
    obtain ⟨v, hv⟩ := ih y hy
    refine ⟨v, (hmem _).2 ⟨(hS' y v).2 ⟨hT x hxT y hy, hv⟩, y, v, hy, rfl⟩, fun w hw => ?_⟩
    exact RecRel.unique hH y w v ((hS' y w).1 ((hmem _).1 hw).1).2 hv
  have hgS : ∀ p, p ∈ sep S (fun p => ∃ y, ∃ v, y ∈ x ∧ p = opair y v) → p ∈ S := fun p hp =>
    ((hmem p).1 hp).1
  generalize sep S (fun p => ∃ y, ∃ v, y ∈ x ∧ p = opair y v) = g at hg hgS
  refine ⟨H x g, S ∪ upair (opair x (H x g)) (opair x (H x g)), fun z v hz => ?_,
    mem_union.2 (.inr (mem_upair.2 (.inl rfl)))⟩
  rcases mem_union.1 hz with hz | hz
  · obtain ⟨g, h1, h2, h3⟩ := hSa z v hz
    exact ⟨g, h1, fun p hp => mem_union.2 (.inl (h2 p hp)), h3⟩
  · obtain ⟨rfl, rfl⟩ := opair_inj.1 ((or_self_iff.1 (mem_upair.1 hz)))
    exact ⟨_, hg, fun p hp => mem_union.2 (.inl (hgS p hp)), rfl⟩

end Recursion

open Classical in
/-- The operation defined by recursion on membership from `H`. -/
noncomputable def recV (H : V → V → V) (x : V) : V :=
  if h : ∃ v, RecRel H x v then h.choose else ∅

theorem recRel_iff {H : V → V → V} {x v : V}
    (hH : DT fun c : Fin 2 → V => H (c 0) (c 1) := by prove_def) :
    RecRel H x v ↔ v = recV H x := by
  have h := RecRel.exists hH x
  have h' : RecRel H x (recV H x) := by rw [recV, dite_eq_left h]; exact h.choose_spec
  exact ⟨fun hv => RecRel.unique hH x _ _ hv h', fun hv => hv ▸ h'⟩

@[defn] protected theorem DT.recV {H : (Fin n → V) → V → V → V} {f : (Fin n → V) → V}
    (hH : DT fun c : Fin (n + 2) → V =>
      H (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) (hf : DT f) :
    DT fun c => recV (H c) (f c) := by
  have hH' := @DT.closed₂ _ _ _ H hH
  refine DT.of_graph ?_
  have hd : DP fun c : Fin (n + 1) → V => RecRel (H (Fin.init c)) (f (Fin.init c)) (c (Fin.last n)) :=
    DP.recRel (H := fun c => H (Fin.init c)) (by prove_def) (by prove_def) (by prove_def)
  exact hd.congr fun c => (recRel_iff (hH' (t := fun i _ => Fin.init c i) (fun _ => .const _)
    (.var 0) (.var 1))).symm

/-- The equation of a recursion on membership. -/
theorem recV_eq {H : V → V → V} (x : V)
    (hH : DT fun c : Fin 2 → V => H (c 0) (c 1) := by prove_def) :
    recV H x = H x (lam x (recV H)) := by
  have hH' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => H (f c) (g c) :=
    fun hf hg => hH.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  have hr : DT fun c : Fin 1 → V => recV H (c 0) := by prove_def
  obtain ⟨g, hg, hg', hv⟩ := ((recRel_iff hH).2 (rfl : recV H x = _)).exists_unfold
  rw [hv]
  congr 1
  exact hg.ext (isFn_lam x hr) fun y hy => by
    rw [app_lam hy hr]; exact (recRel_iff hH).1 (hg' y hy)

end SetModel
