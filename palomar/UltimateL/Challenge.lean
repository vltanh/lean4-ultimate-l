module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Satisfiability

/-!
# The failure of the Ultimate-L Conjecture: statements

A. Poveda, *The failure of the Ultimate-L conjecture*, arXiv:2612.36019v1.

**Setting.** `V` is an arbitrary model of ZFC: a structure for the language `L` with one binary relation symbol `∈` that satisfies `IsZFC`, which lists the
axioms of ZFC as statements about `V`. Separation and replacement range over the predicates that first-order formulas with parameters in `V` define (`DP`).
Where the paper takes a generic filter over the universe, `V` is countable, so that generic filters exist. A theorem about all countable models of ZFC is a
theorem of ZFC, by the completeness theorem.

Every notion of set theory is defined inside `V`: `x ∈ y`, `x ⊆ y`, `opair x y`, `power x`, `omega` and so on are the pair, the power set and the
natural numbers of `V`, not of Lean.

**Conventions.**

* `IsGen P R J`: `J` is a `V`-generic filter on the poset `(P, R)` of `V`. `IsGenExt J W i`: the model `W`, with the embedding `i : V → W`, is the generic
  extension `V[J]`, the least transitive model of ZFC that contains `V` and `J`. `exists_genExt` and `genExt_unique` say that it exists and is unique.
* `condP δ` and `condQ δ` are the conditions of the full stationary tower `ℙ_{<δ}` and of the countable tower `ℚ_{<δ}`, with the order `towerRel`.
* `IsUltMap J i π`: `π` sends each function `f` of `V` with domain in `J` to the point that represents `[f]` in the transitive collapse `M ⊆ V[J]` of the generic
  ultrapower. `ultM J π` is the model `M`. The embedding `j : V → M` sends `x` to the value of `π` at the function with constant value `x` on any `a ∈ J`.
* `IsPi2 φ`: `φ` has the form `∀ x ∃ y ψ` with `ψ` a formula with bounded quantifiers.
* `BoxExt κ φ a`: `φ(a)` is true in every extension by a `κ`-directed-closed poset; this is `□^κ φ(a)`.
* `Rl V` is the set of the reals `ω → ω`, and `uBs V` is the set `Γ^∞` of the universally Baire sets of reals: the sets whose preimages under continuous
  functions from every topological space of `V` have the property of Baire. `Sealed V` says that `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)`.
* `IsUltimateL V` is the axiom `V = Ultimate-L`.

**Theorems.**

* `theorem2_1`: the paper's Theorem 2.1, for both towers. The generic ultrapower has a unique collapse, and for a `Π₂` formula `φ` and `a ∈ M`, if
  `M ⊨ □^{ω₁} φ(a)`, or `M ⊨ □^δ φ(a)` for the full tower, then `V[J] ⊨ φ(a)`.
* `towerSealing_full`: Tower Sealing for the full tower, `j(Γ^∞) = Γ^∞` of `V[J]`, from a supercompact cardinal.
* `theorem3_4`: the paper's Theorem 3.4, Tower Sealing for both towers.
* `theorem3_7`: the paper's Theorem 3.7, `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)`.
* `corollary3_8`: the paper's Corollary 3.8. If `V = Ultimate-L`, there is no supercompact cardinal.
* `not_isUltimateL_of_weakExtender`: what the proof of Corollary 3.9 shows about every model of ZFC. No weak extender model for the supercompactness of a cardinal
  satisfies `V = Ultimate-L`.
* `corollary3_9`: the paper's Corollary 3.9. If ZFC with an extendible cardinal is consistent, the Ultimate-L Conjecture fails. The paper omits the
  hypothesis of consistency, without which the conjecture is true for a trivial reason.

**Assumed results.** `theorem2_1` and `towerSealing_full` assume nothing. The other theorems are conditional: each result of the literature that their proofs
use, and that is not proved here, is a hypothesis.

* `Steel.Corollary4_6`: J. R. Steel, *The derived model theorem*, Corollary 4.6. Used by all the conditional theorems.
* `Larson.Agreement`: for a generic filter `J` on the countable tower there is a generic filter `H` on `Col(ω, <δ)` such that `V[J]` and `V[H]` have the
  same reals and the same universally Baire sets. The paper asserts this without an argument; the part on the reals is in P. B. Larson, *Six lectures on the
  stationary tower*, Theorem 6.2 and its proof. Used from `theorem3_7` on.
* `Woodin.WeakSealing`: W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic* (2019), Theorem 4.9(2), stated there without proof. Used from
  `theorem3_7` on.
* `Woodin.NotSealed`: the same notes, Remark 4.4, stated there without proof. Used from `corollary3_8` on.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

/-! ### Definitions -/

namespace SetModel

section

open FirstOrder FirstOrder.Language

/-- The only relation symbol of the language of set theory. -/
inductive Rel : ℕ → Type
  | mem : Rel 2

/-- The language of set theory. -/
def L : Language.{0, 0} := ⟨fun _ => Empty, Rel⟩

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]

/-- Membership in a structure for the language of set theory. -/
instance instMembership : Membership V V :=
  ⟨fun y x => Structure.RelMap (L := L) (M := V) Rel.mem ![x, y]⟩

/-- The atomic formula `s ∈ t`. -/
def memF {α : Type} {n : ℕ} (s t : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := L) Rel.mem s t

@[inherit_doc] scoped infix:88 " ∈' " => memF

/-- `P` is definable over `V`, with parameters. -/
def DP {n : ℕ} (P : (Fin n → V) → Prop) : Prop :=
  (Set.univ : Set V).Definable L {c | P c}

/-- The laws of Zermelo set theory with foundation, as statements about `V`. -/
class IsZ (V : Type u) [L.Structure V] : Prop where
  ext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  pair : ∀ x y : V, ∃ p : V, ∀ z, z ∈ p ↔ z = x ∨ z = y
  union : ∀ x : V, ∃ u : V, ∀ z, z ∈ u ↔ ∃ y, y ∈ x ∧ z ∈ y
  power : ∀ x : V, ∃ p : V, ∀ y, y ∈ p ↔ ∀ z, z ∈ y → z ∈ x
  infinity : ∃ w : V, (∃ e, e ∈ w ∧ ∀ z, z ∉ e) ∧
    ∀ x, x ∈ w → ∃ y, y ∈ w ∧ ∀ z, z ∈ y ↔ z ∈ x ∨ z = x
  foundation : ∀ x : V, (∃ y, y ∈ x) → ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x
  sep : ∀ P : V → Prop, DP (fun c : Fin 1 → V => P (c 0)) → ∀ a : V, ∃ b : V,
    ∀ x, x ∈ b ↔ x ∈ a ∧ P x

/-- The laws of Zermelo-Fraenkel set theory with choice, as statements about `V`. -/
class IsZFC (V : Type u) [L.Structure V] : Prop extends IsZ V where
  replacement : ∀ F : V → V → Prop, DP (fun c : Fin 2 → V => F (c 0) (c 1)) → ∀ a : V,
    (∀ x, x ∈ a → ∀ y z, F x y → F x z → y = z) → ∃ b : V, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ F x y
  choice : ∀ a : V, (∀ x, x ∈ a → ∃ y, y ∈ x) →
    (∀ x y, x ∈ a → y ∈ a → (∃ z, z ∈ x ∧ z ∈ y) → x = y) →
    ∃ c : V, ∀ x, x ∈ a → ∃ y, ∀ z, z ∈ c ∧ z ∈ x ↔ z = y

instance instHasSubset : HasSubset V := ⟨fun x y => ∀ z, z ∈ x → z ∈ y⟩

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]
variable [IsZ V]

open Classical in
/-- The set of the elements of `a` that satisfy `P`, when `P` is definable. -/
noncomputable def sep (a : V) (P : V → Prop) : V :=
  if h : DP fun c : Fin 1 → V => P (c 0) then (IsZ.sep P h a).choose else a

noncomputable instance instEmptyCollection : EmptyCollection V :=
  ⟨(IsZ.infinity (V := V)).choose_spec.1.choose⟩

/-- The unordered pair. -/
noncomputable def upair (x y : V) : V := (IsZ.pair x y).choose

/-- The union of the elements of `x`. -/
noncomputable def sUnion (x : V) : V := (IsZ.union x).choose

/-- The power set. -/
noncomputable def power (x : V) : V := (IsZ.power x).choose

noncomputable instance instUnion : Union V := ⟨fun x y => sUnion (upair x y)⟩

noncomputable instance instInter : Inter V := ⟨fun x y => sep x (· ∈ y)⟩

noncomputable instance instSDiff : SDiff V := ⟨fun x y => sep x (· ∉ y)⟩

/-- A set is transitive when it contains the elements of its elements. -/
def IsTrans (t : V) : Prop := ∀ y, y ∈ t → y ⊆ t

/-- The ordered pair of Kuratowski. -/
noncomputable def opair (x y : V) : V := upair (upair x x) (upair x y)

/-- The product of two sets. -/
noncomputable def prod (x y : V) : V :=
  sep (power (power (x ∪ y))) fun p => ∃ a, ∃ b, a ∈ x ∧ b ∈ y ∧ p = opair a b

/-- The domain of a relation. -/
noncomputable def dom (r : V) : V := sep (sUnion (sUnion r)) fun a => ∃ b, opair a b ∈ r

/-- The range of a relation. -/
noncomputable def ran (r : V) : V := sep (sUnion (sUnion r)) fun b => ∃ a, opair a b ∈ r

/-- The value at `x` of the function `f`: the union of all `y` with `⟨x, y⟩ ∈ f`. -/
noncomputable def app (f x : V) : V := sUnion (sep (ran f) fun y => opair x y ∈ f)

/-- `f` is a function from `x` to `y`. -/
def IsFunc (f x y : V) : Prop :=
  f ⊆ prod x y ∧ ∀ a, a ∈ x → ∃ b, opair a b ∈ f ∧ ∀ b', opair a b' ∈ f → b' = b

end

section

variable {V : Type u} [L.Structure V]
variable [IsZ V]

/-- The successor `x ∪ {x}`. -/
noncomputable def succ (x : V) : V := x ∪ upair x x

/-- A set is inductive when it contains `∅` and is closed under successors. -/
def IsInductive (w : V) : Prop := ∅ ∈ w ∧ ∀ x, x ∈ w → succ x ∈ w

/-- The set of natural numbers. -/
noncomputable def omega : V :=
  sep (IsZ.infinity (V := V)).choose fun x => ∀ w : V, IsInductive w → x ∈ w

end

section

variable {V : Type u} [L.Structure V] [IsZ V]

/-- The name of the element `x` of the ground model. -/
noncomputable def chk (x : V) : V := opair ∅ x

/-- The name whose possible elements are listed, with their conditions, in `τ`. -/
noncomputable def nm (τ : V) : V := opair (succ ∅) τ

/-- `q ≤ p` for the relation `R` on `P`. -/
def Le (P R q p : V) : Prop := q ∈ P ∧ p ∈ P ∧ opair q p ∈ R

/-- `(P, R)` is a forcing notion: `R` is reflexive and transitive on the nonempty set `P`. -/
def IsPoset (P R : V) : Prop :=
  (∃ p, p ∈ P) ∧ (∀ p, p ∈ P → Le P R p p) ∧ ∀ p q r, Le P R p q → Le P R q r → Le P R p r

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- `g` is a function with domain `x`. -/
def IsFn (g x : V) : Prop := IsFunc g x (ran g)

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZFC V]

open Classical in
/-- The set of the values `F y` for `y ∈ x`, when `F` is definable. -/
noncomputable def repl (x : V) (F : V → V) : V :=
  if h : ∃ b : V, ∀ z, z ∈ b ↔ ∃ y, y ∈ x ∧ z = F y then h.choose else ∅

/-- The function `y ↦ F y` on `x`. -/
noncomputable def lam (x : V) (F : V → V) : V := repl x fun y => opair y (F y)

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZFC V]
variable (H : V → V → V)

/-- `f` is a set of correct steps of the recursion given by `H`. -/
def IsAttempt (f : V) : Prop :=
  ∀ x v, opair x v ∈ f → ∃ g, IsFn g x ∧ g ⊆ f ∧ v = H x g

/-- `v` is the value at `x` of the recursion given by `H`. -/
def RecRel (x v : V) : Prop := ∃ f, IsAttempt H f ∧ opair x v ∈ f

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZFC V]

open Classical in
/-- The operation defined by recursion on membership from `H`. -/
noncomputable def recV (H : V → V → V) (x : V) : V :=
  if h : ∃ v, RecRel H x v then h.choose else ∅

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- `x` is an ordinal: a transitive set of transitive sets. -/
def IsOrd (x : V) : Prop := IsTrans x ∧ ∀ y, y ∈ x → IsTrans y

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- A limit ordinal: nonempty and without a largest element. -/
def IsLim (α : V) : Prop := IsOrd α ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → SetModel.succ β ∈ α

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZFC V]

/-- The union of the `F y` for `y ∈ x`. -/
noncomputable def bigU (x : V) (F : V → V) : V := sUnion (repl x F)

/-- The level `V_α` of the cumulative hierarchy. -/
noncomputable def Vs (α : V) : V := recV (fun α g => bigU α fun β => power (app g β)) α

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- `f` is an injection from `x` to `y`. -/
def IsInj (f x y : V) : Prop :=
  IsFunc f x y ∧ ∀ a b, a ∈ x → b ∈ x → app f a = app f b → a = b

/-- `x` injects into `y`. -/
def LeC (x y : V) : Prop := ∃ f, IsInj f x y

@[inherit_doc] scoped infix:50 " ≼ᶜ " => LeC

/-- `x` injects into an element of `κ`. -/
def SizeLt (x κ : V) : Prop := ∃ α, α ∈ κ ∧ x ≼ᶜ α

/-- `κ` is an infinite regular cardinal: a limit ordinal in which every function from a smaller
ordinal is bounded. -/
def IsReg (κ : V) : Prop :=
  IsLim κ ∧ ∀ α, α ∈ κ → ∀ f, IsFunc f α κ → ∃ β, β ∈ κ ∧ ∀ ξ, ξ ∈ α → app f ξ ∈ β

/-- `κ` is an uncountable strong limit regular cardinal. -/
def IsInacc (κ : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ ∀ α, α ∈ κ → SizeLt (power α) κ

/-- `κ` is the first uncountable ordinal: the set of all countable ordinals. -/
def IsOmega1 (κ : V) : Prop := IsOrd κ ∧ ∀ α, α ∈ κ ↔ IsOrd α ∧ α ≼ᶜ omega

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZ V]

/-- `D` is a directed set of conditions of `(P, R)`. -/
def IsDirected (P R D : V) : Prop :=
  (∃ p, p ∈ D) ∧ D ⊆ P ∧ ∀ p q, p ∈ D → q ∈ D → ∃ r, r ∈ D ∧ Le P R r p ∧ Le P R r q

/-- Every directed set of fewer than `κ` conditions has a lower bound. -/
def DirClosed (κ P R : V) : Prop :=
  ∀ D, IsDirected P R D → SizeLt D κ → ∃ q, q ∈ P ∧ ∀ p, p ∈ D → Le P R q p

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]
variable [IsZ V] {a b c : V} {n : ℕ}

/-- Intersection with `⋃ a` maps `c` into `a`, and `⋃ a ⊆ ⋃ c`. -/
def Pr (c a : V) : Prop := sUnion a ⊆ sUnion c ∧ ∀ x, x ∈ c → x ∩ sUnion a ∈ a

end

section

variable {V : Type u} [L.Structure V] {n : ℕ}
variable [IsZ V]

/-- The set of finite subsets of `X`. -/
noncomputable def fins (X : V) : V := sep (power X) fun s =>
  ∀ C : V, ∅ ∈ C → (∀ t, t ∈ C → ∀ x, x ∈ X → t ∪ upair x x ∈ C) → s ∈ C

/-- The set `x` is closed under the function `F` on finite sets. -/
def ClosedUnder (F x : V) : Prop := ∀ s, s ∈ fins x → app F s ⊆ x

/-- The set `a` is stationary in the power set of `⋃ a`. -/
def IsStat (a : V) : Prop :=
  ∀ F, IsFunc F (fins (sUnion a)) (fins (sUnion a)) → ∃ x, x ∈ a ∧ ClosedUnder F x

end

section

variable {V : Type u} [L.Structure V] [IsZ V] {n : ℕ}

/-- The set of subsets of `X` of size less than `δ`. -/
noncomputable def Pk (δ X : V) : V := sep (power X) fun s => SizeLt s δ

/-- `U` is a `δ`-complete fine normal ultrafilter on `Pk δ X`. -/
structure IsNormalMeasure (U δ X : V) : Prop where
  subset : ∀ A, A ∈ U → A ⊆ Pk δ X
  empty_notMem : ∅ ∉ U
  mono : ∀ A B, A ∈ U → A ⊆ B → B ⊆ Pk δ X → B ∈ U
  ultra : ∀ A, A ⊆ Pk δ X → A ∈ U ∨ Pk δ X \ A ∈ U
  complete : ∀ α f, α ∈ δ → IsFunc f α U → sep (Pk δ X) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ∈ U
  fine : ∀ x, x ∈ X → sep (Pk δ X) (fun s => x ∈ s) ∈ U
  normal : ∀ f, IsFunc f (Pk δ X) X → sep (Pk δ X) (fun s => app f s ∈ s) ∈ U →
    ∃ x, sep (Pk δ X) (fun s => app f s = x) ∈ U

/-- `δ` is a supercompact cardinal. -/
def IsSupercompact (δ : V) : Prop :=
  IsOrd δ ∧ omega ∈ δ ∧ ∀ l, IsOrd l → δ ⊆ l → ∃ U, IsNormalMeasure U δ l

end

section

open FirstOrder FirstOrder.Language

/-- The bounded formulas: all quantifiers are of the form `∀ x ∈ y`. -/
inductive IsDelta0 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | falsum {n : ℕ} : IsDelta0 (⊥ : L.BoundedFormula Empty n)
  | equal {n : ℕ} (s t : L.Term (Empty ⊕ Fin n)) : IsDelta0 (s =' t)
  | mem {n : ℕ} (s t : L.Term (Empty ⊕ Fin n)) : IsDelta0 (s ∈' t)
  | imp {n : ℕ} {φ ψ : L.BoundedFormula Empty n} : IsDelta0 φ → IsDelta0 ψ → IsDelta0 (φ ⟹ ψ)
  | ball {n : ℕ} (i : Fin n) {φ : L.BoundedFormula Empty (n + 1)} : IsDelta0 φ →
      IsDelta0 (∀' ((Term.var (Sum.inr (Fin.last n)) ∈' Term.var (Sum.inr i.castSucc)) ⟹ φ))

/-- The `Σ₁` formulas. -/
inductive IsSigma1 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | delta0 {n : ℕ} {φ : L.BoundedFormula Empty n} : IsDelta0 φ → IsSigma1 φ
  | ex {n : ℕ} {φ : L.BoundedFormula Empty (n + 1)} : IsSigma1 φ → IsSigma1 (∃' φ)

/-- The `Π₂` formulas. -/
inductive IsPi2 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | sigma1 {n : ℕ} {φ : L.BoundedFormula Empty n} : IsSigma1 φ → IsPi2 φ
  | all {n : ℕ} {φ : L.BoundedFormula Empty (n + 1)} : IsPi2 φ → IsPi2 (∀' φ)

/-- The `Π₁` formulas. -/
inductive IsPi1 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | delta0 {n : ℕ} {φ : L.BoundedFormula Empty n} : IsDelta0 φ → IsPi1 φ
  | all {n : ℕ} {φ : L.BoundedFormula Empty (n + 1)} : IsPi1 φ → IsPi1 (∀' φ)

/-- The `Σ₂` formulas. -/
inductive IsSigma2 : ∀ {n : ℕ}, L.BoundedFormula Empty n → Prop
  | pi1 {n : ℕ} {φ : L.BoundedFormula Empty n} : IsPi1 φ → IsSigma2 φ
  | ex {n : ℕ} {φ : L.BoundedFormula Empty (n + 1)} : IsSigma2 φ → IsSigma2 (∃' φ)

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- The proper transitive closure: the members of `x`, their members, and so on. -/
noncomputable def tc (x : V) : V := recV (fun x g => x ∪ bigU x (app g)) x

/-- The set of the pairs of an element of `tc x` and its value. -/
noncomputable def recU (H : V → V → V) (x : V) : V :=
  bigU x (recV fun x g => bigU x (app g) ∪ upair (opair x (H x (bigU x (app g)))) (opair x (H x (bigU x (app g)))))

/-- The operation defined by recursion along the transitive closure from `H`. -/
noncomputable def recT (H : V → V → V) (x : V) : V := H x (recU H x)

/-- The second component of a pair. -/
noncomputable def psnd (x : V) : V := sUnion (sep (sUnion x) fun b => ∃ a, x = opair a b)

open Classical in
/-- One step of the evaluation of a name, from the values of the names in its transitive closure. -/
noncomputable def evStep (g t h : V) : V :=
  if t = chk (psnd t) then psnd t else if t = nm (psnd t) then
    repl (sep (dom (psnd t)) fun c => ∃ s, s ∈ g ∧ opair c s ∈ psnd t) (app h) else ∅

/-- The value of the name `t` for the set of conditions `g`. -/
noncomputable def ev (g t : V) : V := recT (evStep g) t

/-- The set of the finite sequences of elements of `M`. -/
noncomputable def FinSeq (M : V) : V := sep (fins (prod omega M)) fun s => ∃ n, n ∈ (omega : V) ∧ IsFunc s n M

/-- The sequence `s` followed by `x`. -/
noncomputable def snoc (s x : V) : V := s ∪ upair (opair (dom s) x) (opair (dom s) x)

/-- `s` satisfies the formula coded by `c` in `(M, ∈)`; `g` gives the assignments that satisfy the parts of the formula. -/
def SatStep (M c g s : V) : Prop :=
  (∃ i j, c = opair ∅ (opair i j) ∧ app s i = app s j) ∨
  (∃ i j, c = opair (succ ∅) (opair i j) ∧ app s i ∈ app s j) ∨
  (∃ a b, c = opair (succ (succ ∅)) (opair a b) ∧ (s ∈ app g a → s ∈ app g b)) ∨
  ∃ a, c = opair (succ (succ (succ ∅))) a ∧ ∀ x, x ∈ M → snoc s x ∈ app g a

/-- The set of the finite sequences of elements of `M` that satisfy the formula coded by `c` in `(M, ∈)`. -/
noncomputable def Sat (M c : V) : V := recT (fun c g => sep (FinSeq M) (SatStep M c g)) c

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V]

/-- The structure whose elements are the elements of the class `N`. -/
def classSub (N : V → Prop) : L.Substructure V := ⟨{x | N x}, fun f => f.elim⟩

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZFC V]

/-- `G` is a `V`-generic filter on the set `P` of conditions with the order `R`. -/
structure IsGen (P R : V) (G : Set V) : Prop where
  subset : ∀ p, p ∈ G → p ∈ P
  up : ∀ p q, p ∈ G → Le P R p q → q ∈ G
  dir : ∀ p q, p ∈ G → q ∈ G → ∃ r, r ∈ G ∧ Le P R r p ∧ Le P R r q
  meets : ∀ D : V, (∀ p, p ∈ P → ∃ d, d ∈ D ∧ Le P R d p) → ∃ d, d ∈ D ∧ d ∈ G

/-- The model `W`, with the embedding `i` of `V`, is the generic extension `V[G]`: `V` is a transitive class of `W`, the image of `G` is a set
`g` of `W`, and `W` is the only transitive class of `W` that contains `V` and `g` and satisfies ZFC. -/
structure IsGenExt (G : Set V) (W : Type u) [L.Structure W] (i : V → W) : Prop where
  mem_iff : ∀ x y, i x ∈ i y ↔ x ∈ y
  trans : ∀ x w, w ∈ i x → ∃ y, w = i y
  minimal : ∃ g : W, (∀ w, w ∈ g ↔ ∃ p, p ∈ G ∧ w = i p) ∧
    ∀ N : W → Prop, (∀ x y, N x → y ∈ x → N y) → (∀ x, N (i x)) → N g → IsZFC (classSub N) → ∀ w, N w

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- The composition of the function `j` with the finite sequence `s`. -/
noncomputable def cmp (j s : V) : V := lam (dom s) fun i => app j (app s i)

/-- `j` is an elementary embedding of `(M, ∈)` in `(N, ∈)`. -/
def IsElemEmb (j M N : V) : Prop :=
  IsFunc j M N ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M → (s ∈ Sat M c ↔ cmp j s ∈ Sat N c)

/-- `κ` is the critical point of `j`. -/
def IsCrit (j κ : V) : Prop := (∀ α, α ∈ κ → app j α = α) ∧ κ ∈ app j κ

/-- `δ` is a **Woodin cardinal**: it is inaccessible, and for every `A ⊆ V_δ` there is `κ < δ` that is `l`-strong for `A` for
all `l < δ`. This is witnessed by elementary embeddings `j : V_θ → N` with critical point `κ`, where `N` is transitive,
`κ⁺ ≤ θ < δ`, `l < j(κ)`, `V_l ⊆ N` and `j(A ∩ V_κ) ∩ V_l = A ∩ V_l`. The domain `V_θ` contains the subsets of `V_κ` and the
ordinals below `κ⁺`, so the extender derived from `j` gives an embedding of the universe with the same properties. -/
def IsWoodin (δ : V) : Prop := IsInacc δ ∧ ∀ A, A ⊆ Vs δ → ∃ κ, κ ∈ δ ∧ ∀ l, l ∈ δ → ∃ θ, θ ∈ δ ∧ ¬ θ ≼ᶜ κ ∧
  ∃ N, ∃ j, IsTrans N ∧ IsElemEmb j (Vs θ) N ∧ IsCrit j κ ∧ l ∈ app j κ ∧ Vs l ⊆ N ∧
    app j (A ∩ Vs κ) ∩ Vs l = A ∩ Vs l

/-- `κ` is an **extendible cardinal**: it is regular and uncountable, and for every `l > κ` there is an elementary embedding
`j : V_{l + 1} → V_{j(l) + 1}` with critical point `κ` and `l < j(κ)`. -/
def IsExtendible (κ : V) : Prop := IsReg κ ∧ omega ∈ κ ∧ ∀ l, IsOrd l → κ ∈ l →
  ∃ j, IsElemEmb j (Vs (succ l)) (Vs (succ (app j l))) ∧ IsCrit j κ ∧ l ∈ app j κ

variable (V) in
/-- There is a proper class of Woodin cardinals. -/
def ManyWoodin : Prop := ∀ α : V, IsOrd α → ∃ δ : V, α ∈ δ ∧ IsWoodin δ

/-- `□^κ φ(a)`: the formula `φ(a)` is true in every generic extension of `V` by a `κ`-directed-closed poset of `V`. -/
def BoxExt (κ : V) (φ : L.BoundedFormula Empty n) (a : Fin n → V) : Prop :=
  ∀ P R : V, IsPoset P R → DirClosed κ P R → ∀ G : Set V, IsGen P R G →
    ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i → φ.Realize Empty.elim fun k => i (a k)

end

section

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The set of the conditions of `Col(ω, <δ)`. -/
noncomputable def colP (δ : V) : V := sep (fins (prod (prod δ omega) δ)) fun p =>
  (∀ z β γ, opair z β ∈ p → opair z γ ∈ p → β = γ) ∧ ∀ α n β, opair (opair α n) β ∈ p → β ∈ α

/-- The order of `Col(ω, <δ)`. -/
noncomputable def colR (δ : V) : V := sep (prod (colP δ) (colP δ)) fun z => ∃ q p, z = opair q p ∧ p ⊆ q

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- The set of the subsets of `M` that are definable with parameters in `(M, ∈)`. -/
noncomputable def PDef (M : V) : V := sep (power M) fun y => ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ FinSeq M ∧
  ∀ x, x ∈ M → (x ∈ y ↔ snoc s x ∈ Sat M c)

/-- The level `L_α(X)` of the constructible hierarchy over `X`. -/
noncomputable def Lv (X α : V) : V := recV (fun α g => tc (upair X X) ∪ bigU α fun β => PDef (app g β)) α

/-- The class `L(X)`. -/
def InL (X x : V) : Prop := ∃ α, IsOrd α ∧ x ∈ Lv X α

/-- The class of the ordinal definable sets of `L(X)`: the sets `z ∈ L(X)` that for some ordinal `α` are defined in the
structure `(V_α ∩ L(X), ∈)` from finitely many ordinals below `α`. -/
def IsODL (X z : V) : Prop := ∃ α, IsOrd α ∧ z ∈ sep (Vs α) (InL X) ∧ ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ FinSeq α ∧
  ∀ y, y ∈ sep (Vs α) (InL X) → (y = z ↔ snoc s y ∈ Sat (sep (Vs α) (InL X)) c)

/-- The class of the hereditarily ordinal definable sets of `L(X)`: every element of the transitive closure of `{x}` is ordinal
definable in `L(X)`. -/
def IsHODL (X x : V) : Prop := ∀ z, z ∈ tc (upair x x) → IsODL X z

end

section

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- The conditions of the full stationary tower. -/
noncomputable def condP (δ : V) : V := sep (Vs δ) IsStat

/-- The conditions of the countable stationary tower. -/
noncomputable def condQ (δ : V) : V := sep (Vs δ) fun a => IsStat a ∧ ∀ x, x ∈ a → x ≼ᶜ omega

/-- The order of a tower with the conditions `P`. -/
noncomputable def towerRel (P : V) : V := sep (prod P P) fun z => ∃ c, ∃ a, z = opair c a ∧ Pr c a

end

section

open FirstOrder FirstOrder.Language
variable {V : Type u} [L.Structure V] [IsZFC V]

/-- `f` is a function of `V` with domain in the family `J`. -/
def IsFnOn (J : Set V) (f : V) : Prop := ∃ a, a ∈ J ∧ IsFn f a

/-- `π` is the Mostowski collapse of the ultrapower of `V` by the generic filter `J` of a stationary tower, onto a transitive class of `V[J] = W`, as a
function of the representatives: `π f = [f]`. The functions `f` and `g` are compared at the elements of a common refinement `c ∈ J` of their domains. The last
clause says that the restriction of `π` to any set of `V` belongs to `W`. -/
structure IsUltMap {W : Type u} [L.Structure W] [IsZFC W] (J : Set V) (i : V → W) (π : V → W) : Prop where
  mem_iff : ∀ f g, IsFnOn J f → IsFnOn J g → (π f ∈ π g ↔ ∃ c, c ∈ J ∧ Pr c (dom f) ∧ Pr c (dom g) ∧
    ∀ x, x ∈ c → app f (x ∩ sUnion (dom f)) ∈ app g (x ∩ sUnion (dom g)))
  eq_iff : ∀ f g, IsFnOn J f → IsFnOn J g → (π f = π g ↔ ∃ c, c ∈ J ∧ Pr c (dom f) ∧ Pr c (dom g) ∧
    ∀ x, x ∈ c → app f (x ∩ sUnion (dom f)) = app g (x ∩ sUnion (dom g)))
  trans : ∀ f, IsFnOn J f → ∀ z, z ∈ π f → ∃ g, IsFnOn J g ∧ z = π g
  amenable : ∀ S : V, ∃ g : W, ∀ f, IsFnOn J f → f ∈ S → ∀ y, opair (i f) y ∈ g ↔ y = π f

/-- The model `M`: the class of the values of `π`. -/
def ultM {W : Type u} [L.Structure W] (J : Set V) (π : V → W) : L.Substructure W := classSub fun w => ∃ f, IsFnOn J f ∧ w = π f

end

section

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- The restriction of the function `f` to `a`. -/
noncomputable def rst (f a : V) : V := sep f fun p => ∃ x, x ∈ a ∧ ∃ y, p = opair x y

/-- The set of the functions from `x` to `y`. -/
noncomputable def funcs (x y : V) : V := sep (power (prod x y)) fun f => IsFunc f x y

variable (V) in
/-- The set of the reals: the functions from `ω` to `ω`. -/
noncomputable def Rl : V := funcs omega omega

/-- `τ` is a topology on `X`. -/
def IsTop (X τ : V) : Prop :=
  (∀ U, U ∈ τ → U ⊆ X) ∧ X ∈ τ ∧ (∀ U W, U ∈ τ → W ∈ τ → U ∩ W ∈ τ) ∧ ∀ S, S ⊆ τ → sUnion S ∈ τ

/-- `O` is an open set of reals: with each `x` it contains all reals that agree with `x` on some `n`. -/
def IsOpenR (O : V) : Prop := O ⊆ Rl V ∧ ∀ x, x ∈ O → ∃ n, n ∈ (omega : V) ∧ ∀ y, y ∈ Rl V → rst y n = rst x n → y ∈ O

/-- The preimage of `A` under the function `f` with domain `X`. -/
noncomputable def pre (X f A : V) : V := sep X fun x => app f x ∈ A

/-- `f` is a continuous function from the space `(X, τ)` to the reals. -/
def IsContR (X τ f : V) : Prop := IsFunc f X (Rl V) ∧ ∀ O, IsOpenR O → pre X f O ∈ τ

/-- `N` is nowhere dense in the space with the topology `τ`: every nonempty open set has a nonempty open subset that is
disjoint from `N`. -/
def IsNwd (τ N : V) : Prop :=
  ∀ U, U ∈ τ → (∃ x, x ∈ U) → ∃ W, W ∈ τ ∧ (∃ x, x ∈ W) ∧ W ⊆ U ∧ ∀ x, x ∈ W → x ∉ N

/-- The set `B` has the property of Baire in the space `(X, τ)`: for some open `U`, the symmetric difference of `B` and `U` is
covered by countably many nowhere dense sets. -/
def HasBP (X τ B : V) : Prop :=
  ∃ U, U ∈ τ ∧ ∃ N, IsFn N omega ∧ (∀ k, k ∈ (omega : V) → IsNwd τ (app N k)) ∧
    ∀ x, x ∈ X → (∀ k, k ∈ (omega : V) → x ∉ app N k) → (x ∈ B ↔ x ∈ U)

/-- **Definition 3.1** (`def:UB`). `A` is a universally Baire set of reals: its preimage under every continuous function from a topological space has the property of
Baire. -/
def IsUB (A : V) : Prop :=
  A ⊆ Rl V ∧ ∀ X τ f, IsTop X τ → IsContR X τ f → HasBP X τ (pre X f A)

variable (V) in
/-- The set of the universally Baire sets of reals. -/
noncomputable def uBs : V := sep (power (Rl V)) IsUB

end

end SetModel

namespace UltimateL.Larson

section

open SetModel

/-- **The filter `H`** (`agreement:H`) of the proof of Theorem 3.7: if `δ` is supercompact, there is a proper class of Woodin cardinals, and `J` is a
generic filter on the countable tower `ℚ_{<δ}`, then there is a `V`-generic filter `H` on `Col(ω, <δ)` such that `V[J]` and `V[H]` have the
same reals and the same universally Baire sets. The filter `H` belongs to a generic extension `V[J][K]` of `V[J]`. The models are compared
there: `k` is the inclusion of `V[J]` and `E` is the inclusion of `V[H]`.

The paper asserts that `H` exists. For the reals this is what the proof of Larson's Theorem 6.2 gives: the two models have the same countable
sets of ordinals. The clause on the universally Baire sets is not in Larson's notes, and the paper gives no argument for it. It follows from the
agreement of the reals, because the homogeneity measures of completeness above `δ` that witness it come from `V` (Steel, *The derived model
theorem*, Proposition 4.4). This is a hypothesis of the theorems that use it. -/
def Agreement : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (δ : V), IsSupercompact δ → ManyWoodin V →
    ∀ J : Set V, IsGen (condQ δ) (towerRel (condQ δ)) J →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt J W i →
        ∃ (H : Set V) (W₁ : Type u) (_ : L.Structure W₁) (_ : IsZFC W₁) (i₁ : V → W₁)
          (P R : W) (K : Set W) (W₂ : Type u) (_ : L.Structure W₂) (_ : IsZFC W₂) (k : W → W₂) (E : W₁ → W₂),
          IsGen (colP δ) (colR δ) H ∧ IsGenExt H W₁ i₁ ∧ IsPoset P R ∧ IsGen P R K ∧ IsGenExt K W₂ k ∧
            (∀ x y, E x ∈ E y ↔ x ∈ y) ∧ (∀ x w, w ∈ E x → ∃ y, w = E y) ∧ (∀ x, E (i₁ x) = k (i x)) ∧
              E (Rl W₁) = k (Rl W) ∧ E (uBs W₁) = k (uBs W)

end

end UltimateL.Larson

namespace UltimateL.Steel

section

open SetModel FirstOrder.Language

/-- **Steel, Corollary 4.6** (`steel:cor4.6`), as used in the proof of Tower Sealing: if `δ` is a Woodin cardinal, there is a proper class of Woodin
cardinals, and `J` is a generic filter on the countable tower `ℚ_{<δ}` with embedding `j : V → M ⊆ V[J]`, then every universally Baire
set of `V[J]` belongs to `j(Γ^∞)`. The value `j(Γ^∞)` is `π` at the constant function on any `a ∈ J`.

Steel states the result for the pointclasses `Hom_{<l}`, where `l > δ` is a limit of Woodin cardinals. With a proper class of Woodin
cardinals `Γ^∞ = Hom_{<l}` for all large `l`, which gives this form. This is a hypothesis of the theorems that use it. -/
def Corollary4_6 : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (δ : V), IsWoodin δ → ManyWoodin V →
    ∀ J : Set V, IsGen (condQ δ) (towerRel (condQ δ)) J →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt J W i →
        ∀ π : V → W, IsUltMap J i π → ∀ a, a ∈ J → uBs W ⊆ π (lam a fun _ => uBs V)

end

end UltimateL.Steel

namespace UltimateL

section

open FirstOrder FirstOrder.Language
open SetModel
variable (V : Type u) [L.Structure V] [IsZFC V]

/-- `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)`: the universally Baire sets are the sets of reals of `L(ℝ, Γ^∞)`. -/
def Sealed : Prop := ∀ A : V, IsUB A ↔ InL (opair (Rl V) (uBs V)) A ∧ A ⊆ Rl V

end

section

open FirstOrder FirstOrder.Language
open SetModel
variable (V : Type u) [L.Structure V] [IsZFC V]
variable {V}

/-- The class `HOD^{L(A, ℝ)}`, as a structure. -/
def HODL (A : V) : L.Substructure V := classSub (IsHODL (opair A (Rl V)))

end

section

open FirstOrder FirstOrder.Language
open SetModel
variable (V : Type u) [L.Structure V] [IsZFC V]
variable {V}
variable (V)

/-- The axiom **`V = Ultimate-L`** (Definition 3.6): there is a proper class of Woodin cardinals, and every true `Σ₂` sentence holds in
`HOD^{L(A, ℝ)}` for some universally Baire set `A`. The second clause is a schema: it ranges over the `Σ₂` sentences of the language. -/
structure IsUltimateL : Prop where
  manyWoodin : ManyWoodin V
  reflects : ∀ φ : L.Sentence, IsSigma2 φ → V ⊨ φ → ∃ A : V, IsUB A ∧ HODL A ⊨ φ

end

section

open FirstOrder FirstOrder.Language
open SetModel
variable (V : Type u) [L.Structure V] [IsZFC V]
variable {V}
variable (V)
variable {V}

/-- The class `N` is an inner model of ZFC: it is definable with parameters, transitive, contains the ordinals and satisfies ZFC. -/
structure IsInnerModel (N : V → Prop) : Prop where
  definable : DP fun c : Fin 1 → V => N (c 0)
  trans : ∀ x y, N x → y ∈ x → N y
  ord : ∀ α, IsOrd α → N α
  zfc : IsZFC (classSub N)

/-- The inner model `N` is a **weak extender model for the supercompactness of `δ`**: `δ` is supercompact and for every ordinal
`l > δ` there is a `δ`-complete normal fine ultrafilter `U` on `P_δ(l)` with `P_δ(l) ∩ N ∈ U` and `U ∩ N ∈ N`. -/
structure IsWeakExtenderModel (N : V → Prop) (δ : V) : Prop extends IsInnerModel N where
  supercompact : IsSupercompact δ
  exists_measure : ∀ l, IsOrd l → δ ∈ l → ∃ U, IsNormalMeasure U δ l ∧ sep (Pk δ l) N ∈ U ∧ N (sep U N)

/-- `g` is a filter on the forcing notion with conditions `P` and order `R` that meets every dense set in the class `N`. -/
structure IsGenericOver (N : V → Prop) (P R g : V) : Prop where
  subset : g ⊆ P
  up : ∀ p q, p ∈ g → Le P R p q → q ∈ g
  dir : ∀ p q, p ∈ g → q ∈ g → ∃ r, r ∈ g ∧ Le P R r p ∧ Le P R r q
  meets : ∀ D, N D → D ⊆ P → (∀ p, p ∈ P → ∃ q, q ∈ D ∧ Le P R q p) → ∃ p, p ∈ g ∧ p ∈ D

/-- The inner model `N` has the **`δ`-genericity property**: every `σ ⊆ δ` of size less than `δ` belongs to `N[g]` for some
`N`-generic filter `g` on a forcing notion of `N` of size less than `δ`. The elements of `N[g]` are the values `ev g τ` of the names
`τ` in `N`. -/
def HasGenericity (N : V → Prop) (δ : V) : Prop := ∀ σ, σ ⊆ δ → SizeLt σ δ →
  ∃ P R g : V, N P ∧ N R ∧ IsPoset P R ∧ SizeLt P δ ∧ IsGenericOver N P R g ∧ ∃ τ, N τ ∧ σ = ev g τ

end

section

open FirstOrder FirstOrder.Language
open SetModel

/-- **Woodin's Ultimate-L Conjecture**: the theory ZFC with an extendible cardinal proves that there are a cardinal `δ` and an inner
model `N` that is a weak extender model for the supercompactness of `δ`, satisfies `V = Ultimate-L` and has the `δ`-genericity
property. Provability is expressed by truth in all countable models of the theory. The formula that defines `N` may depend on the model, which makes the
conjecture weaker, and its failure stronger, than with one formula for all models. -/
def UltimateLConjecture : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V], (∃ κ : V, IsExtendible κ) →
    ∃ (N : V → Prop) (δ : V) (h : IsWeakExtenderModel N δ),
      (haveI := h.zfc; IsUltimateL (classSub N)) ∧ HasGenericity N δ

end

end UltimateL

namespace UltimateL.Woodin

section

open SetModel

/-- **The Weak Sealing Theorem** (Woodin, Theorem 4.9(2); `woodin:weak-sealing`): if `δ` is supercompact, there is a proper class of Woodin cardinals, and `H` is
a `V`-generic filter on `Col(ω, <δ)`, then `Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)` in `V[H]`. This is a hypothesis of the theorems that use it. -/
def WeakSealing : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (δ : V), IsSupercompact δ → ManyWoodin V →
    ∀ H : Set V, IsGen (colP δ) (colR δ) H →
      ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt H W i → Sealed W

/-- **Woodin, Remark 4.4** (`woodin:wellorder`): if `V = Ultimate-L`, then `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)`. The reflection clause
of `IsUltimateL` is a schema over the sentences of the language. It follows from the formulation inside the theory, so this statement is at
least as strong as the one for that formulation. Goldberg and Hathaway (arXiv:2505.01393, Lemmas 9.3 and 9.4) derive the main point, that each real is ordinal
definable in `L(A, ℝ)` for some universally Baire `A`, from one instance of the clause, for a standard sentence. This is a hypothesis of the theorems that use it. -/
def NotSealed : Prop :=
  ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V], IsUltimateL V → ¬ Sealed V

end
end UltimateL.Woodin

/-! ### Theorems -/

namespace UltimateLChallenge

open SetModel UltimateL

/-- Over a countable model every condition `p` of a poset belongs to a generic filter `G`, and the extension `V[G]` exists. -/
theorem exists_genExt {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {P R p : V} (hP : IsPoset P R) (hp : p ∈ P) :
    ∃ G : Set V, IsGen P R G ∧ p ∈ G ∧ ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (i : V → W), IsGenExt G W i := by
  sorry

/-- Two generic extensions by the same filter are isomorphic over the ground model. -/
theorem genExt_unique {V : Type u} [L.Structure V] [IsZFC V] {P R : V} {G : Set V} (hP : IsPoset P R) (hG : IsGen P R G)
    {W U : Type u} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] {i : V → W} {k : V → U} (hi : IsGenExt G W i) (hk : IsGenExt G U k) :
    ∃ e : W ≃[L] U, ∀ x, e (i x) = k x := by
  sorry

/-- **Theorem 2.1.** Let `δ` be supercompact, let `P` be the set of conditions of one of the two stationary towers at `δ`, let `J` be a `V`-generic filter,
and `W = V[J]`. The generic ultrapower has a collapse `π`, unique on the functions with domain in `J`. Its range `M` is a model of ZFC. Let `φ` be a `Π₂`
formula and `a ∈ M`. If `M ⊨ □^{ω₁} φ(a)`, then `V[J] ⊨ φ(a)`. For the full tower, `M ⊨ □^δ φ(a)` implies `V[J] ⊨ φ(a)`. -/
theorem theorem2_1 {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ P : V} {J : Set V} {W : Type u} [L.Structure W] [IsZFC W]
    {i : V → W} (hδ : IsSupercompact δ) (hP : P = condP δ ∨ P = condQ δ) (hJ : IsGen P (towerRel P) J) (hW : IsGenExt J W i) :
    (∃ π, IsUltMap J i π ∧ ∀ π', IsUltMap J i π' → ∀ f, IsFnOn J f → π' f = π f) ∧
      ∀ π, IsUltMap J i π → ∃ _ : IsZFC (ultM J π), ∀ φ : L.BoundedFormula Empty 1, IsPi2 φ → ∀ a : ultM J π,
        (∀ κ, IsOmega1 κ → BoxExt κ φ ![a] → φ.Realize Empty.elim ![(a : W)]) ∧
          (P = condP δ → ∀ d : ultM J π, (d : W) = i δ → BoxExt d φ ![a] → φ.Realize Empty.elim ![(a : W)]) := by
  sorry

/-- **Tower Sealing for the full tower.** If `δ` is supercompact and `J` is a generic filter on the full stationary tower at `δ`, then `j(Γ^∞)` is the set of
the universally Baire sets of `V[J]`. -/
theorem towerSealing_full {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ : V} {J : Set V} {W : Type u} [L.Structure W] [IsZFC W]
    {i : V → W} (hδ : IsSupercompact δ) (hJ : IsGen (condP δ) (towerRel (condP δ)) J) (hW : IsGenExt J W i)
    {π : V → W} (hπ : IsUltMap J i π) {a : V} (ha : a ∈ J) : π (lam a fun _ => uBs V) = uBs W := by
  sorry

/-- **Theorem 3.4** (Tower Sealing), conditional on Steel's Corollary 4.6. If `δ` is supercompact, there is a proper class of Woodin cardinals and `J` is a
generic filter on one of the stationary towers at `δ`, then `j(Γ^∞)` is the set of the universally Baire sets of `V[J]`. -/
theorem theorem3_4 (h46 : Steel.Corollary4_6.{u}) {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {δ P : V} {J : Set V} {W : Type u}
    [L.Structure W] [IsZFC W] {i : V → W} (hδ : IsSupercompact δ) (hC : ManyWoodin V) (hP : P = condP δ ∨ P = condQ δ)
    (hJ : IsGen P (towerRel P) J) (hW : IsGenExt J W i) {π : V → W} (hπ : IsUltMap J i π) {a : V} (ha : a ∈ J) :
    π (lam a fun _ => uBs V) = uBs W := by
  sorry

/-- **Theorem 3.7**, conditional on three assumed results. If there are a supercompact cardinal and a proper class of Woodin cardinals, then
`Γ^∞ = L(ℝ, Γ^∞) ∩ P(ℝ)`. -/
theorem theorem3_7 (h46 : Steel.Corollary4_6.{u}) (hH : Larson.Agreement.{u}) (hWS : Woodin.WeakSealing.{u})
    {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ : V} (hδ : IsSupercompact δ) (hW : ManyWoodin V) : Sealed V := by
  sorry

/-- **Corollary 3.8**, conditional on four assumed results. If `V = Ultimate-L`, there is no supercompact cardinal. -/
theorem corollary3_8 (h46 : Steel.Corollary4_6.{u}) (hH : Larson.Agreement.{u}) (hWS : Woodin.WeakSealing.{u}) (hNS : Woodin.NotSealed.{u})
    {V : Type u} [L.Structure V] [Countable V] [IsZFC V] (hU : IsUltimateL V) : ¬ ∃ δ : V, IsSupercompact δ := by
  sorry

/-- The main step of Corollary 3.9, conditional on four assumed results. A weak extender model `N` for the supercompactness of `δ` does not satisfy
`V = Ultimate-L`. -/
theorem not_isUltimateL_of_weakExtender (h46 : Steel.Corollary4_6.{u}) (hH : Larson.Agreement.{u}) (hWS : Woodin.WeakSealing.{u})
    (hNS : Woodin.NotSealed.{u}) {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {N : V → Prop} {δ : V} (h : IsWeakExtenderModel N δ) :
    haveI := h.zfc
    ¬ IsUltimateL (classSub N) := by
  sorry

/-- **Corollary 3.9**, conditional on four assumed results. If ZFC with an extendible cardinal is consistent, the Ultimate-L Conjecture fails. -/
theorem corollary3_9 (h46 : Steel.Corollary4_6.{u}) (hH : Larson.Agreement.{u}) (hWS : Woodin.WeakSealing.{u}) (hNS : Woodin.NotSealed.{u})
    (hcon : ∃ (W : Type u) (_ : L.Structure W) (_ : Countable W) (_ : IsZFC W), ∃ κ : W, IsExtendible κ) :
    ¬ UltimateLConjecture.{u} := by
  sorry

end UltimateLChallenge
