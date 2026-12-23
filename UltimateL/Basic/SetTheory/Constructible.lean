module

public import UltimateL.Basic.SetTheory.Satisfaction
public import UltimateL.Basic.SetTheory.UniformRecursion

/-!
# The constructible universe over a set, and its hereditarily ordinal definable sets

* `PDef M` is the set of the subsets of `M` that are definable with parameters in `(M, ∈)`.
* `Lv X α` is the level `L_α(X)` of the constructible hierarchy that starts from the transitive closure of `{X}`, with the
  equations `Lv_empty`, `Lv_succ` and `Lv_lim`, and `InL X` is the class `L(X)`.
* `IsODL X` and `IsHODL X` are the classes of the ordinal definable sets and of the hereditarily ordinal definable sets,
  both computed in `L(X)`: definability from ordinals is in the levels `V_α ∩ L(X)` of the cumulative hierarchy of `L(X)`.
* `EndEmb.map_Lv`: the levels are absolute between transitive models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-! ### Definable subsets -/

/-- The set of the subsets of `M` that are definable with parameters in `(M, ∈)`. -/
noncomputable def PDef (M : V) : V := sep (power M) fun y => ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ FinSeq M ∧
  ∀ x, x ∈ M → (x ∈ y ↔ snoc s x ∈ Sat M c)

@[defn] protected theorem DT.PDef {f : (Fin n → V) → V} (hf : DT f) : DT fun c => PDef (f c) := by
  unfold SetModel.PDef; prove_def

theorem mem_PDef {M y : V} : y ∈ PDef M ↔ y ⊆ M ∧ ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ FinSeq M ∧
    ∀ x, x ∈ M → (x ∈ y ↔ snoc s x ∈ Sat M c) := by rw [PDef, mem_sep, mem_power]

/-- A subset of `M` defined in `(M, ∈)` by a formula of the language of set theory is in `PDef M`. -/
theorem mem_PDef_of_formula {M y : V} (hy : y ⊆ M) {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) {c : Fin n → V}
    (hc : ∀ i, c i ∈ M) (h : ∀ x, x ∈ M → (x ∈ y ↔ RIn M φ (Fin.snoc c x))) : y ∈ PDef M := by
  refine mem_PDef.2 ⟨hy, code φ, code_mem_Vs φ, sq c, sq_mem_FinSeq hc, fun x hx => ?_⟩
  rw [h x hx, ← sq_mem_Sat φ fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hx
    · simpa using hc i]
  simp [sq]

theorem subset_PDef {M : V} (hM : IsTrans M) : M ⊆ PDef M := fun x hx =>
  mem_PDef_of_formula (hM x hx) (n := 1) (Term.var (Sum.inr 1) ∈' Term.var (Sum.inr 0)) (c := ![x])
    (fun i => by fin_cases i; exact hx) fun _ _ => Iff.rfl

theorem isTrans_PDef {M : V} (hM : IsTrans M) : IsTrans (PDef M) := fun _ hy z hz =>
  subset_PDef hM z ((mem_PDef.1 hy).1 z hz)

/-! ### The hierarchy -/

/-- The level `L_α(X)` of the constructible hierarchy over `X`. -/
noncomputable def Lv (X α : V) : V := recV (fun α g => tc (upair X X) ∪ bigU α fun β => PDef (app g β)) α

@[defn] protected theorem DT.Lv {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => Lv (f c) (g c) := by
  unfold SetModel.Lv; prove_def

theorem Lv_eq (X α : V) : Lv X α = tc (upair X X) ∪ bigU α fun β => PDef (Lv X β) := by
  rw [Lv, recV_eq]
  exact congrArg _ (bigU_congr fun β hβ => by rw [app_lam hβ]; rfl)

theorem mem_Lv {X α x : V} : x ∈ Lv X α ↔ x ∈ tc (upair X X) ∨ ∃ β, β ∈ α ∧ x ∈ PDef (Lv X β) := by
  rw [Lv_eq, mem_union, mem_bigU]

theorem Lv_empty (X : V) : Lv X ∅ = tc (upair X X) := ext fun x => by rw [mem_Lv]; simp

theorem isTrans_Lv (X α : V) : IsTrans (Lv X α) := by
  refine mem_induction (P := fun α => IsTrans (Lv X α)) (by prove_def) (fun α ih y hy z hz => ?_) α
  rcases mem_Lv.1 hy with h | ⟨β, hβ, h⟩
  · exact mem_Lv.2 (.inl (isTrans_tc _ y h z hz))
  · exact mem_Lv.2 (.inr ⟨β, hβ, isTrans_PDef (ih β hβ) y h z hz⟩)

theorem Lv_mono {X α β : V} (h : α ⊆ β) : Lv X α ⊆ Lv X β := fun _ hx =>
  mem_Lv.2 ((mem_Lv.1 hx).imp_right fun ⟨γ, hγ, hx⟩ => ⟨γ, h γ hγ, hx⟩)

theorem Lv_succ {X α : V} (hα : IsOrd α) : Lv X (succ α) = PDef (Lv X α) := by
  have h0 := subset_PDef (isTrans_Lv X α)
  refine ext fun x => ⟨fun hx => ?_, fun hx => mem_Lv.2 (.inr ⟨α, mem_succ.2 (.inr rfl), hx⟩)⟩
  rcases mem_Lv.1 hx with h1 | ⟨β, hβ, h1⟩
  · exact h0 x (mem_Lv.2 (.inl h1))
  · rcases mem_succ.1 hβ with h2 | rfl
    · exact h0 x (mem_Lv.2 (.inr ⟨β, h2, h1⟩))
    · exact h1

theorem Lv_lim {X α : V} (hα : IsLim α) : Lv X α = bigU α (Lv X) := ext fun x => by
  rw [mem_bigU]
  constructor
  · intro hx
    rcases mem_Lv.1 hx with hx | ⟨β, hβ, hx⟩
    · obtain ⟨β, hβ⟩ := hα.2.1
      exact ⟨β, hβ, mem_Lv.2 (.inl hx)⟩
    · exact ⟨succ β, hα.2.2 β hβ, by rwa [Lv_succ (hα.1.mem hβ)]⟩
  · rintro ⟨β, hβ, hx⟩; exact Lv_mono (hα.1.1 β hβ) x hx

/-- The class `L(X)`. -/
def InL (X x : V) : Prop := ∃ α, IsOrd α ∧ x ∈ Lv X α

@[defn] protected theorem DP.inL {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => InL (f c) (g c) := by
  unfold InL; prove_def

theorem InL.mem {X x y : V} (hx : InL X x) (hy : y ∈ x) : InL X y :=
  let ⟨α, hα, h⟩ := hx; ⟨α, hα, isTrans_Lv X α x h y hy⟩

theorem inL_of_mem_tc {X x : V} (h : x ∈ tc (upair X X)) : InL X x := ⟨∅, isOrd_empty, by rwa [Lv_empty]⟩

theorem inL_self (X : V) : InL X X := inL_of_mem_tc (subset_tc _ _ (by simp))

theorem inL_left (x y : V) : InL (opair x y) x :=
  ((inL_self (opair x y)).mem (y := upair x x) (by simp [opair])).mem (by simp)

theorem inL_right (x y : V) : InL (opair x y) y :=
  ((inL_self (opair x y)).mem (y := upair x y) (by simp [opair])).mem (by simp)

/-! ### Hereditarily ordinal definable sets of `L(X)` -/

/-- The class of the ordinal definable sets of `L(X)`: the sets `z ∈ L(X)` that for some ordinal `α` are defined in the
structure `(V_α ∩ L(X), ∈)` from finitely many ordinals below `α`. -/
def IsODL (X z : V) : Prop := ∃ α, IsOrd α ∧ z ∈ sep (Vs α) (InL X) ∧ ∃ c, c ∈ Vs (omega : V) ∧ ∃ s, s ∈ FinSeq α ∧
  ∀ y, y ∈ sep (Vs α) (InL X) → (y = z ↔ snoc s y ∈ Sat (sep (Vs α) (InL X)) c)

@[defn] protected theorem DP.isODL {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsODL (f c) (g c) := by
  unfold IsODL; prove_def

/-- The class of the hereditarily ordinal definable sets of `L(X)`: every element of the transitive closure of `{x}` is ordinal
definable in `L(X)`. -/
def IsHODL (X x : V) : Prop := ∀ z, z ∈ tc (upair x x) → IsODL X z

@[defn] protected theorem DP.isHODL {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsHODL (f c) (g c) := by
  unfold IsHODL; prove_def

end Defs

/-! ### Absoluteness -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] (e : EndEmb W U)

@[simp] theorem map_PDef (M : W) : e (PDef M) = PDef (e M) := e.eq_of fun u => by
  rw [mem_PDef]
  constructor
  · rintro ⟨h1, c, hc, s, hs, h⟩
    rw [← e.map_Vs_omega] at hc
    rw [← e.map_FinSeq] at hs
    obtain ⟨c, hc', rfl⟩ := e.mem_map.1 hc
    obtain ⟨s, hs', rfl⟩ := e.mem_map.1 hs
    have h2 : ∀ x, x ∈ sep M (fun x => snoc s x ∈ Sat M c) ↔ x ∈ M ∧ snoc s x ∈ Sat M c := fun x => mem_sep
    refine ⟨sep M fun x => snoc s x ∈ Sat M c, mem_PDef.2 ⟨fun x hx => ((h2 x).1 hx).1, c, hc', s, hs', fun x hx => by
      rw [h2, and_iff_right hx]⟩, ?_⟩
    rw [e.map_sep (P' := fun x => snoc (e s) x ∈ Sat (e M) (e c)) fun x _ => by rw [← map_snoc, ← map_Sat, e.mem_iff] ]
    exact ext fun x => by rw [mem_sep]; exact ⟨fun hx => ⟨h1 x hx, (h x (h1 x hx)).1 hx⟩, fun hx => (h x hx.1).2 hx.2⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, c, hc, s, hs, h⟩ := mem_PDef.1 hy
    refine ⟨e.subset_iff.2 h1, e c, by rw [← e.map_Vs_omega, e.mem_iff]; exact hc, e s, by
      rw [← map_FinSeq, e.mem_iff]; exact hs, e.forall_mem.2 fun x hx => ?_⟩
    rw [e.mem_iff, h x hx, ← map_snoc, ← map_Sat, e.mem_iff]

/-- The levels of the constructible hierarchy over a set are absolute. -/
@[simp] theorem map_Lv (X α : W) : e (Lv X α) = Lv (e X) (e α) :=
  e.map_recV (fun α g _ => by
    rw [map_union, map_tc, map_upair, e.map_bigU (F' := fun β => PDef (app (e g) β)) fun β _ => by simp]) α

/-- When the two models have the same ordinals, `L(X)` is absolute. -/
theorem inL_iff (he : ∀ α : U, IsOrd α → ∃ β, e β = α) {X x : W} : InL (e X) (e x) ↔ InL X x := by
  constructor
  · rintro ⟨α, hα, h⟩
    obtain ⟨β, rfl⟩ := he α hα
    exact ⟨β, e.isOrd_iff.1 hα, by rwa [← map_Lv, e.mem_iff] at h⟩
  · rintro ⟨α, hα, h⟩
    exact ⟨e α, e.isOrd_iff.2 hα, by rwa [← map_Lv, e.mem_iff]⟩

/-- When the two models have the same ordinals, all elements of `L(X)` of the larger model are in the smaller one. -/
theorem exists_of_inL (he : ∀ α : U, IsOrd α → ∃ β, e β = α) {X : W} {u : U} (h : InL (e X) u) : ∃ x, u = e x := by
  obtain ⟨α, hα, h⟩ := h
  obtain ⟨β, rfl⟩ := he α hα
  rw [← map_Lv] at h
  exact e.exists_eq' _ _ h

end EndEmb

end SetModel
