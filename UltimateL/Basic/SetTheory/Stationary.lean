module

public import UltimateL.Basic.SetTheory.Cardinals
public import UltimateL.Basic.Ultrapower.Los

/-!
# Finite subsets and stationary sets

* `fins X` is the set of finite subsets of `X`: the least family that contains `∅` and is closed
  under adding an element of `X`.
* `IsStat a`: the set `a` is stationary in the power set of `⋃ a`: for every function `F` from finite
  subsets of `⋃ a` to finite subsets of `⋃ a`, some `x ∈ a` is closed under `F`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Z

variable [IsZ V]

/-- The set of finite subsets of `X`. -/
noncomputable def fins (X : V) : V := sep (power X) fun s =>
  ∀ C : V, ∅ ∈ C → (∀ t, t ∈ C → ∀ x, x ∈ X → t ∪ upair x x ∈ C) → s ∈ C

@[defn] protected theorem DT.fins {f : (Fin n → V) → V} (hf : DT f) : DT fun c => fins (f c) := by
  unfold SetModel.fins; prove_def

theorem mem_fins {X s : V} : s ∈ fins X ↔ s ⊆ X ∧
    ∀ C : V, ∅ ∈ C → (∀ t, t ∈ C → ∀ x, x ∈ X → t ∪ upair x x ∈ C) → s ∈ C := by
  rw [fins, mem_sep, mem_power]

theorem empty_mem_fins (X : V) : ∅ ∈ fins X :=
  mem_fins.2 ⟨fun x hx => (notMem_empty x hx).elim, fun _ h _ => h⟩

theorem insert_mem_fins {X s x : V} (hs : s ∈ fins X) (hx : x ∈ X) : s ∪ upair x x ∈ fins X := by
  obtain ⟨h1, h2⟩ := mem_fins.1 hs
  refine mem_fins.2 ⟨fun z hz => ?_, fun C h0 hC => hC s (h2 C h0 hC) x hx⟩
  rcases mem_union.1 hz with h | h
  · exact h1 z h
  · rw [mem_upair, or_self] at h; exact h ▸ hx

/-- Induction on finite subsets, for definable predicates. -/
theorem fins_induction {X : V} {P : V → Prop} (h0 : P ∅)
    (hs : ∀ s x, s ∈ fins X → x ∈ X → P s → P (s ∪ upair x x)) {s : V} (h : s ∈ fins X)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : P s := by
  have hmem : ∀ t, t ∈ sep (fins X) P ↔ t ∈ fins X ∧ P t := fun t => mem_sep hP
  refine ((hmem s).1 ((mem_fins.1 h).2 _ ((hmem _).2 ⟨empty_mem_fins X, h0⟩) fun t ht x hx => ?_)).2
  obtain ⟨h1, h2⟩ := (hmem t).1 ht
  exact (hmem _).2 ⟨insert_mem_fins h1 hx, hs t x h1 hx h2⟩

theorem singleton_mem_fins {X x : V} (hx : x ∈ X) : upair x x ∈ fins X := by
  have := insert_mem_fins (empty_mem_fins X) hx
  rwa [show (∅ : V) ∪ upair x x = upair x x from ext fun z => by simp] at this

theorem union_mem_fins {X s t : V} (hs : s ∈ fins X) (ht : t ∈ fins X) : s ∪ t ∈ fins X := by
  refine fins_induction (P := fun t => s ∪ t ∈ fins X) ?_ (fun t x _ hx ih => ?_) ht
  · rwa [show s ∪ ∅ = s from ext fun z => by simp]
  · rw [show s ∪ (t ∪ upair x x) = (s ∪ t) ∪ upair x x from ext fun z => by simp [or_assoc]]
    exact insert_mem_fins ih hx

theorem fins_mono {X Y : V} (h : X ⊆ Y) : fins X ⊆ fins Y := fun s hs => by
  refine fins_induction (P := fun s => s ∈ fins Y) (empty_mem_fins Y) (fun t x _ hx ih => ?_) hs
  exact insert_mem_fins ih (h x hx)

theorem fins_subset {X s : V} (h : s ∈ fins X) : s ⊆ X := (mem_fins.1 h).1

/-- A finite subset of `Y` that is contained in `X` is a finite subset of `X`. -/
theorem mem_fins_of_subset {X Y s : V} (hs : s ∈ fins Y) (h : s ⊆ X) : s ∈ fins X := by
  have key : s ∩ X ∈ fins X := by
    refine fins_induction (P := fun s => s ∩ X ∈ fins X) ?_ (fun t x _ hx ih => ?_) hs
    · rw [show (∅ : V) ∩ X = ∅ from ext fun z => by simp]; exact empty_mem_fins X
    · by_cases hxX : x ∈ X
      · rw [show (t ∪ upair x x) ∩ X = (t ∩ X) ∪ upair x x from ext fun z => by
          simp only [mem_inter, mem_union, mem_upair, or_self]
          constructor
          · rintro ⟨h | rfl, h'⟩ <;> tauto
          · rintro (h | rfl) <;> tauto]
        exact insert_mem_fins ih hxX
      · rwa [show (t ∪ upair x x) ∩ X = t ∩ X from ext fun z => by
          simp only [mem_inter, mem_union, mem_upair, or_self]
          constructor
          · rintro ⟨h | rfl, h'⟩ <;> tauto
          · tauto]
  rwa [inter_eq_left_of h] at key

/-- The set `x` is closed under the function `F` on finite sets. -/
def ClosedUnder (F x : V) : Prop := ∀ s, s ∈ fins x → app F s ⊆ x

@[defn] protected theorem DP.closedUnder {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => ClosedUnder (f c) (g c) := by unfold ClosedUnder; prove_def

/-- The set `a` is stationary in the power set of `⋃ a`. -/
def IsStat (a : V) : Prop :=
  ∀ F, IsFunc F (fins (sUnion a)) (fins (sUnion a)) → ∃ x, x ∈ a ∧ ClosedUnder F x

@[defn] protected theorem DP.isStat {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsStat (f c) := by unfold IsStat; prove_def

end Z

variable [IsZFC V]

theorem IsStat.nonempty {a : V} (h : IsStat a) : ∃ x, x ∈ a := by
  obtain ⟨x, hx, -⟩ := h (lam (fins (sUnion a)) fun _ => ∅)
    ((isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact empty_mem_fins _)
  exact ⟨x, hx⟩

/-- Closure under two functions is closure under one. -/
theorem exists_closedUnder_and {X F G : V} (hF : IsFunc F (fins X) (fins X))
    (hG : IsFunc G (fins X) (fins X)) : ∃ H, IsFunc H (fins X) (fins X) ∧
      ∀ x, x ⊆ X → ClosedUnder H x → ClosedUnder F x ∧ ClosedUnder G x := by
  refine ⟨lam (fins X) fun s => app F s ∪ app G s, (isFn_lam _).isFunc fun s hs => ?_,
    fun x hx h => ⟨fun s hs z hz => ?_, fun s hs z hz => ?_⟩⟩
  · rw [app_lam hs]; exact union_mem_fins (hF.app_mem hs) (hG.app_mem hs)
  all_goals
    refine h s hs z ?_
    rw [app_lam (fins_mono hx s hs)]
    simp [hz]

/-- If a part of `a` is not stationary with the same union, then a function on `⋃ a` has no closure
point in this part. -/
theorem exists_avoid {a : V} {E : V → Prop} (hE : DP fun c : Fin 1 → V => E (c 0))
    (h : ¬ (IsStat (sep a E) ∧ sUnion (sep a E) = sUnion a)) :
    ∃ F, IsFunc F (fins (sUnion a)) (fins (sUnion a)) ∧ ∀ x, x ∈ a → E x → ¬ ClosedUnder F x := by
  have hmem : ∀ x, x ∈ sep a E ↔ x ∈ a ∧ E x := fun x => mem_sep hE
  by_cases hU : sUnion (sep a E) = sUnion a
  · have : ¬ IsStat (sep a E) := fun h' => h ⟨h', hU⟩
    unfold IsStat at this
    push Not at this
    obtain ⟨F, hF, h'⟩ := this
    rw [hU] at hF
    exact ⟨F, hF, fun x hx hEx => h' x ((hmem x).2 ⟨hx, hEx⟩)⟩
  · have : ∃ z, z ∈ sUnion a ∧ z ∉ sUnion (sep a E) := by
      by_contra hcon
      push Not at hcon
      refine hU (Subset.antisymm (fun z hz => ?_) hcon)
      obtain ⟨x, hx, hzx⟩ := mem_sUnion.1 hz
      exact mem_sUnion.2 ⟨x, ((hmem x).1 hx).1, hzx⟩
    obtain ⟨z, hz, hz'⟩ := this
    refine ⟨lam (fins (sUnion a)) fun _ => upair z z, (isFn_lam _).isFunc fun s hs => ?_,
      fun x hx hEx hcl => hz' (mem_sUnion.2 ⟨x, (hmem x).2 ⟨hx, hEx⟩, ?_⟩)⟩
    · rw [app_lam hs]; exact singleton_mem_fins hz
    · refine hcl ∅ (empty_mem_fins x) z ?_
      rw [app_lam (empty_mem_fins _)]; simp

/-- If `a` is stationary and is split in two parts, one of them is stationary with the same union. -/
theorem IsStat.split {a : V} (h : IsStat a) {D : V → Prop}
    (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) :
    (IsStat (sep a D) ∧ sUnion (sep a D) = sUnion a) ∨
      (IsStat (sep a fun x => ¬ D x) ∧ sUnion (sep a fun x => ¬ D x) = sUnion a) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨F, hF, h1⟩ := exists_avoid hD hcon.1
  obtain ⟨G, hG, h2⟩ := exists_avoid hD.not hcon.2
  obtain ⟨H, hH, h3⟩ := exists_closedUnder_and hF hG
  obtain ⟨x, hx, hxH⟩ := h H hH
  obtain ⟨h4, h5⟩ := h3 x (subset_sUnion hx) hxH
  by_cases hDx : D x
  · exact h1 x hx hDx h4
  · exact h2 x hx hDx h5

end SetModel
