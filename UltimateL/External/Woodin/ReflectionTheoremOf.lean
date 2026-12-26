module

public import UltimateL.Basic.Suslin.GoodTreeDefs
public import UltimateL.Basic.Suslin.LargerModel
public import UltimateL.Basic.Suslin.SecondPeriodicity
public import UltimateL.Basic.Suslin.SuslinTopDefs
public import UltimateL.Basic.Suslin.TraceList
public import UltimateL.External.Woodin.NotSealedProof

/-!
# The reflection theorem from a good tree

Let `V` be a countable model of ZFC with arbitrarily large Woodin cardinals in which every set of reals of `L(ℝ, Γ^∞)` is universally Baire, let `A` be universally Baire, and let `W = L(A, ℝ)`. The
class of the reflection theorem for `W` is the class of the sets of reals that are Suslin and co-Suslin in `W`.

* `isGood_SCS`: in a model of AD and dependent choice for the reals, this class is good if its members have uniformizations in it (`UnifSCS`).
* `TheoremR`: if `W` has a good tree for the largest Suslin cardinal, then the class reflects the real formulas that hold for some set of reals of `W`. The lists of reals of the good tree `T` are the
  lists `trS T κ` of the traces of types over `T`; by `captured_of_not_isSuslin` they capture every set of reals of `W`.
* `reflectionTheorem_of`: the reflection theorem follows from `TheoremR` and from a good tree and uniformizations in `W`.
* `TheoremB1`: a model `W` of AD and DC in which some set of reals is not Suslin has a largest class of Suslin sets, if it is a submodel of a model of AD and DC with the same reals and ordinals in
  which every set of reals of `W` is Suslin and co-Suslin. `TheoremI1`: a largest class of Suslin sets gives a good tree for the largest Suslin cardinal, with the lists of the traces of types.
* `reflectionTheorem_of_suslinTop`: the reflection theorem follows from `TheoremR`, `TheoremB1` and `TheoremI1`. The larger model is given by `IsUB.exists_larger`, and the set that is not Suslin by
  `AD.exists_not_isSuslin`.

## References

* W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic*, Singapore, 2019, Remark 4.4.
* J. R. Steel, *The derived model theorem*.
* P. B. Larson, *Extensions of the axiom of determinacy*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### The Suslin and co-Suslin sets -/

/-- Each relation between reals that is Suslin and co-Suslin has a uniformization that is Suslin and co-Suslin. -/
def UnifSCS (V : Type u) [L.Structure V] [IsZF V] : Prop :=
  ∀ E : V, SCS E → ∃ F, SCS F ∧ F ⊆ E ∧ ∀ y, y ∈ Rl V → (∃ z, z ∈ Rl V ∧ jn y z ∈ E) → ∃! z, z ∈ Rl V ∧ jn y z ∈ F

/-- The Suslin and co-Suslin sets are a good class in a model of AD and dependent choice for the reals, if they have uniformizations. -/
theorem isGood_SCS {V : Type u} [L.Structure V] [IsZF V] (h : AD V) (hd : DCon (Rl V)) (hU : UnifSCS V) : IsGood (SCS (V := V)) where
  sub _ hE := hE.1.subset
  arith φ _ := (h.isRealClass_SCS hd).real ((h.isRealClass_SCS hd).opn _ isOpenR_empty) φ
  compl := (h.isRealClass_SCS hd).compl
  inter := (h.isRealClass_SCS hd).inter
  pre := (h.isRealClass_SCS hd).pre
  ex := (h.isRealClass_SCS hd).ex
  unif := hU

/-! ### The hypotheses -/

/-- **Reflection from a good tree.** Let `V` be a countable model of ZFC with arbitrarily large inaccessible cardinals, and let `L(A, ℝ)` be a model of AD in which there is a good tree for the largest
Suslin cardinal, whose lists of reals are the traces of types over the tree. If a real formula holds in `L(A, ℝ)` at a real for some set of reals, then it holds there for a set
that is Suslin and co-Suslin in `L(A, ℝ)`. -/
def TheoremR : Prop := ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (A : V), (∀ α : V, IsOrd α → ∃ μ : V, IsInacc μ ∧ α ∈ μ) → A ⊆ Rl V →
  AD (classSub (InL (opair A (Rl V)))) → (∃ (e : Fin 5 → ℕ) (κ T : classSub (InL (opair A (Rl V)))), IsGT e κ T (trS T κ) ∧ Last κ T) →
  ReflectsGood (SCS (V := classSub (InL (opair A (Rl V)))))

/-- **The largest class of Suslin sets.** A model of AD and DC in which some set of reals is not Suslin has a largest class of Suslin sets, if it is a submodel of a model of AD and DC with the same
reals and ordinals in which all its sets of reals are Suslin and co-Suslin. -/
def TheoremB1 : Prop := ∀ (W W' : Type u) [L.Structure W] [L.Structure W'] [IsZF W] [IsZF W'] [Countable W] [Countable W'] (e : EndEmb W W'), AD W → DC W → e.IsLarger →
  (∃ E : W, E ⊆ Rl W ∧ ¬ IsSuslin E) → Nonempty (SuslinTop W)

/-- **The good tree.** In a model of AD and DC with a largest class of Suslin sets there is a good tree for the largest Suslin cardinal, whose lists of reals are the traces of types over the
tree. -/
def TheoremI1 : Prop := ∀ (W : Type u) [L.Structure W] [IsZF W] [Countable W], AD W → DC W → SuslinTop W → ∃ (e : Fin 5 → ℕ) (κ T : W), IsGT e κ T (trS T κ) ∧ Last κ T

end SetModel

namespace UltimateL.Woodin

open SetModel

universe u

/-! ### The reflection theorem -/

/-- **The reflection theorem** for `L(A, ℝ)`, from reflection for models with a good tree, and from a good tree and uniformizations in `L(A, ℝ)`. -/
theorem reflectionTheorem_of (hR : TheoremR.{u})
    (hG : ∀ (V : Type u) [L.Structure V] [Countable V] [IsZFC V] (A : V), ManyWoodin V → Sealed V → IsUB A → AD (classSub (InL (opair A (Rl V)))) →
      (∃ (e : Fin 5 → ℕ) (κ T : classSub (InL (opair A (Rl V)))), IsGT e κ T (trS T κ) ∧ Last κ T) ∧ UnifSCS (classSub (InL (opair A (Rl V))))) :
    ReflectionTheorem.{u} := fun V _ _ _ hW hS A hA => by
  have had := ad_of_sealed hW hS hA
  obtain ⟨hT, hU⟩ := hG V A hW hS hA had
  exact ⟨SCS, isGood_SCS had (InL.dc hA.1 _) hU, hR V A (fun α hα => (hW α hα).imp fun _ h => ⟨h.2.1, h.1⟩) hA.1 had hT, fun _ hE => hE.1⟩

/-- A largest class of Suslin sets in `L(A, ℝ)`, for a universally Baire set `A`. -/
theorem nonempty_suslinTop (hB : TheoremB1.{u}) {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {A : V} (hW : ManyWoodin V) (hS : Sealed V) (hA : IsUB A) :
    Nonempty (SuslinTop (classSub (InL (opair A (Rl V))))) := by
  obtain ⟨B, -, h, h1⟩ := hA.exists_larger hW fun E hE hER => (hS E).2 ⟨hE, hER⟩
  have had := ad_of_sealed hW hS hA
  exact hB _ _ _ had (InL.dc hA.1) h1 (had.exists_not_isSuslin (A := InL.set A) fun E _ => InL.isODR hA.1 E)

/-- **The reflection theorem** for `L(A, ℝ)`, from the largest class of Suslin sets, the good tree, and reflection for models with a good tree. -/
theorem reflectionTheorem_of_suslinTop (hR : TheoremR.{u}) (hB : TheoremB1.{u}) (hT : TheoremI1.{u}) : ReflectionTheorem.{u} :=
  reflectionTheorem_of hR fun _ _ _ _ _ hW hS hA had => (nonempty_suslinTop hB hW hS hA).elim fun S => ⟨hT _ had (InL.dc hA.1) S, S.unif⟩

/-- **If `V = Ultimate-L`, then `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)`**, from the largest class of Suslin sets, the good tree, and reflection for models with a good tree. -/
theorem notSealed_of_suslinTop (hR : TheoremR.{u}) (hB : TheoremB1.{u}) (hT : TheoremI1.{u}) : NotSealed.{u} := notSealed (reflectionTheorem_of_suslinTop hR hB hT)

end UltimateL.Woodin
