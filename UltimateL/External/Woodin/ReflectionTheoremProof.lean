module

public import UltimateL.Basic.Reflection.Setting
public import UltimateL.Basic.Suslin.GoodTree
public import UltimateL.Basic.Suslin.LargerModel
public import UltimateL.Basic.Suslin.LargestSuslin
public import UltimateL.Basic.Suslin.SecondPeriodicity
public import UltimateL.External.Woodin.NotSealedProof

/-!
# The reflection theorem for `L(A, ℝ)`

Let `V` be a countable model of ZFC with arbitrarily large Woodin cardinals in which every set of reals of `L(ℝ, Γ^∞)` is universally Baire, let `A` be universally Baire, and let `W = L(A, ℝ)`. The
class of the reflection theorem for `W` is the class of the sets of reals that are Suslin and co-Suslin in `W`.

* `isGood_SCS`: in a model of AD and dependent choice for the reals, this class is good if its members have uniformizations in it (`UnifSCS`).
* `nonempty_suslinTop`: `W` has a largest class of Suslin sets. It is a submodel of a model of AD and DC with the same reals and ordinals in which all its sets of reals are Suslin and co-Suslin
  (`IsUB.exists_larger`), and some set of reals of `W` is not Suslin in `W` (`AD.exists_not_isSuslin`).
* `reflectionTheorem`: the reflection theorem. The largest class of Suslin sets gives uniformizations and a good tree (`SuslinTop.exists_isGT`), and with the good tree the class reflects the real
  formulas that hold for some set of reals of `W` (`reflectsGood_SCS`).
* `notSealed`: if `V = Ultimate-L`, then `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)`.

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

end SetModel

namespace UltimateL.Woodin

open SetModel

universe u

/-! ### The reflection theorem -/

/-- A largest class of Suslin sets in `L(A, ℝ)`, for a universally Baire set `A`. -/
theorem nonempty_suslinTop {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {A : V} (hW : ManyWoodin V) (hS : Sealed V) (hA : IsUB A) :
    Nonempty (SuslinTop (classSub (InL (opair A (Rl V))))) := by
  obtain ⟨B, -, h, h1⟩ := hA.exists_larger hW fun E hE hER => (hS E).2 ⟨hE, hER⟩
  have had := ad_of_sealed hW hS hA
  exact AD.nonempty_suslinTop had (InL.dc hA.1) h1 (had.exists_not_isSuslin (A := InL.set A) fun E _ => InL.isODR hA.1 E)

/-- **The reflection theorem** for `L(A, ℝ)`: for a universally Baire set `A` the Suslin and co-Suslin sets of `L(A, ℝ)` are a good class that reflects the real formulas. -/
theorem reflectionTheorem : ReflectionTheorem.{u} := fun V _ _ _ hW hS A hA => by
  have had := ad_of_sealed hW hS hA
  obtain ⟨S⟩ := nonempty_suslinTop hW hS hA
  exact ⟨SCS, isGood_SCS had (InL.dc hA.1 _) S.unif, reflectsGood_SCS (fun α hα => (hW α hα).imp fun _ h => ⟨h.2.1, h.1⟩) hA.1 had (S.exists_isGT had), fun _ hE => hE.1⟩

/-- **Woodin, Remark 4.4** (`woodin:wellorder`): if `V = Ultimate-L`, then `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)`, that is, some set of reals of `L(ℝ, Γ^∞)` is not universally Baire. -/
theorem notSealed : NotSealed.{u} := notSealed_of_reflectionTheorem reflectionTheorem

end UltimateL.Woodin
