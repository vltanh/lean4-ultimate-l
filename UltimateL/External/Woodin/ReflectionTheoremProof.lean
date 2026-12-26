module

public import UltimateL.Basic.Reflection.Setting
public import UltimateL.Basic.Suslin.GoodTree
public import UltimateL.External.Woodin.ReflectionTheoremOf

/-!
# The reflection theorem from the largest class of Suslin sets

* `theoremR`: a real formula that holds in `L(A, ℝ)` for some set of reals holds there for a set that is Suslin and co-Suslin, if `L(A, ℝ)` has a good tree for the largest Suslin cardinal.
* `theoremI1`: a largest class of Suslin sets gives a good tree for the largest Suslin cardinal.
* `reflectionTheorem_of_theoremB1` and `notSealed_of_theoremB1`: the reflection theorem, and the theorem that the universally Baire sets are not sealed if `V = Ultimate-L`, from the existence of a
  largest class of Suslin sets (`TheoremB1`).

## References

* W. H. Woodin, *Notes for the IMS Summer School in Mathematical Logic*, Singapore, 2019, Remark 4.4.
* J. R. Steel, *The derived model theorem*, Sections 6 and 7.
-/

@[expose] public section

namespace SetModel

universe u

/-- **Reflection from a good tree** for `L(A, ℝ)`. -/
theorem theoremR : TheoremR.{u} := fun _ _ _ _ _ hin hA hAD hT => reflectsGood_SCS hin hA hAD hT

/-- **The good tree** for the largest Suslin cardinal. -/
theorem theoremI1 : TheoremI1.{u} := fun _ _ _ _ h _ S => S.exists_isGT h

end SetModel

namespace UltimateL.Woodin

open SetModel

universe u

/-- **The reflection theorem** for `L(A, ℝ)`, from the existence of a largest class of Suslin sets. -/
theorem reflectionTheorem_of_theoremB1 (hB : TheoremB1.{u}) : ReflectionTheorem.{u} := reflectionTheorem_of_suslinTop theoremR hB theoremI1

/-- **If `V = Ultimate-L`, then `Γ^∞ ≠ L(ℝ, Γ^∞) ∩ P(ℝ)`**, from the existence of a largest class of Suslin sets. -/
theorem notSealed_of_theoremB1 (hB : TheoremB1.{u}) : NotSealed.{u} := notSealed (reflectionTheorem_of_theoremB1 hB)

end UltimateL.Woodin
