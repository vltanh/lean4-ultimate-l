module

public import UltimateL.Basic.HODWoodin.ConeInaccessible
public import UltimateL.Basic.HODWoodin.BoundedWoodin

/-!
# The cardinal successor of the reals of a degree is a Woodin cardinal

`V` is a model of ZF and AD, `q` is a finite sequence of `Y`-degrees, `Θ_d` is the cardinal successor of the reals of the model `H_d` of the degree `d`, and `K_p` is the model of the sets
that are hereditarily ordinal definable from `Y` and `p = q ⌢ d`.

* `CnWoodin Y`: for each `q` and for a cone of degrees `d`, `Θ_d` is a Woodin cardinal of `K_p` with bounded witnesses.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 5.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **`Θ_d` is a Woodin cardinal of `K_p`**, for `p = q ⌢ d` and a cone. -/
def CnWoodin (Y : V) : Prop := ∀ q, q ∈ FinSeq (𝔻 Y) →
  Cn (DY Y) fun x => relP (HD (opair Y (snoc q (dgr Y x)))) (fun _ (c : Fin 1 → _) => IsWoodinB (c 0)) ![ThD Y (dgr Y x)]

end SetModel
