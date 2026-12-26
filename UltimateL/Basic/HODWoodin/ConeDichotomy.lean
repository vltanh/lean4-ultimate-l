module

public import UltimateL.Basic.HODWoodin.ConeInaccessible
public import UltimateL.Basic.HODWoodin.StrongNormalityCore

/-!
# The dichotomy for the reflection function on a cone

`V` is a model of ZF and AD, and `H_d` is the model of the sets that are hereditarily ordinal definable from `Y` and an element of the `Y`-degree `d`.
-/

@[expose] public section

namespace SetModel

universe u

/-! ### Families of data for the reflection function -/

/-- The data of a reflection function: `c 1` is a structure on `V_Θ` for `Θ = c 0`, its base is `c 3`, and `c 2` is an ordinal below `Θ`. -/
def RDat (A : ZModel.{u}) (c : Fin 4 → A) : Prop := Dat (c 0) (c 1) ∧ c 2 ∈ c 0 ∧ prt (c 1) 1 = c 3

section

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The sets `S_d` and `λ_d` are data of a reflection function in `H_d`, for a cone. The cardinal is `Θ_d`, and the base is the degree `d`. -/
def CnDat (Y : V) (S l : V → V) : Prop :=
  Cn (DY Y) fun x => relP (HY Y (dgr Y x)) RDat ![ThD Y (dgr Y x), S (dgr Y x), l (dgr Y x), dgr Y x]

/-- **Strong normality on a cone**, for the reflection functions of definable families `S_d`, `λ_d`: if `g_d` is a definable family of functions from `κ_d` to `κ_d` in `H_d` with
`g_d(δ) ∈ F_d(δ)` on a large set, then for a cone there is a real `y` of `H_d` such that `g_d(δ)` is the ordinal with the code `y` below `F_d(δ)`, on a large set. -/
def CnStrongNormality (Y : V) : Prop := ∀ S l g : V → V, DT (fun c : Fin 1 → V => S (c 0)) → DT (fun c : Fin 1 → V => l (c 0)) → DT (fun c : Fin 1 → V => g (c 0)) →
  CnDat Y S l →
  Cn (DY Y) (fun x => relP (HY Y (dgr Y x)) (fun _ (c : Fin 4 → _) => IsFunc (c 3) (kp (c 0) (c 1)) (kp (c 0) (c 1)) ∧
    Large (c 0) (c 1) (c 2) (sep (kp (c 0) (c 1)) fun d => app (c 3) d ∈ Ff (c 0) (c 1) d)) ![ThD Y (dgr Y x), S (dgr Y x), l (dgr Y x), g (dgr Y x)]) →
  Cn (DY Y) fun x => relP (HY Y (dgr Y x)) (fun A (c : Fin 4 → _) => ∃ y, y ∈ Rl A ∧ Large (c 0) (c 1) (c 2) (snEq (c 0) (c 1) (c 3) y))
    ![ThD Y (dgr Y x), S (dgr Y x), l (dgr Y x), g (dgr Y x)]

end

end SetModel
