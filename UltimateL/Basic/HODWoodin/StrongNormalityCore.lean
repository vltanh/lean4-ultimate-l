module

public import UltimateL.Basic.HODWoodin.LargeSets
public import UltimateL.Basic.HODWoodin.ReflectionCodes

/-!
# Strong normality for the reflection function, inside one model

Let `κ`, `F` and the large sets of `LargeSets` be given, for an ordinal `λ ∈ Θ`. For a real `y` let `y^d` be the ordinal with the code `y` below `F d`, and `y^κ` the
ordinal with the code `y` below `λ`. Strong normality says that each function `g : κ → κ` with `g d ∈ F d` on a large set agrees with a function `d ↦ y^d` on a large
set. This module contains the part of the proof that takes place in one model of ZFC. The determinacy of the games and the reals that are used in them are hypotheses.
The sets of the proof are given by uniform definitions, so that they form families of sets when the model varies.

## The proof

* The ordinal `η ⊆ λ` (`snEta`) is the least one such that `g d` is below the corresponding function on a large set. If no `y` is as required, then `x^d ∈ g d` on a large set for
  each real `x` with `x^κ ∈ η` (`large_snGt`). By the coding lemma there are reals that choose pairs of such an `x` and an answer in the game for this large set, for
  all ordinals below `η` at the same time (`exists_snE`). They give sets of reals `Z(a, b)` (`snZ`) that are `Δ₁` in `a` and `b`.
* `large_snG`, `large_snT`: on a large set of `d` the sets `Z(F e, a)` for `e ∈ d` and `g e ⊆ a` are disjoint from the sets `Z(F d, b)`. This uses `takeControl`.
* `exists_tail`: by the coding lemma `g d` is, on this large set, the last `b` such that a certain set of reals does not meet `Z(F d, b)`.
* `strongNormality_core`: this description of `g d` reflects from `λ` and `κ`, where it gives an ordinal `y^κ`, to almost all `d`.

## Main results

* `strongNormality_core`, `exists_snE`.
* `snF_zero`, `snF_one`: the two forms of the real parameter for `η`.

## References

* [KW] P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory, Sections 4 and 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n k : ℕ}

/-! ### The sets of the proof -/

section Defs

variable [IsZF V]

/-- The set of the `d ∈ κ` with `g d = y^d`, where `y^d` is the ordinal with the code `y` below `F d`. -/
noncomputable def snEq (Θ S g y : V) : V :=
  sep (kp Θ S) fun d => app g d = pv S (Ff Θ S d) y

@[defn] protected theorem DT.snEq {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => snEq (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.snEq; prove_def

/-- The set of the `d ∈ κ` with `g d ∈ y^d`. -/
noncomputable def snLt (Θ S g y : V) : V :=
  sep (kp Θ S) fun d => app g d ∈ pv S (Ff Θ S d) y

@[defn] protected theorem DT.snLt {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => snLt (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.snLt; prove_def

/-- The set of the `d ∈ κ` with `y^d ∈ g d`. -/
noncomputable def snGt (Θ S g y : V) : V :=
  sep (kp Θ S) fun d => pv S (Ff Θ S d) y ∈ app g d

@[defn] protected theorem DT.snGt {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => snGt (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.snGt; prove_def

/-- The ordinal `η`: the least `β ⊆ l` such that `β = l`, or `β` has a code `y` below `l` for which the set of the `d` with `g d ∈ y^d` is large. -/
noncomputable def snEta (Θ S l g : V) : V :=
  lst fun b => b = l ∨ (b ∈ l ∧ ∃ y, y ∈ Rl V ∧ pv S l y = b ∧ Large Θ S l (snLt Θ S g y))

@[defn] protected theorem DT.snEta {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => snEta (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.snEta; prove_def

/-- The function `ηf` with the parameter `r`: if the first digit of `r` is `∅`, its value at `a` is `a`; if not, the set of the elements of `a` that belong to the
ordinals below `a` with the codes `cf (odd r) b`, for all `b` in the base. -/
noncomputable def snF (S r a : V) : V :=
  sep a fun x => tg r = ∅ ∨ ∀ b, b ∈ prt S 1 → x ∈ pv S a (cf (odd r) b)

@[defn] protected theorem DT.snF {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => snF (f₁ c) (f₂ c) (f₃ c) := by unfold SetModel.snF; prove_def

/-- The set of the codes of `b` below `a`. -/
noncomputable def snQ (S a b : V) : V :=
  sep (Rl V) fun x => pv S a x = b

@[defn] protected theorem DT.snQ {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => snQ (f₁ c) (f₂ c) (f₃ c) := by unfold SetModel.snQ; prove_def

/-- The set of the codes below `a` of the ordinals above `b`. -/
noncomputable def snU (S a b : V) : V :=
  sep (Rl V) fun x => b ∈ pv S a x

@[defn] protected theorem DT.snU {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => snU (f₁ c) (f₂ c) (f₃ c) := by unfold SetModel.snU; prove_def

/-- The set `Z(a, b)` with the parameter `r`: the union of the sets with the codes `cf r t`, for the `t` in the base, relative to the codes of `b` and the codes above `b`. -/
noncomputable def snZ (S r a b : V) : V :=
  sep (Rl V) fun p => pv S a (evn p) = b ∧ ∃ t, t ∈ prt S 1 ∧ p ∈ Uc (snQ S a b) (snU S a b) (cf r t)

@[defn] protected theorem DT.snZ {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => snZ (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.snZ; prove_def

/-- The set of the pairs of a code `x` of an ordinal below `η` and an answer for the set of the `d` with `x^d ∈ g d`. -/
noncomputable def snY (Θ S l g : V) : V :=
  sep (Rl V) fun p => pv S l (evn p) ∈ snEta Θ S l g ∧ Ans Θ S l (snGt Θ S g (evn p)) (odd p)

@[defn] protected theorem DT.snY {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => snY (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.snY; prove_def

/-- The payoff of the coding game for `snY`. -/
noncomputable def snPay (Θ S l g : V) : V :=
  cdO (sep (Rl V) fun x => pv S l x ∈ snEta Θ S l g) (snEta Θ S l g) (lam (sep (Rl V) fun x => pv S l x ∈ snEta Θ S l g) (pv S l)) (snY Θ S l g)

@[defn] protected theorem DT.snPay {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => snPay (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.snPay; prove_def

/-- The set of the codes for `snY`: the sets with the code `e` relative to the codes of `b` and the codes above `b`, for `b ∈ η`, are nonempty subsets of the sections of `snY`. -/
noncomputable def snE (Θ S l g : V) : V :=
  sep (Rl V) fun e => ∀ b, b ∈ snEta Θ S l g → (∃ p, p ∈ Uc (snQ S l b) (snU S l b) e) ∧ ∀ p, p ∈ Uc (snQ S l b) (snU S l b) e → p ∈ snY Θ S l g ∧ pv S l (evn p) = b

@[defn] protected theorem DT.snE {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => snE (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.snE; prove_def

/-- The set of the `d ∈ κ` with `g d ∈ ηf (F d)` such that `Z(F d, b)` is not empty for `b ∈ ηf (F d)`. -/
noncomputable def snS (Θ S g r s : V) : V :=
  sep (kp Θ S) fun d => app g d ∈ snF S r (Ff Θ S d) ∧ ∀ b, b ∈ snF S r (Ff Θ S d) → ∃ p, p ∈ snZ S s (Ff Θ S d) b

@[defn] protected theorem DT.snS {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => snS (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.snS; prove_def

/-- The set of the `d ∈ snS` for which the sets `Z(F d, a)` with `g d ⊆ a` are disjoint from the sets `Z(l, b)`. -/
noncomputable def snG (Θ S l g r s : V) : V :=
  sep (snS Θ S g r s) fun d => ∀ a, a ∈ snF S r (Ff Θ S d) → app g d ⊆ a → ∀ b, b ∈ snF S r l → ∀ p, p ∈ Rl V → p ∈ snZ S s (Ff Θ S d) a → p ∉ snZ S s l b

@[defn] protected theorem DT.snG {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => snG (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.snG; prove_def

/-- The set of the `d ∈ snG` for which the sets `Z(F e, a)` with `e ∈ snG ∩ d` and `g e ⊆ a` are disjoint from the sets `Z(F d, b)`. -/
noncomputable def snT (Θ S l g r s : V) : V :=
  sep (snG Θ S l g r s) fun d => ∀ e, e ∈ d → e ∈ snG Θ S l g r s → ∀ a, a ∈ snF S r (Ff Θ S e) → app g e ⊆ a → ∀ b, b ∈ snF S r (Ff Θ S d) → ∀ p, p ∈ Rl V →
    p ∈ snZ S s (Ff Θ S e) a → p ∉ snZ S s (Ff Θ S d) b

@[defn] protected theorem DT.snT {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => snT (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.snT; prove_def

/-- The union of the sets `Z(F e, a)` for `e ∈ T ∩ d` and `g e ⊆ a`. -/
noncomputable def snP (Θ S g r s T d : V) : V :=
  sep (Rl V) fun p => ∃ e, e ∈ d ∧ e ∈ T ∧ ∃ a, a ∈ snF S r (Ff Θ S e) ∧ app g e ⊆ a ∧ p ∈ snZ S s (Ff Θ S e) a

@[defn] protected theorem DT.snP {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DT fun c => snP (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.snP; prove_def

/-- The set of the pairs of `d ∈ T` and `b ∈ ηf (F d)` with `g d ⊆ b`. -/
noncomputable def snI (Θ S g r T : V) : V :=
  sep (prod (kp Θ S) (kp Θ S)) fun i => pfst i ∈ T ∧ psnd i ∈ snF S r (Ff Θ S (pfst i)) ∧ app g (pfst i) ⊆ psnd i

@[defn] protected theorem DT.snI {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => snI (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.snI; prove_def

/-- The lexicographic order of pairs. -/
noncomputable def snR (I : V) : V :=
  sep (prod I I) fun q => pfst (pfst q) ∈ pfst (psnd q) ∨ (pfst (pfst q) = pfst (psnd q) ∧ psnd (pfst q) ∈ psnd (psnd q))

@[defn] protected theorem DT.snR {f₁ : (Fin n → V) → V} (h₁ : DT f₁) :
    DT fun c => snR (f₁ c) := by unfold SetModel.snR; prove_def

/-- The payoff of the coding game for the tails of `g`: the code has to give the empty set at the pairs `(d, g d)`, and a set that
meets `Z(F d, b)` at the pairs `(d, b)` with `g d ∈ b`. -/
noncomputable def snTail (Θ S g r s T : V) : V :=
  cdPay (snI Θ S g r T) (sep (snI Θ S g r T) fun i => app g (pfst i) ≠ psnd i) (snR (snI Θ S g r T)) (lam (snI Θ S g r T) fun i => snZ S s (Ff Θ S (pfst i)) (psnd i))
    (lam (snI Θ S g r T) fun i => Rl V \ (snP Θ S g r s T (pfst i) ∪ snZ S s (Ff Θ S (pfst i)) (psnd i)))
    (lam (snI Θ S g r T) fun i => sep (Rl V) fun _ => app g (pfst i) ≠ psnd i) (lam (snI Θ S g r T) fun i => snZ S s (Ff Θ S (pfst i)) (psnd i))

@[defn] protected theorem DT.snTail {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => snTail (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.snTail; prove_def

/-- The set with the code `e` relative to `Z(a, b)` and the complement of `P ∪ Z(a, b)` does not meet `Z(a, b)`. -/
def SnEm (S s e P a b : V) : Prop :=
  ∀ p, p ∈ Rl V → p ∈ Uc (snZ S s a b) (Rl V \ (P ∪ snZ S s a b)) e → p ∉ snZ S s a b

@[defn] protected theorem DP.snEm {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => SnEm (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.SnEm; prove_def

end Defs

section Uniform

@[defnu] protected theorem UT.snEq {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => snEq (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.snEq; prove_up

@[defnu] protected theorem UT.snLt {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => snLt (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.snLt; prove_up

@[defnu] protected theorem UT.snGt {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => snGt (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.snGt; prove_up

@[defnu] protected theorem UT.snEta {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => snEta (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold SetModel.snEta; prove_up

@[defnu] protected theorem UT.snF {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UT fun A c => snF (f₁ A c) (f₂ A c) (f₃ A c) := by unfold SetModel.snF; prove_up

@[defnu] protected theorem UT.snQ {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UT fun A c => snQ (f₁ A c) (f₂ A c) (f₃ A c) := by unfold SetModel.snQ; prove_up

@[defnu] protected theorem UT.snU {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UT fun A c => snU (f₁ A c) (f₂ A c) (f₃ A c) := by unfold SetModel.snU; prove_up

@[defnu] protected theorem UT.snZ {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => snZ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.snZ; prove_up

@[defnu] protected theorem UT.snY {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => snY (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.snY; prove_up

@[defnu] protected theorem UT.snPay {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => snPay (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold SetModel.snPay; prove_up

@[defnu] protected theorem UT.snE {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => snE (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.snE; prove_up

@[defnu] protected theorem UT.snS {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) : UT fun A c => snS (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold SetModel.snS; prove_up

@[defnu] protected theorem UT.snG {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) : UT fun A c => snG (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold SetModel.snG; prove_up

@[defnu] protected theorem UT.snT {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) : UT fun A c => snT (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold SetModel.snT; prove_up

@[defnu] protected theorem UT.snP {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) (h₇ : UT f₇) : UT fun A c => snP (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) := by
  unfold SetModel.snP; prove_up

@[defnu] protected theorem UT.snI {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) : UT fun A c => snI (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold SetModel.snI; prove_up

@[defnu] protected theorem UT.snR {f₁ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) : UT fun A c => snR (f₁ A c) := by unfold SetModel.snR; prove_up

@[defnu] protected theorem UT.snTail {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) : UT fun A c => snTail (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold SetModel.snTail; prove_up

@[defnu] protected theorem UP.snEm {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) : UP fun A c => SnEm (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold SetModel.SnEm; prove_up

end Uniform

section Mem

variable [IsZF V] {Θ S l g r s a b d x y p e T P : V}

theorem mem_snEq : d ∈ snEq Θ S g y ↔ d ∈ kp Θ S ∧ app g d = pv S (Ff Θ S d) y := mem_sep

theorem mem_snLt : d ∈ snLt Θ S g y ↔ d ∈ kp Θ S ∧ app g d ∈ pv S (Ff Θ S d) y := mem_sep

theorem mem_snGt : d ∈ snGt Θ S g y ↔ d ∈ kp Θ S ∧ pv S (Ff Θ S d) y ∈ app g d := mem_sep

theorem mem_snF : x ∈ snF S r a ↔ x ∈ a ∧ (tg r = ∅ ∨ ∀ b, b ∈ prt S 1 → x ∈ pv S a (cf (odd r) b)) := mem_sep

theorem mem_snQ : x ∈ snQ S a b ↔ x ∈ Rl V ∧ pv S a x = b := mem_sep

theorem mem_snU : x ∈ snU S a b ↔ x ∈ Rl V ∧ b ∈ pv S a x := mem_sep

theorem mem_snZ : p ∈ snZ S r a b ↔ p ∈ Rl V ∧ pv S a (evn p) = b ∧ ∃ t, t ∈ prt S 1 ∧ p ∈ Uc (snQ S a b) (snU S a b) (cf r t) := mem_sep

theorem mem_snY : p ∈ snY Θ S l g ↔ p ∈ Rl V ∧ pv S l (evn p) ∈ snEta Θ S l g ∧ Ans Θ S l (snGt Θ S g (evn p)) (odd p) := mem_sep

theorem mem_snE : e ∈ snE Θ S l g ↔ e ∈ Rl V ∧ ∀ b, b ∈ snEta Θ S l g →
    (∃ p, p ∈ Uc (snQ S l b) (snU S l b) e) ∧ ∀ p, p ∈ Uc (snQ S l b) (snU S l b) e → p ∈ snY Θ S l g ∧ pv S l (evn p) = b := mem_sep

theorem mem_snS : d ∈ snS Θ S g r s ↔ d ∈ kp Θ S ∧ app g d ∈ snF S r (Ff Θ S d) ∧ ∀ b, b ∈ snF S r (Ff Θ S d) → ∃ p, p ∈ snZ S s (Ff Θ S d) b := mem_sep

theorem mem_snG : d ∈ snG Θ S l g r s ↔ d ∈ snS Θ S g r s ∧ ∀ a, a ∈ snF S r (Ff Θ S d) → app g d ⊆ a → ∀ b, b ∈ snF S r l → ∀ p, p ∈ Rl V →
    p ∈ snZ S s (Ff Θ S d) a → p ∉ snZ S s l b := mem_sep

theorem mem_snT : d ∈ snT Θ S l g r s ↔ d ∈ snG Θ S l g r s ∧ ∀ e, e ∈ d → e ∈ snG Θ S l g r s → ∀ a, a ∈ snF S r (Ff Θ S e) → app g e ⊆ a →
    ∀ b, b ∈ snF S r (Ff Θ S d) → ∀ p, p ∈ Rl V → p ∈ snZ S s (Ff Θ S e) a → p ∉ snZ S s (Ff Θ S d) b := mem_sep

theorem mem_snP : p ∈ snP Θ S g r s T d ↔ p ∈ Rl V ∧ ∃ e, e ∈ d ∧ e ∈ T ∧ ∃ a, a ∈ snF S r (Ff Θ S e) ∧ app g e ⊆ a ∧ p ∈ snZ S s (Ff Θ S e) a := mem_sep

theorem snF_subset (S r a : V) : snF S r a ⊆ a := fun _ h => (mem_snF.1 h).1

theorem snZ_unique (h : p ∈ snZ S r a b) (h' : p ∈ snZ S r a x) : b = x := (mem_snZ.1 h).2.1.symm.trans (mem_snZ.1 h').2.1

/-- The value of `ηf` for a real with the first digit `∅`. -/
theorem snF_eq_self (h : tg r = ∅) : snF S r a = a := SetModel.ext fun _ => ⟨fun h => (mem_snF.1 h).1, fun h1 => mem_snF.2 ⟨h1, .inl h⟩⟩

end Mem

section Core

variable [IsZFC V] {Θ S l g r s : V} (D : Dat Θ S)

include D

theorem pv_mem {a x : V} (ha : a ∈ Θ) (hx : x ∈ Rl V) : pv S a x ∈ Θ := D.func.app_mem (opair_mem_prod.2 ⟨ha, hx⟩)

theorem base_small : SizeLt (prt S 1) Θ := SmallCard.subset D.base_sub D.real

/-- The value of `ηf` for a real whose codes at the elements of the base are codes of the same ordinal. -/
theorem snF_eq {a x : V} (ha : IsOrd a) (h : tg r ≠ ∅) (h' : ∀ b, b ∈ prt S 1 → pv S a (cf (odd r) b) = x) (hx : x ∈ a) : snF S r a = x := by
  obtain ⟨b, hb⟩ := D.base
  refine SetModel.ext fun z => ⟨fun h1 => ?_, fun h1 => mem_snF.2 ⟨ha.trans h1 hx, .inr fun b hb => h' b hb ▸ h1⟩⟩
  have h2 := ((mem_snF.1 h1).2.resolve_left h) b hb
  rwa [h' b hb] at h2

omit D in
theorem snF_zero {a x : V} (hx : x ∈ Rl V) : snF S (mk ∅ x) a = a := snF_eq_self (tg_mk empty_mem_omega hx)

theorem snF_one {a x y : V} (ha : IsOrd a) (hx : x ∈ Rl V) (h : ∀ b, b ∈ prt S 1 → pv S a (cf x b) = y) (hy : y ∈ a) : snF S (mk (num 1) x) a = y :=
  snF_eq D ha (by rw [tg_mk (num_mem_omega 1) hx]; exact succ_ne_empty _) (by rwa [odd_mk (num_mem_omega 1) hx]) hy

theorem isOrd_snF {a : V} (hr : r ∈ Rl V) (ha : a ∈ Θ) : IsOrd (snF S r a) := by
  have hO := D.card.isOrd.mem ha
  refine ⟨fun x hx z hz => ?_, fun x hx => (hO.mem (snF_subset _ _ _ _ hx)).1⟩
  obtain ⟨h1, h2⟩ := mem_snF.1 hx
  exact mem_snF.2 ⟨hO.trans hz h1, h2.imp_right fun h2 b hb => (D.card.isOrd.mem (pv_mem D ha (cf_mem (odd_mem hr) (D.base_sub b hb)))).trans hz (h2 b hb)⟩

/-! ### The functions are `Δ₁` -/

theorem fn_snF {M : (Fin k → V) → Prop} {f : (Fin k → V) → V} (hr : r ∈ Rl V) (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → f c ∈ Θ) :
    Fn Θ S M fun c => snF S r (f c) := by
  refine Fn.comp₁ D (F := snF S r) (N := fun a => a ∈ Θ) (Fn.sep D (R := fun c x => tg r = ∅ ∨ ∀ b, b ∈ prt S 1 → x ∈ pv S (c 0) (cf (odd r) b)) (.var D 0)
    (fun _ _ h => D.sizeLt h) (fun c => by prove_def) (.or D (.eq D (.tg D (.real D hr)) (.empty D)) (.ball D (.base D) (fun _ _ _ => base_small D) ?_))) hf hM
  exact .mem D (.var D 1) (.pv D (.var D 0) (.cf D (.real D (odd_mem hr)) (.var D 2) fun _ _ h => ⟨odd_mem hr, D.base_sub _ h.2⟩)
    fun _ _ h => ⟨h.1.1.1, cf_mem (odd_mem hr) (D.base_sub _ h.2)⟩)

theorem fn_snQ {M : (Fin k → V) → Prop} {f h : (Fin k → V) → V} (hf : Fn Θ S M f) (hh : Fn Θ S M h) (hM : ∀ c, Tpl Θ c → M c → f c ∈ Θ) :
    Fn Θ S M fun c => snQ S (f c) (h c) := by
  refine Fn.comp₂ D (F := snQ S) (N := fun a _ => a ∈ Θ) (Fn.sep D (R := fun c x => pv S (c 0) x = c 1) (.reals D) (fun _ _ _ => D.real) (fun c => by prove_def) ?_) hf hh hM
  exact .eq D (.pv D (.var D 0) (.var D 2) fun _ _ h => ⟨h.1, h.2⟩) (.var D 1)

theorem fn_snU {M : (Fin k → V) → Prop} {f h : (Fin k → V) → V} (hf : Fn Θ S M f) (hh : Fn Θ S M h) (hM : ∀ c, Tpl Θ c → M c → f c ∈ Θ) :
    Fn Θ S M fun c => snU S (f c) (h c) := by
  refine Fn.comp₂ D (F := snU S) (N := fun a _ => a ∈ Θ) (Fn.sep D (R := fun c x => c 1 ∈ pv S (c 0) x) (.reals D) (fun _ _ _ => D.real) (fun c => by prove_def) ?_) hf hh hM
  exact .mem D (.var D 1) (.pv D (.var D 0) (.var D 2) fun _ _ h => ⟨h.1, h.2⟩)

theorem fn_snZ {M : (Fin k → V) → Prop} {f h : (Fin k → V) → V} (hs : s ∈ Rl V) (hf : Fn Θ S M f) (hh : Fn Θ S M h) (hM : ∀ c, Tpl Θ c → M c → f c ∈ Θ) :
    Fn Θ S M fun c => snZ S s (f c) (h c) := by
  refine Fn.comp₂ D (F := snZ S s) (N := fun a _ => a ∈ Θ) (Fn.sep D
    (R := fun c p => pv S (c 0) (evn p) = c 1 ∧ ∃ t, t ∈ prt S 1 ∧ p ∈ Uc (snQ S (c 0) (c 1)) (snU S (c 0) (c 1)) (cf s t))
    (.reals D) (fun _ _ _ => D.real) (fun c => by prove_def) (.and D ?_ (.bex D (.base D) (fun _ _ _ => base_small D) ?_))) hf hh hM
  · exact .eq D (.pv D (.var D 0) (.evn D (.var D 2) fun _ _ h => h.2) fun _ _ h => ⟨h.1, evn_mem h.2⟩) (.var D 1)
  · exact .uc D (fn_snQ D (.var D 0) (.var D 1) fun _ _ h => h.1.1.1) (fn_snU D (.var D 0) (.var D 1) fun _ _ h => h.1.1.1)
      (.cf D (.real D hs) (.var D 3) fun _ _ h => ⟨hs, D.base_sub _ h.2⟩) (.var D 2)
      fun _ _ h => ⟨fun _ h => (mem_snQ.1 h).1, fun _ h => (mem_snU.1 h).1, cf_mem hs (D.base_sub _ h.2)⟩

/-! ### The ordinal `η` -/

theorem Ff_mem_card {d : V} (hd : d ∈ kp Θ S) : Ff Θ S d ∈ Θ := D.card.isOrd.trans (Ff_mem_kp D hd) (kp_mem D)

variable (hl : l ∈ Θ)

include hl

/-- Reflection of a `Σ₁` statement about `l` and `κ`, in terms of `F`. -/
theorem ae_Ff {R : V → V → Prop} (h : Sg Θ S (fun c : Fin 2 → V => Dm Θ S (c 0) (c 1)) fun c => R (c 0) (c 1)) (hR : R l (kp Θ S)) :
    Ae Θ S l fun d => R (Ff Θ S d) d := (ae_of_sg D hl h hR).mono fun d hd h => by rwa [Fl_of_mem hd] at h

theorem snEta_spec : IsOrd (snEta Θ S l g) ∧
    (snEta Θ S l g = l ∨ (snEta Θ S l g ∈ l ∧ ∃ y, y ∈ Rl V ∧ pv S l y = snEta Θ S l g ∧ Large Θ S l (snLt Θ S g y))) ∧
    ∀ b, b ∈ snEta Θ S l g → ¬ (b = l ∨ (b ∈ l ∧ ∃ y, y ∈ Rl V ∧ pv S l y = b ∧ Large Θ S l (snLt Θ S g y))) :=
  lst_spec (P := fun b => b = l ∨ (b ∈ l ∧ ∃ y, y ∈ Rl V ∧ pv S l y = b ∧ Large Θ S l (snLt Θ S g y))) (D.card.isOrd.mem hl) (.inl rfl)

theorem snEta_subset : snEta Θ S l g ⊆ l := by
  rcases (snEta_spec D hl (g := g)).2.1 with h | h
  · rw [h]; exact Subset.refl _
  · exact (D.card.isOrd.mem hl).1 _ h.1

variable (hg : IsFunc g (kp Θ S) (kp Θ S))

include hg

/-- If no code gives `g` on a large set, then `g` is above each function `d ↦ x^d` with `x^κ ∈ η` on a large set. -/
theorem large_snGt (hd : ∀ y, y ∈ Rl V → Dich Θ S l (snEq Θ S g y) ∧ Dich Θ S l (snLt Θ S g y) ∧ Dich Θ S l (snGt Θ S g y))
    (h0 : ∀ y, y ∈ Rl V → ¬ Large Θ S l (snEq Θ S g y)) {x : V} (hx : x ∈ Rl V) (h : pv S l x ∈ snEta Θ S l g) : Large Θ S l (snGt Θ S g x) := by
  have hO := (isStg_kp D).isOrd
  obtain ⟨h1, h2, h3⟩ := hd x hx
  have h4 := h1.resolve_left (h0 x hx)
  have h5 := h2.resolve_left fun h5 => (snEta_spec D hl).2.2 _ h (.inr ⟨snEta_subset D hl _ h, x, hx, rfl, h5⟩)
  refine h3.resolve_right fun h6 => ?_
  obtain ⟨d, hd, -, h7, h8, h9⟩ := h4.exists₃ D hl h5 h6 (P := fun _ => True) (let ⟨z, hz⟩ := exists_legal D hl; ⟨z, hz, fun _ _ _ => trivial⟩)
  rcases (hO.mem (hg.app_mem hd)).trichotomy (D.card.isOrd.mem (pv_mem D (Ff_mem_card D hd) hx)) with h | h | h
  · exact (mem_sdiff.1 h8).2 (mem_snLt.2 ⟨hd, h⟩)
  · exact (mem_sdiff.1 h7).2 (mem_snEq.2 ⟨hd, h⟩)
  · exact (mem_sdiff.1 h9).2 (mem_snGt.2 ⟨hd, h⟩)

omit hg in
/-- The function `g` is below `ηf (F d)` on a large set. -/
theorem large_snF (hr : r ∈ Rl V) (hr' : snF S r l = snEta Θ S l g) (h : Large Θ S l (sep (kp Θ S) fun d => app g d ∈ Ff Θ S d)) :
    Large Θ S l (sep (kp Θ S) fun d => app g d ∈ snF S r (Ff Θ S d)) := by
  have h1 : ∀ {d}, d ∈ sep (kp Θ S) (fun d => app g d ∈ snF S r (Ff Θ S d)) ↔ d ∈ kp Θ S ∧ app g d ∈ snF S r (Ff Θ S d) := mem_sep
  have h2 : ∀ {d}, d ∈ sep (kp Θ S) (fun d => app g d ∈ Ff Θ S d) ↔ d ∈ kp Θ S ∧ app g d ∈ Ff Θ S d := mem_sep
  rcases (snEta_spec D hl (g := g)).2.1 with h3 | ⟨-, y, hy, h3, h4⟩
  · exact h.of_ae D hl (ae_Ff D hl (R := fun a _ => snF S r a = a) (.of_dl (.eq D (fn_snF D hr (.var D 0) fun _ _ h => h.1) (.var D 0))) (hr'.trans h3))
      fun d hd h5 h6 => h1.2 ⟨hd, h6.symm ▸ (h2.1 h5).2⟩
  · exact h4.of_ae D hl (ae_Ff D hl (R := fun a _ => snF S r a = pv S a y) (.of_dl (.eq D (fn_snF D hr (.var D 0) fun _ _ h => h.1)
      (.pv D (.var D 0) (.real D hy) fun _ _ h => ⟨h.1, hy⟩))) (hr'.trans h3.symm)) fun d hd h5 h6 => h1.2 ⟨hd, h6 ▸ (mem_snLt.1 h5).2⟩

/-! ### The sets `Z(a, b)` -/

/-- If no real `y` gives `g` on a large set, there is a code for `snY`. The hypotheses are the dichotomy for the sets of the `d` with `g d = y^d`, `g d ∈ y^d` and `y^d ∈ g d`,
and the determinacy of the coding game for `snY`. -/
theorem exists_snE (hd : ∀ y, y ∈ Rl V → Dich Θ S l (snEq Θ S g y) ∧ Dich Θ S l (snLt Θ S g y) ∧ Dich Θ S l (snGt Θ S g y))
    (h0 : ∀ y, y ∈ Rl V → ¬ Large Θ S l (snEq Θ S g y)) (hdet : CDet (snPay Θ S l g)) : ∃ e, e ∈ snE Θ S l g := by
  have hO := (snEta_spec D hl (g := g)).1
  have hm : ∀ {x}, x ∈ sep (Rl V) (fun x => pv S l x ∈ snEta Θ S l g) ↔ x ∈ Rl V ∧ pv S l x ∈ snEta Θ S l g := mem_sep
  have hsub := snEta_subset D hl (g := g)
  have hlO := D.card.isOrd.mem hl
  obtain ⟨e, he, h1⟩ := coding (fun x hx => (hm.1 hx).1) hO (fun p hp => (mem_snY.1 hp).1) hdet
  have hf : ∀ {b}, b ∈ snEta Θ S l g → fib (sep (Rl V) fun x => pv S l x ∈ snEta Θ S l g) (lam (sep (Rl V) fun x => pv S l x ∈ snEta Θ S l g) (pv S l)) b = snQ S l b :=
    fun {b} hb => SetModel.ext fun x => by
      rw [mem_fib, mem_snQ]
      exact ⟨fun h => ⟨(hm.1 h.1).1, by rw [← h.2, app_lam h.1]⟩, fun h => have h2 := hm.2 ⟨h.1, h.2 ▸ hb⟩; ⟨h2, by rw [app_lam h2, h.2]⟩⟩
  have ha : ∀ {b}, b ∈ snEta Θ S l g → abv (sep (Rl V) fun x => pv S l x ∈ snEta Θ S l g) (lam (sep (Rl V) fun x => pv S l x ∈ snEta Θ S l g) (pv S l)) b = snU S l b :=
    fun {b} hb => SetModel.ext fun x => by
      rw [mem_abv, mem_snU]
      refine and_congr_right fun hx => ?_
      by_cases h : pv S l x ∈ snEta Θ S l g
      · rw [app_lam (hm.2 ⟨hx, h⟩), or_iff_right fun h' => h' (hm.2 ⟨hx, h⟩)]
      · refine iff_of_true (.inl fun h' => h (hm.1 h').2) ?_
        exact ((D.card.isOrd.mem (pv_mem D hl hx)).mem_or_subset hO).elim (fun h' => (h h').elim) fun h' => h' _ hb
  refine ⟨e, mem_snE.2 ⟨he, fun b hb => ?_⟩⟩
  obtain ⟨h2, h3⟩ := h1 b hb
  rw [hf hb, ha hb] at h2 h3
  refine ⟨?_, fun p hp => (h2 p hp).imp_right fun h => (mem_snQ.1 h).2⟩
  obtain ⟨x, hx, h4⟩ := D.onto l hl b (hsub b hb)
  obtain ⟨t, ht⟩ := large_snGt D hl hg hd h0 hx (h4 ▸ hb)
  exact h3 ⟨jn x t, mem_snY.2 ⟨jn_mem hx ht.1, by rwa [evn_jn hx ht.1, h4], by rwa [evn_jn hx ht.1, odd_jn hx ht.1]⟩, by rw [evn_jn hx ht.1]; exact mem_snQ.2 ⟨hx, h4⟩⟩

omit [IsZFC V] D hl hg in
theorem snZ_l [IsZF V] (D : Dat Θ S) (hs : ∀ b, b ∈ prt S 1 → cf s b ∈ snE Θ S l g) {b : V} (hb : b ∈ snEta Θ S l g) :
    (∃ p, p ∈ snZ S s l b) ∧ ∀ p, p ∈ snZ S s l b → p ∈ snY Θ S l g := by
  constructor
  · obtain ⟨t, ht⟩ := D.base
    obtain ⟨-, h1⟩ := mem_snE.1 (hs t ht)
    obtain ⟨⟨p, hp⟩, h2⟩ := h1 b hb
    exact ⟨p, mem_snZ.2 ⟨Uc_subset _ _ _ _ hp, (h2 p hp).2, t, ht, hp⟩⟩
  · intro p hp
    obtain ⟨-, -, t, ht, h1⟩ := mem_snZ.1 hp
    exact (((mem_snE.1 (hs t ht)).2 b hb).2 p h1).1

omit hl hg in
theorem snF_small {a : V} (ha : a ∈ Θ) : SizeLt (snF S r a) Θ := SmallCard.subset (snF_subset S r a) (D.sizeLt ha)

variable (hr : r ∈ Rl V) (hr' : snF S r l = snEta Θ S l g) (hs : s ∈ Rl V) (hs' : ∀ b, b ∈ prt S 1 → cf s b ∈ snE Θ S l g)

include hr hr' hs hs'

omit hg in
/-- The set `snS` is large. -/
theorem large_snS (h : Large Θ S l (sep (kp Θ S) fun d => app g d ∈ Ff Θ S d)) : Large Θ S l (snS Θ S g r s) := by
  have h1 : ∀ {d}, d ∈ sep (kp Θ S) (fun d => app g d ∈ snF S r (Ff Θ S d)) ↔ d ∈ kp Θ S ∧ app g d ∈ snF S r (Ff Θ S d) := mem_sep
  refine (large_snF D hl hr hr' h).of_ae D hl (ae_Ff D hl (R := fun a _ => ∀ b, b ∈ snF S r a → ∃ p, p ∈ Rl V ∧ p ∈ snZ S s a b) (.of_dl
    (.ball D (fn_snF D hr (.var D 0) fun _ _ h => h.1) (fun _ _ h => snF_small D h.1) (.bex D (.reals D) (fun _ _ _ => D.real)
      (.mem D (.var D 3) (fn_snZ D hs (.var D 0) (.var D 2) fun _ _ h => h.1.1.1))))) fun b hb => ?_) fun d hd h2 h3 => ?_
  · obtain ⟨p, hp⟩ := (snZ_l D hs' (hr' ▸ hb)).1
    exact ⟨p, (mem_snZ.1 hp).1, hp⟩
  · exact mem_snS.2 ⟨hd, (h1.1 h2).2, fun b hb => let ⟨p, _, hp⟩ := h3 b hb; ⟨p, hp⟩⟩

omit hg in
/-- **Disjointness.** The set `snG` is large, if the dichotomy holds for it. -/
theorem large_snG (h : Large Θ S l (sep (kp Θ S) fun d => app g d ∈ Ff Θ S d)) (hG : Dich Θ S l (snG Θ S l g r s)) : Large Θ S l (snG Θ S l g r s) := by
  refine hG.resolve_right fun ⟨t, ht⟩ => ?_
  obtain ⟨t₁, ht₁⟩ := large_snS D hl hr hr' hs hs' h
  obtain ⟨z, hz⟩ := exists_legal D hl
  obtain ⟨d, hd, -, h1⟩ := takeControl D hl (Q := fun w a _ => w = t ∨ w = t₁ ∨ ∃ b, b ∈ snF S r a ∧ ∃ p, p ∈ Rl V ∧ p ∈ snZ S s a b ∧ w = odd p) (P := fun _ => True)
    (.of_dl (.not (.or D (.eq D (.var D 0) (.real D ht.1)) (.or D (.eq D (.var D 0) (.real D ht₁.1)) (.bex D (fn_snF D hr (.var D 1) fun _ _ h => h.1.1.2.1)
      (fun _ _ h => snF_small D h.1.1.2.1) (.bex D (.reals D) (fun _ _ _ => D.real) (.and D (.mem D (.var D 4) (fn_snZ D hs (.var D 1) (.var D 3) fun _ _ h => h.1.1.1.1.2.1))
        (.eq D (.var D 0) (.odd D (.var D 4) fun _ _ h => h.1.2)))))))))
    (fun w _ hw => by
      rcases hw with rfl | rfl | ⟨b, hb, p, -, hp, rfl⟩
      · exact ⟨_, ht⟩
      · exact ⟨_, ht₁⟩
      · exact ⟨_, (mem_snY.1 ((snZ_l D hs' (hr' ▸ hb)).2 p hp)).2.2⟩) ⟨z, hz, fun _ _ _ => trivial⟩
  have h2 := h1 t _ ht (.inl rfl) (.inl rfl)
  have h3 := h1 t₁ _ ht₁ (.inr (.inl rfl)) (.inr (.inl rfl))
  refine (mem_sdiff.1 h2).2 (mem_snG.2 ⟨h3, fun a ha hga b hb p hpR hp hp' => ?_⟩)
  have h4 := (mem_snY.1 ((snZ_l D hs' (hr' ▸ hb)).2 p hp')).2.2
  have h5 := h1 _ _ h4 (.inr (.inr ⟨b, hb, p, hpR, hp', rfl⟩)) (.inr (.inr ⟨a, by rwa [Fl_of_mem hd], p, hpR, by rwa [Fl_of_mem hd], rfl⟩))
  have h6 := (mem_snGt.1 h5).2
  rw [(mem_snZ.1 hp).2.1] at h6
  exact mem_irrefl _ (hga _ h6)

omit hl hr' hs' in
/-- The union of the tails is `Δ₁` for `d ⊆ κ`. -/
theorem fn_snP {T : V} (hgc : CDet (qPay Θ S g)) (hT : CDet (qPay Θ S (chi (kp Θ S) T))) {M : (Fin k → V) → Prop} {f : (Fin k → V) → V} (hf : Fn Θ S M f)
    (hM : ∀ c, Tpl Θ c → M c → f c ∈ succ (kp Θ S)) : Fn Θ S M fun c => snP Θ S g r s T (f c) := by
  have hO := (isStg_kp D).isOrd
  have hκ : ∀ {d e : V}, d ∈ succ (kp Θ S) → e ∈ d → e ∈ kp Θ S := fun hd he => (mem_succ.1 hd).elim (fun h => hO.trans he h) fun h => h ▸ he
  have hd : ∀ {d : V}, d ∈ succ (kp Θ S) → d ∈ Θ := fun h => D.card.isOrd.trans h (D.card.succ_mem (kp_mem D))
  refine Fn.comp₁ D (F := snP Θ S g r s T) (N := fun d => d ∈ succ (kp Θ S)) (Fn.sep D
    (R := fun c p => ∃ e, e ∈ c 0 ∧ e ∈ T ∧ ∃ a, a ∈ snF S r (Ff Θ S e) ∧ app g e ⊆ a ∧ p ∈ snZ S s (Ff Θ S e) a) (.reals D) (fun _ _ _ => D.real) (fun c => by prove_def)
      (.bex D (.var D 0) (fun _ _ h => D.sizeLt (hd h.1)) (.and D (dl_of_cDet D hT (.var D 2) fun _ _ h => hκ h.1.1 h.2) (.bex D ?_ (fun _ _ h => ?_) (.and D ?_ ?_))))) hf hM
  · exact fn_snF D hr (fn_Ff D (.var D 2) fun _ _ h => okUp_of_mem D (hκ h.1.1.1 h.1.2)) fun _ _ h => Ff_mem_card D (hκ h.1.1.1 h.1.2)
  · exact snF_small D (Ff_mem_card D (hκ h.1.1.1 h.1.2))
  · exact .subset D (fn_of_cDet D hg hgc (.var D 2) fun _ _ h => hκ h.1.1.1.1 h.1.1.2) (.var D 3)
  · exact .mem D (.var D 1) (fn_snZ D hs (fn_Ff D (.var D 2) fun _ _ h => okUp_of_mem D (hκ h.1.1.1.1.1 h.1.1.1.2)) (.var D 3)
      fun _ _ h => Ff_mem_card D (hκ h.1.1.1.1.1 h.1.1.1.2))

omit hs' hr' in
/-- The set `snT` is large, if `g` and `snG` have codes. -/
theorem large_snT (hG : Large Θ S l (snG Θ S l g r s)) (hgc : CDet (qPay Θ S g)) (hGc : CDet (qPay Θ S (chi (kp Θ S) (snG Θ S l g r s)))) :
    Large Θ S l (snT Θ S l g r s) := by
  have hO := (isStg_kp D).isOrd
  have hκ : ∀ {d e : V}, d ∈ succ (kp Θ S) → e ∈ d → e ∈ kp Θ S := fun hd he => (mem_succ.1 hd).elim (fun h => hO.trans he h) fun h => h ▸ he
  refine hG.of_ae D hl (ae_Ff D hl (R := fun a d => ∀ e, e ∈ d → e ∈ snG Θ S l g r s → ∀ a', a' ∈ snF S r (Ff Θ S e) → app g e ⊆ a' → ∀ b, b ∈ snF S r a → ∀ p, p ∈ Rl V →
    p ∈ snZ S s (Ff Θ S e) a' → p ∉ snZ S s a b) (.of_dl (.ball D (.var D 1) (fun _ _ h => D.sizeLt (h.mem D)) (.imp D ?_ (.ball D ?_ (fun _ _ h => ?_)
      (.imp D ?_ (.ball D ?_ (fun _ _ h => snF_small D h.1.1.1.1.1) (.ball D (.reals D) (fun _ _ _ => D.real) (.imp D ?_ (.not ?_)))))))))
        fun e _ heG a ha hga b hb p hp hp1 => (mem_snG.1 heG).2 a ha hga b hb p hp hp1) fun d _ h1 h2 => mem_snT.2 ⟨h1, h2⟩
  · exact dl_of_cDet D hGc (.var D 2) fun _ _ h => hκ h.1.2 h.2
  · exact fn_snF D hr (fn_Ff D (.var D 2) fun _ _ h => okUp_of_mem D (hκ h.1.1.2 h.1.2)) fun _ _ h => Ff_mem_card D (hκ h.1.1.2 h.1.2)
  · exact snF_small D (Ff_mem_card D (hκ h.1.1.2 h.1.2))
  · exact .subset D (fn_of_cDet D hg hgc (.var D 2) fun _ _ h => hκ h.1.1.1.2 h.1.1.2) (.var D 3)
  · exact fn_snF D hr (.var D 0) fun _ _ h => h.1.1.1.1.1
  · exact .mem D (.var D 5) (fn_snZ D hs (fn_Ff D (.var D 2) fun _ _ h => okUp_of_mem D (hκ h.1.1.1.1.1.1.2 h.1.1.1.1.1.2)) (.var D 3)
      fun _ _ h => Ff_mem_card D (hκ h.1.1.1.1.1.1.2 h.1.1.1.1.1.2))
  · exact .mem D (.var D 5) (fn_snZ D hs (.var D 0) (.var D 4) fun _ _ h => h.1.1.1.1.1.1.1.1)

/-! ### The tails of `g` -/

omit [IsZFC V] D hl hg hr hr' hs hs' in
theorem snT_disjoint [IsZF V] {d e a b p : V} (hd : d ∈ snT Θ S l g r s) (he : e ∈ snT Θ S l g r s) (hed : e ∈ d) (ha : a ∈ snF S r (Ff Θ S e)) (hga : app g e ⊆ a)
    (hb : b ∈ snF S r (Ff Θ S d)) (hp : p ∈ snZ S s (Ff Θ S e) a) : p ∉ snZ S s (Ff Θ S d) b :=
  (mem_snT.1 hd).2 e hed (mem_snT.1 he).1 a ha hga b hb p (mem_snZ.1 hp).1 hp

omit hl hg hr hr' hs hs' in
theorem mem_snI {T d b : V} (hT : T ⊆ kp Θ S) : opair d b ∈ snI Θ S g r T ↔ d ∈ T ∧ b ∈ snF S r (Ff Θ S d) ∧ app g d ⊆ b := by
  rw [snI, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact ⟨fun h => h.2, fun h => ⟨⟨hT d h.1, (isStg_kp D).isOrd.trans (snF_subset _ _ _ _ h.2.1) (Ff_mem_kp D (hT d h.1))⟩, h⟩⟩

omit hl hg hr' hs hs' in
/-- **The tail computation.** There is a code `e` such that for `d ∈ snT` the set with the code `e` relative to `Z(F d, b)` and to the complement of the union of `Z(F d, b)` and of the
earlier tails does not meet `Z(F d, b)` for `b = g d`, and meets it if `g d ∈ b`. -/
theorem exists_tail (hdet : CDet (snTail Θ S g r s (snT Θ S l g r s))) : ∃ e, e ∈ Rl V ∧ ∀ d, d ∈ snT Θ S l g r s →
    SnEm S s e (snP Θ S g r s (snT Θ S l g r s) d) (Ff Θ S d) (app g d) ∧
      ∀ b, b ∈ snF S r (Ff Θ S d) → app g d ∈ b → ¬ SnEm S s e (snP Θ S g r s (snT Θ S l g r s) d) (Ff Θ S d) b := by
  have hTG : ∀ {d}, d ∈ snT Θ S l g r s → d ∈ snS Θ S g r s := fun h => (mem_snG.1 (mem_snT.1 h).1).1
  have hTκ : snT Θ S l g r s ⊆ kp Θ S := fun d h => (mem_snS.1 (hTG h)).1
  have hO := (isStg_kp D).isOrd
  have hF : ∀ {d}, d ∈ snT Θ S l g r s → IsOrd (snF S r (Ff Θ S d)) := fun h => isOrd_snF D hr (Ff_mem_card D (hTκ _ h))
  have hI : ∀ {d b : V}, opair d b ∈ snI Θ S g r (snT Θ S l g r s) ↔ d ∈ snT Θ S l g r s ∧ b ∈ snF S r (Ff Θ S d) ∧ app g d ⊆ b := mem_snI D hTκ
  have hI' : ∀ {i}, i ∈ snI Θ S g r (snT Θ S l g r s) → ∃ d b, i = opair d b := fun {i} h => by
    obtain ⟨d, b, -, -, h⟩ := mem_prod.1 ((mem_sep).1 h).1; exact ⟨d, b, h⟩
  have hdisj := fun {d e a b p : V} => snT_disjoint (Θ := Θ) (S := S) (l := l) (g := g) (r := r) (s := s) (d := d) (e := e) (a := a) (b := b) (p := p)
  have hPz : ∀ {d e a p : V}, e ∈ d → e ∈ snT Θ S l g r s → a ∈ snF S r (Ff Θ S e) → app g e ⊆ a → p ∈ snZ S s (Ff Θ S e) a → p ∈ snP Θ S g r s (snT Θ S l g r s) d :=
    fun h1 h2 h3 h4 h5 => mem_snP.2 ⟨(mem_snZ.1 h5).1, _, h1, h2, _, h3, h4, h5⟩
  unfold snTail at hdet
  generalize hTe : snT Θ S l g r s = T at *
  generalize hIe : snI Θ S g r T = I at *
  have hR : ∀ {d b d' b' : V}, opair d b ∈ I → opair d' b' ∈ I → (opair (opair d b) (opair d' b') ∈ snR I ↔ d ∈ d' ∨ (d = d' ∧ b ∈ b')) := fun h h' => by
    rw [snR, mem_sep, opair_mem_prod, and_iff_right ⟨h, h'⟩]; simp only [pfst_opair, psnd_opair]
  have hB : ∀ {x p : V}, p ∈ sep (Rl V) (fun _ => app g (pfst x) ≠ psnd x) ↔ p ∈ Rl V ∧ app g (pfst x) ≠ psnd x := mem_sep
  have hJ : ∀ {d b : V}, opair d b ∈ sep I (fun i => app g (pfst i) ≠ psnd i) ↔ opair d b ∈ I ∧ app g d ≠ b := by
    intro d b; rw [mem_sep, pfst_opair, psnd_opair]
  have hAl : ∀ {d b : V}, opair d b ∈ I → app (lam I fun i => snZ S s (Ff Θ S (pfst i)) (psnd i)) (opair d b) = snZ S s (Ff Θ S d) b := fun h => by
    rw [app_lam h, pfst_opair, psnd_opair]
  have hCl : ∀ {d b : V}, opair d b ∈ I → app (lam I fun i => Rl V \ (snP Θ S g r s T (pfst i) ∪ snZ S s (Ff Θ S (pfst i)) (psnd i))) (opair d b) =
      Rl V \ (snP Θ S g r s T d ∪ snZ S s (Ff Θ S d) b) := fun h => by rw [app_lam h, pfst_opair, psnd_opair]
  have hBl : ∀ {d b p : V}, opair d b ∈ I → (p ∈ app (lam I fun i => sep (Rl V) fun _ => app g (pfst i) ≠ psnd i) (opair d b) ↔ p ∈ Rl V ∧ app g d ≠ b) := fun h => by
    rw [app_lam h, hB, pfst_opair, psnd_opair]
  -- a real belongs to at most one of the sets
  have huniq : ∀ {d b d' b' p : V}, opair d b ∈ I → opair d' b' ∈ I → p ∈ snZ S s (Ff Θ S d) b → p ∈ snZ S s (Ff Θ S d') b' → d = d' ∧ b = b' := by
    intro d b d' b' p h h' hp hp'
    obtain ⟨h1, h2, h3⟩ := hI.1 h
    obtain ⟨h1', h2', h3'⟩ := hI.1 h'
    rcases (hO.mem (hTκ _ h1)).trichotomy (hO.mem (hTκ _ h1')) with h4 | rfl | h4
    · exact (hdisj h1' h1 h4 h2 h3 h2' hp hp').elim
    · exact ⟨rfl, snZ_unique hp hp'⟩
    · exact (hdisj h1 h1' h4 h2' h3' h2 hp' hp).elim
  have htri : ∀ {d b d' b' : V}, opair d b ∈ I → opair d' b' ∈ I → opair (opair d b) (opair d' b') ∈ snR I ∨ opair d b = opair d' b' ∨ opair (opair d' b') (opair d b) ∈ snR I := by
    intro d b d' b' h h'
    rw [hR h h', hR h' h]
    obtain ⟨h1, h2, h3⟩ := hI.1 h
    obtain ⟨h1', h2', h3'⟩ := hI.1 h'
    rcases (hO.mem (hTκ _ h1)).trichotomy (hO.mem (hTκ _ h1')) with h4 | rfl | h4
    · exact .inl (.inl h4)
    · rcases ((hF h1).mem h2).trichotomy ((hF h1).mem h2') with h5 | rfl | h5
      · exact .inl (.inr ⟨rfl, h5⟩)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr ⟨rfl, h5⟩))
    · exact .inr (.inr (.inl h4))
  obtain ⟨e, he, h1, h2⟩ := exists_code_of_cdet hdet (fun i hi => ((mem_sep).1 hi).1)
    (fun i hi => by obtain ⟨d, b, rfl⟩ := hI' hi; rw [hAl hi]; exact fun p hp => (mem_snZ.1 hp).1)
    (fun i hi j hj => by obtain ⟨d, b, rfl⟩ := hI' hi; obtain ⟨d', b', rfl⟩ := hI' hj; exact htri hi hj)
    (fun X hX ⟨i, hi⟩ => by
      obtain ⟨d, b, rfl⟩ := hI' (hX i hi)
      obtain ⟨d₀, hd₀, ⟨b₁, hb₁⟩, hmin⟩ := (hO.mem (hTκ _ (hI.1 (hX _ hi)).1)).exists_least (P := fun d => ∃ b, opair d b ∈ X) ⟨b, hi⟩
      obtain ⟨h3, h4, -⟩ := hI.1 (hX _ hb₁)
      obtain ⟨b₀, hb₀, h5, hmin'⟩ := ((hF h3).mem h4).exists_least (P := fun b => opair d₀ b ∈ X) hb₁
      refine ⟨_, h5, fun j hj h6 => ?_⟩
      obtain ⟨d', b', rfl⟩ := hI' (hX j hj)
      rcases (hR (hX _ hj) (hX _ h5)).1 h6 with h7 | ⟨rfl, h7⟩
      · exact hmin d' h7 ⟨b', hj⟩
      · exact hmin' b' h7 hj)
    (fun i j z hi hj hz hz' => by
      obtain ⟨d, b, rfl⟩ := hI' hi
      obtain ⟨d', b', rfl⟩ := hI' hj
      rw [hAl hi] at hz
      rw [hCl hj, mem_sdiff, mem_union, not_or] at hz'
      by_cases hgb : app g d' = b'
      · subst hgb
        refine .inl ((htri hj hi).resolve_right ?_)
        rintro (h3 | h3)
        · obtain ⟨rfl, h4⟩ := opair_inj.1 h3
          exact hz'.2.2 (h4 ▸ hz)
        · obtain ⟨h4, h5, h6⟩ := hI.1 hi
          rcases (hR hi hj).1 h3 with h7 | ⟨rfl, h7⟩
          · exact hz'.2.1 (hPz h7 h4 h5 h6 hz)
          · exact mem_irrefl _ (h6 _ h7)
      · exact .inr fun p hp => (hBl hj).2 ⟨hp, hgb⟩)
    (fun i j z hi hj hz h3 => by
      have hi' := ((mem_sep).1 hi).1
      have hj' := ((mem_sep).1 hj).1
      obtain ⟨d, b, rfl⟩ := hI' hi'
      obtain ⟨d', b', rfl⟩ := hI' hj'
      rw [hAl hi'] at hz
      rw [hCl hj', mem_sdiff, mem_union, not_or]
      obtain ⟨h4, h5, h6⟩ := hI.1 hi'
      refine ⟨(mem_snZ.1 hz).1, fun h7 => ?_, fun h7 => ?_⟩
      · obtain ⟨-, x, hx, hxT, a, ha, hga, h8⟩ := mem_snP.1 h7
        refine hdisj h4 hxT ?_ ha hga h5 h8 hz
        rcases (hR hj' hi').1 h3 with h9 | ⟨rfl, -⟩
        · exact (hO.mem (hTκ _ h4)).trans hx h9
        · exact hx
      · obtain ⟨rfl, rfl⟩ := huniq hj' hi' h7 hz
        rcases (hR hj' hi').1 h3 with h9 | ⟨-, h9⟩ <;> exact mem_irrefl _ h9)
    (fun i hi => by
      have hi' := ((mem_sep).1 hi).1
      obtain ⟨d, b, rfl⟩ := hI' hi'
      obtain ⟨h4, h5, h6⟩ := hI.1 hi'
      obtain ⟨p, hp⟩ := (mem_snS.1 (hTG h4)).2.2 b h5
      refine ⟨p, p, by rwa [hAl hi'], by rwa [hAl hi'], (mem_snZ.1 hp).1, fun j hj h7 => ?_⟩
      obtain ⟨d', b', rfl⟩ := hI' hj
      rw [hAl hj] at h7
      obtain ⟨rfl, rfl⟩ := huniq hj hi' h7 hp
      exact (hBl hj).2 ⟨(mem_snZ.1 hp).1, (hJ.1 hi).2⟩)
  refine ⟨e, he, fun d hd => ⟨fun p hp hp1 _ => ?_, fun b hb hgb h3 => ?_⟩⟩
  · have h3 : opair d (app g d) ∈ I := hI.2 ⟨hd, (mem_snS.1 (hTG hd)).2.1, Subset.refl _⟩
    have h4 := h1 _ h3
    rw [hAl h3, hCl h3] at h4
    exact ((hBl h3).1 (h4 p hp1)).2 rfl
  · have h4 : opair d b ∈ I := hI.2 ⟨hd, hb, ((hF hd).mem hb).1 _ hgb⟩
    obtain ⟨p, hp, hp'⟩ := h2 _ (hJ.2 ⟨h4, fun h => mem_irrefl b (h ▸ hgb)⟩)
    rw [hAl h4] at hp hp'
    rw [hCl h4] at hp
    exact h3 p (mem_snZ.1 hp').1 hp hp'

omit hl hg hr hr' hs' in
theorem dl_snEm {M : (Fin k → V) → Prop} {P f h : (Fin k → V) → V} {e : V} (he : e ∈ Rl V) (hP : Fn Θ S M P) (hf : Fn Θ S M f) (hh : Fn Θ S M h)
    (hM : ∀ c, Tpl Θ c → M c → f c ∈ Θ) : Dl Θ S M fun c => SnEm S s e (P c) (f c) (h c) := by
  refine Dl.comp₃ D (P := SnEm S s e) (N := fun _ a _ => a ∈ Θ) ?_ hP hf hh hM
  have h1 : ∀ x a b : V, Rl V \ (x ∪ snZ S s a b) = sep (Rl V) fun p => ¬ (p ∈ x ∨ p ∈ snZ S s a b) := fun x a b => SetModel.ext fun p => by
    rw [mem_sdiff, mem_union, mem_sep]
  refine .ball D (.reals D) (fun _ _ _ => D.real) (.imp D (.uc D (fn_snZ D hs (.var D 1) (.var D 2) fun _ _ h => h.1) ?_ (.real D he) (.var D 3)
    fun _ _ _ => ⟨fun _ h => (mem_snZ.1 h).1, fun _ h => (mem_sdiff.1 h).1, he⟩) (.not (.mem D (.var D 3) (fn_snZ D hs (.var D 1) (.var D 2) fun _ _ h => h.1.1))))
  refine Fn.congr (Fn.sep D (R := fun c p => ¬ (p ∈ c 0 ∨ p ∈ snZ S s (c 1) (c 2))) (.reals D) (fun _ _ _ => D.real) (fun c => by prove_def) ?_) fun c _ _ => h1 _ _ _
  exact .not (.or D (.mem D (.var D 4) (.var D 0)) (.mem D (.var D 4) (fn_snZ D hs (.var D 1) (.var D 2) fun _ _ h => h.1.1.1)))

/-- **Strong normality inside one model.** Let `g : κ → κ` be a function with `g d ∈ F d` for a large set of `d`. Suppose that

* the real `r` gives the ordinal `η`, and the values of the real `s` at the elements of the base are codes for the set `snY`;
* the dichotomy holds for the set `snG`, and the coding games for `g`, `snG`, `snT` and for the tails of `g` are determined.

Then there is a real `y` with `g d = y^d` for a large set of `d`. The real `s` exists by `exists_snE` if there is no such `y`. -/
theorem strongNormality_core (h : Large Θ S l (sep (kp Θ S) fun d => app g d ∈ Ff Θ S d)) (hG : Dich Θ S l (snG Θ S l g r s)) (hgc : CDet (qPay Θ S g))
    (hGc : CDet (qPay Θ S (chi (kp Θ S) (snG Θ S l g r s)))) (hTc : CDet (qPay Θ S (chi (kp Θ S) (snT Θ S l g r s))))
    (hdet : CDet (snTail Θ S g r s (snT Θ S l g r s))) : ∃ y, y ∈ Rl V ∧ Large Θ S l (snEq Θ S g y) := by
  have hT := large_snT D hl hg hr hs (large_snG D hl hr hr' hs hs' h hG) hgc hGc
  obtain ⟨e, he, h1⟩ := exists_tail D hr hdet
  have hTS : ∀ {d}, d ∈ snT Θ S l g r s → d ∈ snS Θ S g r s := fun h => (mem_snG.1 (mem_snT.1 h).1).1
  let L : V → V → V → Prop := fun a d x => x ∈ snF S r a ∧ SnEm S s e (snP Θ S g r s (snT Θ S l g r s) d) a x ∧
    ∀ b, b ∈ snF S r a → x ∈ b → ¬ SnEm S s e (snP Θ S g r s (snT Θ S l g r s) d) a b
  have hL : Dl Θ S (fun c : Fin 3 → V => Dm Θ S (c 0) (c 1)) fun c => L (c 0) (c 1) (c 2) := by
    refine .and D (.mem D (.var D 2) (fn_snF D hr (.var D 0) fun _ _ h => h.1)) (.and D ?_ (.ball D (fn_snF D hr (.var D 0) fun _ _ h => h.1.1.1)
      (fun _ _ h => snF_small D h.1.1.1) (.imp D (.mem D (.var D 2) (.var D 3)) (.not ?_))))
    · exact dl_snEm D hs he (fn_snP D hg hr hs hgc hTc (.var D 1) fun _ _ h => h.1.2) (.var D 0) (.var D 2) fun _ _ h => h.1.1
    · exact dl_snEm D hs he (fn_snP D hg hr hs hgc hTc (.var D 1) fun _ _ h => h.1.1.1.1.2) (.var D 0) (.var D 3) fun _ _ h => h.1.1.1.1.1
  have hL' : ∀ d, d ∈ snT Θ S l g r s → ∀ x, L (Ff Θ S d) d x ↔ x = app g d := fun d hd x => by
    obtain ⟨hdκ, h2, -⟩ := mem_snS.1 (hTS hd)
    obtain ⟨h3, h4⟩ := h1 d hd
    have hO := isOrd_snF D hr (Ff_mem_card D hdκ)
    constructor
    · rintro ⟨h5, h6, h7⟩
      rcases (hO.mem h5).trichotomy (hO.mem h2) with h8 | h8 | h8
      · exact (h7 _ h2 h8 h3).elim
      · exact h8
      · exact (h4 x h5 h8 h6).elim
    · rintro rfl; exact ⟨h2, h3, h4⟩
  obtain ⟨x, hx⟩ : ∃ x, L l (kp Θ S) x := by
    by_contra hno
    have h2 := ae_Ff D hl (R := fun a d => ∀ x, x ∈ snF S r a → ¬ L a d x) (.of_dl (.ball D (fn_snF D hr (.var D 0) fun _ _ h => h.1) (fun _ _ h => snF_small D h.1)
      (.not (hL.comp₃ D (P := L) (N := fun a d _ => Dm Θ S a d) (.var D 0) (.var D 1) (.var D 2) fun _ _ h => h.1)))) fun x _ hx => hno ⟨x, hx⟩
    obtain ⟨d, -, h3, h4, -⟩ := hT.exists₂ D hl hT h2
    exact h3 _ (mem_snS.1 (hTS h4)).2.1 ((hL' d h4 _).2 rfl)
  obtain ⟨y, hy, rfl⟩ := D.onto l hl x (snF_subset _ _ _ _ hx.1)
  refine ⟨y, hy, hT.of_ae D hl (ae_Ff D hl (R := fun a d => L a d (pv S a y)) (.of_dl (hL.comp₃ D (P := L) (N := fun a d _ => Dm Θ S a d) (.var D 0) (.var D 1)
    (.pv D (.var D 0) (.real D hy) fun _ _ h => ⟨h.1, hy⟩) fun _ _ h => h)) hx) fun d hd h2 h3 => mem_snEq.2 ⟨hd, ((hL' d h2 _).1 h3).symm⟩⟩

end Core

end SetModel
