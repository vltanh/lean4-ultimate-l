module

public import UltimateL.Basic.Suslin.GoodClasses

/-!
# A Suslin set with a norm of the length of the largest good class

Let `Λ = gdM V` be the largest good class of sets of reals and `δ = supNm Λ` the supremum of the lengths of its norms.

* `IsSuslinCore X φ`: `δ` is regular, `φ` is a norm of the set of reals `X` onto `δ`, the sets `{x ∈ X : φ(x) < α}` for `α < δ` are in `Λ`, the two relations of the norm are projections of trees on
  `ω × δ`, and the complement of `X` is not Suslin.
* `IsSuslinCore.isSus`: `X` is the projection of a tree on `ω × δ`.

## References

* A. S. Kechris, W. H. Woodin and others, *Scales and Suslin cardinals*, Cabal Seminar.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {X φ : V}

/-- The set of reals `X` with the norm `φ` onto `δ = supNm (gdM V)` is Suslin and not co-Suslin, and the norm has Suslin relations and initial segments in the largest good class. -/
structure IsSuslinCore (X φ : V) : Prop where
  sub : X ⊆ Rl V
  reg : IsReg (supNm (gdM V))
  norm : IsNm X φ (supNm (gdM V))
  init : ∀ α, α ∈ supNm (gdM V) → sep X (fun x => app φ x ∈ α) ∈ gdM V
  le_sus : IsSus (supNm (gdM V)) (sep (Rl V) fun w => evn w ∈ X ∧ (odd w ∉ X ∨ app φ (evn w) ⊆ app φ (odd w)))
  lt_sus : IsSus (supNm (gdM V)) (sep (Rl V) fun w => evn w ∈ X ∧ (odd w ∉ X ∨ app φ (evn w) ∈ app φ (odd w)))
  not_sus : ¬ IsSuslin (Rl V \ X)

/-- The set of a Suslin core is the projection of a tree on `ω × δ`. -/
theorem IsSuslinCore.isSus (h : IsSuslinCore X φ) : IsSus (supNm (gdM V)) X := by
  obtain ⟨f, hf, hf'⟩ := (CtT.id (V := V)).jn CtT.id
  have h1 := h.le_sus.pre hf
  rwa [show pre (Rl V) f (sep (Rl V) fun w => evn w ∈ X ∧ (odd w ∉ X ∨ app φ (evn w) ⊆ app φ (odd w))) = X from SetModel.ext fun x => ?_] at h1
  rw [mem_pre, mem_sep]
  constructor
  · rintro ⟨hx, -, h2⟩; rw [hf' x hx, evn_jn hx hx] at h2; exact h2.1
  · intro hx
    have hx' := h.sub x hx
    rw [hf' x hx', evn_jn hx' hx', odd_jn hx' hx']
    exact ⟨hx', jn_mem hx' hx', hx, .inr (Subset.refl _)⟩

end SetModel
