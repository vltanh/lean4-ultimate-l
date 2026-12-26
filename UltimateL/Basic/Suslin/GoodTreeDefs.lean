module

public import UltimateL.Basic.Suslin.SuslinTrees
public import UltimateL.Basic.Reflection.CompareTrees

/-!
# Good trees

Let `T` be a tree on `ω × κ` and `U = p[T]` its projection. The structure `IsGT e κ T Ξ` collects the properties of `U` as a universal set for a class of sets of reals with the scale property: the
relations that are used are the sections of `U` at the numbers `e 0`, …, `e 4`.

* `x ≤ₙ y` is `LeN (num (e 0)) U n x y`, that is, `⟨e₀, n, x, y⟩ ∈ U`, and `x <ₙ y` is `LeN (num (e 1)) U n x y`.
* (G1) `κ` is an infinite ordinal, and `T` is a tree on `ω × κ`.
* (G2) `IsGTNorms`: the relations `≤ₙ` and `<ₙ` are those of a scale on `U`, whose first norm maps `U` onto `κ`.
* (G3) `IsGTCodes`: for `x ∈ U` the sections of `U` at `⟨e₂, x⟩` and at `⟨e₃, x⟩` are the set `InC` of the codes `⟨n, z, z'⟩` with `x ≤₀ z`, `x ≤₀ z'` and `⟨e₀, 0, x, z⟩ ≤ₙ ⟨e₀, 0, x, z'⟩`,
  and its complement.
* (G4) `IsGTList`: `Ξ x` is a sequence of reals of countable length, and `⟨e₄, x, u, z⟩ ∈ U` if and only if `u` codes an ordinal `β` below the length and `z` is the member `β` of the sequence.
* (G5) `IsGTUniv`: every projection of a tree on `ω × κ` is a section of `U`.
* (G6) `κ` is regular and uncountable.

`Last κ T` says that every Suslin set of reals is the projection of a tree on `ω × κ`, and that the complement of `p[T]` is not Suslin.

## Main results

Let `e : EndEmb W M` be an end embedding between models of ZF with the same reals.

* The clauses (G2) to (G4) are absolute: `EndEmb.exists_isGTNorms_iff`, `EndEmb.isGTCodes_iff`, `EndEmb.isGTList_iff`; (G1) is `EndEmb.isTreeOn_iff`.
* `EndEmb.exists_eq_of_subset_of_AD'`: if AD holds in `M` and `κ` is the length of a norm of `W` on a set of reals, then the subsets of `κ` in `M`, and those of every set that injects into `κ` in
  `W`, belong to `W`. This is a consequence of the coding lemma.
* `EndEmb.isReg_iff_of_AD`: under the same assumptions the regularity of `κ` is absolute.
* `EndEmb.isGT_of_map`, `EndEmb.isGT_iff_of_AD`: a good tree of `M` that belongs to `W` is a good tree in `W`, and the converse holds if `M` satisfies AD.

## References

* J. R. Steel, *The derived model theorem*.
* Y. N. Moschovakis, *Descriptive set theory*, Sections 4B, 6C and 7D.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The relation number `n` in the section of `U` at `a`: `⟨a, n, x, y⟩ ∈ U`. -/
def LeN (a U n x y : V) : Prop := mk a (mk n (jn x y)) ∈ U

@[defn] protected theorem DP.leN {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => LeN (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.LeN; prove_def

/-- The sequence `φ` is a scale on `U`, its first norm maps `U` onto `κ`, and its norms give the relations `LeN a U m` and `LeN b U m`. A real outside of `U` is above all members of `U`. -/
structure IsGTNorms (a b κ U φ : V) : Prop where
  semi : IsSemiscale φ U
  lsc : ∀ s x m, m ∈ (omega : V) → IsFunc s omega U → x ∈ Rl V → ConvR s x → (∀ m, m ∈ (omega : V) → EvConst (app φ m) s) →
    ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → app (app φ m) x ⊆ app (app φ m) (app s i)
  onto : ∀ β, β ∈ κ ↔ ∃ x, x ∈ U ∧ app (app φ ∅) x = β
  le : ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (LeN a U m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app φ m) x ⊆ app (app φ m) y))
  lt : ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (LeN b U m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app φ m) x ∈ app (app φ m) y))

theorem isGTNorms_iff {a b κ U φ : V} : IsGTNorms a b κ U φ ↔ IsSemiscale φ U ∧
    (∀ s x m, m ∈ (omega : V) → IsFunc s omega U → x ∈ Rl V → ConvR s x → (∀ m, m ∈ (omega : V) → EvConst (app φ m) s) →
      ∃ N, N ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → N ⊆ i → app (app φ m) x ⊆ app (app φ m) (app s i)) ∧
    (∀ β, β ∈ κ ↔ ∃ x, x ∈ U ∧ app (app φ ∅) x = β) ∧
    (∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (LeN a U m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app φ m) x ⊆ app (app φ m) y))) ∧
    ∀ m x y, m ∈ (omega : V) → x ∈ Rl V → y ∈ Rl V → (LeN b U m x y ↔ x ∈ U ∧ (y ∉ U ∨ app (app φ m) x ∈ app (app φ m) y)) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

@[defn] protected theorem DP.isGTNorms {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => IsGTNorms (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by simp only [isGTNorms_iff]; prove_def

/-- The real `v` is a code `⟨n, z, z'⟩` with `x ≤₀ z`, `x ≤₀ z'` and `⟨a, 0, x, z⟩ ≤ₙ ⟨a, 0, x, z'⟩`, for the relations in the section of `U` at `a`. -/
def InC (a U x v : V) : Prop := ∃ m z z', m ∈ (omega : V) ∧ z ∈ Rl V ∧ z' ∈ Rl V ∧ v = mk m (jn z z') ∧ LeN a U ∅ x z ∧ LeN a U ∅ x z' ∧
  LeN a U m (mk a (mk ∅ (jn x z))) (mk a (mk ∅ (jn x z')))

@[defn] protected theorem DP.inC {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => InC (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.InC; prove_def

/-- For `x ∈ U` the sections of `U` at `⟨c, x⟩` and `⟨c', x⟩` are the set `InC a U x` and its complement. -/
def IsGTCodes (a c c' U : V) : Prop := ∀ x v, x ∈ U → v ∈ Rl V → (mk c (jn x v) ∈ U ↔ InC a U x v) ∧ (mk c' (jn x v) ∈ U ↔ ¬ InC a U x v)

@[defn] protected theorem DP.isGTCodes {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => IsGTCodes (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.IsGTCodes; prove_def

/-- For each real `x`, `Ξ x` is a sequence of reals of countable length, and `⟨r, x, u, z⟩ ∈ U` if and only if `u` codes an ordinal `β` below the length and `z` is the member `β`. -/
structure IsGTList (r U Ξ : V) : Prop where
  isOrd : ∀ x, x ∈ Rl V → IsOrd (dom (app Ξ x))
  ctbl : ∀ x, x ∈ Rl V → dom (app Ξ x) ≼ᶜ omega
  isFunc : ∀ x, x ∈ Rl V → IsFunc (app Ξ x) (dom (app Ξ x)) (Rl V)
  mem_iff : ∀ x u z, x ∈ Rl V → u ∈ Rl V → z ∈ Rl V → (tp4 r x u z ∈ U ↔ ∃ β, β ∈ dom (app Ξ x) ∧ OrdCode u β ∧ z = app (app Ξ x) β)

theorem isGTList_iff {r U Ξ : V} : IsGTList r U Ξ ↔ (∀ x, x ∈ Rl V → IsOrd (dom (app Ξ x))) ∧ (∀ x, x ∈ Rl V → dom (app Ξ x) ≼ᶜ omega) ∧
    (∀ x, x ∈ Rl V → IsFunc (app Ξ x) (dom (app Ξ x)) (Rl V)) ∧
    ∀ x u z, x ∈ Rl V → u ∈ Rl V → z ∈ Rl V → (tp4 r x u z ∈ U ↔ ∃ β, β ∈ dom (app Ξ x) ∧ OrdCode u β ∧ z = app (app Ξ x) β) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

@[defn] protected theorem DP.isGTList {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DP fun c => IsGTList (f₁ c) (f₂ c) (f₃ c) := by
  simp only [isGTList_iff]; prove_def

/-- Every projection of a tree on `ω × κ` is a section of `U`. -/
def IsGTUniv (κ U : V) : Prop := ∀ E, IsSus κ E → ∃ i w, i ∈ (omega : V) ∧ w ∈ Rl V ∧ ∀ y, y ∈ Rl V → (y ∈ E ↔ mk i (jn w y) ∈ U)

@[defn] protected theorem DP.isGTUniv {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsGTUniv (f c) (g c) := by unfold SetModel.IsGTUniv; prove_def

/-- `T` is a good tree on `ω × κ`, for the numbers `e` of the sections and the lists `Ξ`. -/
structure IsGT (e : Fin 5 → ℕ) (κ T Ξ : V) : Prop where
  ord : IsOrd κ
  inf : omega ⊆ κ
  tree : IsTreeOn T κ
  norms : ∃ φ, IsGTNorms (num (e 0)) (num (e 1)) κ (proj T κ) φ
  codes : IsGTCodes (num (e 0)) (num (e 2)) (num (e 3)) (proj T κ)
  list : IsGTList (num (e 4)) (proj T κ) Ξ
  univ : IsGTUniv κ (proj T κ)
  reg : IsReg κ
  unc : omega ∈ κ

theorem isGT_iff {e : Fin 5 → ℕ} {κ T Ξ : V} : IsGT e κ T Ξ ↔ IsOrd κ ∧ omega ⊆ κ ∧ IsTreeOn T κ ∧ (∃ φ, IsGTNorms (num (e 0)) (num (e 1)) κ (proj T κ) φ) ∧
    IsGTCodes (num (e 0)) (num (e 2)) (num (e 3)) (proj T κ) ∧ IsGTList (num (e 4)) (proj T κ) Ξ ∧ IsGTUniv κ (proj T κ) ∧ IsReg κ ∧ omega ∈ κ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

@[defn] protected theorem DP.isGT {e : Fin 5 → ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => IsGT e (f c) (g c) (h c) := by
  simp only [isGT_iff]; prove_def

/-- Every Suslin set of reals is the projection of a tree on `ω × κ`, and the complement of the projection of `T` is not Suslin. -/
def Last (κ T : V) : Prop := (∀ E, IsSuslin E → IsSus κ E) ∧ ¬ IsSuslin (Rl V \ proj T κ)

@[defn] protected theorem DP.last {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => Last (f c) (g c) := by unfold SetModel.Last; prove_def

/-- A sequence of functions to the ordinals that induce the same prewellorders as the norms, with the same first function, has the same properties. -/
theorem IsGTNorms.congr {a b κ X φ ψ : V} (h : IsGTNorms a b κ X φ) (hF : ∀ m, m ∈ (omega : V) → IsFn (app ψ m) X)
    (hO : ∀ m x, m ∈ (omega : V) → x ∈ X → IsOrd (app (app ψ m) x))
    (he : ∀ m x y, m ∈ (omega : V) → x ∈ X → y ∈ X → (app (app ψ m) x ⊆ app (app ψ m) y ↔ app (app φ m) x ⊆ app (app φ m) y))
    (h0 : ∀ x, x ∈ X → app (app ψ ∅) x = app (app φ ∅) x) : IsGTNorms a b κ X ψ := by
  have h1 : ∀ m x y, m ∈ (omega : V) → x ∈ X → y ∈ X → (app (app ψ m) x = app (app ψ m) y ↔ app (app φ m) x = app (app φ m) y) := fun m x y hm hx hy => by
    constructor <;> intro h1
    · exact Subset.antisymm ((he m x y hm hx hy).1 (h1 ▸ Subset.refl _)) ((he m y x hm hy hx).1 (h1 ▸ Subset.refl _))
    · exact Subset.antisymm ((he m x y hm hx hy).2 (h1 ▸ Subset.refl _)) ((he m y x hm hy hx).2 (h1 ▸ Subset.refl _))
  have h2 : ∀ m x y, m ∈ (omega : V) → x ∈ X → y ∈ X → (app (app ψ m) x ∈ app (app ψ m) y ↔ app (app φ m) x ∈ app (app φ m) y) := fun m x y hm hx hy => by
    rw [← not_iff_not, (hO m x hm hx).not_mem_iff (hO m y hm hy), (h.semi.isOrd m x hm hx).not_mem_iff (h.semi.isOrd m y hm hy), he m y x hm hy hx]
  have h3 : ∀ s, IsFunc s omega X → (∀ m, m ∈ (omega : V) → EvConst (app ψ m) s) → ∀ m, m ∈ (omega : V) → EvConst (app φ m) s := fun s hs h4 m hm => by
    obtain ⟨N, hN, h5⟩ := h4 m hm
    exact ⟨N, hN, fun i hi hNi => (h1 m _ _ hm (hs.app_mem hi) (hs.app_mem hN)).1 (h5 i hi hNi)⟩
  refine ⟨⟨h.semi.sub, hF, hO, fun s x hs hx hc hv => h.semi.lim s x hs hx hc (h3 s hs hv)⟩, fun s x m hm hs hx hc hv => ?_, fun β => (h.onto β).trans ?_, fun m x y hm hx hy => ?_,
    fun m x y hm hx hy => ?_⟩
  · obtain ⟨N, hN, h4⟩ := h.lsc s x m hm hs hx hc (h3 s hs hv)
    exact ⟨N, hN, fun i hi hNi => (he m _ _ hm (h.semi.lim s x hs hx hc (h3 s hs hv)) (hs.app_mem hi)).2 (h4 i hi hNi)⟩
  · exact exists_congr fun x => and_congr_right fun hx => by rw [h0 x hx]
  · rw [h.le m x y hm hx hy]
    refine and_congr_right fun hx' => ?_
    by_cases hy' : y ∈ X
    · rw [he m x y hm hx' hy']
    · exact iff_of_true (.inl hy') (.inl hy')
  · rw [h.lt m x y hm hx hy]
    refine and_congr_right fun hx' => ?_
    by_cases hy' : y ∈ X
    · rw [h2 m x y hm hx' hy']
    · exact iff_of_true (.inl hy') (.inl hy')

/-- The ordinal `κ` is the length of the first norm. -/
theorem IsGTNorms.isNm {a b κ X φ : V} (h : IsGTNorms a b κ X φ) (hκ : IsOrd κ) : IsNm X (app φ ∅) κ :=
  ⟨hκ, (h.semi.isFn _ empty_mem_omega).isFunc fun x hx => (h.onto _).2 ⟨x, hx, rfl⟩, fun β hβ => (h.onto β).1 hβ⟩

/-- An ordinal is countable if and only if it is coded by a real. -/
theorem leC_omega_iff_exists_ordCode {β : V} (hβ : IsOrd β) : β ≼ᶜ omega ↔ ∃ u, u ∈ Rl V ∧ OrdCode u β := by
  constructor
  · intro h
    obtain ⟨k, hk, h1, h2⟩ := exists_enum_omega β (succ_leC_omega h)
    refine exists_ordCode hβ (hk.isFunc fun i hi => ?_) h2
    rcases h1 i hi with h3 | h3
    · exact h3
    · rw [h3]; exact mem_succ.2 (.inr rfl)
  · rintro ⟨u, -, -, k, hk, hs, -⟩
    exact (leC_of_subset fun z hz => mem_succ.2 (.inl hz)).trans (leC_of_surj_ord isOrd_omega (F := app k) hs)

end Defs

section Uniform

variable {n : ℕ} {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.leN (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => LeN (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.LeN; prove_up

@[defnu] protected theorem UP.isGTNorms (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => IsGTNorms (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by simp only [isGTNorms_iff]; prove_up

@[defnu] protected theorem UP.inC (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UP fun A c => InC (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold SetModel.InC; prove_up

@[defnu] protected theorem UP.isGTCodes (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UP fun A c => IsGTCodes (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold SetModel.IsGTCodes; prove_up

@[defnu] protected theorem UP.isGTList (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UP fun A c => IsGTList (f₁ A c) (f₂ A c) (f₃ A c) := by
  simp only [isGTList_iff, LeC, IsInj]; prove_up

@[defnu] protected theorem UP.isGTUniv (h₁ : UT f₁) (h₂ : UT f₂) : UP fun A c => IsGTUniv (f₁ A c) (f₂ A c) := by unfold SetModel.IsGTUniv; prove_up

@[defnu] protected theorem UP.isGT {e : Fin 5 → ℕ} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UP fun A c => IsGT e (f₁ A c) (f₂ A c) (f₃ A c) := by
  simp only [isGT_iff, IsReg, IsTreeOn]; prove_up

@[defnu] protected theorem UP.last (h₁ : UT f₁) (h₂ : UT f₂) : UP fun A c => Last (f₁ A c) (f₂ A c) := by unfold SetModel.Last; prove_up

end Uniform

/-! ### Absoluteness between models with the same reals -/

namespace EndEmb

variable {W : Type u} {M : Type v} [L.Structure W] [L.Structure M] [IsZF W] [IsZF M] (e : EndEmb W M)

theorem forall_omega {P : M → Prop} : (∀ m, m ∈ (omega : M) → P m) ↔ ∀ m, m ∈ (omega : W) → P (e m) := by rw [← e.map_omega, e.forall_mem]

theorem exists_mem_omega {P : M → Prop} : (∃ m, m ∈ (omega : M) ∧ P m) ↔ ∃ m, m ∈ (omega : W) ∧ P (e m) := by rw [← e.map_omega, e.exists_mem]

theorem convR_iff {s x : W} : ConvR (e s) (e x) ↔ ConvR s x := by
  unfold ConvR
  simp only [e.forall_omega, e.exists_mem_omega, e.subset_iff, ← e.map_app, e.eq_iff]

theorem evConst_iff {f s : W} : EvConst (e f) (e s) ↔ EvConst f s := by
  unfold EvConst
  simp only [e.forall_omega, e.exists_mem_omega, e.subset_iff, ← e.map_app, e.eq_iff]

theorem leN_iff {a X m x y : W} (ha : a ∈ (omega : W)) (hm : m ∈ (omega : W)) (hx : x ∈ Rl W) (hy : y ∈ Rl W) :
    LeN (e a) (e X) (e m) (e x) (e y) ↔ LeN a X m x y := by
  unfold LeN
  rw [← e.map_jn hx hy, ← e.map_mk hm (jn_mem hx hy), ← e.map_mk ha (mk_mem hm (jn_mem hx hy)), e.mem_iff]

variable (hR : e (Rl W) = Rl M)

include hR

theorem forall_Rl {P : M → Prop} : (∀ x, x ∈ Rl M → P x) ↔ ∀ x, x ∈ Rl W → P (e x) := by rw [← hR, e.forall_mem]

theorem exists_mem_Rl {P : M → Prop} : (∃ x, x ∈ Rl M ∧ P x) ↔ ∃ x, x ∈ Rl W ∧ P (e x) := by rw [← hR, e.exists_mem]

/-- A sequence of reals belongs to every model with the same reals. -/
theorem exists_eq_of_seq {X : W} (hX : X ⊆ Rl W) {s : M} (hs : IsFunc s omega (e X)) : ∃ s', IsFunc s' omega X ∧ s = e s' := by
  obtain ⟨r, hr, h1⟩ := exists_row (hs.isFn.isFunc fun m hm => hR ▸ e.subset_iff.2 hX _ (hs.app_mem hm))
  rw [← hR] at hr
  obtain ⟨r, hr, rfl⟩ := e.mem_map.1 hr
  have h2 : ∀ m, m ∈ (omega : W) → app s (e m) = e (app (lam omega fun m => row m r) m) := fun m hm => by
    rw [app_lam hm, e.map_row, h1 _ (e.mem_omega_iff.2 hm)]
  have h3 : IsFunc (lam omega fun m => row m r) omega X := (isFn_lam _).isFunc fun m hm => by
    rw [← e.mem_iff, ← h2 m hm]; exact hs.app_mem (e.mem_omega_iff.2 hm)
  have h4 : IsFunc (e (lam omega fun m => row m r)) omega (e X) := by rw [← e.map_omega, e.isFunc_iff]; exact h3
  refine ⟨_, h3, hs.ext h4 (e.forall_omega.2 fun m hm => ?_)⟩
  rw [h2 m hm, e.map_app]

theorem forall_seq {X : W} (hX : X ⊆ Rl W) {P : M → Prop} : (∀ s, IsFunc s omega (e X) → P s) ↔ ∀ s, IsFunc s omega X → P (e s) :=
  ⟨fun h s hs => h _ (by rw [← e.map_omega, e.isFunc_iff]; exact hs), fun h s hs => by obtain ⟨s', hs', rfl⟩ := e.exists_eq_of_seq hR hX hs; exact h s' hs'⟩

/-- The projection of a tree on `ω × κ` is absolute between models with the same reals. -/
theorem map_proj {T κ : W} (hT : IsTreeOn T κ) (hκ : IsOrd κ) : e (proj T κ) = proj (e T) (e κ) := e.eq_of fun u => by
  constructor
  · intro hu
    have h1 := mem_Rl.2 (mem_proj.1 hu).1
    rw [← hR] at h1
    obtain ⟨x, -, rfl⟩ := e.mem_map.1 h1
    exact ⟨x, (e.mem_proj_iff_of_ord hT (.of_ord hκ)).1 hu, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact (e.mem_proj_iff_of_ord hT (.of_ord hκ)).2 hx

theorem isSemiscale_iff {φ X : W} (hX : X ⊆ Rl W) : IsSemiscale (e φ) (e X) ↔ IsSemiscale φ X := by
  simp only [SetModel.isSemiscale_iff]
  rw [← hR, e.subset_iff, hR]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · simp only [e.forall_omega, ← e.map_app, e.isFn_iff]
  · constructor
    · intro h m x hm hx
      have h1 := h (e m) (e x) (e.mem_omega_iff.2 hm) (e.mem_iff.2 hx)
      rwa [← e.map_app, ← e.map_app, e.isOrd_iff] at h1
    · intro h m x hm hx
      obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
      obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
      rw [← e.map_app, ← e.map_app, e.isOrd_iff]
      exact h m x hm' hx'
  · constructor
    · intro h s x hs hx h1 h2
      refine e.mem_iff.1 (h (e s) (e x) (by rw [← e.map_omega, e.isFunc_iff]; exact hs) (e.mem_Rl_iff.2 hx) (e.convR_iff.2 h1) (e.forall_omega.2 fun m hm => ?_))
      rw [← e.map_app, e.evConst_iff]; exact h2 m hm
    · intro h s x hs hx h1 h2
      obtain ⟨s, hs', rfl⟩ := e.exists_eq_of_seq hR hX hs
      rw [← hR] at hx
      obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
      refine e.mem_iff.2 (h s x hs' hx' (e.convR_iff.1 h1) fun m hm => ?_)
      rw [← e.evConst_iff, e.map_app]; exact h2 _ (e.mem_omega_iff.2 hm)

theorem isGTNorms_iff {a b κ X φ : W} (ha : a ∈ (omega : W)) (hb : b ∈ (omega : W)) (hX : X ⊆ Rl W) :
    IsGTNorms (e a) (e b) (e κ) (e X) (e φ) ↔ IsGTNorms a b κ X φ := by
  simp only [SetModel.isGTNorms_iff]
  rw [e.isSemiscale_iff hR hX]
  have h0 : (∅ : M) = e ∅ := e.map_empty.symm
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · constructor
    · intro h s x m hm hs hx h1 h2
      have h3 := h (e s) (e x) (e m) (e.mem_omega_iff.2 hm) (by rw [← e.map_omega, e.isFunc_iff]; exact hs) (e.mem_Rl_iff.2 hx) (e.convR_iff.2 h1)
        (e.forall_omega.2 fun m hm => by rw [← e.map_app, e.evConst_iff]; exact h2 m hm)
      simpa only [e.forall_omega, e.exists_mem_omega, e.subset_iff, ← e.map_app] using h3
    · intro h s x m hm hs hx h1 h2
      obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
      obtain ⟨s, hs', rfl⟩ := e.exists_eq_of_seq hR hX hs
      rw [← hR] at hx
      obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
      have h3 := h s x m hm' hs' hx' (e.convR_iff.1 h1) fun m hm => by rw [← e.evConst_iff, e.map_app]; exact h2 _ (e.mem_omega_iff.2 hm)
      simpa only [e.forall_omega, e.exists_mem_omega, e.subset_iff, ← e.map_app] using h3
  · rw [h0]
    constructor
    · intro h β
      rw [← e.mem_iff, h, e.exists_mem]
      simp only [← e.map_app, e.eq_iff]
    · intro h β
      rw [e.mem_map, e.exists_mem]
      constructor
      · rintro ⟨β, hβ, rfl⟩
        obtain ⟨x, hx, h1⟩ := (h β).1 hβ
        exact ⟨x, hx, by rw [← e.map_app, ← e.map_app, h1]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, (h _).2 ⟨x, hx, rfl⟩, by rw [e.map_app, e.map_app]⟩
  · constructor
    · intro h m x y hm hx hy
      have h1 := h (e m) (e x) (e y) (e.mem_omega_iff.2 hm) (e.mem_Rl_iff.2 hx) (e.mem_Rl_iff.2 hy)
      rwa [e.leN_iff ha hm hx hy, e.mem_iff, e.mem_iff, ← e.map_app, ← e.map_app, ← e.map_app, e.subset_iff] at h1
    · intro h m x y hm hx hy
      obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
      rw [← hR] at hx hy
      obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
      obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
      rw [e.leN_iff ha hm' hx' hy', e.mem_iff, e.mem_iff, ← e.map_app, ← e.map_app, ← e.map_app, e.subset_iff]
      exact h m x y hm' hx' hy'
  · constructor
    · intro h m x y hm hx hy
      have h1 := h (e m) (e x) (e y) (e.mem_omega_iff.2 hm) (e.mem_Rl_iff.2 hx) (e.mem_Rl_iff.2 hy)
      rwa [e.leN_iff hb hm hx hy, e.mem_iff, e.mem_iff, ← e.map_app, ← e.map_app, ← e.map_app, e.mem_iff] at h1
    · intro h m x y hm hx hy
      obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
      rw [← hR] at hx hy
      obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
      obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
      rw [e.leN_iff hb hm' hx' hy', e.mem_iff, e.mem_iff, ← e.map_app, ← e.map_app, ← e.map_app, e.mem_iff]
      exact h m x y hm' hx' hy'

omit hR in
/-- If a real of `W` codes an ordinal `γ` of `M`, then `γ` belongs to `W`, and the real codes it there. -/
theorem exists_eq_of_ordCode {u : W} {γ : M} (h : OrdCode (e u) γ) : ∃ β, γ = e β ∧ OrdCode u β := by
  obtain ⟨hγ, k, hk, hs, hu⟩ := h
  have hu' : ∀ i j, i ∈ (omega : W) → j ∈ (omega : W) → (app u (pr i j) = ∅ ↔ app k (e i) ⊆ app k (e j)) := fun i j hi hj => by
    rw [← hu _ _ (e.mem_omega_iff.2 hi) (e.mem_omega_iff.2 hj), ← e.map_pr, ← e.map_app, ← e.map_empty, e.eq_iff]
  have hko : ∀ i, i ∈ (omega : W) → IsOrd (app k (e i)) := fun i hi => hγ.succ.mem (hk.app_mem (e.mem_omega_iff.2 hi))
  obtain ⟨g, α, hg, h1⟩ := exists_norm (X := (omega : W)) (R := fun i j => app u (pr i j) = ∅)
    (fun i j hi hj => by rw [hu' i j hi hj, hu' j i hj hi]; exact ((hko i hi).mem_or_subset (hko j hj)).imp_left fun h => (hko j hj).1 _ h)
    (fun i j l hi hj hl h1 h2 => (hu' i l hi hl).2 (Subset.trans ((hu' i j hi hj).1 h1) ((hu' j l hj hl).1 h2)))
    (fun B hB ⟨i₀, hi₀⟩ => by
      obtain ⟨ξ, hξ, ⟨i, hi, rfl⟩, h2⟩ := (hko i₀ (hB _ hi₀)).exists_least (P := fun ξ => ∃ i, i ∈ e B ∧ app k i = ξ) ⟨_, e.mem_iff.2 hi₀, rfl⟩
      obtain ⟨i, hi', rfl⟩ := e.mem_map.1 hi
      exact ⟨i, hi', fun j hj => (hu' i j (hB i hi') (hB j hj)).2 (((hko j (hB j hj)).not_mem_iff hξ).1 fun h3 => h2 _ h3 ⟨_, e.mem_iff.2 hj, rfl⟩)⟩)
  have h2 : IsNm (omega : M) (e g) (e α) := ⟨e.isOrd_iff.2 hg.1, by rw [← e.map_omega, e.isFunc_iff]; exact hg.2.1, fun β hβ => by
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    obtain ⟨i, hi, rfl⟩ := hg.2.2 β hβ'
    exact ⟨e i, e.mem_omega_iff.2 hi, (e.map_app g i).symm⟩⟩
  obtain ⟨-, h3⟩ := h2.unique (⟨hγ.succ, hk, hs⟩ : IsNm (omega : M) k (succ γ)) fun i j hi hj => by
    obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
    obtain ⟨j, hj', rfl⟩ := e.exists_omega hj
    rw [← e.map_app, ← e.map_app, e.subset_iff, ← h1 i j hi' hj', hu' i j hi' hj']
  obtain ⟨β, hβ, rfl⟩ := e.mem_map.1 (h3 ▸ mem_succ.2 (.inr rfl) : γ ∈ e α)
  rw [← e.map_succ, e.eq_iff] at h3
  subst h3
  exact ⟨β, rfl, e.isOrd_iff.1 hγ, g, hg.2.1, hg.2.2, fun i j hi hj => h1 i j hi hj⟩

omit hR in
theorem ordCode_iff {u β : W} : OrdCode (e u) (e β) ↔ OrdCode u β :=
  ⟨fun h => by obtain ⟨β', h1, h2⟩ := e.exists_eq_of_ordCode h; rwa [e.eq_iff.1 h1], e.ordCode⟩

/-- The countable ordinals are the same in models with the same reals. -/
theorem leC_omega_iff_of_isOrd {β : W} (hβ : IsOrd β) : e β ≼ᶜ omega ↔ β ≼ᶜ omega := by
  rw [leC_omega_iff_exists_ordCode hβ, leC_omega_iff_exists_ordCode (e.isOrd_iff.2 hβ), e.exists_mem_Rl hR]
  simp only [e.ordCode_iff]

theorem inC_iff {a X x v : W} (ha : a ∈ (omega : W)) (hx : x ∈ Rl W) : InC (e a) (e X) (e x) (e v) ↔ InC a X x v := by
  have h0 := empty_mem_omega (V := W)
  have h1 : ∀ {z : W}, z ∈ Rl W → SetModel.mk (e a) (SetModel.mk ∅ (jn (e x) (e z))) = e (SetModel.mk a (SetModel.mk ∅ (jn x z))) := fun hz => by
    rw [e.map_mk ha (mk_mem h0 (jn_mem hx hz)), e.map_mk h0 (jn_mem hx hz), e.map_jn hx hz, e.map_empty]
  have h2 : ∀ {z : W}, z ∈ Rl W → SetModel.mk a (SetModel.mk ∅ (jn x z)) ∈ Rl W := fun hz => mk_mem ha (mk_mem h0 (jn_mem hx hz))
  have h3 : ∀ {z : W}, z ∈ Rl W → (LeN (e a) (e X) ∅ (e x) (e z) ↔ LeN a X ∅ x z) := fun hz => by rw [← e.map_empty, e.leN_iff ha h0 hx hz]
  constructor
  · rintro ⟨m, z, z', hm, hz, hz', hv, h4, h5, h6⟩
    obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
    rw [← hR] at hz hz'
    obtain ⟨z, hz1, rfl⟩ := e.mem_map.1 hz
    obtain ⟨z', hz1', rfl⟩ := e.mem_map.1 hz'
    rw [h1 hz1, h1 hz1', e.leN_iff ha hm' (h2 hz1) (h2 hz1')] at h6
    rw [← e.map_jn hz1 hz1', ← e.map_mk hm' (jn_mem hz1 hz1'), e.eq_iff] at hv
    exact ⟨m, z, z', hm', hz1, hz1', hv, (h3 hz1).1 h4, (h3 hz1').1 h5, h6⟩
  · rintro ⟨m, z, z', hm, hz, hz', rfl, h4, h5, h6⟩
    refine ⟨e m, e z, e z', e.mem_omega_iff.2 hm, e.mem_Rl_iff.2 hz, e.mem_Rl_iff.2 hz', by rw [e.map_mk hm (jn_mem hz hz'), e.map_jn hz hz'], (h3 hz).2 h4, (h3 hz').2 h5, ?_⟩
    rw [h1 hz, h1 hz', e.leN_iff ha hm (h2 hz) (h2 hz')]; exact h6

/-- **(G3) is absolute.** -/
theorem isGTCodes_iff {a c c' X : W} (ha : a ∈ (omega : W)) (hc : c ∈ (omega : W)) (hc' : c' ∈ (omega : W)) (hX : X ⊆ Rl W) :
    IsGTCodes (e a) (e c) (e c') (e X) ↔ IsGTCodes a c c' X := by
  have h1 : ∀ {d x v : W}, d ∈ (omega : W) → x ∈ Rl W → v ∈ Rl W → (SetModel.mk (e d) (jn (e x) (e v)) ∈ e X ↔ SetModel.mk d (jn x v) ∈ X) := fun hd hx hv => by
    rw [← e.map_jn hx hv, ← e.map_mk hd (jn_mem hx hv), e.mem_iff]
  constructor
  · intro h x v hx hv
    have h2 := h (e x) (e v) (e.mem_iff.2 hx) (e.mem_Rl_iff.2 hv)
    rwa [h1 hc (hX x hx) hv, h1 hc' (hX x hx) hv, e.inC_iff hR ha (hX x hx)] at h2
  · intro h x v hx hv
    obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
    rw [← hR] at hv
    obtain ⟨v, hv', rfl⟩ := e.mem_map.1 hv
    rw [h1 hc (hX x hx') hv', h1 hc' (hX x hx') hv', e.inC_iff hR ha (hX x hx')]
    exact h x v hx' hv'

/-- **(G4) is absolute.** -/
theorem isGTList_iff {r X Ξ : W} (hr : r ∈ (omega : W)) : IsGTList (e r) (e X) (e Ξ) ↔ IsGTList r X Ξ := by
  have h1 : ∀ x, x ∈ Rl W → IsOrd (dom (app Ξ x)) → ((dom (app (e Ξ) (e x)) ≼ᶜ omega) ↔ dom (app Ξ x) ≼ᶜ omega) := fun x _ h => by
    rw [← e.map_app, ← e.map_dom, e.leC_omega_iff_of_isOrd hR h]
  have h2 : ∀ x u z, x ∈ Rl W → u ∈ Rl W → z ∈ Rl W → ((tp4 (e r) (e x) (e u) (e z) ∈ e X ↔ ∃ β, β ∈ dom (app (e Ξ) (e x)) ∧ OrdCode (e u) β ∧ e z = app (app (e Ξ) (e x)) β) ↔
      (tp4 r x u z ∈ X ↔ ∃ β, β ∈ dom (app Ξ x) ∧ OrdCode u β ∧ z = app (app Ξ x) β)) := fun x u z hx hu hz => by
    rw [← e.map_app, ← e.map_dom, e.exists_mem, tp4, ← e.map_jn hu hz, ← e.map_jn hx (jn_mem hu hz), ← e.map_mk hr (jn_mem hx (jn_mem hu hz)), e.mem_iff]
    simp only [e.ordCode_iff, ← e.map_app, e.eq_iff]
    rfl
  constructor
  · intro h
    have h3 : ∀ x, x ∈ Rl W → IsOrd (dom (app Ξ x)) := fun x hx => by have h4 := h.isOrd (e x) (e.mem_Rl_iff.2 hx); rwa [← e.map_app, ← e.map_dom, e.isOrd_iff] at h4
    refine ⟨h3, fun x hx => (h1 x hx (h3 x hx)).1 (h.ctbl _ (e.mem_Rl_iff.2 hx)), fun x hx => ?_,
      fun x u z hx hu hz => (h2 x u z hx hu hz).1 (h.mem_iff _ _ _ (e.mem_Rl_iff.2 hx) (e.mem_Rl_iff.2 hu) (e.mem_Rl_iff.2 hz))⟩
    have h4 := h.isFunc (e x) (e.mem_Rl_iff.2 hx)
    rwa [← hR, ← e.map_app, ← e.map_dom, e.isFunc_iff] at h4
  · intro h
    refine ⟨(e.forall_Rl hR).2 fun x hx => ?_, (e.forall_Rl hR).2 fun x hx => (h1 x hx (h.isOrd x hx)).2 (h.ctbl x hx), (e.forall_Rl hR).2 fun x hx => ?_, fun x u z hx hu hz => ?_⟩
    · rw [← e.map_app, ← e.map_dom, e.isOrd_iff]; exact h.isOrd x hx
    · rw [← hR, ← e.map_app, ← e.map_dom, e.isFunc_iff]; exact h.isFunc x hx
    · rw [← hR] at hx hu hz
      obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
      obtain ⟨u, hu', rfl⟩ := e.mem_map.1 hu
      obtain ⟨z, hz', rfl⟩ := e.mem_map.1 hz
      exact (h2 x u z hx' hu' hz').2 (h.mem_iff x u z hx' hu' hz')

/-- **(G2) is absolute**: norms with the given relations exist in the smaller model if they exist in the larger one. -/
theorem exists_isGTNorms_iff {a b κ X : W} (ha : a ∈ (omega : W)) (hb : b ∈ (omega : W)) (hκ : IsOrd κ) (hX : X ⊆ Rl W) :
    (∃ φ, IsGTNorms (e a) (e b) (e κ) (e X) φ) ↔ ∃ φ, IsGTNorms a b κ X φ := by
  refine ⟨fun ⟨φ, hφ⟩ => ?_, fun ⟨φ, hφ⟩ => ⟨e φ, (e.isGTNorms_iff hR ha hb hX).2 hφ⟩⟩
  have hO : ∀ {m x : W}, m ∈ (omega : W) → x ∈ X → IsOrd (app (app φ (e m)) (e x)) := fun hm hx => hφ.semi.isOrd _ _ (e.mem_omega_iff.2 hm) (e.mem_iff.2 hx)
  have h1 : ∀ {m x y : W}, m ∈ (omega : W) → x ∈ X → y ∈ X → (LeN a X m x y ↔ app (app φ (e m)) (e x) ⊆ app (app φ (e m)) (e y)) := fun {m x y} hm hx hy => by
    rw [← e.leN_iff ha hm (hX _ hx) (hX _ hy), hφ.le _ _ _ (e.mem_omega_iff.2 hm) (e.mem_Rl_iff.2 (hX _ hx)) (e.mem_Rl_iff.2 (hX _ hy)), e.mem_iff, e.mem_iff,
      and_iff_right hx, or_iff_right (not_not.2 hy)]
  obtain ⟨ψ, hψ, h2⟩ := exists_fn_of_unique (R := fun m g => ∃ α, IsNm X g α ∧ ∀ x y, x ∈ X → y ∈ X → (LeN a X m x y ↔ app g x ⊆ app g y)) (omega : W)
    (fun m hm => exists_norm (R := LeN a X m) (fun x y hx hy => by rw [h1 hm hx hy, h1 hm hy hx]; exact ((hO hm hx).mem_or_subset (hO hm hy)).imp_left fun h => (hO hm hy).1 _ h)
      (fun x y z hx hy hz h h' => (h1 hm hx hz).2 (Subset.trans ((h1 hm hx hy).1 h) ((h1 hm hy hz).1 h')))
      (fun B hB ⟨x₀, hx₀⟩ => by
        obtain ⟨ξ, hξ, ⟨x, hx, rfl⟩, h2⟩ := (hO hm (hB _ hx₀)).exists_least (P := fun ξ => ∃ x, x ∈ e B ∧ app (app φ (e m)) x = ξ) ⟨_, e.mem_iff.2 hx₀, rfl⟩
        obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
        exact ⟨x, hx', fun y hy => (h1 hm (hB x hx') (hB y hy)).2 (((hO hm (hB y hy)).not_mem_iff hξ).1 fun h3 => h2 _ h3 ⟨_, e.mem_iff.2 hy, rfl⟩)⟩))
    (fun m _ g g' ⟨α, h, h'⟩ ⟨α', k, k'⟩ => (h.unique k fun x y hx hy => (h' x y hx hy).symm.trans (k' x y hx hy)).1)
  have h3 : ∀ {m x y : M}, m ∈ (omega : M) → x ∈ e X → y ∈ e X → (app (app (e ψ) m) x ⊆ app (app (e ψ) m) y ↔ app (app φ m) x ⊆ app (app φ m) y) := fun hm hx hy => by
    obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
    obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
    obtain ⟨α, -, h4⟩ := h2 m hm'
    rw [← e.map_app, ← e.map_app, ← e.map_app, e.subset_iff, ← h4 x y hx' hy', h1 hm' hx' hy']
  have h0 := empty_mem_omega (V := M)
  refine ⟨ψ, (e.isGTNorms_iff hR ha hb hX).1 (hφ.congr (e.forall_omega.2 fun m hm => ?_) (fun m x hm hx => ?_) (fun m x y => h3) ?_)⟩
  · obtain ⟨α, h4, -⟩ := h2 m hm
    rw [← e.map_app, e.isFn_iff]; exact h4.2.1.isFn
  · obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
    obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
    obtain ⟨α, h4, -⟩ := h2 m hm'
    rw [← e.map_app, ← e.map_app, e.isOrd_iff]; exact h4.isOrd_app hx'
  · obtain ⟨α, h4, -⟩ := h2 ∅ empty_mem_omega
    have h5 : IsNm (e X) (app (e ψ) ∅) (e α) := by
      rw [← e.map_empty, ← e.map_app]
      refine ⟨e.isOrd_iff.2 h4.1, e.isFunc_iff.2 h4.2.1, fun β hβ => ?_⟩
      obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
      obtain ⟨x, hx, rfl⟩ := h4.2.2 β hβ'
      exact ⟨e x, e.mem_iff.2 hx, (e.map_app _ _).symm⟩
    have h6 : IsNm (e X) (app φ ∅) (e κ) := ⟨e.isOrd_iff.2 hκ, (hφ.semi.isFn _ h0).isFunc fun x hx => (hφ.onto _).2 ⟨x, hx, rfl⟩, fun β hβ => (hφ.onto β).1 hβ⟩
    rw [(h5.unique h6 fun x y => h3 h0).1]
    exact fun _ _ => rfl

/-- **Subsets of the length of a norm belong to every model with the same reals that contains the norm**, by the coding lemma: AD holds in `M`, and the function `π` of `W` maps the set `X` of reals
onto `κ`. -/
theorem exists_eq_of_subset_of_AD (hAD : AD M) {X π κ : W} (hX : X ⊆ Rl W) (hπ : IsNm X π κ) {S : M} (hS : S ⊆ e κ) : ∃ S', S' ⊆ κ ∧ S = e S' := by
  obtain ⟨hκ, hπ, hs⟩ := hπ
  obtain ⟨d, hd, h⟩ := hAD.exists_cds (hR ▸ e.subset_iff.2 hX) (e.isOrd_iff.2 hκ) (e.isFunc_iff.2 hπ) (fun β hβ => by
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    obtain ⟨x, hx, rfl⟩ := hs β hβ'
    exact ⟨e x, e.mem_iff.2 hx, (e.map_app π x).symm⟩) hS
  rw [← hR] at hd
  obtain ⟨d, hd', rfl⟩ := e.mem_map.1 hd
  exact ⟨cds κ π d, cds_subset _ _ _, by rw [← h, e.map_cds hR (hπ.dom_eq ▸ hX) hd']⟩

/-- The same for the subsets of a set `Y` that injects into `κ`, such as the set of the finite sequences of elements of `κ`. -/
theorem exists_eq_of_subset_of_AD' (hAD : AD M) {X π κ Y : W} (hX : X ⊆ Rl W) (hπ : IsNm X π κ) (hY : Y ≼ᶜ κ) {S : M} (hS : S ⊆ e Y) : ∃ S', S' ⊆ Y ∧ S = e S' := by
  obtain ⟨j, hj⟩ := hY
  have hj' := e.isInj_iff.2 hj
  have h1 : ∀ η, η ∈ repl S (app (e j)) ↔ ∃ s, s ∈ S ∧ η = app (e j) s := fun η => mem_repl
  obtain ⟨R, -, hS'⟩ := e.exists_eq_of_subset_of_AD hR hAD hX hπ (S := repl S (app (e j))) fun η hη => by
    obtain ⟨s, hs, rfl⟩ := (h1 η).1 hη
    exact hj'.1.app_mem (hS s hs)
  refine ⟨sep Y fun y => app j y ∈ R, fun y hy => ((mem_sep).1 hy).1, (e.eq_of fun s => ?_).symm⟩
  constructor
  · intro hs
    obtain ⟨y, hy, rfl⟩ := e.mem_map.1 (hS s hs)
    refine ⟨y, (mem_sep).2 ⟨hy, ?_⟩, rfl⟩
    rw [← e.mem_iff, ← hS', e.map_app]; exact (h1 _).2 ⟨_, hs, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy, h2⟩ := (mem_sep).1 hy
    rw [← e.mem_iff, ← hS', e.map_app] at h2
    obtain ⟨s, hs, h3⟩ := (h1 _).1 h2
    rwa [hj'.2 _ _ (e.mem_iff.2 hy) (hS s hs) h3]

/-- **(G6) is absolute** if AD holds in the larger model and `κ` is the length of a norm on a set of reals in the smaller one. -/
theorem isReg_iff_of_AD (hAD : AD M) {X π κ : W} (hX : X ⊆ Rl W) (hπ : IsNm X π κ) (hω : omega ⊆ κ) : IsReg (e κ) ↔ IsReg κ := by
  unfold IsReg
  rw [e.isLim_iff, e.forall_mem]
  refine and_congr_right fun _ => forall_congr' fun μ => imp_congr_right fun hμ => ?_
  constructor
  · intro h f hf
    obtain ⟨β, hβ, h1⟩ := h (e f) (e.isFunc_iff.2 hf)
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    exact ⟨β, hβ', fun ξ hξ => by have h2 := h1 (e ξ) (e.mem_iff.2 hξ); rwa [← e.map_app, e.mem_iff] at h2⟩
  · intro h f hf
    have h1 : prod μ κ ≼ᶜ κ := (leC_of_subset fun z hz => by
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
      exact opair_mem_prod.2 ⟨hπ.1.1 μ hμ a ha, hb⟩ : prod μ κ ≼ᶜ prod κ κ).trans (square_leC_ord hπ.1 hω)
    obtain ⟨f, -, rfl⟩ := e.exists_eq_of_subset_of_AD' hR hAD hX hπ h1 (S := f) (by rw [e.map_prod]; exact hf.1)
    obtain ⟨β, hβ, h2⟩ := h f (e.isFunc_iff.1 hf)
    refine ⟨e β, e.mem_iff.2 hβ, fun ξ hξ => ?_⟩
    obtain ⟨ξ, hξ', rfl⟩ := e.mem_map.1 hξ
    rw [← e.map_app, e.mem_iff]; exact h2 ξ hξ'

omit hR in
theorem isTreeOn_iff {T Y : W} : IsTreeOn (e T) (e Y) ↔ IsTreeOn T Y := by
  refine ⟨fun h => ⟨fun z hz => ?_, fun s t m h1 hm => ?_⟩, e.isTreeOn⟩
  · obtain ⟨m, hm, s, t, hs, ht, hz'⟩ := h.1 _ (e.mem_iff.2 hz)
    obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
    obtain ⟨s, t, rfl, rfl, rfl⟩ := e.opair_eq hz'
    exact ⟨m, hm', s, t, by rwa [← e.map_omega, e.isFunc_iff] at hs, e.isFunc_iff.1 ht, rfl⟩
  · rw [← e.mem_iff, e.map_opair, e.map_rst, e.map_rst]
    exact h.2 _ _ _ (by rw [← e.map_opair, e.mem_iff]; exact h1) (e.mem_omega_iff.2 hm)

/-- A good tree in the larger model is a good tree in every smaller model with the same reals that contains it. -/
theorem isGT_of_map {n : Fin 5 → ℕ} {κ T Ξ : W} (h : IsGT n (e κ) (e T) (e Ξ)) : IsGT n κ T Ξ := by
  have hκ := e.isOrd_iff.1 h.ord
  have hT := e.isTreeOn_iff.1 h.tree
  have hX : proj T κ ⊆ Rl W := fun x hx => ((mem_sep).1 hx).1
  have hp := e.map_proj hR hT hκ
  have hω : ∀ i, (num (n i) : W) ∈ (omega : W) := fun i => num_mem_omega _
  have h1 := h.norms
  have h2 := h.codes
  have h3 := h.list
  rw [← hp, ← e.map_num, ← e.map_num] at h1
  rw [← hp, ← e.map_num, ← e.map_num, ← e.map_num] at h2
  rw [← hp, ← e.map_num] at h3
  refine ⟨hκ, by rw [← e.subset_iff, e.map_omega]; exact h.inf, hT, (e.exists_isGTNorms_iff hR (hω 0) (hω 1) hκ hX).1 h1, (e.isGTCodes_iff hR (hω 0) (hω 2) (hω 3) hX).1 h2,
    (e.isGTList_iff hR (hω 4)).1 h3, ?_, ?_, by rw [← e.mem_iff, e.map_omega]; exact h.unc⟩
  · rintro E ⟨T', hT', rfl⟩
    obtain ⟨i, w, hi, hw, h4⟩ := h.univ _ ⟨e T', e.isTreeOn hT', rfl⟩
    obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
    rw [← hR] at hw
    obtain ⟨w, hw', rfl⟩ := e.mem_map.1 hw
    refine ⟨i, w, hi', hw', fun y hy => ?_⟩
    have h5 := h4 (e y) (e.mem_Rl_iff.2 hy)
    rwa [← e.map_proj hR hT' hκ, ← hp, ← e.map_jn hw' hy, ← e.map_mk hi' (jn_mem hw' hy), e.mem_iff, e.mem_iff] at h5
  · refine ⟨e.isLim_iff.1 h.reg.1, fun α hα f hf => ?_⟩
    obtain ⟨β, hβ, h1⟩ := h.reg.2 (e α) (e.mem_iff.2 hα) (e f) (e.isFunc_iff.2 hf)
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    exact ⟨β, hβ', fun ξ hξ => by have h2 := h1 (e ξ) (e.mem_iff.2 hξ); rwa [← e.map_app, e.mem_iff] at h2⟩

/-- **A good tree is a good tree in every larger model of ZF and AD with the same reals.** -/
theorem isGT_iff_of_AD (hAD : AD M) {n : Fin 5 → ℕ} {κ T Ξ : W} : IsGT n (e κ) (e T) (e Ξ) ↔ IsGT n κ T Ξ := by
  refine ⟨e.isGT_of_map hR, fun h => ?_⟩
  have hX : proj T κ ⊆ Rl W := fun x hx => ((mem_sep).1 hx).1
  have hp := e.map_proj hR h.tree h.ord
  have hω : ∀ i, (num (n i) : W) ∈ (omega : W) := fun i => num_mem_omega _
  obtain ⟨φ, hφ⟩ := h.norms
  have hN := hφ.isNm h.ord
  refine ⟨e.isOrd_iff.2 h.ord, by rw [← e.map_omega, e.subset_iff]; exact h.inf, e.isTreeOn h.tree, ?_, ?_, ?_, ?_, (e.isReg_iff_of_AD hR hAD hX hN h.inf).2 h.reg,
    by rw [← e.map_omega, e.mem_iff]; exact h.unc⟩
  · rw [← hp, ← e.map_num, ← e.map_num]; exact (e.exists_isGTNorms_iff hR (hω 0) (hω 1) h.ord hX).2 h.norms
  · rw [← hp, ← e.map_num, ← e.map_num, ← e.map_num]; exact (e.isGTCodes_iff hR (hω 0) (hω 2) (hω 3) hX).2 h.codes
  · rw [← hp, ← e.map_num]; exact (e.isGTList_iff hR (hω 4)).2 h.list
  · rintro E ⟨T', hT', rfl⟩
    have h0 : FinSeq (omega : W) ⊆ FinSeq κ := fun s hs => by
      obtain ⟨m, hm, hs⟩ := mem_FinSeq.1 hs
      exact mem_FinSeq.2 ⟨m, hm, hs.isFn.isFunc fun i hi => h.inf _ (hs.app_mem hi)⟩
    have h1 : prod (FinSeq omega) (FinSeq κ) ≼ᶜ κ :=
      (prod_leC ((leC_of_subset h0).trans (FinSeq_leC_ord h.ord h.inf)) (FinSeq_leC_ord h.ord h.inf)).trans (square_leC_ord h.ord h.inf)
    obtain ⟨T', -, rfl⟩ := e.exists_eq_of_subset_of_AD' hR hAD hX hN h1 (S := T') fun z hz => by
      obtain ⟨m, hm, s, t, hs, ht, rfl⟩ := hT'.1 z hz
      rw [e.map_prod, e.map_FinSeq, e.map_FinSeq, e.map_omega]
      exact opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨m, hm, hs⟩, mem_FinSeq.2 ⟨m, hm, ht⟩⟩
    have hT := e.isTreeOn_iff.1 hT'
    obtain ⟨i, w, hi, hw, h4⟩ := h.univ _ ⟨T', hT, rfl⟩
    refine ⟨e i, e w, e.mem_omega_iff.2 hi, e.mem_Rl_iff.2 hw, (e.forall_Rl hR).2 fun y hy => ?_⟩
    rw [← e.map_proj hR hT h.ord, ← hp, ← e.map_jn hw hy, ← e.map_mk hi (jn_mem hw hy), e.mem_iff, e.mem_iff]
    exact h4 y hy

end EndEmb

end SetModel
