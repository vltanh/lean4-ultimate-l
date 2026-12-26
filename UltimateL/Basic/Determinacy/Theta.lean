module

public import UltimateL.Basic.Determinacy.CodingLemma
public import UltimateL.Basic.Determinacy.WadgeDeterminacy
public import UltimateL.Basic.SetTheory.Hessenberg

/-!
# The ordinal `Θ` under the axiom of determinacy

`Θ` is the set of the ordinals that are empty or an image of the reals (`IsTheta`).

* `AD.isImR_power_prod`, `AD.hartogs_mem_theta`: under AD, the power set of `κ × κ` is an image of the reals for an infinite ordinal `κ < Θ`, and the cardinal successor of `κ` is below `Θ`.
* `not_isImR_power_Rl`: the power set of the reals is not an image of the reals.
* `IsNm X g α`: the function `g` maps `X` onto the ordinal `α`. Every prewellorder of `X` is given by exactly one such function (`exists_norm`, `IsNm.unique`).
* `IsWadgeWo.range_wr`: if the Wadge order is a prewellorder, then `Θ` is the set of the Wadge ranks of the sets of reals.
* `IsTheta.cof`: the cofinality of `Θ` is uncountable if dependent choice holds for sets of reals (Solovay).
* `IsTheta.bounded`, `IsTheta.isReg`: `Θ` is regular if one function gives, for every nonempty ordinal below `Θ`, a map of the reals onto it. Such a function exists if every set is ordinal
  definable from a fixed set and a real (`exists_family_of_isOD`).

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Sections 2 and 3.
* R. M. Solovay, *The independence of DC from AD*, Cabal Seminar 76-77 (1978), 171-183.
* P. B. Larson, *Extensions of the axiom of determinacy*, 2023.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Power sets and cardinal successors -/

/-- If `S` injects into `T` and the power set of `T` is an image of the reals, then the power set of `S` is one. -/
theorem IsImR.power_of_leC {S T : V} (hT : IsImR (power T)) (h : S ≼ᶜ T) : IsImR (power S) := by
  obtain ⟨j, hj, hinj⟩ := h
  have hm : ∀ A p, p ∈ sep S (fun p => app j p ∈ A) ↔ p ∈ S ∧ app j p ∈ A := fun A p => mem_sep
  refine hT.image (F := fun A => sep S fun p => app j p ∈ A) (fun A _ => mem_power.2 fun p hp => ((hm A p).1 hp).1) fun B hB => ?_
  have hB := mem_power.1 hB
  refine ⟨repl B (app j), mem_power.2 fun z hz => ?_, SetModel.ext fun p => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hz
    exact hj.app_mem (hB p hp)
  · rw [hm, mem_repl]
    constructor
    · rintro ⟨hp, q, hq, h1⟩
      rwa [hinj p q hp (hB q hq) h1]
    · exact fun hp => ⟨hB p hp, p, hp, rfl⟩

/-- Under AD, the power set of `κ × κ` is an image of the reals if the infinite ordinal `κ` is one. -/
theorem AD.isImR_power_prod (h : AD V) {κ : V} (hκ : IsOrd κ) (hω : omega ⊆ κ) (hI : IsImR κ) : IsImR (power (prod κ κ)) :=
  (h.isImR_power hκ hI).power_of_leC (square_leC_ord hκ hω)

/-- The order of the values of an injection `i` of the ordinal `α` is a well-order with the order type `α`. -/
theorem IsInj.isWellOn {i α κ : V} (hα : IsOrd α) (hi : IsInj i α κ) :
    IsWellOn (sep (prod κ κ) fun p => ∃ ξ η, ξ ∈ η ∧ η ∈ α ∧ p = opair (app i ξ) (app i η)) (repl α (app i)) ∧
      ran (wrk (sep (prod κ κ) fun p => ∃ ξ η, ξ ∈ η ∧ η ∈ α ∧ p = opair (app i ξ) (app i η)) (repl α (app i))) = α := by
  have hR : ∀ ξ η, ξ ∈ α → η ∈ α → (opair (app i ξ) (app i η) ∈ sep (prod κ κ) (fun p => ∃ ξ η, ξ ∈ η ∧ η ∈ α ∧ p = opair (app i ξ) (app i η)) ↔ ξ ∈ η) := fun ξ η hξ hη => by
    rw [mem_sep, opair_mem_prod, and_iff_right ⟨hi.1.app_mem hξ, hi.1.app_mem hη⟩]
    constructor
    · rintro ⟨ξ', η', h1, h2, h3⟩
      obtain ⟨h4, h5⟩ := opair_inj.1 h3
      rwa [hi.2 _ _ hξ (hα.trans h1 h2) h4, hi.2 _ _ hη h2 h5]
    · exact fun h1 => ⟨ξ, η, h1, hη, rfl⟩
  generalize sep (prod κ κ) (fun p => ∃ ξ η, ξ ∈ η ∧ η ∈ α ∧ p = opair (app i ξ) (app i η)) = R at hR
  have hS : ∀ z, z ∈ repl α (app i) ↔ ∃ ξ, ξ ∈ α ∧ z = app i ξ := fun z => mem_repl
  have hw : IsWellOn R (repl α (app i)) := by
    refine ⟨fun x hx y hy z hz hxy hyz => ?_, fun x hx y hy => ?_, fun B hB ⟨b, hb⟩ => ?_⟩
    · obtain ⟨ξ, hξ, rfl⟩ := (hS x).1 hx
      obtain ⟨η, hη, rfl⟩ := (hS y).1 hy
      obtain ⟨ζ, hζ, rfl⟩ := (hS z).1 hz
      exact (hR _ _ hξ hζ).2 ((hα.mem hζ).trans ((hR _ _ hξ hη).1 hxy) ((hR _ _ hη hζ).1 hyz))
    · obtain ⟨ξ, hξ, rfl⟩ := (hS x).1 hx
      obtain ⟨η, hη, rfl⟩ := (hS y).1 hy
      rw [hR _ _ hξ hη, hR _ _ hη hξ]
      exact ((hα.mem hξ).trichotomy (hα.mem hη)).imp_right (Or.imp_left fun h => by rw [h])
    · obtain ⟨β, hβ, rfl⟩ := (hS b).1 (hB b hb)
      obtain ⟨γ, -, ⟨h1, h2⟩, h3⟩ := (hα.mem hβ).exists_least (P := fun ξ => ξ ∈ α ∧ app i ξ ∈ B) ⟨hβ, hb⟩
      refine ⟨_, h2, fun y hy h4 => ?_⟩
      obtain ⟨ξ, hξ, rfl⟩ := (hS y).1 (hB y hy)
      exact h3 ξ ((hR _ _ hξ h1).1 h4) ⟨hξ, hy⟩
  refine ⟨hw, ?_⟩
  have h1 : ∀ ξ, IsOrd ξ → ξ ∈ α → app (wrk R (repl α (app i))) (app i ξ) = ξ := fun ξ hξ =>
    IsOrd.induction (P := fun ξ => ξ ∈ α → app (wrk R (repl α (app i))) (app i ξ) = ξ) (fun ξ _ ih hξ => SetModel.ext fun z => by
      rw [hw.isRkOn_wrk.mem_iff ((hS _).2 ⟨ξ, hξ, rfl⟩)]
      constructor
      · rintro ⟨y, hy, h2, rfl⟩
        obtain ⟨η, hη, rfl⟩ := (hS y).1 hy
        have h3 := (hR _ _ hη hξ).1 h2
        rwa [ih η h3 hη]
      · intro hz
        have hzα := hα.trans hz hξ
        exact ⟨_, (hS _).2 ⟨z, hzα, rfl⟩, (hR _ _ hzα hξ).2 hz, (ih z hz hzα).symm⟩) hξ
  refine SetModel.ext fun z => ?_
  rw [mem_ran]
  constructor
  · rintro ⟨x, hx⟩
    have hxS := (opair_mem_prod.1 (hw.isFunc_wrk.1 _ hx)).1
    obtain ⟨ξ, hξ, rfl⟩ := (hS x).1 hxS
    rwa [(hw.isFunc_wrk.opair_mem_iff hxS).1 hx, h1 ξ (hα.mem hξ) hξ]
  · intro hz
    have h2 := hw.isFunc_wrk.opair_app_mem ((hS _).2 ⟨z, hz, rfl⟩)
    rw [h1 z (hα.mem hz) hz] at h2
    exact ⟨_, h2⟩

/-- Under AD, the set `μ` of the ordinals that inject into the infinite ordinal `κ` is an image of the reals if `κ` is one. -/
theorem AD.isImR_hartogs (h : AD V) {κ μ : V} (hκ : IsOrd κ) (hω : omega ⊆ κ) (hI : IsImR κ) (hμ : ∀ α, α ∈ μ ↔ IsOrd α ∧ α ≼ᶜ κ) : IsImR μ := by
  refine ((h.isImR_power_prod hκ hω hI).prod (h.isImR_power hκ hI)).of_cover ⟨κ, (hμ κ).2 ⟨hκ, .refl κ⟩⟩ (F := fun p => ran (wrk (pfst p) (psnd p))) fun α hα => ?_
  obtain ⟨hα, i, hi⟩ := (hμ α).1 hα
  refine ⟨opair (sep (prod κ κ) fun p => ∃ ξ η, ξ ∈ η ∧ η ∈ α ∧ p = opair (app i ξ) (app i η)) (repl α (app i)),
    opair_mem_prod.2 ⟨mem_power.2 fun p hp => ((mem_sep).1 hp).1, mem_power.2 fun z hz => ?_⟩, by rw [pfst_opair, psnd_opair]; exact (hi.isWellOn hα).2⟩
  obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hz
  exact hi.1.app_mem hξ

/-- **`Θ` is a limit of cardinals** under AD: the set `μ` of the ordinals that inject into the infinite ordinal `κ < Θ` is below `Θ`. -/
theorem AD.hartogs_mem_theta (h : AD V) {θ κ μ : V} (hθ : IsTheta θ) (hκ : κ ∈ θ) (hω : omega ⊆ κ) (hμo : IsOrd μ) (hμ : ∀ α, α ∈ μ ↔ IsOrd α ∧ α ≼ᶜ κ) : μ ∈ θ :=
  hθ.mem_of_isImR hμo (h.isImR_hartogs (hθ.1.mem hκ) hω (hθ.isImR hκ fun h0 => notMem_empty _ (h0 ▸ hω _ empty_mem_omega)) hμ)

/-- **The power set of the reals is not an image of the reals**, by the diagonal argument. -/
theorem not_isImR_power_Rl : ¬ IsImR (power (Rl V)) := by
  rintro ⟨g, -, hg⟩
  obtain ⟨x, hx, h1⟩ := hg (sep (Rl V) fun x => x ∉ app g x) (mem_power.2 fun x hx => ((mem_sep).1 hx).1)
  have h2 : x ∈ app g x ↔ x ∈ Rl V ∧ x ∉ app g x := by
    conv_lhs => rw [h1]
    exact mem_sep
  tauto

/-! ### Norms -/

/-- The function `g` maps the set `X` onto the ordinal `α`. -/
def IsNm (X g α : V) : Prop := IsOrd α ∧ IsFunc g X α ∧ ∀ β, β ∈ α → ∃ x, x ∈ X ∧ app g x = β

@[defn] protected theorem DP.isNm {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => IsNm (f c) (g c) (h c) := by
  unfold SetModel.IsNm; prove_def

/-- The set of the reals that code a pair `x`, `y` with `g(x) ⊆ g(y)`. -/
noncomputable def nmR (g : V) : V := sep (Rl V) fun w => app g (evn w) ⊆ app g (odd w)

@[defn] protected theorem DT.nmR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => nmR (f c) := by unfold SetModel.nmR; prove_def

section Uniform

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isNm (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => IsNm (f A c) (g A c) (h A c) := by unfold SetModel.IsNm; prove_up

@[defnu] protected theorem UT.nmR (hf : UT f) : UT fun A c => nmR (f A c) := by unfold SetModel.nmR; prove_up

end Uniform

section Norm

variable {X g g' α α' x y θ : V}

theorem jn_mem_nmR (hx : x ∈ Rl V) (hy : y ∈ Rl V) : jn x y ∈ nmR g ↔ app g x ⊆ app g y := by
  rw [nmR, mem_sep, and_iff_right (jn_mem hx hy), evn_jn hx hy, odd_jn hx hy]

theorem nmR_subset (g : V) : nmR g ⊆ Rl V := fun _ hw => ((mem_sep).1 hw).1

theorem isImR_iff_exists_isNm (hα : IsOrd α) : IsImR α ↔ ∃ g, IsNm (Rl V) g α :=
  ⟨fun ⟨g, hg, h⟩ => ⟨g, hα, hg, h⟩, fun ⟨g, _, hg, h⟩ => ⟨g, hg, h⟩⟩

theorem IsNm.isImR (h : IsNm (Rl V) g α) : IsImR α := ⟨g, h.2.1, h.2.2⟩

theorem IsNm.mem_theta (h : IsNm (Rl V) g α) (hθ : IsTheta θ) : α ∈ θ := hθ.mem_of_isImR h.1 h.isImR

theorem IsNm.isOrd_app (h : IsNm X g α) (hx : x ∈ X) : IsOrd (app g x) := h.1.mem (h.2.1.app_mem hx)

theorem IsNm.mem_iff (h : IsNm X g α) (hx : x ∈ X) (hy : y ∈ X) : app g x ∈ app g y ↔ ¬ app g y ⊆ app g x := by
  rw [← (h.isOrd_app hx).not_mem_iff (h.isOrd_app hy), not_not]

/-- **A norm is determined by its prewellorder.** -/
theorem IsNm.unique (h : IsNm X g α) (h' : IsNm X g' α') (he : ∀ x y, x ∈ X → y ∈ X → (app g x ⊆ app g y ↔ app g' x ⊆ app g' y)) : g = g' ∧ α = α' := by
  have key : ∀ x, x ∈ X → app g x = app g' x := fun x hx =>
    IsOrd.induction (P := fun β => ∀ x, x ∈ X → app g x = β → app g x = app g' x) (fun β _ ih x hx hxβ => by
      have h1 : ∀ y, y ∈ X → app g y ∈ app g x → app g y = app g' y := fun y hy hyx => ih _ (hxβ ▸ hyx) y hy rfl
      have h2 : ∀ y, y ∈ X → (app g y ∈ app g x ↔ app g' y ∈ app g' x) := fun y hy => by rw [h.mem_iff hy hx, h'.mem_iff hy hx, he x y hx hy]
      refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := h.2.2 z (h.1.trans hz (h.2.1.app_mem hx))
        rw [h1 y hy hz]; exact (h2 y hy).1 hz
      · obtain ⟨y, hy, rfl⟩ := h'.2.2 z (h'.1.trans hz (h'.2.1.app_mem hx))
        have h3 := (h2 y hy).2 hz
        rwa [← h1 y hy h3]) (h.isOrd_app hx) (by prove_def) x hx rfl
  refine ⟨h.2.1.ext h'.2.1 key, SetModel.ext fun β => ⟨fun hβ => ?_, fun hβ => ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := h.2.2 β hβ
    rw [key x hx]; exact h'.2.1.app_mem hx
  · obtain ⟨x, hx, rfl⟩ := h'.2.2 β hβ
    rw [← key x hx]; exact h.2.1.app_mem hx

/-- A norm on the reals is determined by the set of reals that codes its prewellorder. -/
theorem IsNm.unique_of_nmR (h : IsNm (Rl V) g α) (h' : IsNm (Rl V) g' α') (he : nmR g = nmR g') : g = g' ∧ α = α' :=
  h.unique h' fun x y hx hy => by rw [← jn_mem_nmR hx hy, he, jn_mem_nmR hx hy]

/-- **Every prewellorder of a set is given by a norm.** The definable relation `R` is total and transitive on `X`, and every nonempty subset of `X` has a least element. -/
theorem exists_norm {R : V → V → Prop} (ht : ∀ x y, x ∈ X → y ∈ X → R x y ∨ R y x) (htr : ∀ x y z, x ∈ X → y ∈ X → z ∈ X → R x y → R y z → R x z)
    (hwf : ∀ B, B ⊆ X → (∃ x, x ∈ B) → ∃ x, x ∈ B ∧ ∀ y, y ∈ B → R x y) (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ g α, IsNm X g α ∧ ∀ x y, x ∈ X → y ∈ X → (R x y ↔ app g x ⊆ app g y) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) := fun hf hg => DP.comp₂ hR hf hg
  obtain ⟨c, hc⟩ := exists_collapse (S := X) (R := fun y x => ¬ R x y) (by prove_def) fun B hB h0 => by
    obtain ⟨x, hx, h1⟩ := hwf B hB h0
    exact ⟨x, hx, fun y hy => not_not.2 (h1 y hy)⟩
  have hsub : ∀ x y, x ∈ X → y ∈ X → (R x y ↔ app c x ⊆ app c y) := fun x y hx hy => by
    constructor
    · intro h1 z hz
      obtain ⟨w, hw, h2, rfl⟩ := (hc x hx z).1 hz
      exact (hc y hy _).2 ⟨w, hw, fun h3 => h2 (htr _ _ _ hx hy hw h1 h3), rfl⟩
    · intro h1
      by_contra h2
      exact mem_irrefl _ (h1 _ ((hc x hx _).2 ⟨y, hy, h2, rfl⟩))
  have htrans : ∀ x, x ∈ X → IsTrans (app c x) := fun x hx y hy => by
    obtain ⟨w, hw, h2, rfl⟩ := (hc x hx y).1 hy
    exact (hsub w x hw hx).1 ((ht x w hx hw).resolve_left h2)
  have hm : ∀ z, z ∈ repl X (app c) ↔ ∃ x, x ∈ X ∧ z = app c x := fun z => mem_repl
  have hα : IsOrd (repl X (app c)) := by
    refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (hm y).1 hy
      obtain ⟨w, hw, -, rfl⟩ := (hc x hx z).1 hz
      exact (hm _).2 ⟨w, hw, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := (hm y).1 hy
      exact htrans x hx
  refine ⟨lam X (app c), repl X (app c), ⟨hα, (isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact (hm _).2 ⟨x, hx, rfl⟩, fun β hβ => ?_⟩, fun x y hx hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (hm β).1 hβ
    exact ⟨x, hx, app_lam hx⟩
  · rw [app_lam hx, app_lam hy]; exact hsub x y hx hy

end Norm

/-! ### `Θ` and the Wadge ranks -/

section Wadge

variable {A α θ : V}

/-- The sets below a set of reals in the Wadge order form an image of the reals. -/
theorem isImR_wLe (hA : A ⊆ Rl V) : IsImR (sep (power (Rl V)) fun B => WLe B A) :=
  isImR_Rl.of_cover ⟨A, (mem_sep).2 ⟨mem_power.2 hA, .refl hA⟩⟩ (F := fun c => rd A c) fun B hB => by
    obtain ⟨c, hc, -, h⟩ := ((mem_sep).1 hB).2.exists_rd
    exact ⟨c, hc, h.symm⟩

namespace IsWadgeWo

variable (h : IsWadgeWo V)

include h

/-- The sets of reals of Wadge rank at most the rank of `A` form an image of the reals. -/
theorem isImR_wadge_below (hA : A ⊆ Rl V) : IsImR (sep (power (Rl V)) fun B => wr B ⊆ wr A) := by
  rw [show sep (power (Rl V)) (fun B => wr B ⊆ wr A) = sep (power (Rl V)) fun B => WLe B A from SetModel.ext fun B => by
    rw [mem_sep, mem_sep]; exact and_congr_right fun hB => h.wr_subset_iff (mem_power.1 hB) hA]
  exact isImR_wLe hA

/-- A Wadge rank is below `Θ`. -/
theorem wr_mem_theta (hθ : IsTheta θ) (hA : A ⊆ Rl V) : wr A ∈ θ := by
  refine hθ.1.trans (mem_succ.2 (.inr rfl)) (hθ.mem_of_isImR (isOrd_wr A).succ ((h.isImR_wadge_below hA).of_cover ⟨_, mem_succ.2 (.inr rfl)⟩ (F := fun B => wr B) fun β hβ => ?_))
  have h1 : β ⊆ wr A := ((isOrd_wr A).succ.mem hβ).mem_succ_iff (isOrd_wr A) |>.1 hβ
  rcases mem_succ.1 hβ with h2 | rfl
  · obtain ⟨B, hB, rfl⟩ := h.exists_wr_eq hA h2
    exact ⟨B, (mem_sep).2 ⟨mem_power.2 hB, h1⟩, rfl⟩
  · exact ⟨A, (mem_sep).2 ⟨mem_power.2 hA, h1⟩, rfl⟩

/-- An ordinal below an image of the reals is a Wadge rank. The set with the index `β` is the jump of the join of the sets with a smaller index. -/
theorem exists_wr_of_isImR (hα : IsOrd α) (hI : IsImR α) {β : V} (hβ : β ∈ α) : ∃ A, A ⊆ Rl V ∧ β = wr A := by
  obtain ⟨g, hg, hs⟩ := hI
  let A : V → V := recV fun β r => jmp (sep (Rl V) fun w => app g (odd w) ∈ β ∧ evn w ∈ app r (app g (odd w)))
  have hAd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => A (f c) := fun hf => by prove_def
  have hA : ∀ β, A β = jmp (sep (Rl V) fun w => app g (odd w) ∈ β ∧ evn w ∈ A (app g (odd w))) := fun β => by
    change recV _ β = _
    rw [recV_eq]
    congr 1
    refine SetModel.ext fun w => ?_
    rw [mem_sep, mem_sep]
    refine and_congr_right fun _ => and_congr_right fun hw => ?_
    rw [app_lam hw]
  have hsub : ∀ β, A β ⊆ Rl V := fun β => by rw [hA]; exact jmp_subset _
  have hlt : ∀ γ β, γ ∈ β → β ∈ α → wr (A γ) ∈ wr (A β) := fun γ β hγ hβ => by
    obtain ⟨y, hy, rfl⟩ := hs γ (hα.trans hγ hβ)
    have h1 : WLe (A (app g y)) (sep (Rl V) fun w => app g (odd w) ∈ β ∧ evn w ∈ A (app g (odd w))) :=
      wLe_iff.2 ⟨hsub _, _, isCts_jn_left hy, .inl fun x hx => by
        rw [app_lam hx, mem_sep, evn_jn hx hy, odd_jn hx hy]
        exact ⟨fun h1 => ⟨jn_mem hx hy, hγ, h1⟩, fun h1 => h1.2.2⟩⟩
    rw [h.wr_mem_iff (hsub _) (hsub _), hA β]
    exact fun h2 => not_wLe_jmp _ (h2.trans h1)
  have hle : β ⊆ wr (A β) := IsOrd.induction (P := fun β => β ∈ α → β ⊆ wr (A β)) (fun β hβo ih hβ γ hγ =>
    (hβo.mem hγ).mem_of_subset_of_mem (isOrd_wr _) (ih γ hγ (hα.trans hγ hβ)) (hlt γ β hγ hβ)) (hα.mem hβ) (by prove_def) hβ
  rcases ((hα.mem hβ).subset_iff (isOrd_wr _)).1 hle with h1 | h1
  · exact h.exists_wr_eq (hsub β) h1
  · exact ⟨_, hsub β, h1⟩

/-- **`Θ` is the set of the Wadge ranks** if the Wadge order is a prewellorder. -/
theorem range_wr (hθ : IsTheta θ) : α ∈ θ ↔ ∃ A, A ⊆ Rl V ∧ α = wr A := by
  constructor
  · intro hα
    have h1 := hθ.isLim.2.2 α hα
    exact h.exists_wr_of_isImR (hθ.1.mem h1) (hθ.isImR h1 (succ_ne_empty α)) (mem_succ.2 (.inr rfl))
  · rintro ⟨A, hA, rfl⟩
    exact h.wr_mem_theta hθ hA

end IsWadgeWo

/-- **`Θ` is the set of the Wadge ranks** under AD and dependent choice for the reals. -/
theorem AD.range_wr (h : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) : α ∈ θ ↔ ∃ A, A ⊆ Rl V ∧ α = wr A := (h.isWadgeWo hdc).range_wr hθ

end Wadge

/-! ### The cofinality of `Θ` -/

/-- Countable choice for subsets of `S` follows from dependent choice for `ω × S`. -/
theorem DCon.exists_omega {S : V} (hD : DCon (prod omega S)) {P : V → V → Prop} (h : ∀ k, k ∈ (omega : V) → ∃ y, y ∈ S ∧ P k y)
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) : ∃ f, IsFunc f omega S ∧ ∀ k, k ∈ (omega : V) → P k (app f k) := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hP hf hg
  obtain ⟨y₀, hy₀, h0⟩ := h ∅ empty_mem_omega
  obtain ⟨f, hf, hf0, hf1⟩ := hD.exists_seq (R := fun p q => pfst q = succ (pfst p) ∧ P (pfst q) (psnd q)) (opair_mem_prod.2 ⟨empty_mem_omega, hy₀⟩) fun p hp => by
    obtain ⟨k, y, hk, -, rfl⟩ := mem_prod.1 hp
    obtain ⟨z, hz, h1⟩ := h _ (succ_mem_omega hk)
    exact ⟨opair (succ k) z, opair_mem_prod.2 ⟨succ_mem_omega hk, hz⟩, by rw [pfst_opair, pfst_opair], by rwa [pfst_opair, psnd_opair]⟩
  have h1 : ∀ k, k ∈ (omega : V) → pfst (app f k) = k ∧ P k (psnd (app f k)) := fun k hk =>
    omega_induction (P := fun k => pfst (app f k) = k ∧ P k (psnd (app f k))) (by prove_def) (by rw [hf0, pfst_opair, psnd_opair]; exact ⟨rfl, h0⟩) (fun k hk ih => by
      obtain ⟨h2, h3⟩ := hf1 k hk
      rw [ih.1] at h2
      exact ⟨h2, by rwa [h2] at h3⟩) hk
  refine ⟨lam omega fun k => psnd (app f k), (isFn_lam _).isFunc fun k hk => ?_, fun k hk => by rw [app_lam hk]; exact (h1 k hk).2⟩
  rw [app_lam hk]
  obtain ⟨a, b, -, hb, h2⟩ := mem_prod.1 (hf.app_mem hk)
  rwa [h2, psnd_opair]

/-- Dependent choice for sets of reals gives dependent choice for pairs of a number and a set of reals. -/
theorem DCon.prod_omega (hD : DCon (power (Rl V))) : DCon (prod omega (power (Rl V))) := by
  have h0 := empty_mem_omega (V := V)
  have h1 := succ_mem_omega h0
  have hl : ∀ A : V, lst (fun k => k ∈ (omega : V) ∧ SetModel.mk ∅ (cstR k) ∈ A) ∈ (omega : V) := fun A => by
    rcases lst_eq_iff.1 (rfl : lst (fun k => k ∈ (omega : V) ∧ SetModel.mk ∅ (cstR k) ∈ A) = _) with h | ⟨-, h⟩
    · exact h.2.1.1
    · rw [h]; exact h0
  refine hD.image (g := lam (power (Rl V)) fun A => opair (lst fun k => k ∈ (omega : V) ∧ SetModel.mk ∅ (cstR k) ∈ A) (sep (Rl V) fun x => SetModel.mk (succ ∅) x ∈ A))
    ((isFn_lam _).isFunc fun A hA => by
      rw [app_lam hA]
      exact opair_mem_prod.2 ⟨hl A, mem_power.2 fun x hx => ((mem_sep).1 hx).1⟩) fun p hp => ?_
  obtain ⟨k, B, hk, hB, rfl⟩ := mem_prod.1 hp
  have hB := mem_power.1 hB
  have hm : ∀ w, w ∈ sep (Rl V) (fun w => w = SetModel.mk ∅ (cstR k) ∨ ∃ x, x ∈ B ∧ w = SetModel.mk (succ ∅) x) ↔ w ∈ Rl V ∧ (w = SetModel.mk ∅ (cstR k) ∨ ∃ x, x ∈ B ∧ w = SetModel.mk (succ ∅) x) := fun w => mem_sep
  have hne : ∀ {x y}, x ∈ Rl V → y ∈ Rl V → SetModel.mk ∅ x ≠ SetModel.mk (succ ∅) y := fun hx hy h => succ_ne_empty (∅ : V) (by rw [← tg_mk h1 hy, ← h, tg_mk h0 hx])
  refine ⟨sep (Rl V) fun w => w = SetModel.mk ∅ (cstR k) ∨ ∃ x, x ∈ B ∧ w = SetModel.mk (succ ∅) x, mem_power.2 fun w hw => ((hm w).1 hw).1, ?_⟩
  rw [app_lam (mem_power.2 fun w hw => ((hm w).1 hw).1)]
  congr 1
  · obtain ⟨-, ⟨h2, h3⟩, -⟩ := lst_spec (P := fun j => j ∈ (omega : V) ∧ SetModel.mk ∅ (cstR j) ∈ sep (Rl V) fun w => w = SetModel.mk ∅ (cstR k) ∨ ∃ x, x ∈ B ∧ w = SetModel.mk (succ ∅) x)
      (isOrd_of_mem_omega hk) ⟨hk, (hm _).2 ⟨mk_mem h0 (cstR_mem hk), .inl rfl⟩⟩
    rcases ((hm _).1 h3).2 with h4 | ⟨x, hx, h4⟩
    · have h5 := congrArg odd h4
      rw [odd_mk h0 (cstR_mem h2), odd_mk h0 (cstR_mem hk)] at h5
      have h6 := congrArg (fun r => app r ∅) h5
      rwa [app_cstR h0, app_cstR h0] at h6
    · exact (hne (cstR_mem h2) (hB x hx) h4).elim
  · refine SetModel.ext fun x => ?_
    rw [mem_sep, hm]
    constructor
    · rintro ⟨hx, -, h2 | ⟨y, hy, h2⟩⟩
      · exact (hne (cstR_mem hk) hx h2.symm).elim
      · have h3 := congrArg odd h2
        rw [odd_mk h1 hx, odd_mk h1 (hB y hy)] at h3
        exact h3 ▸ hy
    · exact fun hx => ⟨hB x hx, mk_mem h1 (hB x hx), .inr ⟨x, hx, rfl⟩⟩

namespace IsTheta

variable {θ : V} (hθ : IsTheta θ)

include hθ

/-- If a function `G` gives, for each `i` in an image `I` of the reals, a map of the reals onto the successor of `h(i) < Θ`, then the values of `h` are bounded in `Θ`. -/
theorem bounded_of_maps {I h G : V} (hI : IsImR I) (hG : ∀ i, i ∈ I → IsNm (Rl V) (app G i) (succ (app h i))) : ∃ β, β ∈ θ ∧ ∀ i, i ∈ I → app h i ∈ β := by
  have hm : ∀ z, z ∈ bigU I (fun i => succ (app h i)) ↔ ∃ i, i ∈ I ∧ z ∈ succ (app h i) := fun z => mem_bigU
  have hs : ∀ i, i ∈ I → app h i ∈ bigU I fun i => succ (app h i) := fun i hi => (hm _).2 ⟨i, hi, mem_succ.2 (.inr rfl)⟩
  obtain ⟨i₀, hi₀⟩ := hI.nonempty
  refine ⟨_, hθ.mem_of_isImR (isOrd_sUnion fun α hα => ?_) ((hI.prod isImR_Rl).image (F := fun p => app (app G (pfst p)) (psnd p)) (fun p hp => ?_) fun z hz => ?_), hs⟩
  · obtain ⟨i, hi, rfl⟩ := (mem_repl).1 hα
    exact (hG i hi).1
  · obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 hp
    rw [pfst_opair, psnd_opair]
    exact (hm _).2 ⟨i, hi, (hG i hi).2.1.app_mem hx⟩
  · obtain ⟨i, hi, hz⟩ := (hm z).1 hz
    obtain ⟨x, hx, h1⟩ := (hG i hi).2.2 z hz
    exact ⟨opair i x, opair_mem_prod.2 ⟨hi, hx⟩, by rwa [pfst_opair, psnd_opair]⟩

/-- **The cofinality of `Θ` is uncountable** (Solovay) if dependent choice holds for sets of reals. -/
theorem cof (hD : DCon (power (Rl V))) {h : V} (hh : IsFunc h omega θ) : ∃ β, β ∈ θ ∧ ∀ k, k ∈ (omega : V) → app h k ∈ β := by
  -- a set of reals codes a map onto the successor of `h(k)`
  obtain ⟨A, -, hA⟩ := hD.prod_omega.exists_omega (P := fun k A => ∃ g, IsNm (Rl V) g (succ (app h k)) ∧ nmR g = A) fun k hk => by
    have h1 := hθ.isLim.2.2 _ (hh.app_mem hk)
    obtain ⟨g, hg⟩ := (isImR_iff_exists_isNm (hθ.1.mem h1)).1 (hθ.isImR h1 (succ_ne_empty _))
    exact ⟨nmR g, mem_power.2 (nmR_subset g), g, hg, rfl⟩
  obtain ⟨G, -, hG⟩ := exists_fn_of_unique (R := fun k g => IsNm (Rl V) g (succ (app h k)) ∧ nmR g = app A k) (omega : V) hA fun k _ g g' h1 h2 =>
    (h1.1.unique_of_nmR h2.1 (h1.2.trans h2.2.symm)).1
  exact hθ.bounded_of_maps isImR_omega fun k hk => (hG k hk).1

/-- **Boundedness.** If one function `F` gives a map of the reals onto `α` for every nonempty `α < Θ`, then every function from the reals to `Θ` is bounded in `Θ`. -/
theorem bounded {F : V} (hF : ∀ α, α ∈ θ → α ≠ ∅ → IsNm (Rl V) (app F α) α) {h : V} (hh : IsFunc h (Rl V) θ) : ∃ β, β ∈ θ ∧ ∀ x, x ∈ Rl V → app h x ∈ β :=
  hθ.bounded_of_maps isImR_Rl (G := lam (Rl V) fun x => app F (succ (app h x))) fun x hx => by
    rw [app_lam hx]; exact hF _ (hθ.isLim.2.2 _ (hh.app_mem hx)) (succ_ne_empty _)

/-- **`Θ` is regular** if one function gives a map of the reals onto `α` for every nonempty `α < Θ`. -/
theorem isReg {F : V} (hF : ∀ α, α ∈ θ → α ≠ ∅ → IsNm (Rl V) (app F α) α) : IsReg θ := by
  refine ⟨hθ.isLim, fun α hα h hh => ?_⟩
  by_cases h0 : α = ∅
  · exact ⟨_, hθ.omega_mem, fun ξ hξ => (notMem_empty ξ (h0 ▸ hξ)).elim⟩
  · exact hθ.bounded_of_maps (hθ.isImR hα h0) (G := lam α fun ξ => app F (succ (app h ξ))) fun ξ hξ => by
      rw [app_lam hξ]; exact hF _ (hθ.isLim.2.2 _ (hh.app_mem hξ)) (succ_ne_empty _)

/-- If for every nonempty `α < Θ` some set `G(α, x)`, `x` a real, maps the reals onto `α`, then one function gives such maps for all `α`. -/
theorem exists_family {G : V → V → V} (hG : ∀ α, α ∈ θ → α ≠ ∅ → ∃ x, x ∈ Rl V ∧ IsNm (Rl V) (G α x) α)
    (hGd : DT fun c : Fin 2 → V => G (c 0) (c 1) := by prove_def) : ∃ F, ∀ α, α ∈ θ → α ≠ ∅ → IsNm (Rl V) (app F α) α := by
  have hG' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => G (f c) (g c) := fun hf hg => hGd.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  have hm : ∀ α w β, β ∈ sep α (fun β => IsNm (Rl V) (G α (evn w)) α ∧ β = app (G α (evn w)) (odd w)) ↔ β ∈ α ∧ IsNm (Rl V) (G α (evn w)) α ∧ β = app (G α (evn w)) (odd w) :=
    fun α w β => mem_sep
  have h1 : ∀ α w, w ∈ Rl V → IsNm (Rl V) (G α (evn w)) α → sUnion (sep α fun β => IsNm (Rl V) (G α (evn w)) α ∧ β = app (G α (evn w)) (odd w)) = app (G α (evn w)) (odd w) :=
    fun α w hw h => SetModel.ext fun z => by
      rw [mem_sUnion]
      constructor
      · rintro ⟨β, hβ, hz⟩
        rwa [((hm _ _ _).1 hβ).2.2] at hz
      · exact fun hz => ⟨_, (hm _ _ _).2 ⟨h.2.1.app_mem (odd_mem hw), h, rfl⟩, hz⟩
  refine ⟨lam θ fun α => lam (Rl V) fun w => sUnion (sep α fun β => IsNm (Rl V) (G α (evn w)) α ∧ β = app (G α (evn w)) (odd w)), fun α hα h0 => ?_⟩
  have hαo := hθ.1.mem hα
  rw [app_lam hα]
  refine ⟨hαo, (isFn_lam _).isFunc fun w hw => ?_, fun β hβ => ?_⟩
  · rw [app_lam hw]
    by_cases h2 : IsNm (Rl V) (G α (evn w)) α
    · rw [h1 α w hw h2]; exact h2.2.1.app_mem (odd_mem hw)
    · rw [show sUnion (sep α fun β => IsNm (Rl V) (G α (evn w)) α ∧ β = app (G α (evn w)) (odd w)) = ∅ from eq_empty_iff.2 fun z hz => by
        obtain ⟨β, hβ, -⟩ := mem_sUnion.1 hz
        exact h2 ((hm _ _ _).1 hβ).2.1]
      obtain ⟨β, hβ⟩ := nonempty_iff.1 h0
      exact (isOrd_empty.mem_or_subset hαo).resolve_right fun h3 => notMem_empty β (h3 β hβ)
  · obtain ⟨x, hx, h2⟩ := hG α hα h0
    obtain ⟨y, hy, rfl⟩ := h2.2.2 β hβ
    refine ⟨jn x y, jn_mem hx hy, ?_⟩
    rw [app_lam (jn_mem hx hy), h1 α _ (jn_mem hx hy) (by rwa [evn_jn hx hy]), evn_jn hx hy, odd_jn hx hy]

/-- **If every set is ordinal definable from a fixed set `A` and a real**, then one function gives a map of the reals onto `α` for every nonempty `α < Θ`. -/
theorem exists_family_of_isOD {A : V} (h : ∀ z : V, ∃ x, x ∈ Rl V ∧ IsOD (opair A x) z) : ∃ F, ∀ α, α ∈ θ → α ≠ ∅ → IsNm (Rl V) (app F α) α :=
  hθ.exists_family (G := fun α x => pick (opair A x) fun g => IsNm (Rl V) g α) fun α hα h0 => by
    obtain ⟨g, hg⟩ := (isImR_iff_exists_isNm (hθ.1.mem hα)).1 (hθ.isImR hα h0)
    obtain ⟨x, hx, h1⟩ := h g
    exact ⟨x, hx, (pick_spec (P := opair A x) (𝒜 := fun g => IsNm (Rl V) g α) ⟨g, h1, hg⟩).1⟩

/-- **`Θ` is regular** if every set is ordinal definable from a fixed set `A` and a real. -/
theorem isReg_of_isOD {A : V} (h : ∀ z : V, ∃ x, x ∈ Rl V ∧ IsOD (opair A x) z) : IsReg θ := let ⟨_, hF⟩ := hθ.exists_family_of_isOD h; hθ.isReg hF

end IsTheta

end SetModel
