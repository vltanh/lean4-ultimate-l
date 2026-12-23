module

public import UltimateL.Basic.UniversallyBaire.OfTrees
public import UltimateL.Basic.SetTheory.Delta0

/-!
# Universal Baireness as a `Π₂` property

One `Π₂` formula says in every model of ZFC that all elements of `a` are universally Baire sets of reals
(`exists_pi2_isUB`). The set `ℝ` is not a parameter: a function into the reals is given by a set of functions from `ω` to
`ω` that contains its values, and `ω` is determined by a `Δ₀` formula.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

namespace UBForm

/-- The set `τ` is a topology on `X`, except that only the union of `S` is considered. -/
def TopD (X τ S : V) : Prop := (∀ U, U ∈ τ → ∀ x, x ∈ U → x ∈ X) ∧ X ∈ τ ∧
  (∀ U, U ∈ τ → ∀ W, W ∈ τ → ∃ Z, Z ∈ τ ∧ (∀ x, x ∈ Z → x ∈ U ∧ x ∈ W) ∧ ∀ x, x ∈ U → x ∈ W → x ∈ Z) ∧
  ((∀ U, U ∈ S → U ∈ τ) → ∃ Z, Z ∈ τ ∧ (∀ x, x ∈ Z → ∃ U, U ∈ S ∧ x ∈ U) ∧ ∀ U, U ∈ S → ∀ x, x ∈ U → x ∈ Z)

theorem isTop_iff {X τ : V} : IsTop X τ ↔ ∀ S, TopD X τ S := by
  constructor
  · intro ⟨h1, h2, h3, h4⟩ S
    refine ⟨h1, h2, fun U hU W hW => ⟨_, h3 U W hU hW, fun x hx => mem_inter.1 hx, fun x hx hx' => mem_inter.2 ⟨hx, hx'⟩⟩,
      fun hS => ⟨_, h4 S hS, fun x hx => mem_sUnion.1 hx, fun U hU x hx => mem_sUnion.2 ⟨U, hU, hx⟩⟩⟩
  · intro h
    obtain ⟨h1, h2, h3, -⟩ := h ∅
    refine ⟨h1, h2, fun U W hU hW => ?_, fun S hS => ?_⟩
    · obtain ⟨Z, hZ, h4, h5⟩ := h3 U hU W hW
      rwa [show U ∩ W = Z from SetModel.ext fun x => mem_inter.trans ⟨fun h => h5 x h.1 h.2, h4 x⟩]
    · obtain ⟨Z, hZ, h4, h5⟩ := (h S).2.2.2 hS
      rwa [show sUnion S = Z from SetModel.ext fun x => mem_sUnion.trans ⟨fun ⟨U, hU, hx⟩ => h5 U hU x hx, h4 x⟩]

/-- The function `f` from `X` to a set `Y` of reals is continuous, where `w` is `ω`. -/
def ContD (w Y X τ f : V) : Prop := IsFunc f X Y ∧ (∀ r, r ∈ Y → IsFunc r w w) ∧
  ∀ x, x ∈ X → ∀ n, n ∈ w → ∃ U, U ∈ τ ∧ x ∈ U ∧ ∀ z, z ∈ U → ∀ r, r ∈ Y → ∀ s, s ∈ Y → opair x r ∈ f → opair z s ∈ f →
    ∀ k, k ∈ n → ∀ m, m ∈ w → opair k m ∈ r → opair k m ∈ s

theorem contD_of_isContR {X τ f : V} (hτ : IsTop X τ) (hf : IsContR X τ f) : ContD omega (Rl V) X τ f := by
  refine ⟨hf.1, fun r hr => mem_Rl.1 hr, fun x hx n hn => ?_⟩
  obtain ⟨U, hU, hxU, -, h⟩ := OpenForcing.exists_const_rst hτ hf hτ.2.1 hx hn
  refine ⟨U, hU, hxU, fun z hz r _ s _ hr hs k hk m _ hkm => ?_⟩
  obtain rfl := (hf.1.opair_mem_iff hx).1 hr
  obtain rfl := (hf.1.opair_mem_iff (hτ.1 U hU z hz)).1 hs
  exact (opair_mem_rst.1 (h z hz ▸ opair_mem_rst.2 ⟨hkm, hk⟩)).1

theorem isContR_of_contD {Y X τ f : V} (hτ : IsTop X τ) (h : ContD omega Y X τ f) : IsContR X τ f := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : IsFunc f X (Rl V) := h1.isFn.isFunc fun x hx => mem_Rl.2 (h2 _ (h1.app_mem hx))
  refine ⟨hf, fun O hO => ?_⟩
  have h4 : ∀ x, x ∈ pre X f O → ∃ U, U ∈ τ ∧ x ∈ U ∧ U ⊆ pre X f O := fun x hx => by
    obtain ⟨hx, hxO⟩ := mem_pre.1 hx
    obtain ⟨n, hn, h5⟩ := hO.2 _ hxO
    obtain ⟨U, hU, hxU, h6⟩ := h3 x hx n hn
    refine ⟨U, hU, hxU, fun z hz => ?_⟩
    have hzX := hτ.1 U hU z hz
    refine mem_pre.2 ⟨hzX, h5 _ (hf.app_mem hzX) ?_⟩
    have hx' := h2 _ (h1.app_mem hx)
    have hz' := h2 _ (h1.app_mem hzX)
    have hnω := mem_omega_subset hn
    refine (hz'.rst hnω).ext (hx'.rst hnω) fun k hk => ?_
    rw [hz'.app_rst hnω hk, hx'.app_rst hnω hk]
    exact ((hz'.opair_mem_iff (hnω k hk)).1 (h6 z hz _ (h1.app_mem hx) _ (h1.app_mem hzX) (h1.opair_app_mem hx)
      (h1.opair_app_mem hzX) k hk _ (hx'.app_mem (hnω k hk)) (hx'.opair_app_mem (hnω k hk)))).symm
  have h5 : ∀ U, U ∈ sep τ (fun U => U ⊆ pre X f O) ↔ U ∈ τ ∧ U ⊆ pre X f O := fun U => mem_sep
  rw [show pre X f O = sUnion (sep τ fun U => U ⊆ pre X f O) from SetModel.ext fun x => by
    rw [mem_sUnion]
    exact ⟨fun hx => let ⟨U, hU, hxU, h⟩ := h4 x hx; ⟨U, (h5 U).2 ⟨hU, h⟩, hxU⟩, fun ⟨U, hU, hxU⟩ => ((h5 U).1 hU).2 x hxU⟩]
  exact hτ.2.2.2 _ fun U hU => ((h5 U).1 hU).1

/-- The open set `U` and the nowhere dense sets `N k` witness the property of Baire of the preimage of `y`. -/
def BPD (w X τ f y U N : V) : Prop := U ∈ τ ∧ (∀ k, k ∈ w → ∀ O, O ∈ τ → (∃ x, x ∈ O ∧ x ∈ O) →
    ∃ W, W ∈ τ ∧ (∃ x, x ∈ W ∧ x ∈ W) ∧ (∀ x, x ∈ W → x ∈ O) ∧ ∀ x, x ∈ W → ¬ x ∈ app N k) ∧
  ∀ x, x ∈ X → (∀ k, k ∈ w → ¬ x ∈ app N k) → ((∃ r, r ∈ y ∧ opair x r ∈ f) ↔ x ∈ U)

theorem exists_bpD {X τ f y : V} (hf : IsContR X τ f) : (∃ U N, BPD omega X τ f y U N) ↔ HasBP X τ (pre X f y) := by
  have h : ∀ x, x ∈ X → ((∃ r, r ∈ y ∧ opair x r ∈ f) ↔ x ∈ pre X f y) := fun x hx => by
    rw [mem_pre, and_iff_right hx]
    exact ⟨fun ⟨r, hr, h⟩ => (hf.1.opair_mem_iff hx).1 h ▸ hr, fun h => ⟨_, h, hf.1.opair_app_mem hx⟩⟩
  constructor
  · rintro ⟨U, N, hU, h1, h2⟩
    have hN : ∀ k, k ∈ (omega : V) → app (lam omega (app N)) k = app N k := fun k hk => app_lam hk
    refine ⟨U, hU, _, isFn_lam (F := app N) _, fun k hk O hO ⟨x, hx⟩ => ?_, fun x hx hxN => ?_⟩
    · obtain ⟨W, hW, ⟨x', hx', -⟩, h3, h4⟩ := h1 k hk O hO ⟨x, hx, hx⟩
      exact ⟨W, hW, ⟨x', hx'⟩, h3, by rw [hN k hk]; exact h4⟩
    · rw [← h x hx]
      exact h2 x hx fun k hk => hN k hk ▸ hxN k hk
  · rintro ⟨U, hU, N, -, h1, h2⟩
    refine ⟨U, N, hU, fun k hk O hO ⟨x, hx, _⟩ => ?_, fun x hx hxN => ?_⟩
    · obtain ⟨W, hW, ⟨x', hx'⟩, h3, h4⟩ := h1 k hk O hO ⟨x, hx⟩
      exact ⟨W, hW, ⟨x', hx', hx'⟩, h3, h4⟩
    · rw [h x hx]
      exact h2 x hx hxN

/-- The matrix of the formula. -/
def Mat (a y w Y X τ f S U N : V) : Prop := y ∈ a → w = omega → (∀ r, r ∈ y → IsFunc r w w) ∧
  (ContD w Y X τ f → TopD X τ S → BPD w X τ f y U N)

theorem forall_isUB_iff {a : V} : (∀ y, y ∈ a → IsUB y) ↔ ∀ y w Y X τ f, ∃ S U N, Mat a y w Y X τ f S U N := by
  constructor
  · intro h y w Y X τ f
    by_cases hy : y ∈ a ∧ w = omega ∧ ContD w Y X τ f ∧ IsTop X τ
    · obtain ⟨hy, rfl, h1, h2⟩ := hy
      have h3 := isContR_of_contD h2 h1
      obtain ⟨U, N, h4⟩ := (exists_bpD h3).2 ((h y hy).2 X τ f h2 h3)
      exact ⟨∅, U, N, fun _ _ => ⟨fun r hr => mem_Rl.1 ((h y hy).1 r hr), fun _ _ => h4⟩⟩
    · by_cases hτ : IsTop X τ
      · exact ⟨∅, ∅, ∅, fun h1 h2 => ⟨fun r hr => h2 ▸ mem_Rl.1 ((h y h1).1 r hr), fun h3 => (hy ⟨h1, h2, h3, hτ⟩).elim⟩⟩
      · rw [isTop_iff] at hτ
        push Not at hτ
        obtain ⟨S, hS⟩ := hτ
        exact ⟨S, ∅, ∅, fun h1 h2 => ⟨fun r hr => h2 ▸ mem_Rl.1 ((h y h1).1 r hr), fun _ h3 => (hS h3).elim⟩⟩
  · intro h y hy
    refine ⟨fun r hr => ?_, fun X τ f hτ hf => ?_⟩
    · obtain ⟨S, U, N, h1⟩ := h y omega ∅ ∅ ∅ ∅
      exact mem_Rl.2 ((h1 hy rfl).1 r hr)
    · obtain ⟨S, U, N, h1⟩ := h y omega (Rl V) X τ f
      exact (exists_bpD hf).1 ⟨U, N, (h1 hy rfl).2 (contD_of_isContR hτ hf) (isTop_iff.1 hτ S)⟩

theorem d0_mat : D0.{u} fun _ (c : Fin 10 → _) => Mat (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) := by
  unfold Mat ContD TopD BPD
  prove_d0

end UBForm

/-- One `Π₂` formula says in all models of ZFC that the elements of a set are universally Baire sets of reals.

Departure from the paper: the paper's formula has `ℝ` as a second parameter. The formula here has none, so the statement is slightly stronger, and the equality
`j(ℝ) = ℝ` of `V[J]` is not needed for the first inclusion of Tower Sealing. -/
theorem exists_pi2_isUB : ∃ φ : L.BoundedFormula Empty 1, IsPi2 φ ∧
    ∀ (A : ZModel.{u}) (a : A), φ.Realize Empty.elim ![a] ↔ ∀ y, y ∈ a → IsUB y := by
  obtain ⟨φ, hφ, h⟩ : P2.{u} fun _ (c : Fin 1 → _) => ∀ y w Y X τ f, ∃ S U N, UBForm.Mat (c 0) y w Y X τ f S U N := by
    refine .all (.all (.all (.all (.all (.all (.of_s1 (.ex (.ex (.ex (.of_d0 ?_))))))))))
    exact UBForm.d0_mat
  exact ⟨φ, hφ, fun A a => (h A ![a]).symm.trans UBForm.forall_isUB_iff.symm⟩

end SetModel
