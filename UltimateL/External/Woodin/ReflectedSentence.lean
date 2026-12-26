module

public import UltimateL.Basic.SetTheory.LevyLevels
public import UltimateL.Basic.SetTheory.ModerateMeasures
public import UltimateL.Basic.UniversallyBaire.Pi2
public import UltimateL.External.Woodin.UncodedReal

/-!
# The reflected sentence

One `Σ₂` sentence `σ` says in every model of ZF that there are a limit ordinal `γ > ω` in which the ordinals with a moderately complete measure are cofinal and a real that is not coded by any set of
reals whose preimages under the continuous functions in `V_γ` have the property of Baire (`HasUncoded`, `exists_reflected`). The sentence is true in a countable model of ZFC with arbitrarily large Woodin
cardinals in which every set of reals of `L(ℝ, Γ^∞)` is universally Baire (`hasUncoded`).

Reference: Goldberg and Hathaway, *On `(Σ²₁)^{uB}` absoluteness between V and HOD* (arXiv:2505.01393), Section 9.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Universal Baireness for the spaces in a level -/

section Level

variable {V : Type u} [L.Structure V] [IsZF V] {γ : V}

/-- The set `E` of reals has the property of Baire through all continuous functions of `v`, where `w` is `ω`. All quantifiers are bounded. -/
def UBForm.UBIn (v w E : V) : Prop := ∀ Y, Y ∈ v → ∀ X, X ∈ v → ∀ τ, τ ∈ v → ∀ f, f ∈ v → UBForm.ContD w Y X τ f → (∀ S, S ∈ v → UBForm.TopD X τ S) →
  ∃ U, U ∈ v ∧ ∃ N, N ∈ v ∧ UBForm.BPD w X τ f E U N

/-- The set `E` of reals has the property of Baire through all continuous functions of `V_γ`. -/
def UBBelow (γ E : V) : Prop := ∀ X τ f, X ∈ Vs γ → τ ∈ Vs γ → f ∈ Vs γ → IsTop X τ → IsContR X τ f → HasBP X τ (pre X f E)

@[defn] protected theorem DP.ubBelow {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => UBBelow (f c) (g c) := by unfold SetModel.UBBelow; prove_def

theorem Rl_mem_Vs_of_isLim (hγ : IsLim γ) (hω : (omega : V) ∈ γ) : Rl V ∈ Vs γ :=
  isTrans_mem_Vs hγ (fun _ hx => mem_power.2 (mem_Rl.1 hx).1) (power_mem_Vs hγ (prod_mem_Vs hγ (ord_mem_Vs hγ hω) (ord_mem_Vs hγ hω)))

/-- In a limit level the bounded form says that `E` has the property of Baire through the continuous functions of the level. -/
theorem ubIn_iff (hγ : IsLim γ) (hω : (omega : V) ∈ γ) {E : V} : UBForm.UBIn (Vs γ) omega E ↔ UBBelow γ E := by
  constructor
  · intro h X τ f hX hτ hf h1 h2
    obtain ⟨U, -, N, -, h3⟩ := h _ (Rl_mem_Vs_of_isLim hγ hω) X hX τ hτ f hf (UBForm.contD_of_isContR h1 h2) fun S _ => UBForm.isTop_iff.1 h1 S
    exact (UBForm.exists_bpD h2).1 ⟨U, N, h3⟩
  · intro h Y _ X hX τ hτ f hf h1 h2
    have h3 : IsTop X τ := UBForm.isTop_iff.2 fun S => by
      by_cases hS : S ⊆ τ
      · exact h2 S (isTrans_mem_Vs hγ hS hτ)
      · have h3 := h2 ∅ (isTrans_mem_Vs hγ (fun x hx => (by simp at hx)) hτ)
        exact ⟨h3.1, h3.2.1, h3.2.2.1, fun h4 => (hS h4).elim⟩
    have h4 := UBForm.isContR_of_contD h3 h1
    obtain ⟨U, N, hU, h5, h6⟩ := (UBForm.exists_bpD h4).2 (h X τ f hX hτ hf h3 h4)
    have h7 : ∀ k, k ∈ (omega : V) → app (lam omega fun k => app N k ∩ X) k = app N k ∩ X := fun k hk => app_lam hk
    refine ⟨U, isTrans_Vs hγ.1 _ hτ _ hU, lam omega fun k => app N k ∩ X, ?_, hU, fun k hk O hO hx => ?_, fun x hx hxN => h6 x hx fun k hk hxk => hxN k hk (by rw [h7 k hk]; exact mem_inter.2 ⟨hxk, hx⟩)⟩
    · have h8 : IsFunc (lam omega fun k => app N k ∩ X) omega (power X) := (isFn_lam _).isFunc fun k hk => by rw [h7 k hk]; exact mem_power.2 fun x hx => (mem_inter.1 hx).2
      exact isTrans_mem_Vs hγ h8.1 (prod_mem_Vs hγ (ord_mem_Vs hγ hω) (power_mem_Vs hγ hX))
    · obtain ⟨W, hW, h8, h9, h10⟩ := h5 k hk O hO hx
      exact ⟨W, hW, h8, h9, fun x hx hxk => h10 x hx (by rw [h7 k hk] at hxk; exact (mem_inter.1 hxk).1)⟩

/-- For each set `E` of reals there is a level such that `E` is universally Baire if it has the property of Baire through the continuous functions of the level. -/
theorem exists_ubBelow {E : V} (hE : E ⊆ Rl V) : ∃ β, IsOrd β ∧ (UBBelow β E → IsUB E) := by
  by_cases h : IsUB E
  · exact ⟨∅, isOrd_empty, fun _ => h⟩
  · have h2 : ∃ X τ f, IsTop X τ ∧ IsContR X τ f ∧ ¬ HasBP X τ (pre X f E) := by
      by_contra hcon; push Not at hcon; exact h ⟨hE, hcon⟩
    obtain ⟨X, τ, f, h2, h3, h4⟩ := h2
    obtain ⟨l, hl, h5, -⟩ := exists_add_omega (isOrd_rk (opair X (opair τ f)))
    replace h5 := (mem_Vs hl.1).2 h5
    have ht := isTrans_Vs hl.1
    have h6 : ∀ {a b : V}, opair a b ∈ Vs l → a ∈ Vs l ∧ b ∈ Vs l := fun {a b} h =>
      ⟨ht _ (ht _ h (upair a a) (by simp [opair])) _ (by simp), ht _ (ht _ h (upair a b) (by simp [opair])) _ (by simp)⟩
    exact ⟨l, hl.1, fun h7 => (h4 (h7 X τ f (h6 h5).1 (h6 (h6 h5).2).1 (h6 (h6 h5).2).2 h2 h3)).elim⟩

/-- There are a limit ordinal `γ > ω` in which the ordinals with a moderately complete measure are cofinal and a real `x` such that the coding formula is false for `x` and all sets of reals that have
the property of Baire through the continuous functions of `V_γ`. -/
def HasUncoded (V : Type u) [L.Structure V] [IsZF V] : Prop := ∃ γ : V, IsLim γ ∧ omega ∈ γ ∧ (∀ α, α ∈ γ → ∃ κ, κ ∈ γ ∧ α ∈ κ ∧ ∃ D, IsModMeas κ D) ∧
  ∃ x, x ∈ Rl V ∧ ∀ E, E ⊆ Rl V → UBBelow γ E → ¬ codedFormula.{u}.Real E ![x]

/-- The bounded part of the sentence. -/
def UncodedMat (γ v w x r z : V) : Prop :=
  (IsLim γ ∧ VsSeq γ v r z ∧ w = omega ∧ w ∈ γ) ∧ (x ∈ v ∧ IsFunc x w w) ∧ (∀ α, α ∈ γ → ∃ κ, κ ∈ γ ∧ ∃ D, D ∈ v ∧ α ∈ κ ∧ IsModMeasIn v κ D) ∧
    ∀ E, E ∈ v → (∀ y, y ∈ E → IsFunc y w w) → UBForm.UBIn v w E → ¬ codedFormula.{u}.realV v w E fun _ : Fin 1 => x

theorem hasUncoded_iff : HasUncoded V ↔ ∃ γ v w x r : V, ∀ z, UncodedMat γ v w x r z := by
  have key : ∀ {γ x : V}, IsLim γ → omega ∈ γ → x ∈ Rl V → (((∀ α, α ∈ γ → ∃ κ, κ ∈ γ ∧ ∃ D, D ∈ Vs γ ∧ α ∈ κ ∧ IsModMeasIn (Vs γ) κ D) ∧
      ∀ E, E ∈ Vs γ → (∀ y, y ∈ E → IsFunc y omega omega) → UBForm.UBIn (Vs γ) omega E → ¬ codedFormula.{u}.realV (Vs γ) omega E fun _ : Fin 1 => x) ↔
      (∀ α, α ∈ γ → ∃ κ, κ ∈ γ ∧ α ∈ κ ∧ ∃ D, IsModMeas κ D) ∧ ∀ E, E ⊆ Rl V → UBBelow γ E → ¬ codedFormula.{u}.Real E ![x]) := fun {γ x} hγ hω hx => by
    refine and_congr (forall₂_congr fun α _ => exists_congr fun κ => and_congr_right fun hκ => ?_) (forall_congr' fun E => ?_)
    · refine ⟨fun ⟨D, _, h1, h2⟩ => ⟨h1, D, (isModMeasIn_Vs hγ hκ).1 h2⟩, fun ⟨h1, D, h2⟩ => ⟨D, ?_, h1, (isModMeasIn_Vs hγ hκ).2 h2⟩⟩
      exact isTrans_mem_Vs hγ (fun Z hZ => mem_power.2 (h2.sub Z hZ)) (power_mem_Vs hγ (ord_mem_Vs hγ hκ))
    · have h1 : (fun _ : Fin 1 => x) = ![x] := funext fun i => by fin_cases i; rfl
      rw [ubIn_iff hγ hω, h1, codedFormula.{u}.realV_Vs hγ hω fun i => by fin_cases i; exact hx]
      exact ⟨fun h hE => h (isTrans_mem_Vs hγ hE (Rl_mem_Vs_of_isLim hγ hω)) fun y hy => mem_Rl.1 (hE y hy), fun h _ hE => h fun y hy => mem_Rl.2 (hE y hy)⟩
  constructor
  · rintro ⟨γ, hγ, hω, h1, x, hx, h2⟩
    obtain ⟨r, hr⟩ := (eq_Vs_iff hγ).1 rfl
    obtain ⟨h3, h4⟩ := (key hγ hω hx).2 ⟨h1, h2⟩
    exact ⟨γ, Vs γ, omega, x, r, fun z => ⟨⟨hγ, hr z, rfl, hω⟩, ⟨isTrans_Vs hγ.1 _ (Rl_mem_Vs_of_isLim hγ hω) _ hx, mem_Rl.1 hx⟩, h3, h4⟩⟩
  · rintro ⟨γ, v, w, x, r, h⟩
    obtain ⟨⟨hγ, -, rfl, hω⟩, ⟨-, hx⟩, h3, h4⟩ := h ∅
    obtain rfl := (eq_Vs_iff hγ).2 ⟨r, fun z => (h z).1.2.1⟩
    obtain ⟨h1, h2⟩ := (key hγ hω (mem_Rl.2 hx)).1 ⟨h3, h4⟩
    exact ⟨γ, hγ, hω, h1, x, mem_Rl.2 hx, h2⟩

end Level

/-! ### The sentence -/

namespace UBForm

private theorem vr {m : ℕ} (i : Fin m) : Vr fun (A : ZModel.{u}) (c : Fin m → A) => c i := ⟨i, fun _ _ => rfl⟩

theorem d0_contD : D0 fun (A : ZModel.{u}) (c : Fin 5 → A) => ContD (c 0) (c 1) (c 2) (c 3) (c 4) := by
  refine .and (.isFunc (vr 4) (vr 2) (vr 1)) (.and (.ball (P := fun A c r => IsFunc r (c 0) (c 0)) (vr 1) (.isFunc (vr 5) (vr 0) (vr 0))) ?_)
  prove_d0

theorem d0_topD : D0 fun (A : ZModel.{u}) (c : Fin 3 → A) => TopD (c 0) (c 1) (c 2) := by unfold TopD; prove_d0

theorem d0_bpD : D0 fun (A : ZModel.{u}) (c : Fin 7 → A) => BPD (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by unfold BPD; prove_d0

theorem d0_ubIn : D0.{u} fun _ (c : Fin 3 → _) => UBIn (c 0) (c 1) (c 2) := by
  have v : ∀ {m : ℕ} (i : Fin m), Vr fun (A : ZModel.{u}) (c : Fin m → A) => c i := fun i => ⟨i, fun _ _ => rfl⟩
  refine .ball (P := fun A c Y => ∀ X, X ∈ c 0 → ∀ τ, τ ∈ c 0 → ∀ f, f ∈ c 0 → ContD (c 1) Y X τ f → (∀ S, S ∈ c 0 → TopD X τ S) → ∃ U, U ∈ c 0 ∧ ∃ N, N ∈ c 0 ∧ BPD (c 1) X τ f (c 2) U N) (v 0) ?_
  refine .ball (P := fun A c X => ∀ τ, τ ∈ c 0 → ∀ f, f ∈ c 0 → ContD (c 1) (c 3) X τ f → (∀ S, S ∈ c 0 → TopD X τ S) → ∃ U, U ∈ c 0 ∧ ∃ N, N ∈ c 0 ∧ BPD (c 1) X τ f (c 2) U N) (v 0) ?_
  refine .ball (P := fun A c τ => ∀ f, f ∈ c 0 → ContD (c 1) (c 3) (c 4) τ f → (∀ S, S ∈ c 0 → TopD (c 4) τ S) → ∃ U, U ∈ c 0 ∧ ∃ N, N ∈ c 0 ∧ BPD (c 1) (c 4) τ f (c 2) U N) (v 0) ?_
  refine .ball (P := fun A c f => ContD (c 1) (c 3) (c 4) (c 5) f → (∀ S, S ∈ c 0 → TopD (c 4) (c 5) S) → ∃ U, U ∈ c 0 ∧ ∃ N, N ∈ c 0 ∧ BPD (c 1) (c 4) (c 5) f (c 2) U N) (v 0) ?_
  refine .imp (d0_contD.rename ![1, 3, 4, 5, 6]) (.imp (.ball (P := fun A c S => TopD (c 4) (c 5) S) (v 0) (d0_topD.rename ![4, 5, 7])) ?_)
  exact .bex (P := fun A c U => ∃ N, N ∈ c 0 ∧ BPD (c 1) (c 4) (c 5) (c 6) (c 2) U N) (v 0) (.bex (P := fun A c N => BPD (c 1) (c 4) (c 5) (c 6) (c 2) (c 7) N) (v 0) (d0_bpD.rename ![1, 4, 5, 6, 2, 7, 8]))

end UBForm

theorem D0.uncodedMat : D0.{u} fun _ (c : Fin 6 → _) => UncodedMat (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  have v : ∀ {m : ℕ} (i : Fin m), Vr fun (A : ZModel.{u}) (c : Fin m → A) => c i := fun i => ⟨i, fun _ _ => rfl⟩
  refine .and (.and (.isLim (v _)) (.and (.vsSeq (v _) (v _) (v _) (v _)) (.and (.isOmega (v _)) (.mem (v _) (v _))))) (.and (.and (.mem (v _) (v _)) (.isFunc (v _) (v _) (v _))) (.and ?_ ?_))
  · refine .ball (P := fun A c α => ∃ κ, κ ∈ c 0 ∧ ∃ D, D ∈ c 1 ∧ α ∈ κ ∧ IsModMeasIn (c 1) κ D) (v 0) (.bex (P := fun A c κ => ∃ D, D ∈ c 1 ∧ c 6 ∈ κ ∧ IsModMeasIn (c 1) κ D) (v 0)
      (.bex (P := fun A c D => c 6 ∈ c 7 ∧ IsModMeasIn (c 1) (c 7) D) (v 1) (.and (.mem (v 6) (v 7)) (.isModMeasIn (v 1) (v 7) (v 8)))))
  · refine .ball (P := fun A c E => (∀ y, y ∈ E → IsFunc y (c 2) (c 2)) → UBForm.UBIn (c 1) (c 2) E → ¬ codedFormula.{u}.realV (c 1) (c 2) E fun _ : Fin 1 => c 3) (v 1)
      (.imp (.ball (P := fun A c y => IsFunc y (c 2) (c 2)) (v 6) (.isFunc (v 7) (v 2) (v 2))) (.imp (UBForm.d0_ubIn.rename ![1, 2, 6]) (.not (.realV _ (v 1) (v 2) (v 6) fun _ => v 3))))

/-- **The reflected sentence**: a `Σ₂` sentence that says in every model of ZF that `HasUncoded` holds. -/
theorem exists_reflected : ∃ σ : L.Sentence, IsSigma2 σ ∧ ∀ A : ZModel.{u}, A ⊨ σ ↔ HasUncoded A := by
  have h : S2.{u} fun A (_ : Fin 0 → A) => HasUncoded A := by
    refine S2.congr (P := fun A (_ : Fin 0 → A) => ∃ γ v w x r : A, ∀ z, UncodedMat γ v w x r z) ?_ fun A _ => hasUncoded_iff
    exact .ex (.ex (.ex (.ex (.ex (P1.s2 (.all (D0.p1 D0.uncodedMat)))))))
  obtain ⟨σ, hσ, h⟩ := h
  refine ⟨σ, hσ, fun A => ((h A default).trans (iff_of_eq ?_)).symm⟩
  exact congrArg₂ (BoundedFormula.Realize σ) (funext fun x => x.elim) rfl

end SetModel

namespace UltimateL.Woodin

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- **The reflected sentence is true** in a countable model of ZFC with arbitrarily large Woodin cardinals in which every set of reals of `L(ℝ, Γ^∞)` is universally Baire. -/
theorem hasUncoded [Countable V] (hW : ManyWoodin V) (hS : Sealed V) : HasUncoded V := by
  obtain ⟨x, hx, h1⟩ := exists_uncoded hW hS
  obtain ⟨b, hb⟩ := exists_collection (F := fun E β => IsOrd β ∧ (UBBelow β E → IsUB E)) (power (Rl V)) fun E hE => exists_ubBelow (mem_power.1 hE)
  have hβ₀ : IsOrd (sUnion (sep b IsOrd)) := isOrd_sUnion fun α hα => ((mem_sep).1 hα).2
  obtain ⟨γ, h2, hγ⟩ := hW _ (hβ₀.union isOrd_omega)
  have hl : IsLim γ := hγ.1.1.1
  have h3 : sUnion (sep b IsOrd) ⊆ γ := fun z hz => hl.1.1 _ h2 z (mem_union.2 (.inl hz))
  have hω : (omega : V) ∈ γ := (isOrd_omega.mem_or_subset hl.1).resolve_right fun h => mem_irrefl _ (mem_union.2 (.inr (h _ h2)))
  refine ⟨γ, hl, hω, fun α hα => hγ.exists_isModMeas hα, x, hx, fun E hE h4 => h1 E ?_⟩
  obtain ⟨β, hβ, h6, h7⟩ := hb E (mem_power.2 hE)
  have h8 : Vs β ⊆ Vs γ := Vs_mono h6 hl.1 fun z hz => h3 z (mem_sUnion.2 ⟨β, (mem_sep).2 ⟨hβ, h6⟩, hz⟩)
  exact h7 fun X τ f hX hτ hf => h4 X τ f (h8 _ hX) (h8 _ hτ) (h8 _ hf)

end UltimateL.Woodin
