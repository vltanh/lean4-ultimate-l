module

public import UltimateL.Basic.HODWoodin.DegreeModels
public import UltimateL.Basic.Forcing.Extension

/-!
# The Vopěnka algebra of the reals of a degree

Let `R` be a set of reals that is ordinal definable from `P`. The nonempty subsets of `R` that are ordinal definable from `P`, ordered by inclusion, are a forcing notion. They are listed by an
ordinal in the order of their definitions, and the order on the ordinal belongs to the model `HM P` of the sets that are hereditarily ordinal definable from `P`. Every element of `R` gives a
filter that is generic over `HM P`, and the element can be computed from the filter.

* `enI P S`, `enN P S`: the enumeration without repetitions of a set `S` of sets that are ordinal definable from `P`, and its length. Both are uniformly definable.
* `voN P R`, `voR P R`: the ordinal and the order of the forcing notion, `voI P R ξ` the set of reals with the index `ξ`, `voE P R` the relation of the sets `{y ∈ R : y(n) = m}`. All three
  sets belong to `HM P` (`HD.voN`, `HD.voR`, `HD.voE`). `voF hR h0` is the forcing notion in `HM P`.
* `voG P R z`: the filter of the real `z`. It meets every dense set that is ordinal definable from `P` (`voG_meets`), so it is generic over `HM P` (`voGen`), and `mem_voG_iff` computes the
  digits of `z` from it.
* `AD.voN_mem_omega1`: under AD the forcing notion is countable, if `R` is.
* For a finite sequence `p` of `Y`-degrees and an entry `d` of `p`, the set `Rd Y d` of the reals of `H_d` is ordinal definable from `opair Y p` (`isOD_Rd_app`). So every real of `H_d` is generic
  over the model `K_p`, for a forcing notion on a countable ordinal.

No completeness of the forcing notion is used. Subsets of the countable set `Rd Y d` replace sets of reals, so the forcing notion is countable in the universe.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 7, Theorem 7.8.
* P. Vopěnka, P. Hájek, *The theory of semisets*, North-Holland (1972).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The enumeration in the order of the definitions -/

section Enum

variable {P S ξ η z : V}

/-- The element with the index `ξ` of the enumeration of `S` in the order of the definitions from `P`. -/
noncomputable def enI (P S ξ : V) : V := recV (fun _ g => pick P fun z => z ∈ S ∧ z ∉ ran g) ξ

@[defn] protected theorem DT.enI {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => enI (f c) (g c) (h c) := by
  unfold SetModel.enI; prove_def

@[defnu] protected theorem UT.enI {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => enI (f A c) (g A c) (h A c) := by
  unfold SetModel.enI; prove_up

/-- The length of the enumeration of `S` in the order of the definitions from `P`. -/
noncomputable def enN (P S : V) : V := lst fun α => ∀ z, z ∈ S → ∃ ξ, ξ ∈ α ∧ enI P S ξ = z

@[defn] protected theorem DT.enN {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => enN (f c) (g c) := by unfold SetModel.enN; prove_def

@[defnu] protected theorem UT.enN {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => enN (f A c) (g A c) := by
  unfold SetModel.enN; prove_up

theorem enI_eq (P S ξ : V) : enI P S ξ = pick P fun z => z ∈ S ∧ ∀ η, η ∈ ξ → enI P S η ≠ z := by
  have h := recV_eq (H := fun _ g => pick P fun z => z ∈ S ∧ z ∉ ran g) ξ
  refine h.trans (congrArg (pick P) (funext fun z => propext (and_congr_right fun _ => ?_)))
  have h1 : z ∈ ran (lam ξ (enI P S)) ↔ ∃ η, η ∈ ξ ∧ enI P S η = z := by
    rw [mem_ran]
    constructor
    · rintro ⟨η, hη⟩
      obtain ⟨η', hη', h2⟩ := (mem_lam).1 hη
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
      exact ⟨_, hη', rfl⟩
    · rintro ⟨η, hη, rfl⟩
      exact ⟨η, (mem_lam).2 ⟨η, hη, rfl⟩⟩
  exact (not_congr h1).trans (by push Not; rfl)

theorem isOrd_enN (P S : V) : IsOrd (enN P S) := isOrd_lst _

variable (hS : ∀ z, z ∈ S → IsOD P z)

include hS

/-- An index at which some element is not listed before gives a new element. -/
theorem enI_spec (h : ∃ z, z ∈ S ∧ ∀ η, η ∈ ξ → enI P S η ≠ z) : enI P S ξ ∈ S ∧ ∀ η, η ∈ ξ → enI P S η ≠ enI P S ξ := by
  obtain ⟨z, hz, h⟩ := h
  have h1 := (pick_spec (P := P) (𝒜 := fun z => z ∈ S ∧ ∀ η, η ∈ ξ → enI P S η ≠ z) ⟨z, hS z hz, hz, h⟩).1
  rwa [← enI_eq] at h1

theorem enN_spec : (∀ z, z ∈ S → ∃ ξ, ξ ∈ enN P S ∧ enI P S ξ = z) ∧ ∀ α, α ∈ enN P S → ∃ z, z ∈ S ∧ ∀ ξ, ξ ∈ α → enI P S ξ ≠ z := by
  obtain ⟨α, f, hα, hf, hr, -, h1⟩ := exists_enum_of_pick S (G := fun x => pick P fun z => z ∈ x) fun x hx h0 => by
    obtain ⟨y, hy⟩ := nonempty_iff.1 h0
    exact (pick_spec (P := P) (𝒜 := fun z => z ∈ x) ⟨y, hS y (hx y hy), hy⟩).1
  have h2 : ∀ β, β ∈ α → enI P S β = app f β := by
    by_contra h3
    push Not at h3
    obtain ⟨β, hβ, h3⟩ := h3
    obtain ⟨β, -, ⟨hβ, h3⟩, h4⟩ := (hα.mem hβ).exists_least (P := fun β => β ∈ α ∧ enI P S β ≠ app f β) ⟨hβ, h3⟩
    refine h3 ?_
    rw [enI_eq, (h1 β hβ).1]
    refine congrArg (pick P) (funext fun z => propext ?_)
    rw [mem_sdiff, mem_repl]
    refine and_congr_right fun _ => ⟨fun h ⟨γ, hγ, h5⟩ => ?_, fun h γ hγ h5 => h ⟨γ, hγ, ?_⟩⟩ <;>
      have h6 : enI P S γ = app f γ := by_contra fun h7 => h4 γ hγ ⟨hα.trans hγ hβ, h7⟩
    · exact h γ hγ (h6.trans h5.symm)
    · exact h5.symm.trans h6
  have h3 : ∀ z, z ∈ S → ∃ ξ, ξ ∈ α ∧ enI P S ξ = z := fun z hz => by
    rw [← hr, mem_ran] at hz
    obtain ⟨ξ, hξ⟩ := hz
    have h4 := (opair_mem_prod.1 (hf.1 _ hξ)).1
    exact ⟨ξ, h4, (h2 ξ h4).trans ((hf.opair_mem_iff h4).1 hξ).symm⟩
  obtain ⟨-, h4, h5⟩ := lst_spec (P := fun α => ∀ z, z ∈ S → ∃ ξ, ξ ∈ α ∧ enI P S ξ = z) hα h3
  refine ⟨h4, fun β hβ => ?_⟩
  have h6 := h5 β hβ
  push Not at h6
  exact h6

theorem enI_mem (hξ : ξ ∈ enN P S) : enI P S ξ ∈ S := (enI_spec hS ((enN_spec hS).2 ξ hξ)).1

theorem enI_surj (hz : z ∈ S) : ∃ ξ, ξ ∈ enN P S ∧ enI P S ξ = z := (enN_spec hS).1 z hz

theorem enI_inj (hξ : ξ ∈ enN P S) (hη : η ∈ enN P S) (h : enI P S ξ = enI P S η) : ξ = η := by
  have hO := isOrd_enN P S
  rcases (hO.mem hξ).trichotomy (hO.mem hη) with h1 | h1 | h1
  · exact ((enI_spec hS ((enN_spec hS).2 η hη)).2 ξ h1 h).elim
  · exact h1
  · exact ((enI_spec hS ((enN_spec hS).2 ξ hξ)).2 η h1 h.symm).elim

theorem enN_leC : enN P S ≼ᶜ S := leC_of (F := enI P S) (fun _ h => enI_mem hS h) fun _ _ h h' => enI_inj hS h h'

end Enum

/-! ### The forcing notion -/

section Vopenka

variable {P R D ξ η z k m : V}

/-- The nonempty subsets of `R` that are ordinal definable from `P`. -/
noncomputable def voS (P R : V) : V := sep (power R) fun A => A ≠ ∅ ∧ IsOD P A

/-- The length of the enumeration of the conditions. -/
noncomputable def voN (P R : V) : V := enN P (voS P R)

/-- The set of reals with the index `ξ`. -/
noncomputable def voI (P R ξ : V) : V := enI P (voS P R) ξ

/-- The order: the inclusion of the sets of reals. -/
noncomputable def voR (P R : V) : V := sep (prod (voN P R) (voN P R)) fun w => voI P R (pfst w) ⊆ voI P R (psnd w)

/-- The set of the `⟨⟨k, m⟩, ξ⟩` such that `ξ` is the index of the set `{y ∈ R : y(k) = m}`. -/
noncomputable def voE (P R : V) : V := sep (prod (prod omega omega) (voN P R)) fun w => voI P R (psnd w) = sep R fun y => app y (pfst (pfst w)) = psnd (pfst w)

/-- The filter of the real `z`: the indices of the sets that contain `z`. -/
noncomputable def voG (P R z : V) : V := sep (voN P R) fun ξ => z ∈ voI P R ξ

section Def

variable {f g h : (Fin n → V) → V} {f' g' h' : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defn] protected theorem DT.voS (hf : DT f) (hg : DT g) : DT fun c => voS (f c) (g c) := by unfold SetModel.voS; prove_def

@[defnu] protected theorem UT.voS (hf : UT f') (hg : UT g') : UT fun A c => voS (f' A c) (g' A c) := by unfold SetModel.voS; prove_up

@[defn] protected theorem DT.voN (hf : DT f) (hg : DT g) : DT fun c => voN (f c) (g c) := by unfold SetModel.voN; prove_def

@[defnu] protected theorem UT.voN (hf : UT f') (hg : UT g') : UT fun A c => voN (f' A c) (g' A c) := by unfold SetModel.voN; prove_up

@[defn] protected theorem DT.voI (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => voI (f c) (g c) (h c) := by unfold SetModel.voI; prove_def

@[defnu] protected theorem UT.voI (hf : UT f') (hg : UT g') (hh : UT h') : UT fun A c => voI (f' A c) (g' A c) (h' A c) := by unfold SetModel.voI; prove_up

@[defn] protected theorem DT.voR (hf : DT f) (hg : DT g) : DT fun c => voR (f c) (g c) := by unfold SetModel.voR; prove_def

@[defnu] protected theorem UT.voR (hf : UT f') (hg : UT g') : UT fun A c => voR (f' A c) (g' A c) := by unfold SetModel.voR; prove_up

@[defn] protected theorem DT.voE (hf : DT f) (hg : DT g) : DT fun c => voE (f c) (g c) := by unfold SetModel.voE; prove_def

@[defnu] protected theorem UT.voE (hf : UT f') (hg : UT g') : UT fun A c => voE (f' A c) (g' A c) := by unfold SetModel.voE; prove_up

@[defn] protected theorem DT.voG (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => voG (f c) (g c) (h c) := by unfold SetModel.voG; prove_def

@[defnu] protected theorem UT.voG (hf : UT f') (hg : UT g') (hh : UT h') : UT fun A c => voG (f' A c) (g' A c) (h' A c) := by unfold SetModel.voG; prove_up

end Def

theorem mem_voS {A : V} : A ∈ voS P R ↔ A ⊆ R ∧ A ≠ ∅ ∧ IsOD P A := by rw [voS, mem_sep, mem_power]

theorem isOD_of_mem_voS (P R : V) : ∀ A, A ∈ voS P R → IsOD P A := fun _ h => (mem_voS.1 h).2.2

theorem isOrd_voN (P R : V) : IsOrd (voN P R) := isOrd_enN _ _

theorem voI_spec (hξ : ξ ∈ voN P R) : voI P R ξ ⊆ R ∧ voI P R ξ ≠ ∅ ∧ IsOD P (voI P R ξ) := mem_voS.1 (enI_mem (isOD_of_mem_voS P R) hξ)

/-- Every nonempty subset of `R` that is ordinal definable from `P` has an index. -/
theorem exists_voI {A : V} (hA : A ⊆ R) (h0 : A ≠ ∅) (h : IsOD P A) : ∃ ξ, ξ ∈ voN P R ∧ voI P R ξ = A := enI_surj (isOD_of_mem_voS P R) (mem_voS.2 ⟨hA, h0, h⟩)

theorem le_voR : Le (voN P R) (voR P R) ξ η ↔ ξ ∈ voN P R ∧ η ∈ voN P R ∧ voI P R ξ ⊆ voI P R η := by
  rw [Le, voR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]; tauto

theorem mem_voG : ξ ∈ voG P R z ↔ ξ ∈ voN P R ∧ z ∈ voI P R ξ := mem_sep

theorem mem_voE : SetModel.opair (SetModel.opair k m) ξ ∈ voE P R ↔ (k ∈ (omega : V) ∧ m ∈ (omega : V)) ∧ ξ ∈ voN P R ∧ voI P R ξ = sep R fun y => app y k = m := by
  rw [voE, mem_sep, opair_mem_prod, opair_mem_prod, pfst_opair, psnd_opair, pfst_opair, psnd_opair, and_assoc]

/-! ### The forcing notion belongs to the model -/

theorem HD.voN (P R : V) : HD P (voN P R) := .ord (isOrd_voN P R)

/-- **The order belongs to the model `HM P`.** -/
theorem HD.voR (hR : IsOD P R) : HD P (voR P R) :=
  .of_subset_prod (isOrd_voN P R) (isOrd_voN P R) (fun _ hw => ((mem_sep).1 hw).1) (IsOD.op₂ (F := fun _ P R => SetModel.voR P R) (by prove_up) (.self P) hR)

/-- **The relation that computes the digits belongs to the model `HM P`.** -/
theorem HD.voE (hR : IsOD P R) : HD P (voE P R) :=
  .of_subset (IsOD.op₂ (F := fun _ P R => SetModel.voE P R) (by prove_up) (.self P) hR) fun u hu => by
    obtain ⟨w, ξ, hw, hξ, rfl⟩ := mem_prod.1 ((mem_sep).1 hu).1
    obtain ⟨k, m, hk, hm, rfl⟩ := mem_prod.1 hw
    exact ((HD.ord (isOrd_of_mem_omega hk)).opair (.ord (isOrd_of_mem_omega hm))).opair (.ord ((isOrd_voN P R).mem hξ))

theorem isPoset_vo (hR : IsOD P R) (h0 : R ≠ ∅) : IsPoset (voN P R) (voR P R) := by
  obtain ⟨ξ, hξ, -⟩ := exists_voI (Subset.refl R) h0 hR
  refine ⟨⟨ξ, hξ⟩, fun ξ hξ => le_voR.2 ⟨hξ, hξ, Subset.refl _⟩, fun a b c h1 h2 => ?_⟩
  obtain ⟨h3, -, h4⟩ := le_voR.1 h1
  obtain ⟨-, h5, h6⟩ := le_voR.1 h2
  exact le_voR.2 ⟨h3, h5, fun x hx => h6 x (h4 x hx)⟩

/-! ### The filter of a real -/

theorem voG_up (hξ : ξ ∈ voG P R z) (h : Le (voN P R) (voR P R) ξ η) : η ∈ voG P R z := by
  obtain ⟨-, h1, h2⟩ := le_voR.1 h
  exact mem_voG.2 ⟨h1, h2 _ (mem_voG.1 hξ).2⟩

theorem voG_dir (hξ : ξ ∈ voG P R z) (hη : η ∈ voG P R z) : ∃ ζ, ζ ∈ voG P R z ∧ Le (voN P R) (voR P R) ζ ξ ∧ Le (voN P R) (voR P R) ζ η := by
  obtain ⟨h1, h2⟩ := mem_voG.1 hξ
  obtain ⟨h3, h4⟩ := mem_voG.1 hη
  have h5 : z ∈ voI P R ξ ∩ voI P R η := mem_inter.2 ⟨h2, h4⟩
  obtain ⟨ζ, hζ, h6⟩ := exists_voI (P := P) (R := R) (A := voI P R ξ ∩ voI P R η) (fun x hx => (voI_spec h1).1 x (mem_inter.1 hx).1) (nonempty_iff.2 ⟨z, h5⟩)
    ((voI_spec h1).2.2.inter (voI_spec h3).2.2)
  exact ⟨ζ, mem_voG.2 ⟨hζ, h6 ▸ h5⟩, le_voR.2 ⟨hζ, h1, h6 ▸ fun x hx => (mem_inter.1 hx).1⟩, le_voR.2 ⟨hζ, h3, h6 ▸ fun x hx => (mem_inter.1 hx).2⟩⟩

/-- **The filter of a real of `R` meets every dense set that is ordinal definable from `P`.** -/
theorem voG_meets (hR : IsOD P R) (hz : z ∈ R) (hD : IsOD P D) (h : ∀ ξ, ξ ∈ voN P R → ∃ η, η ∈ D ∧ Le (voN P R) (voR P R) η ξ) : ∃ ξ, ξ ∈ D ∧ ξ ∈ voG P R z := by
  by_contra h1
  have hm : ∀ y, y ∈ sep R (fun y => ∀ ξ, ξ ∈ D → ξ ∉ voG P R y) ↔ y ∈ R ∧ ∀ ξ, ξ ∈ D → ξ ∉ voG P R y := fun y => mem_sep
  have h2 : IsOD P (sep R fun y => ∀ ξ, ξ ∈ D → ξ ∉ voG P R y) := .op₃ (F := fun _ P R D => sep R fun y => ∀ ξ, ξ ∈ D → ξ ∉ voG P R y) (by prove_up) (.self P) hR hD
  obtain ⟨ξ, hξ, h3⟩ := exists_voI (fun y hy => ((hm y).1 hy).1) (nonempty_iff.2 ⟨z, (hm z).2 ⟨hz, fun ξ h3 h4 => h1 ⟨ξ, h3, h4⟩⟩⟩) h2
  obtain ⟨η, hη, h4⟩ := h ξ hξ
  obtain ⟨h5, -, h6⟩ := le_voR.1 h4
  obtain ⟨y, hy⟩ := nonempty_iff.1 (voI_spec h5).2.1
  exact ((hm y).1 (h3 ▸ h6 y hy)).2 η hη (mem_voG.2 ⟨h5, hy⟩)

/-- **The digits of a real of `R` are computed from its filter** and the relation `voE P R`. -/
theorem mem_voG_iff (hR : IsOD P R) (hz : z ∈ R) (hk : k ∈ (omega : V)) (hm : m ∈ (omega : V)) :
    app z k = m ↔ ∃ ξ, ξ ∈ voG P R z ∧ SetModel.opair (SetModel.opair k m) ξ ∈ voE P R := by
  have h1 : ∀ y, y ∈ sep R (fun y => app y k = m) ↔ y ∈ R ∧ app y k = m := fun y => mem_sep
  constructor
  · intro h
    have h2 : z ∈ sep R fun y => app y k = m := (h1 z).2 ⟨hz, h⟩
    obtain ⟨ξ, hξ, h3⟩ := exists_voI (P := P) (fun y hy => ((h1 y).1 hy).1) (nonempty_iff.2 ⟨z, h2⟩)
      (.op₃ (F := fun _ R k m => sep R fun y => app y k = m) (by prove_up) hR (.ord (isOrd_of_mem_omega hk)) (.ord (isOrd_of_mem_omega hm)))
    exact ⟨ξ, mem_voG.2 ⟨hξ, h3 ▸ h2⟩, mem_voE.2 ⟨⟨hk, hm⟩, hξ, h3⟩⟩
  · rintro ⟨ξ, hξ, h2⟩
    exact ((h1 z).1 ((mem_voE.1 h2).2.2 ▸ (mem_voG.1 hξ).2)).2

/-! ### Genericity over the model -/

theorem HM.le_iff {A B x y : HM P} : Le (A : V) (B : V) (x : V) (y : V) ↔ Le A B x y := by
  have h : ∀ {u v : HM P}, (u : V) ∈ (v : V) ↔ u ∈ v := SetModel.coe_mem_coe
  have h1 : ((SetModel.opair x y : HM P) : V) = SetModel.opair (x : V) (y : V) := (HM.emb P).map_opair x y
  rw [Le, Le, ← h1, h, h, h]

/-- The forcing notion in the model `HM P`. -/
noncomputable def voF (hR : IsOD P R) (h0 : R ≠ ∅) : ForcingNotion (HM P) where
  P := ⟨SetModel.voN P R, .voN P R⟩
  R := ⟨SetModel.voR P R, .voR hR⟩
  isPoset := by
    obtain ⟨⟨ξ, hξ⟩, h1, h2⟩ := isPoset_vo hR h0
    exact ⟨⟨⟨ξ, .ord ((isOrd_voN P R).mem hξ)⟩, SetModel.coe_mem_coe.1 hξ⟩, fun p hp => HM.le_iff.1 (h1 p (SetModel.coe_mem_coe.2 hp)),
      fun p q r hpq hqr => HM.le_iff.1 (h2 p q r (HM.le_iff.2 hpq) (HM.le_iff.2 hqr))⟩

/-- **Every real of `R` is generic over `HM P`.** -/
noncomputable def voGen (hR : IsOD P R) (hz : z ∈ R) : Generic (voF hR (nonempty_iff.2 ⟨z, hz⟩)) where
  carrier := {ξ | (ξ : V) ∈ voG P R z}
  mem_P := fun h => SetModel.coe_mem_coe.1 (mem_voG.1 h).1
  up := fun h h' => voG_up h (HM.le_iff.2 h')
  dir := fun h h' => by
    obtain ⟨ζ, h1, h2, h3⟩ := voG_dir h h'
    have h4 : HD P ζ := .ord ((isOrd_voN P R).mem h2.1)
    exact ⟨⟨ζ, h4⟩, h1, HM.le_iff.1 h2, HM.le_iff.1 h3⟩
  meets := fun D h => by
    obtain ⟨ξ, h1, h2⟩ := voG_meets hR hz D.2.isOD fun ξ hξ => by
      obtain ⟨η, h1, h2⟩ := h ⟨ξ, .ord ((isOrd_voN P R).mem hξ)⟩ (SetModel.coe_mem_coe.1 hξ)
      exact ⟨η, SetModel.coe_mem_coe.2 h1, HM.le_iff.2 h2⟩
    exact ⟨⟨ξ, D.2.mem h1⟩, SetModel.coe_mem_coe.1 h1, h2⟩

theorem mem_voGen {hR : IsOD P R} {hz : z ∈ R} {ξ : HM P} : ξ ∈ voGen hR hz ↔ (ξ : V) ∈ voG P R z := Iff.rfl

/-! ### Countability -/

/-- **Under AD the forcing notion is countable** if `R` is countable. -/
theorem AD.voN_mem_omega1 {κ : V} (h : AD V) (hκ : IsOmega1 κ) (hR : R ≼ᶜ omega) (P : V) : voN P R ∈ κ := by
  refine (hκ.2 _).2 ⟨isOrd_voN P R, (enN_leC (isOD_of_mem_voS P R)).trans ?_⟩
  obtain ⟨α, hα, h1⟩ := exists_leC_ord_of_isOD (isOD_of_mem_voS P R)
  exact h.countable_of_leC_ord ((leC_of_subset fun A hA => mem_power.2 (mem_voS.1 hA).1).trans ((power_leC hR).trans power_omega_leC_Rl)) hα h1

end Vopenka

/-! ### The reals of the degrees -/

section Degrees

variable {Y p q d i κ : V}

/-- The set of the reals of `H_d` is ordinal definable from `Y` and a sequence with the entry `d`. -/
theorem isOD_Rd_app (Y : V) (hi : i ∈ (omega : V)) : IsOD (opair Y p) (Rd Y (app p i)) :=
  .op₂ (F := fun _ Y d => Rd Y d) (by prove_up) (.of_opair_left (.self Y)) (.app (.of_opair_right (.self p)) (.ord (isOrd_of_mem_omega hi)))

/-- The set of the reals of `H_d` is ordinal definable from `Y` and `q ⌢ d`. -/
theorem isOD_Rd_snoc (hq : q ∈ FinSeq (𝔻 Y)) (hd : d ∈ 𝔻 Y) : IsOD (opair Y (snoc q d)) (Rd Y d) := by
  obtain ⟨k, hk, hq'⟩ := mem_FinSeq.1 hq
  have h := isOD_Rd_app (p := snoc q d) Y hk
  rwa [app_snoc_last hq' hd] at h

theorem Rd_ne_empty (hd : d ∈ 𝔻 Y) : Rd Y d ≠ ∅ := by
  obtain ⟨x, -, hx, -⟩ := exists_mem_of_mem_𝔻 hd
  exact nonempty_iff.2 ⟨x, subset_Rd hd x hx⟩

/-- **The forcing notion of the reals of `H_d` is countable** under AD. -/
theorem AD.voN_Rd_mem_omega1 (h : AD V) (hκ : IsOmega1 κ) (P Y d : V) : voN P (Rd Y d) ∈ κ := h.voN_mem_omega1 hκ (h.countable_Rd Y d) P

end Degrees

end SetModel
