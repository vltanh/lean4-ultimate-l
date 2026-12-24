module

public import UltimateL.Basic.SetTheory.DerivedMeasures
public import UltimateL.Basic.Determinacy.MeasureChoice

/-!
# Moderately complete measures

`IsModMeas κ D` says that `D` is a filter on the nonempty set `κ` of ordinals, that every member of `D` is cofinal in `κ`, and that every function from `κ` to an element of `κ` is constant on a
member of `D`. `IsModMeasIn v κ D` is the same statement about the subsets of `κ` and the functions that belong to `v`. It is a bounded formula in `(v, κ, D)` (`D0.isModMeasIn`), and it is
equivalent to `IsModMeas κ D` for `v = V_γ`, where `γ` is a limit ordinal above `κ` (`isModMeasIn_Vs`).

The critical point `κ` of a strong embedding `j` has such a filter: the sets `Z ⊆ κ` with `κ ∈ j(Z)` (`StrongEmb.isModMeas`). So the ordinals with such a filter are cofinal in each Woodin
cardinal (`IsWoodin.exists_isModMeas`).

## Reference

* A. Kanamori, *The Higher Infinite*, Section 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {n : ℕ}

/-- `D` is a filter on `κ` with cofinal members, for the subsets of `κ` in `v`, and each function in `v` from `κ` to an element of `κ` is constant on a member of `D`. -/
def IsModMeasIn (v κ D : V) : Prop :=
  ((∃ ζ, ζ ∈ κ) ∧ κ ∈ D) ∧ (∀ Z, Z ∈ D → ∀ x, x ∈ Z → x ∈ κ) ∧
    (∀ Z, Z ∈ D → ∀ Y, Y ∈ v → (∀ x, x ∈ Z → x ∈ Y) → (∀ x, x ∈ Y → x ∈ κ) → Y ∈ D) ∧
    (∀ Z, Z ∈ D → ∀ Y, Y ∈ D → ∃ T, T ∈ D ∧ (∀ x, x ∈ T → x ∈ Z) ∧ ∀ x, x ∈ T → x ∈ Y) ∧
    (∀ Z, Z ∈ D → ∀ ζ, ζ ∈ κ → ∃ ξ, ξ ∈ Z ∧ ζ ∈ ξ) ∧
    ∀ η, η ∈ κ → ∀ f, f ∈ v → IsFunc f κ η → ∃ Z, Z ∈ D ∧ ∃ i, i ∈ η ∧ ∀ ξ, ξ ∈ Z → opair ξ i ∈ f

@[defn] protected theorem DP.isModMeasIn {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsModMeasIn (f c) (g c) (h c) := by unfold SetModel.IsModMeasIn; prove_def

/-- `D` is a filter on `κ` with cofinal members, and each function from `κ` to an element of `κ` is constant on a member of `D`. -/
structure IsModMeas (κ D : V) : Prop where
  nonempty : ∃ ζ, ζ ∈ κ
  self_mem : κ ∈ D
  sub : ∀ Z, Z ∈ D → Z ⊆ κ
  up : ∀ Z, Z ∈ D → ∀ Y, Z ⊆ Y → Y ⊆ κ → Y ∈ D
  inter : ∀ Z, Z ∈ D → ∀ Y, Y ∈ D → ∃ T, T ∈ D ∧ T ⊆ Z ∧ T ⊆ Y
  cofinal : ∀ Z, Z ∈ D → ∀ ζ, ζ ∈ κ → ∃ ξ, ξ ∈ Z ∧ ζ ∈ ξ
  const : ∀ η, η ∈ κ → ∀ f, IsFunc f κ η → ∃ Z, Z ∈ D ∧ ∃ i, i ∈ η ∧ ∀ ξ, ξ ∈ Z → app f ξ = i

theorem isModMeas_iff {κ D : V} : IsModMeas κ D ↔ ((∃ ζ, ζ ∈ κ) ∧ κ ∈ D) ∧ (∀ Z, Z ∈ D → Z ⊆ κ) ∧ (∀ Z, Z ∈ D → ∀ Y, Z ⊆ Y → Y ⊆ κ → Y ∈ D) ∧
    (∀ Z, Z ∈ D → ∀ Y, Y ∈ D → ∃ T, T ∈ D ∧ T ⊆ Z ∧ T ⊆ Y) ∧ (∀ Z, Z ∈ D → ∀ ζ, ζ ∈ κ → ∃ ξ, ξ ∈ Z ∧ ζ ∈ ξ) ∧
    ∀ η, η ∈ κ → ∀ f, IsFunc f κ η → ∃ Z, Z ∈ D ∧ ∃ i, i ∈ η ∧ ∀ ξ, ξ ∈ Z → app f ξ = i :=
  ⟨fun h => ⟨⟨h.1, h.2⟩, h.3, h.4, h.5, h.6, h.7⟩, fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

@[defn] protected theorem DP.isModMeas {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsModMeas (f c) (g c) := by
  simp only [isModMeas_iff]; prove_def

/-- `κ` is a limit ordinal if it is an ordinal with such a filter. -/
theorem IsModMeas.isLim {κ D : V} (h : IsModMeas κ D) (hκ : IsOrd κ) : IsLim κ := by
  refine ⟨hκ, h.nonempty, fun ζ hζ => ?_⟩
  obtain ⟨ξ, hξ, h1⟩ := h.cofinal κ h.self_mem ζ hζ
  refine (hκ.mem hζ).succ.mem_of_subset_of_mem hκ (fun z hz => ?_) hξ
  rcases mem_succ.1 hz with hz | rfl
  · exact (hκ.mem hξ).1 ζ h1 z hz
  · exact h1

theorem IsModMeas.nonempty_of_mem {κ D Z : V} (h : IsModMeas κ D) (hZ : Z ∈ D) : ∃ ξ, ξ ∈ Z :=
  let ⟨ζ, hζ⟩ := h.nonempty; let ⟨ξ, hξ, _⟩ := h.cofinal Z hZ ζ hζ; ⟨ξ, hξ⟩

/-- For the subsets and functions in `V_γ`, where `γ` is a limit ordinal above `κ`, the two notions agree. -/
theorem isModMeasIn_Vs {γ κ D : V} (hγ : IsLim γ) (hκ : κ ∈ γ) : IsModMeasIn (Vs γ) κ D ↔ IsModMeas κ D := by
  have hκV : κ ∈ Vs γ := ord_mem_Vs hγ hκ
  have hf : ∀ {η f : V}, η ∈ κ → IsFunc f κ η → f ∈ Vs γ := fun hη hf =>
    isTrans_mem_Vs hγ hf.1 (prod_mem_Vs hγ hκV (ord_mem_Vs hγ (hγ.1.trans hη hκ)))
  have hc : ∀ {η f Z i : V}, IsFunc f κ η → Z ⊆ κ → ((∀ ξ, ξ ∈ Z → opair ξ i ∈ f) ↔ ∀ ξ, ξ ∈ Z → app f ξ = i) := fun hf hZ =>
    forall_congr' fun ξ => imp_congr_right fun hξ => (hf.opair_mem_iff (hZ ξ hξ)).trans eq_comm
  rw [isModMeas_iff]
  refine and_congr_right fun _ => and_congr_right fun h1 => and_congr ?_ (and_congr_right fun _ => and_congr_right fun _ => ?_)
  · exact ⟨fun h Z hZ Y h2 h3 => h Z hZ Y (isTrans_mem_Vs hγ h3 hκV) h2 h3, fun h Z hZ Y _ h2 h3 => h Z hZ Y h2 h3⟩
  · constructor
    · intro h η hη f hf'
      obtain ⟨Z, hZ, i, hi, h2⟩ := h η hη f (hf hη hf') hf'
      exact ⟨Z, hZ, i, hi, (hc hf' (h1 Z hZ)).1 h2⟩
    · intro h η hη f _ hf'
      obtain ⟨Z, hZ, i, hi, h2⟩ := h η hη f hf'
      exact ⟨Z, hZ, i, hi, (hc hf' (h1 Z hZ)).2 h2⟩

/-- The filter that a strong embedding `j` generates on its critical point: the sets `Z ⊆ κ` with `κ ∈ j(Z)`. -/
theorem StrongEmb.isModMeas {A κ l μ N j : V} (h : StrongEmb A κ l μ N j) : IsModMeas κ (der j κ κ) := by
  have := h.isZT
  have hκO := h.lim.1
  have hsub : κ ⊆ Vs κ := fun ζ hζ => ord_mem_Vs h.lim hζ
  have hκV : κ ∈ app j (Vs κ) := (h.emb.subset_iff h.isTrans_Vs h.trans (h.mem_of_subset hsub) h.Vsκ_mem).2 hsub κ h.crit.2
  have hU := h.isCM_der hκV
  have hD : ∀ Z, Z ∈ der j κ κ ↔ Z ⊆ κ ∧ Z ∈ der j (Vs κ) κ := fun Z => by
    rw [mem_der, mem_der]
    exact ⟨fun h1 => ⟨h1.1, Subset.trans h1.1 hsub, h1.2⟩, fun h1 => ⟨h1.1, h1.2.2⟩⟩
  have h0 : κ ∈ der j κ κ := mem_der.2 ⟨Subset.refl _, h.crit.2⟩
  refine ⟨h.lim.2.1, h0, fun Z hZ => (mem_der.1 hZ).1, fun Z hZ Y h1 h2 => ?_, fun Z hZ Y hY => ?_, fun Z hZ ζ hζ => ?_, fun η hη f hf => ?_⟩
  · exact (hD Y).2 ⟨h2, hU.up Z Y ((hD Z).1 hZ).2 h1 (Subset.trans h2 hsub)⟩
  · refine ⟨Z ∩ Y, (hD _).2 ⟨fun x hx => (mem_der.1 hZ).1 x (mem_inter.1 hx).1, ?_⟩, fun x hx => (mem_inter.1 hx).1, fun x hx => (mem_inter.1 hx).2⟩
    exact hU.inter_mem h.lim h.omega_mem ((hD Z).1 hZ).2 ((hD Y).1 hY).2
  · by_contra hcon
    push Not at hcon
    have hs := h.lim.2.2 ζ hζ
    have hsV : succ ζ ∈ Vs κ := ord_mem_Vs h.lim hs
    have h1 : Z ⊆ succ ζ := fun ξ hξ => ((hκO.mem ((mem_der.1 hZ).1 ξ hξ)).mem_succ_iff (hκO.mem hζ)).2
      (((hκO.mem hζ).not_mem_iff (hκO.mem ((mem_der.1 hZ).1 ξ hξ))).1 (hcon ξ hξ))
    have h2 := (h.emb.subset_iff h.isTrans_Vs h.trans (h.mem_of_subset (Subset.trans (mem_der.1 hZ).1 hsub)) (h.mem_of_mem hsV)).2 h1 κ (mem_der.1 hZ).2
    rw [h.app_eq_self hsV] at h2
    exact mem_irrefl κ (hκO.trans h2 hs)
  · obtain ⟨d, hd, X, hX, h1⟩ := hU.exists_const (ord_mem_Vs h.lim hη) ((hD κ).1 h0).2 hf
    exact ⟨X, (hD X).2 ⟨fun ξ hξ => (h1 ξ hξ).1, hX⟩, d, hd, fun ξ hξ => (h1 ξ hξ).2.symm⟩

/-- Below a cardinal with the strong embeddings of a Woodin cardinal, the ordinals with a moderately complete measure are cofinal. -/
theorem HasStrongEmb.exists_isModMeas {δ α : V} (hδ : HasStrongEmb δ) (hα : α ∈ δ) : ∃ κ, κ ∈ δ ∧ α ∈ κ ∧ ∃ D, IsModMeas κ D := by
  obtain ⟨κ, hκ, h1, h2⟩ := hδ.2 ∅ α hα
  obtain ⟨μ, N, j, h⟩ := h2 α hα
  exact ⟨κ, hκ, h1, _, h.isModMeas⟩

end ZF

theorem D0.nonempty {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) : D0 fun A c => ∃ x, x ∈ f A c :=
  (D0.isEmpty hf).not.congr fun _ _ => by simp

/-- One bounded formula says that `D` is a moderately complete measure on `κ` for the sets in `v`. -/
theorem D0.isModMeasIn {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : Vr f) (hg : Vr g) (hh : Vr h) :
    D0 fun A c => IsModMeasIn (f A c) (g A c) (h A c) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  obtain ⟨k, hk⟩ := hh
  refine D0.congr (P := fun A c => IsModMeasIn (c i) (c j) (c k)) ?_ fun A c => by rw [hi, hj, hk]
  unfold IsModMeasIn
  refine .and (.and (D0.nonempty ⟨_, fun _ _ => rfl⟩) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)) (.and ?_ (.and ?_ (.and ?_ (.and ?_ ?_))))
  iterate 4 · prove_d0
  refine .ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩ (.imp (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ?_))
  exact .bex ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩ (.opairMem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))

@[defnu] protected theorem UP.isModMeas {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A c => IsModMeas (f A c) (g A c) := UP.congr (by prove_up) fun _ _ => isModMeas_iff

/-- Below a Woodin cardinal the ordinals with a moderately complete measure are cofinal. -/
theorem IsWoodin.exists_isModMeas [IsZFC V] {δ α : V} (hδ : IsWoodin δ) (hα : α ∈ δ) : ∃ κ, κ ∈ δ ∧ α ∈ κ ∧ ∃ D, IsModMeas κ D :=
  hδ.hasStrongEmb.exists_isModMeas hα

end SetModel
