module

public import UltimateL.Basic.SetTheory.RankAlgebra
public import UltimateL.Basic.Forcing.Closed
public import UltimateL.Basic.StationaryTower.Defs

/-!
# End-extensions of small elementary submodels

The algebra `𝒜 = (V_l, ∈, g, c)` consists of a rank-initial segment of the universe, a choice function `g`, in the role of a well-order,
and a constant `c` that codes the parameters. The poset `𝕏(𝒜)` (`xP`, `xR`) consists of the elementary submodels of `𝒜` of size less than
`κ`, ordered by end-extension: `Y ≤ X` when `X ⊆ Y` and `X ∩ V_{δ(X)} = Y ∩ V_{δ(X)}`, where `δ(X) = sup (X ∩ δ)`. It is
`κ`-directed-closed (`dirClosed_xR`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The supremum of the ordinals of `X` below `δ`. -/
noncomputable def dl (δ X : V) : V := sUnion (X ∩ δ)

@[defn] protected theorem DT.dl {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => dl (f c) (g c) := by unfold SetModel.dl; prove_def

/-- `Y` is an end-extension of `X`. -/
def EndExt (δ Y X : V) : Prop := X ⊆ Y ∧ X ∩ Vs (dl δ X) = Y ∩ Vs (dl δ X)

@[defn] protected theorem DP.endExt {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => EndExt (f c) (g c) (h c) := by unfold EndExt; prove_def

theorem isOrd_dl {δ : V} (hδ : IsOrd δ) (X : V) : IsOrd (dl δ X) :=
  isOrd_sUnion fun _ hα => hδ.mem (mem_inter.1 hα).2

theorem dl_mono {δ X Y : V} (h : X ⊆ Y) : dl δ X ⊆ dl δ Y := fun z hz => by
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  obtain ⟨h1, h2⟩ := mem_inter.1 hy
  exact mem_sUnion.2 ⟨y, mem_inter.2 ⟨h y h1, h2⟩, hz⟩

theorem dl_subset {δ : V} (hδ : IsOrd δ) (X : V) : dl δ X ⊆ δ := fun z hz => by
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  exact hδ.trans hz (mem_inter.1 hy).2

/-- The supremum of a small set of ordinals below a regular cardinal. -/
theorem dl_mem {δ X : V} (hδ : SmallCard δ) (hX : SizeLt X δ) : dl δ X ∈ δ := by
  obtain ⟨β, hβ, h⟩ := hδ.bounded (F := fun x => x) (SmallCard.subset (fun z hz => (mem_inter.1 hz).1) hX : SizeLt (X ∩ δ) δ)
    (.var 0) fun x hx => (mem_inter.1 hx).2
  refine (isOrd_dl hδ.isOrd X).mem_of_subset_of_mem hδ.isOrd (fun z hz => ?_) hβ
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  exact (hδ.isOrd.mem hβ).trans hz (h y hy)

namespace EndExt

variable {δ X Y Z : V}

theorem refl (δ X : V) : EndExt δ X X := ⟨Subset.refl _, rfl⟩

theorem mem_iff (h : EndExt δ Y X) {z : V} (hz : z ∈ Vs (dl δ X)) : z ∈ X ↔ z ∈ Y := by
  have : z ∈ X ∩ Vs (dl δ X) ↔ z ∈ Y ∩ Vs (dl δ X) := by rw [h.2]
  simpa [mem_inter, hz] using this

theorem of_mem (h : X ⊆ Y) (h' : ∀ z, z ∈ Y → z ∈ Vs (dl δ X) → z ∈ X) : EndExt δ Y X :=
  ⟨h, ext fun z => by
    simp only [mem_inter]; exact ⟨fun hz => ⟨h z hz.1, hz.2⟩, fun hz => ⟨h' z hz.1 hz.2, hz.2⟩⟩⟩

theorem trans (hδ : IsOrd δ) (h : EndExt δ Z Y) (h' : EndExt δ Y X) : EndExt δ Z X :=
  of_mem (Subset.trans h'.1 h.1) fun z hz hzV => (h'.mem_iff hzV).2 ((h.mem_iff (Vs_mono (isOrd_dl hδ X)
    (isOrd_dl hδ Y) (dl_mono h'.1) z hzV)).2 hz)

/-- An end-extension does not change the trace on the union of a set of small rank. -/
theorem inter_sUnion (hδ : IsOrd δ) (h : EndExt δ Y X) {b : V} (hb : b ∈ Vs (dl δ X)) : Y ∩ sUnion b = X ∩ sUnion b := ext fun z => by
  simp only [mem_inter]
  refine and_congr_left fun hz => (h.mem_iff ?_).symm
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  have h2 := isTrans_Vs (isOrd_dl hδ X)
  exact h2 y (h2 b hb y hy) z hz

end EndExt

/-- The conditions of `𝕏(𝒜)`: the elementary submodels of size less than `κ`. -/
noncomputable def xP (κ B g c : V) : V := sep (power B) fun X => IsElem B g c X ∧ SizeLt X κ

/-- The order of `𝕏(𝒜)`: end-extension. -/
noncomputable def xR (δ P : V) : V := sep (prod P P) fun z => ∃ Y, ∃ X, z = opair Y X ∧ EndExt δ Y X

@[defn] protected theorem DT.xP {k b g c : (Fin n → V) → V} (hk : DT k) (hb : DT b) (hg : DT g) (hc : DT c) :
    DT fun d => xP (k d) (b d) (g d) (c d) := by unfold SetModel.xP; prove_def

@[defn] protected theorem DT.xR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun d => xR (f d) (g d) := by unfold SetModel.xR; prove_def

variable {δ κ B g c X Y : V}

theorem mem_xP : X ∈ xP κ B g c ↔ IsElem B g c X ∧ SizeLt X κ := by
  rw [xP, mem_sep, mem_power]; exact and_iff_right_of_imp fun h => h.1.1

theorem le_xR {P : V} : Le P (xR δ P) Y X ↔ Y ∈ P ∧ X ∈ P ∧ EndExt δ Y X := by
  rw [Le, xR, mem_sep]
  constructor
  · rintro ⟨h1, h2, -, Y', X', h, h3⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, opair_mem_prod.2 ⟨h1, h2⟩, Y, X, rfl, h3⟩

theorem isPoset_xR (hδ : IsOrd δ) {P : V} (h : ∃ p, p ∈ P) : IsPoset P (xR δ P) :=
  ⟨h, fun p hp => le_xR.2 ⟨hp, hp, .refl δ p⟩, fun p q r h1 h2 => by
    obtain ⟨h3, -, h4⟩ := le_xR.1 h1
    obtain ⟨-, h5, h6⟩ := le_xR.1 h2
    exact le_xR.2 ⟨h3, h5, h4.trans hδ h6⟩⟩

/-- The union of a directed set of elementary submodels is an elementary submodel. -/
theorem isElem_sUnion {D : V} (h0 : ∃ X, X ∈ D) (h : ∀ X, X ∈ D → IsElem B g c X)
    (hd : ∀ X Y, X ∈ D → Y ∈ D → ∃ Z, Z ∈ D ∧ X ⊆ Z ∧ Y ⊆ Z) : IsElem B g c (sUnion D) := by
  refine ⟨fun z hz => ?_, ?_, fun x y hx hy => ?_, fun f hf x hx => ?_⟩
  · obtain ⟨X, hX, hz⟩ := mem_sUnion.1 hz; exact (h X hX).1 z hz
  · obtain ⟨X, hX⟩ := h0
    obtain ⟨x, hx⟩ := (h X hX).2.1
    exact ⟨x, mem_sUnion.2 ⟨X, hX, hx⟩⟩
  · obtain ⟨X, hX, hx⟩ := mem_sUnion.1 hx
    obtain ⟨Y, hY, hy⟩ := mem_sUnion.1 hy
    obtain ⟨Z, hZ, h1, h2⟩ := hd X Y hX hY
    exact mem_sUnion.2 ⟨Z, hZ, (h Z hZ).2.2.1 x y (h1 x hx) (h2 y hy)⟩
  · obtain ⟨X, hX, hx⟩ := mem_sUnion.1 hx
    exact mem_sUnion.2 ⟨X, hX, (h X hX).2.2.2 f hf x hx⟩

end ZF

section ZFC

variable [IsZFC V]

section

variable {δ κ B g c X Y : V}

theorem exists_mem_xP (hκ : SmallCard κ) (hB : IsAlg B g c) : ∃ p, p ∈ xP κ B g c :=
  ⟨Hull B g c (upair c c), mem_xP.2 ⟨isElem_Hull hB (fun z hz => by
    rw [mem_upair, or_self] at hz; exact hz ▸ hB.const_mem) ⟨c, by simp⟩, sizeLt_Hull hκ (hκ.singleton c)⟩⟩

/-- The poset `𝕏(𝒜)`. -/
noncomputable def xF (hδ : IsOrd δ) (hκ : SmallCard κ) (hB : IsAlg B g c) : ForcingNotion V :=
  ⟨xP κ B g c, xR δ (xP κ B g c), isPoset_xR hδ (exists_mem_xP hκ hB)⟩

/-- The poset `𝕏(𝒜)` is `κ`-directed-closed: the union of a directed set of fewer than
`κ` conditions is a lower bound. -/
theorem dirClosed_xR (hκ : SmallCard κ) : DirClosed κ (xP κ B g c) (xR δ (xP κ B g c)) := by
  rintro D ⟨h0, hDP, hd⟩ hD
  have hY : sUnion D ∈ xP κ B g c := mem_xP.2 ⟨isElem_sUnion h0 (fun X hX => (mem_xP.1 (hDP X hX)).1) fun X Y hX hY => by
    obtain ⟨Z, hZ, h1, h2⟩ := hd X Y hX hY
    exact ⟨Z, hZ, (le_xR.1 h1).2.2.1, (le_xR.1 h2).2.2.1⟩, hκ.sUnion hD fun X hX => (mem_xP.1 (hDP X hX)).2⟩
  refine ⟨sUnion D, hY, fun X hX => le_xR.2 ⟨hY, hDP X hX, .of_mem (fun z hz => mem_sUnion.2 ⟨X, hX, hz⟩)
    fun x hx hxV => ?_⟩⟩
  obtain ⟨Z, hZ, hx⟩ := mem_sUnion.1 hx
  obtain ⟨W, -, h1, h2⟩ := hd X Z hX hZ
  exact ((le_xR.1 h1).2.2.mem_iff hxV).2 ((le_xR.1 h2).2.2.1 x hx)

end

end ZFC

end SetModel
