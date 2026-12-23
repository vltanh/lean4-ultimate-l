module

public import UltimateL.Basic.SetTheory.Skolem
public import UltimateL.Basic.Forcing.Closed
public import UltimateL.Basic.StationaryTower.Defs

/-!
# The poset of small elementary submodels

Section 2.2 of the paper. The algebra `𝒜 = (V_l, ∈, g, c)` consists of a rank-initial segment of the universe, a choice
function `g`, in the role of the well-order `⊲`, and a constant `c` that codes the parameters. The poset `𝕏(𝒜)`
(`xP`, `xR`) consists of the elementary submodels of `𝒜` of size less than `κ`, ordered by end-extension: `Y ≤ X`
when `X ⊆ Y` and `X ∩ V_{δ(X)} = Y ∩ V_{δ(X)}`, where `δ(X) = sup (X ∩ δ)`. Here `κ` is `δ` for the full tower and `ω₁`
for the countable one.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-! ### Closure of elementary submodels of rank-initial segments -/

theorem sUnion_mem_Vs {l x : V} (hl : IsLim l) (hx : x ∈ Vs l) : sUnion x ∈ Vs l := by
  refine (mem_Vs hl.1).2 ((isOrd_rk _).mem_of_subset_of_mem hl.1 (rk_subset (isOrd_rk x) fun z hz => ?_)
    ((mem_Vs hl.1).1 hx))
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  exact (isOrd_rk x).trans (rk_mem hz) (rk_mem hy)

theorem mem_app {f x z : V} : z ∈ app f x ↔ ∃ y, opair x y ∈ f ∧ z ∈ y := by
  rw [app, mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩; exact ⟨y, ((mem_sep).1 hy).2, hz⟩
  · rintro ⟨y, hy, hz⟩; exact ⟨y, (mem_sep).2 ⟨mem_ran.2 ⟨x, hy⟩, hy⟩, hz⟩

theorem app_mem_Vs {l f x : V} (hl : IsLim l) (hf : f ∈ Vs l) : app f x ∈ Vs l :=
  isTrans_mem_Vs hl (fun z hz => by
    obtain ⟨y, hy, hz⟩ := mem_app.1 hz
    exact mem_sUnion.2 ⟨y, mem_sUnion_sUnion_right hy, hz⟩) (sUnion_mem_Vs hl (sUnion_mem_Vs hl (sUnion_mem_Vs hl hf)))

section Alg

variable {l g c : V} (hl : IsLim l) (hB : IsAlg (Vs l) g c) {F G : V → V}

include hl hB

theorem SkF.succ (hF : SkF (Vs l) g c F) : SkF (Vs l) g c fun x => SetModel.succ (F x) := by
  have key : SkF (Vs l) g c SetModel.succ := by
    refine SkF.of_graph hB (fun x hx => union_mem_Vs hl hx (upair_mem_Vs hl hx hx)) ?_
    refine (by prove_sk : SkP (Vs l) g c fun z => ∀ w, w ∈ Vs l → (w ∈ psnd z ↔ w ∈ pfst z ∨ w = pfst z)).congr
      fun z hz => ⟨fun h w _ => by rw [h, mem_succ], fun h => ext fun w => ?_⟩
    by_cases hw : w ∈ Vs l
    · rw [h w hw, mem_succ]
    · refine iff_of_false (fun h' => hw (hB.trans _ (hB.psnd_mem hz) w h')) fun h' => hw ?_
      rcases mem_succ.1 h' with h' | rfl
      · exact hB.trans _ (hB.pfst_mem hz) w h'
      · exact hB.pfst_mem hz
  exact key.comp hB hF

theorem SkF.app₂ (hF : SkF (Vs l) g c F) (hG : SkF (Vs l) g c G) :
    SkF (Vs l) g c fun x => SetModel.app (F x) (G x) := by
  have key : SkF (Vs l) g c fun p => SetModel.app (pfst p) (psnd p) := by
    refine SkF.of_graph hB (fun x hx => app_mem_Vs hl (hB.pfst_mem hx)) ?_
    refine (by prove_sk : SkP (Vs l) g c fun z => ∀ w, w ∈ Vs l → (w ∈ psnd z ↔ ∃ y, y ∈ Vs l ∧
      (opair (psnd (pfst z)) y ∈ pfst (pfst z) ∧ w ∈ y))).congr fun z hz => ?_
    have h1 : ∀ w, w ∈ SetModel.app (pfst (pfst z)) (psnd (pfst z)) ↔ ∃ y, y ∈ Vs l ∧
        (opair (psnd (pfst z)) y ∈ pfst (pfst z) ∧ w ∈ y) := fun w => by
      rw [mem_app]
      refine exists_congr fun y => ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      exact hB.trans _ (sUnion_mem_Vs hl (sUnion_mem_Vs hl (hB.pfst_mem (hB.pfst_mem hz)))) y
        (mem_sUnion_sUnion_right h.1)
    refine ⟨fun h w _ => by rw [h, h1], fun h => ext fun w => ?_⟩
    by_cases hw : w ∈ Vs l
    · rw [h w hw, h1]
    · exact iff_of_false (fun h' => hw (hB.trans _ (hB.psnd_mem hz) w h'))
        fun h' => hw (hB.trans _ (app_mem_Vs hl (hB.pfst_mem (hB.pfst_mem hz))) w h')
  simpa using key.comp hB (hF.pair hG)

theorem SkClosed.succ_mem {X : V → Prop} (hX : SkClosed (Vs l) g c X) {x : V} (hx : X x) : X (SetModel.succ x) :=
  hX.skF (SkF.succ hl hB .id) hx

theorem SkClosed.app_mem {X : V → Prop} (hX : SkClosed (Vs l) g c X) {f x : V} (hf : X f) (hx : X x) :
    X (SetModel.app f x) := by
  simpa using hX.skF (SkF.app₂ hl hB (SkF.fst hB .id) (SkF.snd hB .id)) (hX.opair f x hf hx)

end Alg

end SetModel

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- The supremum of the ordinals of `X` below `δ`. -/
noncomputable def dl (δ X : V) : V := sUnion (X ∩ δ)

@[defn] protected theorem DT.dl {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => dl (f c) (g c) := by unfold UltimateL.dl; prove_def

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

end EndExt

/-- The conditions of `𝕏(𝒜)`: the elementary submodels of size less than `κ`. -/
noncomputable def xP (κ B g c : V) : V := sep (power B) fun X => IsElem B g c X ∧ SizeLt X κ

/-- The order of `𝕏(𝒜)`: end-extension. -/
noncomputable def xR (δ P : V) : V := sep (prod P P) fun z => ∃ Y, ∃ X, z = opair Y X ∧ EndExt δ Y X

@[defn] protected theorem DT.xP {k b g c : (Fin n → V) → V} (hk : DT k) (hb : DT b) (hg : DT g) (hc : DT c) :
    DT fun d => xP (k d) (b d) (g d) (c d) := by unfold UltimateL.xP; prove_def

@[defn] protected theorem DT.xR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun d => xR (f d) (g d) := by unfold UltimateL.xR; prove_def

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

theorem exists_mem_xP (hκ : SmallCard κ) (hB : IsAlg B g c) : ∃ p, p ∈ xP κ B g c :=
  ⟨Hull B g c (upair c c), mem_xP.2 ⟨isElem_Hull hB (fun z hz => by
    rw [mem_upair, or_self] at hz; exact hz ▸ hB.const_mem) ⟨c, by simp⟩, sizeLt_Hull hκ (hκ.singleton c)⟩⟩

/-- The poset `𝕏(𝒜)`. -/
noncomputable def xF (hδ : IsOrd δ) (hκ : SmallCard κ) (hB : IsAlg B g c) : ForcingNotion V :=
  ⟨xP κ B g c, xR δ (xP κ B g c), isPoset_xR hδ (exists_mem_xP hκ hB)⟩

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

/-- **Lemma** (`lemma:closure`). The poset `𝕏(𝒜)` is `κ`-directed-closed: the union of a directed set of fewer than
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

end UltimateL
