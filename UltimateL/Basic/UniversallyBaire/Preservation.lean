module

public import UltimateL.Basic.UniversallyBaire.OfTrees
public import UltimateL.Basic.Forcing.Iteration
public import UltimateL.Basic.Forcing.Distributive

/-!
# Preservation of universally Baire sets

A forcing notion that adds no reals preserves universally Baire sets (`IsUB.chkEmb`). For a forcing notion `𝕊` of the
extension `V[G]`, the trees of `V` for the two-step iteration complement the set for `𝕊` in `V[G]`.
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-- The reals of `V[G]` are in `V`. -/
def Generic.NoNewReals {ℚ : ForcingNotion V} (G : Generic ℚ) : Prop :=
  ∀ x : G.Ext, IsFunc x omega omega → ∃ x₀, x = G.chkEmb x₀

end ZF

section ZFC

variable [IsZFC V]

/-- Without new reals, the projection of a tree of `V` does not change. This is the first claim in the proof of Lemma 3.3. -/
theorem Generic.NoNewReals.map_proj {ℚ : ForcingNotion V} {G : Generic ℚ} (hG : G.NoNewReals) {T Y : V} (hT : IsTreeOn T Y) :
    G.chkEmb (proj T Y) = proj (G.chkEmb T) (G.chkEmb Y) := G.chkEmb.eq_of fun x => by
  constructor
  · intro hx
    obtain ⟨x₀, rfl⟩ := hG x (mem_proj.1 hx).1
    exact ⟨x₀, (G.chkEmb.mem_proj_iff hT).1 hx, rfl⟩
  · rintro ⟨x₀, hx, rfl⟩
    exact (G.chkEmb.mem_proj_iff hT).2 hx

/-- **Lemma 3.3** (`lemma:preservation`). A forcing notion that adds no reals preserves universally Baire sets. The second claim of the paper's proof, that the
trees for the iteration project to complements in the extension, is the last part of this proof.

Departure from the paper: the paper assumes that the weakest condition forces the name of the second forcing notion to be a forcing notion. Here the
iteration is taken below a condition that forces this, and `V[G][H]` is embedded in the extension by the iteration instead of being identified with it
(`Generic.exists_iteration`). -/
theorem IsUB.chkEmb [Countable V] {A : V} (hA : IsUB A) {ℚ : ForcingNotion V} {G : Generic ℚ} (hG : G.NoNewReals) :
    IsUB (G.chkEmb A) := by
  let i := G.chkEmb
  have hAR : i A ⊆ Rl G.Ext := fun x hx => by
    obtain ⟨x, hx', rfl⟩ := i.mem_map.1 hx
    exact mem_Rl.2 (i.isReal_iff.2 (mem_Rl.1 (hA.1 x hx')))
  refine (isUB_iff_isCompl hAR).2 fun 𝕊 => ?_
  -- the trees for the two-step iteration
  obtain ⟨ℙ, hℙ⟩ := G.exists_iteration 𝕊
  obtain ⟨T₀, T₁, α, hT⟩ := (isUB_iff_isCompl hA.1).1 hA ℙ
  have h0 : proj (i T₀) (i α) = i A := by rw [← hG.map_proj hT.tree₀, hT.proj₀]
  have h1 : proj (i T₁) (i α) = Rl G.Ext \ i A := by
    rw [← hG.map_proj hT.tree₁, hT.proj₁]
    refine i.eq_of fun x => ⟨fun hx => ?_, ?_⟩
    · obtain ⟨hx, hxA⟩ := mem_sdiff.1 hx
      obtain ⟨x, rfl⟩ := hG x (mem_Rl.1 hx)
      exact ⟨x, mem_sdiff.2 ⟨mem_Rl.2 (i.isReal_iff.1 (mem_Rl.1 hx)), fun h => hxA (i.mem_iff.2 h)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx, hxA⟩ := mem_sdiff.1 hx
      exact mem_sdiff.2 ⟨mem_Rl.2 (i.isReal_iff.2 (mem_Rl.1 hx)), fun h => hxA (i.mem_iff.1 h)⟩
  refine ⟨i T₀, i T₁, i α, i.isOrd_iff.2 hT.isOrd, i.isTreeOn hT.tree₀, i.isTreeOn hT.tree₁, h0, h1, fun H => ?_⟩
  have ht₀ := i.isTreeOn hT.tree₀
  have ht₁ := i.isTreeOn hT.tree₁
  refine SetModel.ext fun x => ⟨fun hx => mem_sdiff.2 ⟨mem_Rl.2 (mem_proj.1 hx).1, fun h => ?_⟩, fun hx => ?_⟩
  · -- the projections are disjoint
    obtain ⟨y, hy, hy'⟩ := (H.chkEmb.disjoint_proj ht₀ ht₁).1 ⟨x, hx, h⟩
    rw [h0] at hy; rw [h1] at hy'
    exact (mem_sdiff.1 hy').2 hy
  · -- the projections cover the reals
    obtain ⟨hx, hxT⟩ := mem_sdiff.1 hx
    obtain ⟨K, E, hE⟩ := hℙ H
    have hx' := E.isReal_iff.2 (mem_Rl.1 hx)
    have h2 := hT.generic K
    rw [← hE T₀, ← hE T₁, ← hE α] at h2
    refine (E.mem_proj_iff (H.chkEmb.isTreeOn ht₀)).1 ?_
    rw [h2]
    exact mem_sdiff.2 ⟨mem_Rl.2 hx', fun h => hxT ((E.mem_proj_iff (H.chkEmb.isTreeOn ht₁)).1 h)⟩

end ZFC

end SetModel
