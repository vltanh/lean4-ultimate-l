module

public import UltimateL.Basic.Forcing.Iteration
public import UltimateL.Basic.Forcing.SymmetricCollapse
public import UltimateL.Basic.StationaryTower.SmallTowers
public import UltimateL.Basic.StationaryTower.WellFounded

/-!
# The countable tower and the Levy collapse

Let `δ` be a limit of Woodin cardinals that is itself a Woodin cardinal, and let `J` be generic for the countable tower `ℚ_{<δ}`. Every sequence `ω → V` of `V[J]` belongs to
an extension of `V` by a forcing notion in `V_δ` (`Generic.caught`), and `δ` is `ω₁` in `V[J]`. So in a further generic extension of `V[J]` there is a `V`-generic filter `H` on
`Col(ω, <δ)` such that `V[H]` and `V[J]` have the same `ω`-sequences of elements of `V` (`Generic.exists_levyCol`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

namespace Generic

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ : V} {hl : IsLim δ} (J : Generic (towerQ δ hl))

theorem caught (hδ : HasStrongEmb δ) (hsup : ∀ ρ, ρ ∈ δ → ∃ η, η ∈ δ ∧ ρ ∈ η ∧ HasStrongEmb η) : J.chkEmb.Caught δ := fun F hF hFv => by
  obtain ⟨η, hη, hηδ, -, k, g, hgV, hg, y, hy⟩ := J.exists_mem_restrict hδ hsup hF hFv (empty_mem_lim hl)
  obtain ⟨a, rfl⟩ := k.val_surjective y
  refine ⟨towerQ η hη, isTrans_mem_Vs hl (fun p hp => (mem_condQ.1 hp).1) (Vs_mem_Vs hl hηδ), k, g, fun x => ⟨fun hx => ?_, ?_⟩, a, hy.symm⟩
  · obtain ⟨q, rfl⟩ := hgV x hx; exact ⟨q, (hg q).1 hx, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact (hg q).2 hq

/-- **The countable tower and the Levy collapse.** There is a `V`-generic filter `H` on `Col(ω, <δ)`, in a generic extension of `V[J]`, that contains a given condition and such that `V[H]` and
`V[J]` have the same `ω`-sequences of elements of `V`. -/
theorem exists_levyCol (hδ : HasStrongEmb δ) (hsup : ∀ ρ, ρ ∈ δ → ∃ η, η ∈ δ ∧ ρ ∈ η ∧ HasStrongEmb η) {p : V} (hp : p ∈ colP δ) :
    ∃ (ℍ : ForcingNotion J.Ext) (K : Generic ℍ) (H : Generic (levyCol δ)) (E : EndEmb H.Ext K.Ext), p ∈ H ∧ (∀ x, E (H.chkEmb x) = K.chkEmb (J.chkEmb x)) ∧
      (∀ y : J.Ext, IsFn y omega → (∀ n, n ∈ (omega : J.Ext) → ∃ v, app y n = J.chkEmb v) → ∃ y', E y' = K.chkEmb y) ∧
        ∀ y : H.Ext, IsFn y omega → (∀ n, n ∈ (omega : H.Ext) → ∃ v, app y n = H.chkEmb v) → ∃ y', K.chkEmb y' = E y := by
  obtain ⟨ℍ, K, H, E, h1, h2, h3, h4⟩ := (J.caught hδ hsup).exists_symmetric hδ.1 (isOmega1_chk hδ J)
    (fun a ha => let ⟨b, hb⟩ := J.exists_eq_chk_of_isOrd ha; ⟨b, hb.symm⟩) hp
  exact ⟨ℍ, K, H, E, h1, h2, h3, fun y hy hv => let ⟨y', h⟩ := h4 y hy hv; ⟨y', h.symm⟩⟩

end Generic

end SetModel
