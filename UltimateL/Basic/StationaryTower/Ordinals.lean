module

public import UltimateL.Basic.Forcing.Ordinals
public import UltimateL.Basic.StationaryTower.InternalCollapse

/-!
# The ordinals of the generic ultrapower of a stationary tower

`J` is a generic filter on a stationary tower and `π` the collapse of its ultrapower onto `M ⊆ V[J]`. The model `M` contains all
ordinals of `V[J]` (`Generic.IsCollapse.exists_eq_of_isOrd`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

namespace Generic

variable {δ : V} {ℙ : ForcingNotion V} {hℙ : IsTower δ ℙ} {J : Generic ℙ} {π : (J.uf hℙ).Ult → J.Ext}

/-- The weakest condition belongs to every generic filter on a tower. -/
theorem one_mem_of_isTower (hℙ : IsTower δ ℙ) (J : Generic ℙ) : (upair ∅ ∅ : V) ∈ J := by
  obtain ⟨p, hp⟩ := J.exists_mem
  have hs : sUnion (upair ∅ ∅ : V) = ∅ := SetModel.ext fun z => by simp
  have hpr : Pr p (upair ∅ ∅) := ⟨by rw [hs]; exact fun z hz => (notMem_empty z hz).elim, fun x _ => by
    rw [hs]; simp [show x ∩ (∅ : V) = ∅ from SetModel.ext fun z => by simp]⟩
  have hpP := J.mem_P hp
  refine J.up hp ?_
  cases hℙ with
  | full h => exact le_towerRel.2 ⟨hpP, mem_condP.2 ⟨one_mem_Vs h, isStat_one⟩, hpr⟩
  | countable h => exact le_towerRel.2 ⟨hpP, mem_condQ.2 ⟨one_mem_Vs h, isStat_one, fun x hx => by
      rw [mem_upair, or_self] at hx; exact hx ▸ leC_of_subset fun z hz => (notMem_empty z hz).elim⟩, hpr⟩

/-- The collapse of the generic ultrapower, as an embedding onto an initial segment. -/
def IsCollapse.emb (hπ : J.IsCollapse hℙ π) : EndEmb (J.uf hℙ).Ult J.Ext where
  toFun := π
  mem_iff' := hπ.mem_iff
  inj x y h := SetModel.ext fun z => by rw [← hπ.mem_iff, ← hπ.mem_iff z y, h]
  exists_eq' x u hu := hπ.trans x u hu

@[simp] theorem IsCollapse.emb_apply (hπ : J.IsCollapse hℙ π) (x : (J.uf hℙ).Ult) : hπ.emb x = π x := rfl

/-- Every ordinal of `V` belongs to the collapse of the generic ultrapower. -/
theorem IsCollapse.exists_ord (hπ : J.IsCollapse hℙ π) {α : V} (hα : IsOrd α) : ∃ d, π d = J.chkEmb α := by
  have hone := one_mem_of_isTower hℙ J
  let c : V → (J.uf hℙ).Fnc := fun β => ⟨cstF β, upair ∅ ∅, hone, (isFunc_cstF (N := upair β β) (by simp)).isFn⟩
  have hcd : ∀ β, (c β).dm = upair ∅ ∅ := fun β => dom_cstF β
  have hcv : ∀ β {q x : V}, Pr q (c β).dm → x ∈ q → (c β).ev x = β := fun β q x hq hx => by
    have h1 : x ∩ sUnion (c β).dm = ∅ := by have := hq.2 x hx; rw [hcd] at this ⊢; simpa using this
    rw [TowerUF.Fnc.ev, h1]; exact app_cstF β
  let k : V → (J.uf hℙ).Ult := fun β => (J.uf hℙ).cls (c β)
  have hkm : ∀ {β γ}, β ∈ γ → k β ∈ k γ := fun {β γ} h => TowerUF.cls_mem.2 ⟨upair ∅ ∅, hone, by
    rw [hcd]; exact .refl _, by rw [hcd]; exact .refl _, fun x hx => by
      rwa [hcv β (by rw [hcd]; exact .refl _) hx, hcv γ (by rw [hcd]; exact .refl _) hx]⟩
  have hkO : ∀ {β}, IsOrd β → IsOrd (k β) := fun {β} h => by
    obtain ⟨χ, h3, h4⟩ : DP2 (fun c : Fin 1 → V => IsOrd (c 0)) fun c : Fin 1 → (J.uf hℙ).Ult => IsOrd (c 0) := by
      unfold IsOrd; prove_same
    refine (h4 ![k β]).2 ?_
    have := ((J.uf hℙ).los χ ![c β]).2 ⟨upair ∅ ∅, hone, fun i => by
      fin_cases i; change Pr _ (c β).dm; rw [hcd]; exact .refl _, fun x hx => (h3 _).1 (by
        change IsOrd ((c β).ev x); rwa [hcv β (by rw [hcd]; exact .refl _) hx])⟩
    rwa [show (fun i => (J.uf hℙ).cls ((![c β] : Fin 1 → (J.uf hℙ).Fnc) i)) = ![k β] from by
      funext i; fin_cases i; rfl] at this
  let i := J.chkEmb
  obtain ⟨g, hg⟩ := hπ.amenable (repl (SetModel.succ α) cstF)
  have hg' : ∀ β, β ∈ SetModel.succ α → ∀ y, opair (cstF (i β)) y ∈ g ↔ y = π (k β) := fun β hβ y => by
    rw [← i.map_cstF]; exact hg (c β) (mem_repl_of_mem hβ) y
  -- the least counterexample to `β ⊆ π (k β)`
  have hsub : i α ⊆ π (k α) := by
    by_contra hcon
    obtain ⟨x, hx, ⟨y, hy, hxy⟩, hmin⟩ := exists_minimal (x := i (SetModel.succ α))
      (P := fun x => ∃ y, opair (cstF x) y ∈ g ∧ ¬ x ⊆ y)
      ⟨i α, i.mem_iff.2 (by simp), π (k α), (hg' α (by simp) _).2 rfl, hcon⟩
    obtain ⟨β, hβ, rfl⟩ := i.mem_map.1 hx
    obtain rfl := (hg' β hβ y).1 hy
    refine hxy fun z hz => ?_
    obtain ⟨γ, hγ, rfl⟩ := i.mem_map.1 hz
    have hβO := hα.succ.mem hβ
    have hγα := hα.succ.trans hγ hβ
    have h1 : i γ ⊆ π (k γ) := by
      by_contra h2
      exact hmin _ hz (i.mem_iff.2 hγα) ⟨_, (hg' γ hγα _).2 rfl, h2⟩
    exact (i.isOrd_iff.2 (hβO.mem hγ)).mem_of_subset_of_mem (hπ.emb.isOrd_iff.2 (hkO hβO)) h1
      ((hπ.mem_iff _ _).2 (hkm hγ))
  rcases ((i.isOrd_iff.2 hα).subset_iff (hπ.emb.isOrd_iff.2 (hkO hα))).1 hsub with h | h
  · obtain ⟨d, hd⟩ := hπ.trans _ _ h; exact ⟨d, hd.symm⟩
  · exact ⟨_, h.symm⟩

/-- The collapse of the generic ultrapower contains all ordinals of the extension. -/
theorem IsCollapse.exists_eq_of_isOrd (hπ : J.IsCollapse hℙ π) (α : J.Ext) (hα : IsOrd α) : ∃ d, hπ.emb d = α := by
  obtain ⟨β, rfl⟩ := J.exists_eq_chk_of_isOrd hα
  exact hπ.exists_ord (J.chkEmb.isOrd_iff.1 hα)

end Generic

end SetModel
