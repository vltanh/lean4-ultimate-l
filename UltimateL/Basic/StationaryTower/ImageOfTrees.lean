module

public import UltimateL.Basic.StationaryTower.MeasureTransfer
public import UltimateL.Basic.StationaryTower.SmallTowers
public import UltimateL.Basic.StationaryTower.WellFounded
public import UltimateL.Basic.UniversallyBaire.ExistsTrees

/-!
# Projections of trees and the tower embedding

Let `J` be generic for a stationary tower at `δ`, let `M` be the transitive collapse of the generic ultrapower, and let `j : V → M ⊆ V[J]` be the embedding.

* `Generic.IsCollapse.j_Vs_omega`: for the countable tower, `j` is the identity on `V_ω`.
* `Generic.IsCollapse.j_Rl`: for the countable tower at a `δ` with strong embeddings (`HasStrongEmb`), `j(ℝ)` is the set of the reals of `V[J]`.
* `Generic.IsCollapse.proj_subset`: `p[T] ⊆ p[j(T)]` in `V[J]`, for a tree `T ∈ V`.
* `Generic.IsCollapse.j_eq_proj`: if `A = p[T₀]` and `ℝ \ A = p[T₁]` in `V`, and the reals of `V[J]` belong to `M` and to `p[T₀] ∪ p[T₁]`, then `j(A) = p[T₀]` in `V[J]`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

theorem countable_of_mem_Vs_omega {x : V} (hx : x ∈ Vs (omega : V)) : x ≼ᶜ omega := by
  obtain ⟨k, hk, h⟩ := mem_Vs'.1 hx
  exact (leC_of_subset h).trans (fins_leC_omega (Vs_mem_fins hk))

end ZF

section ZFC

variable [IsZFC V]

namespace Generic

variable {δ : V} {ℙ : ForcingNotion V} {hℙ : IsTower δ ℙ} {J : Generic ℙ} {π : (J.uf hℙ).Ult → J.Ext}

/-- The embedding is computed pointwise on finite functions. -/
theorem IsCollapse.j_fin (hπ : J.IsCollapse hℙ π) {t n X : V} (hn : n ∈ (omega : V)) (ht : IsFunc t n X) {g : J.Ext} (hg : IsFn g (J.chkEmb n))
    (h : ∀ i, i ∈ n → app g (J.chkEmb i) = π ((J.uf hℙ).j (app t i))) : π ((J.uf hℙ).j t) = g := by
  have h1 : IsFunc (π ((J.uf hℙ).j t)) (π ((J.uf hℙ).j n)) (π ((J.uf hℙ).j X)) :=
    hπ.emb.isFunc_iff.2 ((up_j_iff (P := fun _ c => IsFunc (c 0) (c 1) (c 2)) (by prove_up) (J.uf hℙ) ![t, n, X]).2 ht)
  rw [hπ.j_omega hn] at h1
  refine h1.isFn.ext hg fun i' hi' => ?_
  obtain ⟨i, hi, rfl⟩ := J.chkEmb.mem_map.1 hi'
  have h2 : opair (π ((J.uf hℙ).j i)) (π ((J.uf hℙ).j (app t i))) ∈ π ((J.uf hℙ).j t) :=
    (hπ.d0_iff (P := fun _ c => opair (c 0) (c 1) ∈ c 2) (by prove_d0) ![i, app t i, t]).2 (ht.opair_app_mem hi)
  rw [hπ.j_omega (isOrd_omega.trans hi hn)] at h2
  rw [h i hi, (h1.opair_mem_iff hi').1 h2]

theorem IsCollapse.j_opair (hπ : J.IsCollapse hℙ π) (a b : V) : π ((J.uf hℙ).j (opair a b)) = opair (π ((J.uf hℙ).j a)) (π ((J.uf hℙ).j b)) :=
  (hπ.d0_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_d0) ![opair a b, a, b]).2 rfl

/-- **Projections of trees.** The projection of a tree of `V` in `V[J]` is contained in the projection of its image under the embedding. -/
theorem IsCollapse.proj_subset (hπ : J.IsCollapse hℙ π) (T α : V) : proj (J.chkEmb T) (J.chkEmb α) ⊆ proj (π ((J.uf hℙ).j T)) (π ((J.uf hℙ).j α)) := fun x hx => by
  obtain ⟨hxR, b, hb, hbT⟩ := mem_proj.1 hx
  obtain ⟨c, -, hc⟩ := hπ.exists_jmap α
  have hbv : ∀ n, n ∈ (omega : J.Ext) → ∃ ξ, ξ ∈ α ∧ app b n = J.chkEmb ξ := fun n hn => J.chkEmb.mem_map.1 (hb.app_mem hn)
  let b' : J.Ext := lam omega fun n => app c (app b n)
  have hb' : ∀ n, n ∈ (omega : J.Ext) → app b' n = app c (app b n) := fun n hn => app_lam hn
  have hbF : IsFunc b' omega (π ((J.uf hℙ).j α)) := (isFn_lam _).isFunc fun n hn => by
    obtain ⟨ξ, hξ, h1⟩ := hbv n hn
    rw [hb' n hn, h1, hc ξ hξ]
    exact hπ.mem_j.2 hξ
  refine mem_proj.2 ⟨hxR, b', hbF, fun n' hn' => ?_⟩
  obtain ⟨n, hn, rfl⟩ := J.chkEmb.exists_omega hn'
  have hns := mem_omega_subset hn'
  obtain ⟨s, t, h1, h2, h3⟩ := J.chkEmb.opair_mem.1 (hbT _ hn')
  have hs : IsFunc s n omega := J.chkEmb.isFunc_iff.1 (by rw [← h2, J.chkEmb.map_omega]; exact hxR.rst hns)
  have ht : IsFunc t n α := J.chkEmb.isFunc_iff.1 (by rw [← h3]; exact hb.rst hns)
  have h4 : ∀ i, i ∈ n → J.chkEmb i ∈ J.chkEmb n := fun i hi => J.chkEmb.mem_iff.2 hi
  have h5 : π ((J.uf hℙ).j s) = rst x (J.chkEmb n) := hπ.j_fin hn hs (hxR.rst hns).isFn fun i hi => by
    rw [hπ.j_omega (hs.app_mem hi), J.chkEmb.map_app, h2]
  have h6 : π ((J.uf hℙ).j t) = rst b' (J.chkEmb n) := hπ.j_fin hn ht (hbF.rst hns).isFn fun i hi => by
    rw [hbF.app_rst hns (h4 i hi), hb' _ (hns _ (h4 i hi)), ← hb.app_rst hns (h4 i hi), h3, ← J.chkEmb.map_app, hc _ (ht.app_mem hi)]
  rw [← h5, ← h6, ← hπ.j_opair]
  exact hπ.mem_j.2 h1

/-- **The image of a set with complementing trees.** -/
theorem IsCollapse.j_eq_proj (hπ : J.IsCollapse hℙ π) (hR : π ((J.uf hℙ).j (Rl V)) = Rl J.Ext) {A T₀ T₁ α : V} (hT₀ : IsTreeOn T₀ α) (hT₁ : IsTreeOn T₁ α)
    (h₀ : proj T₀ α = A) (h₁ : proj T₁ α = Rl V \ A) (h : ∀ x, x ∈ Rl J.Ext → x ∈ proj (J.chkEmb T₀) (J.chkEmb α) ∨ x ∈ proj (J.chkEmb T₁) (J.chkEmb α)) :
    π ((J.uf hℙ).j A) = proj (J.chkEmb T₀) (J.chkEmb α) := by
  have key : ∀ {T}, IsTreeOn T α → ∀ {x}, x ∈ proj (J.chkEmb T) (J.chkEmb α) → x ∈ π ((J.uf hℙ).j (proj T α)) := fun {T} hT x hx => by
    have h1 := hπ.proj_subset T α x hx
    have hxR : x ∈ Rl J.Ext := mem_Rl.2 (mem_proj.1 hx).1
    rw [← hR] at hxR
    obtain ⟨a, rfl⟩ := hπ.trans _ _ hxR
    have h2 : IsTreeOn ((J.uf hℙ).j T) ((J.uf hℙ).j α) := (up_j_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) (J.uf hℙ) ![T, α]).2 hT
    have h3 : (J.uf hℙ).j (proj T α) = proj ((J.uf hℙ).j T) ((J.uf hℙ).j α) :=
      (up_j_iff (P := fun _ c => c 0 = proj (c 1) (c 2)) (by prove_up) (J.uf hℙ) ![proj T α, T, α]).2 rfl
    rw [hπ.mem_iff, h3]
    exact (hπ.emb.mem_proj_iff h2).1 h1
  refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => h₀ ▸ key hT₀ hx⟩
  have hA : A ⊆ Rl V := fun y hy => by rw [← h₀] at hy; exact mem_Rl.2 (mem_proj.1 hy).1
  have hxR : x ∈ Rl J.Ext := by
    rw [← hR]
    exact (hπ.d0_iff (P := fun _ c => c 0 ⊆ c 1) (by prove_d0) ![A, Rl V]).2 hA x hx
  refine (h x hxR).resolve_right fun h1 => ?_
  have h2 := key hT₁ h1
  rw [h₁] at h2
  exact (hπ.d0_iff (P := fun _ c => ∀ z, z ∈ c 0 → z ∉ c 1) (by prove_d0) ![Rl V \ A, A]).2 (fun z hz => (mem_sdiff.1 hz).2) x h2 hx

end Generic

namespace Generic

variable {δ : V} {ℙ : ForcingNotion V} {hℙ : IsTower δ ℙ} {J : Generic ℙ} {π : (J.uf hℙ).Ult → J.Ext}

variable {hl : IsLim δ}

/-- The embedding is the identity on `V_ω`, for the countable tower. -/
theorem IsCollapse.j_Vs_omega {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hl) π) {x : V} (hx : x ∈ Vs (omega : V)) :
    π ((J.uf (.countable hl)).j x) = J.chkEmb x := by
  obtain ⟨c, -, hc⟩ := hπ.exists_jmap (Vs omega)
  have key : ∀ y, y ∈ J.chkEmb (Vs omega) → app c y = y := fun y => by
    refine mem_induction (P := fun y => y ∈ J.chkEmb (Vs omega) → app c y = y) (by prove_def) (fun y ih hy => ?_) y
    obtain ⟨w, hw, rfl⟩ := J.chkEmb.mem_map.1 hy
    have hwv : ∀ v, v ∈ w → v ∈ Vs (omega : V) := isTrans_Vs isOrd_omega w hw
    refine SetModel.ext fun z => ?_
    rw [hc w hw, hπ.mem_j_countable (countable_of_mem_Vs_omega hw), J.chkEmb.mem_map]
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [← hc v (hwv v hv), ih _ (J.chkEmb.mem_iff.2 hv) (J.chkEmb.mem_iff.2 (hwv v hv))]
  rw [← hc x hx, key _ (J.chkEmb.mem_iff.2 hx)]

/-- For the countable tower at a `δ` with strong embeddings, `j(ℝ)` is the set of the reals of `V[J]`. -/
theorem IsCollapse.j_Rl (hδ : HasStrongEmb δ) {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext} (hπ : J.IsCollapse (.countable hl) π) :
    π ((J.uf (.countable hl)).j (Rl V)) = Rl J.Ext := by
  have h1 : (J.uf (.countable hl)).j (Rl V) = Rl _ := (up_j_iff (P := fun _ c => c 0 = Rl _) (by prove_up) (J.uf _) ![Rl V]).2 rfl
  rw [h1]
  refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨a, rfl⟩ := hπ.trans _ _ hx
    exact mem_Rl.2 (hπ.emb.isReal_iff.2 (mem_Rl.1 ((hπ.mem_iff _ _).1 hx)))
  · obtain ⟨a, rfl⟩ := hπ.exists_eq_of_isFn hl hδ (mem_Rl.1 hx).isFn fun n hn => by
      obtain ⟨k, -, h2⟩ := J.chkEmb.exists_omega ((mem_Rl.1 hx).app_mem hn)
      exact ⟨_, (hπ.j_omega (J.chkEmb.mem_omega_iff.1 (h2 ▸ (mem_Rl.1 hx).app_mem hn))).trans h2.symm⟩
    exact (hπ.mem_iff _ _).2 (mem_Rl.2 (hπ.emb.isReal_iff.1 (mem_Rl.1 hx)))

end Generic

end ZFC

end SetModel
