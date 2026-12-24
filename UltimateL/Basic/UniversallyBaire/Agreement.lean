module

public import UltimateL.Basic.UniversallyBaire.MartinSolovay
public import UltimateL.Basic.SetTheory.LargeCardinals
public import UltimateL.Basic.SetTheory.WoodinEmbeddings

/-!
# Extensions with the same countable sequences of the ground model

Let `X` and `Y` be transitive submodels of `U` that contain `V` and have the same `ω`-sequences of elements of `V`. Then `X` and `Y` have the same reals
(`EndEmb.map_Rl_subset`), the same subsets of the countable sets of `V` (`EndEmb.Carries.exists_subset`), and agree on which sequences of sets of `V` are
countably complete in the sense of `CC` (`EndEmb.cc_of_carries`). If `X` and `Y` are generic extensions of `V` and there is a proper class of Woodin cardinals in `V`, they have the same
universally Baire sets (`Generic.map_uBs_eq`): such a set is given by countably many measures of `V` (`Generic.exists_measures`), and conversely
(`Generic.isUB_of_measures`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v w w'

theorem isUB_empty {V : Type u} [L.Structure V] [IsZFC V] : IsUB (∅ : V) := by
  refine ⟨fun x hx => absurd hx (notMem_empty x), fun X τ f hX _ => ⟨∅, ?_, lam omega fun _ => ∅, isFn_lam _, fun k hk => ?_, fun x _ _ => ?_⟩⟩
  · have h : sUnion (∅ : V) = ∅ := SetModel.ext fun z => by simp [mem_sUnion]
    exact h ▸ hX.2.2.2 ∅ fun x hx => absurd hx (notMem_empty x)
  · rw [app_lam hk]
    exact fun W hW hx => ⟨W, hW, hx, Subset.refl _, fun x _ => notMem_empty x⟩
  · simp [mem_pre]

namespace EndEmb

variable {V : Type w} {X : Type u} {Y : Type w'} {U : Type v} [L.Structure V] [L.Structure X] [L.Structure Y] [L.Structure U]
  [IsZFC V] [IsZFC X] [IsZFC Y] [IsZFC U]

theorem isFn_omega_iff (e : EndEmb X U) {f : X} : IsFn (e f) omega ↔ IsFn f omega := by rw [← e.map_omega, e.isFn_iff]

/-- Every `ω`-sequence of `X` whose values are in `V` belongs to `Y`. Here `V` is a submodel of `X` by `i`, and `X` and `Y` are submodels of `U` by `a` and `b`. -/
def Carries (i : EndEmb V X) (a : EndEmb X U) (b : EndEmb Y U) : Prop :=
  ∀ y : X, IsFn y omega → (∀ n, n ∈ (omega : X) → ∃ v, app y n = i v) → ∃ y' : Y, b y' = a y

variable {i : EndEmb V X} {j : EndEmb V Y} {a : EndEmb X U} {b : EndEmb Y U}

theorem Carries.exists_real (h : Carries i a b) {x : X} (hx : IsFunc x omega omega) : ∃ x' : Y, b x' = a x ∧ IsFunc x' omega omega := by
  obtain ⟨x', hx'⟩ := h x hx.isFn fun n hn => by
    obtain ⟨m, -, hm⟩ := i.exists_omega (hx.app_mem hn); exact ⟨m, hm⟩
  exact ⟨x', hx', b.isReal_iff.1 (hx' ▸ a.isReal_iff.2 hx)⟩

theorem map_Rl_subset (h : Carries i a b) : a (Rl X) ⊆ b (Rl Y) := fun x hx => by
  obtain ⟨x, hx₀, rfl⟩ := a.mem_map.1 hx
  obtain ⟨x', h1, h2⟩ := h.exists_real (mem_Rl.1 hx₀)
  rw [← h1, b.mem_iff]; exact mem_Rl.2 h2

/-- A subset of a countable set of `V` that belongs to `X` belongs to `Y`. -/
theorem Carries.exists_subset (h : Carries i a b) (hab : ∀ v, a (i v) = b (j v)) {C : V} (hC : C ≼ᶜ omega) {E : X} (hE : E ⊆ i C) :
    ∃ E' : Y, b E' = a E ∧ E' ⊆ j C := by
  obtain ⟨f, hf, -, hf'⟩ := exists_enum_omega ∅ hC
  let y : X := lam omega fun n => sep (succ ∅) fun _ => app (i f) n ∈ E
  have hy : ∀ n, n ∈ (omega : X) → app y n = sep (succ ∅) fun _ => app (i f) n ∈ E := fun n hn => app_lam hn
  have hy1 : ∀ n, n ∈ (omega : X) → (∅ ∈ app y n ↔ app (i f) n ∈ E) := fun n hn => by
    rw [hy n hn, mem_sep]; exact and_iff_right (by simp)
  obtain ⟨y', hy'⟩ := h y (isFn_lam _) fun n hn => by
    by_cases h1 : app (i f) n ∈ E
    · refine ⟨succ ∅, SetModel.ext fun z => ?_⟩
      rw [hy n hn, mem_sep, i.mem_map]
      simp [h1]
    · refine ⟨∅, SetModel.ext fun z => ?_⟩
      rw [hy n hn, mem_sep, i.map_empty]
      simp [h1]
  have h2 : ∀ n, n ∈ (omega : V) → (∅ ∈ app y' (j n) ↔ i (app f n) ∈ E) := fun n hn => by
    rw [← b.mem_iff, b.map_empty, b.map_app, hy', ← hab, ← a.map_app, ← a.map_empty, a.mem_iff, hy1 _ (i.mem_omega_iff.2 hn), i.map_app]
  refine ⟨sep (j C) fun z => ∃ n, n ∈ (omega : Y) ∧ ∅ ∈ app y' n ∧ z = app (j f) n, SetModel.ext fun z => ?_, fun z hz => ((mem_sep).1 hz).1⟩
  rw [b.mem_map, a.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨-, n, hn, h3, rfl⟩ := (mem_sep).1 hz
    obtain ⟨n, hn₀, rfl⟩ := j.exists_omega hn
    exact ⟨_, (h2 n hn₀).1 h3, by rw [hab, j.map_app]⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, hc, rfl⟩ := i.mem_map.1 (hE z hz)
    obtain ⟨n, hn, rfl⟩ := hf' c hc
    exact ⟨_, (mem_sep).2 ⟨j.mem_iff.2 hc, j n, j.mem_omega_iff.2 hn, (h2 n hn).2 hz, j.map_app _ _⟩, hab _⟩

/-- Countable completeness of a sequence of sets of `V` passes from `X` to `Y`. -/
theorem cc_of_carries (h : Carries j b a) (h' : Carries i a b) (hab : ∀ v, a (i v) = b (j v)) {s : X} {s' : Y} (hs : b s' = a s)
    (hsv : ∀ n, n ∈ (omega : Y) → ∃ v, app s' n = j v) (hc : CC s) : CC s' := fun B hB => by
  have hv : ∀ n, n ∈ (omega : Y) → app (lam omega (app B)) n = app B n := fun n hn => app_lam hn
  have hBv : ∀ n, n ∈ (omega : Y) → ∃ v, app B n = j v := fun n hn => by
    obtain ⟨v, h1⟩ := hsv n hn
    have h2 := hB n hn
    rw [h1] at h2
    obtain ⟨w, -, hw⟩ := j.mem_map.1 h2; exact ⟨w, hw⟩
  obtain ⟨B₀, hB₀⟩ := h (lam omega (app B)) (isFn_lam _) fun n hn => by rw [hv n hn]; exact hBv n hn
  have hB₁ : ∀ n, n ∈ (omega : V) → a (app B₀ (i n)) = b (app B (j n)) := fun n hn => by
    rw [a.map_app, hB₀, hab, ← b.map_app, hv _ (j.mem_omega_iff.2 hn)]
  obtain ⟨t, ht, m, hm, h3⟩ := hc B₀ fun n hn => by
    obtain ⟨n, hn₀, rfl⟩ := i.exists_omega hn
    rw [← a.mem_iff, hB₁ n hn₀, a.map_app, ← hs, hab, ← b.map_app, b.mem_iff]
    exact hB _ (j.mem_omega_iff.2 hn₀)
  obtain ⟨m, hm₀, rfl⟩ := i.exists_omega hm
  -- the values of the thread are in `V`
  obtain ⟨t', ht'⟩ := h' t ht fun k hk => by
    obtain ⟨k, hk₀, rfl⟩ := i.exists_omega hk
    obtain ⟨p, hp, hkp, hmp⟩ : ∃ p, p ∈ (omega : V) ∧ k ∈ p ∧ m ⊆ p := by
      rcases (isOrd_of_mem_omega (succ_mem_omega hk₀)).mem_or_subset (isOrd_of_mem_omega hm₀) with h1 | h1
      · exact ⟨m, hm₀, (isOrd_of_mem_omega hm₀).1 _ h1 _ (by simp), Subset.refl m⟩
      · exact ⟨succ k, succ_mem_omega hk₀, by simp, h1⟩
    have h4 := h3 (i p) (i.mem_omega_iff.2 hp) (i.subset_iff.2 hmp)
    obtain ⟨v, h5⟩ := hBv (j p) (j.mem_omega_iff.2 hp)
    have h6 : app B₀ (i p) = i v := a.inj (by rw [hB₁ p hp, h5, hab])
    rw [h6] at h4
    obtain ⟨s, -, h7⟩ := i.mem_map.1 h4
    exact ⟨app s k, by rw [i.map_app, ← h7, ht.app_rst (mem_omega_subset (i.mem_omega_iff.2 hp)) (i.mem_iff.2 hkp)]⟩
  refine ⟨t', b.isFn_omega_iff.1 (ht' ▸ a.isFn_omega_iff.2 ht), j m, j.mem_omega_iff.2 hm₀, fun n hn hmn => ?_⟩
  obtain ⟨n, hn₀, rfl⟩ := j.exists_omega hn
  rw [← b.mem_iff, ← hB₁ n hn₀, b.map_rst, ht', ← hab, ← a.map_rst, a.mem_iff]
  exact h3 _ (i.mem_omega_iff.2 hn₀) (i.subset_iff.2 (j.subset_iff.1 hmn))

end EndEmb

/-- `x` belongs to the set of reals that is given by the sequence `σ` of measures and the set `E`. -/
def Coded {V : Type u} [L.Structure V] [IsZFC V] (σ E x : V) : Prop :=
  ∃ e, IsFunc e omega omega ∧ CC (lam omega fun n => app σ (app e n)) ∧ ∀ n, n ∈ (omega : V) → opair (app e n) (rst x n) ∈ E

@[defn] protected theorem DP.coded {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => Coded (f c) (g c) (h c) := by unfold Coded; prove_def

namespace EndEmb

variable {V : Type w} {X : Type u} {Y : Type w'} {U : Type v} [L.Structure V] [L.Structure X] [L.Structure Y] [L.Structure U]
  [IsZFC V] [IsZFC X] [IsZFC Y] [IsZFC U] {i : EndEmb V X} {j : EndEmb V Y} {a : EndEmb X U} {b : EndEmb Y U}

theorem Carries.coded (h : Carries i a b) (h' : Carries j b a) (hab : ∀ v, a (i v) = b (j v)) {σ E x : X} {σ' E' x' : Y} {S : V}
    (hσ : IsFunc σ' omega (j S)) (h1 : b σ' = a σ) (h2 : b E' = a E) (h3 : b x' = a x) (hx : Coded σ E x) : Coded σ' E' x' := by
  obtain ⟨e, he, hc, hE⟩ := hx
  obtain ⟨e', h4, he'⟩ := h.exists_real he
  have h5 : b (lam omega fun n => app σ' (app e' n)) = a (lam omega fun n => app σ (app e n)) := by
    rw [b.map_lam (F' := fun n => app (b σ') (app (b e') n)) fun n _ => by rw [b.map_app, b.map_app],
      a.map_lam (F' := fun n => app (a σ) (app (a e) n)) fun n _ => by rw [a.map_app, a.map_app], h1, h4, a.map_omega, b.map_omega]
  refine ⟨e', he', cc_of_carries h' h hab h5 (fun n hn => ?_) hc, fun n hn => ?_⟩
  · rw [app_lam hn]
    obtain ⟨v, -, hv⟩ := j.mem_map.1 (hσ.app_mem (he'.app_mem hn)); exact ⟨v, hv⟩
  · obtain ⟨n, hn₀, rfl⟩ := j.exists_omega hn
    rw [← b.mem_iff, b.map_opair, b.map_app, b.map_rst, h2, h3, h4, ← hab, ← a.map_app, ← a.map_rst, ← a.map_opair, a.mem_iff]
    exact hE _ (i.mem_omega_iff.2 hn₀)

end EndEmb

section Extensions

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V] {ℙ ℙ' : ForcingNotion V} {U : Type v} [L.Structure U] [IsZFC U]

/-- A universally Baire set of `V[G]` belongs to `V[G']` and is universally Baire there, if the two extensions have the same `ω`-sequences of elements of `V` and there is
a proper class of Woodin cardinals in `V`. -/
theorem Generic.exists_isUB (G : Generic ℙ) (G' : Generic ℙ') (hW : ManyWoodin V) {a : EndEmb G.Ext U} {b : EndEmb G'.Ext U}
    (hab : ∀ v, a (G.chkEmb v) = b (G'.chkEmb v)) (h : EndEmb.Carries G.chkEmb a b) (h' : EndEmb.Carries G'.chkEmb b a) {A : G.Ext} (hA : IsUB A) :
    ∃ A', b A' = a A ∧ IsUB A' := by
  by_cases hA₀ : ∀ x, x ∉ A
  · refine ⟨∅, ?_, isUB_empty⟩
    rw [show A = ∅ from SetModel.ext fun x => by simp [hA₀ x], a.map_empty, b.map_empty]
  -- the codes in `V[G']`
  have key : ∀ v : V, ∃ κ, IsLim κ ∧ omega ∈ κ ∧ v ∈ Vs κ ∧ ∃ σ' E' : G'.Ext, IsFunc σ' omega (G'.chkEmb (cms κ (Vs κ))) ∧
      E' ⊆ prod omega (fins (prod omega omega)) ∧ ∀ x x', IsFunc x omega omega → b x' = a x → (x ∈ A ↔ Coded σ' E' x') := fun v => by
    let α : V := omega ∪ (rk v ∪ (rk ℙ.P ∪ rk ℙ.R))
    have hα : IsOrd α := isOrd_omega.union ((isOrd_rk v).union ((isOrd_rk _).union (isOrd_rk _)))
    obtain ⟨δ, hαδ, hδ⟩ := hW α hα
    have hδs := hδ.hasStrongEmb
    have hl : IsLim δ := hδs.1.1.1
    have h1 : ∀ {β κ : V}, IsOrd β → β ⊆ α → IsOrd κ → α ∈ κ → β ∈ κ := fun hβ h1 hκ h2 => hβ.mem_of_subset_of_mem hκ h1 h2
    have hv₁ : rk v ⊆ α := fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))
    have hP₁ : rk ℙ.P ⊆ α := fun z hz => mem_union.2 (.inr (mem_union.2 (.inr (mem_union.2 (.inl hz)))))
    have hR₁ : rk ℙ.R ⊆ α := fun z hz => mem_union.2 (.inr (mem_union.2 (.inr (mem_union.2 (.inr hz)))))
    obtain ⟨κ, hακ, -, hκ, h2 | ⟨σ, E, hσ, hE, hAx⟩⟩ := G.exists_measures hδs ((mem_Vs hl.1).2 (h1 (isOrd_rk _) hP₁ hl.1 hαδ))
      ((mem_Vs hl.1).2 (h1 (isOrd_rk _) hR₁ hl.1 hαδ)) hA hαδ
    · exact absurd h2 hA₀
    obtain ⟨σ', hσ'⟩ := h σ hσ.isFn fun n hn => by
      obtain ⟨w, -, hw⟩ := G.chkEmb.mem_map.1 (hσ.app_mem hn); exact ⟨w, hw⟩
    have hC : prod (omega : V) (fins (prod omega omega)) ≼ᶜ omega := by
      obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
      have hs := hω₁.smallCard
      have hω' : SizeLt (omega : V) ω₁ := SmallCard.of_countable hs (.refl _)
      exact hω₁.sizeLt_iff.1 (SmallCard.prod hs hω' (fins_sizeLt hs (SmallCard.prod hs hω' hω')))
    have hC' : ∀ {W : Type u} [L.Structure W] [IsZFC W] (e : EndEmb V W), e (prod omega (fins (prod omega omega))) = prod omega (fins (prod omega omega)) := fun e => by
      rw [e.map_prod, e.map_fins, e.map_prod, e.map_omega]
    obtain ⟨E', hE', hE's⟩ := h.exists_subset hab hC (E := E) (by rw [hC']; exact hE)
    have hσf : IsFunc σ' omega (G'.chkEmb (cms κ (Vs κ))) := by
      rw [← b.isFunc_iff, hσ', ← hab, b.map_omega, ← a.map_omega, a.isFunc_iff]; exact hσ
    refine ⟨κ, hκ, h1 isOrd_omega (fun z hz => mem_union.2 (.inl hz)) hκ.1 hακ, (mem_Vs hκ.1).2 (h1 (isOrd_rk v) hv₁ hκ.1 hακ), σ', E', hσf, by rwa [hC'] at hE's,
      fun x x' hx hx' => (hAx x hx).trans ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
    · exact h.coded h' hab hσf hσ' hE' hx' h3
    · exact h'.coded h (fun v => (hab v).symm) hσ hσ'.symm hE'.symm hx'.symm h3
  obtain ⟨κ, -, -, -, σ', E', -, -, h1⟩ := key ∅
  let A' : G'.Ext := sep (Rl _) (Coded σ' E')
  have h2 : ∀ x x', IsFunc x omega omega → b x' = a x → (x ∈ A ↔ x' ∈ A') := fun x x' hx hx' => by
    rw [h1 x x' hx hx', mem_sep, mem_Rl]
    exact (and_iff_right (b.isReal_iff.1 (hx' ▸ a.isReal_iff.2 hx))).symm
  refine ⟨A', SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩, G'.isUB_of_measures (fun x hx => ((mem_sep).1 hx).1) fun v => ?_⟩
  · obtain ⟨x', hx', rfl⟩ := b.mem_map.1 hz
    obtain ⟨x, h3, h4⟩ := h'.exists_real (mem_Rl.1 ((mem_sep).1 hx').1)
    rw [← h3, a.mem_iff]; exact (h2 x x' h4 h3.symm).2 hx'
  · obtain ⟨x, hx, rfl⟩ := a.mem_map.1 hz
    have h5 := mem_Rl.1 (hA.1 x hx)
    obtain ⟨x', h3, -⟩ := h.exists_real h5
    rw [← h3, b.mem_iff]; exact (h2 x x' h5 h3).1 hx
  · obtain ⟨κ, hκ, hω, hv, σ₁, E₁, hσ₁, hE₁, h3⟩ := key v
    refine ⟨κ, hκ, hω, hv, σ₁, E₁, hσ₁, hE₁, fun x' hx' => ?_⟩
    obtain ⟨x, h4, h5⟩ := h'.exists_real hx'
    exact (h2 x x' h5 h4.symm).symm.trans (h3 x x' h5 h4.symm)

/-- **Two extensions with the same `ω`-sequences of elements of `V` have the same universally Baire sets**, if there is a proper class of Woodin cardinals in `V`. -/
theorem Generic.map_uBs_eq (G : Generic ℙ) (G' : Generic ℙ') (hW : ManyWoodin V) {a : EndEmb G.Ext U} {b : EndEmb G'.Ext U}
    (hab : ∀ v, a (G.chkEmb v) = b (G'.chkEmb v)) (h : EndEmb.Carries G.chkEmb a b) (h' : EndEmb.Carries G'.chkEmb b a) : a (uBs _) = b (uBs _) := by
  refine SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨A, hA, rfl⟩ := a.mem_map.1 hz
    obtain ⟨A', h1, h2⟩ := G.exists_isUB G' hW hab h h' (mem_uBs.1 hA)
    rw [← h1, b.mem_iff]; exact mem_uBs.2 h2
  · obtain ⟨A, hA, rfl⟩ := b.mem_map.1 hz
    obtain ⟨A', h1, h2⟩ := G'.exists_isUB G hW (fun v => (hab v).symm) h' h (mem_uBs.1 hA)
    rw [← h1, a.mem_iff]; exact mem_uBs.2 h2

end Extensions

end SetModel
