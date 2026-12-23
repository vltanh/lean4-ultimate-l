module

public import UltimateL.Section2.Capturing
public import UltimateL.Section2.Covering
public import UltimateL.Basic.SetTheory.Club

/-!
# Coding a set by the supremum of a countable model

For the countable tower. Let `x ∈ V_Θ`. The set `E_x` (`Frame.MemE`) consists of the conditions `Z` of `𝕏^*` that contain an
enumeration `g : ζ → z` of a set `z ∋ x`, a measurable cardinal `μ` and disjoint stationary sets `S_i ⊆ μ ∩ cof(ω)`, for
`i < ζ`, such that `sup (Z ∩ μ) ∈ S_i` for the `i` with `g(i) = x`. This set is dense (`Frame.dense_E`): along a continuous
chain of hulls `M_i`, `i < μ`, each obtained by adding a seed of a normal measure on `μ`, no element is added
to `V_{δ(Y)}`, and `sup (M_i ∩ μ) = i` for some `i` in the given stationary set.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-! ### Seeds of a normal measure -/

section Seed

variable {l g c M N μ s : V} (hl : IsLim l) (hB : IsAlg (Vs l) g c) (hμ : IsInacc μ) (hN : IsNormalMeasure N μ μ)

/-- `s` is a seed of the measure `N` over `M`: it is in every measure-one set of `M`. -/
def IsSeed (N μ M s : V) : Prop := s ∈ Pk μ μ ∧ ∀ A, A ∈ N → A ∈ M → s ∈ A

@[defn] protected theorem DP.isSeed {a b d e : (Fin n → V) → V} (ha : DT a) (hb : DT b) (hd : DT d) (he : DT e) :
    DP fun c => IsSeed (a c) (b c) (d c) (e c) := by unfold IsSeed; prove_def

include hN in
theorem exists_seed (hM : SizeLt M μ) : ∃ s, IsSeed N μ M s := by
  obtain ⟨s, hs, h⟩ := hN.ae_exists (by prove_def) (hN.ae_ball (I := M ∩ N) (SmallCard.subset (fun z hz =>
    (mem_inter.1 hz).1) hM) (R := fun A s => s ∈ A) (by prove_def) fun A hA => by
      have h1 := (mem_inter.1 hA).2
      rw [AEs, show sep (Pk μ μ) (fun s => s ∈ A) = A from ext fun z => by
        rw [mem_sep]; exact ⟨fun h => h.2, fun h => ⟨hN.subset A h1 z h, h⟩⟩]
      exact h1)
  exact ⟨s, hs, fun A hA hAM => h A (mem_inter.2 ⟨hAM, hA⟩)⟩

include hB hμ hN in
/-- A seed over an elementary submodel `M` is an ordinal above the ordinals of `M` below `μ`. -/
theorem IsSeed.mem (hM : IsElem (Vs l) g c M) (hNM : N ∈ M) (hs : IsSeed N μ M s) : s ∈ μ ∧ M ∩ μ ⊆ s := by
  have hsk := isElem_iff.1 hM
  have hO := hμ.1.1.1
  have hNB := hM.1 N hNM
  have hω := hμ.2.1
  obtain ⟨hsP, hs⟩ := hs
  obtain ⟨hsμ, hsz⟩ := mem_Pk.1 hsP
  constructor
  · -- almost every element of `Pk μ μ` is transitive
    have hR : SkP (Vs l) g c fun z => psnd z ∈ pfst z ∧ ∀ s, s ∈ Vs l → (s ∈ psnd z → ∀ y, y ∈ Vs l →
        (y ∈ s → ∀ w, w ∈ Vs l → (w ∈ y → w ∈ s))) := by prove_sk
    have h1 := hN.ae_isOrd_inter hω hO (Subset.refl μ) fun β hβ => ⟨β, hβ, .refl _⟩
    obtain ⟨A, hAM, hAN, h2⟩ := hsk.exists_mem hB (P := fun x A => A ∈ x ∧ ∀ s, s ∈ Vs l → (s ∈ A → ∀ y, y ∈ Vs l →
        (y ∈ s → ∀ w, w ∈ Vs l → (w ∈ y → w ∈ s)))) hR hNM ⟨_, hB.trans _ hNB _ h1, h1, fun s _ hs y _ hy w _ hw => by
          obtain ⟨h3, h4⟩ := (mem_sep).1 hs
          have h5 := (mem_Pk.1 h3).1
          exact (mem_inter.1 (h4.1 y (mem_inter.2 ⟨hy, h5 y hy⟩) w hw)).1⟩
    have hsA := hs A hAN hAM
    have hsB := hB.trans _ (hB.trans _ hNB A hAN) s hsA
    have hsO : IsOrd s := ⟨fun y hy w hw => by
      have hyB := hB.trans _ hsB y hy
      exact h2 s hsB hsA y hyB hy w (hB.trans _ hyB w hw) hw, fun y hy => (hO.mem (hsμ y hy)).1⟩
    refine hsO.mem_of_subset hO hsμ fun h => ?_
    obtain ⟨α, hα, h3⟩ := hsz
    rw [h] at h3
    exact hμ.1.isCard.2 α hα h3
  · intro β hβ
    obtain ⟨hβM, hβμ⟩ := mem_inter.1 hβ
    have hR : SkP (Vs l) g c fun z => psnd z ∈ pfst (pfst z) ∧ ∀ s, s ∈ Vs l → (s ∈ psnd z → psnd (pfst z) ∈ s) := by
      prove_sk
    have h1 := hN.ae_fine hβμ
    obtain ⟨A, hAM, hAN, h2⟩ := hsk.exists_mem hB (P := fun x A => A ∈ pfst x ∧ ∀ s, s ∈ Vs l → (s ∈ A → psnd x ∈ s)) hR
      (hsk.opair N β hNM hβM) ⟨_, hB.trans _ hNB _ h1, by rw [pfst_opair]; exact h1, fun s _ hs => by
        simpa using ((mem_sep).1 hs).2⟩
    simp only [pfst_opair, psnd_opair] at hAN h2
    have hsA := hs A hAN hAM
    exact h2 s (hB.trans _ (hB.trans _ hNB A hAN) s hsA) hsA

include hB hμ hN in
/-- Adding a seed of a measure on `μ` to `M` adds no element of `V_α`, for `α ∈ M ∩ μ`. -/
theorem IsSeed.hul_inter (hM : IsElem (Vs l) g c M) (hNM : N ∈ M) (hs : IsSeed N μ M s) {α z : V} (hα : α ∈ μ)
    (hαM : Vs α ∈ M) (hz : z ∈ hul (Vs l) g c M (upair s s)) (hzV : z ∈ Vs α) : z ∈ M := by
  have hsk := isElem_iff.1 hM
  have hω := hμ.2.1
  have hNB := hM.1 N hNM
  obtain ⟨f, hf, u, hu, s', hs', rfl⟩ := mem_hul.1 hz
  rw [mem_upair, or_self] at hs'
  subst hs'
  -- the function has at most one value in `V_α` on a set of measure one
  obtain ⟨w, A, hw, hAN, h1⟩ : ∃ w A, w ∈ Vs l ∧ A ∈ N ∧ ∀ t, t ∈ A → app f (opair u t) ∈ Vs α →
      app f (opair u t) = w := by
    by_cases h : AEs N μ μ fun t => app f (opair u t) ∈ Vs α
    · obtain ⟨w, hw, h2⟩ := hN.ae_const hω (hμ.sizeLt_Vs hα) (by prove_def) h
      exact ⟨w, _, hB.trans _ (hM.1 _ hαM) w hw, h2, fun t ht _ => ((mem_sep).1 ht).2⟩
    · exact ⟨∅, _, hB.empty_mem, hN.ae_not (by prove_def) h, fun t ht h3 => (((mem_sep).1 ht).2 h3).elim⟩
  have hR : SkP (Vs l) g c fun z => psnd (psnd z) ∈ pfst (pfst (pfst z)) ∧ ∀ t, t ∈ Vs l → (t ∈ psnd (psnd z) →
      (app f (opair (psnd (pfst z)) t) ∈ psnd (pfst (pfst z)) → app f (opair (psnd (pfst z)) t) = pfst (psnd z))) := by
    prove_sk
  obtain ⟨p, hpM, h2, h3⟩ := hsk.exists_mem hB (P := fun x p => psnd p ∈ pfst (pfst x) ∧ ∀ t, t ∈ Vs l → (t ∈ psnd p →
      (app f (opair (psnd x) t) ∈ psnd (pfst x) → app f (opair (psnd x) t) = pfst p))) hR
    (hsk.opair _ _ (hsk.opair _ _ hNM hαM) hu) ⟨opair w A, hB.opair_mem _ _ hw (hB.trans _ hNB A hAN), by simpa using hAN,
      fun t _ ht => by simpa using h1 t (by simpa using ht)⟩
  simp only [pfst_opair, psnd_opair] at h2 h3
  have hsA := hs.2 _ h2 (hsk.snd hB hpM)
  rw [h3 _ (hB.trans _ (hB.trans _ hNB _ h2) _ hsA) hsA hzV]
  exact hsk.fst hB hpM

/-! ### The chain of hulls -/

/-- The chain `M_i`: `M_0 = Y`, a seed of `N` over `M_i`, chosen by `C`, is added at each successor step, and unions are
taken at limits. -/
noncomputable def chain (B g c N μ C Y i : V) : V :=
  recV (fun i r => Y ∪ bigU i fun j => hul B g c (app r j)
    (upair (app C (sep (Pk μ μ) (IsSeed N μ (app r j)))) (app C (sep (Pk μ μ) (IsSeed N μ (app r j)))))) i

variable (l g c N μ) in
/-- The seed added to `M`. -/
noncomputable def seed (C M : V) : V := app C (sep (Pk μ μ) (IsSeed N μ M))

@[defn] protected theorem DT.seed {a b d e : (Fin n → V) → V} (ha : DT a) (hb : DT b) (hd : DT d) (he : DT e) :
    DT fun c => seed (a c) (b c) (d c) (e c) := by unfold UltimateL.seed; prove_def

@[defn] protected theorem DT.chain {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : (Fin n → V) → V} (h₁ : DT a₁) (h₂ : DT a₂) (h₃ : DT a₃)
    (h₄ : DT a₄) (h₅ : DT a₅) (h₆ : DT a₆) (h₇ : DT a₇) (h₈ : DT a₈) :
    DT fun c => chain (a₁ c) (a₂ c) (a₃ c) (a₄ c) (a₅ c) (a₆ c) (a₇ c) (a₈ c) := by
  unfold UltimateL.chain; prove_def

theorem chain_eq (B C Y i : V) : chain B g c N μ C Y i = Y ∪ bigU i fun j => hul B g c (chain B g c N μ C Y j)
    (upair (seed N μ C (chain B g c N μ C Y j)) (seed N μ C (chain B g c N μ C Y j))) := by
  rw [chain, recV_eq]
  congr 1
  exact bigU_congr fun j hj => by rw [app_lam hj]; rfl

variable {B C Y i j z : V}

theorem mem_chain : z ∈ chain B g c N μ C Y i ↔ z ∈ Y ∨ ∃ j, j ∈ i ∧ z ∈ hul B g c (chain B g c N μ C Y j)
    (upair (seed N μ C (chain B g c N μ C Y j)) (seed N μ C (chain B g c N μ C Y j))) := by
  rw [chain_eq, mem_union, mem_bigU]

theorem chain_mono (hi : IsOrd i) (hj : j ∈ i) : chain B g c N μ C Y j ⊆ chain B g c N μ C Y i := fun z hz => by
  rcases mem_chain.1 hz with h | ⟨k, hk, h⟩
  · exact mem_chain.2 (.inl h)
  · exact mem_chain.2 (.inr ⟨k, hi.trans hk hj, h⟩)

include hB hμ hN in
/-- The members of the chain are elementary submodels of size less than `μ`. -/
theorem isElem_chain (hC : ∀ x, x ⊆ Pk μ μ → x ≠ ∅ → app C x ∈ x) (hY : IsElem (Vs l) g c Y) (hYs : SizeLt Y μ)
    (hNY : N ∈ Y) (hi : i ∈ μ) : IsElem (Vs l) g c (chain (Vs l) g c N μ C Y i) ∧
      SizeLt (chain (Vs l) g c N μ C Y i) μ ∧
      IsSeed N μ (chain (Vs l) g c N μ C Y i) (seed N μ C (chain (Vs l) g c N μ C Y i)) := by
  have hO := hμ.1.1.1
  have hsm := hμ.smallCard
  have hNB := hY.1 N hNY
  have hseed : ∀ M, SizeLt M μ → IsSeed N μ M (seed N μ C M) := fun M hM => by
    obtain ⟨s, hs⟩ := exists_seed hN hM
    exact ((mem_sep).1 (hC (sep (Pk μ μ) (IsSeed N μ M)) (fun z hz => ((mem_sep).1 hz).1)
      (nonempty_iff.2 ⟨s, (mem_sep).2 ⟨hs.1, hs⟩⟩))).2
  refine mem_induction (P := fun i => i ∈ μ → IsElem (Vs l) g c (chain (Vs l) g c N μ C Y i) ∧
      SizeLt (chain (Vs l) g c N μ C Y i) μ ∧
      IsSeed N μ (chain (Vs l) g c N μ C Y i) (seed N μ C (chain (Vs l) g c N μ C Y i))) (by prove_def)
    (fun i ih hi => ?_) i hi
  have hiO := hO.mem hi
  let H : V → V := fun j => hul (Vs l) g c (chain (Vs l) g c N μ C Y j)
    (upair (seed N μ C (chain (Vs l) g c N μ C Y j)) (seed N μ C (chain (Vs l) g c N μ C Y j)))
  have hsB : ∀ j, j ∈ i → seed N μ C (chain (Vs l) g c N μ C Y j) ∈ Vs l := fun j hj => by
    -- the seed is an element of `Pk μ μ`, the largest element of `N`
    have h1 := (ih j hj (hO.trans hj hi)).2.2.1
    have h2 : Pk μ μ ∈ N := by
      have := hN.ae_of_forall (P := fun s => s = s) (by prove_def) fun _ _ => rfl
      rwa [AEs, show sep (Pk μ μ) (fun s => s = s) = Pk μ μ from ext fun z => by rw [mem_sep]; simp] at this
    exact hB.trans _ (hB.trans _ hNB _ h2) _ h1
  have h1 : ∀ j, j ∈ i → IsElem (Vs l) g c (H j) ∧ SizeLt (H j) μ ∧ chain (Vs l) g c N μ C Y j ⊆ H j := fun j hj => by
    obtain ⟨h2, h3, -⟩ := ih j hj (hO.trans hj hi)
    exact ⟨isElem_hul_singleton hB h2 (hsB j hj), sizeLt_hul hsm h3 (hsm.singleton _),
      subset_hul_left hB h2.1 (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hsB j hj) ⟨_, mem_upair.2 (.inl rfl)⟩⟩
  have hYj : ∀ j, Y ⊆ chain (Vs l) g c N μ C Y j := fun j z hz => mem_chain.2 (.inl hz)
  have hHj : ∀ j k, k ∈ i → j ∈ k → H j ⊆ H k := fun j k hk hj z hz =>
    (h1 k hk).2.2 z (mem_chain.2 (.inr ⟨j, hj, hz⟩))
  have h2 : chain (Vs l) g c N μ C Y i = sUnion (upair Y Y ∪ repl i H) := ext fun z => by
    rw [mem_chain, mem_sUnion]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨Y, by simp, h⟩
      · exact ⟨H j, mem_union.2 (.inr ((mem_repl).2 ⟨j, hj, rfl⟩)), h⟩
    · rintro ⟨y, hy, h⟩
      rcases mem_union.1 hy with hy | hy
      · rw [mem_upair, or_self] at hy; exact .inl (hy ▸ h)
      · obtain ⟨j, hj, rfl⟩ := (mem_repl).1 hy
        exact .inr ⟨j, hj, h⟩
  have hD : ∀ X, X ∈ upair Y Y ∪ repl i H ↔ X = Y ∨ ∃ j, j ∈ i ∧ X = H j := fun X => by
    rw [mem_union, mem_upair, or_self, mem_repl]
  have h3 : IsElem (Vs l) g c (chain (Vs l) g c N μ C Y i) := by
    rw [h2]
    refine isElem_sUnion ⟨Y, (hD Y).2 (.inl rfl)⟩ (fun X hX => ?_) fun X X' hX hX' => ?_
    · rcases (hD X).1 hX with rfl | ⟨j, hj, rfl⟩
      · exact hY
      · exact (h1 j hj).1
    · have hYH : ∀ j, j ∈ i → Y ⊆ H j := fun j hj => Subset.trans (hYj j) (h1 j hj).2.2
      rcases (hD X).1 hX with rfl | ⟨j, hj, rfl⟩ <;> rcases (hD X').1 hX' with rfl | ⟨k, hk, rfl⟩
      · exact ⟨_, hX, Subset.refl _, Subset.refl _⟩
      · exact ⟨_, hX', hYH k hk, Subset.refl _⟩
      · exact ⟨_, hX, Subset.refl _, hYH j hj⟩
      · rcases (hiO.mem hj).trichotomy (hiO.mem hk) with h | rfl | h
        · exact ⟨_, hX', hHj j k hk h, Subset.refl _⟩
        · exact ⟨_, hX, Subset.refl _, Subset.refl _⟩
        · exact ⟨_, hX, Subset.refl _, hHj k j hj h⟩
  have h4 : SizeLt (chain (Vs l) g c N μ C Y i) μ := by
    rw [chain_eq]
    exact hsm.union hYs (hsm.bigU ⟨i, hi, .refl _⟩ (F := H) (by prove_def) fun j hj => (h1 j hj).2.1)
  exact ⟨h3, h4, hseed _ h4⟩

end Seed

/-! ### The dense set -/

/-- `S` is a sequence of `ζ` disjoint stationary subsets of `μ ∩ cof(ω)`. -/
def IsSplitting (μ ζ S : V) : Prop := (∀ i, i ∈ ζ → app S i ⊆ cofw μ ∧ StatO μ (app S i)) ∧
  ∀ i, i ∈ ζ → ∀ j, j ∈ ζ → ∀ α, α ∈ app S i → α ∈ app S j → i = j

@[defn] protected theorem DP.isSplitting {a b d : (Fin n → V) → V} (ha : DT a) (hb : DT b) (hd : DT d) :
    DP fun c => IsSplitting (a c) (b c) (d c) := by unfold IsSplitting; prove_def

/-- `g` is a bijection from `ζ` onto `z`. -/
def IsBij (g ζ z : V) : Prop := IsFunc g ζ z ∧ (∀ i, i ∈ ζ → ∀ j, j ∈ ζ → app g i = app g j → i = j) ∧
  ∀ w, w ∈ z → ∃ i, i ∈ ζ ∧ app g i = w

@[defn] protected theorem DP.isBij {a b d : (Fin n → V) → V} (ha : DT a) (hb : DT b) (hd : DT d) :
    DP fun c => IsBij (a c) (b c) (d c) := by unfold IsBij; prove_def

/-- A set of size less than a cardinal `δ` is enumerated by an ordinal below `δ`. -/
theorem exists_isBij {δ z : V} (hδ : IsCard δ) (hz : SizeLt z δ) : ∃ ζ, ζ ∈ δ ∧ ∃ g, IsBij g ζ z := by
  obtain ⟨ζ, g, hζ, hg, hran, hinj⟩ := exists_ordinal_enum z
  have hgz : IsFunc g ζ z := hg.isFunc fun ξ hξ => hran ▸ mem_ran.2 ⟨ξ, hg.opair_app_mem hξ⟩
  refine ⟨ζ, (hζ.mem_or_subset hδ.1).resolve_right fun h => ?_, g, hgz, fun i hi j hj h => hinj i j hi hj h,
    fun w hw => ?_⟩
  · obtain ⟨α, hα, h1⟩ := hz
    exact hδ.2 α hα (((leC_of_subset h).trans ⟨g, hgz, hinj⟩).trans h1)
  · rw [← hran] at hw
    obtain ⟨i, hi⟩ := mem_ran.1 hw
    have h1 := (opair_mem_prod.1 (hgz.1 _ hi)).1
    exact ⟨i, h1, ((hgz.opair_mem_iff h1).1 hi).symm⟩

namespace Frame

variable (F : Frame V)

theorem mem_dl {X α : V} (hX : IsElem (Vs F.Λ) F.g F.c X) (hα : α ∈ X) (hαδ : α ∈ F.δ) : α ∈ dl F.δ X := by
  have hαM : α ∈ F.sb hX := ⟨hα, F.ord_memΘ (F.limΘ.1.trans hαδ F.δ_memΘ)⟩
  exact mem_sUnion.2 ⟨succ α, mem_inter.2 ⟨(Sub.succ_mem hαM).1, F.sc.isLim.2.2 α hαδ⟩, by simp⟩

/-- There are arbitrarily large measurable cardinals below `δ`. The paper uses this without proof; here it follows from Magidor's reflection principle. -/
theorem exists_isMeas {β : V} (hβ : β ∈ F.δ) : ∃ μ, μ ∈ F.δ ∧ β ∈ μ ∧ IsMeas μ := by
  obtain ⟨r, hr⟩ := F.sc.exists_reflection F.alg F.limΘ F.skΘ F.refl F.δ_memΘ
    (F.ord_memΘ (F.limΘ.1.trans hβ F.δ_memΘ))
  exact ⟨_, r.inter_mem, mem_inter.2 ⟨(r.mem_m β).2 hr, hβ⟩, r.isMeas F.sc⟩

/-- The set `E_x` of the conditions `Z` for which `sup (Z ∩ μ)` codes `x`. -/
def MemE (x Z : V) : Prop := ∃ z g ζ μ S, (z ∈ Z ∧ g ∈ Z ∧ ζ ∈ Z ∧ μ ∈ Z ∧ S ∈ Z ∩ Vs F.Θ) ∧
  (x ∈ z ∧ z ∈ Pk F.δ (Vs F.Θ) ∧ ζ ∈ F.δ ∧ IsBij g ζ z) ∧ (ζ ∈ μ ∧ μ ∈ F.δ ∧ IsMeas μ ∧ IsSplitting μ ζ S) ∧
    ∃ i, i ∈ ζ ∧ app g i = x ∧ sUnion (Z ∩ μ) ∈ app S i

/-- **Subclaim** (`subclaim:Ex-dense`). For the countable tower, the set `E_x` is dense in `𝕏^*`.

Departure from the paper: the measurability of `μ` is given by a normal measure on `P_μ(μ)` instead of a `μ`-complete ultrafilter on `μ`. The two are equivalent, and
the first is the case `μ` of the measures by which supercompactness is defined. -/
theorem dense_E (hκ : IsOmega1 F.κ) {Y x : V} (hY : Y ∈ xP F.κ (Vs F.Λ) F.g F.c) (hx : x ∈ Vs F.Θ) :
    ∃ Z, Z ∈ xP F.κ (Vs F.Λ) F.g F.c ∧ EndExt F.δ Z Y ∧ F.MemE x Z := by
  have hδO := F.ordδ
  have hδc := F.sc.isCard
  obtain ⟨Y₁, hY₁, h1, z, hz, hzP, hxz⟩ := F.covering hY hx
  obtain ⟨hE₁, hs₁⟩ := mem_xP.1 hY₁
  have hzΘ : z ∈ Vs F.Θ := F.closedΘ z (mem_Pk.1 hzP).1 (mem_Pk.1 hzP).2
  -- an enumeration in `Y₁`
  obtain ⟨ζ, g, hζ, hg, hζδ, hgb⟩ : ∃ ζ g, ζ ∈ F.sb hE₁ ∧ g ∈ F.sb hE₁ ∧ ζ ∈ F.δ ∧ IsBij g ζ z := by
    have h2 : DP2 (fun c : Fin 2 → F.sb hE₁ => ∃ ζ, ζ ∈ c 0 ∧ ∃ g, IsBij g ζ (c 1))
        fun c : Fin 2 → V => ∃ ζ, ζ ∈ c 0 ∧ ∃ g, IsBij g ζ (c 1) := by
      unfold IsBij IsFunc app ran prod opair; prove_same
    have h3 : DP2 (fun c : Fin 3 → F.sb hE₁ => IsBij (c 0) (c 1) (c 2))
        fun c : Fin 3 → V => IsBij (c 0) (c 1) (c 2) := by
      unfold IsBij IsFunc app ran prod opair; prove_same
    obtain ⟨ζ, hζ, g, hg⟩ := (h2.map (Sub.inc _) ![⟨F.δ, F.δ_sub _⟩, ⟨z, hz, hzΘ⟩]).1
      (exists_isBij hδc (mem_Pk.1 hzP).2)
    exact ⟨ζ, g, ζ.2, g.2, Sub.coe_mem.2 hζ, (h3.map (Sub.inc _) ![g, ζ, ⟨z, hz, hzΘ⟩]).2 hg⟩
  -- a measurable cardinal above `δ(Y₁)`, and a splitting, in an extension
  have hd₁ : dl F.δ Y₁ ∈ F.δ := dl_mem F.smallδ (F.sizeLt_δ hs₁)
  obtain ⟨μ₀, hμ₀, h2, -⟩ := F.exists_isMeas hd₁
  obtain ⟨Y₂, hY₂, h3, y, hy, hyP, hμ₀y⟩ := F.covering hY₁ (F.ord_memΘ (F.limΘ.1.trans hμ₀ F.δ_memΘ))
  obtain ⟨hE₂, hs₂⟩ := mem_xP.1 hY₂
  have hyΘ : y ∈ Vs F.Θ := F.closedΘ y (mem_Pk.1 hyP).1 (mem_Pk.1 hyP).2
  have hζ₂ : ζ ∈ F.sb hE₂ := ⟨h3.1 ζ hζ.1, hζ.2⟩
  have hdy : dl F.δ y ∈ F.δ := dl_mem F.smallδ (mem_Pk.1 hyP).2
  have hd₁y : dl F.δ Y₁ ∈ dl F.δ y := mem_sUnion.2 ⟨μ₀, mem_inter.2 ⟨hμ₀y, hμ₀⟩, h2⟩
  have hζd : ζ ∈ dl F.δ Y₁ := F.mem_dl hE₁ hζ.1 hζδ
  obtain ⟨μ, S, hμM, hSM, hμδ, hdμ, hμ, hS⟩ : ∃ μ S, μ ∈ F.sb hE₂ ∧ S ∈ F.sb hE₂ ∧ μ ∈ F.δ ∧ dl F.δ y ∈ μ ∧
      IsMeas μ ∧ IsSplitting μ ζ S := by
    have h4 : DP2 (fun c : Fin 3 → F.sb hE₂ => ∃ μ S, μ ∈ c 0 ∧ dl (c 0) (c 1) ∈ μ ∧ IsMeas μ ∧ IsSplitting μ (c 2) S)
        fun c : Fin 3 → V => ∃ μ S, μ ∈ c 0 ∧ dl (c 0) (c 1) ∈ μ ∧ IsMeas μ ∧ IsSplitting μ (c 2) S := by
      unfold IsMeas IsSplitting StatO cofw dl IsInacc IsReg IsLim IsOrd SizeLt LeC IsInj IsFunc app ran prod opair succ
      prove_same
    have h5 : DP2 (fun c : Fin 5 → F.sb hE₂ => c 3 ∈ c 0 ∧ dl (c 0) (c 1) ∈ c 3 ∧ IsMeas (c 3) ∧
        IsSplitting (c 3) (c 2) (c 4))
        fun c : Fin 5 → V => c 3 ∈ c 0 ∧ dl (c 0) (c 1) ∈ c 3 ∧ IsMeas (c 3) ∧ IsSplitting (c 3) (c 2) (c 4) := by
      unfold IsMeas IsSplitting StatO cofw dl IsInacc IsReg IsLim IsOrd SizeLt LeC IsInj IsFunc app ran prod opair succ
      prove_same
    obtain ⟨μ', hμ', h6, h7⟩ := F.exists_isMeas hdy
    obtain ⟨S', hS'⟩ := exists_splitting h7.1.smallCard (h7.1.1.1.1.trans (hδO.mem hdy |>.trans hζd hd₁y) h6)
    obtain ⟨μ, S, h8⟩ := (h4.map (Sub.inc _) ![⟨F.δ, F.δ_sub _⟩, ⟨y, hy, hyΘ⟩, ⟨ζ, hζ₂⟩]).1 ⟨μ', S', hμ', h6, h7, hS'⟩
    exact ⟨μ, S, μ.2, S.2, (h5.map (Sub.inc _) ![⟨F.δ, F.δ_sub _⟩, ⟨y, hy, hyΘ⟩, ⟨ζ, hζ₂⟩, μ, S]).2 h8⟩
  -- a normal measure on `μ`
  obtain ⟨N, hNM, hN⟩ : ∃ N, N ∈ F.sb hE₂ ∧ IsNormalMeasure N μ μ := by
    have h4 : DP2 (fun c : Fin 1 → F.sb hE₂ => ∃ N, IsNormalMeasure N (c 0) (c 0))
        fun c : Fin 1 → V => ∃ N, IsNormalMeasure N (c 0) (c 0) := by prove_same
    have h5 : DP2 (fun c : Fin 2 → F.sb hE₂ => IsNormalMeasure (c 0) (c 1) (c 1))
        fun c : Fin 2 → V => IsNormalMeasure (c 0) (c 1) (c 1) := by prove_same
    obtain ⟨N, hN⟩ := (h4.map (Sub.inc _) ![⟨μ, hμM⟩]).1 hμ.2
    exact ⟨N, N.2, (h5.map (Sub.inc _) ![N, ⟨μ, hμM⟩]).2 hN⟩
  have hμi := hμ.1
  have hμO := hμi.1.1.1
  have hμs := hμi.smallCard
  have hY₂μ : SizeLt Y₂ μ := hμs.of_countable (hκ.sizeLt_iff.1 hs₂)
  obtain ⟨ξ, hξ, hgξ⟩ := hgb.2.2 x hxz
  -- the chain
  obtain ⟨C, hC⟩ := exists_choice (Pk μ μ)
  let Mc : V → V := chain (Vs F.Λ) F.g F.c N μ C Y₂
  let sd : V → V := fun i => seed N μ C (Mc i)
  have hch : ∀ i, i ∈ μ → IsElem (Vs F.Λ) F.g F.c (Mc i) ∧ SizeLt (Mc i) μ ∧ IsSeed N μ (Mc i) (sd i) :=
    fun i hi => isElem_chain F.alg hμi hN hC hE₂ hY₂μ hNM.1 hi
  have hYM : ∀ i, Y₂ ⊆ Mc i := fun i z hz => mem_chain.2 (.inl hz)
  have hsd : ∀ i, i ∈ μ → sd i ∈ μ ∧ Mc i ∩ μ ⊆ sd i := fun i hi =>
    IsSeed.mem F.alg hμi hN (hch i hi).1 (hYM i N hNM.1) (hch i hi).2.2
  have hsM : ∀ i j, i ∈ μ → j ∈ i → sd j ∈ Mc i := fun i j hi hj => by
    have hjμ := hμO.trans hj hi
    have hsB : sd j ∈ Vs F.Λ := F.VsΘ_subset _ (F.ord_memΘ (F.limΘ.1.trans (hδO.trans (hsd j hjμ).1 hμδ) F.δ_memΘ))
    exact mem_chain.2 (.inr ⟨j, hj, subset_hul_right F.alg (hch j hjμ).1.1 (fun z hz => by
      rw [mem_upair, or_self] at hz; exact hz ▸ hsB) (hch j hjμ).1.2.1 _ (mem_upair.2 (.inl rfl))⟩)
  have hss : ∀ i j, i ∈ μ → j ∈ i → sd j ∈ sd i := fun i j hi hj =>
    (hsd i hi).2 _ (mem_inter.2 ⟨hsM i j hi hj, (hsd j (hμO.trans hj hi)).1⟩)
  have hsge : ∀ i, i ∈ μ → i ⊆ sd i := fun i hi =>
    mem_induction (P := fun i => i ∈ μ → i ⊆ sd i) (by prove_def) (fun i ih hi j hj => by
      have hjμ := hμO.trans hj hi
      exact (hμO.mem hjμ).mem_of_subset_of_mem (hμO.mem (hsd i hi).1) (ih j hj hjμ) (hss i j hi hj)) i hi
  -- a closure point in the stationary set that codes `x`
  obtain ⟨i, hiS, hiμ, hi0, hicl⟩ := (hS.1 ξ hξ).2 (lam μ fun β => sd (succ β)) ((isFn_lam _).isFunc fun β hβ => by
    rw [app_lam hβ]; exact (hsd _ (hμs.succ_mem hβ)).1)
  have hiO := hμO.mem hiμ
  have hsuc : ∀ j, j ∈ i → sd (succ j) ∈ i := fun j hj => by
    have := hicl j hj
    rwa [app_lam (hμO.trans hj hiμ)] at this
  have hsi : ∀ j, j ∈ i → sd j ∈ i := fun j hj =>
    hiO.trans (hss _ j (hμs.succ_mem (hμO.trans hj hiμ)) (by simp)) (hsuc j hj)
  have hMi : Mc i ∩ μ ⊆ i := fun γ hγ => by
    obtain ⟨hγM, hγμ⟩ := mem_inter.1 hγ
    rcases mem_chain.1 hγM with h | ⟨j, hj, h⟩
    · obtain ⟨j, hj⟩ := hi0
      exact hiO.trans ((hsd j (hμO.trans hj hiμ)).2 γ (mem_inter.2 ⟨hYM j γ h, hγμ⟩)) (hsi j hj)
    · exact hiO.trans ((hsd _ (hμs.succ_mem (hμO.trans hj hiμ))).2 γ (mem_inter.2 ⟨mem_chain.2
        (.inr ⟨j, by simp, h⟩), hγμ⟩)) (hsuc j hj)
  -- no element of `V_{δ(Y₁)}` is added
  have hdag : ∀ i, i ∈ μ → ∀ z, z ∈ Mc i → z ∈ Vs (dl F.δ Y₁) → z ∈ Y₁ := fun i hi =>
    mem_induction (P := fun i => i ∈ μ → ∀ z, z ∈ Mc i → z ∈ Vs (dl F.δ Y₁) → z ∈ Y₁) (by prove_def)
      (fun i ih hi z hz hzV => by
        rcases mem_chain.1 hz with h | ⟨j, hj, h⟩
        · exact (h3.mem_iff hzV).2 h
        · have hjμ := hμO.trans hj hi
          obtain ⟨α, hα, hzα⟩ := mem_sUnion.1 ((mem_Vs (isOrd_dl hδO _)).1 hzV)
          obtain ⟨hαY, hαδ⟩ := mem_inter.1 hα
          have hαμ : α ∈ μ := hμO.trans ((hδO.mem hdy).trans (F.mem_dl hE₁ hαY hαδ) hd₁y) hdμ
          have hVα : Vs α ∈ Y₁ := (Sub.Vs_mem (M := F.sb hE₁) ⟨hαY, F.ord_memΘ (F.limΘ.1.trans hαδ F.δ_memΘ)⟩).1
          exact ih j hj hjμ z (IsSeed.hul_inter F.alg hμi hN (hch j hjμ).1 (hYM j N hNM.1) (hch j hjμ).2.2 hαμ
            (hYM j _ (h3.1 _ hVα)) h ((mem_Vs (hδO.mem hαδ)).2 hzα)) hzV) i hi
  -- the hull of a countable cofinal set
  obtain ⟨-, a, haω, hai, hac⟩ := mem_cofw.1 ((hS.1 ξ hξ).1 i hiS)
  have hTM : Y₂ ∪ repl a sd ⊆ Mc i := fun z hz => by
    rcases mem_union.1 hz with h | h
    · exact hYM i z h
    · obtain ⟨η, hη, rfl⟩ := (mem_repl).1 h
      exact hsM i η hiμ (hai η hη)
  have hT0 : ∃ y, y ∈ Y₂ ∪ repl a sd := ⟨y, mem_union.2 (.inl hy)⟩
  have hZM := Hull_subset hTM (hch i hiμ).1
  have hZE := isElem_Hull F.alg (Subset.trans hTM (hch i hiμ).1.1) hT0
  have hYZ : Y₂ ⊆ Hull (Vs F.Λ) F.g F.c (Y₂ ∪ repl a sd) := fun z hz => subset_Hull z (mem_union.2 (.inl hz))
  have hZs := sizeLt_Hull (B := Vs F.Λ) (g := F.g) (c := F.c) F.smallκ
    (F.smallκ.union hs₂ (SmallCard.repl (F := sd) (by prove_def) (F.smallκ.of_countable haω)))
  have hsup : sUnion (Hull (Vs F.Λ) F.g F.c (Y₂ ∪ repl a sd) ∩ μ) = i := ext fun β => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨γ, hγ, hβ⟩
      obtain ⟨h4, h5⟩ := mem_inter.1 hγ
      exact hiO.trans hβ (hMi γ (mem_inter.2 ⟨hZM γ h4, h5⟩))
    · intro hβ
      obtain ⟨η, hη, h4⟩ := hac β hβ
      have hημ := hμO.trans (hai η hη) hiμ
      exact ⟨sd η, mem_inter.2 ⟨subset_Hull _ (mem_union.2 (.inr ((mem_repl).2 ⟨η, hη, rfl⟩))), (hsd η hημ).1⟩,
        hsge η hημ β h4⟩
  refine ⟨_, mem_xP.2 ⟨hZE, hZs⟩, .trans hδO (.of_mem (Subset.trans h3.1 hYZ) fun z hz hzV =>
    hdag i hiμ z (hZM z hz) hzV) h1, z, g, ζ, μ, S, ⟨hYZ z (h3.1 z hz), hYZ g (h3.1 g hg.1), hYZ ζ (h3.1 ζ hζ.1),
      hYZ μ hμM.1, mem_inter.2 ⟨hYZ S hSM.1, hSM.2⟩⟩, ⟨hxz, hzP, hζδ, hgb⟩, ⟨hμO.trans ((hδO.mem hdy).trans hζd hd₁y) hdμ, hμδ, hμ, hS⟩,
      ξ, hξ, hgξ, by rw [hsup]; exact hiS⟩

end Frame

end UltimateL
