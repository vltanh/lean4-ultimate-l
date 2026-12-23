module

public import UltimateL.Section2.Frame

/-!
# The capturing lemma

Let `A` be a predense set of the tower `P`. A set `X` *captures* `A` when `X ∩ ⋃ b ∈ b` for some `b ∈ A ∩ X`. Every
condition `X` of `𝕏^*` with `A ∈ X` has an extension that captures `A` (`Frame.capturing`).

As in Woodin's analysis of semiproperness of predense sets, a set `M ⊆ V_{δ+1}` is *good* when it has an end-extension
that captures `A`. The good sets contain the closure points of a function (`Frame.exists_good`): otherwise the bad sets
form a stationary set, whose image by Magidor's reflection is a condition of the tower, compatible with some `b ∈ A`,
and this gives an end-extension of a bad set that captures `b`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A limit ordinal of the form `α + ω`. -/
theorem exists_add_omega {α : V} (hα : IsOrd α) :
    ∃ l : V, IsLim l ∧ α ∈ l ∧ ∀ β, β ∈ l → ∃ k, k ∈ (omega : V) ∧ β ⊆ addN α k ∧ addN α k ∈ l := by
  have hO : ∀ k, k ∈ (omega : V) → IsOrd (addN α k) := fun k hk =>
    omega_induction (P := fun k => IsOrd (addN α k)) (by unfold addN; prove_def) (by rwa [addN_zero])
      (fun k _ ih => by rw [addN_succ]; exact ih.succ) hk
  have hl : ∀ z, z ∈ bigU (omega : V) (addN α) ↔ ∃ k, k ∈ (omega : V) ∧ z ∈ addN α k := fun z =>
    mem_bigU (V := V) (by unfold addN; prove_def)
  have h1 : ∀ k, k ∈ (omega : V) → addN α k ∈ bigU (omega : V) (addN α) := fun k hk =>
    (hl _).2 ⟨_, succ_mem_omega hk, by rw [addN_succ]; simp⟩
  have h2 : ∀ β, β ∈ bigU (omega : V) (addN α) → ∃ k, k ∈ (omega : V) ∧ β ∈ addN α k := fun β hβ => (hl β).1 hβ
  have h3 : IsOrd (bigU (omega : V) (addN α)) := by
    rw [bigU]
    refine isOrd_sUnion fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := (mem_repl (V := V) (by unfold addN; prove_def)).1 hx
    exact hO k hk
  refine ⟨_, ⟨h3, ⟨_, h1 ∅ empty_mem_omega⟩, fun β hβ => ?_⟩, by
    have := h1 ∅ empty_mem_omega; rwa [addN_zero] at this, fun β hβ => ?_⟩
  · obtain ⟨k, hk, h4⟩ := h2 β hβ
    refine (hl _).2 ⟨_, succ_mem_omega hk, ?_⟩
    rw [addN_succ]
    exact ((h3.mem hβ).succ).mem_of_subset_of_mem (hO k hk).succ (fun z hz => by
      rcases mem_succ.1 hz with h | rfl
      · exact (hO k hk).trans h h4
      · exact h4) (by simp)
  · obtain ⟨k, hk, h4⟩ := h2 β hβ
    exact ⟨k, hk, (hO k hk).1 β h4, h1 k hk⟩

/-- Every set is in an algebra. -/
theorem exists_isAlg_mem (a : V) : ∃ l g : V, IsLim l ∧ a ∈ Vs l ∧ IsAlg (Vs l) g a := by
  obtain ⟨l, hl, h, -⟩ := exists_add_omega (isOrd_rk a)
  obtain ⟨g, hg⟩ := exists_isAlg hl
  have ha := (mem_Vs hl.1).2 h
  exact ⟨l, g, hl, ha, hg a ha⟩

namespace Sub

variable {M : L.ElementarySubstructure V}

theorem singleton_mem {x : V} (hx : x ∈ M) : upair x x ∈ M := 
  mem_of₁ (F := fun x => upair x x) (F' := fun x => upair x x) (by prove_same) hx

/-- The finite subsets of `M` are elements of `M`. -/
theorem fins_mem {m : V} (hm : ∀ x, x ∈ m ↔ x ∈ M) {s Y : V} (hs : s ∈ fins Y) (hY : Y ⊆ m) : s ∈ M :=
  (hm s).1 (fins_induction (P := fun s => s ∈ m) ((hm _).2 empty_mem) (fun s x _ hx ih =>
    (hm _).2 (union_mem ((hm s).1 ih) (singleton_mem ((hm x).1 (hY x hx))))) hs)

theorem rk_mem {x : V} (hx : x ∈ M) : rk x ∈ M := mem_of₁ (F := rk) (by prove_same) hx

/-- The trace of `M` on a set of `M` is closed under the functions of `M` on finite sets. -/
theorem closedUnder {m : V} (hm : ∀ x, x ∈ m ↔ x ∈ M) {F Z : V} (hF : IsFunc F (fins Z) (fins Z)) (hFM : F ∈ M) :
    ClosedUnder F (m ∩ Z) := fun s hs z hz => by
  have h1 := hF.app_mem (fins_mono (fun z hz => (mem_inter.1 hz).2) s hs)
  exact mem_inter.2 ⟨(hm z).2 (subset_of_countable hm (app_mem hFM (fins_mem hm hs fun z hz => (mem_inter.1 hz).1))
    (fins_leC_omega h1) z hz), fins_subset h1 z hz⟩

end Sub

end SetModel

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- `M ⊆ V_{δ+1}` has a small end-extension, closed under pairs of elements of `V_δ` and under application, that
captures an element of `A`. -/
def Good (δ κ A M : V) : Prop :=
  ∃ N, N ⊆ Vs (succ δ) ∧ SizeLt N κ ∧ M ⊆ N ∧ (∀ z, z ∈ N → z ∈ Vs (dl δ M) → z ∈ M) ∧
    (∀ x, x ∈ N → ∀ y, y ∈ N → x ∈ Vs δ → y ∈ Vs δ → opair x y ∈ N) ∧
    (∀ f, f ∈ N → ∀ y, y ∈ N → app f y ∈ N) ∧ ∃ b, b ∈ A ∧ b ∈ N ∧ N ∩ sUnion b ∈ b

@[defn] protected theorem DP.good {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => Good (f c) (g c) (h c) (k c) := by unfold Good; prove_def

namespace Frame

variable (F : Frame V)

/-- The conditions of the tower of the frame. -/
noncomputable abbrev P : V := condK F.κ F.δ

theorem Vs_succδ : Vs (succ F.δ) = power (Vs F.δ) := Vs_succ F.ordδ

theorem Vsδ_trans : IsTrans (Vs F.δ) := isTrans_Vs F.ordδ

theorem Vsδ_sub {z : V} (hz : z ∈ Vs F.δ) : z ∈ Vs (succ F.δ) := by
  rw [Vs_succδ]; exact mem_power.2 (F.Vsδ_trans z hz)

theorem sUnion_subset {a : V} (ha : a ∈ Vs F.δ) : sUnion a ⊆ Vs F.δ := fun z hz => by
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  exact F.Vsδ_trans y (F.Vsδ_trans a ha y hy) z hz

/-- The set `V_{δ+1}` is closed under application. -/
theorem app_mem_Vs_succ {f y : V} (hf : f ∈ Vs (succ F.δ)) : app f y ∈ Vs (succ F.δ) := by
  rw [Vs_succδ, mem_power] at hf ⊢
  intro z hz
  obtain ⟨w, hw, hz⟩ := mem_app.1 hz
  have h1 := F.Vsδ_trans _ (F.Vsδ_trans _ (hf _ hw) (upair y w) (by simp [opair])) w (by simp)
  exact F.Vsδ_trans w h1 z hz

/-- The closure points of a function on `V_{δ+1}` are good. -/
theorem exists_good {A : V} (hA : Predense F.P A) : ∃ E, IsFunc E (fins (Vs (succ F.δ))) (fins (Vs (succ F.δ))) ∧
    ∀ x, x ∈ Pk F.κ (Vs (succ F.δ)) → ClosedUnder E x → Good F.δ F.κ A x := by
  have hT : sUnion (Pk F.κ (Vs (succ F.δ))) = Vs (succ F.δ) := ext fun z => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨x, hx, hz⟩; exact (mem_Pk.1 hx).1 z hz
    · exact fun hz => ⟨upair z z, mem_Pk.2 ⟨fun w hw => by
        rw [mem_upair, or_self] at hw; exact hw ▸ hz, F.smallκ.singleton z⟩, by simp⟩
  suffices h : ¬ (IsStat (sep (Pk F.κ (Vs (succ F.δ))) fun M => ¬ Good F.δ F.κ A M) ∧
      sUnion (sep (Pk F.κ (Vs (succ F.δ))) fun M => ¬ Good F.δ F.κ A M) = sUnion (Pk F.κ (Vs (succ F.δ)))) by
    obtain ⟨E, hE, h1⟩ := exists_avoid (by prove_def) h
    rw [hT] at hE
    exact ⟨E, hE, fun x hx hcl => by_contra fun hb => h1 x hx hb hcl⟩
  rintro ⟨hst, hU⟩
  rw [hT] at hU
  set a := sep (Pk F.κ (Vs (succ F.δ))) fun M => ¬ Good F.δ F.κ A M with ha
  have hmem : ∀ x, x ∈ a ↔ x ∈ Pk F.κ (Vs (succ F.δ)) ∧ ¬ Good F.δ F.κ A x := fun x => mem_sep
  have hδT : F.δ ∈ F.Θ := F.δ_memΘ
  have hTΘ : Vs (succ F.δ) ∈ Vs F.Θ := Vs_mem_Vs F.limΘ (F.limΘ.2.2 _ hδT)
  have haΘ : a ∈ Vs F.Θ := isTrans_mem_Vs F.limΘ (fun x hx => mem_power.2 (mem_Pk.1 ((hmem x).1 hx).1).1)
    (power_mem_Vs F.limΘ hTΘ)
  -- the reflection
  obtain ⟨r, hr⟩ := F.sc.exists_reflection F.alg F.limΘ F.skΘ F.refl hδT (opair_mem_Vs F.limΘ haΘ F.κ_memΘ)
  have ham : a ∈ r.M := by
    have := Sub.mem_of₁ (F := pfst) (F' := pfst) (by unfold pfst opair; prove_same) hr
    rwa [pfst_opair] at this
  have hκm : F.κ ∈ r.M := by
    have := Sub.mem_of₁ (F := psnd) (F' := psnd) (by unfold psnd opair; prove_same) hr
    rwa [psnd_opair] at this
  have hδ' : r.m ∩ F.δ ∈ F.δ := r.inter_mem
  have hδO := F.ordδ
  have hκ' : r.ι ⟨F.κ, hκm⟩ ⊆ F.κ := by
    rw [r.ι_apply]
    rcases F.κ_mem_or with h | h
    · change col r.m F.κ ⊆ F.κ
      rw [h, r.col_δ hδO]; exact fun z hz => (mem_inter.1 hz).2
    · change col r.m F.κ ⊆ F.κ
      have h1 : F.κ ∈ r.m ∩ F.δ := mem_inter.2 ⟨(r.mem_m _).2 hκm, h⟩
      rw [r.col_self (fun z hz => ?_) hδO]
      · exact Subset.refl _
      · rw [SetModel.mem_Vs (hδO.mem hδ'), rk_ord ((hδO.mem h).mem hz)]
        exact (hδO.mem hδ').trans hz h1
  have hsub : ∀ x, x ∈ r.M → SizeLt x F.δ → ∀ z, z ∈ x → z ∈ r.M := fun x hx hs =>
    Sub.subset_of_sizeLt r.δ_mem (fun α hα hαM ξ hξ => (r.mem_m ξ).1 (mem_inter.1 ((hδO.mem hδ').1 α
      (mem_inter.2 ⟨(r.mem_m α).2 hαM, hα⟩) ξ hξ)).1) hx hs
  -- the image of the set of bad sets is a condition
  have ha' : r.ι ⟨a, ham⟩ ∈ F.P := by
    refine mem_condK.2 ⟨r.mem_Vs ⟨a, ham⟩, r.ι_full.isStat_iff.2 ?_, fun x hx => ?_⟩
    · exact ((by unfold IsStat SetModel.ClosedUnder IsFunc fins app ran prod opair; prove_same :
        DP2 (fun c : Fin 1 → r.M => IsStat (c 0)) fun c : Fin 1 → V => IsStat (c 0)).map (Sub.inc r.M)
          ![⟨a, ham⟩]).1 hst
    · obtain ⟨x, hx', rfl⟩ := r.ι.mem_map.1 hx
      have h1 : SizeLt x (⟨F.κ, hκm⟩ : r.M) :=
        ((by unfold SizeLt LeC IsInj IsFunc app ran prod opair; prove_same :
          DP2 (fun c : Fin 2 → r.M => SizeLt (c 0) (c 1)) fun c : Fin 2 → V => SizeLt (c 0) (c 1)).map
            (Sub.inc r.M) ![x, ⟨F.κ, hκm⟩]).1 (mem_Pk.1 ((hmem x).1 (Sub.coe_mem.2 hx')).1).2
      obtain ⟨α, hα, h2⟩ := r.ι_full.sizeLt_iff.2 h1
      exact ⟨α, hκ' α hα, h2⟩
  obtain ⟨b, hbA, d, hd, hda, hdb⟩ := hA.2 _ ha'
  obtain ⟨hdV, hdst, hdκ⟩ := mem_condK.1 hd
  -- a small elementary submodel that captures `d`
  let I : V := repl r.m fun z => opair (col r.m z) z
  have hI : ∀ p, p ∈ I ↔ ∃ z, z ∈ r.m ∧ p = opair (col r.m z) z := fun p => mem_repl
  have hinj : ∀ z w, z ∈ r.m → w ∈ r.m → col r.m z = col r.m w → z = w := fun z w hz hw h =>
    congrArg Subtype.val (r.ι.inj (a₁ := ⟨z, (r.mem_m z).1 hz⟩) (a₂ := ⟨w, (r.mem_m w).1 hw⟩) h)
  have hIapp : ∀ z, z ∈ r.m → app I (col r.m z) = z := fun z hz => ext fun w => by
    rw [mem_app]
    constructor
    · rintro ⟨y, hy, hw⟩
      obtain ⟨z', hz', h⟩ := (hI _).1 hy
      obtain ⟨h1, rfl⟩ := opair_inj.1 h
      rwa [hinj z y hz hz' h1]
    · exact fun hw => ⟨z, (hI _).2 ⟨z, hz, rfl⟩, hw⟩
  obtain ⟨Λ, g, hΛ, hpΛ, hB⟩ := exists_isAlg_mem (opair (upair I b) d)
  have hSΛ : upair I b ∈ Vs Λ := by simpa using hB.pfst_mem hpΛ
  have hdΛ : d ∈ Vs Λ := by simpa using hB.psnd_mem hpΛ
  obtain ⟨N, hN, hSN, hNκ, hNd⟩ := hdst.exists_isElem hB F.smallκ hdκ (hB.trans _ (sUnion_mem_Vs hΛ hdΛ))
    (hB.trans _ hSΛ) ⟨I, by simp⟩ (fins_leC_omega (X := upair I b) (by
      have := union_mem_fins (singleton_mem_fins (X := upair I b) (x := I) (by simp))
        (singleton_mem_fins (X := upair I b) (x := b) (by simp))
      rwa [show upair I I ∪ upair b b = upair I b from ext fun z => by simp] at this))
  have hNsk := isElem_iff.1 hN
  have hIN : I ∈ N := hSN I (by simp)
  have hbN : b ∈ N := hSN b (by simp)
  have hNa : N ∩ sUnion (r.ι ⟨a, ham⟩) ∈ r.ι ⟨a, ham⟩ := by
    have := hda.2 _ hNd
    rwa [show N ∩ sUnion d ∩ sUnion (r.ι ⟨a, ham⟩) = N ∩ sUnion (r.ι ⟨a, ham⟩) from ext fun z => by
      simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hda.1 z h.2⟩, h.2⟩⟩] at this
  have hNb : N ∩ sUnion b ∈ b := by
    have := hdb.2 _ hNd
    rwa [show N ∩ sUnion d ∩ sUnion b = N ∩ sUnion b from ext fun z => by
      simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hdb.1 z h.2⟩, h.2⟩⟩] at this
  -- the trace of `N` is the image of a bad set `M`
  obtain ⟨M, hMa, hM⟩ := r.ι.mem_map.1 hNa
  have hMa' : (M : V) ∈ a := Sub.coe_mem.2 hMa
  obtain ⟨hMP, hbad⟩ := (hmem _).1 hMa'
  obtain ⟨hMT, hMκ⟩ := mem_Pk.1 hMP
  have hMm : ∀ z, z ∈ (M : V) → z ∈ r.m := fun z hz => (r.mem_m z).2 (hsub _ M.2 (F.sizeLt_δ hMκ) z hz)
  have hcol : ∀ z, z ∈ r.m → (col r.m z ∈ N ∧ col r.m z ∈ sUnion (r.ι ⟨a, ham⟩) ↔ z ∈ (M : V)) := fun z hz => by
    rw [← mem_inter, hM, r.ι_apply]
    constructor
    · intro h
      obtain ⟨y, hy, hym, h⟩ := mem_col.1 h
      exact hinj z y hz hym h ▸ hy
    · exact fun h => col_mem_col h hz
  have hUa : sUnion (r.ι ⟨a, ham⟩) = col r.m (Vs (succ F.δ)) := by
    rw [← r.ι.map_sUnion, r.ι_apply]
    congr 1
    rw [← hU]
    exact ((by prove_same : DT2 (fun c : Fin 1 → r.M => sUnion (c 0)) fun c : Fin 1 → V => sUnion (c 0)).map
      (Sub.inc r.M) ![⟨a, ham⟩]).symm
  refine hbad ⟨N ∩ Vs (succ F.δ), fun z hz => (mem_inter.1 hz).2,
    SmallCard.subset (fun z hz => (mem_inter.1 hz).1) hNκ, fun z hz => mem_inter.2 ⟨?_, hMT z hz⟩, fun z hz hzV => ?_,
    fun x hx y hy hxV hyV => mem_inter.2 ⟨hN.2.2.1 x y (mem_inter.1 hx).1 (mem_inter.1 hy).1, ?_⟩,
    fun f hf y hy => mem_inter.2 ⟨hNsk.app_mem hΛ hB (mem_inter.1 hf).1 (mem_inter.1 hy).1, ?_⟩,
    b, hbA, mem_inter.2 ⟨hbN, ?_⟩, ?_⟩
  · have := hNsk.app_mem hΛ hB hIN ((hcol z (hMm z hz)).2 hz).1
    rwa [hIapp z (hMm z hz)] at this
  · obtain ⟨hzN, hzT⟩ := mem_inter.1 hz
    have hdl : dl F.δ M ⊆ r.m ∩ F.δ := fun ξ hξ => by
      obtain ⟨α, hα, hξ⟩ := mem_sUnion.1 hξ
      obtain ⟨hαM, hαδ⟩ := mem_inter.1 hα
      exact (hδO.mem hδ').1 α (mem_inter.2 ⟨hMm α hαM, hαδ⟩) ξ hξ
    have hz' : z ∈ Vs (r.m ∩ F.δ) := Vs_mono (isOrd_dl hδO _) (hδO.mem hδ') hdl z hzV
    have hzm : z ∈ r.m := r.Vs_subset z hz'
    have hzc : col r.m z = z := r.col_self (isTrans_Vs (hδO.mem hδ') z hz') hδO
    refine (hcol z hzm).1 ⟨by rwa [hzc], ?_⟩
    rw [hUa]
    exact col_mem_col hzT hzm
  · exact F.Vsδ_sub (opair_mem_Vs F.sc.isLim hxV hyV)
  · exact F.app_mem_Vs_succ (mem_inter.1 hf).2
  · exact F.Vsδ_sub (mem_condK.1 (hA.1 b hbA)).1
  · rwa [show N ∩ Vs (succ F.δ) ∩ sUnion b = N ∩ sUnion b from ext fun z => by
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, F.Vsδ_sub (F.sUnion_subset (mem_condK.1 (hA.1 b hbA)).1 z h.2)⟩, h.2⟩⟩]

theorem mem_Vs_dl {X z : V} (hX : IsElem (Vs F.Λ) F.g F.c X) (hz : z ∈ X) (hzV : z ∈ Vs F.δ) :
    z ∈ Vs (dl F.δ X) := by
  have hzM : z ∈ F.sb hX := ⟨hz, F.Vsl_subset z (F.Vsδ_subset z hzV)⟩
  have h1 := (mem_Vs F.ordδ).1 hzV
  refine (mem_Vs (isOrd_dl F.ordδ X)).2 (mem_sUnion.2 ⟨succ (rk z), mem_inter.2 ⟨(Sub.succ_mem
    (Sub.rk_mem hzM)).1, F.sc.isLim.2.2 _ h1⟩, by simp⟩)

/-- `X` captures the condition `b`. -/
def Captures (X b : V) : Prop := b ∈ X ∧ X ∩ sUnion b ∈ b

/-- An end-extension captures the conditions that `X` captures. -/
theorem captures_mono {X Y b : V} (hX : IsElem (Vs F.Λ) F.g F.c X) (h : EndExt F.δ Y X) (hb : b ∈ Vs F.δ)
    (hXb : Captures X b) : Captures Y b := by
  refine ⟨h.1 b hXb.1, ?_⟩
  have h1 := F.mem_Vs_dl hX hXb.1 hb
  have h2 := isTrans_Vs (isOrd_dl F.ordδ X)
  rw [show Y ∩ sUnion b = X ∩ sUnion b from ext fun z => by
    simp only [mem_inter]
    refine and_congr_left fun hz => (h.mem_iff ?_).symm
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    exact h2 y (h2 b h1 y hy) z hz]
  exact hXb.2

/-- **Lemma** (`lemma:capturing`). If `A ∈ X` is predense in the tower, in particular if it is a maximal antichain,
then `X` has an extension that captures an element of `A`. -/
theorem capturing {X A : V} (hX : X ∈ xP F.κ (Vs F.Λ) F.g F.c) (hA : Predense F.P A) (hAX : A ∈ X) :
    ∃ Y, Y ∈ xP F.κ (Vs F.Λ) F.g F.c ∧ EndExt F.δ Y X ∧ ∃ b, b ∈ A ∧ Captures Y b := by
  obtain ⟨hE, hs⟩ := mem_xP.1 hX
  have hsk := isElem_iff.1 hE
  have hm := F.mem_inter_sb hE
  have hδT : F.δ ∈ F.Θ := F.δ_memΘ
  have hVδ : Vs F.δ ∈ Vs F.Θ := Vs_mem_Vs F.limΘ hδT
  have hTΘ : Vs (succ F.δ) ∈ Vs F.Θ := Vs_mem_Vs F.limΘ (F.limΘ.2.2 _ hδT)
  have hAM : A ∈ F.sb hE := ⟨hAX, isTrans_mem_Vs F.limΘ (fun b hb => (mem_condK.1 (hA.1 b hb)).1) hVδ⟩
  have hTM : Vs (succ F.δ) ∈ F.sb hE := Sub.Vs_mem (Sub.succ_mem (F.δ_sub hsk))
  -- a function as in `exists_good` in `X`
  obtain ⟨E, hEM, hE1, hE2⟩ : ∃ E, E ∈ F.sb hE ∧ IsFunc E (fins (Vs (succ F.δ))) (fins (Vs (succ F.δ))) ∧
      ∀ x, x ∈ Pk F.κ (Vs (succ F.δ)) → SetModel.ClosedUnder E x → Good F.δ F.κ A x := by
    have key : DP2 (fun c : Fin 4 → F.sb hE => IsFunc (c 3) (fins (Vs (succ (c 0)))) (fins (Vs (succ (c 0)))) ∧
        ∀ x, x ∈ Pk (c 1) (Vs (succ (c 0))) → SetModel.ClosedUnder (c 3) x → Good (c 0) (c 1) (c 2) x)
        fun c : Fin 4 → V => IsFunc (c 3) (fins (Vs (succ (c 0)))) (fins (Vs (succ (c 0)))) ∧
        ∀ x, x ∈ Pk (c 1) (Vs (succ (c 0))) → SetModel.ClosedUnder (c 3) x → Good (c 0) (c 1) (c 2) x := by
      unfold Good dl SetModel.ClosedUnder Pk SizeLt LeC IsInj IsFunc fins app ran prod opair succ; prove_same
    have key' : DP2 (fun c : Fin 3 → F.sb hE => ∃ E, IsFunc E (fins (Vs (succ (c 0)))) (fins (Vs (succ (c 0)))) ∧
        ∀ x, x ∈ Pk (c 1) (Vs (succ (c 0))) → SetModel.ClosedUnder E x → Good (c 0) (c 1) (c 2) x)
        fun c : Fin 3 → V => ∃ E, IsFunc E (fins (Vs (succ (c 0)))) (fins (Vs (succ (c 0)))) ∧
        ∀ x, x ∈ Pk (c 1) (Vs (succ (c 0))) → SetModel.ClosedUnder E x → Good (c 0) (c 1) (c 2) x := by
      unfold Good dl SetModel.ClosedUnder Pk SizeLt LeC IsInj IsFunc fins app ran prod opair succ; prove_same
    obtain ⟨E, h⟩ := (key'.map (Sub.inc (F.sb hE))
      ![⟨F.δ, F.δ_sub hsk⟩, ⟨F.κ, F.κ_sub hsk⟩, ⟨A, hAM⟩]).1 (F.exists_good hA)
    exact ⟨E, E.2, (key.map (Sub.inc (F.sb hE)) ![⟨F.δ, F.δ_sub hsk⟩, ⟨F.κ, F.κ_sub hsk⟩, ⟨A, hAM⟩, E]).2 h⟩
  -- so the trace of `X` is good
  have hXT : X ∩ Vs F.Θ ∩ Vs (succ F.δ) = X ∩ Vs (succ F.δ) := ext fun z => by
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, isTrans_Vs F.limΘ.1 _ hTΘ z h.2⟩, h.2⟩⟩
  obtain ⟨N, hNT, hNκ, hXN, hNe, hNp, hNa, b, hbA, hbN, hNb⟩ := hE2 (X ∩ Vs (succ F.δ)) (mem_Pk.2
    ⟨fun z hz => (mem_inter.1 hz).2, SmallCard.subset (fun z hz => (mem_inter.1 hz).1) hs⟩)
    (hXT ▸ Sub.closedUnder hm hE1 hEM)
  have hδsub : F.δ ⊆ Vs (succ F.δ) := fun z hz => F.Vsδ_sub (F.δ_subset z hz)
  rw [dl_inter hδsub] at hNe
  have hbV : b ∈ Vs F.δ := (mem_condK.1 (hA.1 b hbA)).1
  have hVδB : Vs F.δ ⊆ Vs F.Λ := Subset.trans F.Vsδ_subset (Subset.trans F.Vsl_subset F.VsΘ_subset)
  have hWB : N ∩ Vs F.δ ⊆ Vs F.Λ := fun z hz => hVδB z (mem_inter.1 hz).2
  have hW0 : ∃ y, y ∈ N ∩ Vs F.δ := ⟨b, mem_inter.2 ⟨hbN, hbV⟩⟩
  have hY := isElem_hul_pair F.alg hE hWB hW0 fun x y hx hy => mem_inter.2 ⟨hNp x (mem_inter.1 hx).1 y
    (mem_inter.1 hy).1 (mem_inter.1 hx).2 (mem_inter.1 hy).2, opair_mem_Vs F.sc.isLim (mem_inter.1 hx).2 (mem_inter.1 hy).2⟩
  -- the hull adds no element of `V_δ` to `N`
  have key : ∀ z, z ∈ hul (Vs F.Λ) F.g F.c X (N ∩ Vs F.δ) → z ∈ Vs F.δ → z ∈ N := fun z hz hzV => by
    obtain ⟨f, hf, x, hx, y, hy, rfl⟩ := mem_hul.1 hz
    obtain ⟨hyN, hyV⟩ := mem_inter.1 hy
    have hW : Vs F.δ ∈ X := (Sub.Vs_mem (F.δ_sub hsk)).1
    have hC := hsk.cut F.alg hf hx hW hW
    rw [← app_cut hyV hzV]
    refine hNa _ (hXN _ (mem_inter.2 ⟨hC, ?_⟩)) y hyN
    rw [F.Vs_succδ]
    refine mem_power.2 fun p hp => ?_
    obtain ⟨u, v, hu, hv, rfl⟩ := mem_prod.1 (cut_subset _ _ _ _ p hp)
    exact opair_mem_Vs F.sc.isLim hu hv
  refine ⟨_, mem_xP.2 ⟨hY, sizeLt_hul F.smallκ hs (SmallCard.subset (fun z hz => (mem_inter.1 hz).1) hNκ)⟩,
    .of_mem (subset_hul_left F.alg hE.1 hWB hW0) fun z hz hzV => ?_, b, hbA,
    subset_hul_right F.alg hE.1 hWB hE.2.1 b (mem_inter.2 ⟨hbN, hbV⟩), ?_⟩
  · have hzδ : z ∈ Vs F.δ := Vs_mono (isOrd_dl F.ordδ X) F.ordδ (dl_subset F.ordδ X) z hzV
    exact (mem_inter.1 (hNe z (key z hz hzδ) hzV)).1
  · rwa [show hul (Vs F.Λ) F.g F.c X (N ∩ Vs F.δ) ∩ sUnion b = N ∩ sUnion b from ext fun z => by
      simp only [mem_inter]
      refine and_congr_left fun hz => ?_
      have hzδ := F.sUnion_subset hbV z hz
      exact ⟨fun h => key z h hzδ, fun h => subset_hul_right F.alg hE.1 hWB hE.2.1 z (mem_inter.2 ⟨h, hzδ⟩)⟩]

end Frame

end UltimateL
