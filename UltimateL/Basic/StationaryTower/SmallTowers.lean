module

public import UltimateL.Basic.SetTheory.LargeCardinals
public import UltimateL.Basic.StationaryTower.MeasureTransfer
public import UltimateL.Basic.StationaryTower.WellFounded

/-!
# The towers below a limit of Woodin cardinals

Let `η` be a Woodin cardinal. A countable set `X` captures the predense set `A` of the countable tower `ℚ_{<η}` when `X ∩ ⋃b ∈ b` for some `b ∈ A ∩ X`.

* `HasStrongEmb.exists_capturesAll`: below every condition of `ℚ_{<η}`, stationarily many countable `X ⊆ V_{η+1}` capture all the predense sets that they contain. The proof
  applies the generic embedding `j : V → M ⊆ V[J]` of the tower `ℚ_{<η}` to a countable set `X ∈ V[J]` that contains an element of `D ∩ J` for every predense `D ∈ X`: the
  set `j''X` belongs to `M`, and it has the property for `j(η)`.
* `Generic.exists_restrict`: if `δ` is a limit of Woodin cardinals and `J` is generic for `ℚ_{<δ}`, then `J ∩ V_η` is generic for `ℚ_{<η}` for unboundedly many `η < δ`.
* `Generic.exists_mem_restrict`: every countable sequence of elements of `V` in `V[J]` belongs to `V[J ∩ V_η]` for some such `η`, if `δ` is a Woodin limit of Woodin cardinals.

The results are in Lemma 5.1 and the proof of Theorem 6.2 of P. B. Larson, *Six lectures on the stationary tower*. Larson proves the first one by building a chain of countable models, without the generic
embedding.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-- The set `x` captures all the predense sets of `Q` that it contains. -/
def CapturesAll (Q x : V) : Prop := ∀ D, D ∈ x → Predense Q D → ∃ b, b ∈ D ∧ b ∈ x ∧ x ∩ sUnion b ∈ b

@[defn] protected theorem DP.capturesAll {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => CapturesAll (f c) (g c) := by
  unfold SetModel.CapturesAll; prove_def

/-- The set `X ⊆ Z` is a countable closure point of `F` that captures `p` and all the predense sets of `Q` in `X`. -/
def CapAll (Z Q p F X : V) : Prop := X ⊆ Z ∧ X ≼ᶜ omega ∧ ClosedUnder F X ∧ X ∩ sUnion p ∈ p ∧ CapturesAll Q X

theorem UP.exists_capAll : UP.{u} fun _ (c : Fin 4 → _) => ∃ X, CapAll (c 0) (c 1) (c 2) (c 3) X := by
  unfold CapAll CapturesAll Predense Pr ClosedUnder; prove_up

end ZF

section ZFC

variable [IsZFC V]

namespace Generic

variable {η : V} {hl : IsLim η} {J : Generic (towerQ η hl)} {π : (J.uf (.countable hl)).Ult → J.Ext}

/-- The embedding is computed pointwise on countable sets. -/
theorem IsCollapse.mem_j_countable (hπ : J.IsCollapse (.countable hl) π) {t : V} (ht : t ≼ᶜ omega) {z : J.Ext} :
    z ∈ π ((J.uf (.countable hl)).j t) ↔ ∃ x, x ∈ t ∧ z = π ((J.uf (.countable hl)).j x) := by
  let K := J.uf (.countable hl)
  constructor
  · intro hz
    obtain ⟨a, rfl⟩ := hπ.trans _ _ hz
    have ha := (hπ.mem_iff _ _).1 hz
    obtain ⟨w, hw⟩ : ∃ w, w ∈ t := (up_j_iff (P := fun _ c => ∃ x, x ∈ c 0) (by prove_up) K ![t]).1 ⟨a, ha⟩
    obtain ⟨f, hf, h1, h2⟩ := exists_enum_omega w ht
    obtain ⟨k, hk, rfl⟩ := (up_j_iff (P := fun _ c => ∀ x, x ∈ c 0 → ∃ k, k ∈ c 2 ∧ app (c 1) k = x) (by prove_up) K ![t, f, omega]).2 h2 a ha
    have hjω : K.j omega = omega := (up_j_iff (P := fun _ c => c 0 = omega) (by prove_up) K ![omega]).2 rfl
    change k ∈ K.j omega at hk
    rw [hjω] at hk
    obtain ⟨m, hm, h3⟩ := J.chkEmb.exists_omega (hπ.emb.map_omega ▸ hπ.emb.mem_iff.2 hk)
    rw [← hπ.j_omega hm] at h3
    obtain rfl := hπ.emb.eq_iff.1 h3
    refine ⟨app f m, (h1 m hm).elim id fun h => h ▸ hw, congrArg π ?_⟩
    exact ((up_j_iff (P := fun _ c => c 2 = app (c 0) (c 1)) (by prove_up) K ![f, m, app f m]).2 rfl).symm
  · rintro ⟨x, hx, rfl⟩; exact hπ.mem_j.2 hx

/-- In `V[J]` there is a countable set `X` that contains an element of `D ∩ J` for each predense set `D ∈ X`, and is closed under given operations. -/
theorem exists_closed_ext (hη : HasStrongEmb η) (J : Generic (towerQ η hl)) {Z p F : V} (hZ : Vs η ⊆ Z) (hp : p ∈ J) (hF : IsFunc F (fins Z) (fins Z)) :
    ∃ X : J.Ext, X ⊆ J.chkEmb Z ∧ X ≼ᶜ omega ∧ J.chkEmb (sUnion p) ⊆ X ∧ (∀ s, J.chkEmb s ∈ fins X → J.chkEmb (app F s) ⊆ X) ∧
      ∀ D, J.chkEmb D ∈ X → Predense (condQ η) D → ∃ b, b ∈ D ∧ b ∈ J ∧ J.chkEmb b ∈ X ∧ J.chkEmb (sUnion b) ⊆ X := by
  let i := J.chkEmb
  have hω₁ := J.isOmega1_chk hη
  have hκ := hω₁.smallCard
  have hSV : ∀ {S}, S ∈ Vs η → SizeLt (i S) (i η) := fun hS => hω₁.sizeLt_iff.2 (J.chk_leC_omega hη hS)
  have hJV : ∀ {b}, b ∈ J → b ∈ Vs η := fun hb => (mem_condQ.1 (J.mem_P hb)).1
  -- a choice of the elements of `D ∩ J`
  obtain ⟨B, hB, hB'⟩ := exists_fn (R := fun D b => (∃ b, b ∈ D ∧ b ∈ J.gen) → b ∈ D ∧ b ∈ J.gen) (i Z) fun D _ => by
    by_cases h : ∃ b, b ∈ D ∧ b ∈ J.gen
    · obtain ⟨b, hb⟩ := h; exact ⟨b, fun _ => hb⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  let H : J.Ext → J.Ext → J.Ext := fun x y => ((upair (x ∪ upair y y) (x ∪ upair y y) ∪ app (i F) x) ∪ upair (app B x) (app B x)) ∪ sep (sUnion x) fun _ => x ∈ i (Vs η)
  have hH : DT fun c : Fin 2 → J.Ext => H (c 0) (c 1) := by prove_def
  have hmH : ∀ x y z, z ∈ H x y ↔ ((z = x ∪ upair y y ∨ z ∈ app (i F) x) ∨ z = app B x) ∨ z ∈ sUnion x ∧ x ∈ i (Vs η) := fun x y z => by
    have h1 : z ∈ sep (sUnion x) (fun _ => x ∈ i (Vs η)) ↔ z ∈ sUnion x ∧ x ∈ i (Vs η) := mem_sep (by prove_def)
    simp only [H, mem_union, mem_upair, or_self, h1]
  let A : J.Ext := upair ∅ ∅ ∪ i (sUnion p)
  let Y := clo H A
  have hcl : ∀ {x y z}, x ∈ Y → y ∈ Y → z ∈ H x y → z ∈ Y := fun hx hy hz => clo_closed hH hx hy _ hz
  have h0 : ∅ ∈ Y := subset_clo hH _ (by simp [A])
  have hYω : Y ≼ᶜ omega := by
    refine hω₁.sizeLt_iff.1 (sizeLt_clo hH hκ (hκ.union (hκ.singleton _) (hSV (sUnion_mem_Vs hl (hJV hp)))) fun x y _ _ => ?_)
    refine hκ.union (hκ.union (hκ.union (hκ.singleton _) ?_) (hκ.singleton _)) ?_
    · by_cases hx : x ∈ i (fins Z)
      · obtain ⟨s, hs, rfl⟩ := i.mem_map.1 hx
        rw [← i.map_app]
        have h1 : i (app F s) ∈ fins (i Z) := by rw [← i.map_fins]; exact i.mem_iff.2 (hF.app_mem hs)
        exact hκ.of_countable (fins_leC_omega h1)
      · rw [show app (i F) x = ∅ from eq_empty_iff.2 fun z hz => by
          obtain ⟨y, hy, -⟩ := mem_app.1 hz
          exact hx (opair_mem_prod.1 ((i.isFunc_iff.2 hF).1 _ hy)).1]
        exact hκ.of_countable (leC_of_subset fun z hz => (notMem_empty z hz).elim)
    · by_cases hx : x ∈ i (Vs η)
      · obtain ⟨S, hS, rfl⟩ := i.mem_map.1 hx
        refine SmallCard.subset (fun z hz => ((mem_sep).1 hz).1) (?_ : SizeLt (sUnion (i S)) (i η))
        rw [← i.map_sUnion]; exact hSV (sUnion_mem_Vs hl hS)
      · exact hκ.of_countable (leC_of_subset fun z hz => (hx ((mem_sep).1 hz).2).elim)
  have hfin : ∀ s, s ∈ fins (Y ∩ i Z) → s ∈ Y := fun s hs => by
    refine (mem_fins.1 hs).2 Y h0 fun t ht x hx => ?_
    exact hcl ht (mem_inter.1 hx).1 ((hmH _ _ _).2 (.inl (.inl (.inl rfl))))
  have hU : ∀ {S}, S ∈ Vs η → i S ∈ Y → i (sUnion S) ⊆ Y ∩ i Z := fun {S} hS h z hz => by
    refine mem_inter.2 ⟨hcl h h0 ((hmH _ _ _).2 (.inr ⟨by rwa [i.map_sUnion] at hz, i.mem_iff.2 hS⟩)), ?_⟩
    obtain ⟨z, hz', rfl⟩ := i.mem_map.1 hz
    exact i.mem_iff.2 (hZ _ (isTrans_Vs hl.1 _ (sUnion_mem_Vs hl hS) _ hz'))
  refine ⟨Y ∩ i Z, fun z hz => (mem_inter.1 hz).2, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hYω, fun z hz => ?_, fun s hs z hz => ?_, fun D hD hD' => ?_⟩
  · refine mem_inter.2 ⟨subset_clo hH z (mem_union.2 (.inr hz)), ?_⟩
    obtain ⟨z, hz', rfl⟩ := i.mem_map.1 hz
    exact i.mem_iff.2 (hZ _ (isTrans_Vs hl.1 _ (sUnion_mem_Vs hl (hJV hp)) _ hz'))
  · refine mem_inter.2 ⟨hcl (hfin _ hs) h0 ((hmH _ _ _).2 (.inl (.inl (.inr (by rwa [i.map_app] at hz))))), ?_⟩
    have h1 : s ∈ fins Z := by
      have := fins_mono (fun z hz => (mem_inter.1 hz).2) _ hs
      rw [← i.map_fins] at this; exact i.mem_iff.1 this
    obtain ⟨z, hz', rfl⟩ := i.mem_map.1 hz
    exact i.mem_iff.2 (fins_subset (hF.app_mem h1) _ hz')
  · obtain ⟨b₀, hb₀, hb₀D⟩ := J.meets' (D := fun b => ∃ a, a ∈ D ∧ Pr b a) (by prove_def) fun a ha => by
      obtain ⟨b, hb, d, hd, h1, h2⟩ := hD'.2 a ha
      exact ⟨d, le_towerRel.2 ⟨hd, ha, h1⟩, b, hb, h2⟩
    obtain ⟨a, haD, hba⟩ := hb₀D
    have haJ : a ∈ J := J.up hb₀ (le_towerRel.2 ⟨J.mem_P hb₀, hD'.1 _ haD, hba⟩)
    obtain ⟨h1, h2⟩ := hB' (i D) (mem_inter.1 hD).2 ⟨i a, i.mem_iff.2 haD, J.chk_mem_gen.2 haJ⟩
    obtain ⟨b, hb, h3⟩ := i.mem_map.1 h1
    rw [h3] at h2
    have hbJ := J.chk_mem_gen.1 h2
    have hbY : i b ∈ Y := hcl (mem_inter.1 hD).1 h0 ((hmH _ _ _).2 (.inl (.inr h3.symm)))
    exact ⟨b, hb, hbJ, mem_inter.2 ⟨hbY, i.mem_iff.2 (hZ _ (hJV hbJ))⟩, hU (hJV hbJ) hbY⟩

end Generic

section

variable {η δ : V}

/-- **Capturing all predense sets.** Every function on the finite subsets of `Z ⊇ V_η` has a countable closure point that captures `p` and all the predense sets of `ℚ_{<η}` in it. -/
theorem HasStrongEmb.exists_capAll [Countable V] (hη : HasStrongEmb η) {Z p F : V} (hZ : Vs η ⊆ Z) (hp : p ∈ condQ η) (hF : IsFunc F (fins Z) (fins Z)) :
    ∃ X, CapAll Z (condQ η) p F X := by
  have hl : IsLim η := hη.1.1.1
  obtain ⟨J, hpJ⟩ := exists_generic (towerQ η hl) hp
  obtain ⟨π, hπ⟩ := J.exists_isCollapse hl hη
  obtain ⟨X, hXZ, hXω, hpX, hFX, hDX⟩ := J.exists_closed_ext hη hZ hpJ hF
  let i := J.chkEmb
  let e := hπ.emb
  let K := J.uf (.countable hl)
  have hjm : ∀ x y, K.j x ∈ K.j y ↔ x ∈ y := fun x y => up_j_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) K ![x, y]
  have hju : ∀ x, K.j (sUnion x) = sUnion (K.j x) := fun x => (up_j_iff (P := fun _ c => c 0 = sUnion (c 1)) (by prove_up) K ![sUnion x, x]).2 rfl
  have hja : ∀ x y, K.j (app x y) = app (K.j x) (K.j y) := fun x y => (up_j_iff (P := fun _ c => c 0 = app (c 1) (c 2)) (by prove_up) K ![app x y, x, y]).2 rfl
  obtain ⟨c, -, hc⟩ := hπ.exists_jmap (Z ∪ fins Z)
  -- the image of `X`
  have hX' : ∀ z, z ∈ repl X (app c) ↔ ∃ x, x ∈ Z ∧ i x ∈ X ∧ z = π (K.j x) := fun z => by
    rw [mem_repl]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x, hxZ, rfl⟩ := i.mem_map.1 (hXZ x hx)
      exact ⟨x, hxZ, hx, hc x (mem_union.2 (.inl hxZ))⟩
    · rintro ⟨x, hxZ, hx, rfl⟩; exact ⟨_, hx, (hc x (mem_union.2 (.inl hxZ))).symm⟩
  have hX'ω : repl X (app c) ≼ᶜ omega := (repl_leC X).trans hXω
  obtain ⟨X₁, hX₁⟩ := hπ.exists_eq_of_countable hl hη hX'ω fun z hz => let ⟨x, _, _, h⟩ := (hX' z).1 hz; ⟨_, h.symm⟩
  have hm : ∀ a, a ∈ X₁ ↔ ∃ x, x ∈ Z ∧ i x ∈ X ∧ a = K.j x := fun a => by
    rw [← hπ.mem_iff, hX₁, hX']
    exact exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ => e.eq_iff
  -- the elements of `J` in `X` are captured
  have hcap : ∀ b, b ∈ J → i (sUnion b) ⊆ X → X₁ ∩ sUnion (K.j b) ∈ K.j b := fun b hb hbX => by
    obtain ⟨a, ha, h1⟩ := hπ.exists_image hb
    rw [show X₁ ∩ sUnion (K.j b) = a from SetModel.ext fun w => ?_]
    · exact ha
    rw [mem_inter, ← hju, hm, ← hπ.mem_iff w a, h1]
    constructor
    · rintro ⟨⟨x, -, -, rfl⟩, h2⟩; exact ⟨x, (hjm _ _).1 h2, rfl⟩
    · rintro ⟨y, hy, h2⟩
      obtain rfl := e.eq_iff.1 h2
      have h3 := hbX _ (i.mem_iff.2 hy)
      exact ⟨⟨y, i.mem_iff.1 (hXZ _ h3), h3, rfl⟩, (hjm _ _).2 hy⟩
  refine (up_j_iff UP.exists_capAll K ![Z, condQ η, p, F]).1 ⟨X₁, fun a ha => ?_, ?_, fun s hs a ha => ?_, hcap p hpJ hpX, fun D hD hDp => ?_⟩
  · obtain ⟨x, hx, -, rfl⟩ := (hm a).1 ha; exact (hjm _ _).2 hx
  · obtain ⟨g, hg, h1, h2⟩ := exists_enum_omega (π (K.j ∅)) hX'ω
    obtain ⟨a, rfl⟩ := hπ.exists_eq_of_isFn hl hη hg fun n hn => (h1 n hn).elim (fun h => let ⟨x, _, _, h⟩ := (hX' _).1 h; ⟨_, h.symm⟩) fun h => ⟨_, h.symm⟩
    refine leC_of_surj (F := app a) fun b hb => ?_
    obtain ⟨k, hk, h3⟩ := h2 (π b) (hX₁ ▸ (hπ.mem_iff _ _).2 hb)
    obtain ⟨m, hm, rfl⟩ := i.exists_omega hk
    have h4 : π (K.j m) = i m := hπ.j_omega hm
    refine ⟨K.j m, e.mem_omega_iff.1 (by change π (K.j m) ∈ _; rw [h4]; exact hk), e.eq_iff.1 ?_⟩
    rw [e.map_app]
    change app (π a) (π (K.j m)) = π b
    rw [h4, h3]
  · -- finite subsets of the image are images
    obtain ⟨t, ht, rfl⟩ : ∃ t, i t ∈ fins X ∧ s = K.j t := by
      have h1 : π s ∈ fins (repl X (app c)) := by
        rw [← hX₁, ← hπ.emb_apply, ← hπ.emb_apply, ← e.map_fins]; exact e.mem_iff.2 hs
      have hfX : ∀ t', t' ∈ fins X → ∃ t, t ∈ fins Z ∧ t' = i t := fun t' ht' => i.mem_map.1 (by rw [i.map_fins]; exact fins_mono hXZ _ ht')
      obtain ⟨t', ht', h2⟩ := fins_induction (P := fun s => ∃ t, t ∈ fins X ∧ s = app c t) ⟨∅, empty_mem_fins _, by
          have h9 := hc ∅ (mem_union.2 (.inr (empty_mem_fins _)))
          rw [J.chkEmb.map_empty] at h9
          rw [h9, show K.j ∅ = ∅ from (up_j_iff (P := fun _ c => c 0 = ∅) (by prove_up) K ![∅]).2 rfl]
          exact e.map_empty.symm⟩ (fun s' x' hs' hx' ⟨t', ht', h2⟩ => by
        obtain ⟨t, ht, rfl⟩ := hfX t' ht'
        obtain ⟨x, hxZ, hxX, rfl⟩ := (hX' x').1 hx'
        refine ⟨i (t ∪ upair x x), by rw [i.map_union, i.map_upair]; exact insert_mem_fins ht' hxX, ?_⟩
        rw [hc _ (mem_union.2 (.inr (insert_mem_fins ht hxZ))), h2, hc t (mem_union.2 (.inr ht)),
          show K.j (t ∪ upair x x) = K.j t ∪ upair (K.j x) (K.j x) from (up_j_iff (P := fun _ c => c 0 = c 1 ∪ upair (c 2) (c 2)) (by prove_up) K ![t ∪ upair x x, t, x]).2 rfl]
        change _ = e _
        rw [e.map_union, e.map_upair]; rfl) h1
      obtain ⟨t, ht, rfl⟩ := hfX t' ht'
      exact ⟨t, ht', e.eq_iff.1 (h2.trans (hc t (mem_union.2 (.inr ht))))⟩
    change a ∈ app (K.j F) (K.j t) at ha
    have htZ : t ∈ fins Z := by have := fins_mono hXZ _ ht; rw [← i.map_fins] at this; exact i.mem_iff.1 this
    rw [← hja, ← hπ.mem_iff, hπ.mem_j_countable (fins_leC_omega (hF.app_mem htZ))] at ha
    obtain ⟨x, hx, h1⟩ := ha
    exact (hm a).2 ⟨x, fins_subset (hF.app_mem htZ) x hx, hFX t ht _ (i.mem_iff.2 hx), e.eq_iff.1 h1⟩
  · obtain ⟨D, hDZ, hDX', rfl⟩ := (hm D).1 hD
    obtain ⟨b, hb, hbJ, hbX, hbU⟩ := hDX D hDX' ((up_j_iff (P := fun _ c => Predense (c 0) (c 1)) (by unfold Predense Pr; prove_up) K ![condQ η, D]).1 hDp)
    exact ⟨K.j b, (hjm _ _).2 hb, (hm _).2 ⟨b, i.mem_iff.1 (hXZ _ hbX), hbX, rfl⟩, hcap b hbJ hbU⟩

/-- Below every condition of `ℚ_{<η}` there is a condition of `ℚ_{<δ}` whose elements capture all the predense sets of `ℚ_{<η}` that they contain. -/
theorem HasStrongEmb.exists_capturesAll [Countable V] (hη : HasStrongEmb η) (hl : IsLim δ) (hηδ : η ∈ δ) {p : V} (hp : p ∈ condQ η) :
    ∃ q, q ∈ condQ δ ∧ Pr q p ∧ sUnion q = Vs (succ η) ∧ ∀ x, x ∈ q → CapturesAll (condQ η) x := by
  have hηO : IsOrd η := hη.1.1.1.1
  let Z : V := Vs (succ η)
  have hZ : Vs η ⊆ Z := Vs_mono hηO hηO.succ fun z hz => mem_succ.2 (.inl hz)
  let P : V → Prop := fun x => x ≼ᶜ omega ∧ x ∩ sUnion p ∈ p ∧ CapturesAll (condQ η) x
  let q : V := sep (power Z) P
  have hm : ∀ x, x ∈ q ↔ x ⊆ Z ∧ P x := fun x => by rw [mem_sep, mem_power]
  have key : ∀ F, IsFunc F (fins Z) (fins Z) → ∃ x, x ∈ q ∧ ClosedUnder F x := fun F hF => by
    obtain ⟨X, h1, h2, h3, h4, h5⟩ := hη.exists_capAll hZ hp hF
    exact ⟨X, (hm X).2 ⟨h1, h2, h4, h5⟩, h3⟩
  have hU : sUnion q = Z := SetModel.ext fun z => ⟨fun hz => by
    obtain ⟨x, hx, hz⟩ := mem_sUnion.1 hz; exact ((hm x).1 hx).1 z hz, fun hz => by
    obtain ⟨x, hx, h⟩ := key (lam (fins Z) fun _ => upair z z) ((isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact singleton_mem_fins hz)
    exact mem_sUnion.2 ⟨x, hx, h ∅ (empty_mem_fins _) z (by rw [app_lam (empty_mem_fins _)]; simp)⟩⟩
  refine ⟨q, mem_condQ.2 ⟨?_, fun F hF => key F (hU ▸ hF), fun x hx => ((hm x).1 hx).2.1⟩, ⟨?_, fun x hx => ((hm x).1 hx).2.2.1⟩, hU, fun x hx => ((hm x).1 hx).2.2.2⟩
  · exact isTrans_mem_Vs hl (fun x hx => mem_power.2 ((hm x).1 hx).1) (power_mem_Vs hl (Vs_mem_Vs hl (hl.2.2 _ hηδ)))
  · rw [hU]
    exact fun z hz => hZ z (isTrans_Vs hηO _ (sUnion_mem_Vs hη.1.1.1 (mem_condQ.1 hp).1) z hz)

end

section

variable {η δ : V}

namespace Generic

variable {hl : IsLim δ} (J : Generic (towerQ δ hl))

/-- If a condition `q ∈ J` has the property of `HasStrongEmb.exists_capturesAll`, then `J ∩ V_η` is a generic filter on `ℚ_{<η}`. -/
noncomputable def restrict (hη : IsLim η) (hηδ : η ∈ δ) {q : V} (hq : q ∈ J) (hqU : sUnion q = Vs (succ η))
    (h : ∀ x, x ∈ q → CapturesAll (condQ η) x) : Generic (towerQ η hη) where
  carrier := {b | b ∈ J ∧ b ∈ Vs η}
  mem_P hb := mem_condQ.2 ⟨hb.2, (mem_condQ.1 (J.mem_P hb.1)).2⟩
  up {b a} hb hba := by
    obtain ⟨-, h1, h2⟩ := le_towerRel.1 hba
    obtain ⟨h3, -, h4⟩ := mem_condQ.1 h1
    exact ⟨J.mem_of_pr hb.1 (Vs_mono hη.1 hl.1 (hl.1.1 _ hηδ) _ h3) h4 h2, h3⟩
  dir {a b} ha hb := by
    let U : V := sUnion a ∪ sUnion b
    let c : V := sep (power U) fun x => x ≼ᶜ omega ∧ x ∩ sUnion a ∈ a ∧ x ∩ sUnion b ∈ b
    have hm : ∀ x, x ∈ c ↔ x ⊆ U ∧ x ≼ᶜ omega ∧ x ∩ sUnion a ∈ a ∧ x ∩ sUnion b ∈ b := fun x => by rw [mem_sep, mem_power]
    have haU : sUnion a ⊆ U := fun z hz => mem_union.2 (.inl hz)
    have hbU : sUnion b ⊆ U := fun z hz => mem_union.2 (.inr hz)
    obtain ⟨r, hr, hra, hrb⟩ := J.dir ha.1 hb.1
    have h1 := (le_towerRel.1 hra).2.2
    have h2 := (le_towerRel.1 hrb).2.2
    have h3 : ∀ x, x ∈ r → x ∩ U ∈ c := fun x hx => (hm _).2 ⟨fun z hz => (mem_inter.1 hz).2,
      (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans ((mem_condQ.1 (J.mem_P hr)).2.2 x hx),
      by rw [inter_inter_of haU]; exact h1.2 x hx, by rw [inter_inter_of hbU]; exact h2.2 x hx⟩
    have h4 : sUnion c = U := SetModel.ext fun z => ⟨fun hz => by
      obtain ⟨x, hx, hz⟩ := mem_sUnion.1 hz; exact ((hm x).1 hx).1 z hz, fun hz => by
      obtain ⟨x, hx, hzx⟩ := mem_sUnion.1 ((mem_union.1 hz).elim (h1.1 z) (h2.1 z))
      exact mem_sUnion.2 ⟨_, h3 x hx, mem_inter.2 ⟨hzx, hz⟩⟩⟩
    have h5 : c ∈ Vs η := isTrans_mem_Vs hη (fun x hx => mem_power.2 ((hm x).1 hx).1) (power_mem_Vs hη (union_mem_Vs hη (sUnion_mem_Vs hη ha.2) (sUnion_mem_Vs hη hb.2)))
    have h6 : c ∈ J := J.mem_of_pr hr (Vs_mono hη.1 hl.1 (hl.1.1 _ hηδ) _ h5) (fun x hx => ((hm x).1 hx).2.1)
      ⟨by rw [h4]; exact fun z hz => (mem_union.1 hz).elim (h1.1 z) (h2.1 z), fun x hx => by rw [h4]; exact h3 x hx⟩
    have h7 : ∀ {b}, b ∈ J ∧ b ∈ Vs η → b ∈ condQ η := fun hb => mem_condQ.2 ⟨hb.2, (mem_condQ.1 (J.mem_P hb.1)).2⟩
    exact ⟨c, ⟨h6, h5⟩, le_towerRel.2 ⟨h7 ⟨h6, h5⟩, h7 ha, by rw [h4]; exact haU, fun x hx => ((hm x).1 hx).2.2.1⟩,
      le_towerRel.2 ⟨h7 ⟨h6, h5⟩, h7 hb, by rw [h4]; exact hbU, fun x hx => ((hm x).1 hx).2.2.2⟩⟩
  meets D hD := by
    let D' : V := sep (condQ η) fun d => d ∈ D
    have hm : ∀ d, d ∈ D' ↔ d ∈ condQ η ∧ d ∈ D := fun d => mem_sep
    have hD'V : D' ∈ Vs (succ η) := by rw [Vs_succ hη.1, mem_power]; exact fun d hd => (mem_condQ.1 ((hm d).1 hd).1).1
    have hD' : Predense (condQ η) D' := ⟨fun d hd => ((hm d).1 hd).1, fun a ha => by
      obtain ⟨d, hd, hda⟩ := hD a ha
      exact ⟨d, (hm d).2 ⟨hda.1, hd⟩, d, hda.1, (le_towerRel.1 hda).2.2, .refl d⟩⟩
    have hVδ : Vs (succ η) ∈ Vs δ := Vs_mem_Vs hl (hl.2.2 _ hηδ)
    obtain ⟨r, hr, hrq, h1⟩ := J.exists_mem_and hq (isTrans_Vs hl.1 _ hVδ _ hD'V)
    obtain ⟨r', hr', hrr, b, hb⟩ := J.meets_below (D := fun r => ∃ b, ∀ x, x ∈ r → b ∈ D' ∧ x ∩ sUnion b ∈ b) (by prove_def) hr fun p hp => by
      have h2 := (le_towerRel.1 hp).2.2
      obtain ⟨b, d, hd, hda, hdU, h3⟩ := exists_condQ_const hl hp.1 (R := fun b x => b ∈ D' ∧ x ∩ sUnion b ∈ b) (by prove_def) fun x hx => by
        have h4 := (h2.trans hrq).2 x hx
        rw [hqU] at h4
        obtain ⟨b, hb, hbx, h5⟩ := h _ h4 D' (mem_inter.2 ⟨(mem_inter.1 (h1 _ (h2.2 x hx))).1, hD'V⟩) hD'
        refine ⟨b, .inl (mem_inter.1 hbx).1, hb, ?_⟩
        rwa [inter_inter_of fun z hz => ?_] at h5
        exact Vs_mono hη.1 hη.1.succ (fun z hz => mem_succ.2 (.inl hz)) _ (isTrans_Vs hη.1 _ (sUnion_mem_Vs hη (mem_condQ.1 ((hm b).1 hb).1).1) z hz)
      exact ⟨d, le_towerRel.2 ⟨hd, hp.1, .of_subset hda hdU⟩, b, h3⟩
    obtain ⟨x, hx⟩ := (mem_condQ.1 (J.mem_P hr')).2.1.nonempty
    obtain ⟨hbQ, hbD⟩ := (hm b).1 (hb x hx).1
    obtain ⟨hbV, -, hbω⟩ := mem_condQ.1 hbQ
    refine ⟨b, hbD, J.mem_of_pr hr' (Vs_mono hη.1 hl.1 (hl.1.1 _ hηδ) _ hbV) hbω ⟨fun z hz => ?_, fun x hx => (hb x hx).2⟩, hbV⟩
    refine ((le_towerRel.1 hrr).2.2.trans hrq).1 z ?_
    rw [hqU]
    exact Vs_mono hη.1 hη.1.succ (fun z hz => mem_succ.2 (.inl hz)) _ (isTrans_Vs hη.1 _ (sUnion_mem_Vs hη hbV) z hz)

/-- **The towers below a limit of Woodin cardinals.** For unboundedly many `η < δ`, the filter `J ∩ V_η` is generic for `ℚ_{<η}`. -/
theorem exists_restrict [Countable V] (hsup : ∀ ρ, ρ ∈ δ → ∃ η, η ∈ δ ∧ ρ ∈ η ∧ HasStrongEmb η) {ρ : V} (hρ : ρ ∈ δ) :
    ∃ η, ∃ hη : IsLim η, η ∈ δ ∧ ρ ∈ η ∧ ∃ k : Generic (towerQ η hη), ∀ b, b ∈ k ↔ b ∈ J ∧ b ∈ Vs η := by
  obtain ⟨q, hq, η, h1, h2, h3, h4, h5⟩ := J.meets' (D := fun q => ∃ η, IsLim η ∧ η ∈ δ ∧ ρ ∈ η ∧ sUnion q = Vs (succ η) ∧
      ∀ x, x ∈ q → CapturesAll (condQ η) x) (by prove_def) fun p hp => by
    obtain ⟨hpV, hp'⟩ := mem_condQ.1 hp
    have hpδ := (mem_Vs hl.1).1 hpV
    obtain ⟨η, hη, hρη, hηs⟩ := hsup (rk p ∪ ρ) (hl.1.union_mem hpδ hρ)
    have hηO : IsOrd η := hηs.1.1.1.1
    have h1 : rk p ∈ η := (isOrd_rk p).mem_of_subset_of_mem hηO (fun z hz => mem_union.2 (.inl hz)) hρη
    have h2 : ρ ∈ η := (hl.1.mem hρ).mem_of_subset_of_mem hηO (fun z hz => mem_union.2 (.inr hz)) hρη
    obtain ⟨q, h3, h4, h5, h6⟩ := hηs.exists_capturesAll hl hη (mem_condQ.2 ⟨(mem_Vs hηO).2 h1, hp'⟩)
    exact ⟨q, le_towerRel.2 ⟨h3, hp, h4⟩, η, hηs.1.1.1, hη, h2, h5, h6⟩
  exact ⟨η, h1, h2, h3, J.restrict h1 h2 hq h4 h5, fun b => Iff.rfl⟩

/-- **Countable sequences come from small towers.** Every sequence `ω → V` in `V[J]` belongs to `V[J ∩ V_η]`, where `J ∩ V_η` is generic for `ℚ_{<η}`, for arbitrarily large `η < δ`. -/
theorem exists_mem_restrict [Countable V] (hδ : HasStrongEmb δ) (hsup : ∀ ρ, ρ ∈ δ → ∃ η, η ∈ δ ∧ ρ ∈ η ∧ HasStrongEmb η) {F : J.Ext} (hF : IsFn F omega)
    (hFv : ∀ n, n ∈ (omega : J.Ext) → ∃ v, app F n = J.chkEmb v) {ρ : V} (hρ : ρ ∈ δ) :
    ∃ η, ∃ hη : IsLim η, η ∈ δ ∧ ρ ∈ η ∧ ∃ (k : Generic (towerQ η hη)) (g : J.Ext) (_ : ∀ x, x ∈ g → ∃ q, x = J.chkEmb q)
      (hg : ∀ q, J.chkEmb q ∈ g ↔ q ∈ k) (y : k.Ext), evEmb J.chkEmb hg y = F := by
  let i := J.chkEmb
  -- a set of values
  obtain ⟨β, hβ⟩ := J.exists_eq_chk_of_isOrd (isOrd_rk (repl omega (app F)))
  have hβO : IsOrd β := i.isOrd_iff.1 (by rw [show i β = _ from hβ]; exact isOrd_rk _)
  have hv : ∀ n, n ∈ (omega : J.Ext) → ∃ v, v ∈ Vs β ∧ app F n = i v := fun n hn => by
    obtain ⟨v, h1⟩ := hFv n hn
    have h2 := rk_mem (mem_repl_of_mem (F := app F) hn)
    rw [← hβ, h1, ← i.map_rk] at h2
    exact ⟨v, (mem_Vs hβO).2 (i.mem_iff.1 h2), h1⟩
  let F' : J.Ext := lam omega fun n => cstF (app F n)
  have hF' : ∀ n, n ∈ (omega : J.Ext) → ∀ v, app F n = i v → app F' n = i (cstF v) := fun n hn v h => by
    rw [show app F' n = cstF (app F n) from app_lam hn, h, i.map_cstF]
  obtain ⟨q, B, E, hq, hcap⟩ := exists_captured hl hδ J (S := repl (Vs β) cstF) (F := F') ((isFn_lam _).isFunc fun n hn => by
    obtain ⟨v, h1, h2⟩ := hv n hn
    rw [hF' n hn v h2]; exact i.mem_iff.2 (mem_repl_of_mem h1)) fun n hn f hf => by
      obtain ⟨v, h1, h2⟩ := hv (i n) (i.mem_omega_iff.2 hn)
      rw [hF' _ (i.mem_omega_iff.2 hn) v h2, i.eq_iff] at hf
      rw [← hf, dom_cstF]; exact one_mem_of_isTower (.countable hl) J
  have hqV := (mem_condQ.1 (J.mem_P hq)).1
  obtain ⟨η, hη, hηδ, hρη, k, hk⟩ := J.exists_restrict hsup (hl.1.union_mem hρ ((mem_Vs hl.1).1 hqV))
  have hρ' : ρ ∈ η := (hl.1.mem hρ).mem_of_subset_of_mem hη.1 (fun z hz => mem_union.2 (.inl hz)) hρη
  have hqη : q ∈ Vs η := (mem_Vs hη.1).2 ((isOrd_rk q).mem_of_subset_of_mem hη.1 (fun z hz => mem_union.2 (.inr hz)) hρη)
  have hg : ∀ b, i b ∈ J.gen ∩ i (Vs η) ↔ b ∈ k := fun b => by rw [mem_inter, i.mem_iff, hk]; exact and_congr_left fun _ => J.chk_mem_gen
  refine ⟨η, hη, hηδ, hρ', k, J.gen ∩ i (Vs η), fun x hx => ?_, hg, ?_⟩
  · obtain ⟨q, -, h⟩ := i.mem_map.1 (mem_inter.1 hx).2; exact ⟨q, h⟩
  -- the part of `q` that decides a value
  let c : V → V → V := fun n v => sep q fun x => app (app E (opair n (app B (opair n x)))) ∅ = v
  have hcm : ∀ n v x, x ∈ c n v ↔ x ∈ q ∧ app (app E (opair n (app B (opair n x)))) ∅ = v := fun n v x => mem_sep
  have hc : ∀ {n v}, n ∈ (omega : V) → (app F (i n) = i v ↔ c n v ∈ J ∧ sUnion (c n v) = sUnion q) := fun {n v} hn => by
    obtain ⟨r, b, hr, hrq, hb, hE, -⟩ := hcap n hn
    obtain ⟨w, -, h1⟩ := hv (i n) (i.mem_omega_iff.2 hn)
    rw [hF' _ (i.mem_omega_iff.2 hn) w h1, i.eq_iff] at hE
    have h2 : ∀ x, x ∈ r → x ∩ sUnion q ∈ c n w := fun x hx => (hcm _ _ _).2 ⟨hrq.2 x hx, by rw [hb x hx, ← hE, app_cstF]⟩
    constructor
    · intro h
      obtain rfl : w = v := i.eq_iff.1 (h1.symm.trans h)
      have h3 : sUnion (c n w) = sUnion q := SetModel.ext fun z => ⟨fun hz => by
        obtain ⟨x, hx, hz⟩ := mem_sUnion.1 hz; exact mem_sUnion.2 ⟨x, ((hcm _ _ _).1 hx).1, hz⟩, fun hz => by
        obtain ⟨x, hx, hzx⟩ := mem_sUnion.1 (hrq.1 z hz)
        exact mem_sUnion.2 ⟨_, h2 x hx, mem_inter.2 ⟨hzx, hz⟩⟩⟩
      refine ⟨J.mem_of_pr hr (isTrans_mem_Vs hl (fun x hx => ((hcm _ _ _).1 hx).1) hqV) (fun x hx => (mem_condQ.1 (J.mem_P hq)).2.2 x ((hcm _ _ _).1 hx).1)
        ⟨by rw [h3]; exact hrq.1, fun x hx => by rw [h3]; exact h2 x hx⟩, h3⟩
    · rintro ⟨h3, h4⟩
      obtain ⟨t, ht, h5, h6⟩ := J.dir h3 hr
      obtain ⟨x, hx⟩ := (mem_condQ.1 (J.mem_P ht)).2.1.nonempty
      have h7 := (le_towerRel.1 h5).2.2.2 x hx
      have h8 := h2 _ ((le_towerRel.1 h6).2.2.2 x hx)
      rw [h4] at h7
      rw [inter_inter_of hrq.1] at h8
      rw [h1, ← ((hcm _ _ _).1 h7).2, ← ((hcm _ _ _).1 h8).2]
  let τ : V := repl (sep (prod omega (Vs β)) fun z => sUnion (c (pfst z) (psnd z)) = sUnion q) fun z => opair z (c (pfst z) (psnd z))
  have hτ : ∀ z b, opair z b ∈ τ ↔ ∃ n v, n ∈ (omega : V) ∧ v ∈ Vs β ∧ sUnion (c n v) = sUnion q ∧ z = opair n v ∧ b = c n v := fun z b => by
    rw [mem_repl]
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h
      obtain ⟨hw, h1⟩ := (mem_sep).1 hw
      obtain ⟨n, v, hn, hv, rfl⟩ := mem_prod.1 hw
      simp only [pfst_opair, psnd_opair] at h1 ⊢
      exact ⟨n, v, hn, hv, h1, rfl, rfl⟩
    · rintro ⟨n, v, hn, hv, h1, rfl, rfl⟩
      exact ⟨_, (mem_sep).2 ⟨opair_mem_prod.2 ⟨hn, hv⟩, by simpa using h1⟩, by simp⟩
  refine ⟨k.sel τ, SetModel.ext fun z => ?_⟩
  rw [EndEmb.mem_map, hF.mem_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, b, h1, h2, rfl⟩ := k.mem_sel.1 hw
    obtain ⟨n, v, hn, hvβ, h3, rfl, rfl⟩ := (hτ _ _).1 h1
    refine ⟨i n, i.mem_omega_iff.2 hn, ?_⟩
    rw [evEmb_chk, (hc hn).2 ⟨((hk _).1 h2).1, h3⟩, i.map_opair]
  · rintro ⟨n', hn', rfl⟩
    obtain ⟨n, hn, rfl⟩ := i.exists_omega hn'
    obtain ⟨v, hvβ, h1⟩ := hv _ hn'
    obtain ⟨h2, h3⟩ := (hc hn).1 h1
    refine ⟨_, k.mem_sel.2 ⟨_, _, (hτ _ _).2 ⟨n, v, hn, hvβ, h3, rfl, rfl⟩, (hk _).2 ⟨h2, isTrans_mem_Vs hη (fun x hx => ((hcm _ _ _).1 hx).1) hqη⟩, rfl⟩, ?_⟩
    rw [evEmb_chk, h1, i.map_opair]

end Generic

end

end ZFC

end SetModel
