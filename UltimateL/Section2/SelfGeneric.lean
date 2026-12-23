module

public import UltimateL.Section2.Capturing
public import UltimateL.Section2.Covering

/-!
# The self-generic model

Let `K` be a generic filter on `𝕏^*`. The union `𝒳^*` of `K` is an elementary submodel of `𝒜^*`, and `𝒳 = 𝒳^* ∩ V_Θ`
(`Frame.𝒳`) is an elementary submodel of the universe. By the capturing lemma, the conditions of the tower that `𝒳`
captures form a filter `G` that is generic over `𝒳` (`Frame.G`).

The paper passes to the transitive collapse of `𝒳`. Here `𝒳` itself, a countable model of ZFC, is the ground model of the
extension `𝒳[G]`, and the collapse appears only as an embedding of `𝒳` in `V[K]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- The tower at `δ` whose conditions consist of sets of size less than `κ`. -/
noncomputable def tow (κ δ : V) (h : ∃ p, p ∈ condK κ δ) : ForcingNotion V :=
  ⟨condK κ δ, towerRel (condK κ δ), isPoset_towerRel h⟩

theorem le_tow {κ δ : V} {h : ∃ p, p ∈ condK κ δ} {a b : V} :
    Le (tow κ δ h).P (tow κ δ h).R a b ↔ a ∈ condK κ δ ∧ b ∈ condK κ δ ∧ Pr a b := le_towerRel

namespace Frame

variable (F : Frame V)

/-- The poset `𝕏^*`. -/
noncomputable def Xs : ForcingNotion V := xF F.ordδ F.smallκ F.alg

/-- The poset `𝕏_*`. -/
noncomputable def Xl : ForcingNotion V := xF F.ordδ F.smallκ F.alg₀

variable {F}

theorem one_mem : (upair ∅ ∅ : V) ∈ F.P := mem_condK.2 ⟨one_mem_Vs F.sc.isLim, isStat_one, fun x hx => by
  rw [mem_upair, or_self] at hx
  exact F.smallκ.of_countable (hx ▸ leC_of_subset fun z hz => (notMem_empty z hz).elim)⟩

/-- If `X ∩ Z ∈ c`, where `c` is a set of small subsets of `Z` in `X`, then `c` is a condition of the tower with union `Z`,
and `X` captures it. -/
theorem captures_of_inter {X c Z : V} (hX : IsElem (Vs F.Λ) F.g F.c X) (hc : c ∈ X) (hZ : Z ∈ X) (hZδ : Z ∈ Vs F.δ)
    (hcZ : ∀ x, x ∈ c → x ⊆ Z ∧ SizeLt x F.κ) (h : X ∩ Z ∈ c) : sUnion c = Z ∧ c ∈ F.P ∧ Captures X c := by
  have hcδ : c ∈ Vs F.δ := isTrans_mem_Vs F.sc.isLim (fun x hx => mem_power.2 (hcZ x hx).1)
    (power_mem_Vs F.sc.isLim hZδ)
  have hδΘ : ∀ z, z ∈ Vs F.δ → z ∈ Vs F.Θ := fun z hz => F.Vsl_subset z (F.Vsδ_subset z hz)
  have hcM : c ∈ F.sb hX := ⟨hc, hδΘ c hcδ⟩
  have hZM : Z ∈ F.sb hX := ⟨hZ, hδΘ Z hZδ⟩
  have hm := F.mem_inter_sb hX
  have hU : sUnion c = Z := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨x, hx, hz⟩ := mem_sUnion.1 hz; exact (hcZ x hx).1 z hz
    · by_contra hcon
      have h1 : ∃ z, z ∈ Z ∧ z ∉ sUnion c := by
        by_contra h'; push Not at h'; exact hcon h'
      obtain ⟨z, h2, h3⟩ := (Sub.iff₂ (M := F.sb hX) (P := fun Z c => ∃ z, z ∈ Z ∧ z ∉ sUnion c)
        (P' := fun Z c => ∃ z, z ∈ Z ∧ z ∉ sUnion c) (by prove_same) ⟨Z, hZM⟩ ⟨c, hcM⟩).2 h1
      refine h3 (mem_sUnion.2 ?_)
      have h4 : z ∈ sUnion (⟨c, hcM⟩ : F.sb hX) ↔ (z : V) ∈ sUnion c :=
        Sub.iff₂ (M := F.sb hX) (P := fun z c => z ∈ sUnion c) (P' := fun z c => z ∈ sUnion c) (by prove_same) z ⟨c, hcM⟩
      exact mem_sUnion.1 (h4.2 (mem_sUnion.2 ⟨_, h, mem_inter.2 ⟨z.2.1, Sub.coe_mem.2 h2⟩⟩))
  have hst : IsStat c := by
    by_contra hcon
    unfold IsStat at hcon
    push Not at hcon
    obtain ⟨E, h1, h2⟩ := (Sub.iff₁ (M := F.sb hX) (P := fun c => ∃ E, IsFunc E (fins (sUnion c)) (fins (sUnion c)) ∧
      ∀ x, x ∈ c → ¬ SetModel.ClosedUnder E x) (P' := fun c => ∃ E, IsFunc E (fins (sUnion c)) (fins (sUnion c)) ∧
      ∀ x, x ∈ c → ¬ SetModel.ClosedUnder E x) (by
        unfold SetModel.ClosedUnder IsFunc fins app ran prod opair; prove_same) ⟨c, hcM⟩).2 hcon
    obtain ⟨h3, h4⟩ := (Sub.iff₂ (M := F.sb hX) (P := fun E c => IsFunc E (fins (sUnion c)) (fins (sUnion c)) ∧
      ∀ x, x ∈ c → ¬ SetModel.ClosedUnder E x) (P' := fun E c => IsFunc E (fins (sUnion c)) (fins (sUnion c)) ∧
      ∀ x, x ∈ c → ¬ SetModel.ClosedUnder E x) (by
        unfold SetModel.ClosedUnder IsFunc fins app ran prod opair; prove_same) E ⟨c, hcM⟩).1 ⟨h1, h2⟩
    have h5 := Sub.closedUnder hm h3 E.2
    refine h4 _ h ?_
    rwa [hU, show X ∩ Vs F.Θ ∩ Z = X ∩ Z from ext fun z => by
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, isTrans_Vs F.limΘ.1 Z hZM.2 z h.2⟩, h.2⟩⟩] at h5
  exact ⟨hU, mem_condK.2 ⟨hcδ, hst, fun x hx => (hcZ x hx).2⟩, hc, by rwa [hU]⟩

/-! ### The union of a generic filter on `𝕏^*` -/

variable (K : Generic F.Xs)

variable {K} in
theorem isElem {X : V} (hX : X ∈ K) : IsElem (Vs F.Λ) F.g F.c X := (mem_xP.1 (K.mem_P hX)).1

variable {K} in
theorem mem_xP_of {X : V} (hX : X ∈ K) : X ∈ xP F.κ (Vs F.Λ) F.g F.c := K.mem_P hX

variable {K} in
theorem exists_common {X Y : V} (hX : X ∈ K) (hY : Y ∈ K) : ∃ Z, Z ∈ K ∧ EndExt F.δ Z X ∧ EndExt F.δ Z Y :=
  let ⟨Z, hZ, h1, h2⟩ := K.dir hX hY
  ⟨Z, hZ, (le_xR.1 h1).2.2, (le_xR.1 h2).2.2⟩

variable {K} in
/-- A definable class of conditions that is dense below a condition of `K` meets `K`. -/
theorem meets {D : V → Prop} (hD : DP fun c : Fin 1 → V => D (c 0)) {X : V} (hX : X ∈ K)
    (h : ∀ Y, Y ∈ xP F.κ (Vs F.Λ) F.g F.c → EndExt F.δ Y X →
      ∃ Z, Z ∈ xP F.κ (Vs F.Λ) F.g F.c ∧ EndExt F.δ Z Y ∧ D Z) : ∃ Z, Z ∈ K ∧ EndExt F.δ Z X ∧ D Z := by
  obtain ⟨Z, hZ, h1, h2⟩ := K.meets_below hD hX fun Y hY => by
    obtain ⟨h1, -, h2⟩ := le_xR.1 hY
    obtain ⟨Z, hZ, h3, h4⟩ := h Y h1 h2
    exact ⟨Z, le_xR.2 ⟨hZ, h1, h3⟩, h4⟩
  exact ⟨Z, hZ, (le_xR.1 h1).2.2, h2⟩

/-- The union `𝒳^*` of the conditions of `K`, a class of the universe. -/
def inX (x : V) : Prop := ∃ X, X ∈ K ∧ x ∈ X

theorem skClosed_inX : SkClosed (Vs F.Λ) F.g F.c (inX K) := by
  obtain ⟨X₀, hX₀⟩ := K.exists_mem
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x ⟨X, hX, hx⟩; exact (isElem hX).1 x hx
  · obtain ⟨x, hx⟩ := (isElem hX₀).2.1; exact ⟨x, X₀, hX₀, hx⟩
  · rintro x y ⟨X, hX, hx⟩ ⟨Y, hY, hy⟩
    obtain ⟨Z, hZ, h1, h2⟩ := exists_common hX hY
    exact ⟨Z, hZ, (isElem hZ).2.2.1 x y (h1.1 x hx) (h2.1 y hy)⟩
  · rintro f hf x ⟨X, hX, hx⟩
    exact ⟨X, hX, (isElem hX).2.2.2 f hf x hx⟩

/-- The elementary submodel `𝒳 = 𝒳^* ∩ V_Θ` of the universe. -/
noncomputable abbrev 𝒳 : L.ElementarySubstructure V := F.sub (skClosed_inX K)

variable {K}

theorem mem_𝒳 {x : V} : x ∈ 𝒳 K ↔ inX K x ∧ x ∈ Vs F.Θ := Iff.rfl

theorem mem_𝒳_of {X x : V} (hX : X ∈ K) (hx : x ∈ X) (hxΘ : x ∈ Vs F.Θ) : x ∈ 𝒳 K := ⟨⟨X, hX, hx⟩, hxΘ⟩

/-- `𝒳` has no new elements below `δ(X)`, for `X ∈ K`. -/
theorem inX_iff {X z : V} (hX : X ∈ K) (hz : z ∈ Vs (dl F.δ X)) : inX K z ↔ z ∈ X := by
  refine ⟨fun ⟨Y, hY, hzY⟩ => ?_, fun h => ⟨X, hX, h⟩⟩
  obtain ⟨Z, -, h1, h2⟩ := exists_common hX hY
  exact (h1.mem_iff hz).2 (h2.1 z hzY)

/-- The trace of `𝒳` on the union of a condition `a ∈ V_δ` of the tower that is in `X ∈ K`. -/
theorem inX_iff_of_mem {X a z : V} (hX : X ∈ K) (ha : a ∈ X) (haδ : a ∈ Vs F.δ) (hz : z ∈ sUnion a) :
    inX K z ↔ z ∈ X := by
  have h2 := isTrans_Vs (isOrd_dl F.ordδ X)
  obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
  exact inX_iff hX (h2 y (h2 a (F.mem_Vs_dl (isElem hX) ha haδ) y hy) z hz)

theorem exists_mem_of₂ {x y : V} (hx : inX K x) (hy : inX K y) : ∃ X, X ∈ K ∧ x ∈ X ∧ y ∈ X := by
  obtain ⟨X, hX, hx⟩ := hx
  obtain ⟨Y, hY, hy⟩ := hy
  obtain ⟨Z, hZ, h1, h2⟩ := exists_common hX hY
  exact ⟨Z, hZ, h1.1 x hx, h2.1 y hy⟩

/-! ### The filter `G` -/

variable (K)

/-- The supercompact cardinal, as an element of `𝒳`. -/
noncomputable def δ' : 𝒳 K := ⟨F.δ, F.δ_sub _⟩

/-- The cardinal of the closure, as an element of `𝒳`. -/
noncomputable def κ' : 𝒳 K := ⟨F.κ, F.κ_sub _⟩

theorem coe_condK : ((condK (κ' K) (δ' K) : 𝒳 K) : V) = F.P :=
  Sub.eq₂ (M := 𝒳 K) (F := condK) (F' := condK) (by
    unfold condK IsStat SetModel.ClosedUnder SizeLt LeC IsInj IsFunc fins app ran prod opair; prove_same) (κ' K) (δ' K)

variable {K}

theorem mem_condK' {a : 𝒳 K} : a ∈ condK (κ' K) (δ' K) ↔ (a : V) ∈ F.P := by
  rw [← coe_condK K, Sub.coe_mem]

theorem pr_iff {a b : 𝒳 K} : Pr a b ↔ Pr (a : V) b :=
  Sub.iff₂ (M := 𝒳 K) (P := Pr) (P' := Pr) (by unfold Pr; prove_same) a b

theorem P_mem_VΘ {a : V} (ha : a ∈ F.P) : a ∈ Vs F.Θ := F.Vsl_subset a (F.Vsδ_subset a (mem_condK.1 ha).1)

variable (K) in
/-- The tower of `𝒳`. -/
noncomputable def P𝒳 : ForcingNotion (𝒳 K) := tow (κ' K) (δ' K) (by
  obtain ⟨X, hX⟩ := K.exists_mem
  have h1 : (∅ : V) ∈ 𝒳 K := Sub.empty_mem
  exact ⟨⟨upair ∅ ∅, Sub.singleton_mem h1⟩, mem_condK'.2 one_mem⟩)

/-- `𝒳` captures the condition `a`. -/
def Capt (K : Generic F.Xs) (a : V) : Prop := ∃ X, X ∈ K ∧ Captures X a

theorem Capt.exists_ge {a X : V} (h : Capt K a) (ha : a ∈ F.P) (hX : X ∈ K) :
    ∃ Y, Y ∈ K ∧ EndExt F.δ Y X ∧ Captures Y a := by
  obtain ⟨Z, hZ, h⟩ := h
  obtain ⟨Y, hY, h1, h2⟩ := exists_common hX hZ
  exact ⟨Y, hY, h1, F.captures_mono (isElem hZ) h2 (mem_condK.1 ha).1 h⟩

theorem Captures.of_mem {X Z a : V} (h : Captures Z a) (ha : a ∈ F.P) (hZ : Z ∈ K) (hX : X ∈ K) (haX : a ∈ X) :
    Captures X a := by
  refine ⟨haX, ?_⟩
  rw [show X ∩ sUnion a = Z ∩ sUnion a from ext fun z => by
    simp only [mem_inter]
    refine and_congr_left fun hz => ?_
    rw [← inX_iff_of_mem hX haX (mem_condK.1 ha).1 hz, inX_iff_of_mem hZ h.1 (mem_condK.1 ha).1 hz] ]
  exact h.2

/-- A captured condition is captured by every condition of `K` that contains it. -/
theorem Capt.captures {a X : V} (h : Capt K a) (ha : a ∈ F.P) (hX : X ∈ K) (haX : a ∈ X) : Captures X a :=
  let ⟨_, hZ, h⟩ := h; Captures.of_mem h ha hZ hX haX

/-- **Corollary 2.9** (`cor:self-generic`). `𝒳` is self-generic: it captures an element of every predense set `A ∈ 𝒳`. -/
theorem selfGeneric {A : V} (hA : Predense F.P A) (hAK : inX K A) : ∃ b, b ∈ A ∧ Capt K b := by
  obtain ⟨X, hX, hAX⟩ := hAK
  obtain ⟨Z, hZ, -, b, hb, h⟩ := meets (K := K) (D := fun Z => ∃ b, b ∈ A ∧ Captures Z b)
    (by unfold Captures; prove_def) hX fun Y hY hYX => F.capturing hY hA (hYX.1 A hAX)
  exact ⟨b, hb, Z, hZ, h⟩

/-- **Lemma 2.15** (`lemma:generic`). The conditions that `𝒳` captures form a generic filter over `𝒳`.

Departure from the paper: the ground model is `𝒳`, not its transitive collapse `𝒳̄`, so `G` is the image of the paper's filter under `σ`. The paper proves that two
elements of `G` are compatible in the tower. A filter needs a common lower bound in `G`, and the proof here shows that the paper's lower bound is captured
by `𝒳`. -/
noncomputable def G (K : Generic F.Xs) : Generic (P𝒳 K) where
  carrier := {a | (a : V) ∈ F.P ∧ Capt K a}
  mem_P h := mem_condK'.2 h.1
  up := by
    rintro a b ⟨ha, hac⟩ hab
    obtain ⟨-, hb, hpr⟩ := le_tow.1 hab
    have hb' := mem_condK'.1 hb
    obtain ⟨X, hX, hbX⟩ := b.2.1
    obtain ⟨Y, hY, h1, h2⟩ := hac.exists_ge ha hX
    have h3 := pr_iff.1 hpr
    refine ⟨hb', Y, hY, h1.1 _ hbX, ?_⟩
    have := h3.2 _ h2.2
    rwa [inter_inter_of h3.1] at this
  dir := by
    rintro a b ⟨ha, hac⟩ ⟨hb, hbc⟩
    obtain ⟨X₀, hX₀, hbX⟩ := b.2.1
    obtain ⟨X, hX, h1, haX⟩ := hac.exists_ge ha hX₀
    have hbX := hbc.captures hb hX (h1.1 _ hbX)
    let c : V := sep (Pk F.κ (sUnion a ∪ sUnion b)) fun z => z ∩ sUnion a ∈ (a : V) ∧ z ∩ sUnion b ∈ (b : V)
    have hmem : ∀ z, z ∈ c ↔ z ∈ Pk F.κ (sUnion a ∪ sUnion b) ∧ z ∩ sUnion a ∈ (a : V) ∧ z ∩ sUnion b ∈ (b : V) :=
      fun z => mem_sep
    have haδ := (mem_condK.1 ha).1
    have hbδ := (mem_condK.1 hb).1
    have hE := isElem hX
    have haM : (a : V) ∈ F.sb hE := ⟨haX.1, a.2.2⟩
    have hbM : (b : V) ∈ F.sb hE := ⟨hbX.1, b.2.2⟩
    have hcM : c ∈ F.sb hE := Sub.mem_of₃ (M := F.sb hE) (F := fun a b k => sep (Pk k (sUnion a ∪ sUnion b)) fun z =>
      z ∩ sUnion a ∈ a ∧ z ∩ sUnion b ∈ b) (F' := fun a b k => sep (Pk k (sUnion a ∪ sUnion b)) fun z =>
      z ∩ sUnion a ∈ a ∧ z ∩ sUnion b ∈ b) (by
        unfold Pk SizeLt LeC IsInj IsFunc app ran prod opair; prove_same) haM hbM (F.κ_sub _)
    have hZM := Sub.union_mem (Sub.sUnion_mem haM) (Sub.sUnion_mem hbM)
    have hZ : ∀ {d : V}, sUnion d ⊆ sUnion a ∪ sUnion b → X ∩ (sUnion a ∪ sUnion b) ∩ sUnion d = X ∩ sUnion d :=
      fun h => inter_inter_of h
    have ha1 : sUnion (a : V) ⊆ sUnion a ∪ sUnion b := fun z hz => mem_union.2 (.inl hz)
    have hb1 : sUnion (b : V) ⊆ sUnion a ∪ sUnion b := fun z hz => mem_union.2 (.inr hz)
    obtain ⟨hU, hcP, hcX⟩ := captures_of_inter (F := F) hE hcM.1 hZM.1
      (union_mem_Vs F.sc.isLim (sUnion_mem_Vs F.sc.isLim haδ) (sUnion_mem_Vs F.sc.isLim hbδ))
      (fun x hx => mem_Pk.1 ((hmem x).1 hx).1) ((hmem _).2 ⟨mem_Pk.2 ⟨fun z hz => (mem_inter.1 hz).2,
        SmallCard.subset (fun z hz => (mem_inter.1 hz).1) (mem_xP.1 (mem_xP_of hX)).2⟩,
          by rw [hZ ha1]; exact haX.2, by rw [hZ hb1]; exact hbX.2⟩)
    let c' : 𝒳 K := ⟨c, mem_𝒳_of hX hcM.1 hcM.2⟩
    refine ⟨c', ⟨hcP, X, hX, hcX⟩, le_tow.2 ⟨mem_condK'.2 hcP, mem_condK'.2 ha, pr_iff.2 ⟨?_, fun x hx =>
      ((hmem x).1 hx).2.1⟩⟩, le_tow.2 ⟨mem_condK'.2 hcP, mem_condK'.2 hb, pr_iff.2 ⟨?_, fun x hx =>
        ((hmem x).1 hx).2.2⟩⟩⟩
    · change sUnion (a : V) ⊆ sUnion c; rw [hU]; exact ha1
    · change sUnion (b : V) ⊆ sUnion c; rw [hU]; exact hb1
  meets := by
    intro D hD
    have h1 : Predense (condK (κ' K) (δ' K)) (D ∩ condK (κ' K) (δ' K)) :=
      ⟨fun z hz => (mem_inter.1 hz).2, fun a ha => by
        obtain ⟨d, hdD, hd⟩ := hD a ha
        obtain ⟨h2, -, h3⟩ := le_tow.1 hd
        exact ⟨d, mem_inter.2 ⟨hdD, h2⟩, d, h2, h3, .refl d⟩⟩
    have h2 := (Sub.iff₂ (M := 𝒳 K) (P := Predense) (P' := Predense) (by unfold Predense Pr; prove_same) _ _).1 h1
    rw [coe_condK] at h2
    obtain ⟨b, hb, X, hX, hbX⟩ := selfGeneric h2 (D ∩ condK (κ' K) (δ' K)).2.1
    have hbP := h2.1 b hb
    let b' : 𝒳 K := ⟨b, mem_𝒳_of hX hbX.1 (P_mem_VΘ hbP)⟩
    have h3 : b' ∈ D ∩ condK (κ' K) (δ' K) := Sub.coe_mem.1 hb
    exact ⟨b', (mem_inter.1 h3).1, hbP, X, hX, hbX⟩

theorem mem_G {a : 𝒳 K} : a ∈ G K ↔ (a : V) ∈ F.P ∧ Capt K a := Iff.rfl

end Frame

end UltimateL
