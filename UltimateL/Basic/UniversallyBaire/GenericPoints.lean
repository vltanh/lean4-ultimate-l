module

public import UltimateL.Basic.Forcing.Descent
public import UltimateL.Basic.Forcing.SmallExtensions
public import UltimateL.Basic.SetTheory.Lift
public import UltimateL.Basic.StationaryTower.Defs
public import UltimateL.Basic.UniversallyBaire.ExistsTrees

/-!
# Filters that are generic over countable sets

Let `κ` be inaccessible, and let `T` be a set of filters on `Col(ω, <κ)` that is not covered by countably many nowhere dense sets. Then the countable sets `c ⊆ V_κ` over which some element of
`T` is generic form a stationary set (`isStat_genSet`). A filter `g` is generic over `c` when it meets, in an element of `c`, each predense set of `c` (`CGen`).

For a function `F` on the finite subsets of `V_κ`, take `β < κ` such that `V_β` is closed under `F`, and a map of an ordinal `γ < κ` onto `V_β`. The coordinate `γ` of a filter
enumerates a countable subset of `V_β`. For all filters outside countably many nowhere dense sets, this subset is closed under `F` and the filter is generic over it.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

open NameSpace Descent

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- The filter `g` on `P` meets, in an element of `c`, each predense set of `c`. -/
def CGen (P R c g : V) : Prop := ∀ D, D ∈ c → D ⊆ P → (∀ q, q ∈ P → ∃ d, d ∈ D ∧ ∃ r, Le P R r q ∧ Le P R r d) → ∃ d, d ∈ D ∧ d ∈ c ∧ d ∈ g

@[defn] protected theorem DP.cGen {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => CGen (f c) (g c) (h c) (k c) := by unfold CGen; prove_def

/-- The countable subsets of `V_κ` over which some element of `T` is generic. -/
noncomputable def genSet (κ T : V) : V := sep (power (Vs κ)) fun c => c ≼ᶜ omega ∧ ∃ g, g ∈ T ∧ CGen (colP κ) (colR κ) c g

@[defn] protected theorem DT.genSet {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => genSet (f c) (g c) := by unfold SetModel.genSet; prove_def

theorem mem_genSet {κ T c : V} : c ∈ genSet κ T ↔ c ⊆ Vs κ ∧ c ≼ᶜ omega ∧ ∃ g, g ∈ T ∧ CGen (colP κ) (colR κ) c g := by rw [genSet, mem_sep, mem_power]

theorem fins_omega_leC : fins (omega : V) ≼ᶜ omega := by
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  let F : V → V → V := fun x y => upair (x ∪ upair y y) (x ∪ upair y y)
  have hF : DT fun c : Fin 2 → V => F (c 0) (c 1) := by prove_def
  let C := clo F (upair ∅ ∅ ∪ omega : V)
  have h1 : SizeLt C ω₁ := sizeLt_clo hF hω₁.smallCard (hω₁.smallCard.union (hω₁.smallCard.singleton _) (hω₁.sizeLt_iff.2 (.refl _))) fun x y _ _ => hω₁.smallCard.singleton _
  refine (leC_of_subset fun s hs => ?_).trans (hω₁.sizeLt_iff.1 h1)
  refine fins_induction (P := fun s => s ∈ C) (subset_clo hF _ (by simp)) (fun s x _ hx ih => ?_) hs (by prove_def)
  exact clo_closed hF ih (subset_clo hF _ (mem_union.2 (.inr hx))) _ (by simp [F])

theorem fins_subset_Vs {κ : V} (hκ : IsLim κ) : fins (Vs κ) ⊆ Vs κ := fun s hs =>
  fins_induction (P := fun s => s ∈ Vs κ) (isTrans_mem_Vs hκ (fun z hz => (notMem_empty z hz).elim) (ord_mem_Vs hκ (empty_mem_lim hκ)))
    (fun _ _ _ hx ih => union_mem_Vs hκ ih (upair_mem_Vs hκ hx hx)) hs (by prove_def)

/-- Below an inaccessible cardinal `κ` there is `β` such that `V_β` is closed under a given function on the finite subsets of `V_κ`. -/
theorem IsInacc.exists_closed_Vs {κ F : V} (hκ : IsInacc κ) (hF : IsFunc F (fins (Vs κ)) (fins (Vs κ))) : ∃ β, β ∈ κ ∧ ∅ ∈ β ∧ ClosedUnder F (Vs β) := by
  have hl : IsLim κ := hκ.1.1
  have hs := hκ.smallCard
  obtain ⟨θ, -, hθ⟩ := exists_fn (R := fun x y => y ∈ κ ∧ ∀ s, s ∈ fins (Vs x) → app F s ⊆ Vs y) κ (fun x hx => by
    have hxκ : Vs x ⊆ Vs κ := Vs_mono (hl.1.mem hx) hl.1 (hl.1.1 x hx)
    have hsz : SizeLt (fins (Vs x)) κ := SmallCard.subset (fun s hs => mem_power.2 (fins_subset hs)) (hκ.power (hκ.sizeLt_of_mem (Vs_mem_Vs hl hx)))
    obtain ⟨β, hβ, h1⟩ := hs.bounded hsz (F := fun s => rk (app F s)) (by prove_def) fun s hs =>
      (mem_Vs hl.1).1 (fins_subset_Vs hl _ (hF.app_mem (fins_mono hxκ _ hs)))
    have hβO := hl.1.mem hβ
    exact ⟨β, hβ, fun s hs => isTrans_Vs hβO _ ((mem_Vs hβO).2 (h1 s hs))⟩) (by prove_def)
  obtain ⟨C, hC, hCl, hCθ⟩ := hκ.exists_closed_lim (θ := app θ) (by prove_def) fun x hx => (hθ x hx).1
  refine ⟨C, hC, empty_mem_lim hCl, fun s hs => ?_⟩
  obtain ⟨α, hα, h1⟩ : ∃ α, α ∈ C ∧ s ⊆ Vs α := by
    refine fins_induction (P := fun s => ∃ α, α ∈ C ∧ s ⊆ Vs α) ⟨∅, empty_mem_lim hCl, fun z hz => (notMem_empty z hz).elim⟩ (fun s x _ hx ⟨α, hα, ih⟩ => ?_) hs (by prove_def)
    have h2 := hCl.2.2 _ ((mem_Vs hCl.1).1 hx)
    have h3 := hCl.1.union_mem hα h2
    refine ⟨_, h3, fun z hz => ?_⟩
    rcases mem_union.1 hz with hz | hz
    · exact Vs_mono (hCl.1.mem hα) (hCl.1.mem h3) (fun w hw => mem_union.2 (.inl hw)) _ (ih z hz)
    · obtain rfl := (mem_upair.1 hz).elim id id
      exact Vs_mono (hCl.1.mem h2) (hCl.1.mem h3) (fun w hw => mem_union.2 (.inr hw)) _ (mem_Vs_succ_rk z)
  have hακ := hl.1.trans hα hC
  exact fun z hz => Vs_mono (hCl.1.mem (hCθ α hα)) hCl.1 (hCl.1.1 _ (hCθ α hα)) _ ((hθ α hακ).2 s (mem_fins_of_subset hs h1) z hz)

namespace GenericPoints

variable {κ γ e : V}

/-- The condition `q` gives the value `y = e(ξ)` at the coordinate `γ` and the number `n`. -/
def At (γ e q n y : V) : Prop := ∃ ξ, opair (opair γ n) ξ ∈ q ∧ y = app e ξ

@[defn] protected theorem DP.at {m : ℕ} {f g h k l : (Fin m → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hl : DT l) :
    DP fun c => At (f c) (g c) (h c) (k c) (l c) := by unfold SetModel.GenericPoints.At; prove_def

theorem At.mono {q r n y : V} (h : At γ e q n y) (hqr : q ⊆ r) : At γ e r n y := let ⟨ξ, h1, h2⟩ := h; ⟨ξ, hqr _ h1, h2⟩

theorem At.unique {q n y y' : V} (hq : q ∈ colP κ) (h : At γ e q n y) (h' : At γ e q n y') : y = y' := by
  obtain ⟨ξ, h1, rfl⟩ := h
  obtain ⟨ξ', h2, rfl⟩ := h'
  rw [(mem_colP.1 hq).2.1 _ _ _ h1 h2]

theorem At.mem_omega {q n y : V} (hq : q ∈ colP κ) (h : At γ e q n y) : n ∈ (omega : V) := by
  obtain ⟨ξ, h1, -⟩ := h
  exact (opair_mem_prod.1 (opair_mem_prod.1 (fins_subset (mem_colP.1 hq).1 _ h1)).1).2

/-- A new value at the coordinate `γ`. -/
theorem exists_new (hκ : IsOrd κ) (hγ : γ ∈ κ) {q ξ : V} (hq : q ∈ colP κ) (hξ : ξ ∈ γ) : ∃ r, r ∈ colP κ ∧ q ⊆ r ∧ ∃ n, n ∈ (omega : V) ∧ At γ e r n (app e ξ) := by
  obtain ⟨m, hm⟩ := exists_isGap hq γ
  exact ⟨_, insert_mem_colP hq hγ hm.1 hξ (hκ.trans hξ hγ) hm.2.1, fun z hz => mem_union.2 (.inl hz), m, hm.1, ξ, by simp, rfl⟩

/-- A value at a given number. -/
theorem exists_at (hκ : IsOrd κ) (hγ : γ ∈ κ) (h0 : ∃ ξ, ξ ∈ γ) {q n : V} (hq : q ∈ colP κ) (hn : n ∈ (omega : V)) : ∃ r, r ∈ colP κ ∧ q ⊆ r ∧ ∃ y, At γ e r n y := by
  by_cases h : ∃ ξ, opair (opair γ n) ξ ∈ q
  · obtain ⟨ξ, h⟩ := h
    exact ⟨q, hq, Subset.refl _, _, ξ, h, rfl⟩
  · obtain ⟨ξ, hξ⟩ := h0
    exact ⟨_, insert_mem_colP hq hγ hn hξ (hκ.trans hξ hγ) fun w hw => h ⟨w, hw⟩, fun z hz => mem_union.2 (.inl hz), _, ξ, by simp, rfl⟩

/-- Values for a finite set of numbers, and the finite set of these values. -/
theorem exists_at_fins {X : V} (hκ : IsOrd κ) (hγ : γ ∈ κ) (h0 : ∃ ξ, ξ ∈ γ) (he : ∀ ξ, ξ ∈ γ → app e ξ ∈ X) {q a : V} (hq : q ∈ colP κ) (ha : a ∈ fins (omega : V)) :
    ∃ r, r ∈ colP κ ∧ q ⊆ r ∧ (∀ n, n ∈ a → ∃ y, At γ e r n y) ∧ ∃ s, s ∈ fins X ∧ ∀ y, y ∈ s ↔ ∃ n, n ∈ a ∧ At γ e r n y := by
  refine fins_induction (P := fun a => ∃ r, r ∈ colP κ ∧ q ⊆ r ∧ (∀ n, n ∈ a → ∃ y, At γ e r n y) ∧ ∃ s, s ∈ fins X ∧ ∀ y, y ∈ s ↔ ∃ n, n ∈ a ∧ At γ e r n y)
    ⟨q, hq, Subset.refl _, fun n hn => (notMem_empty n hn).elim, ∅, empty_mem_fins _, fun y => ⟨fun hy => (notMem_empty y hy).elim, fun ⟨n, hn, _⟩ => (notMem_empty n hn).elim⟩⟩
    (fun a n _ hn ⟨r, hr, hqr, h1, s, hs, h2⟩ => ?_) ha (by prove_def)
  obtain ⟨r', hr', hrr, y, hy⟩ := exists_at (e := e) hκ hγ h0 hr hn
  have hyX : y ∈ X := by
    obtain ⟨ξ, h3, rfl⟩ := hy
    exact he ξ ((mem_colP.1 hr').2.2 _ _ _ h3)
  refine ⟨r', hr', Subset.trans hqr hrr, fun m hm => ?_, _, insert_mem_fins hs hyX, fun z => ?_⟩
  · rcases mem_union.1 hm with hm | hm
    · obtain ⟨z, hz⟩ := h1 m hm; exact ⟨z, hz.mono hrr⟩
    · obtain rfl := (mem_upair.1 hm).elim id id; exact ⟨y, hy⟩
  · rw [mem_union, mem_upair, or_self, h2]
    constructor
    · rintro (⟨m, hm, h3⟩ | rfl)
      · exact ⟨m, mem_union.2 (.inl hm), h3.mono hrr⟩
      · exact ⟨n, by simp, hy⟩
    · rintro ⟨m, hm, h3⟩
      rcases mem_union.1 hm with hm | hm
      · obtain ⟨w, hw⟩ := h1 m hm
        obtain rfl := (hw.mono hrr).unique hr' h3
        exact .inl ⟨m, hm, hw⟩
      · obtain rfl := (mem_upair.1 hm).elim id id
        exact .inr (h3.unique hr' hy)

/-- All elements of a finite set as values. -/
theorem exists_new_fins {X : V} (hκ : IsOrd κ) (hγ : γ ∈ κ) (he : ∀ y, y ∈ X → ∃ ξ, ξ ∈ γ ∧ app e ξ = y) {q s : V} (hq : q ∈ colP κ) (hs : s ∈ fins X) :
    ∃ r, r ∈ colP κ ∧ q ⊆ r ∧ ∀ y, y ∈ s → ∃ n, n ∈ (omega : V) ∧ At γ e r n y := by
  refine fins_induction (P := fun s => ∃ r, r ∈ colP κ ∧ q ⊆ r ∧ ∀ y, y ∈ s → ∃ n, n ∈ (omega : V) ∧ At γ e r n y)
    ⟨q, hq, Subset.refl _, fun y hy => (notMem_empty y hy).elim⟩ (fun s y _ hy ⟨r, hr, hqr, h1⟩ => ?_) hs (by prove_def)
  obtain ⟨ξ, hξ, rfl⟩ := he y hy
  obtain ⟨r', hr', hrr, n, hn, h2⟩ := exists_new (e := e) hκ hγ hr hξ
  refine ⟨r', hr', Subset.trans hqr hrr, fun z hz => ?_⟩
  rcases mem_union.1 hz with hz | hz
  · obtain ⟨m, hm, h3⟩ := h1 z hz; exact ⟨m, hm, h3.mono hrr⟩
  · obtain rfl := (mem_upair.1 hz).elim id id; exact ⟨n, hn, h2⟩

end GenericPoints

open GenericPoints

/-- **Generic points in nonmeager sets.** Let `T` be a set of filters on `Col(ω, <κ)`, `κ` inaccessible, that is not covered by countably many nowhere dense sets. For each function on the finite
subsets of `V_κ` there are a countable set closed under the function and an element of `T` that is generic over it. -/
theorem exists_mem_genSet {κ τ T F : V} (hκ : IsInacc κ) (hT : T ⊆ spc (colP κ) (colR κ) τ)
    (hTm : ∀ N, (∀ k, k ∈ (omega : V) → ∀ q, q ∈ colP κ → ∃ r, Le (colP κ) (colR κ) r q ∧ Avoid (colP κ) (colR κ) τ (app N k) r) → ∃ g, g ∈ T ∧ ∀ k, k ∈ (omega : V) → g ∉ app N k)
    (hF : IsFunc F (fins (Vs κ)) (fins (Vs κ))) : ∃ c, c ∈ genSet κ T ∧ ClosedUnder F c := by
  have hl : IsLim κ := hκ.1.1
  have hκO := hl.1
  obtain ⟨β, hβ, h0β, hβF⟩ := hκ.exists_closed_Vs hF
  have hβO := hκO.mem hβ
  have hβκ : Vs β ⊆ Vs κ := Vs_mono hβO hκO (hκO.1 β hβ)
  have h0 : ∅ ∈ Vs β := (mem_Vs' ).2 ⟨∅, h0β, fun z hz => (notMem_empty z hz).elim⟩
  -- an ordinal that maps onto `V_β`
  obtain ⟨γ, hγ, i, hi, hi'⟩ := hκ.sizeLt_of_mem (Vs_mem_Vs hl hβ)
  obtain ⟨e, -, he⟩ := exists_fn (R := fun v y => y ∈ Vs β ∧ ((∃ x, x ∈ Vs β ∧ app i x = v) → app i y = v)) γ fun v _ => by
    by_cases h1 : ∃ x, x ∈ Vs β ∧ app i x = v
    · obtain ⟨x, hx, h2⟩ := h1; exact ⟨x, hx, fun _ => h2⟩
    · exact ⟨∅, h0, fun h2 => (h1 h2).elim⟩
  have he1 : ∀ ξ, ξ ∈ γ → app e ξ ∈ Vs β := fun ξ hξ => (he ξ hξ).1
  have he2 : ∀ y, y ∈ Vs β → ∃ ξ, ξ ∈ γ ∧ app e ξ = y := fun y hy => by
    have h1 := hi.app_mem hy
    exact ⟨_, h1, hi' _ _ (he1 _ h1) hy ((he _ h1).2 ⟨y, hy, rfl⟩)⟩
  have hγ0 : ∃ ξ, ξ ∈ γ := ⟨_, hi.app_mem h0⟩
  have hAt : ∀ {q n y}, q ∈ colP κ → At γ e q n y → y ∈ Vs β := fun hq h => by
    obtain ⟨ξ, h1, rfl⟩ := h
    exact he1 _ ((mem_colP.1 hq).2.2 _ _ _ h1)
  -- the nowhere dense sets
  obtain ⟨f, -, -, hf⟩ := exists_enum_omega ∅ (fins_omega_leC (V := V))
  let G₁ : V → V → Prop := fun a q => (∀ n, n ∈ a → ∃ y, At γ e q n y) ∧ ∃ s, s ∈ fins (Vs β) ∧ (∀ y, y ∈ s ↔ ∃ n, n ∈ a ∧ At γ e q n y) ∧
    ∀ w, w ∈ app F s → ∃ n, n ∈ (omega : V) ∧ At γ e q n w
  let G₂ : V → V → Prop := fun n q => ∃ y, At γ e q n y ∧ (y ⊆ colP κ → (∀ q, q ∈ colP κ → ∃ d, d ∈ y ∧ ∃ r, Le (colP κ) (colR κ) r q ∧ Le (colP κ) (colR κ) r d) →
    ∃ d, d ∈ y ∧ Le (colP κ) (colR κ) q d ∧ ∃ m, m ∈ (omega : V) ∧ At γ e q m d)
  let N : V := lam omega fun k => sep (spc (colP κ) (colR κ) τ) fun g => ¬ ((∃ q, q ∈ g ∧ (app f k ∈ fins (omega : V) → G₁ (app f k) q)) ∧ ∃ q, q ∈ g ∧ G₂ k q)
  have hG₁ : DP fun c : Fin 2 → V => G₁ (c 0) (c 1) := by simp only [G₁]; prove_def
  have hG₂ : DP fun c : Fin 2 → V => G₂ (c 0) (c 1) := by simp only [G₂]; prove_def
  have hG₁' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => G₁ (f c) (g c) := fun hf hg => DP.comp₂ hG₁ hf hg
  have hG₂' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => G₂ (f c) (g c) := fun hf hg => DP.comp₂ hG₂ hf hg
  have hN : ∀ {k g}, k ∈ (omega : V) → g ∈ spc (colP κ) (colR κ) τ → g ∉ app N k →
      (∃ q, q ∈ g ∧ (app f k ∈ fins (omega : V) → G₁ (app f k) q)) ∧ ∃ q, q ∈ g ∧ G₂ k q := fun {k g} hk hg h => by
    by_contra h1
    exact h (by rw [show app N k = _ from app_lam hk]; exact (mem_sep).2 ⟨hg, h1⟩)
  obtain ⟨g, hgT, hgN⟩ := hTm N fun k hk q hq => by
    -- density
    obtain ⟨r, hr, hqr, h1⟩ : ∃ r, r ∈ colP κ ∧ q ⊆ r ∧ (app f k ∈ fins (omega : V) → G₁ (app f k) r) := by
      by_cases ha : app f k ∈ fins (omega : V)
      · obtain ⟨r, hr, hqr, h1, s, hs, h2⟩ := exists_at_fins hκO hγ hγ0 he1 hq ha
        have hFs : app F s ∈ fins (Vs β) := mem_fins_of_subset (hF.app_mem (fins_mono hβκ _ hs)) (hβF s hs)
        obtain ⟨r', hr', hrr, h3⟩ := exists_new_fins (e := e) hκO hγ he2 hr hFs
        refine ⟨r', hr', Subset.trans hqr hrr, fun _ => ⟨fun n hn => let ⟨y, hy⟩ := h1 n hn; ⟨y, hy.mono hrr⟩, s, hs, fun y => (h2 y).trans ?_, h3⟩⟩
        refine exists_congr fun n => and_congr_right fun hn => ⟨fun h => h.mono hrr, fun h => ?_⟩
        obtain ⟨y', hy'⟩ := h1 n hn
        exact (hy'.mono hrr).unique hr' h ▸ hy'
      · exact ⟨q, hq, Subset.refl _, fun h => (ha h).elim⟩
    obtain ⟨r', hr', hrr, h2⟩ : ∃ r', r' ∈ colP κ ∧ r ⊆ r' ∧ G₂ k r' := by
      obtain ⟨r', hr', hrr, y, hy⟩ := exists_at (e := e) hκO hγ hγ0 hr hk
      by_cases h2 : y ⊆ colP κ ∧ ∀ q, q ∈ colP κ → ∃ d, d ∈ y ∧ ∃ r, Le (colP κ) (colR κ) r q ∧ Le (colP κ) (colR κ) r d
      · obtain ⟨d, hd, t, ht, htd⟩ := h2.2 r' hr'
        have hdβ : d ∈ Vs β := isTrans_Vs hβO _ (hAt hr' hy) _ hd
        obtain ⟨ξ, hξ, rfl⟩ := he2 d hdβ
        obtain ⟨t', ht', htt, m, hm, h3⟩ := exists_new (e := e) hκO hγ ht.1 hξ
        have h4 := (le_colR.1 ht).2.2
        exact ⟨t', ht', Subset.trans (Subset.trans hrr h4) htt, y, hy.mono (Subset.trans h4 htt), fun _ _ => ⟨_, hd, le_colR.2 ⟨ht', htd.2.1, Subset.trans (le_colR.1 htd).2.2 htt⟩, m, hm, h3⟩⟩
      · exact ⟨r', hr', hrr, y, hy, fun h3 h4 => (h2 ⟨h3, h4⟩).elim⟩
    refine ⟨r', le_colR.2 ⟨hr', hq, Subset.trans hqr hrr⟩, fun g hg hrg hgN => ?_⟩
    rw [show app N k = _ from app_lam hk] at hgN
    exact ((mem_sep).1 hgN).2 ⟨⟨r, (mem_spc.1 hg).1.2.2.1 _ _ hrg (le_colR.2 ⟨hr', hr, hrr⟩), h1⟩, r', hrg, h2⟩
  have hg := hT g hgT
  obtain ⟨hgP, ⟨q₀, hq₀⟩, hgu, hgd⟩ := (mem_spc.1 hg).1
  have huniq : ∀ {q q' n y y'}, q ∈ g → q' ∈ g → At γ e q n y → At γ e q' n y' → y = y' := fun hq hq' h h' => by
    obtain ⟨r, hr, h1, h2⟩ := hgd _ _ hq hq'
    exact (h.mono (le_colR.1 h1).2.2).unique (hgP r hr) (h'.mono (le_colR.1 h2).2.2)
  let c : V := sep (Vs β) fun y => ∃ q, q ∈ g ∧ ∃ n, n ∈ (omega : V) ∧ At γ e q n y
  have hc : ∀ {y}, y ∈ c ↔ y ∈ Vs β ∧ ∃ q, q ∈ g ∧ ∃ n, n ∈ (omega : V) ∧ At γ e q n y := fun {y} => mem_sep
  have hc' : ∀ {q n y}, q ∈ g → At γ e q n y → y ∈ c := fun hq h => hc.2 ⟨hAt (hgP _ hq) h, _, hq, _, h.mem_omega (hgP _ hq), h⟩
  refine ⟨c, mem_genSet.2 ⟨fun y hy => hβκ y (hc.1 hy).1, ?_, g, hgT, fun D hD hDP hDd => ?_⟩, fun s hs => ?_⟩
  · refine leC_of_surj (F := fun n => sUnion (sep (Vs β) fun y => ∃ q, q ∈ g ∧ At γ e q n y)) (fun y hy => ?_) (by prove_def)
    obtain ⟨hyβ, q, hq, n, hn, h1⟩ := hc.1 hy
    refine ⟨n, hn, SetModel.ext fun z => ?_⟩
    rw [mem_sUnion]
    constructor
    · rintro ⟨y', hy', hz⟩
      obtain ⟨-, q', hq', h2⟩ := (mem_sep).1 hy'
      rwa [huniq hq hq' h1 h2]
    · exact fun hz => ⟨y, (mem_sep).2 ⟨hyβ, q, hq, h1⟩, hz⟩
  · obtain ⟨-, q, hq, n, hn, h1⟩ := hc.1 hD
    obtain ⟨q', hq', y, h2, h3⟩ := (hN hn hg (hgN n hn)).2
    obtain rfl := huniq hq hq' h1 h2
    obtain ⟨d, hd, h4, m, -, h5⟩ := h3 hDP hDd
    exact ⟨d, hd, hc' hq' h5, hgu _ _ hq' h4⟩
  · -- closure under `F`
    obtain ⟨a, ha, h1⟩ : ∃ a, a ∈ fins (omega : V) ∧ ∀ y, y ∈ s ↔ ∃ n, n ∈ a ∧ ∃ q, q ∈ g ∧ At γ e q n y := by
      refine fins_induction (P := fun s => ∃ a, a ∈ fins (omega : V) ∧ ∀ y, y ∈ s ↔ ∃ n, n ∈ a ∧ ∃ q, q ∈ g ∧ At γ e q n y)
        ⟨∅, empty_mem_fins _, fun y => ⟨fun hy => (notMem_empty y hy).elim, fun ⟨n, hn, _⟩ => (notMem_empty n hn).elim⟩⟩ (fun s y _ hy ⟨a, ha, h1⟩ => ?_) hs (by prove_def)
      obtain ⟨-, q, hq, n, hn, h2⟩ := hc.1 hy
      refine ⟨_, insert_mem_fins ha hn, fun z => ?_⟩
      rw [mem_union, mem_upair, or_self, h1]
      constructor
      · rintro (⟨m, hm, h3⟩ | rfl)
        · exact ⟨m, mem_union.2 (.inl hm), h3⟩
        · exact ⟨n, by simp, q, hq, h2⟩
      · rintro ⟨m, hm, q', hq', h3⟩
        rcases mem_union.1 hm with hm | hm
        · exact .inl ⟨m, hm, q', hq', h3⟩
        · obtain rfl := (mem_upair.1 hm).elim id id
          exact .inr (huniq hq' hq h3 h2)
    obtain ⟨k, hk, rfl⟩ := hf a ha
    obtain ⟨q, hq, h2⟩ := (hN hk hg (hgN k hk)).1
    obtain ⟨h3, s', -, h4, h5⟩ := h2 ha
    obtain rfl : s = s' := SetModel.ext fun y => by
      rw [h1, h4]
      refine exists_congr fun n => and_congr_right fun hn => ⟨fun ⟨q', hq', h6⟩ => ?_, fun h6 => ⟨q, hq, h6⟩⟩
      obtain ⟨y', h7⟩ := h3 n hn
      exact huniq hq' hq h6 h7 ▸ h7
    exact fun w hw => let ⟨n, _, h6⟩ := h5 w hw; hc' hq h6

/-- The countable sets over which some element of `T` is generic form a stationary set of subsets of `V_κ`. -/
theorem isStat_genSet {κ τ T : V} (hκ : IsInacc κ) (hT : T ⊆ spc (colP κ) (colR κ) τ)
    (hTm : ∀ N, (∀ k, k ∈ (omega : V) → ∀ q, q ∈ colP κ → ∃ r, Le (colP κ) (colR κ) r q ∧ Avoid (colP κ) (colR κ) τ (app N k) r) → ∃ g, g ∈ T ∧ ∀ k, k ∈ (omega : V) → g ∉ app N k) :
    IsStat (genSet κ T) ∧ sUnion (genSet κ T) = Vs κ := by
  have hU : sUnion (genSet κ T) = Vs κ := SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact ⟨fun F hF => by rw [hU] at hF; exact exists_mem_genSet hκ hT hTm hF, hU⟩
  · obtain ⟨c, hc, hxc⟩ := mem_sUnion.1 hx
    exact (mem_genSet.1 hc).1 x hxc
  · obtain ⟨c, hc, h1⟩ := exists_mem_genSet (F := lam (fins (Vs κ)) fun _ => upair x x) hκ hT hTm ((isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact singleton_mem_fins hx)
    have h2 := h1 ∅ (empty_mem_fins _)
    rw [app_lam (empty_mem_fins _)] at h2
    exact mem_sUnion.2 ⟨c, hc, h2 x (by simp)⟩

end SetModel
