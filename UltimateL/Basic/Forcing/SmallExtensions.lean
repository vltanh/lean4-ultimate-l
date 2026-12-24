module

public import UltimateL.Basic.Forcing.Absorption
public import UltimateL.Basic.Forcing.Quotient
public import UltimateL.Basic.SetTheory.Closure
public import UltimateL.Basic.SetTheory.SmallSets
public import UltimateL.Basic.SetTheory.InnerMeasures
public import UltimateL.Basic.SetTheory.Submodel
public import UltimateL.Basic.UniversallyBaire.Absoluteness

/-!
# Extending generic filters of initial segments of the Levy collapse

Let `δ` be inaccessible in `V`, and let `U` be a model of ZFC that contains `V`, in which `δ` is `ω₁`, and in which every `ω`-sequence of
elements of `V` belongs to an extension of `V` by a forcing notion of `V_δ` (`EndEmb.Caught`). Then every `V`-generic filter `h ∈ U` for
`Col(ω, <α)`, with `α < δ`, extends to a `V`-generic filter `h' ∈ U` for some `Col(ω, <α')`, with `α' < δ` as large as desired, such that
`V[h']` contains a given `ω`-sequence of elements of `V` of the model `U`, and `h'` a given condition that agrees with `h`
(`EndEmb.Caught.exists_extend`).
-/

@[expose] public section

namespace SetModel

universe u v

section Conditions

variable {V : Type u} [L.Structure V] [IsZF V] {α δ p : V}

/-- A condition of `Col(ω, <δ)`, with `δ` a limit ordinal, belongs to `Col(ω, <α)` for some `α < δ`. -/
theorem exists_mem_colP (hδ : IsLim δ) (hp : p ∈ colP δ) : ∃ α, α ∈ δ ∧ p ∈ colP α := by
  obtain ⟨h1, h2, h3⟩ := mem_colP.1 hp
  have key : ∃ α, α ∈ δ ∧ p ⊆ colS α := by
    refine fins_induction (X := prod (prod δ omega) δ) (P := fun s => ∃ α, α ∈ δ ∧ s ⊆ colS α) ?_ (fun s x hs hx ih => ?_) h1 (by prove_def)
    · obtain ⟨α, hα⟩ := hδ.2.1; exact ⟨α, hα, fun z hz => (notMem_empty z hz).elim⟩
    · obtain ⟨α, hα, h4⟩ := ih
      obtain ⟨z, v, hz, hv, rfl⟩ := mem_prod.1 hx
      obtain ⟨β, n, hβ, hn, rfl⟩ := mem_prod.1 hz
      have h5 := hδ.1.union_mem (hδ.1.union_mem hα (hδ.2.2 _ hβ)) (hδ.2.2 _ hv)
      refine ⟨_, h5, fun w hw => ?_⟩
      rcases mem_union.1 hw with hw | hw
      · obtain ⟨z, v', hz', hv', rfl⟩ := mem_prod.1 (h4 w hw)
        obtain ⟨β', n', hβ', hn', rfl⟩ := mem_prod.1 hz'
        exact opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨mem_union.2 (.inl (mem_union.2 (.inl hβ'))), hn'⟩, mem_union.2 (.inl (mem_union.2 (.inl hv')))⟩
      · obtain rfl := (mem_upair.1 hw).elim id id
        exact opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨mem_union.2 (.inl (mem_union.2 (.inr (mem_succ.2 (.inr rfl))))), hn⟩, mem_union.2 (.inr (mem_succ.2 (.inr rfl)))⟩
  obtain ⟨α, hα, h4⟩ := key
  exact ⟨α, hα, mem_colP.2 ⟨mem_fins_of_subset h1 h4, h2, h3⟩⟩

theorem IsInacc.sizeLt_colP (hδ : IsInacc δ) (hα : α ∈ δ) : SizeLt (colP α) δ := by
  have h1 : SizeLt α δ := ⟨α, hα, .refl α⟩
  have h2 := hδ.smallCard
  exact SmallCard.subset (fun p hp => mem_power.2 fun x hx => colP_subset hp hx) (hδ.power (SmallCard.prod h2 (SmallCard.prod h2 h1 (SmallCard.of_countable h2 (.refl _))) h1))

end Conditions

namespace EndEmb

variable {V : Type u} [L.Structure V] [IsZF V] {U : Type v} [L.Structure U] [IsZF U] (e : EndEmb V U) {α β δ q x : V}

/-- Every `ω`-sequence of elements of `V` that belongs to `U` is in an extension of `V` by a filter of `U` that is `V`-generic for a forcing notion of `V_δ`. -/
def Caught (δ : V) : Prop := ∀ F : U, IsFn F omega → (∀ n, n ∈ (omega : U) → ∃ v, app F n = e v) →
  ∃ ℚ : ForcingNotion V, ℚ.P ∈ Vs δ ∧ ∃ (k : Generic ℚ) (g : U), (∀ x, x ∈ g ↔ ∃ q, q ∈ k ∧ x = e q) ∧ ∃ a, F = ev g (e a)

variable {e}

theorem countable_of_sizeLt (hω₁ : IsOmega1 (e δ)) (hx : SizeLt x δ) : e x ≼ᶜ omega := by
  obtain ⟨β, hβ, h⟩ := hx
  exact (e.leC h).trans ((hω₁.2 _).1 (e.mem_iff.2 hβ)).2

end EndEmb

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {α δ p : V}

/-- Below an inaccessible cardinal there is a limit ordinal closed under a given operation. -/
theorem IsInacc.exists_closed_lim (hδ : IsInacc δ) {θ : V → V} (hθd : DT fun c : Fin 1 → V => θ (c 0)) (hθ : ∀ x, x ∈ δ → θ x ∈ δ) :
    ∃ C, C ∈ δ ∧ IsLim C ∧ ∀ x, x ∈ C → θ x ∈ C := by
  have hs := hδ.smallCard
  have hlim : IsLim δ := hδ.1.1
  have hθd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => θ (f c) := fun hf => hθd.subst (t := fun _ => _) fun _ => hf
  let F : V → V → V := fun x _ => succ (succ x ∪ θ x)
  have hF : DT fun c : Fin 2 → V => F (c 0) (c 1) := by prove_def
  have hFδ : ∀ x, x ∈ δ → succ x ∪ θ x ∈ δ := fun x hx => hlim.1.union_mem (hlim.2.2 _ hx) (hθ x hx)
  let C := clo F (succ ∅)
  have h0 : ∅ ∈ C := subset_clo hF _ (mem_succ.2 (.inr rfl))
  have hCδ : C ⊆ δ := clo_subset hF (fun z hz => by
    obtain rfl := (mem_succ.1 hz).resolve_left (notMem_empty z)
    exact empty_mem_lim hlim) fun x y hx _ z hz => hlim.1.trans hz (hlim.2.2 _ (hFδ x hx))
  have hCm : ∀ x y, x ∈ C → IsOrd y → y ⊆ succ x ∪ θ x → y ∈ C := fun x y hx hy h => clo_closed hF hx h0 _
    ((hy.mem_succ_iff (hlim.1.mem (hFδ x (hCδ x hx)))).2 h)
  have hCs : ∀ x, x ∈ C → succ x ∈ C := fun x hx => hCm x _ hx (hlim.1.mem (hCδ x hx)).succ fun z hz => mem_union.2 (.inl hz)
  have hCo : IsOrd C := ⟨fun x hx z hz => clo_closed hF hx h0 z (mem_succ.2 (.inl (mem_union.2 (.inl (mem_succ.2 (.inl hz)))))), fun x hx => (hlim.1.mem (hCδ x hx)).1⟩
  have hCsz : SizeLt C δ := sizeLt_clo hF hs (SmallCard.of_countable hs (succ_leC_omega (leC_of_subset fun z hz => (notMem_empty z hz).elim))) fun x y hx _ =>
    ⟨_, hlim.2.2 _ (hFδ x (hCδ x hx)), .refl _⟩
  refine ⟨C, hCo.mem_of_subset hlim.1 hCδ fun h => ?_, ⟨hCo, ⟨∅, h0⟩, hCs⟩, fun x hx => hCm x _ hx (hlim.1.mem (hθ x (hCδ x hx))) fun z hz => mem_union.2 (.inr hz)⟩
  obtain ⟨β, hβ, h1⟩ := hCsz
  rw [h] at h1
  exact hδ.1.isCard.2 β hβ h1

/-- **Closure points.** For a definable relation `Q` there is `γ < δ` such that every condition of `Col(ω, <γ)` that has an extension `q` with `Q q n` has one in `Col(ω, <γ)`, for each `n ∈ ω`. -/
theorem IsInacc.exists_closure_point (hδ : IsInacc δ) {Q : V → V → Prop} (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1)) :
    ∃ γ, γ ∈ δ ∧ ∀ p, p ∈ colP γ → ∀ n, n ∈ (omega : V) → (∃ q, q ∈ colP δ ∧ p ⊆ q ∧ Q q n) → ∃ q, q ∈ colP γ ∧ p ⊆ q ∧ Q q n := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  have hs := hδ.smallCard
  have hlim : IsLim δ := hδ.1.1
  obtain ⟨θ, -, hθ⟩ := exists_fn (R := fun x y => y ∈ δ ∧ succ x ⊆ y ∧ ∀ p, p ∈ colP x → ∀ n, n ∈ (omega : V) → (∃ q, q ∈ colP δ ∧ p ⊆ q ∧ Q q n) → ∃ q, q ∈ colP y ∧ p ⊆ q ∧ Q q n) δ
    (fun x hx => by
      obtain ⟨g, -, hg⟩ := exists_fn (R := fun z y => y ∈ δ ∧ ((∃ q, q ∈ colP δ ∧ pfst z ⊆ q ∧ Q q (psnd z)) → ∃ q, q ∈ colP y ∧ pfst z ⊆ q ∧ Q q (psnd z))) (prod (colP x) omega)
        (fun z _ => by
          by_cases h : ∃ q, q ∈ colP δ ∧ pfst z ⊆ q ∧ Q q (psnd z)
          · obtain ⟨q, hq, h1⟩ := h
            obtain ⟨α, hα, h2⟩ := exists_mem_colP hlim hq
            exact ⟨α, hα, fun _ => ⟨q, h2, h1⟩⟩
          · exact ⟨x, hx, fun h' => (h h').elim⟩) (by prove_def)
      obtain ⟨β, hβ, h1⟩ := SmallCard.bounded hs (SmallCard.prod hs (hδ.sizeLt_colP hx) (SmallCard.of_countable hs (.refl _))) (F := app g) (by prove_def) fun z hz => (hg z hz).1
      refine ⟨succ x ∪ β, hlim.1.union_mem (hlim.2.2 _ hx) hβ, fun z hz => mem_union.2 (.inl hz), fun p hp n hn h => ?_⟩
      have hz : opair p n ∈ prod (colP x) omega := opair_mem_prod.2 ⟨hp, hn⟩
      obtain ⟨q, h2, h3⟩ := (hg _ hz).2 (by simpa using h)
      simp only [pfst_opair, psnd_opair] at h3
      exact ⟨q, colP_mono (fun w hw => mem_union.2 (.inr ((hlim.1.mem hβ).trans hw (h1 _ hz)))) _ h2, h3⟩) (by prove_def)
  obtain ⟨C, hCm, hCl, hCθ⟩ := hδ.exists_closed_lim (θ := app θ) (by prove_def) fun x hx => (hθ x hx).1
  have hCδ := hlim.1.1 C hCm
  refine ⟨C, hCm, fun p hp n hn h => ?_⟩
  obtain ⟨x, hx, hpx⟩ := exists_mem_colP hCl hp
  obtain ⟨q, hq, h1⟩ := (hθ x (hCδ x hx)).2.2 p hpx n hn h
  exact ⟨q, colP_mono (hCl.1.1 _ (hCθ x hx)) _ hq, h1⟩

end ZFC

namespace EndEmb

variable {V : Type u} [L.Structure V] [IsZFC V] {U : Type v} [L.Structure U] [IsZFC U] (e : EndEmb V U) {α β δ q x : V}

variable {e}

/-- **Extension of generic filters.** -/
theorem Caught.exists_extend [Countable V] (hc : e.Caught δ) (hδ : IsInacc δ) (hω₁ : IsOmega1 (e δ)) (hα : α ∈ δ) (h : Generic (levyCol α)) {hs : U}
    (hhs : ∀ x, x ∈ hs ↔ ∃ q, q ∈ h ∧ x = e q) (hq : q ∈ colP δ) (hqα : q ∩ colS α ∈ h) (hβ : β ∈ δ) {y : U} (hy : IsFn y omega)
    (hy' : ∀ n, n ∈ (omega : U) → ∃ v, app y n = e v) :
    ∃ α', α' ∈ δ ∧ β ∈ α' ∧ α ⊆ α' ∧ ∃ (h' : Generic (levyCol α')) (hs' : U), (∀ x, x ∈ hs' ↔ ∃ q, q ∈ h' ∧ x = e q) ∧ hs ⊆ hs' ∧ q ∈ h' ∧
      ∃ a, y = ev hs' (e a) := by
  have hlim : IsLim δ := hδ.1.1
  have hhs1 : ∀ q, e q ∈ hs ↔ q ∈ h := fun q => (hhs _).trans ⟨fun ⟨q', h1, h2⟩ => e.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
  -- one sequence that codes `h` and `y`
  obtain ⟨a₀, ha₀⟩ := h.exists_mem
  have hsc : hs ≼ᶜ omega := (leC_of_subset fun x hx => by
    obtain ⟨q, hq, rfl⟩ := (hhs x).1 hx
    exact e.mem_iff.2 (h.mem_P hq)).trans (countable_of_sizeLt hω₁ (hδ.sizeLt_colP hα))
  obtain ⟨c, -, hc1, hc2⟩ := exists_enum_omega (e a₀) hsc
  have hc3 : ∀ n, n ∈ (omega : U) → app c n ∈ hs := fun n hn => (hc1 n hn).elim (fun h1 => h1) fun h1 => by rw [h1]; exact (hhs1 _).2 ha₀
  let F : U := lam omega fun n => opair (app c n) (app y n)
  have hF : ∀ n, n ∈ (omega : U) → app F n = opair (app c n) (app y n) := fun n hn => app_lam hn
  obtain ⟨ℚ, hℚ, k, g, hg, a, ha⟩ := hc F (isFn_lam _) fun n hn => by
    obtain ⟨q, -, h1⟩ := (hhs _).1 (hc3 n hn)
    obtain ⟨v, hv⟩ := hy' n hn
    exact ⟨opair q v, by rw [hF n hn, h1, hv, e.map_opair]⟩
  have hg1 : ∀ q, e q ∈ g ↔ q ∈ k := fun q => (hg _).trans ⟨fun ⟨q', h1, h2⟩ => e.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
  let E₁ : EndEmb k.Ext U := Generic.evEmb e hg1
  have hE₁ : ∀ x, E₁ (k.chkEmb x) = e x := fun x => Generic.evEmb_chk e hg1 x
  have ha' : E₁ (k.val a) = F := by rw [ha]; exact Generic.evEmb_val e hg1 a
  have hF₁ : IsFn (k.val a) omega := E₁.isFn_iff.1 (by rw [ha', E₁.map_omega]; exact isFn_lam _)
  have hω : ∀ {n}, n ∈ (omega : k.Ext) → E₁ n ∈ (omega : U) := fun {n} hn => by rw [← E₁.map_omega]; exact E₁.mem_iff.2 hn
  have hF₂ : ∀ n, n ∈ (omega : k.Ext) → E₁ (pfst (app (k.val a) n)) = app c (E₁ n) ∧ E₁ (psnd (app (k.val a) n)) = app y (E₁ n) := fun n hn => by
    obtain ⟨u, w, h1, h2, h3⟩ := E₁.opair_eq (x := app (k.val a) n) (by rw [E₁.map_app, ha', hF _ (hω hn)])
    rw [h1, pfst_opair, psnd_opair]; exact ⟨h2.symm, h3.symm⟩
  let s : k.Ext := repl omega fun n => pfst (app (k.val a) n)
  have hsm : ∀ x, x ∈ s ↔ ∃ n, n ∈ (omega : k.Ext) ∧ x = pfst (app (k.val a) n) := fun x => mem_repl
  have hs1 : ∀ x, x ∈ s ↔ ∃ q, q ∈ h ∧ x = k.chkEmb q := fun x => by
    rw [hsm]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨q, hq, h1⟩ := (hhs _).1 (hc3 _ (hω hn))
      exact ⟨q, hq, E₁.eq_iff.1 (by rw [(hF₂ n hn).1, h1, hE₁])⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨n', hn', h1⟩ := hc2 (e q) ((hhs1 q).2 hq)
      obtain ⟨n, hn, rfl⟩ := E₁.exists_omega hn'
      exact ⟨n, hn, E₁.eq_iff.1 (by rw [(hF₂ n hn).1, h1, hE₁])⟩
  let y₁ : k.Ext := lam omega fun n => psnd (app (k.val a) n)
  have hy₁ : E₁ y₁ = y := (E₁.isFn_iff.2 (isFn_lam _)).ext (by rw [E₁.map_omega]; exact hy) fun n' hn' => by
    rw [E₁.map_omega] at hn'
    obtain ⟨n, hn, rfl⟩ := E₁.exists_omega hn'
    rw [← E₁.map_app, show app y₁ n = _ from app_lam hn, (hF₂ n hn).2]
  -- the quotient
  obtain ⟨𝕋, h𝕋, G, hG⟩ := k.exists_quotient h hs1
  let E : EndEmb h.Ext U := Generic.evEmb e hhs1
  have hEi : ∀ x, E (h.chkEmb x) = e x := fun x => Generic.evEmb_chk e hhs1 x
  -- an enumeration of the conditions of `ℚ`
  obtain ⟨γ₀, hγ₀, i, hi, hi'⟩ := hδ.sizeLt_of_mem hℚ
  obtain ⟨f, -, hf⟩ := exists_fn (R := fun v x => (∃ x, x ∈ ℚ.P ∧ app i x = v) → x ∈ ℚ.P ∧ app i x = v) γ₀ fun v _ => by
    by_cases h1 : ∃ x, x ∈ ℚ.P ∧ app i x = v
    · obtain ⟨x, hx⟩ := h1; exact ⟨x, fun _ => hx⟩
    · exact ⟨∅, fun h2 => (h1 h2).elim⟩
  have hf' : ∀ x, x ∈ ℚ.P → ∃ v, v ∈ γ₀ ∧ x = app f v := fun x hx => by
    obtain ⟨h1, h2⟩ := hf _ (hi.app_mem hx) ⟨x, hx, rfl⟩
    exact ⟨_, hi.app_mem hx, (hi' _ _ h1 hx h2).symm⟩
  -- the new coordinate
  obtain ⟨ξ, hξ, hqξ⟩ := exists_mem_colP hlim hq
  let γ := (α ∪ β) ∪ (γ₀ ∪ ξ)
  have hγ : γ ∈ δ := hlim.1.union_mem (hlim.1.union_mem hα hβ) (hlim.1.union_mem hγ₀ hξ)
  have hγs := hlim.2.2 _ hγ
  have hαγ : α ⊆ γ := fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))
  have hξγ : ξ ⊆ γ := fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))
  obtain ⟨h', hs', h1, h2, h3, h4⟩ := h.exists_absorb (hlim.1.mem hα) hαγ (hlim.1.mem hγs) (mem_succ.2 (.inr rfl)) G (f := f) (fun t ht => by
      obtain ⟨x, hx, rfl⟩ := h.chkEmb.mem_map.1 (h𝕋 t ht)
      obtain ⟨v, hv, rfl⟩ := hf' x hx
      exact ⟨v, mem_union.2 (.inr (mem_union.2 (.inl hv))), rfl⟩) e hhs E (fun a => Generic.evEmb_val e hhs1 a) (ks := g) (fun x => by
        rw [hg]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact ⟨_, (hG _).2 ⟨p, hp, rfl⟩, (hEi p).symm⟩
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨p, hp, rfl⟩ := (hG t).1 ht
          exact ⟨p, hp, hEi p⟩) (countable_of_sizeLt hω₁ (hδ.power (hδ.sizeLt_colP hγs)))
      ((leC_of_subset (by rw [← hEi]; exact E.subset_iff.2 h𝕋)).trans (countable_of_sizeLt hω₁ (hδ.sizeLt_of_mem hℚ)))
      (colP_mono (fun z hz => mem_succ.2 (.inl (hξγ z hz))) _ hqξ) hqα fun n v h1 => mem_irrefl γ (hξγ _ (opair_mem_prod.1 (opair_mem_prod.1 (colP_subset hqξ h1)).1).1)
  refine ⟨_, hγs, ((hlim.1.mem hβ).mem_succ_iff (hlim.1.mem hγ)).2 fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz))), fun z hz => mem_succ.2 (.inl (hαγ z hz)), h', hs', h1, h2, h3, ?_⟩
  obtain ⟨b, hb⟩ := k.val_surjective y₁
  obtain ⟨a', h5⟩ := h4 (h.chkEmb b)
  refine ⟨a', ?_⟩
  rw [← h5, hEi, ← hy₁, ← hb]
  exact Generic.evEmb_val e hg1 b

end EndEmb

end SetModel
