module

public import UltimateL.Basic.SetTheory.Skolem
public import UltimateL.Basic.SetTheory.EndEmbedding

/-!
# Elementary submodels that capture a stationary set

If `a` is stationary and its elements are small, then there is a small elementary submodel `N`, containing any given
countable set of parameters, with `N ∩ ⋃ a ∈ a` (`IsStat.exists_isElem`).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-! ### Finite sets -/

theorem fins_sdiff {X s : V} (z : V) (h : s ∈ fins X) : s \ upair z z ∈ fins X := by
  refine fins_induction (P := fun s => s \ upair z z ∈ fins X) ?_ (fun s x _ hx ih => ?_) h
  · rw [show (∅ : V) \ upair z z = ∅ from ext fun w => by simp]; exact empty_mem_fins X
  · by_cases hxz : x = z
    · rwa [show (s ∪ upair x x) \ upair z z = s \ upair z z from ext fun w => by simp [hxz]; tauto]
    · rw [show (s ∪ upair x x) \ upair z z = s \ upair z z ∪ upair x x from ext fun w => by
        simp only [mem_sdiff, mem_union, mem_upair, or_self]
        constructor
        · tauto
        · rintro (h | rfl)
          · tauto
          · exact ⟨.inr rfl, hxz⟩]
      exact insert_mem_fins ih hx

theorem fins_bigU {X Y s : V} {K : V → V} (hK : DT fun c : Fin 1 → V => K (c 0)) (hs : s ∈ fins X)
    (h : ∀ z, z ∈ s → K z ∈ fins Y) : bigU s K ∈ fins Y := by
  have hK' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => K (f c) := fun hf =>
    hK.subst (t := fun _ => _) fun _ => hf
  suffices h' : (∀ z, z ∈ s → K z ∈ fins Y) → bigU s K ∈ fins Y from h' h
  refine fins_induction (P := fun s => (∀ z, z ∈ s → K z ∈ fins Y) → bigU s K ∈ fins Y) (fun _ => ?_)
    (fun s x _ _ ih h => ?_) hs
  · rw [show bigU ∅ K = ∅ from eq_empty_iff.2 fun z hz => by
      obtain ⟨y, hy, -⟩ := (mem_bigU).1 hz; exact notMem_empty y hy]
    exact empty_mem_fins Y
  · rw [show bigU (s ∪ upair x x) K = bigU s K ∪ K x from ext fun z => by
      rw [mem_union, mem_bigU, mem_bigU]
      constructor
      · rintro ⟨y, hy, hz⟩
        rcases mem_union.1 hy with hy | hy
        · exact .inl ⟨y, hy, hz⟩
        · rw [mem_upair, or_self] at hy; exact .inr (hy ▸ hz)
      · rintro (⟨y, hy, hz⟩ | hz)
        · exact ⟨y, by simp [hy], hz⟩
        · exact ⟨x, by simp, hz⟩]
    exact union_mem_fins (ih fun z hz => h z (by simp [hz])) (h x (by simp))

theorem fins_leC_omega {X s : V} (h : s ∈ fins X) : s ≼ᶜ omega := by
  obtain ⟨k, hk, f, hf, rfl⟩ := exists_fin_enum h
  refine LeC.trans (leC_of_surj_ord (isOrd_of_mem_omega hk) (F := app f) fun b hb => ?_) (leC_of_subset (isOrd_omega.1 k hk))
  obtain ⟨a, ha⟩ := mem_ran.1 hb
  have h1 := (opair_mem_prod.1 (hf.1 _ ha)).1
  exact ⟨a, h1, ((hf.opair_mem_iff h1).1 ha).symm⟩

/-- An enumeration of a countable set, with a default value. -/
theorem exists_enum_omega {x : V} (z₀ : V) (h : x ≼ᶜ omega) : ∃ f, IsFn f omega ∧
    (∀ k, k ∈ (omega : V) → app f k ∈ x ∨ app f k = z₀) ∧ ∀ y, y ∈ x → ∃ k, k ∈ (omega : V) ∧ app f k = y := by
  obtain ⟨j, hj, hj'⟩ := h
  obtain ⟨f, hf, hf'⟩ := exists_fn_of_unique (R := fun k y => (y ∈ x ∧ app j y = k) ∨
    (¬ ∃ y, y ∈ x ∧ app j y = k) ∧ y = z₀) (omega : V) (fun k _ => by
      by_cases h : ∃ y, y ∈ x ∧ app j y = k
      · obtain ⟨y, hy⟩ := h; exact ⟨y, .inl hy⟩
      · exact ⟨z₀, .inr ⟨h, rfl⟩⟩) (by
      rintro k - y y' (⟨h1, h2⟩ | ⟨h1, rfl⟩) (⟨h3, h4⟩ | ⟨h3, rfl⟩)
      · exact hj' y y' h1 h3 (h2.trans h4.symm)
      · exact (h3 ⟨y, h1, h2⟩).elim
      · exact (h1 ⟨y', h3, h4⟩).elim
      · rfl)
  refine ⟨f, hf, fun k hk => (hf' k hk).imp (fun h => h.1) fun h => h.2, fun y hy => ⟨_, hj.app_mem hy, ?_⟩⟩
  rcases hf' _ (hj.app_mem hy) with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact hj' _ _ h1 hy h2
  · exact (h1 ⟨y, hy, rfl⟩).elim

/-! ### The submodel -/

variable {B g c : V}

theorem Hull_mono (hB : IsAlg B g c) {S T : V} (h : S ⊆ T) (hT : T ⊆ B) (h0 : ∃ x, x ∈ T) :
    Hull B g c S ⊆ Hull B g c T :=
  Hull_subset (Subset.trans h subset_Hull) (isElem_Hull hB hT h0)

/-- An element of a hull is in the hull of a finite set, together with the parameters. -/
theorem Hull_finitary (hB : IsAlg B g c) {x S : V} (hx : x ⊆ B) (hS : S ⊆ B) (h0 : ∃ y, y ∈ S) :
    Hull B g c (x ∪ S) ⊆ bigU (fins x) fun t => Hull B g c (t ∪ S) := by
  have hsub : ∀ t, t ∈ fins x → t ∪ S ⊆ B := fun t ht z hz =>
    (mem_union.1 hz).elim (fun h => hx z (fins_subset ht z h)) (hS z)
  have hne : ∀ t : V, ∃ y, y ∈ t ∪ S := fun t => let ⟨y, hy⟩ := h0; ⟨y, mem_union.2 (.inr hy)⟩
  have hel : ∀ t, t ∈ fins x → IsElem B g c (Hull B g c (t ∪ S)) := fun t ht =>
    isElem_Hull hB (hsub t ht) (hne t)
  refine Hull_subset (fun z hz => (mem_bigU).2 ?_) ⟨fun z hz => ?_, ?_, fun y z hy hz => ?_, fun f hf z hz => ?_⟩
  · rcases mem_union.1 hz with hz | hz
    · exact ⟨upair z z, singleton_mem_fins hz, subset_Hull z (by simp)⟩
    · exact ⟨∅, empty_mem_fins x, subset_Hull z (by simp [hz])⟩
  · obtain ⟨t, ht, hz⟩ := (mem_bigU).1 hz
    exact (hel t ht).1 z hz
  · obtain ⟨y, hy⟩ := h0
    exact ⟨y, (mem_bigU).2 ⟨∅, empty_mem_fins x, subset_Hull y (by simp [hy])⟩⟩
  · obtain ⟨t, ht, hy⟩ := (mem_bigU).1 hy
    obtain ⟨t', ht', hz⟩ := (mem_bigU).1 hz
    have h1 := union_mem_fins ht ht'
    refine (mem_bigU).2 ⟨t ∪ t', h1, (hel _ h1).2.2.1 y z (Hull_mono hB ?_ (hsub _ h1) (hne _) y hy)
      (Hull_mono hB ?_ (hsub _ h1) (hne _) z hz)⟩
    · intro w hw; simp only [mem_union] at hw ⊢; tauto
    · intro w hw; simp only [mem_union] at hw ⊢; tauto
  · obtain ⟨t, ht, hz⟩ := (mem_bigU).1 hz
    exact (mem_bigU).2 ⟨t, ht, (hel t ht).2.2.2 f hf z hz⟩

end ZF

/-! ### Models of ZFC -/

section ZFC

variable [IsZFC V]

theorem fins_sizeLt {κ X : V} (hκ : SmallCard κ) (hX : SizeLt X κ) : SizeLt (fins X) κ := by
  have hF : DT fun c : Fin 2 → V => upair (c 0 ∪ upair (c 1) (c 1)) (c 0 ∪ upair (c 1) (c 1)) := by prove_def
  refine SmallCard.subset (y := clo (fun x y => upair (x ∪ upair y y) (x ∪ upair y y)) (upair ∅ ∅ ∪ X)) (fun s hs => ?_)
    (sizeLt_clo hF hκ (hκ.union (hκ.singleton _) hX) fun _ _ _ _ => hκ.singleton _)
  exact (mem_fins.1 hs).2 _ (subset_clo hF _ (by simp)) fun t ht x hx => clo_closed hF ht (subset_clo hF x (mem_union.2 (.inr hx))) _ (by simp)

/-- A set is finite or contains a copy of `ω`. -/
theorem mem_fins_or_omega_leC (Z : V) : Z ∈ fins Z ∨ omega ≼ᶜ Z := by
  obtain ⟨α, f, hα, hf, hran, hinj⟩ := exists_ordinal_enum Z
  have hfZ : ∀ ξ, ξ ∈ α → app f ξ ∈ Z := fun ξ hξ => hran ▸ mem_ran.2 ⟨ξ, hf.opair_app_mem hξ⟩
  rcases hα.mem_or_subset isOrd_omega with h | h
  · refine .inl ?_
    have := ran_mem_fins (X := Z) h (hf.isFunc hfZ)
    rwa [hran] at this
  · exact .inr (leC_of (F := app f) (fun ξ hξ => hfZ ξ (h ξ hξ)) fun ξ η hξ hη he =>
      hinj ξ η (h ξ hξ) (h η hη) he)

/-- A small elementary submodel, with given parameters, that captures a stationary set of small sets. -/
theorem IsStat.exists_isElem {B g c : V} (hB : IsAlg B g c) {κ a S : V} (hκ : SmallCard κ) (ha : IsStat a)
    (haκ : ∀ x, x ∈ a → SizeLt x κ) (haB : sUnion a ⊆ B) (hS : S ⊆ B) (h0 : ∃ y, y ∈ S) (hSω : S ≼ᶜ omega) :
    ∃ N, IsElem B g c N ∧ S ⊆ N ∧ SizeLt N κ ∧ N ∩ sUnion a ∈ a := by
  -- it is enough to find `x ∈ a` closed under the traces of the hulls of finite sets
  suffices h : ∃ x, x ∈ a ∧ ∀ t, t ∈ fins x → Hull B g c (t ∪ S) ∩ sUnion a ⊆ x by
    obtain ⟨x, hx, h1⟩ := h
    have hxa := subset_sUnion hx
    have hxB : x ⊆ B := Subset.trans hxa haB
    have hxS : x ∪ S ⊆ B := fun z hz => (mem_union.1 hz).elim (hxB z) (hS z)
    have hN : Hull B g c (x ∪ S) ∩ sUnion a = x := ext fun z => by
      rw [mem_inter]
      constructor
      · rintro ⟨h2, h3⟩
        obtain ⟨t, ht, h4⟩ := (mem_bigU).1 (Hull_finitary hB hxB hS h0 z h2)
        exact h1 t ht z (mem_inter.2 ⟨h4, h3⟩)
      · exact fun hz => ⟨subset_Hull z (by simp [hz]), hxa z hz⟩
    refine ⟨Hull B g c (x ∪ S), isElem_Hull hB hxS ?_, fun z hz => subset_Hull z (by simp [hz]),
      sizeLt_Hull hκ (hκ.union (haκ x hx) (hκ.of_countable hSω)), hN.symm ▸ hx⟩
    obtain ⟨y, hy⟩ := h0
    exact ⟨y, by simp [hy]⟩
  generalize hZ : sUnion a = Z at haB
  rcases mem_fins_or_omega_leC Z with hfin | ⟨i, hi, hinj⟩
  · -- the union is finite
    obtain ⟨x, hx, h1⟩ := ha (lam (fins Z) fun _ => Z) (by
      rw [hZ]; exact (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact hfin)
    refine ⟨x, hx, fun t _ z hz => h1 ∅ (empty_mem_fins x) z ?_⟩
    rw [app_lam (empty_mem_fins _)]; exact (mem_inter.1 hz).2
  · obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
    have hE : ∀ t, t ∈ fins Z → Hull B g c (t ∪ S) ∩ Z ≼ᶜ omega := fun t ht =>
      hω₁.sizeLt_iff.1 (.mono (leC_of_subset fun z hz => (mem_inter.1 hz).1) (sizeLt_Hull hω₁.smallCard
        (hω₁.smallCard.union (hω₁.sizeLt_iff.2 (fins_leC_omega ht)) (hω₁.sizeLt_iff.2 hSω))))
    -- enumerations of the traces
    obtain ⟨E, hE1, hE2⟩ := exists_fn (R := fun t f => (∀ k, k ∈ (omega : V) →
      app f k ∈ Hull B g c (t ∪ S) ∩ Z ∨ app f k = app i ∅) ∧ ∀ y, y ∈ Hull B g c (t ∪ S) ∩ Z →
        ∃ k, k ∈ (omega : V) ∧ app f k = y) (fins Z) fun t ht =>
          let ⟨f, _, h1, h2⟩ := exists_enum_omega (app i ∅) (hE t ht); ⟨f, h1, h2⟩
    have hEZ : ∀ t k, t ∈ fins Z → k ∈ (omega : V) → app (app E t) k ∈ Z := fun t k ht hk => by
      rcases (hE2 t ht).1 k hk with h | h
      · exact (mem_inter.1 h).2
      · rw [h]; exact hi.app_mem empty_mem_omega
    let K : V → V → V := fun s z => sep Z fun w => ∃ k, k ∈ (omega : V) ∧ z = app i k ∧
      (w = app i (succ k) ∨ w = app (app E s) k ∨ w = app (app E (s \ upair z z)) k)
    have hK : ∀ s z w, w ∈ K s z ↔ w ∈ Z ∧ ∃ k, k ∈ (omega : V) ∧ z = app i k ∧
      (w = app i (succ k) ∨ w = app (app E s) k ∨ w = app (app E (s \ upair z z)) k) := fun s z w => mem_sep
    have hKf : ∀ s z, s ∈ fins Z → K s z ∈ fins Z := fun s z hs => by
      by_cases hz : ∃ k, k ∈ (omega : V) ∧ z = app i k
      · obtain ⟨k, hk, rfl⟩ := hz
        have h1 := hi.app_mem (succ_mem_omega hk)
        have h2 := hEZ s k hs hk
        have h3 := hEZ _ k (fins_sdiff (app i k) hs) hk
        rw [show K s (app i k) = upair (app i (succ k)) (app i (succ k)) ∪ (upair (app (app E s) k) (app (app E s) k) ∪
          upair (app (app E (s \ upair (app i k) (app i k))) k) (app (app E (s \ upair (app i k) (app i k))) k)) from
            ext fun w => by
              rw [hK]
              simp only [mem_union, mem_upair, or_self]
              constructor
              · rintro ⟨-, k', hk', h4, h5⟩
                obtain rfl := hinj _ _ hk hk' h4
                exact h5
              · intro h5
                refine ⟨?_, k, hk, rfl, h5⟩
                rcases h5 with rfl | rfl | rfl <;> assumption]
        exact union_mem_fins (singleton_mem_fins h1) (union_mem_fins (singleton_mem_fins h2) (singleton_mem_fins h3))
      · rw [show K s z = ∅ from eq_empty_iff.2 fun w hw => by
          obtain ⟨-, k, hk, h, -⟩ := (hK s z w).1 hw; exact hz ⟨k, hk, h⟩]
        exact empty_mem_fins Z
    have hKd : ∀ {n : ℕ} {f k : (Fin n → V) → V}, DT f → DT k → DT fun c => K (f c) (k c) :=
      fun hf hk => by prove_def
    let F : V → V := fun s => upair (app i ∅) (app i ∅) ∪ bigU s (K s)
    obtain ⟨x, hx, h1⟩ := ha (lam (fins Z) F) (by
      rw [hZ]
      refine (isFn_lam _).isFunc fun s hs => ?_
      rw [app_lam hs]
      exact union_mem_fins (singleton_mem_fins (hi.app_mem empty_mem_omega))
        (fins_bigU (by prove_def) hs fun z _ => hKf s z hs))
    have hxZ : x ⊆ Z := hZ ▸ subset_sUnion hx
    have h2 : ∀ s, s ∈ fins x → F s ⊆ x := fun s hs => by
      have := h1 s hs
      rwa [app_lam (fins_mono hxZ s hs)] at this
    -- `x` contains the range of `i`
    have h3 : ∀ k, k ∈ (omega : V) → app i k ∈ x := fun k hk =>
      omega_induction (P := fun k => app i k ∈ x) (by prove_def)
        (h2 ∅ (empty_mem_fins x) _ (by simp [F])) (fun k hk ih => h2 _ (singleton_mem_fins ih) _ (by
          refine mem_union.2 (.inr ((mem_bigU).2 ⟨app i k, by simp, (hK _ _ _).2 ⟨hi.app_mem (succ_mem_omega hk),
            k, hk, rfl, .inl rfl⟩⟩)))) hk
    refine ⟨x, hx, fun t ht z hz => ?_⟩
    have htZ := fins_mono hxZ t ht
    obtain ⟨k, hk, rfl⟩ := (hE2 t htZ).2 z hz
    by_cases hkt : app i k ∈ t
    · exact h2 t ht _ (mem_union.2 (.inr ((mem_bigU).2 ⟨app i k, hkt, (hK _ _ _).2 ⟨hEZ t k htZ hk, k, hk, rfl,
        .inr (.inl rfl)⟩⟩)))
    · refine h2 (t ∪ upair (app i k) (app i k)) (insert_mem_fins ht (h3 k hk)) _ (mem_union.2 (.inr ((mem_bigU).2
        ⟨app i k, by simp, (hK _ _ _).2 ⟨hEZ t k htZ hk, k, hk, rfl, .inr (.inr ?_)⟩⟩)))
      rw [show (t ∪ upair (app i k) (app i k)) \ upair (app i k) (app i k) = t from ext fun w => by
        simp only [mem_sdiff, mem_union, mem_upair, or_self]
        constructor
        · tauto
        · exact fun hw => ⟨.inl hw, fun h => hkt (h ▸ hw)⟩]

end ZFC

end SetModel
