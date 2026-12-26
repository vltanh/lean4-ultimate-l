module

public import UltimateL.Basic.Suslin.CodeClasses

/-!
# Branches through a generic function onto a countable set

Let `C` be a countable set, `κ` an ordinal, and `N` a set of pairs `(t, s)` of a finite sequence `t` in `C` and a finite sequence `s` in `κ`. The pair says that `s` is a possible initial part of a
branch if the function `k : ω → C` extends `t`. Suppose that for each function `k` of `ω` onto `C` there is a branch `b : ω → κ` all of whose initial parts are possible.

* `IsDenseTree C κ G`: below each `(t, s) ∈ G` and each extension `t'` of `t` there is `(t'', s ⌢ v) ∈ G` with `t'' ⊇ t'`.
* `kerT C κ N`: the largest subset of `N` with this property.
* `AD.empty_mem_kerT`: **under AD the pair `(∅, ∅)` belongs to `kerT C κ N`.** A function that is generic over a model that contains only the set `kerT C κ N` therefore has a branch in the extension.

The proof removes from `N` in stages the pairs `(t, s)` such that densely many extensions of `t` have no successor of `s` that is still there. The dense sets that occur form a well-orderable family of
subsets of a countable set, so under AD the family is countable, and there is a function onto `C` that meets all of them. A branch for this function would give a descending sequence of stages.

## References

* A. S. Kechris, *Classical descriptive set theory*, Section 8 (the Baire category argument).
* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 9.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- Each node of `G` has successors for densely many extensions of its first coordinate. -/
def IsDenseTree (C κ G : V) : Prop :=
  ∀ t s, opair t s ∈ G → ∀ t', t' ∈ FinSeq C → t ⊆ t' → ∃ t'', t'' ∈ FinSeq C ∧ t' ⊆ t'' ∧ ∃ v, v ∈ κ ∧ opair t'' (snoc s v) ∈ G

/-- The largest subset of `N` in which each node has successors for densely many extensions of its first coordinate. -/
noncomputable def kerT (C κ N : V) : V := sUnion (sep (power N) fun G => IsDenseTree C κ G)

@[defn] protected theorem DP.isDenseTree {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => IsDenseTree (f c) (g c) (h c) := by
  unfold IsDenseTree; prove_def

@[defn] protected theorem DT.kerT {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => kerT (f c) (g c) (h c) := by
  unfold SetModel.kerT; prove_def

/-- The finite sequences for which each possible successor of `s` belongs to `X`. -/
noncomputable def nxS (C κ N X s : V) : V :=
  sep (FinSeq C) fun t => ∀ t', t' ∈ FinSeq C → t ⊆ t' → ∀ v, v ∈ κ → opair t' (snoc s v) ∈ N → opair t' (snoc s v) ∈ X

@[defn] protected theorem DT.nxS {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => nxS (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.nxS; prove_def

/-- The pairs `(t, s)` such that `nxS C κ N X s` is dense below `t`. -/
noncomputable def nxT (C κ N X : V) : V :=
  sep (prod (FinSeq C) (FinSeq κ)) fun p => ∀ t, t ∈ FinSeq C → pfst p ⊆ t → ∃ t', t' ∈ nxS C κ N X (psnd p) ∧ t ⊆ t'

@[defn] protected theorem DT.nxT {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => nxT (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold SetModel.nxT; prove_def

/-- The pairs that are removed at the stage `α`. -/
noncomputable def rmT (C κ N α : V) : V := recV (fun β g => nxT C κ N (bigU β fun y => app g y)) α

@[defn] protected theorem DT.rmT {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => rmT (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold SetModel.rmT
  exact DT.recV (H := fun c β g => nxT (f₁ c) (f₂ c) (f₃ c) (bigU β fun y => app g y)) (by prove_def) h₄

end Defs

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {C κ N X s t t' k α β : V}

theorem mem_nxS : t ∈ nxS C κ N X s ↔ t ∈ FinSeq C ∧ ∀ t', t' ∈ FinSeq C → t ⊆ t' → ∀ v, v ∈ κ → opair t' (snoc s v) ∈ N → opair t' (snoc s v) ∈ X := mem_sep

theorem opair_mem_nxT : opair t s ∈ nxT C κ N X ↔ (t ∈ FinSeq C ∧ s ∈ FinSeq κ) ∧ ∀ t', t' ∈ FinSeq C → t ⊆ t' → ∃ t'', t'' ∈ nxS C κ N X s ∧ t' ⊆ t'' := by
  rw [nxT, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

/-- The union of the stages before `α`. -/
theorem rmT_eq (α : V) : rmT C κ N α = nxT C κ N (bigU α fun β => rmT C κ N β) := by
  unfold rmT
  rw [recV_eq]
  congr 1
  refine SetModel.ext fun p => ?_
  rw [mem_bigU, mem_bigU]
  exact exists_congr fun β => and_congr_right fun hβ => by rw [app_lam hβ]

theorem mem_kerT {p : V} : p ∈ kerT C κ N ↔ ∃ G, G ⊆ N ∧ IsDenseTree C κ G ∧ p ∈ G := by
  rw [kerT, mem_sUnion]
  exact exists_congr fun G => by rw [mem_sep, mem_power, and_assoc]

theorem kerT_subset : kerT C κ N ⊆ N := fun _ hp => by
  obtain ⟨G, h1, -, h2⟩ := mem_kerT.1 hp
  exact h1 _ h2

theorem isDenseTree_kerT : IsDenseTree C κ (kerT C κ N) := fun t s hp t' ht' h => by
  obtain ⟨G, h1, h2, h3⟩ := mem_kerT.1 hp
  obtain ⟨t'', h4, h5, v, h6, h7⟩ := h2 t s h3 t' ht' h
  exact ⟨t'', h4, h5, v, h6, mem_kerT.2 ⟨G, h1, h2, h7⟩⟩

/-- Of two finite parts of a function on `ω` one is contained in the other. -/
theorem subset_or_subset_of_IsFunc (hk : IsFunc k omega C) (ht : t ∈ FinSeq C) (ht' : t' ∈ FinSeq C) (h : t ⊆ k) (h' : t' ⊆ k) : t ⊆ t' ∨ t' ⊆ t := by
  obtain ⟨h1, h2⟩ := mem_FinSeq_dom ht
  obtain ⟨h3, h4⟩ := mem_FinSeq_dom ht'
  have key : ∀ {a b : V}, dom a ∈ (omega : V) → IsFunc a (dom a) C → IsFunc b (dom b) C → a ⊆ k → b ⊆ k → dom a ⊆ dom b → a ⊆ b := fun {a b} hd ha hb hak hbk hab p hp => by
    obtain ⟨i, c, hi, hc, rfl⟩ := mem_prod.1 (ha.1 p hp)
    have h5 := (hk.opair_mem_iff (mem_omega_subset hd i hi)).1 (hak _ hp)
    have h6 := hb.opair_app_mem (hab i hi)
    have h7 := (hk.opair_mem_iff (mem_omega_subset hd i hi)).1 (hbk _ h6)
    rwa [h5, ← h7]
  rcases (isOrd_of_mem_omega h1).mem_or_subset (isOrd_of_mem_omega h3) with h5 | h5
  · exact .inl (key h1 h2 h4 h h' ((isOrd_of_mem_omega h3).1 _ h5))
  · exact .inr (key h3 h4 h2 h' h h5)

/-- A finite sequence extends to a function of `ω` onto the countable set `C` that decides the sets of a countable family. -/
theorem exists_onto_deciding (hC : C ≼ᶜ omega) (hC0 : ∃ c, c ∈ C) {D : V} (hD : D ≼ᶜ omega) (ht : t ∈ FinSeq C) :
    ∃ k, IsFunc k omega C ∧ t ⊆ k ∧ (∀ c, c ∈ C → ∃ i, i ∈ (omega : V) ∧ app k i = c) ∧
      ∀ E, E ∈ D → ∃ t', t' ∈ FinSeq C ∧ t' ⊆ k ∧ (t' ∈ E ∨ ∀ t'', t'' ∈ FinSeq C → t' ⊆ t'' → t'' ∉ E) := by
  obtain ⟨c₀, hc₀⟩ := hC0
  obtain ⟨c, -, hc, hc'⟩ := exists_enum_omega c₀ hC
  have hc : ∀ i, i ∈ (omega : V) → app c i ∈ C := fun i hi => (hc i hi).elim id fun h => h ▸ hc₀
  obtain ⟨E, -, -, hE⟩ := exists_enum_omega (∅ : V) hD
  obtain ⟨f, hf, hf0, h⟩ := exists_dc_of_leC_ord isOrd_omega (FinSeq_leC hC) (R := fun n t t' => t ⊆ t' ∧ opair (dom t) (app c n) ∈ t' ∧
      (t' ∈ app E n ∨ ∀ t'', t'' ∈ FinSeq C → t' ⊆ t'' → t'' ∉ app E n)) (by prove_def) ht fun n hn t ht => by
    have h1 := snoc_mem_FinSeq ht (hc n hn)
    have h2 : t ⊆ snoc t (app c n) := fun p hp => mem_union.2 (.inl hp)
    have h3 : opair (dom t) (app c n) ∈ snoc t (app c n) := (opair_mem_snoc (mem_FinSeq_dom ht).2).2 (.inr ⟨rfl, rfl⟩)
    by_cases h4 : ∃ t', t' ∈ FinSeq C ∧ snoc t (app c n) ⊆ t' ∧ t' ∈ app E n
    · obtain ⟨t', h5, h6, h7⟩ := h4
      exact ⟨t', h5, Subset.trans h2 h6, h6 _ h3, .inl h7⟩
    · push Not at h4
      exact ⟨_, h1, h2, h3, .inr h4⟩
  obtain ⟨k, hk, hk'⟩ := exists_union hf fun i hi => by
    have h1 := h i hi
    exact ⟨mem_dom.2 ⟨_, h1.2.1⟩, rst_dom_of_subset (hf.app_mem hi) (hf.app_mem (succ_mem_omega hi)) h1.1⟩
  have hsub : ∀ i, i ∈ (omega : V) → app f i ⊆ k := fun i hi => hk' i hi ▸ rst_subset
  refine ⟨k, hk, hf0 ▸ hsub ∅ empty_mem_omega, fun x hx => ?_, fun X hX => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := hc' x hx
    refine ⟨dom (app f n), (mem_FinSeq_dom (hf.app_mem hn)).1, ?_⟩
    exact ((hk.opair_mem_iff (mem_FinSeq_dom (hf.app_mem hn)).1).1 (hsub _ (succ_mem_omega hn) _ (h n hn).2.1)).symm
  · obtain ⟨n, hn, rfl⟩ := hE X hX
    exact ⟨_, hf.app_mem (succ_mem_omega hn), hsub _ (succ_mem_omega hn), (h n hn).2.2⟩

/-- **The kernel contains the empty node**: if for each function `k` of `ω` onto the countable set `C` there is a branch all of whose initial parts are possible for `k`, then the largest subset of `N`
in which each node has successors for densely many extensions contains `(∅, ∅)`. -/
theorem AD.empty_mem_kerT (h : AD V) (hC : C ≼ᶜ omega) (hC0 : ∃ c, c ∈ C) (hκ : IsOrd κ) (hω : omega ⊆ κ)
    (hN : ∀ t t' s, opair t s ∈ N → t' ∈ FinSeq C → t ⊆ t' → opair t' s ∈ N)
    (hN' : N ⊆ prod (FinSeq C) (FinSeq κ)) (hN0 : opair ∅ ∅ ∈ N)
    (hbr : ∀ k, IsFunc k omega C → (∀ c, c ∈ C → ∃ i, i ∈ (omega : V) ∧ app k i = c) →
      ∃ b, IsFunc b omega κ ∧ ∀ n, n ∈ (omega : V) → ∃ t, t ⊆ k ∧ opair t (rst b n) ∈ N) :
    opair ∅ ∅ ∈ kerT C κ N := by
  -- the stage at which a pair is removed
  let S := prod (FinSeq C) (FinSeq κ)
  have hr : ∀ α t s, opair t s ∈ rmT C κ N α ↔ (t ∈ FinSeq C ∧ s ∈ FinSeq κ) ∧ ∀ t', t' ∈ FinSeq C → t ⊆ t' →
      ∃ t'', t'' ∈ nxS C κ N (bigU α fun β => rmT C κ N β) s ∧ t' ⊆ t'' := fun α t s => by
    rw [rmT_eq, opair_mem_nxT]
  obtain ⟨g, -, hg⟩ := exists_fn_ord (R := fun p α => p ∈ rmT C κ N α) (sep S fun p => ∃ α, IsOrd α ∧ p ∈ rmT C κ N α) fun p hp => ((mem_sep).1 hp).2
  let I := sep S fun p => ∃ α, IsOrd α ∧ p ∈ rmT C κ N α
  have hI : ∀ {p}, p ∈ I ↔ p ∈ S ∧ ∃ α, IsOrd α ∧ p ∈ rmT C κ N α := mem_sep
  let μ := bigU I fun p => succ (app g p)
  have hμ : IsOrd μ := isOrd_sUnion fun β hβ => by
    obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hβ
    exact (hg p hp).1.succ
  have hIμ : bigU μ (fun β => rmT C κ N β) = I := SetModel.ext fun p => by
    rw [mem_bigU]
    constructor
    · rintro ⟨β, hβ, hp⟩
      refine hI.2 ⟨?_, β, hμ.mem hβ, hp⟩
      rw [rmT_eq] at hp
      exact ((mem_sep).1 hp).1
    · intro hp
      exact ⟨app g p, (mem_bigU).2 ⟨p, hp, mem_succ.2 (.inr rfl)⟩, (hg p hp).2.1⟩
  have hrI : ∀ {t s}, opair t s ∈ rmT C κ N μ → opair t s ∈ I := fun {t s} hp => by
    refine hI.2 ⟨?_, μ, hμ, hp⟩
    exact opair_mem_prod.2 ((hr _ _ _).1 hp).1
  -- the dense sets that occur are countably many
  let ν := succ μ ∪ κ
  have hν : IsOrd ν := by
    rcases hμ.succ.mem_or_subset hκ with h1 | h1
    · have : ν = κ := SetModel.ext fun z => by rw [mem_union]; exact ⟨fun h2 => h2.elim (hκ.1 _ h1 z) id, .inr⟩
      rw [this]; exact hκ
    · have : ν = succ μ := SetModel.ext fun z => by rw [mem_union]; exact ⟨fun h2 => h2.elim id (h1 z), .inl⟩
      rw [this]; exact hμ.succ
  let D := repl (prod (succ μ) (FinSeq κ)) fun p => nxS C κ N (bigU (pfst p) fun β => rmT C κ N β) (psnd p)
  have hD1 : prod (succ μ) (FinSeq κ) ≼ᶜ ν :=
    (prod_leC (leC_of_subset fun z hz => mem_union.2 (.inl hz)) ((FinSeq_leC_ord hκ hω).trans (leC_of_subset fun z hz => mem_union.2 (.inr hz)))).trans
      (square_leC_ord hν fun z hz => mem_union.2 (.inr (hω z hz)))
  have hD : D ≼ᶜ omega := by
    refine h.leC_omega_of_leC_ord hν ((repl_leC_of_leC_ord hν hD1).trans hD1) ?_
    refine LeC.trans (leC_of_subset fun X hX => ?_) ((power_leC (FinSeq_leC hC)).trans power_omega_leC_reals)
    obtain ⟨p, -, rfl⟩ := (mem_repl).1 hX
    exact mem_power.2 fun t ht => (mem_nxS.1 ht).1
  -- a branch along a function that decides these sets passes through no pair that is removed
  have key : ∀ k b, IsFunc k omega C → IsFunc b omega κ → (∀ n, n ∈ (omega : V) → ∃ t, t ⊆ k ∧ opair t (rst b n) ∈ N) →
      (∀ E, E ∈ D → ∃ t', t' ∈ FinSeq C ∧ t' ⊆ k ∧ (t' ∈ E ∨ ∀ t'', t'' ∈ FinSeq C → t' ⊆ t'' → t'' ∉ E)) →
      ∀ α, IsOrd α → α ∈ succ μ → ∀ t s, t ⊆ k → rst b (dom s) = s → opair t s ∉ rmT C κ N α := fun k b hk hb hkb hkD α hα => by
    refine IsOrd.induction (P := fun α => α ∈ succ μ → ∀ t s, t ⊆ k → rst b (dom s) = s → opair t s ∉ rmT C κ N α) (fun α hα ih hαμ t s htk hsb hts => ?_) hα
    obtain ⟨⟨ht, hs⟩, h1⟩ := (hr _ _ _).1 hts
    obtain ⟨t', ht', h2, h3⟩ := hkD _ ((mem_repl).2 ⟨opair α s, opair_mem_prod.2 ⟨hαμ, hs⟩, rfl⟩)
    rw [pfst_opair, psnd_opair] at h3
    -- a finite part of `k` in the dense set
    obtain ⟨t₁, h4, h5⟩ : ∃ t₁, t₁ ∈ nxS C κ N (bigU α fun β => rmT C κ N β) s ∧ t₁ ⊆ k := by
      rcases h3 with h3 | h3
      · exact ⟨t', h3, h2⟩
      · rcases subset_or_subset_of_IsFunc hk ht ht' htk h2 with h4 | h4
        · obtain ⟨t'', h5, h6⟩ := h1 t' ht' h4
          exact (h3 t'' (mem_nxS.1 h5).1 h6 h5).elim
        · obtain ⟨t'', h5, h6⟩ := h1 t ht (Subset.refl _)
          exact (h3 t'' (mem_nxS.1 h5).1 (Subset.trans h4 h6) h5).elim
    have hd := (mem_FinSeq_dom hs).1
    obtain ⟨t₂, h6, h7⟩ := hkb _ (succ_mem_omega hd)
    rw [← hb.snoc_rst hd, hsb] at h7
    have ht₂ := (opair_mem_prod.1 (hN' _ h7)).1
    -- the longer one of the two finite parts
    obtain ⟨t₃, h8, h9, h10, h11⟩ : ∃ t₃, t₃ ∈ FinSeq C ∧ t₁ ⊆ t₃ ∧ t₂ ⊆ t₃ ∧ t₃ ⊆ k := by
      rcases subset_or_subset_of_IsFunc hk (mem_nxS.1 h4).1 ht₂ h5 h6 with h8 | h8
      · exact ⟨t₂, ht₂, h8, Subset.refl _, h6⟩
      · exact ⟨t₁, (mem_nxS.1 h4).1, Subset.refl _, h8, h5⟩
    have h12 := (mem_nxS.1 h4).2 t₃ h8 h9 _ (hb.app_mem hd) (hN _ _ _ h7 h8 h10)
    obtain ⟨β, hβ, h13⟩ := (mem_bigU).1 h12
    refine ih β hβ (hμ.succ.1 α hαμ β hβ) t₃ _ h11 ?_ h13
    rw [dom_snoc hs (hb.app_mem hd), ← hb.snoc_rst hd, hsb]
  have h0 : ∀ t, t ∈ FinSeq C → opair t ∅ ∉ I := fun t ht hp => by
    obtain ⟨k, hk, htk, hk1, hk2⟩ := exists_onto_deciding hC hC0 hD ht
    obtain ⟨b, hb, hkb⟩ := hbr k hk hk1
    rw [← hIμ] at hp
    obtain ⟨β, hβ, h1⟩ := (mem_bigU).1 hp
    exact key k b hk hb hkb hk2 β (hμ.mem hβ) (mem_succ.2 (.inl hβ)) t ∅ htk (by rw [dom_empty, rst_empty]) h1
  -- a pair that is not removed has successors that are not removed
  have hG : ∀ p, p ∈ sep N (fun p => ∀ t', t' ∈ FinSeq C → pfst p ⊆ t' → opair t' (psnd p) ∉ I) ↔ p ∈ N ∧ ∀ t', t' ∈ FinSeq C → pfst p ⊆ t' → opair t' (psnd p) ∉ I := fun p => mem_sep
  have hreg : ∀ t s, opair t s ∈ S → opair t s ∉ I → ∃ t', t' ∈ FinSeq C ∧ t ⊆ t' ∧ ∀ t'', t'' ∈ FinSeq C → t' ⊆ t'' → t'' ∉ nxS C κ N I s := fun t s hts h1 => by
    by_contra h2
    push Not at h2
    refine h1 (hrI ((hr _ _ _).2 ⟨opair_mem_prod.1 hts, fun t' ht' h3 => ?_⟩))
    obtain ⟨t'', -, h5, h6⟩ := h2 t' ht' h3
    exact ⟨t'', by rw [hIμ]; exact h6, h5⟩
  refine mem_kerT.2 ⟨_, fun p hp => ((hG p).1 hp).1, fun t s hp t' ht' h1 => ?_, (hG _).2 ⟨hN0, fun t' ht' _ => by rw [psnd_opair]; exact h0 t' ht'⟩⟩
  · obtain ⟨h2, h3⟩ := (hG _).1 hp
    rw [pfst_opair, psnd_opair] at h3
    have hs := (opair_mem_prod.1 (hN' _ h2)).2
    obtain ⟨t₁, h4, h5, h6⟩ := hreg t' s (opair_mem_prod.2 ⟨ht', hs⟩) (h3 t' ht' h1)
    have h7 := h6 t₁ h4 (Subset.refl _)
    rw [mem_nxS] at h7
    push Not at h7
    obtain ⟨t₂, h8, h9, v, hv, h10, h11⟩ := h7 h4
    obtain ⟨t₃, h12, h13, h14⟩ := hreg t₂ _ (hN' _ h10) h11
    refine ⟨t₃, h12, Subset.trans h5 (Subset.trans h9 h13), v, hv, (hG _).2 ⟨hN _ _ _ h10 h12 h13, fun t₄ h15 h16 h17 => ?_⟩⟩
    rw [pfst_opair] at h16
    rw [psnd_opair, ← hIμ] at h17
    obtain ⟨β, hβ, h18⟩ := (mem_bigU).1 h17
    obtain ⟨t₅, h19, h20⟩ := ((hr _ _ _).1 h18).2 t₄ h15 (Subset.refl _)
    obtain ⟨h21, h22⟩ := mem_nxS.1 h19
    refine h14 t₅ h21 (Subset.trans h16 h20) (mem_nxS.2 ⟨h21, fun t₆ h23 h24 w hw h25 => ?_⟩)
    obtain ⟨γ, hγ, h26⟩ := (mem_bigU).1 (h22 t₆ h23 h24 w hw h25)
    rw [← hIμ]
    exact (mem_bigU).2 ⟨γ, hμ.1 β hβ γ hγ, h26⟩

end ZF

end SetModel
