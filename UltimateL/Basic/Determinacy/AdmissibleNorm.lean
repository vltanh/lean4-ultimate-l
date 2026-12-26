module

public import UltimateL.Basic.Determinacy.CodingLemma

/-!
# Norms that are closed under boundedness

A function `g` from a set of reals to the ordinals gives the universal sets `Gs g β z` relative to the reals with the value `β` and the reals with a value above `β`. A real `z` codes the value `γ`
at `β` if `Gs g β z` is not empty and the second halves of its elements all have the value `γ`: `z ∈ Rr g β γ`.

* `Sr g β γ`: the reals that code a value at most `γ` at each `δ ≤ β`. `Q₁ g d β γ`: the second halves of the elements of the sets `Gs g β (cf d x)`, for `x ∈ Sr g β γ`.
  `Q₂ g z ρ`: the second halves of the elements of the sets `Gs g β z`, for `β ∈ ρ`.
* `IsAdm κ f`: `f` is a function from a set of reals onto the limit ordinal `κ`, and it is bounded on each of the sets `Q₁ f d β γ` and `Q₂ f z ρ` that is a subset of the domain, for `β`, `γ`, `ρ`
  below `κ`.
* `AD.exists_isAdm`: under AD, there is such a function for an ordinal `κ ∈ Θ` above any given `μ ∈ Θ`. It is built by recursion: a real that names `Q₁ f d β γ` or `Q₂ f z ρ` gets a value as soon as
  all elements of the named set have one. The construction stops below `Θ`.
* `IsAdm.exists_code`: under AD, every function from an ordinal `ζ ≤ κ` to `κ` is coded by a real. `IsAdm.isReg`: `κ` is regular.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, Chapters 4 and 5.
* A. S. Kechris, E. M. Kleinberg, Y. N. Moschovakis, W. H. Woodin, *The axiom of determinacy, strong partition properties and nonsingular measures*, Cabal Seminar 77–79 (1981).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Codes of ordinals relative to a function -/

/-- The set of reals with the code `z`, relative to the reals with the value `β` under `g` and the reals outside the domain of `g` or with a value above `β`. -/
noncomputable def Gs (g β z : V) : V := Uc (fib (dom g) g β) (abv (dom g) g β) z

@[defn] protected theorem DT.Gs {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => Gs (f c) (g c) (h c) := by
  unfold SetModel.Gs; prove_def

/-- The reals that code the value `γ` at `β`: the set `Gs g β z` is not empty, and the second halves of its elements have the value `γ`. -/
noncomputable def Rr (g β γ : V) : V := sep (Rl V) fun z => (∃ p, p ∈ Gs g β z) ∧ ∀ p, p ∈ Gs g β z → odd p ∈ dom g ∧ app g (odd p) = γ

@[defn] protected theorem DT.Rr {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => Rr (f c) (g c) (h c) := by
  unfold SetModel.Rr; prove_def

/-- The reals that code a value at most `γ` at each `δ ≤ β`. -/
noncomputable def Sr (g β γ : V) : V := sep (Rl V) fun x => ∀ δ, δ ∈ succ β → ∃ η, η ∈ succ γ ∧ x ∈ Rr g δ η

@[defn] protected theorem DT.Sr {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => Sr (f c) (g c) (h c) := by
  unfold SetModel.Sr; prove_def

/-- The second halves of the elements of the sets with the codes `cf d x` at `β`, for `x ∈ Sr g β γ`. -/
noncomputable def Q₁ (g d β γ : V) : V := sep (Rl V) fun q => ∃ x, x ∈ Sr g β γ ∧ ∃ p, p ∈ Gs g β (cf d x) ∧ q = odd p

@[defn] protected theorem DT.Q₁ {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DT fun c => Q₁ (f c) (g c) (h c) (k c) := by unfold SetModel.Q₁; prove_def

/-- The second halves of the elements of the sets with the code `z` at some `β ∈ ρ`. -/
noncomputable def Q₂ (g z ρ : V) : V := sep (Rl V) fun q => ∃ β, β ∈ ρ ∧ ∃ p, p ∈ Gs g β z ∧ q = odd p

@[defn] protected theorem DT.Q₂ {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => Q₂ (f c) (g c) (h c) := by
  unfold SetModel.Q₂; prove_def

section Mem

variable {g α β γ ρ d x z p q : V}

theorem Gs_subset (g β z : V) : Gs g β z ⊆ Rl V := Uc_subset _ _ _

theorem mem_Rr : z ∈ Rr g β γ ↔ z ∈ Rl V ∧ (∃ p, p ∈ Gs g β z) ∧ ∀ p, p ∈ Gs g β z → odd p ∈ dom g ∧ app g (odd p) = γ := mem_sep

theorem mem_Sr : x ∈ Sr g β γ ↔ x ∈ Rl V ∧ ∀ δ, δ ∈ succ β → ∃ η, η ∈ succ γ ∧ x ∈ Rr g δ η := mem_sep

theorem mem_Q₁ : q ∈ Q₁ g d β γ ↔ ∃ x, x ∈ Sr g β γ ∧ ∃ p, p ∈ Gs g β (cf d x) ∧ q = odd p := by
  rw [Q₁, mem_sep, and_iff_right_of_imp]
  rintro ⟨x, -, p, hp, rfl⟩; exact odd_mem (Gs_subset _ _ _ p hp)

theorem mem_Q₂ : q ∈ Q₂ g z ρ ↔ ∃ β, β ∈ ρ ∧ ∃ p, p ∈ Gs g β z ∧ q = odd p := by
  rw [Q₂, mem_sep, and_iff_right_of_imp]
  rintro ⟨x, -, p, hp, rfl⟩; exact odd_mem (Gs_subset _ _ _ p hp)

end Mem

/-! ### Parts of a function -/

/-- `g` is the part of the function `g'` with the values below the ordinal `α`. -/
structure IsPart (α g g' : V) : Prop where
  isOrd : IsOrd α
  isOrd_app : ∀ c, c ∈ dom g' → IsOrd (app g' c)
  mem_dom : ∀ c, c ∈ dom g ↔ c ∈ dom g' ∧ app g' c ∈ α
  app_eq : ∀ c, c ∈ dom g → app g c = app g' c

namespace IsPart

variable {α g g' β γ ρ d z : V} (h : IsPart α g g')

include h

theorem fib_eq (hβ : β ∈ α) : fib (dom g) g β = fib (dom g') g' β := SetModel.ext fun x => by
  rw [mem_fib, mem_fib]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨((h.mem_dom x).1 h1).1, by rw [← h.app_eq x h1, h2]⟩
  · rintro ⟨h1, h2⟩
    have h3 := (h.mem_dom x).2 ⟨h1, h2 ▸ hβ⟩
    exact ⟨h3, by rw [h.app_eq x h3, h2]⟩

theorem abv_eq (hβ : β ∈ α) : abv (dom g) g β = abv (dom g') g' β := SetModel.ext fun x => by
  rw [mem_abv, mem_abv]
  refine and_congr_right fun _ => ?_
  by_cases h1 : x ∈ dom g
  · have h2 := ((h.mem_dom x).1 h1).1
    simp only [h1, h2, not_true_eq_false, false_or, h.app_eq x h1]
  · simp only [h1, not_false_eq_true, true_or, true_iff]
    by_cases h2 : x ∈ dom g'
    · exact .inr (((h.isOrd_app x h2).not_mem_iff h.isOrd).1 (fun h3 => h1 ((h.mem_dom x).2 ⟨h2, h3⟩)) β hβ)
    · exact .inl h2

theorem Gs_eq (hβ : β ∈ α) (z : V) : Gs g β z = Gs g' β z := by rw [Gs, Gs, h.fib_eq hβ, h.abv_eq hβ]

theorem Rr_eq (hβ : β ∈ α) (hγ : γ ∈ α) : Rr g β γ = Rr g' β γ := SetModel.ext fun z => by
  rw [mem_Rr, mem_Rr, h.Gs_eq hβ]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun p => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨((h.mem_dom _).1 h1).1, by rw [← h.app_eq _ h1, h2]⟩
  · rintro ⟨h1, h2⟩
    have h3 := (h.mem_dom _).2 ⟨h1, h2 ▸ hγ⟩
    exact ⟨h3, by rw [h.app_eq _ h3, h2]⟩

theorem mem_of_mem_succ (hβ : β ∈ α) {δ : V} (hδ : δ ∈ succ β) : δ ∈ α := by
  rcases mem_succ.1 hδ with h1 | rfl
  · exact h.isOrd.trans h1 hβ
  · exact hβ

theorem Sr_eq (hβ : β ∈ α) (hγ : γ ∈ α) : Sr g β γ = Sr g' β γ := SetModel.ext fun x => by
  rw [mem_Sr, mem_Sr]
  refine and_congr_right fun _ => forall_congr' fun δ => imp_congr_right fun hδ => exists_congr fun η => and_congr_right fun hη => ?_
  rw [h.Rr_eq (h.mem_of_mem_succ hβ hδ) (h.mem_of_mem_succ hγ hη)]

theorem Q₁_eq (hβ : β ∈ α) (hγ : γ ∈ α) (d : V) : Q₁ g d β γ = Q₁ g' d β γ := SetModel.ext fun q => by
  rw [mem_Q₁, mem_Q₁, h.Sr_eq hβ hγ]; simp only [h.Gs_eq hβ]

theorem Q₂_eq (hρ : ρ ⊆ α) (z : V) : Q₂ g z ρ = Q₂ g' z ρ := SetModel.ext fun q => by
  rw [mem_Q₂, mem_Q₂]
  exact exists_congr fun β => and_congr_right fun hβ => by rw [h.Gs_eq (hρ β hβ)]

end IsPart

/-! ### The recursion -/

/-- The points that get the value `α`, where `f` gives the values below `α`. The values below `μ` are those of `s`, at the reals with the tag `2`. At the later stages these are the reals that name a
set `Q₁` or `Q₂` of the function `f` all of whose elements have a value. -/
noncomputable def Nw (μ s α f : V) : V := sep (Rl V) fun c => c ∉ dom f ∧
  ((α ∈ μ ∧ ∃ r, r ∈ Rl V ∧ c = mk (num 2) r ∧ app s r = α) ∨
    (α ∉ μ ∧ ((∃ d b e, d ∈ Rl V ∧ b ∈ dom f ∧ e ∈ dom f ∧ c = mk (num 0) (jn d (jn b e)) ∧ Q₁ f d (app f b) (app f e) ⊆ dom f) ∨
      ∃ z r, z ∈ Rl V ∧ r ∈ dom f ∧ c = mk (num 1) (jn z r) ∧ Q₂ f z (app f r) ⊆ dom f)))

@[defn] protected theorem DT.Nw {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DT fun c => Nw (f c) (g c) (h c) (k c) := by unfold SetModel.Nw; prove_def

/-- The function with the values below `α`. -/
noncomputable def Fs (μ s α : V) : V := recV (fun α g => bigU α fun β => prod (Nw μ s β (app g β)) (upair β β)) α

@[defn] protected theorem DT.Fs {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => Fs (f c) (g c) (h c) := by
  unfold SetModel.Fs; prove_def

section Stages

variable {μ s α β γ c d b e z r q : V}

theorem mem_Nw {f : V} : c ∈ Nw μ s α f ↔ c ∈ Rl V ∧ c ∉ dom f ∧
    ((α ∈ μ ∧ ∃ r, r ∈ Rl V ∧ c = mk (num 2) r ∧ app s r = α) ∨
      (α ∉ μ ∧ ((∃ d b e, d ∈ Rl V ∧ b ∈ dom f ∧ e ∈ dom f ∧ c = mk (num 0) (jn d (jn b e)) ∧ Q₁ f d (app f b) (app f e) ⊆ dom f) ∨
        ∃ z r, z ∈ Rl V ∧ r ∈ dom f ∧ c = mk (num 1) (jn z r) ∧ Q₂ f z (app f r) ⊆ dom f))) := mem_sep

theorem Fs_eq (μ s α : V) : Fs μ s α = bigU α fun β => prod (Nw μ s β (Fs μ s β)) (upair β β) :=
  (recV_eq (H := fun α g => bigU α fun β => prod (Nw μ s β (app g β)) (upair β β)) α).trans (bigU_congr fun β hβ => by rw [app_lam hβ]; rfl)

theorem opair_mem_Fs : opair c β ∈ Fs μ s α ↔ β ∈ α ∧ c ∈ Nw μ s β (Fs μ s β) := by
  rw [Fs_eq, mem_bigU]
  constructor
  · rintro ⟨γ, hγ, h⟩
    obtain ⟨h1, h2⟩ := opair_mem_prod.1 h
    rw [mem_upair, or_self] at h2
    subst h2; exact ⟨hγ, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨β, h1, opair_mem_prod.2 ⟨h2, by simp⟩⟩

theorem mem_dom_Fs : c ∈ dom (Fs μ s α) ↔ ∃ β, β ∈ α ∧ c ∈ Nw μ s β (Fs μ s β) := by
  rw [mem_dom]; exact exists_congr fun β => opair_mem_Fs

theorem dom_Fs_subset (μ s α : V) : dom (Fs μ s α) ⊆ Rl V := fun c hc => by
  obtain ⟨β, -, h⟩ := mem_dom_Fs.1 hc
  exact (mem_Nw.1 h).1

/-- A real gets at most one value. -/
theorem Nw_unique (hβ : IsOrd β) (hγ : IsOrd γ) (h : c ∈ Nw μ s β (Fs μ s β)) (h' : c ∈ Nw μ s γ (Fs μ s γ)) : β = γ := by
  rcases hβ.trichotomy hγ with h1 | h1 | h1
  · exact ((mem_Nw.1 h').2.1 (mem_dom_Fs.2 ⟨β, h1, h⟩)).elim
  · exact h1
  · exact ((mem_Nw.1 h).2.1 (mem_dom_Fs.2 ⟨γ, h1, h'⟩)).elim

theorem isFunc_Fs (hα : IsOrd α) : IsFunc (Fs μ s α) (dom (Fs μ s α)) α := by
  refine ⟨fun p hp => ?_, fun c hc => ?_⟩
  · have h1 := hp
    rw [Fs_eq, mem_bigU] at h1
    obtain ⟨β, hβ, h1⟩ := h1
    obtain ⟨c, γ, hc, hγ, rfl⟩ := mem_prod.1 h1
    rw [mem_upair, or_self] at hγ
    subst hγ
    exact opair_mem_prod.2 ⟨mem_dom.2 ⟨_, hp⟩, hβ⟩
  · obtain ⟨β, hβ⟩ := mem_dom.1 hc
    refine ⟨β, hβ, fun γ hγ => ?_⟩
    rw [opair_mem_Fs] at hβ hγ
    exact Nw_unique (hα.mem hγ.1) (hα.mem hβ.1) hγ.2 hβ.2

theorem app_Fs (hα : IsOrd α) (hβ : β ∈ α) (h : c ∈ Nw μ s β (Fs μ s β)) : app (Fs μ s α) c = β :=
  (((isFunc_Fs hα).opair_mem_iff (mem_dom_Fs.2 ⟨β, hβ, h⟩)).1 (opair_mem_Fs.2 ⟨hβ, h⟩)).symm

theorem mem_Nw_app (hα : IsOrd α) (h : c ∈ dom (Fs μ s α)) : c ∈ Nw μ s (app (Fs μ s α) c) (Fs μ s (app (Fs μ s α) c)) :=
  (opair_mem_Fs.1 ((isFunc_Fs hα).opair_app_mem h)).2

/-- The stages form a chain. -/
theorem isPart_Fs (hα : IsOrd α) (hβ : IsOrd β) (h : β ⊆ α) : IsPart β (Fs μ s β) (Fs μ s α) := by
  have h1 : ∀ c, c ∈ dom (Fs μ s β) → c ∈ dom (Fs μ s α) ∧ app (Fs μ s β) c = app (Fs μ s α) c := fun c hc => by
    obtain ⟨γ, hγ, hc⟩ := mem_dom_Fs.1 hc
    exact ⟨mem_dom_Fs.2 ⟨γ, h γ hγ, hc⟩, by rw [app_Fs hβ hγ hc, app_Fs hα (h γ hγ) hc]⟩
  refine ⟨hβ, fun c hc => hα.mem ((isFunc_Fs hα).app_mem hc), fun c => ⟨fun hc => ⟨(h1 c hc).1, ?_⟩, fun hc => ?_⟩, fun c hc => (h1 c hc).2⟩
  · rw [← (h1 c hc).2]; exact (isFunc_Fs hβ).app_mem hc
  · exact mem_dom_Fs.2 ⟨_, hc.2, mem_Nw_app hα hc.1⟩

/-! ### The names of the sets `Q₁` and `Q₂` -/

theorem mk_ne_mk {i j : ℕ} {x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (h : i ≠ j) : mk (num i) x ≠ mk (num j) y := fun h1 =>
  h (num_inj (V := V) (by rw [← tg_mk (num_mem_omega i) hx, h1, tg_mk (num_mem_omega j) hy]))

theorem mk_inj {i : ℕ} {x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (h : mk (num i) x = mk (num i) y) : x = y := by
  rw [← odd_mk (num_mem_omega i) hx, h, odd_mk (num_mem_omega i) hy]

/-- At the end of the construction, a real that names a set `Q₁` in the domain has a value, and this value is above all values on the set. -/
theorem Fs_bound₁ (hα : IsOrd α) (hμ : IsOrd μ) (hμα : μ ⊆ α) (h0 : Nw μ s α (Fs μ s α) = ∅) (hd : d ∈ Rl V) (hb : b ∈ dom (Fs μ s α)) (he : e ∈ dom (Fs μ s α))
    (h : Q₁ (Fs μ s α) d (app (Fs μ s α) b) (app (Fs μ s α) e) ⊆ dom (Fs μ s α)) :
    ∃ γ, γ ∈ α ∧ ∀ q, q ∈ Q₁ (Fs μ s α) d (app (Fs μ s α) b) (app (Fs μ s α) e) → app (Fs μ s α) q ∈ γ := by
  have hbR := dom_Fs_subset _ _ _ b hb
  have heR := dom_Fs_subset _ _ _ e he
  have hcR := jn_mem hd (jn_mem hbR heR)
  have hc : mk (num 0) (jn d (jn b e)) ∈ dom (Fs μ s α) := by
    by_contra hc
    refine notMem_empty _ (h0 ▸ mem_Nw.2 ⟨mk_mem (num_mem_omega 0) hcR, hc, .inr ⟨(hα.not_mem_iff hμ).2 hμα, .inl ⟨d, b, e, hd, hb, he, rfl, h⟩⟩⟩)
  have hγ := (isFunc_Fs hα).app_mem hc
  have h1 := mem_Nw_app hα hc
  refine ⟨_, hγ, ?_⟩
  generalize app (Fs μ s α) (mk (num 0) (jn d (jn b e))) = γ at hγ h1
  have hp := isPart_Fs (μ := μ) (s := s) hα (hα.mem hγ) (hα.1 γ hγ)
  obtain ⟨-, -, ⟨-, r, hr, h2, -⟩ | ⟨-, ⟨d', b', e', hd', hb', he', h2, h3⟩ | ⟨z, r, hz, hr, h2, -⟩⟩⟩ := mem_Nw.1 h1
  · exact (mk_ne_mk hcR hr (by decide) h2).elim
  · have hbR' := dom_Fs_subset _ _ _ b' hb'
    have heR' := dom_Fs_subset _ _ _ e' he'
    obtain ⟨rfl, h4⟩ := jn_inj hd (jn_mem hbR heR) hd' (jn_mem hbR' heR') (mk_inj hcR (jn_mem hd' (jn_mem hbR' heR')) h2)
    obtain ⟨rfl, rfl⟩ := jn_inj hbR heR hbR' heR' h4
    rw [hp.app_eq b hb', hp.app_eq e he', hp.Q₁_eq ((hp.mem_dom b).1 hb').2 ((hp.mem_dom e).1 he').2] at h3
    exact fun q hq => ((hp.mem_dom q).1 (h3 q hq)).2
  · exact (mk_ne_mk hcR (jn_mem hz (dom_Fs_subset _ _ _ r hr)) (by decide) h2).elim

/-- At the end of the construction, a real that names a set `Q₂` in the domain has a value, and this value is above the value of `r` and above all values on the set. -/
theorem Fs_bound₂ (hα : IsOrd α) (hμ : IsOrd μ) (hμα : μ ⊆ α) (h0 : Nw μ s α (Fs μ s α) = ∅) (hz : z ∈ Rl V) (hr : r ∈ dom (Fs μ s α))
    (h : Q₂ (Fs μ s α) z (app (Fs μ s α) r) ⊆ dom (Fs μ s α)) :
    ∃ γ, γ ∈ α ∧ app (Fs μ s α) r ∈ γ ∧ ∀ q, q ∈ Q₂ (Fs μ s α) z (app (Fs μ s α) r) → app (Fs μ s α) q ∈ γ := by
  have hrR := dom_Fs_subset _ _ _ r hr
  have hcR := jn_mem hz hrR
  have hc : mk (num 1) (jn z r) ∈ dom (Fs μ s α) := by
    by_contra hc
    refine notMem_empty _ (h0 ▸ mem_Nw.2 ⟨mk_mem (num_mem_omega 1) hcR, hc, .inr ⟨(hα.not_mem_iff hμ).2 hμα, .inr ⟨z, r, hz, hr, rfl, h⟩⟩⟩)
  have hγ := (isFunc_Fs hα).app_mem hc
  have h1 := mem_Nw_app hα hc
  refine ⟨_, hγ, ?_⟩
  generalize app (Fs μ s α) (mk (num 1) (jn z r)) = γ at hγ h1
  have hp := isPart_Fs (μ := μ) (s := s) hα (hα.mem hγ) (hα.1 γ hγ)
  obtain ⟨-, -, ⟨-, r', hr', h2, -⟩ | ⟨-, ⟨d', b', e', hd', hb', he', h2, -⟩ | ⟨z', r', hz', hr', h2, h3⟩⟩⟩ := mem_Nw.1 h1
  · exact (mk_ne_mk hcR hr' (by decide) h2).elim
  · exact (mk_ne_mk hcR (jn_mem hd' (jn_mem (dom_Fs_subset _ _ _ b' hb') (dom_Fs_subset _ _ _ e' he'))) (by decide) h2).elim
  · have hrR' := dom_Fs_subset _ _ _ r' hr'
    obtain ⟨rfl, rfl⟩ := jn_inj hz hrR hz' hrR' (mk_inj hcR (jn_mem hz' hrR') h2)
    have h4 := ((hp.mem_dom r).1 hr').2
    rw [hp.app_eq r hr', hp.Q₂_eq ((hα.mem hγ).1 _ h4)] at h3
    exact ⟨h4, fun q hq => ((hp.mem_dom q).1 (h3 q hq)).2⟩

end Stages

/-! ### Admissible norms -/

/-- `f` is a function from a set of reals onto the limit ordinal `κ`, and it is bounded on the sets `Q₁ f d β γ` and `Q₂ f z ρ` that are subsets of its domain, for `β`, `γ`, `ρ` below `κ`. -/
structure IsAdm (κ f : V) : Prop where
  isLim : IsLim κ
  dom_subset : dom f ⊆ Rl V
  isFunc : IsFunc f (dom f) κ
  onto : ∀ β, β ∈ κ → ∃ x, x ∈ dom f ∧ app f x = β
  bound₁ : ∀ d β γ, d ∈ Rl V → β ∈ κ → γ ∈ κ → Q₁ f d β γ ⊆ dom f → ∃ α, α ∈ κ ∧ ∀ q, q ∈ Q₁ f d β γ → app f q ∈ α
  bound₂ : ∀ z ρ, z ∈ Rl V → ρ ∈ κ → Q₂ f z ρ ⊆ dom f → ∃ α, α ∈ κ ∧ ∀ q, q ∈ Q₂ f z ρ → app f q ∈ α

theorem IsAdm.isOrd {κ f : V} (h : IsAdm κ f) : IsOrd κ := h.isLim.1

section Main

variable {μ θ κ f : V}

/-- Under AD, some real codes the empty set at every ordinal below `l`. -/
theorem AD.exists_code_empty (h : AD V) {g l : V} (hg : dom g ⊆ Rl V) (hl : IsOrd l) : ∃ z, z ∈ Rl V ∧ ∀ β, β ∈ l → ∀ p, p ∉ Gs g β z := by
  obtain ⟨z, hz, h1⟩ := h.coding (π := g) (Z := ∅) hg hl fun p hp => (notMem_empty p hp).elim
  exact ⟨z, hz, fun β hβ p hp => notMem_empty p ((h1 β hβ).1 p hp).1⟩

/-- **Admissible norms.** Under AD, for each infinite `μ ∈ Θ` there is an admissible norm onto an ordinal in `Θ` above `μ`. -/
theorem AD.exists_isAdm (h : AD V) (hθ : IsTheta θ) (hμ : μ ∈ θ) (hω : omega ⊆ μ) : ∃ κ f, κ ∈ θ ∧ μ ∈ κ ∧ IsAdm κ f := by
  have hμO := hθ.isOrd.mem hμ
  have hμ0 : ∅ ∈ μ := hω _ empty_mem_omega
  obtain ⟨s, hs, hs'⟩ := hθ.isImR hμ (nonempty_iff.2 ⟨_, hμ0⟩)
  -- a value below `μ` is taken
  have hlow : ∀ β, β ∈ μ → ∃ c, c ∈ Nw μ s β (Fs μ s β) := fun β hβ => by
    obtain ⟨r, hr, h1⟩ := hs' β hβ
    refine ⟨mk (num 2) r, mem_Nw.2 ⟨mk_mem (num_mem_omega 2) hr, fun hc => ?_, .inl ⟨hβ, r, hr, rfl, h1⟩⟩⟩
    obtain ⟨γ, hγ, hc⟩ := mem_dom_Fs.1 hc
    obtain ⟨-, -, ⟨-, r', hr', h2, h3⟩ | ⟨h2, -⟩⟩ := mem_Nw.1 hc
    · obtain rfl := mk_inj hr hr' h2
      exact mem_irrefl β (by rwa [← h3, h1] at hγ)
    · exact h2 (hμO.trans hγ hβ)
  -- an ordinal below which all values are taken is an image of the reals
  have himg : ∀ α, IsOrd α → (∃ β, β ∈ α) → (∀ β, β ∈ α → ∃ c, c ∈ Nw μ s β (Fs μ s β)) → α ∈ θ := fun α hα h0 h1 =>
    hθ.mem_of_isImR hα (isImR_Rl.of_cover (F := fun c => app (Fs μ s α) c) h0 fun β hβ => by
      obtain ⟨c, hc⟩ := h1 β hβ
      exact ⟨c, (mem_Nw.1 hc).1, app_Fs hα hβ hc⟩)
  -- the first stage at which no real gets a value
  obtain ⟨κ, hκ, ⟨hμκ, hκ0⟩, hmin⟩ : ∃ κ, IsOrd κ ∧ (μ ⊆ κ ∧ Nw μ s κ (Fs μ s κ) = ∅) ∧ ∀ α, α ∈ κ → ¬ (μ ⊆ α ∧ Nw μ s α (Fs μ s α) = ∅) := by
    by_cases hex : ∃ α, IsOrd α ∧ μ ⊆ α ∧ Nw μ s α (Fs μ s α) = ∅
    · obtain ⟨α, hα, h1⟩ := hex
      exact hα.exists_least (P := fun α => μ ⊆ α ∧ Nw μ s α (Fs μ s α) = ∅) h1
    · refine (mem_irrefl θ (himg θ hθ.isOrd ⟨μ, hμ⟩ fun β hβ => ?_)).elim
      have hβO := hθ.isOrd.mem hβ
      rcases hβO.mem_or_subset hμO with h1 | h1
      · exact hlow β h1
      · exact nonempty_iff.1 fun h2 => hex ⟨β, hβO, h1, h2⟩
  have hall : ∀ β, β ∈ κ → ∃ c, c ∈ Nw μ s β (Fs μ s β) := fun β hβ => by
    rcases (hκ.mem hβ).mem_or_subset hμO with h1 | h1
    · exact hlow β h1
    · exact nonempty_iff.1 fun h2 => hmin β hβ ⟨h1, h2⟩
  have hf := isFunc_Fs (μ := μ) (s := s) hκ
  have honto : ∀ β, β ∈ κ → ∃ x, x ∈ dom (Fs μ s κ) ∧ app (Fs μ s κ) x = β := fun β hβ => by
    obtain ⟨c, hc⟩ := hall β hβ
    exact ⟨c, mem_dom_Fs.2 ⟨β, hβ, hc⟩, app_Fs hκ hβ hc⟩
  have hX := dom_Fs_subset μ s κ
  -- no value is the last one
  have hlim : IsLim κ := by
    refine ⟨hκ, ⟨∅, hμκ _ hμ0⟩, fun β hβ => ?_⟩
    obtain ⟨z, hz, h1⟩ := h.exists_code_empty hX hκ
    obtain ⟨r, hr, rfl⟩ := honto β hβ
    obtain ⟨γ, hγ, h2, -⟩ := Fs_bound₂ hκ hμO hμκ hκ0 hz hr fun q hq => by
      obtain ⟨δ, hδ, p, hp, -⟩ := mem_Q₂.1 hq
      exact (h1 δ (hκ.trans hδ hβ) p hp).elim
    refine (hκ.mem hβ).succ.mem_of_subset_of_mem hκ (fun z hz => ?_) hγ
    rcases mem_succ.1 hz with hz | rfl
    · exact (hκ.mem hγ).trans hz h2
    · exact h2
  -- the stage `μ` is not the last one
  have hne : μ ≠ κ := by
    rintro rfl
    obtain ⟨r, hr, -⟩ := honto ∅ hμ0
    obtain ⟨z, hz, h1⟩ := h.exists_code_empty hX hκ
    refine notMem_empty (mk (num 1) (jn z r)) (hκ0 ▸ mem_Nw.2 ⟨mk_mem (num_mem_omega 1) (jn_mem hz (hX r hr)), fun hc => ?_,
      .inr ⟨mem_irrefl _, .inr ⟨z, r, hz, hr, rfl, fun q hq => ?_⟩⟩⟩)
    · obtain ⟨β, hβ, hc⟩ := mem_dom_Fs.1 hc
      obtain ⟨-, -, ⟨-, r', hr', h2, -⟩ | ⟨h2, -⟩⟩ := mem_Nw.1 hc
      · exact mk_ne_mk (jn_mem hz (hX r hr)) hr' (by decide) h2
      · exact h2 hβ
    · obtain ⟨δ, hδ, p, hp, -⟩ := mem_Q₂.1 hq
      exact (h1 δ (hκ.trans hδ (hf.app_mem hr)) p hp).elim
  refine ⟨κ, Fs μ s κ, himg κ hκ ⟨∅, hμκ _ hμ0⟩ hall, hμO.mem_of_subset hκ hμκ hne, hlim, hX, hf, honto, fun d β γ hd hβ hγ h1 => ?_, fun z ρ hz hρ h1 => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := honto β hβ
    obtain ⟨e, he, rfl⟩ := honto γ hγ
    exact Fs_bound₁ hκ hμO hμκ hκ0 hd hb he h1
  · obtain ⟨r, hr, rfl⟩ := honto ρ hρ
    obtain ⟨γ, hγ, -, h2⟩ := Fs_bound₂ hκ hμO hμκ hκ0 hz hr h1
    exact ⟨γ, hγ, h2⟩

namespace IsAdm

variable (hf : IsAdm κ f) {ζ g : V}

include hf

/-- **Codes of functions.** Under AD, every function from an ordinal `ζ ≤ κ` to `κ` is coded by a real. -/
theorem exists_code (h : AD V) (hζ : ζ ⊆ κ) (hg : IsFunc g ζ κ) : ∃ z, z ∈ Rl V ∧ ∀ β, β ∈ ζ → z ∈ Rr f β (app g β) := by
  have hm : ∀ p, p ∈ sep (Rl V) (fun p => app f (evn p) ∈ ζ ∧ odd p ∈ dom f ∧ app f (odd p) = app g (app f (evn p))) ↔
      p ∈ Rl V ∧ app f (evn p) ∈ ζ ∧ odd p ∈ dom f ∧ app f (odd p) = app g (app f (evn p)) := fun p => mem_sep
  obtain ⟨z, hz, h1⟩ := h.coding (π := f) hf.dom_subset hf.isOrd (Z := sep (Rl V) fun p => app f (evn p) ∈ ζ ∧ odd p ∈ dom f ∧ app f (odd p) = app g (app f (evn p)))
    fun p hp => ((hm p).1 hp).1
  refine ⟨z, hz, fun β hβ => mem_Rr.2 ⟨hz, (h1 β (hζ β hβ)).2 ?_, fun p hp => ?_⟩⟩
  · obtain ⟨v, hv, h2⟩ := hf.onto β (hζ β hβ)
    obtain ⟨w, hw, h3⟩ := hf.onto _ (hg.app_mem hβ)
    have hvR := hf.dom_subset v hv
    have hwR := hf.dom_subset w hw
    refine ⟨jn v w, (hm _).2 ⟨jn_mem hvR hwR, ?_⟩, ?_⟩
    · rw [evn_jn hvR hwR, odd_jn hvR hwR, h2]; exact ⟨hβ, hw, h3⟩
    · rw [evn_jn hvR hwR]; exact mem_fib.2 ⟨hv, h2⟩
  · obtain ⟨h2, h3⟩ := (h1 β (hζ β hβ)).1 p hp
    obtain ⟨-, -, h4, h5⟩ := (hm p).1 h2
    exact ⟨h4, by rw [h5, (mem_fib.1 h3).2]⟩

/-- **The range of an admissible norm is regular**, under AD. -/
theorem isReg (h : AD V) : IsReg κ := by
  refine ⟨hf.isLim, fun ρ hρ g hg => ?_⟩
  obtain ⟨z, hz, h1⟩ := hf.exists_code h (hf.isOrd.1 ρ hρ) hg
  obtain ⟨α, hα, h2⟩ := hf.bound₂ z ρ hz hρ fun q hq => by
    obtain ⟨β, hβ, p, hp, rfl⟩ := mem_Q₂.1 hq
    exact ((mem_Rr.1 (h1 β hβ)).2.2 p hp).1
  refine ⟨α, hα, fun β hβ => ?_⟩
  obtain ⟨-, ⟨p, hp⟩, h3⟩ := mem_Rr.1 (h1 β hβ)
  rw [← (h3 p hp).2]
  exact h2 _ (mem_Q₂.2 ⟨β, hβ, p, hp, rfl⟩)

end IsAdm

end Main

end SetModel
