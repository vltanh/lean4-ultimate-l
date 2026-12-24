module

public import UltimateL.Basic.SetTheory.Ordinals

/-!
# Choice functions and well-orderings

* `exists_enum_of_pick`: in a model of ZF, a set is listed by an ordinal, in the order given by a function that picks elements of its subsets.
* `exists_fn_of_unique`, `exists_fn_ord`: in a model of ZF, a definable relation has a selector when its values are unique or are ordinals.
* `exists_choice`: in a model of ZFC, every set `a` has a function that picks an element of every nonempty subset.
* `exists_ordinal_enum`: in a model of ZFC, every set is the injective image of an ordinal.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-- A set `a` is listed without repetitions by an ordinal, when a definable function `G` picks an element of every nonempty subset of
`a`: the entry with the index `β` is the one that `G` picks among the elements that are not listed before. -/
theorem exists_enum_of_pick (a : V) {G : V → V} (hg : ∀ x, x ⊆ a → x ≠ ∅ → G x ∈ x)
    (hG : DT fun c : Fin 1 → V => G (c 0) := by prove_def) : ∃ α f : V, IsOrd α ∧ IsFn f α ∧ ran f = a ∧
    (∀ β γ, β ∈ α → γ ∈ α → app f β = app f γ → β = γ) ∧
      ∀ β, β ∈ α → app f β = G (a \ repl β (app f)) ∧ a \ repl β (app f) ≠ ∅ := by
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf =>
    hG.subst (t := fun _ => _) fun _ => hf
  -- `F α` is the first element not listed yet, or `a` itself when there is none
  let F : V → V := fun α => recV (fun α h => sep (G (a \ ran h)) (fun _ => a \ ran h ≠ ∅) ∪
    sep a fun _ => a \ ran h = ∅) α
  have hFd : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have hFd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hFd.subst (t := fun _ => _) fun _ => hf
  let R : V → V := fun α => a \ repl α F
  have hR : ∀ α z, z ∈ R α ↔ z ∈ a ∧ ∀ β, β ∈ α → z ≠ F β := fun α z => by
    simp only [R, mem_sdiff, mem_repl hFd]
    push Not; rfl
  have hran : ∀ α, a \ ran (lam α F) = R α := fun α => by
    refine ext fun z => ?_
    rw [hR, mem_sdiff, mem_ran]
    refine and_congr_right fun _ => ⟨fun h β hβ e => h ⟨β, ?_⟩, fun h ⟨β, hβ⟩ => ?_⟩
    · exact (mem_lam hFd).2 ⟨β, hβ, by rw [e]⟩
    · obtain ⟨γ, hγ, e⟩ := (mem_lam hFd).1 hβ
      obtain ⟨rfl, rfl⟩ := opair_inj.1 e
      exact h _ hγ rfl
  have hF : ∀ α, F α = sep (G (R α)) (fun _ => R α ≠ ∅) ∪ sep a fun _ => R α = ∅ := fun α => by
    have := recV_eq (H := fun α h : V => sep (G (a \ ran h)) (fun _ => a \ ran h ≠ ∅) ∪
      sep a fun _ => a \ ran h = ∅) α
    exact this.trans (by rw [← hran α])
  have hF1 : ∀ α, R α ≠ ∅ → F α = G (R α) := fun α h => by
    rw [hF]; exact ext fun z => by rw [mem_union, mem_sep, mem_sep]; tauto
  have hF1' : ∀ α, R α ≠ ∅ → F α ∈ R α := fun α h => by
    rw [hF1 α h]; exact hg _ (fun z hz => ((hR α z).1 hz).1) h
  have hinj : ∀ α β, IsOrd α → IsOrd β → R α ≠ ∅ → R β ≠ ∅ → F α = F β → α = β := by
    intro α β hα hβ h1 h2 h
    rcases hα.trichotomy hβ with h' | h' | h'
    · exact (((hR β _).1 (hF1' β h2)).2 α h' h.symm).elim
    · exact h'
    · exact (((hR α _).1 (hF1' α h1)).2 β h' h).elim
  -- the recursion exhausts `a`
  have hex : ∃ α, IsOrd α ∧ R α = ∅ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨A, hA⟩ := IsZF.replacement (fun z α => IsOrd α ∧ F α = z) (by prove_def) a (by
      rintro z - α β ⟨h1, h2⟩ ⟨h3, h4⟩
      exact hinj α β h1 h3 (hcon α h1) (hcon β h3) (h2.trans h4.symm))
    refine rk_notMem A ((hA _).2 ⟨F (rk A), ((hR _ _).1 (hF1' _ (hcon _ (isOrd_rk A)))).1,
      isOrd_rk A, rfl⟩)
  obtain ⟨α, hα, h⟩ := hex
  have hRd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => R (f c) := fun hf => by prove_def
  obtain ⟨α, hα, h, hmin⟩ := hα.exists_least (P := fun α => R α = ∅) h
  refine ⟨α, lam α F, hα, isFn_lam α hFd, ext fun z => ?_, fun β γ hβ hγ h' => ?_, fun β hβ => ?_⟩
  · rw [mem_ran]
    constructor
    · rintro ⟨β, hβ⟩
      obtain ⟨γ, hγ, e⟩ := (mem_lam hFd).1 hβ
      obtain ⟨rfl, rfl⟩ := opair_inj.1 e
      exact ((hR _ _).1 (hF1' _ (hmin _ hγ))).1
    · intro hz
      have := (hR α z).not.1 (h ▸ notMem_empty z)
      push Not at this
      obtain ⟨β, hβ, rfl⟩ := this hz
      exact ⟨β, (mem_lam hFd).2 ⟨β, hβ, rfl⟩⟩
  · rw [app_lam hβ hFd, app_lam hγ hFd] at h'
    exact hinj β γ (hα.mem hβ) (hα.mem hγ) (hmin β hβ) (hmin γ hγ) h'
  · have h1 : a \ repl β (app (lam α F)) = R β := ext fun z => by
      rw [hR, mem_sdiff, mem_repl]
      refine and_congr_right fun _ => ⟨fun h γ hγ e => h ⟨γ, hγ, ?_⟩, fun h ⟨γ, hγ, e⟩ => h γ hγ ?_⟩
      · rw [app_lam (hα.trans hγ hβ) hFd]; exact e
      · rwa [app_lam (hα.trans hγ hβ) hFd] at e
    rw [app_lam hβ hFd, h1]
    exact ⟨hF1 β (hmin β hβ), hmin β hβ⟩

/-- A definable relation on `a` that has exactly one value at every element of `a` is the graph of a function. -/
theorem exists_fn_of_unique {R : V → V → Prop} (a : V) (h : ∀ x, x ∈ a → ∃ y, R x y)
    (hu : ∀ x, x ∈ a → ∀ y z, R x y → R x z → y = z)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ g : V, IsFn g a ∧ ∀ x, x ∈ a → R x (app g x) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  obtain ⟨b, hb⟩ := exists_collection a h hR
  refine ⟨lam a fun x => sUnion (sep b fun y => R x y), isFn_lam a, fun x hx => ?_⟩
  rw [app_lam hx]
  obtain ⟨y, hy, hxy⟩ := hb x hx
  have h1 : sUnion (sep b fun y => R x y) = y := ext fun z => by
    rw [mem_sUnion]
    refine ⟨fun ⟨w, hw, hz⟩ => ?_, fun hz => ⟨y, (mem_sep).2 ⟨hy, hxy⟩, hz⟩⟩
    rwa [hu x hx y w hxy ((mem_sep).1 hw).2]
  rwa [h1]

/-- A function that chooses, for every element of `a`, an ordinal to which it is related: the least one. -/
theorem exists_fn_ord {R : V → V → Prop} (a : V) (h : ∀ x, x ∈ a → ∃ α, IsOrd α ∧ R x α)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ g : V, IsFn g a ∧ ∀ x, x ∈ a → IsOrd (app g x) ∧ R x (app g x) ∧ ∀ β, β ∈ app g x → ¬ R x β := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  refine exists_fn_of_unique (R := fun x α => IsOrd α ∧ R x α ∧ ∀ β, β ∈ α → ¬ R x β) a (fun x hx => ?_) fun x _ α β h1 h2 => ?_
  · obtain ⟨α, hα, h1⟩ := h x hx
    exact hα.exists_least (P := R x) h1
  · rcases h1.1.trichotomy h2.1 with h3 | h3 | h3
    · exact (h2.2.2 α h3 h1.2.1).elim
    · exact h3
    · exact (h1.2.2 β h3 h2.2.1).elim

end ZF

section ZFC

variable [IsZFC V]

/-- Every set has a choice function on its nonempty subsets. -/
theorem exists_choice (a : V) : ∃ g : V, ∀ x, x ⊆ a → x ≠ ∅ → app g x ∈ x := by
  let F : V → V := fun x => prod (upair x x) x
  have hF : ∀ x p, p ∈ F x ↔ ∃ y, y ∈ x ∧ p = opair x y := fun x p => by
    rw [mem_prod]
    constructor
    · rintro ⟨x', y, hx', hy, rfl⟩
      obtain rfl : x' = x := by simpa using hx'
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨x, y, by simp, hy, rfl⟩
  have hmem : ∀ x, x ∈ sep (power a) (fun x => x ≠ ∅) ↔ x ⊆ a ∧ x ≠ ∅ := fun x => by
    rw [mem_sep, mem_power]
  obtain ⟨c, hc⟩ := IsZFC.choice (repl (sep (power a) fun x => x ≠ ∅) fun x => prod (upair x x) x)
    (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hz
      obtain ⟨y, hy⟩ := nonempty_iff.1 ((hmem x).1 hx).2
      exact ⟨opair x y, (hF x _).2 ⟨y, hy, rfl⟩⟩)
    (fun z w hz hw => by
      obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hz
      obtain ⟨y, hy, rfl⟩ := (mem_repl).1 hw
      rintro ⟨p, h1, h2⟩
      obtain ⟨u, -, rfl⟩ := (hF x p).1 h1
      obtain ⟨v, -, h⟩ := (hF y _).1 h2
      rw [(opair_inj.1 h).1])
  -- `c ∩ ⋃ₓ {x} × x` is a choice function
  have hmem' : ∀ p, p ∈ sep c (fun p => ∃ x, ∃ y, x ∈ sep (power a) (fun x => x ≠ ∅) ∧ y ∈ x ∧
      p = opair x y) ↔ p ∈ c ∧ ∃ x, ∃ y, x ∈ sep (power a) (fun x => x ≠ ∅) ∧ y ∈ x ∧
      p = opair x y := fun p => mem_sep
  have hg : IsFn (sep c fun p => ∃ x, ∃ y, x ∈ sep (power a) (fun x => x ≠ ∅) ∧ y ∈ x ∧
      p = opair x y) (sep (power a) fun x => x ≠ ∅) := by
    refine isFn_of (fun p hp => ?_) fun x hx => ?_
    · obtain ⟨-, x, y, hx, -, rfl⟩ := (hmem' p).1 hp; exact ⟨x, y, hx, rfl⟩
    · obtain ⟨p, hp⟩ := hc _ (mem_repl_of_mem (F := fun x => prod (upair x x) x) hx)
      obtain ⟨hpc, hpx⟩ := (hp p).2 rfl
      obtain ⟨y, hy, rfl⟩ := (hF x p).1 hpx
      refine ⟨y, (hmem' _).2 ⟨hpc, x, y, hx, hy, rfl⟩, fun y' hy' => ?_⟩
      obtain ⟨h1, x', y'', -, h2, h3⟩ := (hmem' _).1 hy'
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
      exact (opair_inj.1 ((hp _).1 ⟨h1, (hF _ _).2 ⟨y', h2, rfl⟩⟩)).2
  generalize sep c (fun p => ∃ x, ∃ y, x ∈ sep (power a) (fun x => x ≠ ∅) ∧ y ∈ x ∧
      p = opair x y) = g at hmem' hg
  refine ⟨g, fun x hx hne => ?_⟩
  obtain ⟨-, x', y, -, h1, h2⟩ := (hmem' _).1 (hg.opair_app_mem ((hmem x).2 ⟨hx, hne⟩))
  obtain ⟨rfl, h3⟩ := opair_inj.1 h2
  exact h3 ▸ h1

/-- **Well-ordering theorem.** Every set `a` is the injective image of an ordinal. -/
theorem exists_ordinal_enum (a : V) : ∃ α f : V, IsOrd α ∧ IsFn f α ∧ ran f = a ∧
    ∀ β γ, β ∈ α → γ ∈ α → app f β = app f γ → β = γ := by
  obtain ⟨g, hg⟩ := exists_choice a
  obtain ⟨α, f, h1, h2, h3, h4, -⟩ := exists_enum_of_pick a (G := app g) hg
  exact ⟨α, f, h1, h2, h3, h4⟩

/-- A function that chooses, for every element of `a`, a set to which it is related. -/
theorem exists_fn {R : V → V → Prop} (a : V) (h : ∀ x, x ∈ a → ∃ y, R x y)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ g : V, IsFn g a ∧ ∀ x, x ∈ a → R x (app g x) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  obtain ⟨b, hb⟩ := exists_collection a h hR
  obtain ⟨g, hg⟩ := exists_choice b
  have hmem : ∀ x y, y ∈ sep b (fun y => R x y) ↔ y ∈ b ∧ R x y := fun x y => mem_sep
  refine ⟨lam a fun x => app g (sep b fun y => R x y), isFn_lam a, fun x hx => ?_⟩
  rw [app_lam hx]
  obtain ⟨y, hy, hxy⟩ := hb x hx
  exact ((hmem x _).1 (hg _ (fun z hz => ((hmem x z).1 hz).1)
    (nonempty_iff.2 ⟨y, (hmem x y).2 ⟨hy, hxy⟩⟩))).2

end ZFC

end SetModel
