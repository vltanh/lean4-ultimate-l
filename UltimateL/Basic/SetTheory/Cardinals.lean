module

public import UltimateL.Basic.SetTheory.Choice

/-!
# Cardinality inside a model of ZFC

* `x ≼ᶜ y`: there is an injection from `x` to `y`;
* `SizeLt x κ`: `x` injects into an element of the ordinal `κ`, which for a cardinal `κ` says that
  `x` has size less than `κ`;
* `IsCard`, `IsReg`, `IsStrongLimit`, `IsInacc`: cardinals, infinite regular cardinals, strong limits
  and inaccessible cardinals;
* `IsOmega1 κ`: `κ` is the first uncountable ordinal.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section Z

variable [IsZ V]

/-- `f` is an injection from `x` to `y`. -/
def IsInj (f x y : V) : Prop :=
  IsFunc f x y ∧ ∀ a b, a ∈ x → b ∈ x → app f a = app f b → a = b

@[defn] protected theorem DP.isInj {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsInj (f c) (g c) (h c) :=
  DP.comp₃ (P := IsInj) ((by prove_def : DP fun c : Fin 3 → V => IsFunc (c 0) (c 1) (c 2) ∧
    ∀ a, ∀ b, a ∈ c 1 → b ∈ c 1 → app (c 0) a = app (c 0) b → a = b).congr fun _ => Iff.rfl) hf hg hh

/-- `x` injects into `y`. -/
def LeC (x y : V) : Prop := ∃ f, IsInj f x y

@[inherit_doc] scoped infix:50 " ≼ᶜ " => LeC

@[defn] protected theorem DP.leC {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => f c ≼ᶜ g c := by unfold LeC; prove_def

/-- `x` injects into an element of `κ`. -/
def SizeLt (x κ : V) : Prop := ∃ α, α ∈ κ ∧ x ≼ᶜ α

@[defn] protected theorem DP.sizeLt {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => SizeLt (f c) (g c) := by unfold SizeLt; prove_def

/-- `κ` is a cardinal: an ordinal that injects into none of its elements. -/
def IsCard (κ : V) : Prop := IsOrd κ ∧ ∀ α, α ∈ κ → ¬ κ ≼ᶜ α

@[defn] protected theorem DP.isCard {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsCard (f c) := by unfold IsCard; prove_def

/-- `κ` is an infinite regular cardinal: a limit ordinal in which every function from a smaller
ordinal is bounded. -/
def IsReg (κ : V) : Prop :=
  IsLim κ ∧ ∀ α, α ∈ κ → ∀ f, IsFunc f α κ → ∃ β, β ∈ κ ∧ ∀ ξ, ξ ∈ α → app f ξ ∈ β

@[defn] protected theorem DP.isReg {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsReg (f c) := by unfold IsReg; prove_def

/-- `κ` is an uncountable strong limit regular cardinal. -/
def IsInacc (κ : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ ∀ α, α ∈ κ → SizeLt (power α) κ

@[defn] protected theorem DP.isInacc {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsInacc (f c) := by unfold IsInacc; prove_def

/-- `κ` is the first uncountable ordinal: the set of all countable ordinals. -/
def IsOmega1 (κ : V) : Prop := IsOrd κ ∧ ∀ α, α ∈ κ ↔ IsOrd α ∧ α ≼ᶜ omega

@[defn] protected theorem DP.isOmega1 {f : (Fin n → V) → V} (hf : DT f) :
    DP fun c => IsOmega1 (f c) := by unfold IsOmega1; prove_def

end Z

variable [IsZFC V]

/-! ### Injections -/

/-- A definable injective operation on `x` gives an injection. -/
theorem leC_of {x y : V} {F : V → V} (h1 : ∀ a, a ∈ x → F a ∈ y)
    (h2 : ∀ a b, a ∈ x → b ∈ x → F a = F b → a = b)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : x ≼ᶜ y :=
  ⟨lam x F, (isFn_lam x hF).isFunc fun a ha => by rw [app_lam ha hF]; exact h1 a ha,
    fun a b ha hb h => h2 a b ha hb (by rwa [app_lam ha hF, app_lam hb hF] at h)⟩

theorem LeC.refl (x : V) : x ≼ᶜ x := leC_of (F := fun a => a) (fun _ h => h) fun _ _ _ _ h => h

theorem leC_of_subset {x y : V} (h : x ⊆ y) : x ≼ᶜ y :=
  leC_of (F := fun a => a) h fun _ _ _ _ h => h

theorem LeC.trans {x y z : V} (h : x ≼ᶜ y) (h' : y ≼ᶜ z) : x ≼ᶜ z := by
  obtain ⟨f, hf, hf'⟩ := h
  obtain ⟨g, hg, hg'⟩ := h'
  exact leC_of (F := fun a => app g (app f a)) (fun a ha => hg.app_mem (hf.app_mem ha))
    fun a b ha hb h => hf' a b ha hb (hg' _ _ (hf.app_mem ha) (hf.app_mem hb) h)

/-- The image of a set under a definable operation is no larger than the set. -/
theorem repl_leC (x : V) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    repl x F ≼ᶜ x := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨g, hg⟩ := exists_choice x
  have hmem : ∀ z a, a ∈ sep x (fun a => F a = z) ↔ a ∈ x ∧ F a = z := fun z a => mem_sep
  have key : ∀ z, z ∈ repl x F → app g (sep x fun a => F a = z) ∈ sep x fun a => F a = z :=
    fun z hz => by
      obtain ⟨a, ha, rfl⟩ := (mem_repl hF).1 hz
      exact hg _ (fun w hw => ((hmem _ w).1 hw).1) (nonempty_iff.2 ⟨a, (hmem _ a).2 ⟨ha, rfl⟩⟩)
  refine leC_of (F := fun z => app g (sep x fun a => F a = z)) (fun z hz => ((hmem _ _).1 (key z hz)).1)
    fun z w hz hw h => ?_
  rw [← ((hmem _ _).1 (key z hz)).2, ← ((hmem _ _).1 (key w hw)).2]
  exact congrArg F h

/-- A set is no larger than any set that some function maps onto it. -/
theorem leC_of_surj {x y : V} {F : V → V} (h : ∀ b, b ∈ y → ∃ a, a ∈ x ∧ F a = b)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : y ≼ᶜ x :=
  (leC_of_subset fun b hb => by
    obtain ⟨a, ha, rfl⟩ := h b hb; exact mem_repl_of_mem ha hF).trans (repl_leC x hF)

theorem prod_leC {x x' y y' : V} (h : x ≼ᶜ x') (h' : y ≼ᶜ y') : prod x y ≼ᶜ prod x' y' := by
  obtain ⟨f, hf, hfi⟩ := h
  obtain ⟨g, hg, hgi⟩ := h'
  -- the image of a pair, read off from its coordinates
  let F : V → V := fun p => sUnion (sep (prod x' y') fun q => False) ∪
    bigU x fun a => bigU y fun b => sep (opair (app f a) (app g b)) fun _ => p = opair a b
  have hF : ∀ a b, a ∈ x → b ∈ y → F (opair a b) = opair (app f a) (app g b) := by
    intro a b ha hb
    refine ext fun z => ?_
    simp only [F, mem_union, mem_sUnion]
    rw [mem_bigU]
    constructor
    · rintro (⟨w, hw, -⟩ | ⟨a', ha', h⟩)
      · exact ((mem_sep (P := fun _ => False) (by prove_def)).1 hw).2.elim
      · obtain ⟨b', hb', h⟩ := (mem_bigU).1 h
        obtain ⟨h1, h2⟩ := (mem_sep (P := fun _ => opair a b = opair a' b') (by prove_def)).1 h
        obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
        exact h1
    · intro hz
      exact .inr ⟨a, ha, (mem_bigU).2 ⟨b, hb,
        (mem_sep (P := fun _ => opair a b = opair a b) (by prove_def)).2 ⟨hz, rfl⟩⟩⟩
  refine leC_of (F := F) (fun p hp => ?_) fun p q hp hq h => ?_
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hp
    rw [hF a b ha hb]
    exact opair_mem_prod.2 ⟨hf.app_mem ha, hg.app_mem hb⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hp
    obtain ⟨a', b', ha', hb', rfl⟩ := mem_prod.1 hq
    rw [hF a b ha hb, hF a' b' ha' hb'] at h
    obtain ⟨h1, h2⟩ := opair_inj.1 h
    rw [hfi a a' ha ha' h1, hgi b b' hb hb' h2]

/-! ### Cardinals -/

theorem SizeLt.mono {x y κ : V} (h : x ≼ᶜ y) (hy : SizeLt y κ) : SizeLt x κ :=
  let ⟨α, hα, h'⟩ := hy; ⟨α, hα, h.trans h'⟩

/-- Every set has a cardinal: a least ordinal into which it injects. -/
theorem exists_card (x : V) : ∃ κ, IsCard κ ∧ x ≼ᶜ κ ∧ κ ≼ᶜ x := by
  obtain ⟨α, f, hα, hf, hfx, hinj⟩ := exists_ordinal_enum x
  have h1 : x ≼ᶜ α := leC_of_surj (F := fun a => app f a) fun b hb => by
    rw [← hfx, mem_ran] at hb
    obtain ⟨a, ha⟩ := hb
    have haα := (opair_mem_prod.1 (hf.1 _ ha)).1
    exact ⟨a, haα, ((hf.opair_mem_iff haα).1 ha).symm⟩
  have h2 : α ≼ᶜ x := ⟨f, hfx ▸ hf, hinj⟩
  obtain ⟨κ, hκ, hxκ, hmin⟩ := hα.exists_least (P := fun κ => x ≼ᶜ κ) h1
  have h3 : κ ⊆ α := (hα.not_mem_iff hκ).1 fun h => hmin α h h1
  exact ⟨κ, ⟨hκ, fun β hβ h => hmin β hβ (hxκ.trans h)⟩, hxκ, (leC_of_subset h3).trans h2⟩

/-- Two sets are comparable in size. -/
theorem leC_total (x y : V) : x ≼ᶜ y ∨ y ≼ᶜ x := by
  obtain ⟨κ, hκ, h1, h2⟩ := exists_card x
  obtain ⟨μ, hμ, h3, h4⟩ := exists_card y
  rcases hκ.1.mem_or_subset hμ.1 with h | h
  · exact .inl ((h1.trans (leC_of_subset (hμ.1.1 κ h))).trans h4)
  · exact .inr ((h3.trans (leC_of_subset h)).trans h2)

theorem IsCard.sizeLt_iff {κ x : V} (hκ : IsCard κ) : SizeLt x κ ↔ ¬ κ ≼ᶜ x := by
  constructor
  · rintro ⟨α, hα, h⟩ h'; exact hκ.2 α hα (h'.trans h)
  · intro h
    obtain ⟨μ, hμ, h1, h2⟩ := exists_card x
    rcases hμ.1.mem_or_subset hκ.1 with h3 | h3
    · exact ⟨μ, h3, h1⟩
    · exact (h ((leC_of_subset h3).trans h2)).elim

/-- **Hartogs.** For every set there is a cardinal that does not inject into it. -/
theorem exists_hartogs (x : V) : ∃ κ : V, IsCard κ ∧ ∀ α, α ∈ κ ↔ IsOrd α ∧ α ≼ᶜ x := by
  -- ordinals that inject into `x` are ranks of transports of well-orders on subsets of `x`; it is
  -- enough to bound them by the cardinal of the power set
  obtain ⟨μ, hμ, h1, -⟩ := exists_card (power x)
  have hbound : ∀ α, IsOrd α → α ≼ᶜ x → α ∈ μ := by
    intro α hα hαx
    by_contra hcon
    have h2 : power x ≼ᶜ x :=
      (h1.trans (leC_of_subset ((hα.not_mem_iff hμ.1).1 hcon))).trans hαx
    -- Cantor's theorem
    obtain ⟨f, hf, hfi⟩ := h2
    have hmem : ∀ z, z ∈ sep x (fun z => ∀ y, y ∈ power x → app f y = z → z ∉ y) ↔
        z ∈ x ∧ ∀ y, y ∈ power x → app f y = z → z ∉ y := fun z => mem_sep
    have hD : sep x (fun z => ∀ y, y ∈ power x → app f y = z → z ∉ y) ∈ power x :=
      mem_power.2 fun z hz => ((hmem z).1 hz).1
    by_cases h : app f (sep x fun z => ∀ y, y ∈ power x → app f y = z → z ∉ y) ∈
        sep x fun z => ∀ y, y ∈ power x → app f y = z → z ∉ y
    · exact ((hmem _).1 h).2 _ hD rfl h
    · refine h ((hmem _).2 ⟨hf.app_mem hD, fun y hy hyz hz => ?_⟩)
      rw [hfi _ _ hy hD hyz] at hz
      exact h hz
  have hmem : ∀ α, α ∈ sep μ (fun α => IsOrd α ∧ α ≼ᶜ x) ↔ IsOrd α ∧ α ≼ᶜ x := fun α => by
    rw [mem_sep, and_iff_right_iff_imp]; exact fun h => hbound α h.1 h.2
  have hord : IsOrd (sep μ fun α => IsOrd α ∧ α ≼ᶜ x) := by
    refine ⟨fun α hα β hβ => ?_, fun α hα => ((hmem α).1 hα).1.1⟩
    obtain ⟨h2, h3⟩ := (hmem α).1 hα
    exact (hmem β).2 ⟨h2.mem hβ, (leC_of_subset (h2.1 β hβ)).trans h3⟩
  refine ⟨_, ⟨hord, fun α hα h => ?_⟩, hmem⟩
  exact mem_irrefl _ ((hmem _).2 ⟨hord, h.trans ((hmem α).1 hα).2⟩)

theorem exists_omega1 : ∃ κ : V, IsOmega1 κ := by
  obtain ⟨κ, h1, h2⟩ := exists_hartogs (omega : V)
  exact ⟨κ, h1.1, h2⟩

theorem IsOmega1.isCard {κ : V} (h : IsOmega1 κ) : IsCard κ :=
  ⟨h.1, fun α hα h' => mem_irrefl κ ((h.2 κ).2 ⟨h.1, h'.trans ((h.2 α).1 hα).2⟩)⟩

/-- Having size less than `ω₁` is being countable. -/
theorem IsOmega1.sizeLt_iff {κ x : V} (h : IsOmega1 κ) : SizeLt x κ ↔ x ≼ᶜ omega := by
  constructor
  · rintro ⟨α, hα, h'⟩; exact h'.trans ((h.2 α).1 hα).2
  · intro h'; exact ⟨omega, (h.2 _).2 ⟨isOrd_omega, .refl _⟩, h'⟩

theorem IsReg.isCard {κ : V} (h : IsReg κ) : IsCard κ := by
  refine ⟨h.1.1, fun α hα h' => ?_⟩
  obtain ⟨f, hf, hfi⟩ := h'
  classical
  -- the inverse of `f` is a function on `α` that is unbounded in `κ`
  let F : V → V := fun ξ => sUnion (sep κ fun β => app f β = ξ)
  have hF : ∀ β, β ∈ κ → F (app f β) = β := fun β hβ => by
    refine ext fun z => ?_
    simp only [F, mem_sUnion]
    constructor
    · rintro ⟨γ, hγ, hz⟩
      obtain ⟨h1, h2⟩ := (mem_sep (P := fun γ => app f γ = app f β) (by prove_def)).1 hγ
      rwa [← hfi _ _ h1 hβ h2]
    · intro hz
      exact ⟨β, (mem_sep (P := fun γ => app f γ = app f β) (by prove_def)).2 ⟨hβ, rfl⟩, hz⟩
  obtain ⟨γ, hγ⟩ := h.1.2.1
  obtain ⟨β, hβ, hb⟩ := h.2 α hα (lam α fun ξ => if F ξ ∈ κ then F ξ else γ)
    ((isFn_lam α).isFunc fun ξ hξ => by
      rw [app_lam hξ]; split_ifs with h'
      exacts [h', hγ])
  have h1 := h.1.2.2 β hβ
  have h2 := hb _ (hf.app_mem h1)
  rw [app_lam (hf.app_mem h1), hF _ h1, ite_eq_left h1] at h2
  exact mem_asymm h2 (mem_succ.2 (.inr rfl))

end SetModel
