module

public import UltimateL.Basic.SetTheory.Choice

/-!
# Cardinality inside a model of set theory

* `x ≼ᶜ y`: there is an injection from `x` to `y`;
* `SizeLt x κ`: `x` injects into an element of the ordinal `κ`, which for a cardinal `κ` says that
  `x` has size less than `κ`;
* `IsCard`, `IsReg`, `IsStrongLimit`, `IsInacc`: cardinals, infinite regular cardinals, strong limits
  and inaccessible cardinals;
* `IsOmega1 κ`: `κ` is the first uncountable ordinal;
* `exists_hartogs`: in a model of ZF, for every set there is a cardinal that does not inject into it.

In a model of ZFC every set has a cardinal (`exists_card`) and an image of a set is no larger than the set (`repl_leC`). In a model of ZF this holds
for ordinals (`IsOrd.exists_card`, `repl_leC_of_leC_ord`).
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

section ZF

variable [IsZF V]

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

/-- The image of a set of ordinals, or of a set that injects into an ordinal, under a definable operation is no larger than the set. -/
theorem repl_leC_of_leC_ord {x α : V} (hα : IsOrd α) (hx : x ≼ᶜ α) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    repl x F ≼ᶜ x := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨i, hi, hinj⟩ := hx
  obtain ⟨g, -, hg⟩ := exists_fn_ord (R := fun z ξ => ∃ a, a ∈ x ∧ app i a = ξ ∧ F a = z) (repl x F) fun z hz => by
    obtain ⟨a, ha, rfl⟩ := (mem_repl hF).1 hz
    exact ⟨app i a, hα.mem (hi.app_mem ha), a, ha, rfl, rfl⟩
  obtain ⟨h, -, hh⟩ := exists_fn_of_unique (R := fun z a => a ∈ x ∧ app i a = app g z) (repl x F) (fun z hz => by
    obtain ⟨-, ⟨a, ha, h1, -⟩, -⟩ := hg z hz
    exact ⟨a, ha, h1⟩) fun z _ a b h1 h2 => hinj a b h1.1 h2.1 (h1.2.trans h2.2.symm)
  have key : ∀ z, z ∈ repl x F → F (app h z) = z := fun z hz => by
    obtain ⟨-, ⟨a, ha, h1, h2⟩, -⟩ := hg z hz
    obtain ⟨h3, h4⟩ := hh z hz
    rwa [hinj _ _ h3 ha (h4.trans h1.symm)]
  exact leC_of (F := app h) (fun z hz => (hh z hz).1) fun z w hz hw h1 => by rw [← key z hz, h1, key w hw]

/-- A set that some function maps an ordinal onto is no larger than the ordinal. -/
theorem leC_of_surj_ord {α y : V} (hα : IsOrd α) {F : V → V} (h : ∀ b, b ∈ y → ∃ a, a ∈ α ∧ F a = b)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : y ≼ᶜ α :=
  (leC_of_subset fun b hb => by
    obtain ⟨a, ha, rfl⟩ := h b hb; exact mem_repl_of_mem ha hF).trans (repl_leC_of_leC_ord hα (.refl α) hF)

/-- A set that a definable operation on `x` maps onto is no larger than the power set of `x`. -/
theorem leC_power_of_surj {x y : V} {F : V → V} (h : ∀ b, b ∈ y → ∃ a, a ∈ x ∧ F a = b)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : y ≼ᶜ power x := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  refine leC_of (F := fun b => sep x fun a => F a = b) (fun b _ => mem_power.2 fun a ha => ((mem_sep).1 ha).1) fun b b' hb _ h1 => ?_
  obtain ⟨a, ha, rfl⟩ := h b hb
  exact ((mem_sep).1 (h1 ▸ (mem_sep).2 ⟨ha, rfl⟩ : a ∈ sep x fun a => F a = b')).2

/-- A function that chooses, for every element of `a`, a related element of a set that injects into an ordinal. -/
theorem exists_fn_of_leC_ord {S α : V} (hα : IsOrd α) (hS : S ≼ᶜ α) {R : V → V → Prop} (a : V) (h : ∀ x, x ∈ a → ∃ y, y ∈ S ∧ R x y)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ g : V, IsFn g a ∧ ∀ x, x ∈ a → app g x ∈ S ∧ R x (app g x) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) := fun hf hg => DP.comp₂ hR hf hg
  obtain ⟨i, hi, hinj⟩ := hS
  obtain ⟨g, -, hg⟩ := exists_fn_ord (R := fun x ξ => ∃ y, y ∈ S ∧ app i y = ξ ∧ R x y) a fun x hx => by
    obtain ⟨y, hy, h1⟩ := h x hx
    exact ⟨app i y, hα.mem (hi.app_mem hy), y, hy, rfl, h1⟩
  obtain ⟨f, hf, h1⟩ := exists_fn_of_unique (R := fun x y => y ∈ S ∧ app i y = app g x) a (fun x hx => by
    obtain ⟨-, ⟨y, hy, h1, -⟩, -⟩ := hg x hx
    exact ⟨y, hy, h1⟩) fun x _ y z h1 h2 => hinj y z h1.1 h2.1 (h1.2.trans h2.2.symm)
  refine ⟨f, hf, fun x hx => ⟨(h1 x hx).1, ?_⟩⟩
  obtain ⟨-, ⟨y, hy, h2, h3⟩, -⟩ := hg x hx
  rwa [hinj _ _ (h1 x hx).1 hy ((h1 x hx).2.trans h2.symm)]

/-- A set that a definable injective operation on `x` maps onto is no larger than `x`. -/
theorem leC_of_bij {x y : V} {F : V → V} (h : ∀ b, b ∈ y → ∃ a, a ∈ x ∧ F a = b)
    (hinj : ∀ a b, a ∈ x → b ∈ x → F a = F b → a = b)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : y ≼ᶜ x := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨g, -, hg⟩ := exists_fn_of_unique (R := fun b a => a ∈ x ∧ F a = b) y h fun b _ a a' h1 h2 =>
    hinj a a' h1.1 h2.1 (h1.2.trans h2.2.symm)
  exact leC_of (F := app g) (fun b hb => (hg b hb).1) fun b b' hb hb' h1 => by rw [← (hg b hb).2, h1, (hg b' hb').2]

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

/-- An ordinal has a cardinal: the least ordinal into which it injects. -/
theorem IsOrd.exists_card {α : V} (hα : IsOrd α) : ∃ κ, IsCard κ ∧ κ ⊆ α ∧ α ≼ᶜ κ := by
  obtain ⟨κ, hκ, h1, hmin⟩ := hα.exists_least (P := fun κ => α ≼ᶜ κ) (.refl α)
  exact ⟨κ, ⟨hκ, fun β hβ h => hmin β hβ (h1.trans h)⟩, (hα.not_mem_iff hκ).1 fun h => hmin α h (.refl α), h1⟩

/-- An ordinal that injects into `x` is determined by the images of its elements under the injection. -/
private theorem subset_of_images {x α β f g : V} (hα : IsOrd α) (hβ : IsOrd β) (hf : IsInj f α x) (hg : IsInj g β x)
    (h : repl α (fun ξ => repl ξ (app f)) = repl β fun ξ => repl ξ (app g)) : α ⊆ β := by
  have him : ∀ {γ i : V}, IsOrd γ → IsInj i γ x → ∀ ξ η, ξ ∈ γ → η ∈ γ → repl ξ (app i) ⊆ repl η (app i) → ξ ⊆ η :=
    fun hγ hi ξ η hξ hη h1 z hz => by
      obtain ⟨w, hw, h2⟩ := (mem_repl).1 (h1 _ (mem_repl_of_mem hz))
      rwa [hi.2 z w (hγ.trans hz hξ) (hγ.trans hw hη) h2]
  have hmono : ∀ {i ξ η : V}, ξ ⊆ η → repl ξ (app i) ⊆ repl η (app i) := fun h1 z hz => by
    obtain ⟨w, hw, rfl⟩ := (mem_repl).1 hz
    exact mem_repl_of_mem (h1 w hw)
  have key : ∀ ξ, ξ ∈ α → ξ ∈ β ∧ repl ξ (app f) = repl ξ (app g) := by
    intro ξ hξ
    refine mem_induction (P := fun ξ => ξ ∈ α → ξ ∈ β ∧ repl ξ (app f) = repl ξ (app g)) (by prove_def) (fun ξ ih hξ => ?_) ξ hξ
    have hξo := hα.mem hξ
    obtain ⟨ζ, hζ, h1⟩ := (mem_repl).1 (h ▸ mem_repl_of_mem (F := fun ξ => repl ξ (app f)) hξ)
    have hζo := hβ.mem hζ
    rcases hξo.trichotomy hζo with h2 | rfl | h2
    · have hξβ := hβ.trans h2 hζ
      obtain ⟨η, hη, h3⟩ := (mem_repl).1 (h.symm ▸ mem_repl_of_mem (F := fun ξ => repl ξ (app g)) hξβ)
      have h4 : η ⊆ ξ := him hα hf η ξ hη hξ (h3 ▸ h1 ▸ hmono (hζo.1 ξ h2))
      rcases ((hα.mem hη).subset_iff hξo).1 h4 with h5 | rfl
      · have h6 := (ih η h5 hη).2
        exact (mem_irrefl η (him hβ hg ξ η hξβ (ih η h5 hη).1 (by rw [h3, h6]; exact Subset.refl _) η h5)).elim
      · exact ⟨hξβ, h3.symm⟩
    · exact ⟨hζ, h1⟩
    · have h3 := (ih ζ h2 (hα.trans h2 hξ)).2
      exact (mem_irrefl ζ (him hα hf ξ ζ hξ (hα.trans h2 hξ) (by rw [h1, h3]; exact Subset.refl _) ζ h2)).elim
  exact fun ξ hξ => (key ξ hξ).1

/-- **Hartogs.** For every set there is a cardinal that does not inject into it. An ordinal `α` with an injection `f` into `x` is determined by the
set of the `f[ξ]` for `ξ ∈ α`, so that the ordinals that inject into `x` form a set. -/
theorem exists_hartogs (x : V) : ∃ κ : V, IsCard κ ∧ ∀ α, α ∈ κ ↔ IsOrd α ∧ α ≼ᶜ x := by
  obtain ⟨μ, hμ⟩ := IsZF.replacement (fun S α => IsOrd α ∧ ∃ f, IsInj f α x ∧ S = repl α fun ξ => repl ξ (app f)) (by prove_def)
    (power (power x)) (by
      rintro S - α β ⟨h1, f, h2, rfl⟩ ⟨h3, g, h4, h5⟩
      exact Subset.antisymm (subset_of_images h1 h3 h2 h4 h5) (subset_of_images h3 h1 h4 h2 h5.symm))
  have hmem : ∀ α, α ∈ μ ↔ IsOrd α ∧ α ≼ᶜ x := fun α => by
    rw [hμ]
    constructor
    · rintro ⟨S, -, h1, f, h2, -⟩; exact ⟨h1, f, h2⟩
    · rintro ⟨h1, f, h2⟩
      refine ⟨_, mem_power.2 fun s hs => ?_, h1, f, h2, rfl⟩
      obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hs
      refine mem_power.2 fun z hz => ?_
      obtain ⟨η, hη, rfl⟩ := (mem_repl).1 hz
      exact h2.1.app_mem (h1.trans hη hξ)
  have hord : IsOrd μ := by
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

/-- `ω` is regular: a function from a natural number to `ω` is bounded. -/
theorem isReg_omega : IsReg (omega : V) := by
  refine ⟨isLim_omega, fun k hk f hf => ?_⟩
  refine omega_induction (P := fun n => n ⊆ k → ∃ β, β ∈ (omega : V) ∧ ∀ ξ, ξ ∈ n → app f ξ ∈ β) (by prove_def)
    (fun _ => ⟨∅, empty_mem_omega, fun ξ hξ => (notMem_empty ξ hξ).elim⟩) (fun n _ ih hn => ?_) hk (Subset.refl k)
  obtain ⟨β, hβ, h⟩ := ih fun ξ hξ => hn ξ (mem_succ.2 (.inl hξ))
  have h1 := hf.app_mem (hn n (mem_succ.2 (.inr rfl)))
  have hO := isOrd_omega.mem hβ
  rcases (isOrd_omega.mem (succ_mem_omega h1)).mem_or_subset hO with h2 | h2
  · refine ⟨β, hβ, fun ξ hξ => ?_⟩
    rcases mem_succ.1 hξ with hξ | rfl
    · exact h ξ hξ
    · exact hO.trans (mem_succ.2 (.inr rfl)) h2
  · refine ⟨_, succ_mem_omega h1, fun ξ hξ => ?_⟩
    rcases mem_succ.1 hξ with hξ | rfl
    · exact h2 _ (h ξ hξ)
    · exact mem_succ.2 (.inr rfl)

end ZF

/-! ### Cardinals in models of ZFC -/

section ZFC

variable [IsZFC V]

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

end ZFC

end SetModel
