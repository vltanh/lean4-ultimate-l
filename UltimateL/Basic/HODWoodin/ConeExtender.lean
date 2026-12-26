module

public import UltimateL.Basic.HODWoodin.StrongNormality
public import UltimateL.Basic.HODWoodin.BoundedWoodin
public import UltimateL.Basic.Forcing.SmallExtensions
public import UltimateL.Basic.UniversallyBaire.CountableSystem

/-!
# The extender of the reflection function

Let `H` be a model of ZFC with the reflection function `F : κ → κ` of a structure `S` on `V_Θ`, and let `K` be a model of ZFC with an end embedding in `H`, such that `Θ` is
inaccessible in `K`. The structure contains a function `t ∈ K` from `Θ` onto `V_Θ` and a set `A ∈ K`. Let `Λ ∈ Θ` be the image of `κ` in the statements that reflect. For a real `y` the
element `t(y^δ)` of `V_κ`, for `δ ∈ κ`, is the element with the code `y` at `δ`, and `t(y^κ)` is the element of `V_Λ` with the code `y`. In `K` the sets

`E(X) = {t(y^κ) : t(y^δ) ∈ X for a large set of δ}`, for `X ⊆ V_κ` in `K`,

are an extender on `V_κ` with the support `V_Λ`.

* `clT Θ t`: the ordinals `γ` such that `t` maps `γ` onto `V_γ`. They are closed and unbounded in `Θ` (`clT_closed`, `exists_clT`).
* `tvl Θ S l y δ`: the element with the code `y` at `δ`. `tvS Θ S l y X`: the set of the `δ` such that it belongs to `X`. `exE Θ S l P`: the function `E` on the family `P`.
* `ExtDat e Θ t A κ Λ S`: the data. `ExtDat.kap_clu`: `κ` is in `clT Θ t`.
* `ExtDat.mem_E_iff`: if `X ⊆ V_κ` is defined by a relation that reflects, then `E(X)` is defined by this relation on `V_Λ`. In particular `E(A ∩ V_κ)` agrees with `A` on `V_Λ`
  (`ExtDat.mem_E_inter`).
* `ExtDat.isExtender_E`: `E` is an extender in `K`, if the sets `tvS Θ S l y X` for `X ∈ K` satisfy the dichotomy, and if strong normality holds for some functions on `κ`. These functions are
  given by `gnm` (`ExtDat.isFunc_gnm`, `ExtDat.large_gnm`, `ExtDat.large_of_snEq`).

In a model of AD these data are given by the degrees of `Y`, on a cone. For a finite sequence `q` of degrees, `p = q ⌢ d`, `K = K_p`, `H = H^Y_d` and `Θ = Θ_d`:

* `tD Y p d`: a function from `Θ_d` onto `V_Θ` in `K_p`. `clD Y p d`: the ordinals of `clT` for it. `stD Y p d a`: the structure with the predicate `a`. `kpD Y p d a`: the ordinal `κ`.
  `exD Y p d a l`: the extender with the support `V_l`.
* `GdDeg Y p d a`: the properties of `d` that are used. They hold on a cone (`AD.cn_gdDeg`), and they give `ExtDat` (`GdDeg.extDat`). The extender belongs to `K_p` (`GdDeg.hD_exD`).
* `AD.cn_dich_tvS`, `AD.cn_norm`: the dichotomy and normality on a cone, for definable families `A`, `L`. `AD.cn_isExtender`: on a cone `E` is an extender in `K_p` and it agrees with `A`
  on `V_Λ`.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 5, from 5.23 to 5.35.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Ordinals `γ` such that a given function maps `γ` onto `V_γ` -/

section Club

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- The limit ordinals `γ ∈ Θ` above `ω` such that `t` maps `γ` onto `V_γ`. -/
noncomputable def clT [IsZF V] (Θ t : V) : V :=
  sep Θ fun γ => IsLim γ ∧ omega ∈ γ ∧ (∀ β, β ∈ γ → app t β ∈ Vs γ) ∧ ∀ u, u ∈ Vs γ → ∃ β, β ∈ γ ∧ app t β = u

@[defn] protected theorem DT.clT [IsZF V] {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => clT (f c) (g c) := by unfold SetModel.clT; prove_def

@[defnu] protected theorem UT.clT {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => clT (f A c) (g A c) := by
  unfold SetModel.clT; prove_up

theorem mem_clT [IsZF V] {Θ t γ : V} : γ ∈ clT Θ t ↔ γ ∈ Θ ∧ IsLim γ ∧ omega ∈ γ ∧ (∀ β, β ∈ γ → app t β ∈ Vs γ) ∧ ∀ u, u ∈ Vs γ → ∃ β, β ∈ γ ∧ app t β = u :=
  mem_sep

/-- These ordinals are closed. -/
theorem clT_closed [IsZF V] {Θ t γ : V} (hΘ : IsOrd Θ) (hγ : γ ∈ Θ) (h0 : ∃ β, β ∈ γ) (h : ∀ β, β ∈ γ → ∃ δ, δ ∈ clT Θ t ∧ β ∈ δ ∧ δ ⊆ γ) : γ ∈ clT Θ t := by
  have hO := hΘ.mem hγ
  have hl : IsLim γ := ⟨hO, h0, fun β hβ => let ⟨δ, h1, h2, h3⟩ := h β hβ; h3 _ ((mem_clT.1 h1).2.1.2.2 β h2)⟩
  refine mem_clT.2 ⟨hγ, hl, ?_, fun β hβ => ?_, fun u hu => ?_⟩
  · obtain ⟨β, hβ⟩ := h0
    obtain ⟨δ, h1, -, h3⟩ := h β hβ
    exact h3 _ (mem_clT.1 h1).2.2.1
  · obtain ⟨δ, h1, h2, h3⟩ := h β hβ
    exact Vs_mono (mem_clT.1 h1).2.1.1 hO h3 _ ((mem_clT.1 h1).2.2.2.1 β h2)
  · obtain ⟨δ, h1, h2, h3⟩ := h _ ((SetModel.mem_Vs hO).1 hu)
    obtain ⟨β, h4, h5⟩ := (mem_clT.1 h1).2.2.2.2 u ((SetModel.mem_Vs (mem_clT.1 h1).2.1.1).2 h2)
    exact ⟨β, h3 _ h4, h5⟩

/-- These ordinals are unbounded below an inaccessible cardinal. -/
theorem exists_clT [IsZFC V] {Θ t β : V} (hΘ : IsInacc Θ) (ht : IsOnto t Θ (Vs Θ)) (hβ : β ∈ Θ) : ∃ γ, γ ∈ clT Θ t ∧ β ∈ γ := by
  have hs := hΘ.smallCard
  have hl : IsLim Θ := hΘ.1.1
  let b : V → V := fun x => lst fun η => ∀ u, u ∈ Vs x → ∃ α, α ∈ η ∧ app t α = u
  have hb : ∀ x, x ∈ Θ → b x ∈ Θ ∧ ∀ u, u ∈ Vs x → ∃ α, α ∈ b x ∧ app t α = u := fun x hx => by
    have h1 : ∀ u, u ∈ Vs x → ∃ α, α ∈ Θ ∧ app t α = u := fun u hu => ht.2 u (Vs_mono (hl.1.mem hx) hl.1 (hl.1.1 _ hx) _ hu)
    obtain ⟨F, -, hF⟩ := exists_fn (R := fun u α => α ∈ Θ ∧ app t α = u) (Vs x) h1 (by prove_def)
    obtain ⟨η, hη, h2⟩ := hs.bounded (hΘ.sizeLt_Vs hx) (F := app F) (by prove_def) fun u hu => (hF u hu).1
    have h3 := lst_spec (P := fun η => ∀ u, u ∈ Vs x → ∃ α, α ∈ η ∧ app t α = u) (hl.1.mem hη) fun u hu => ⟨_, h2 u hu, (hF u hu).2⟩
    refine ⟨h3.1.mem_of_subset_of_mem hl.1 (fun z hz => ?_) hη, h3.2.1⟩
    by_contra h4
    exact h3.2.2 η (((hl.1.mem hη).mem_or_subset h3.1).resolve_right fun h5 => h4 (h5 z hz)) fun u hu => ⟨_, h2 u hu, (hF u hu).2⟩
  have hV : ∀ x, x ∈ Θ → rk (app t x) ∈ Θ := fun x hx => (SetModel.mem_Vs hl.1).1 (ht.1.app_mem hx)
  have hω := hΘ.2.1
  obtain ⟨γ, hγ, hγl, h1⟩ := hΘ.exists_closed_lim (θ := fun x => (rk (app t x) ∪ b x) ∪ (β ∪ omega)) (by prove_def)
    fun x hx => hl.1.union_mem (hl.1.union_mem (hV x hx) (hb x hx).1) (hl.1.union_mem hβ hω)
  have hsub : ∀ {x z}, x ∈ γ → IsOrd z → z ⊆ (rk (app t x) ∪ b x) ∪ (β ∪ omega) → z ∈ γ := fun hx hz h => hz.mem_of_subset_of_mem hγl.1 h (h1 _ hx)
  have h0 := empty_mem_lim hγl
  have hγΘ := hl.1.1 _ hγ
  refine ⟨γ, mem_clT.2 ⟨hγ, hγl, hsub h0 isOrd_omega fun z hz => by simp [hz], fun α hα => ?_, fun u hu => ?_⟩, hsub h0 (hl.1.mem hβ) fun z hz => by simp [hz]⟩
  · exact (SetModel.mem_Vs hγl.1).2 (hsub hα (isOrd_rk _) fun z hz => by simp [hz])
  · have h2 := hγl.2.2 _ ((SetModel.mem_Vs hγl.1).1 hu)
    obtain ⟨α, h3, h4⟩ := (hb _ (hγΘ _ h2)).2 u (mem_Vs_succ_rk u)
    exact ⟨α, hγl.1.trans h3 (hsub h2 (hl.1.mem (hb _ (hγΘ _ h2)).1) fun z hz => by simp [hz]), h4⟩

end Club

/-! ### The values of a real, and the extender -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The element of `V_Θ` with the code `y` at `d`: the value of the function `prt S 2` at the ordinal `y^d`. -/
noncomputable def tvl (Θ S l y d : V) : V := app (prt S 2) (yv Θ S l y d)

@[defn] protected theorem DT.tvl {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => tvl (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.tvl; prove_def

@[defnu] protected theorem UT.tvl {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UT fun A c => tvl (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold SetModel.tvl
  exact .app (UT.subst (t := ![f₂]) (show UT fun _ (c : Fin 1 → _) => prt (c 0) 2 by prove_up) fun i => by fin_cases i; exact h₂) (.yv h₁ h₂ h₃ h₄ h₅)

/-- The set of the `d ∈ κ` such that the element with the code `y` at `d` belongs to `X`. -/
noncomputable def tvS (Θ S l y X : V) : V := sep (kp Θ S) fun d => tvl Θ S l y d ∈ X

@[defn] protected theorem DT.tvS {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => tvS (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.tvS; prove_def

@[defnu] protected theorem UT.tvS {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UT fun A c => tvS (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.tvS; prove_up

theorem mem_tvS {Θ S l y X d : V} : d ∈ tvS Θ S l y X ↔ d ∈ kp Θ S ∧ tvl Θ S l y d ∈ X := mem_sep

theorem tvS_eq_sep {Θ S l y X T : V} (hT : prt S 2 = T) :
    tvS Θ S l y X = sep (kp Θ S) fun δ => app (pfst (opair T X)) (pv S (Ff Θ S δ) y) ∈ psnd (opair T X) := SetModel.ext fun δ => by
  rw [mem_tvS, mem_sep, pfst_opair, psnd_opair, tvl, hT]
  exact and_congr_right fun hδ => by rw [yv, Fl_of_mem hδ]

/-- The extender on the family `P`: the value at `X` consists of the elements with a code `y` such that `y^d` is the code of an element of `X` on a large set. -/
noncomputable def exE (Θ S l P : V) : V :=
  lam P fun X => sep (repl l (app (prt S 2))) fun a => ∃ y, y ∈ Rl V ∧ a = app (prt S 2) (pv S l y) ∧ Large Θ S l (tvS Θ S l y X)

@[defn] protected theorem DT.exE {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => exE (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.exE; prove_def

@[defnu] protected theorem UT.exE {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => exE (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.exE; prove_up

/-- The ordinal with the code `r` below `a`: the least of the ordinals with the codes `cf r b` below `a`, for the elements `b` of `prt S 1`. -/
noncomputable def vlR (S r a : V) : V := sep a fun x => ∀ b, b ∈ prt S 1 → x ∈ pv S a (cf r b)

@[defn] protected theorem DT.vlR {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => vlR (f₁ c) (f₂ c) (f₃ c) := by
  unfold SetModel.vlR; prove_def

@[defnu] protected theorem UT.vlR {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => vlR (f₁ A c) (f₂ A c) (f₃ A c) := by unfold SetModel.vlR; prove_up

theorem mem_vlR {S r a x : V} : x ∈ vlR S r a ↔ x ∈ a ∧ ∀ b, b ∈ prt S 1 → x ∈ pv S a (cf r b) := mem_sep

/-- The function on `κ` whose value at `d` is a code of `g(u(0))`, where `u` is the element with the code `r` at `d`. -/
noncomputable def gnm (Θ S r g : V) : V := lam (kp Θ S) fun d => lst fun β => app (prt S 2) β = app g (app (app (prt S 2) (vlR S r (Ff Θ S d))) ∅)

@[defn] protected theorem DT.gnm {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => gnm (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.gnm; prove_def

@[defnu] protected theorem UT.gnm {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => gnm (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.gnm; prove_up

end Defs

/-! ### Reflection of statements about elements of `V_Θ` -/

section Reflect

variable {H : Type u} [L.Structure H] [IsZFC H] {Θ S l : H} (D : Dat Θ S)

include D

/-- A function on `Θ` that is a tag of `S` can be used in the statements that reflect. -/
theorem fn_tag₂ {k : ℕ} {T : H} (hT : prt S 2 = T) (hTf : IsFn T Θ) (hTV : ∀ α, α ∈ Θ → app T α ∈ Vs Θ) {M : (Fin k → H) → Prop} {f : (Fin k → H) → H}
    (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → f c ∈ Θ) : Fn Θ S M fun c => app T (f c) :=
  Fn.of_tag D (by prove_def) (hT.trans (hTf.ext (isFn_lam _) fun a ha => (app_lam ha).symm)) hTV hf hM

/-- **Reflection for elements of `V_Θ`.** A statement about the elements with the codes `y i` at `κ` is true for the elements with these codes at almost all `d`. -/
theorem ae_tvl (hl : l ∈ Θ) (hTf : IsFn (prt S 2) Θ) (hTV : ∀ α, α ∈ Θ → app (prt S 2) α ∈ Vs Θ) {m : ℕ} {R : (Fin m → H) → Prop}
    (hR : Sg Θ S (fun _ => True) R) {y : Fin m → H} (hy : ∀ i, y i ∈ Rl H) (h : R fun i => app (prt S 2) (pv S l (y i))) :
    Ae Θ S l fun d => R fun i => tvl Θ S l (y i) d :=
  ae_of_sg D hl (R := fun a _ => R fun i => app (prt S 2) (pv S a (y i)))
    (hR.comp D (fun i => fn_tag₂ D rfl hTf hTV (.pv D (.var D 0) (.real D (hy i)) fun _ _ h => ⟨h.1, hy i⟩)
      fun _ _ h => D.func.app_mem (opair_mem_prod.2 ⟨h.1, hy i⟩)) fun _ _ _ => trivial) h

end Reflect

/-! ### The axioms of extenders -/

/-- The data for the extender: a model `K` with an end embedding in the model `H` of the game, an inaccessible cardinal `Θ` of `K`, a function `t ∈ K` from `Θ` onto `V_Θ`, a subset `A`
of `V_Θ`, and a structure `S ∈ H` with these sets and the set `clT Θ t`. The ordinal `κ` is the one of the reflection function, and `Λ` is in `clT Θ t`. -/
structure ExtDat {K H : Type u} [L.Structure K] [L.Structure H] [IsZFC K] [IsZFC H] (e : EndEmb K H) (Θ t A κ Λ : K) (S : H) : Prop where
  dat : Dat (e Θ) S
  tag_t : prt S 2 = e t
  tag_A : prt S 3 = e A
  tag_C : prt S 4 = e (clT Θ t)
  inacc : IsInacc Θ
  onto : IsOnto t Θ (Vs Θ)
  kap : e κ = kp (e Θ) S
  mem : κ ∈ Λ
  clu : Λ ∈ clT Θ t

/-- The function `exE` consists of pairs of an element of `K` and a set of elements of `K`. -/
theorem exists_of_mem_exE {K H : Type u} [L.Structure K] [L.Structure H] [IsZF K] [IsZF H] {e : EndEmb K H} {t l P : K} {Θ S u : H} (ht : prt S 2 = e t)
    (hu : u ∈ exE Θ S (e l) (e P)) : ∃ X, X ∈ P ∧ u = opair (e X) (app (exE Θ S (e l) (e P)) (e X)) ∧ ∀ v, v ∈ app (exE Θ S (e l) (e P)) (e X) → ∃ b, v = e b := by
  obtain ⟨X, hX, rfl⟩ := (mem_lam).1 hu
  obtain ⟨X, hX', rfl⟩ := e.mem_map.1 hX
  refine ⟨X, hX', by rw [exE, app_lam hX], fun v hv => ?_⟩
  rw [exE, app_lam hX] at hv
  obtain ⟨α, hα, rfl⟩ := (mem_repl).1 ((mem_sep).1 hv).1
  obtain ⟨β, -, rfl⟩ := e.mem_map.1 hα
  exact ⟨app t β, by rw [ht, e.map_app]⟩

namespace ExtDat

variable {K H : Type u} [L.Structure K] [L.Structure H] [IsZFC K] [IsZFC H] {e : EndEmb K H} {Θ t A κ Λ E : K} {S : H} (h : ExtDat e Θ t A κ Λ S)

include h

theorem isLim : IsLim Θ := h.inacc.1.1

theorem mem_Θ : Λ ∈ Θ := (mem_clT.1 h.clu).1

theorem mem_Θ' : e Λ ∈ e Θ := e.mem_iff.2 h.mem_Θ

theorem limΛ : IsLim Λ := (mem_clT.1 h.clu).2.1

theorem kap_mem : κ ∈ Θ := h.isLim.1.trans h.mem h.mem_Θ

theorem isFn : IsFn (prt S 2) (e Θ) := by rw [h.tag_t]; exact e.isFn_iff.2 h.onto.1.isFn

theorem values (α : H) (hα : α ∈ e Θ) : app (prt S 2) α ∈ Vs (e Θ) := by
  obtain ⟨β, hβ, rfl⟩ := e.mem_map.1 hα
  rw [h.tag_t, ← e.map_app]
  exact (e.mem_Vs_iff h.isLim.1).2 (h.onto.1.app_mem hβ)

/-- Reflection, for a relation on `V_Θ`. -/
theorem ae {m : ℕ} {R : (Fin m → H) → Prop} (hR : Sg (e Θ) S (fun _ => True) R) {y : Fin m → H} (hy : ∀ i, y i ∈ Rl H)
    (h' : R fun i => app (prt S 2) (pv S (e Λ) (y i))) : Ae (e Θ) S (e Λ) fun d => R fun i => tvl (e Θ) S (e Λ) (y i) d :=
  ae_tvl h.dat h.mem_Θ' h.isFn h.values hR hy h'

/-- `κ` belongs to `clT Θ t`. -/
theorem kap_clu : κ ∈ clT Θ t := by
  have D := h.dat
  have hκ := isStg_kp D
  rw [← h.kap] at hκ
  have hκl : IsLim κ := e.isLim_iff.1 hκ.isLim
  refine clT_closed h.isLim.1 h.kap_mem ⟨∅, empty_mem_lim hκl⟩ fun β hβ => ?_
  have hβ' : e β ∈ kp (e Θ) S := h.kap ▸ e.mem_iff.2 hβ
  obtain ⟨γ, hγ, h1⟩ := exists_clT h.inacc h.onto (h.isLim.1.trans hβ h.kap_mem)
  obtain ⟨y, hy, h2, h3⟩ := stability D (N := fun _ => True) (R := fun y => y ∈ prt S 4 ∧ e β ∈ y)
    (.of_dl (.and D (.tag D _ (.var D 0)) (.mem D (fn_below D hβ') (.var D 0)))) (fun _ _ => trivial)
    ⟨e γ, (e.mem_Vs_iff h.isLim.1).2 (ord_mem_Vs h.isLim (mem_clT.1 hγ).1), h.tag_C ▸ e.mem_iff.2 hγ, e.mem_iff.2 h1⟩
  rw [h.tag_C] at h2
  obtain ⟨δ, hδ, rfl⟩ := e.mem_map.1 h2
  rw [← h.kap, e.mem_Vs_iff hκl.1, SetModel.mem_Vs hκl.1, rk_ord (mem_clT.1 hδ).2.1.1] at hy
  exact ⟨δ, hδ, e.mem_iff.1 h3, hκl.1.1 _ hy⟩

theorem limκ : IsLim κ := (mem_clT.1 h.kap_clu).2.1

theorem sub_Vs : Vs κ ⊆ Vs Λ := Vs_mono h.limκ.1 h.limΛ.1 (h.limΛ.1.1 _ h.mem)

/-- The elements of `V_κ` are constants in the statements that reflect. -/
theorem fn_const {b : K} (hb : b ∈ Vs κ) {k : ℕ} {M : (Fin k → H) → Prop} : Fn (e Θ) S M fun _ => e b := by
  obtain ⟨β, hβ, rfl⟩ := (mem_clT.1 h.kap_clu).2.2.2.2 b hb
  have hβ' : e β ∈ kp (e Θ) S := h.kap ▸ e.mem_iff.2 hβ
  refine (fn_tag₂ h.dat h.tag_t (h.tag_t ▸ h.isFn) (h.tag_t ▸ h.values) (fn_below h.dat hβ') fun _ _ _ => e.mem_iff.2 (h.isLim.1.trans hβ h.kap_mem)).congr
    fun _ _ _ => e.map_app _ _

/-- Every element of `V_Λ` has a code. -/
theorem exists_code {a : K} (ha : a ∈ Vs Λ) : ∃ y, y ∈ Rl H ∧ app (prt S 2) (pv S (e Λ) y) = e a := by
  obtain ⟨α, hα, rfl⟩ := (mem_clT.1 h.clu).2.2.2.2 a ha
  obtain ⟨y, hy, h1⟩ := h.dat.onto _ h.mem_Θ' _ (e.mem_iff.2 hα)
  exact ⟨y, hy, by rw [h1, h.tag_t, ← e.map_app]⟩

/-- Every real is a code of an element of `V_Λ`. -/
theorem exists_eq_code {y : H} (hy : y ∈ Rl H) : ∃ α, α ∈ Λ ∧ pv S (e Λ) y = e α ∧ app (prt S 2) (pv S (e Λ) y) = e (app t α) ∧ app t α ∈ Vs Λ := by
  have h0 : e Λ ≠ ∅ := fun h0 => notMem_empty _ (h0 ▸ e.mem_iff.2 h.mem)
  obtain ⟨α, hα, h1⟩ := e.mem_map.1 (h.dat.maps _ h.mem_Θ' h0 _ hy)
  exact ⟨α, hα, h1, by rw [h1, h.tag_t, ← e.map_app], (mem_clT.1 h.clu).2.2.2.1 α hα⟩

/-- The values of a real at the elements of `κ` belong to `V_κ`. -/
theorem exists_eq_tvl {y d : H} (hy : y ∈ Rl H) (hd : d ∈ kp (e Θ) S) : ∃ α, α ∈ κ ∧ yv (e Θ) S (e Λ) y d = e α ∧ tvl (e Θ) S (e Λ) y d = e (app t α) ∧ app t α ∈ Vs κ := by
  have h1 : yv (e Θ) S (e Λ) y d ∈ e κ := by
    rw [yv_of_mem hd]
    have h2 := Ff_mem_kp h.dat hd
    rw [← h.kap] at h2
    by_cases h0 : Ff (e Θ) S d = ∅
    · rw [h0, h.dat.zero _ hy, ← e.map_empty]; exact e.mem_iff.2 (empty_mem_lim h.limκ)
    · exact (e.isOrd_iff.2 h.limκ.1).trans (h.dat.maps _ ((e.isOrd_iff.2 h.isLim.1).trans h2 (e.mem_iff.2 h.kap_mem)) h0 _ hy) h2
  obtain ⟨α, hα, h2⟩ := e.mem_map.1 h1
  exact ⟨α, hα, h2, by rw [tvl, h2, h.tag_t, ← e.map_app], (mem_clT.1 h.kap_clu).2.2.2.1 α hα⟩

/-- Two codes of the same element give the same large sets. -/
theorem large_congr {y y' : H} (hy : y ∈ Rl H) (hy' : y' ∈ Rl H) (h1 : app (prt S 2) (pv S (e Λ) y) = app (prt S 2) (pv S (e Λ) y')) {X : H}
    (h2 : Large (e Θ) S (e Λ) (tvS (e Θ) S (e Λ) y X)) : Large (e Θ) S (e Λ) (tvS (e Θ) S (e Λ) y' X) := by
  have D := h.dat
  refine h2.of_ae D h.mem_Θ' (h.ae (m := 2) (R := fun c => c 0 = c 1) (.of_dl (.eq D (.var D 0) (.var D 1))) (y := ![y, y'])
    (by intro i; fin_cases i <;> assumption) h1) fun d hd h3 h4 => ?_
  have h4 : tvl (e Θ) S (e Λ) y d = tvl (e Θ) S (e Λ) y' d := h4
  exact mem_tvS.2 ⟨hd, h4 ▸ (mem_tvS.1 h3).2⟩

variable (hE : e E = exE (e Θ) S (e Λ) (e (power (Vs κ))))

include hE

/-- The definition of the extender, with an arbitrary code. -/
theorem mem_E {X a : K} (hX : X ⊆ Vs κ) {y : H} (hy : y ∈ Rl H) (ha : app (prt S 2) (pv S (e Λ) y) = e a) :
    a ∈ app E X ↔ Large (e Θ) S (e Λ) (tvS (e Θ) S (e Λ) y (e X)) := by
  rw [← e.mem_iff, e.map_app, hE, exE, app_lam (e.mem_iff.2 (mem_power.2 hX)), mem_sep, mem_repl]
  constructor
  · rintro ⟨-, y', hy', h1, h2⟩
    exact h.large_congr hy' hy (h1.symm.trans ha.symm) h2
  · intro h1
    obtain ⟨α, hα, h2, -⟩ := h.exists_eq_code hy
    exact ⟨⟨_, e.mem_iff.2 hα, by rw [← ha, h2]⟩, y, hy, ha.symm, h1⟩

/-- **The extender on definable sets.** Let `X ⊆ V_κ` be defined by a relation `R` on `V_Θ` that reflects. Then `E(X)` consists of the elements of `V_Λ` with this relation. -/
theorem mem_E_iff {X a : K} (hX : X ⊆ Vs κ) {R : H → Prop} (hR : Dl (e Θ) S (fun _ : Fin 1 → H => True) fun c => R (c 0)) (h1 : ∀ u, u ∈ Vs κ → (u ∈ X ↔ R (e u)))
    (ha : a ∈ Vs Λ) : a ∈ app E X ↔ R (e a) := by
  have D := h.dat
  obtain ⟨y, hy, h2⟩ := h.exists_code ha
  rw [h.mem_E hE hX hy h2]
  have h3 : ∀ d, d ∈ kp (e Θ) S → (d ∈ tvS (e Θ) S (e Λ) y (e X) ↔ R (tvl (e Θ) S (e Λ) y d)) := fun d hd => by
    obtain ⟨α, -, -, h4, h5⟩ := h.exists_eq_tvl hy hd
    rw [mem_tvS, h4, e.mem_iff, h1 _ h5, and_iff_right hd]
  constructor
  · intro h4
    by_contra h5
    exact h4.not_compl D h.mem_Θ' (large_of_ae D h.mem_Θ' ((h.ae (m := 1) (R := fun c => ¬ R (c 0)) hR.2 (y := ![y]) (fun i => by fin_cases i; exact hy)
      (by change ¬ R (app (prt S 2) (pv S (e Λ) y)); rwa [h2])).mono fun d hd h6 => mem_sdiff.2 ⟨hd, fun h7 => h6 ((h3 d hd).1 h7)⟩))
  · intro h4
    exact large_of_ae D h.mem_Θ' ((h.ae (m := 1) (R := fun c => R (c 0)) hR.1 (y := ![y]) (fun i => by fin_cases i; exact hy)
      (by change R (app (prt S 2) (pv S (e Λ) y)); rwa [h2])).mono fun d hd h6 => (h3 d hd).2 h6)

omit h in
theorem isFn_E : IsFn E (power (Vs κ)) := e.isFn_iff.1 (by rw [hE]; exact isFn_lam _)

theorem E_sub {X a : K} (hX : X ⊆ Vs κ) (ha : a ∈ app E X) : a ∈ Vs Λ := by
  rw [← e.mem_iff, e.map_app, hE, exE, app_lam (e.mem_iff.2 (mem_power.2 hX)), mem_sep] at ha
  obtain ⟨-, y, hy, h1, -⟩ := ha
  obtain ⟨α, -, -, h2, h3⟩ := h.exists_eq_code hy
  rw [h2, e.eq_iff] at h1
  exact h1 ▸ h3

theorem E_full {a : K} (ha : a ∈ Vs Λ) : a ∈ app E (Vs κ) :=
  (h.mem_E_iff hE (Subset.refl _) (R := fun c => c = c) (.eq h.dat (.var h.dat 0) (.var h.dat 0)) (fun _ hu => iff_of_true hu rfl) ha).2 rfl

theorem extFun : ExtFun (Vs Θ) E (power (Vs κ)) (Vs Λ) :=
  ⟨power (Vs Λ), power_mem_Vs h.isLim (Vs_mem_Vs h.isLim h.mem_Θ), (isFn_E hE).isFunc fun _ hX => mem_power.2 fun _ ha => h.E_sub hE (mem_power.1 hX) ha,
    fun _ hY _ ha => mem_power.1 hY _ ha⟩

theorem extMem : ExtMem omega E (power (Vs κ)) (Vs κ) (Vs Λ) := fun i hi j hj Y hY hY' a ha => by
  have D := h.dat
  have hω : ∀ {i : K}, i ∈ (omega : K) → i ∈ Vs κ := fun hi => ord_mem_Vs h.limκ (h.limκ.1.trans hi (mem_clT.1 h.kap_clu).2.2.1)
  rw [h.mem_E_iff hE (mem_power.1 hY) (R := fun c => app c (e i) ∈ app c (e j))
    (.mem D (.app D (.var D 0) (h.fn_const (hω hi))) (.app D (.var D 0) (h.fn_const (hω hj)))) (fun u hu => by rw [hY' u hu, ← e.map_app, ← e.map_app, e.mem_iff]) ha,
    ← e.map_app, ← e.map_app, e.mem_iff]

theorem extEq : ExtEq omega E (power (Vs κ)) (Vs κ) (Vs Λ) := fun i hi j hj Y hY hY' a ha => by
  have D := h.dat
  have hω : ∀ {i : K}, i ∈ (omega : K) → i ∈ Vs κ := fun hi => ord_mem_Vs h.limκ (h.limκ.1.trans hi (mem_clT.1 h.kap_clu).2.2.1)
  have hv : ∀ {B u : K}, app u i ∈ B → (ValEq B u i j ↔ app u i = app u j) := fun hB => ⟨fun ⟨v, _, h1, h2⟩ => h1.symm.trans h2, fun h1 => ⟨_, hB, rfl, h1⟩⟩
  rw [h.mem_E_iff hE (mem_power.1 hY) (R := fun c => app c (e i) = app c (e j))
    (.eq D (.app D (.var D 0) (h.fn_const (hω hi))) (.app D (.var D 0) (h.fn_const (hω hj)))) (fun u hu => by
      rw [hY' u hu, ← e.map_app, ← e.map_app, e.eq_iff, hv (app_mem_Vs h.limκ hu)]) ha,
    ← e.map_app, ← e.map_app, e.eq_iff, hv (app_mem_Vs h.limΛ ha)]

theorem extNest : ExtNest omega E (power (Vs κ)) (Vs κ) (Vs Λ) := fun i hi z hz j hj Y hY hY' a ha => by
  have D := h.dat
  have hω : ∀ {i : K}, i ∈ (omega : K) → i ∈ Vs κ := fun hi => ord_mem_Vs h.limκ (h.limκ.1.trans hi (mem_clT.1 h.kap_clu).2.2.1)
  have hv : ∀ {δ u : K}, IsLim δ → u ∈ Vs δ → (ValNest (Vs δ) u i z j ↔ app (app u z) i = app u j) := fun hδ hu =>
    ⟨fun ⟨v, _, h1, w, _, h2, h3⟩ => by rw [← h1, ← h2, h3], fun h1 => ⟨_, app_mem_Vs hδ hu, rfl, _, app_mem_Vs hδ (app_mem_Vs hδ hu), rfl, h1⟩⟩
  rw [h.mem_E_iff hE (mem_power.1 hY) (R := fun c => app (app c (e z)) (e i) = app c (e j))
    (.eq D (.app D (.app D (.var D 0) (h.fn_const (hω hz))) (h.fn_const (hω hi))) (.app D (.var D 0) (h.fn_const (hω hj)))) (fun u hu => by
      rw [hY' u hu, ← e.map_app, ← e.map_app, ← e.map_app, e.eq_iff, hv h.limκ hu]) ha,
    ← e.map_app, ← e.map_app, ← e.map_app, e.eq_iff, hv h.limΛ ha]

theorem extPt : ExtPt E (power (Vs κ)) (Vs κ) (Vs Λ) := fun b hb Y hY hY' a ha => by
  have D := h.dat
  rw [h.mem_E_iff hE (mem_power.1 hY) (R := fun c => c = e b) (.eq D (.var D 0) (h.fn_const hb)) (fun u hu => by rw [hY' u hu, e.eq_iff]) ha, e.eq_iff]

theorem extTr : ExtTr E (power (Vs κ)) (Vs κ) (Vs Λ) := fun Y hY hY' a ha => by
  have D := h.dat
  have h1 : ∀ u : K, (∀ x, x ∈ u → ∀ y, y ∈ x → y ∈ u) ↔ IsTrans u := fun u => Iff.rfl
  rw [h.mem_E_iff hE (mem_power.1 hY) (R := fun c => IsTrans c) (Dl.of_d0 D (P := fun _ c => ∀ x, x ∈ c 0 → ∀ y, y ∈ x → y ∈ c 0) (by prove_d0)) (fun u hu => by
    rw [hY' u hu, h1, e.isTrans_iff]) ha, h1, e.isTrans_iff]

variable (hd : ∀ X, X ⊆ Vs κ → ∀ y, y ∈ Rl H → Dich (e Θ) S (e Λ) (tvS (e Θ) S (e Λ) y (e X)))

include hd

theorem extCompl : ExtCompl E (power (Vs κ)) (Vs κ) (Vs Λ) := fun X hX Y hY hXY a ha => by
  have D := h.dat
  obtain ⟨y, hy, h1⟩ := h.exists_code ha
  have h2 : ∀ d, d ∈ kp (e Θ) S → (d ∈ tvS (e Θ) S (e Λ) y (e Y) ↔ d ∉ tvS (e Θ) S (e Λ) y (e X)) := fun d hd => by
    obtain ⟨α, -, -, h4, h5⟩ := h.exists_eq_tvl hy hd
    rw [mem_tvS, mem_tvS, h4, e.mem_iff, e.mem_iff, hXY _ h5, and_iff_right hd, and_iff_right hd]
  rw [h.mem_E hE (mem_power.1 hX) hy h1, h.mem_E hE (mem_power.1 hY) hy h1]
  constructor
  · exact fun h3 h4 => h4.not_compl D h.mem_Θ' (h3.mono D h.mem_Θ' fun d hd h5 => mem_sdiff.2 ⟨hd, (h2 d hd).1 h5⟩)
  · exact fun h3 => ((hd X (mem_power.1 hX) y hy).resolve_left h3).mono D h.mem_Θ' fun d hd h5 => (h2 d hd).2 (mem_sdiff.1 h5).2

theorem extInter : ExtInter (Vs Θ) omega E (power (Vs κ)) (Vs κ) (Vs Λ) := fun F _ hF Y hY hY' a ha h1 => by
  have D := h.dat
  obtain ⟨y, hy, h2⟩ := h.exists_code ha
  rw [h.mem_E hE (mem_power.1 hY) hy h2]
  refine (hd Y (mem_power.1 hY) y hy).resolve_right fun h3 => ?_
  let T : H := lam omega fun k => sep (kp (e Θ) S) fun d => (k = ∅ → d ∉ tvS (e Θ) S (e Λ) y (e Y)) ∧ ∀ i, i ∈ (omega : H) → k = succ i → tvl (e Θ) S (e Λ) y d ∈ app (e F) i
  have hT : ∀ {k d}, k ∈ (omega : H) → (d ∈ app T k ↔ d ∈ kp (e Θ) S ∧ (k = ∅ → d ∉ tvS (e Θ) S (e Λ) y (e Y)) ∧
      ∀ i, i ∈ (omega : H) → k = succ i → tvl (e Θ) S (e Λ) y d ∈ app (e F) i) := fun hk => by rw [app_lam hk]; exact mem_sep
  obtain ⟨z, hz⟩ := exists_legal D h.mem_Θ'
  obtain ⟨d, hdκ, -, h4⟩ := Large.exists_nat D h.mem_Θ' (T := T) (fun k hk => by
    rcases omega_cases hk with rfl | ⟨i, hi, rfl⟩
    · exact h3.mono D h.mem_Θ' fun d hd h5 => (hT hk).2 ⟨hd, fun _ => (mem_sdiff.1 h5).2, fun i _ h6 => (succ_ne_empty i h6.symm).elim⟩
    · rw [← e.map_omega] at hi
      obtain ⟨j, hj, rfl⟩ := e.mem_map.1 hi
      obtain ⟨X, hX, hXF, h5⟩ := h1 j hj
      refine ((h.mem_E hE (mem_power.1 hX) hy h2).1 h5).mono D h.mem_Θ' fun d hd h6 => (hT hk).2 ⟨hd, fun h7 => (succ_ne_empty _ h7).elim, fun i _ h7 => ?_⟩
      rw [← succ_inj h7, ← e.map_app, ← hXF]
      exact (mem_tvS.1 h6).2) (P := fun _ => True) ⟨z, hz, fun _ _ _ => trivial⟩
  obtain ⟨α, -, -, h5, h6⟩ := h.exists_eq_tvl hy hdκ
  refine ((hT empty_mem_omega).1 (h4 ∅ empty_mem_omega)).2.1 rfl (mem_tvS.2 ⟨hdκ, ?_⟩)
  rw [h5, e.mem_iff]
  refine hY' _ h6 fun i hi => ?_
  have hi' : e i ∈ (omega : H) := by rw [← e.map_omega]; exact e.mem_iff.2 hi
  have h7 := ((hT (succ_mem_omega hi')).1 (h4 _ (succ_mem_omega hi'))).2.2 _ hi' rfl
  rwa [h5, ← e.map_app, e.mem_iff] at h7

omit hd in
theorem extProj : ExtProj omega E (power (Vs κ)) (Vs κ) (Vs Λ) := fun i hi X hX Y hY hXY a ha => by
  have D := h.dat
  have hω : ∀ {i : K}, i ∈ (omega : K) → i ∈ Vs κ := fun hi => ord_mem_Vs h.limκ (h.limκ.1.trans hi (mem_clT.1 h.kap_clu).2.2.1)
  obtain ⟨y, hy, h1⟩ := h.exists_code ha
  obtain ⟨y₁, hy₁, h2⟩ := h.exists_code (app_mem_Vs h.limΛ ha (x := i))
  have h3 := h.ae (m := 2) (R := fun c => app (c 0) (e i) = c 1) (.of_dl (.eq D (.app D (.var D 0) (h.fn_const (hω hi))) (.var D 1))) (y := ![y, y₁])
    (by intro i; fin_cases i <;> assumption) (by change app (app (prt S 2) (pv S (e Λ) y)) (e i) = app (prt S 2) (pv S (e Λ) y₁); rw [h1, h2, e.map_app])
  have h4 : ∀ d, d ∈ kp (e Θ) S → app (tvl (e Θ) S (e Λ) y d) (e i) = tvl (e Θ) S (e Λ) y₁ d → (d ∈ tvS (e Θ) S (e Λ) y (e Y) ↔ d ∈ tvS (e Θ) S (e Λ) y₁ (e X)) :=
    fun d hd h5 => by
      obtain ⟨α, -, -, h6, h7⟩ := h.exists_eq_tvl hy hd
      rw [mem_tvS, mem_tvS, ← h5, h6, ← e.map_app, e.mem_iff, e.mem_iff, hXY _ h7, and_iff_right hd, and_iff_right hd]
      exact ⟨fun ⟨v, hv, h8⟩ => h8 ▸ hv, fun h8 => ⟨_, h8, rfl⟩⟩
  rw [h.mem_E hE (mem_power.1 hY) hy h1, h.mem_E hE (mem_power.1 hX) hy₁ h2]
  exact ⟨fun h5 => h5.of_ae D h.mem_Θ' h3 fun d hd h6 h7 => (h4 d hd h7).1 h6, fun h5 => h5.of_ae D h.mem_Θ' h3 fun d hd h6 h7 => (h4 d hd h7).2 h6⟩

omit hd in
/-- The axiom of normality, from the instance of strong normality for each function on `V_κ`: if `g(a(0)) ⊆ a(1)` in the sense of the extender, then some real `y₁` is at `d` a code of
`g(u(0))`, for a large set of `d`, where `u` is the element with a code of `a` at `d`. -/
theorem extNorm (hn : ∀ g, IsFunc g (Vs κ) (Vs κ) → ∀ Y, Y ⊆ Vs κ → (∀ u, u ∈ Vs κ → (u ∈ Y ↔ app g (app u ∅) ⊆ app u (succ ∅))) → ∀ a, a ∈ Vs Λ → a ∈ app E Y →
    ∃ y y₁, y ∈ Rl H ∧ y₁ ∈ Rl H ∧ app (prt S 2) (pv S (e Λ) y) = e a ∧
      Large (e Θ) S (e Λ) (sep (kp (e Θ) S) fun d => tvl (e Θ) S (e Λ) y₁ d = app (e g) (app (tvl (e Θ) S (e Λ) y d) ∅))) :
    ExtNorm (Vs Θ) ∅ (succ ∅) E (power (Vs κ)) (Vs κ) (Vs Λ) := fun g _ hg Y hY hY' a ha ha' => by
  have D := h.dat
  have hω : ∀ {i : K}, i ∈ (omega : K) → i ∈ Vs κ := fun hi => ord_mem_Vs h.limκ (h.limκ.1.trans hi (mem_clT.1 h.kap_clu).2.2.1)
  have h0 : (∅ : K) ∈ omega := empty_mem_omega
  have h1 : succ (∅ : K) ∈ omega := succ_mem_omega h0
  obtain ⟨y, y₁, hy, hy₁, h2, h3⟩ := hn g hg Y (mem_power.1 hY) (fun u hu => by
    rw [hY' u hu]
    refine ⟨fun ⟨v, _, h2, h3⟩ t ht => ?_, fun h2 => ⟨_, app_mem_Vs h.limκ hu, rfl, fun t _ ht => h2 t ht⟩⟩
    subst h2
    exact h3 t (isTrans_Vs h.limκ.1 _ (hg.app_mem (app_mem_Vs h.limκ hu)) _ ht) ht) a ha ha'
  obtain ⟨α, hα, -, h4, h5⟩ := h.exists_eq_code hy₁
  have hp : tw (app a ∅) (app t α) ∈ Vs Λ := isTrans_mem_Vs h.limΛ (isFunc_tw (mem_upair.2 (.inl rfl)) (mem_upair.2 (.inr rfl))).1
    (prod_mem_Vs h.limΛ (ord_mem_Vs h.limΛ (mem_clT.1 h.clu).2.2.1) (upair_mem_Vs h.limΛ (app_mem_Vs h.limΛ ha) h5))
  obtain ⟨y₂, hy₂, h6⟩ := h.exists_code hp
  refine ⟨_, hp, ⟨_, app_mem_Vs h.limΛ hp, rfl, app_tw_zero _ _⟩, fun Z hZ hZ' => (h.mem_E hE (mem_power.1 hZ) hy₂ h6).2 ?_⟩
  have h7 := h.ae (m := 3) (R := fun c => app (c 0) (e ∅) = app (c 1) (e ∅) ∧ app (c 0) (e (succ ∅)) = c 2)
    (.of_dl (.and D (.eq D (.app D (.var D 0) (h.fn_const (hω h0))) (.app D (.var D 1) (h.fn_const (hω h0)))) (.eq D (.app D (.var D 0) (h.fn_const (hω h1))) (.var D 2))))
    (y := ![y₂, y, y₁]) (by intro i; fin_cases i <;> assumption) (by
      change app (app (prt S 2) (pv S (e Λ) y₂)) (e ∅) = app (app (prt S 2) (pv S (e Λ) y)) (e ∅) ∧ app (app (prt S 2) (pv S (e Λ) y₂)) (e (succ ∅)) = app (prt S 2) (pv S (e Λ) y₁)
      rw [h6, h2, h4, ← e.map_app, ← e.map_app, ← e.map_app, app_tw_zero, app_tw_one]; exact ⟨rfl, rfl⟩)
  refine h3.of_ae D h.mem_Θ' h7 fun d hd h8 h9 => ?_
  obtain ⟨-, h8⟩ := (mem_sep).1 h8
  obtain ⟨h9, h10⟩ : app (tvl (e Θ) S (e Λ) y₂ d) (e ∅) = app (tvl (e Θ) S (e Λ) y d) (e ∅) ∧ app (tvl (e Θ) S (e Λ) y₂ d) (e (succ ∅)) = tvl (e Θ) S (e Λ) y₁ d := h9
  obtain ⟨β, -, -, h11, h12⟩ := h.exists_eq_tvl hy₂ hd
  rw [mem_tvS, h11, e.mem_iff, hZ' _ h12]
  refine ⟨hd, _, app_mem_Vs h.limκ h12, rfl, _, hg.app_mem (app_mem_Vs h.limκ h12), rfl, ?_⟩
  rw [← e.eq_iff, e.map_app g, e.map_app _ ∅, e.map_app _ (succ ∅), ← h11, h10, h8, h9, e.map_empty]

/-- **The extender.** Suppose that the dichotomy holds for the sets of the `d` such that a given real is at `d` a code of an element of a given `X ⊆ V_κ` in `K`, and that the
instances of strong normality in `extNorm` hold. Then `E` is an extender in `K`, on `V_κ` and with the support `V_Λ`. -/
theorem isExtender_E (hn : ∀ g, IsFunc g (Vs κ) (Vs κ) → ∀ Y, Y ⊆ Vs κ → (∀ u, u ∈ Vs κ → (u ∈ Y ↔ app g (app u ∅) ⊆ app u (succ ∅))) → ∀ a, a ∈ Vs Λ → a ∈ app E Y →
    ∃ y y₁, y ∈ Rl H ∧ y₁ ∈ Rl H ∧ app (prt S 2) (pv S (e Λ) y) = e a ∧
      Large (e Θ) S (e Λ) (sep (kp (e Θ) S) fun d => tvl (e Θ) S (e Λ) y₁ d = app (e g) (app (tvl (e Θ) S (e Λ) y d) ∅))) :
    IsExtender (Vs Θ) E (power (Vs κ)) (Vs κ) (Vs Λ) :=
  ⟨h.extFun hE, fun _ hX u hu => mem_power.1 hX u hu, fun _ ha => h.E_full hE ha, h.extCompl hE hd, h.extInter hE hd, h.extProj hE, h.extMem hE, h.extEq hE, h.extNest hE,
    h.extPt hE, h.extNorm hE hn, h.extTr hE⟩

omit hd in
/-- The extender agrees with `A` on `V_Λ`. -/
theorem mem_E_inter {a : K} (ha : a ∈ Vs Λ) : a ∈ app E (A ∩ Vs κ) ↔ a ∈ A := by
  have D := h.dat
  rw [h.mem_E_iff hE (fun _ hu => (mem_inter.1 hu).2) (R := fun c => c ∈ prt S 3) (.tag D _ (.var D 0)) (fun u hu => by
    rw [h.tag_A, e.mem_iff, mem_inter, and_iff_left hu]) ha, h.tag_A, e.mem_iff]

omit hE hd

/-- The least ordinal with the code `r` is `x^d` when all codes `cf r b` give this ordinal. -/
theorem vlR_eq {r a x : H} (ha : IsOrd a) (hx : x ∈ a) (h1 : ∀ b, b ∈ prt S 1 → pv S a (cf r b) = x) : vlR S r a = x := SetModel.ext fun z => by
  obtain ⟨b, hb⟩ := h.dat.base
  rw [mem_vlR]
  exact ⟨fun h2 => h1 b hb ▸ h2.2 b hb, fun h2 => ⟨ha.trans h2 hx, fun b hb => (h1 b hb).symm ▸ h2⟩⟩

variable {r : H} (hr : r ∈ Rl H) {α : K} (hα : α ∈ Λ) (hrα : ∀ b, b ∈ prt S 1 → pv S (e Λ) (cf r b) = e α)

include hr hα hrα

/-- The ordinal with the code `r` at `d` agrees with the one that is given by each element of the base, for almost all `d`. -/
theorem ae_vlR {b : H} (hb : b ∈ prt S 1) : Ae (e Θ) S (e Λ) fun d => vlR S r (Ff (e Θ) S d) = yv (e Θ) S (e Λ) (cf r b) d := by
  have D := h.dat
  have hbR := D.base_sub b hb
  have hrb := cf_mem hr hbR
  refine (ae_of_sg D h.mem_Θ' (R := fun a _ => vlR S r a = pv S a (cf r b)) (.of_dl (.eq D ?_ (.pv D (.var D 0) (.real D hrb) fun _ _ h => ⟨h.1, hrb⟩))) ?_).mono
    fun d hd h1 => by rw [Fl_of_mem hd] at h1; rw [h1, yv_of_mem hd]
  · exact Fn.sep D (R := fun c x => ∀ b, b ∈ prt S 1 → x ∈ pv S (c 0) (cf r b)) (.var D 0) (fun _ _ h => D.sizeLt h.1) (fun c => by prove_def)
      (.ball D (.base D) (fun _ _ _ => base_small D) (.mem D (.var D 2) (.pv D (.var D 0) (.cf D (.real D hr) (.var D 3) fun _ _ h => ⟨hr, D.base_sub _ h.2⟩)
        fun _ _ h => ⟨h.1.1.1, cf_mem hr (D.base_sub _ h.2)⟩)))
  · rw [hrα b hb]
    exact h.vlR_eq (e.isOrd_iff.2 h.limΛ.1) (e.mem_iff.2 hα) hrα

variable {g : K} (hg : IsFunc g (Vs κ) (Vs κ))

include hg

omit hα hrα in
/-- The function `gnm` from `κ` to `κ`. -/
theorem app_gnm {d : H} (hd : d ∈ kp (e Θ) S) : ∃ u, u ∈ Vs κ ∧ app (prt S 2) (vlR S r (Ff (e Θ) S d)) = e u ∧
    app (gnm (e Θ) S r (e g)) d = lst (fun β => app (prt S 2) β = e (app g (app u ∅))) ∧ app (gnm (e Θ) S r (e g)) d ∈ kp (e Θ) S ∧
    app (prt S 2) (app (gnm (e Θ) S r (e g)) d) = e (app g (app u ∅)) := by
  have D := h.dat
  obtain ⟨b, hb⟩ := D.base
  have hrb := cf_mem hr (D.base_sub b hb)
  have hκO : IsOrd (e κ) := e.isOrd_iff.2 h.limκ.1
  have h1 := Ff_mem_kp D hd
  rw [← h.kap] at h1
  have hFO := hκO.mem h1
  have h2 : vlR S r (Ff (e Θ) S d) ∈ e κ := by
    have h3 : ∀ b, b ∈ prt S 1 → pv S (Ff (e Θ) S d) (cf r b) ∈ e κ := fun b hb => by
      obtain ⟨β, hβ, h4, -⟩ := h.exists_eq_tvl (cf_mem hr (D.base_sub b hb)) hd
      rw [yv_of_mem hd] at h4
      exact h4 ▸ e.mem_iff.2 hβ
    refine IsOrd.mem_of_subset_of_mem ⟨fun x hx z hz => ?_, fun x hx => (hFO.mem (mem_vlR.1 hx).1).1⟩ hκO (fun z hz => (mem_vlR.1 hz).2 b hb) (h3 b hb)
    exact mem_vlR.2 ⟨hFO.trans hz (mem_vlR.1 hx).1, fun b hb => (hκO.mem (h3 b hb)).trans hz ((mem_vlR.1 hx).2 b hb)⟩
  obtain ⟨β, hβ, h4⟩ := e.mem_map.1 h2
  have h5 := mem_clT.1 h.kap_clu
  have hu := h5.2.2.2.1 β hβ
  have h6 : app (prt S 2) (vlR S r (Ff (e Θ) S d)) = e (app t β) := by rw [h4, h.tag_t, ← e.map_app]
  have h7 : app (gnm (e Θ) S r (e g)) d = lst (fun x => app (prt S 2) x = e (app g (app (app t β) ∅))) := by
    rw [gnm, app_lam hd, h6]
    simp only [e.map_app, e.map_empty]
  obtain ⟨γ, hγ, h8⟩ := h5.2.2.2.2 _ (hg.app_mem (app_mem_Vs h.limκ hu (x := ∅)))
  have h9 := lst_spec (P := fun x => app (prt S 2) x = e (app g (app (app t β) ∅))) (hκO.mem (e.mem_iff.2 hγ)) (by rw [h.tag_t, ← e.map_app, h8])
  refine ⟨_, hu, h6, h7, ?_, h7 ▸ h9.2.1⟩
  rw [h7, ← h.kap]
  refine ((hκO.mem (e.mem_iff.2 hγ)).mem_or_subset h9.1).elim (fun h10 => ?_) fun h10 => h9.1.mem_of_subset_of_mem hκO h10 (e.mem_iff.2 hγ)
  exact (h9.2.2 _ h10 (by rw [h.tag_t, ← e.map_app, h8])).elim

omit hα hrα in
theorem isFunc_gnm : IsFunc (gnm (e Θ) S r (e g)) (kp (e Θ) S) (kp (e Θ) S) := (isFn_lam _).isFunc fun _ hd =>
  let ⟨_, _, _, _, h1, _⟩ := h.app_gnm hr hg hd; h1

/-- The values of `gnm` are below `F d` on a large set, if `g(a(0)) ⊆ a(1)` in the sense of the extender. -/
theorem large_gnm {Y : K} (hY : ∀ u, u ∈ Vs κ → (u ∈ Y ↔ app g (app u ∅) ⊆ app u (succ ∅))) {b : H} (hb : b ∈ prt S 1)
    (h1 : Large (e Θ) S (e Λ) (tvS (e Θ) S (e Λ) (cf r b) (e Y))) :
    Large (e Θ) S (e Λ) (sep (kp (e Θ) S) fun d => app (gnm (e Θ) S r (e g)) d ∈ Ff (e Θ) S d) := by
  have D := h.dat
  have hrb := cf_mem hr (D.base_sub b hb)
  have h2 : Ae (e Θ) S (e Λ) fun d => Ff (e Θ) S d ∈ prt S 4 :=
    ae_Ff D h.mem_Θ' (R := fun a _ => a ∈ prt S 4) (.of_dl (.tag D _ (.var D 0))) (h.tag_C ▸ e.mem_iff.2 h.clu)
  refine h1.of_ae D h.mem_Θ' ((h.ae_vlR hr hα hrα hb).and D h.mem_Θ' h2) fun d hd h3 h4 => (mem_sep).2 ⟨hd, ?_⟩
  obtain ⟨h4, h5⟩ := h4
  obtain ⟨u, hu, h6, h7, -⟩ := h.app_gnm hr hg hd
  rw [h.tag_C] at h5
  obtain ⟨γ, hγ, h8⟩ := e.mem_map.1 h5
  have h9 := mem_clT.1 hγ
  obtain ⟨-, h10⟩ := mem_tvS.1 h3
  rw [tvl, ← h4, h6, e.mem_iff, hY u hu] at h10
  have h11 : yv (e Θ) S (e Λ) (cf r b) d ∈ e γ := by
    rw [yv_of_mem hd, h8]
    exact D.maps _ (e.mem_iff.2 h9.1) (fun h0 => notMem_empty _ (h0 ▸ e.mem_iff.2 (empty_mem_lim h9.2.1))) _ hrb
  obtain ⟨β, hβ, h12⟩ := e.mem_map.1 h11
  have h13 : u ∈ Vs γ := by
    rw [h4, h12, h.tag_t, ← e.map_app, e.eq_iff] at h6
    exact h6 ▸ h9.2.2.2.1 β hβ
  obtain ⟨δ, hδ, h14⟩ := h9.2.2.2.2 _ (isTrans_mem_Vs h9.2.1 h10 (app_mem_Vs h9.2.1 h13))
  have hγO : IsOrd (e γ) := e.isOrd_iff.2 h9.2.1.1
  have h15 : app (prt S 2) (e δ) = e (app g (app u ∅)) := by rw [h.tag_t, ← e.map_app, h14]
  have h16 := lst_spec (P := fun x => app (prt S 2) x = e (app g (app u ∅))) (hγO.mem (e.mem_iff.2 hδ)) h15
  rw [h7, h8]
  exact ((hγO.mem (e.mem_iff.2 hδ)).mem_or_subset h16.1).elim (fun h17 => (h16.2.2 _ h17 h15).elim) fun h17 => h16.1.mem_of_subset_of_mem hγO h17 (e.mem_iff.2 hδ)

/-- A real that gives the function `gnm` on a large set gives the elements `g(u(0))`. -/
theorem large_of_snEq {b y₁ : H} (hb : b ∈ prt S 1) (h1 : Large (e Θ) S (e Λ) (snEq (e Θ) S (gnm (e Θ) S r (e g)) y₁)) :
    Large (e Θ) S (e Λ) (sep (kp (e Θ) S) fun d => tvl (e Θ) S (e Λ) y₁ d = app (e g) (app (tvl (e Θ) S (e Λ) (cf r b) d) ∅)) := by
  refine h1.of_ae h.dat h.mem_Θ' (h.ae_vlR hr hα hrα hb) fun d hd h2 h3 => (mem_sep).2 ⟨hd, ?_⟩
  obtain ⟨u, -, h4, -, -, h5⟩ := h.app_gnm hr hg hd
  rw [tvl, yv_of_mem hd, ← (mem_snEq.1 h2).2, h5, tvl, ← h3, h4, e.map_app, e.map_app, e.map_empty]

end ExtDat

/-! ### The families for the degrees -/

section Families

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Y p d a l : V}

/-- The first function in `K_p` from `Θ_d` onto the sets of `K_p` of rank below `Θ_d`. -/
noncomputable def tD (Y p d : V) : V := pick (opair Y p) fun g => relP (HD (opair Y p)) (fun _ (c : Fin 2 → _) => IsOnto (c 0) (c 1) (Vs (c 1))) ![g, ThD Y d]

/-- The set `clT Θ_d t_d` of `K_p`. -/
noncomputable def clD (Y p d : V) : V := relT (HD (opair Y p)) (fun _ (c : Fin 2 → _) => clT (c 0) (c 1)) ![ThD Y d, tD Y p d]

/-- The structure `S_d` of `H_d` with the predicate `a`. -/
noncomputable def stD (Y p d a : V) : V :=
  relT (HY Y d) (fun _ (c : Fin 5 → _) => str (c 0) (c 1) (c 2) (c 3) (c 4)) ![srjD Y d, d, tD Y p d, a, clD Y p d]

/-- The ordinal `κ_d` of the reflection function of `S_d`. -/
noncomputable def kpD (Y p d a : V) : V := relT (HY Y d) (fun _ (c : Fin 2 → _) => kp (c 0) (c 1)) ![ThD Y d, stD Y p d a]

/-- The subsets of `V_κ` in `K_p`, for `κ = κ_d`. -/
noncomputable def pwD (Y p d a : V) : V := relT (HD (opair Y p)) (fun _ (c : Fin 1 → _) => power (Vs (c 0))) ![kpD Y p d a]

/-- The extender `E_d` with the support `V_l`. -/
noncomputable def exD (Y p d a l : V) : V :=
  relT (HY Y d) (fun _ (c : Fin 4 → _) => exE (c 0) (c 1) (c 2) (c 3)) ![ThD Y d, stD Y p d a, l, pwD Y p d a]

section Def

variable {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} {g₁ g₂ g₃ g₄ g₅ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defn] protected theorem DT.tD (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => tD (f₁ c) (f₂ c) (f₃ c) :=
  .pick (by prove_def) (.relP_HD (by prove_up) (by prove_def) (by prove_def))

@[defnu] protected theorem UT.tD (h₁ : UT g₁) (h₂ : UT g₂) (h₃ : UT g₃) : UT fun A c => tD (g₁ A c) (g₂ A c) (g₃ A c) := by unfold SetModel.tD; prove_up

@[defn] protected theorem DT.clD (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => clD (f₁ c) (f₂ c) (f₃ c) :=
  .relT_HD (by prove_up) (by prove_def) (by prove_def)

@[defnu] protected theorem UT.clD (h₁ : UT g₁) (h₂ : UT g₂) (h₃ : UT g₃) : UT fun A c => clD (g₁ A c) (g₂ A c) (g₃ A c) := by unfold SetModel.clD; prove_up

@[defn] protected theorem DT.stD (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => stD (f₁ c) (f₂ c) (f₃ c) (f₄ c) :=
  .relT_HY (by prove_up) (by prove_def) (by prove_def) (by prove_def)

@[defnu] protected theorem UT.stD (h₁ : UT g₁) (h₂ : UT g₂) (h₃ : UT g₃) (h₄ : UT g₄) : UT fun A c => stD (g₁ A c) (g₂ A c) (g₃ A c) (g₄ A c) := by
  unfold SetModel.stD; prove_up

@[defn] protected theorem DT.kpD (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => kpD (f₁ c) (f₂ c) (f₃ c) (f₄ c) :=
  .relT_HY (by prove_up) (by prove_def) (by prove_def) (by prove_def)

@[defnu] protected theorem UT.kpD (h₁ : UT g₁) (h₂ : UT g₂) (h₃ : UT g₃) (h₄ : UT g₄) : UT fun A c => kpD (g₁ A c) (g₂ A c) (g₃ A c) (g₄ A c) := by
  unfold SetModel.kpD; prove_up

@[defn] protected theorem DT.pwD (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => pwD (f₁ c) (f₂ c) (f₃ c) (f₄ c) :=
  .relT_HD (by prove_up) (by prove_def) (by prove_def)

@[defnu] protected theorem UT.pwD (h₁ : UT g₁) (h₂ : UT g₂) (h₃ : UT g₃) (h₄ : UT g₄) : UT fun A c => pwD (g₁ A c) (g₂ A c) (g₃ A c) (g₄ A c) := by
  unfold SetModel.pwD; prove_up

@[defn] protected theorem DT.exD (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) : DT fun c => exD (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) :=
  .relT_HY (by prove_up) (by prove_def) (by prove_def) (by prove_def)

@[defnu] protected theorem UT.exD (h₁ : UT g₁) (h₂ : UT g₂) (h₃ : UT g₃) (h₄ : UT g₄) (h₅ : UT g₅) :
    UT fun A c => exD (g₁ A c) (g₂ A c) (g₃ A c) (g₄ A c) (g₅ A c) := by unfold SetModel.exD; prove_up

end Def

/-- The structure `str` with the surjections `srjD Y d` and the base `d` is as required for the reflection function in `H_d`. -/
theorem dat_str (hd : d ∈ 𝔻 Y) (T A C : classSub (HY Y d)) :
    Dat (⟨ThD Y d, HY.ThD Y d⟩ : classSub (HY Y d)) (str ⟨srjD Y d, HY.srjD hd⟩ ⟨d, HY.degree hd⟩ T A C) := by
  let e := HY.emb Y d
  have hΘ : (⟨ThD Y d, HY.ThD Y d⟩ : classSub (HY Y d)) = sR _ := Subtype.ext (ThD_eq Y d)
  have hR : e (Rl (classSub (HY Y d))) = Rd Y d := coe_Rl_HY Y d
  have hR' : ∀ {x : classSub (HY Y d)}, x ∈ Rl _ ↔ (x : V) ∈ Rd Y d := fun {x} => by rw [← hR]; exact e.mem_iff.symm
  obtain ⟨h1, h2, -⟩ := prt_str (⟨srjD Y d, HY.srjD hd⟩ : classSub (HY Y d)) ⟨d, HY.degree hd⟩ T A C
  have hc : SmallCard (⟨ThD Y d, HY.ThD Y d⟩ : classSub (HY Y d)) := by rw [hΘ]; exact smallCard_sR
  have hv : ∀ {α x : classSub (HY Y d)}, (α : V) ∈ ThD Y d → x ∈ Rl _ →
      ((pv (str ⟨srjD Y d, HY.srjD hd⟩ ⟨d, HY.degree hd⟩ T A C) α x : classSub (HY Y d)) : V) = srj Y d α x := fun {α x} hα hx => by
    rw [pv, h1]
    refine (e.map_app _ _).trans ?_
    rw [e.map_opair]
    exact app_srjD hα (hR'.1 hx)
  have h0 : ∀ y, srj Y d ∅ y = ∅ := fun y => by classical rw [srj, ite_eq_right fun h => h.2 rfl]
  have hm : ∀ {α x : V}, α ∈ ThD Y d → x ∈ Rd Y d → srj Y d α x ∈ ThD Y d := fun {α x} hα hx => by
    by_cases h3 : α = ∅
    · rw [h3, h0, ← h3]; exact hα
    · exact (isOrd_ThD Y d).trans (srj_mem hd hα h3 hx) hα
  have he : ∀ {α : classSub (HY Y d)}, α = ∅ ↔ (α : V) = ∅ := fun {α} => by
    rw [← e.eq_iff, e.map_empty]; exact Iff.rfl
  refine ⟨hc, ?_, isStr_str _ _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨κ, hκ, h3, h4⟩ := exists_card (Rl (classSub (HY Y d)))
    exact ⟨κ, by rw [hΘ]; exact mem_sR.2 ⟨hκ.1, h4⟩, h3⟩
  · obtain ⟨x, hx, hxd, -⟩ := exists_mem_of_mem_𝔻 hd
    rw [h2]
    exact ⟨⟨x, (HY.degree hd).mem hxd⟩, SetModel.coe_mem_coe.1 hxd⟩
  · rw [h2]
    exact fun x hx => hR'.2 (subset_Rd hd _ (SetModel.coe_mem_coe.2 hx))
  · rw [h1, ← e.isFunc_iff, e.map_prod, hR]
    refine (isFn_lam _).isFunc fun z hz => ?_
    obtain ⟨α, x, hα, hx, rfl⟩ := mem_prod.1 hz
    exact (app_srjD hα hx).symm ▸ hm hα hx
  · intro x hx
    refine he.2 ?_
    have h5 : ((∅ : classSub (HY Y d)) : V) ∈ ThD Y d := SetModel.coe_mem_coe.2 (empty_mem_lim hc.1.1)
    rw [hv h5 hx, show ((∅ : classSub (HY Y d)) : V) = ∅ from e.map_empty, h0]
  · intro α hα h3 x hx
    refine SetModel.coe_mem_coe.1 ?_
    rw [hv (SetModel.coe_mem_coe.2 hα) hx]
    exact srj_mem hd (SetModel.coe_mem_coe.2 hα) (fun h4 => h3 (he.2 h4)) (hR'.1 hx)
  · intro α hα β hβ
    obtain ⟨y, hy, h3⟩ := srj_surj hd (SetModel.coe_mem_coe.2 hα) (SetModel.coe_mem_coe.2 hβ)
    refine ⟨⟨y, (mem_Rd.1 hy).2⟩, hR'.2 hy, Subtype.ext ?_⟩
    rw [hv (SetModel.coe_mem_coe.2 hα) (hR'.2 hy)]; exact h3

/-- The properties of a degree `d` that hold for a cone, for the sequence `p = q ⌢ d` and an element `a` of `K_p`. -/
structure GdDeg (Y p d a : V) : Prop where
  mem : d ∈ 𝔻 Y
  sub : ∀ z, HD (opair Y p) z → HY Y d z
  od : IsOD (opair Y p) d
  inacc : relP (HD (opair Y p)) (fun _ (c : Fin 1 → _) => IsInacc (c 0)) ![ThD Y d]
  hA : HD (opair Y p) a

/-- These properties hold for a cone. -/
theorem AD.cn_gdDeg (h : AD V) {q : V} (hq : q ∈ FinSeq (𝔻 Y)) {A : V → V} (hA : Cn (DY Y) fun x => HD (opair Y (snoc q (dgr Y x))) (A (dgr Y x))) :
    Cn (DY Y) fun x => GdDeg Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x)) := by
  have hD := isDegree_DY Y
  refine (((cn_K_sub_H hq).and hD (h.cn_isInacc_ThD hq)).and hD hA).mono fun x hx ⟨⟨h1, h2⟩, h3⟩ => ⟨dgr_mem hx, h1, ?_, h2, h3⟩
  have hd : dgr Y x ∈ 𝔻 Y := dgr_mem hx
  obtain ⟨h4, h5⟩ := mem_FinSeq_dom hq
  have h6 : IsOD (opair Y (snoc q (dgr Y x))) (app (snoc q (dgr Y x)) (dom q)) :=
    IsOD.op₂ (F := fun _ p i => app p i) (by prove_up) (.of_opair_right (.self _)) (.ord (isOrd_of_mem_omega h4))
  rwa [app_snoc_last h5 hd] at h6

omit [IsZF V] in
theorem relP_iff {k : ℕ} {N : V → Prop} [IsZF (classSub N)] {Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop} {c : Fin k → V} (c' : Fin k → classSub N) (h : ∀ i, c i = c' i) :
    relP N Φ c ↔ Φ ⟨classSub N⟩ c' := by
  obtain rfl : c = fun i => (c' i : V) := funext h
  exact relP_coe c'

theorem relT_eq {k : ℕ} {N : V → Prop} [IsZF (classSub N)] {F : ∀ A : ZModel.{u}, (Fin k → A) → A} {c : Fin k → V} (c' : Fin k → classSub N) (h : ∀ i, c i = c' i) :
    relT N F c = (F ⟨classSub N⟩ c' : classSub N) := by
  obtain rfl : c = fun i => (c' i : V) := funext h
  exact relT_coe c'

namespace GdDeg

/-- The inclusion of `K_p` in `H_d`. -/
def emb (h : GdDeg Y p d a) : EndEmb (HM (opair Y p)) (classSub (HY Y d)) := clsEmb h.sub fun _ _ h hy => h.mem hy

/-- The ordinal `Θ_d` as an element of `K_p`. -/
noncomputable def eΘ (_ : GdDeg Y p d a) : HM (opair Y p) := ⟨ThD Y d, .ord (isOrd_ThD Y d)⟩

theorem inacc' (h : GdDeg Y p d a) : IsInacc h.eΘ := (relP_iff ![h.eΘ] fun i => by fin_cases i; rfl).1 h.inacc

theorem tD_spec (h : GdDeg Y p d a) : relP (HD (opair Y p)) (fun _ (c : Fin 2 → _) => IsOnto (c 0) (c 1) (Vs (c 1))) ![tD Y p d, ThD Y d] := by
  have h1 := h.inacc'
  have h2 : ∅ ∈ Vs h.eΘ := ord_mem_Vs h1.1.1 (empty_mem_lim h1.1.1)
  obtain ⟨g, hg⟩ := exists_isOnto_of_leC h1.Vs_leC (nonempty_iff.2 ⟨_, h2⟩)
  exact (pick_spec (P := opair Y p) (𝒜 := fun g => relP (HD (opair Y p)) (fun _ (c : Fin 2 → _) => IsOnto (c 0) (c 1) (Vs (c 1))) ![g, ThD Y d])
    ⟨g, g.2.isOD, (relP_iff ![g, h.eΘ] fun i => by fin_cases i <;> rfl).2 hg⟩ (.relP_HD (by prove_up) (by prove_def) (by prove_def))).1

/-- The function `t_d` as an element of `K_p`. -/
noncomputable def et (h : GdDeg Y p d a) : HM (opair Y p) := ⟨tD Y p d, let ⟨h1, _⟩ := h.tD_spec; h1 0⟩

theorem onto (h : GdDeg Y p d a) : IsOnto h.et h.eΘ (Vs h.eΘ) := (relP_iff ![h.et, h.eΘ] fun i => by fin_cases i <;> rfl).1 h.tD_spec

/-- The predicate `a` as an element of `K_p`. -/
def eA (h : GdDeg Y p d a) : HM (opair Y p) := ⟨a, h.hA⟩

theorem clD_eq (h : GdDeg Y p d a) : clD Y p d = (clT h.eΘ h.et : HM (opair Y p)) := relT_eq ![h.eΘ, h.et] fun i => by fin_cases i <;> rfl

/-- The surjections `srjD Y d` as an element of `H_d`. -/
noncomputable def eP (h : GdDeg Y p d a) : classSub (HY Y d) := ⟨srjD Y d, HY.srjD h.mem⟩

/-- The degree `d` as an element of `H_d`. -/
def eB (h : GdDeg Y p d a) : classSub (HY Y d) := ⟨d, HY.degree h.mem⟩

/-- The structure `S_d` as an element of `H_d`. -/
noncomputable def eS (h : GdDeg Y p d a) : classSub (HY Y d) :=
  str h.eP h.eB (h.emb h.et) (h.emb h.eA) (h.emb (clT h.eΘ h.et))

theorem stD_eq (h : GdDeg Y p d a) : stD Y p d a = h.eS := relT_eq ![h.eP, h.eB, h.emb h.et, h.emb h.eA, h.emb (clT h.eΘ h.et)]
  fun i => by fin_cases i; exacts [rfl, rfl, rfl, rfl, h.clD_eq]

theorem kpD_eq (h : GdDeg Y p d a) : kpD Y p d a = (kp (h.emb h.eΘ) h.eS : classSub (HY Y d)) := relT_eq ![h.emb h.eΘ, h.eS] fun i => by
  fin_cases i; exacts [rfl, h.stD_eq]

theorem tag_t (h : GdDeg Y p d a) : prt h.eS 2 = h.emb h.et := (prt_str h.eP h.eB _ _ _).2.2.1

theorem tag_b (h : GdDeg Y p d a) : prt h.eS 1 = h.eB := (prt_str h.eP h.eB _ _ _).2.1

theorem dat (h : GdDeg Y p d a) : Dat (h.emb h.eΘ) h.eS := dat_str h.mem _ _ _

theorem isOrd_kpD (h : GdDeg Y p d a) : IsOrd (kpD Y p d a) := by
  rw [h.kpD_eq]; exact (HY.emb Y d).isOrd_iff.2 (isStg_kp h.dat).isOrd

/-- The ordinal `κ_d` as an element of `K_p`. -/
noncomputable def eκ (h : GdDeg Y p d a) : HM (opair Y p) := ⟨kpD Y p d a, .ord h.isOrd_kpD⟩

theorem isOrd_of_mem (h : GdDeg Y p d a) (hl : l ∈ clD Y p d) : IsOrd l := by
  rw [h.clD_eq] at hl
  have h1 : (⟨l, HD.mem (clT h.eΘ h.et).2 hl⟩ : HM (opair Y p)) ∈ clT h.eΘ h.et := SetModel.coe_mem_coe.1 hl
  exact (HM.emb (opair Y p)).isOrd_iff.2 (mem_clT.1 h1).2.1.1

/-- The ordinal `l` as an element of `K_p`. -/
def eΛ (h : GdDeg Y p d a) (hl : l ∈ clD Y p d) : HM (opair Y p) := ⟨l, .ord (h.isOrd_of_mem hl)⟩

/-- **The data for the extender.** -/
theorem extDat (h : GdDeg Y p d a) (hl : l ∈ clD Y p d) (hk : kpD Y p d a ∈ l) : ExtDat h.emb h.eΘ h.et h.eA h.eκ (h.eΛ hl) h.eS := by
  obtain ⟨-, h1, h2, h3, h4⟩ := prt_str h.eP h.eB (h.emb h.et) (h.emb h.eA) (h.emb (clT h.eΘ h.et))
  exact ⟨h.dat, h2, h3, h4, h.inacc', h.onto, Subtype.ext h.kpD_eq, SetModel.coe_mem_coe.1 hk, SetModel.coe_mem_coe.1 (h.clD_eq ▸ hl)⟩

theorem lim_eκ (h : GdDeg Y p d a) : IsLim h.eκ ∧ omega ∈ h.eκ ∧ h.eκ ∈ h.eΘ := by
  have h1 : h.emb h.eκ = kp (h.emb h.eΘ) h.eS := Subtype.ext h.kpD_eq
  have h2 := isStg_kp h.dat
  have h3 := kp_mem h.dat
  rw [← h1] at h2 h3
  exact ⟨h.emb.isLim_iff.1 h2.isLim, h.emb.mem_iff.1 (by rw [h.emb.map_omega]; exact h2.2.1), h.emb.mem_iff.1 h3⟩

/-- The ordinal `κ_d` has uncountable cofinality in `K_p`. -/
theorem cof_eκ (h : GdDeg Y p d a) {f : HM (opair Y p)} (hf : IsFunc f omega h.eκ) : ∃ β, β ∈ h.eκ ∧ ∀ i, i ∈ (omega : HM (opair Y p)) → app f i ∈ β := by
  have h1 : h.emb h.eκ = kp (h.emb h.eΘ) h.eS := Subtype.ext h.kpD_eq
  obtain ⟨β, hβ, h2⟩ := kp_cof h.dat (f := h.emb f) (by rw [← h1, ← h.emb.map_omega]; exact h.emb.isFunc_iff.2 hf)
  rw [← h1] at hβ
  obtain ⟨γ, hγ, rfl⟩ := h.emb.mem_map.1 hβ
  refine ⟨γ, hγ, fun i hi => ?_⟩
  have h3 := h2 (h.emb i) (by rw [← h.emb.map_omega]; exact h.emb.mem_iff.2 hi)
  rwa [← h.emb.map_app, h.emb.mem_iff] at h3

theorem pwD_eq (h : GdDeg Y p d a) : pwD Y p d a = (power (Vs h.eκ) : HM (opair Y p)) := relT_eq ![h.eκ] fun i => by fin_cases i; rfl

theorem exD_eq (h : GdDeg Y p d a) (hl : l ∈ clD Y p d) :
    exD Y p d a l = (exE (h.emb h.eΘ) h.eS (h.emb (h.eΛ hl)) (h.emb (power (Vs h.eκ))) : classSub (HY Y d)) :=
  relT_eq ![h.emb h.eΘ, h.eS, h.emb (h.eΛ hl), h.emb (power (Vs h.eκ))] fun i => by fin_cases i; exacts [rfl, h.stD_eq, rfl, h.pwD_eq]

/-- **The extender belongs to `K_p`.** -/
theorem hD_exD (h : GdDeg Y p d a) (hl : l ∈ clD Y p d) : HD (opair Y p) (exD Y p d a l) := by
  have h1 : IsOD (opair Y p) (exD Y p d a l) := IsOD.of_UT (f := fun _ (c : Fin 5 → _) => exD (c 0) (c 1) (c 2) (c 3) (c 4)) (by prove_up) (c := ![Y, p, d, a, l])
    fun i => by fin_cases i; exacts [.of_opair_left (.self Y), .of_opair_right (.self p), h.od, h.hA.isOD, .ord (h.isOrd_of_mem hl)]
  have h2 := h.tag_t
  have h3 := h.exD_eq hl
  refine .of_subset h1 fun u hu => ?_
  rw [h3] at hu
  obtain ⟨u, hu', rfl⟩ := (HY.emb Y d).mem_map.1 hu
  obtain ⟨X, -, h4, h5⟩ := exists_of_mem_exE h2 hu'
  have h6 : HY.emb Y d (app (exE (h.emb h.eΘ) h.eS (h.emb (h.eΛ hl)) (h.emb (power (Vs h.eκ)))) (h.emb X)) = app (exD Y p d a l) X := by
    rw [h3]; exact (HY.emb Y d).map_app _ _
  rw [h4, (HY.emb Y d).map_opair]
  refine X.2.opair (.of_subset (by rw [h6]; exact h1.app X.2.isOD) fun v hv => ?_)
  obtain ⟨v, hv', rfl⟩ := (HY.emb Y d).mem_map.1 hv
  obtain ⟨b, rfl⟩ := h5 v hv'
  exact b.2

/-- The extender `E_d` as an element of `K_p`. -/
noncomputable def eE (h : GdDeg Y p d a) (hl : l ∈ clD Y p d) : HM (opair Y p) := ⟨exD Y p d a l, h.hD_exD hl⟩

theorem emb_eE (h : GdDeg Y p d a) (hl : l ∈ clD Y p d) : h.emb (h.eE hl) = exE (h.emb h.eΘ) h.eS (h.emb (h.eΛ hl)) (h.emb (power (Vs h.eκ))) :=
  Subtype.ext (h.exD_eq hl)

end GdDeg

/-- The families `S_d` and `L_d` are data of a reflection function. -/
theorem cnDat_stD {q : V} {A L : V → V} (hg : Cn (DY Y) fun x => GdDeg Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x)))
    (hL : Cn (DY Y) fun x => L (dgr Y x) ∈ clD Y (snoc q (dgr Y x)) (dgr Y x)) : CnDat Y (fun d => stD Y (snoc q d) d (A d)) L :=
  (hg.and (isDegree_DY Y) hL).mono fun x _ ⟨g, hl⟩ => (relP_iff ![g.emb g.eΘ, g.eS, g.emb (g.eΛ hl), g.eB] fun i => by fin_cases i; exacts [rfl, g.stD_eq, rfl, rfl]).2
    ⟨g.dat, g.emb.mem_iff.2 (mem_clT.1 (SetModel.coe_mem_coe.1 (g.clD_eq ▸ hl) : g.eΛ hl ∈ clT g.eΘ g.et)).1, g.tag_b⟩

variable {q : V} (h : AD V) (hq : q ∈ FinSeq (𝔻 Y)) {A L : V → V} (hA : DT fun c : Fin 1 → V => A (c 0)) (hL : DT fun c : Fin 1 → V => L (c 0))
  (hA' : Cn (DY Y) fun x => HD (opair Y (snoc q (dgr Y x))) (A (dgr Y x)))
  (hL' : Cn (DY Y) fun x => L (dgr Y x) ∈ clD Y (snoc q (dgr Y x)) (dgr Y x) ∧ kpD Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x)) ∈ L (dgr Y x))

include h hq hA hL hA' hL'

/-- **The dichotomy for the sets of the extender**, for a cone: for each `X ∈ K_p` and each real `y` of `H_d`, the set of the `δ ∈ κ_d` such that the element with the code `y` at `δ`
belongs to `X`, or its complement, is large. -/
theorem AD.cn_dich_tvS : Cn (DY Y) fun x => ∀ (g : GdDeg Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x))) (hl : L (dgr Y x) ∈ clD Y (snoc q (dgr Y x)) (dgr Y x)), ∀ X y,
    y ∈ Rl (classSub (HY Y (dgr Y x))) → Dich (g.emb g.eΘ) g.eS (g.emb (g.eΛ hl)) (tvS (g.emb g.eΘ) g.eS (g.emb (g.eΛ hl)) y (g.emb X)) := by
  have hD := isDegree_DY Y
  have hg := h.cn_gdDeg hq hA'
  have hAd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => A (f c) := fun hf => hA.subst (t := fun _ => _) fun _ => hf
  have hLd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => L (f c) := fun hf => hL.subst (t := fun _ => _) fun _ => hf
  let Φ : ∀ A : ZModel.{u}, (Fin 4 → A) → Prop := fun A c => ∀ y, y ∈ Rl A →
    Dich (c 0) (c 1) (c 2) (sep (kp (c 0) (c 1)) fun δ => app (pfst (c 3)) (pv (c 1) (Ff (c 0) (c 1) δ) y) ∈ psnd (c 3))
  have hΦ : UP Φ := by simp only [Φ]; prove_up
  let w : V → V → Fin 4 → V := fun d X => ![ThD Y d, stD Y (snoc q d) d (A d), L d, opair (tD Y (snoc q d) d) X]
  have hQ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => ¬ relP (HY Y (f c)) Φ (w (f c) (g c)) := fun hf hg =>
    .not (.relP_HY hΦ (.const Y) hf (by prove_def))
  -- the statement about `Φ` is the statement of the theorem
  have key : ∀ x, x ∈ Rl V → ∀ (g : GdDeg Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x))) (hl : L (dgr Y x) ∈ clD Y (snoc q (dgr Y x)) (dgr Y x)), ∀ X : HM (opair Y (snoc q (dgr Y x))),
      relP (HY Y (dgr Y x)) Φ (w (dgr Y x) X) ↔ ∀ y, y ∈ Rl (classSub (HY Y (dgr Y x))) →
        Dich (g.emb g.eΘ) g.eS (g.emb (g.eΛ hl)) (tvS (g.emb g.eΘ) g.eS (g.emb (g.eΛ hl)) y (g.emb X)) := fun x hx g hl X => by
    refine (relP_iff ![g.emb g.eΘ, g.eS, g.emb (g.eΛ hl), opair (g.emb g.et) (g.emb X)] fun i => ?_).trans ?_
    · fin_cases i
      exacts [rfl, g.stD_eq, rfl, ((HY.emb Y (dgr Y x)).map_opair (g.emb g.et) (g.emb X)).symm]
    refine forall_congr' fun y => imp_congr_right fun hy => ?_
    exact iff_of_eq (congrArg _ (tvS_eq_sep g.tag_t).symm)
  rcases h.least_family (Y := Y) q (Q := fun d X => ¬ relP (HY Y d) Φ (w d X)) (hQ (.var 0) (.var 1)) with h1 | h1
  · exact h1.mono fun x hx h2 g hl X y hy => (key x hx g hl X).1 (not_not.1 (h2 X X.2)) y hy
  · exfalso
    have hX : DT fun c : Fin 1 → V => leastK Y q (fun d X => ¬ relP (HY Y d) Φ (w d X)) (c 0) := .leastK (.const Y) (.const q) (.var 0) (hQ (.var _) (.var _))
    have h2 := h.cone_dich (Y := Y) (Ψ := fun _ G δ v => app (pfst G) v ∈ psnd G) (by prove_up) (S := fun d => stD Y (snoc q d) d (A d)) (l := L)
      (G := fun d => opair (tD Y (snoc q d) d) (leastK Y q (fun d X => ¬ relP (HY Y d) Φ (w d X)) d)) (by prove_def) hL (.opair (by prove_def) hX)
      (cnDat_stD hg (hL'.mono fun _ _ h => h.1)) ((hg.and hD h1).mono fun x _ ⟨g, h3, _⟩ => (g.sub _ g.et.2).opair (g.sub _ h3))
    obtain ⟨x, hx, ⟨-, h3⟩, h4⟩ := Cn.exists hD (h1.and hD h2)
    exact h3 h4

/-- **Normality of the extender**, for a cone, from strong normality: the hypothesis of `ExtDat.isExtender_E`. -/
theorem AD.cn_norm : Cn (DY Y) fun x => ∀ (g : GdDeg Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x)))
    (hl : L (dgr Y x) ∈ clD Y (snoc q (dgr Y x)) (dgr Y x)), ∀ f, IsFunc f (Vs g.eκ) (Vs g.eκ) → ∀ Z, Z ⊆ Vs g.eκ →
      (∀ u, u ∈ Vs g.eκ → (u ∈ Z ↔ app f (app u ∅) ⊆ app u (succ ∅))) → ∀ b, b ∈ Vs (g.eΛ hl) → b ∈ app (g.eE hl) Z →
      ∃ y y₁, y ∈ Rl (classSub (HY Y (dgr Y x))) ∧ y₁ ∈ Rl (classSub (HY Y (dgr Y x))) ∧ app (prt g.eS 2) (pv g.eS (g.emb (g.eΛ hl)) y) = g.emb b ∧
        Large (g.emb g.eΘ) g.eS (g.emb (g.eΛ hl)) (sep (kp (g.emb g.eΘ) g.eS) fun δ => tvl (g.emb g.eΘ) g.eS (g.emb (g.eΛ hl)) y₁ δ =
          app (g.emb f) (app (tvl (g.emb g.eΘ) g.eS (g.emb (g.eΛ hl)) y δ) ∅)) := by
  have hD := isDegree_DY Y
  have hg := h.cn_gdDeg hq hA'
  have hAd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => A (f c) := fun hf => hA.subst (t := fun _ => _) fun _ => hf
  have hLd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => L (f c) := fun hf => hL.subst (t := fun _ => _) fun _ => hf
  -- a counterexample `⟨f, α⟩`, in `K_p` and in `H_d`
  let Z : ∀ A : ZModel.{u}, (Fin 2 → A) → A := fun A c => sep (Vs (c 0)) fun u => app (c 1) (app u ∅) ⊆ app u (succ ∅)
  have hZ : UT Z := by simp only [Z]; prove_up
  let Φ : ∀ A : ZModel.{u}, (Fin 6 → A) → Prop := fun A c => (∃ y, y ∈ Rl A ∧ pv (c 1) (c 2) y = c 5 ∧ Large (c 0) (c 1) (c 2) (tvS (c 0) (c 1) (c 2) y (c 4))) ∧
    ¬ ∃ y y₁, y ∈ Rl A ∧ y₁ ∈ Rl A ∧ pv (c 1) (c 2) y = c 5 ∧
      Large (c 0) (c 1) (c 2) (sep (kp (c 0) (c 1)) fun δ => tvl (c 0) (c 1) (c 2) y₁ δ = app (c 3) (app (tvl (c 0) (c 1) (c 2) y δ) ∅))
  have hΦ : UP Φ := by simp only [Φ]; prove_up
  let ZD : V → V → V := fun d f => relT (HD (opair Y (snoc q d))) Z ![kpD Y (snoc q d) d (A d), f]
  have hZD : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => ZD (f c) (g c) := fun hf hg => .relT_HD hZ (by prove_def) (by prove_def)
  let Q : V → V → Prop := fun d z => relP (HD (opair Y (snoc q d))) (fun _ (c : Fin 2 → _) => IsFunc (c 1) (Vs (c 0)) (Vs (c 0))) ![kpD Y (snoc q d) d (A d), pfst z] ∧
    relP (HY Y d) Φ ![ThD Y d, stD Y (snoc q d) d (A d), L d, pfst z, ZD d (pfst z), psnd z]
  have hQ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg =>
    .and (.relP_HD (by prove_up) (by prove_def) (by prove_def)) (.relP_HY hΦ (.const Y) hf (by prove_def))
  have hmZ : ∀ {x} (g : GdDeg Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x))) {f u : HM (opair Y (snoc q (dgr Y x)))},
      u ∈ Z ⟨HM (opair Y (snoc q (dgr Y x)))⟩ ![g.eκ, f] ↔ u ∈ Vs g.eκ ∧ app f (app u ∅) ⊆ app u (succ ∅) := fun g => mem_sep
  have key : ∀ {x} (g : GdDeg Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x))) (hl : L (dgr Y x) ∈ clD Y (snoc q (dgr Y x)) (dgr Y x)) (f α : HM (opair Y (snoc q (dgr Y x)))),
      relP (HY Y (dgr Y x)) Φ ![ThD Y (dgr Y x), stD Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x)), L (dgr Y x), f, ZD (dgr Y x) f, α] ↔
        Φ ⟨classSub (HY Y (dgr Y x))⟩ ![g.emb g.eΘ, g.eS, g.emb (g.eΛ hl), g.emb f, g.emb (Z ⟨HM (opair Y (snoc q (dgr Y x)))⟩ ![g.eκ, f]), g.emb α] := fun g hl f α =>
    relP_iff _ fun i => by
      fin_cases i
      exacts [rfl, g.stD_eq, rfl, rfl, relT_eq ![g.eκ, f] fun i => by fin_cases i <;> rfl, rfl]
  rcases h.least_family (Y := Y) q (Q := Q) (hQ (.var 0) (.var 1)) with h1 | h1
  · refine (h1.and hD hL').mono fun x hx ⟨h2, h3⟩ g hl f hf Z' hZ' hZ'' b hb hbE => ?_
    have D := g.extDat hl h3.2
    obtain ⟨α, hα, hαb⟩ := (mem_clT.1 D.clu).2.2.2.2 b hb
    obtain ⟨y, hy, h4⟩ := D.dat.onto _ D.mem_Θ' _ (g.emb.mem_iff.2 hα)
    have hc : ∀ {y}, pv g.eS (g.emb (g.eΛ hl)) y = g.emb α → app (prt g.eS 2) (pv g.eS (g.emb (g.eΛ hl)) y) = g.emb b := fun h5 => by
      rw [h5, g.tag_t, ← g.emb.map_app, hαb]
    have hZe : Z ⟨HM (opair Y (snoc q (dgr Y x)))⟩ ![g.eκ, f] = Z' := SetModel.ext fun u => (hmZ g).trans
      ⟨fun h5 => (hZ'' u h5.1).2 h5.2, fun h5 => ⟨hZ' u h5, (hZ'' u (hZ' u h5)).1 h5⟩⟩
    have h5 : ¬ Q (dgr Y x) (opair f α) := h2 _ (f.2.opair α.2)
    have h6 : ¬ Φ ⟨classSub (HY Y (dgr Y x))⟩ ![g.emb g.eΘ, g.eS, g.emb (g.eΛ hl), g.emb f, g.emb (Z ⟨HM (opair Y (snoc q (dgr Y x)))⟩ ![g.eκ, f]), g.emb α] := fun h6 =>
      h5 (by
        simp only [Q, pfst_opair, psnd_opair]
        exact ⟨(relP_iff ![g.eκ, f] fun i => by fin_cases i <;> rfl).2 hf, (key g hl f α).2 h6⟩)
    rw [hZe] at h6
    by_contra h7
    refine h6 ⟨⟨y, hy, h4, (D.mem_E (g.emb_eE hl) hZ' hy (hc h4)).1 hbE⟩, fun ⟨y, y₁, h8, h9, h10, h11⟩ => h7 ⟨y, y₁, h8, h9, hc h10, h11⟩⟩
  · exfalso
    obtain ⟨z, hzd⟩ : ∃ z : V → V, z = leastK Y q Q := ⟨_, rfl⟩
    have hz : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => z (f c) := fun hf => hzd ▸ .leastK (.const Y) (.const q) hf (hQ (.var _) (.var _))
    rw [← hzd] at h1
    -- one real gives codes of the ordinals `α_d`
    obtain ⟨r, hr, h2⟩ := h.cone_real (Y := Y) (Φ := fun A (c : Fin 4 → A) => pv (c 1) (c 2) (c 0) = c 3) (by prove_up)
      (p := fun d => ![stD Y (snoc q d) d (A d), L d, psnd (z d)]) (by prove_def)
      (h1.mono fun x hx ⟨_, _, h2, ⟨y, hy, h3, _⟩, _⟩ => ⟨fun i => by { fin_cases i; exacts [h2 1, h2 2, h2 5] }, y, hy, h3⟩)
    have h3 : Cn (DY Y) fun x => ∃ (g : GdDeg Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x))) (hl : L (dgr Y x) ∈ clD Y (snoc q (dgr Y x)) (dgr Y x))
        (f α : HM (opair Y (snoc q (dgr Y x)))) (r' : classSub (HY Y (dgr Y x))), kpD Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x)) ∈ L (dgr Y x) ∧
        f = pfst (z (dgr Y x)) ∧ r' = r ∧ IsFunc f (Vs g.eκ) (Vs g.eκ) ∧
        Φ ⟨classSub (HY Y (dgr Y x))⟩ ![g.emb g.eΘ, g.eS, g.emb (g.eΛ hl), g.emb f, g.emb (Z ⟨HM (opair Y (snoc q (dgr Y x)))⟩ ![g.eκ, f]), g.emb α] ∧
        r' ∈ Rl (classSub (HY Y (dgr Y x))) ∧ α ∈ g.eΛ hl ∧ ∀ b, b ∈ prt g.eS 1 → pv g.eS (g.emb (g.eΛ hl)) (cf r' b) = g.emb α := by
      refine (((hg.and hD hL').and hD h1).and hD h2).mono fun x hx ⟨⟨⟨g, hl, hk⟩, _, h4, h5⟩, hrH, h6, hr', h7⟩ => ?_
      have D := g.extDat hl hk
      have hf : HD (opair Y (snoc q (dgr Y x))) (pfst (z (dgr Y x))) := let ⟨h, _⟩ := h4; h 1
      have h8 := h5
      obtain ⟨h9, ⟨y, hy, h10, -⟩, -⟩ := h8
      obtain ⟨α, hα, h11, -⟩ := D.exists_eq_code (y := y) hy
      have h12 : (α : V) = psnd (z (dgr Y x)) := by
        have h13 : pv (⟨_, h9 1⟩ : classSub (HY Y (dgr Y x))) ⟨_, h9 2⟩ y = ⟨_, h9 5⟩ := h10
        have h14 : (⟨_, h9 1⟩ : classSub (HY Y (dgr Y x))) = g.eS := Subtype.ext g.stD_eq
        rw [h14] at h13
        exact congrArg Subtype.val (h11.symm.trans h13)
      refine ⟨g, hl, ⟨_, hf⟩, α, ⟨r, hrH⟩, hk, rfl, rfl, (relP_iff ![g.eκ, ⟨_, hf⟩] fun i => by fin_cases i <;> rfl).1 h4, (key g hl ⟨_, hf⟩ α).1 (h12 ▸ h5), hr', hα,
        fun b hb => ?_⟩
      have h13 := h7 b (by rw [g.tag_b] at hb; exact SetModel.coe_mem_coe.2 hb)
      have h14 : pv (⟨_, h6 0⟩ : classSub (HY Y (dgr Y x))) ⟨_, h6 1⟩ (cf ⟨r, hrH⟩ b) = ⟨_, h6 2⟩ := h13
      have h15 : (⟨_, h6 0⟩ : classSub (HY Y (dgr Y x))) = g.eS := Subtype.ext g.stD_eq
      have h16 : (⟨_, h6 2⟩ : classSub (HY Y (dgr Y x))) = g.emb α := Subtype.ext h12.symm
      rw [h15, h16] at h14
      exact h14
    -- the family of functions `gnm`
    let G : V → V := fun d => relT (HY Y d) (fun _ (c : Fin 4 → _) => gnm (c 0) (c 1) (c 2) (c 3)) ![ThD Y d, stD Y (snoc q d) d (A d), r, pfst (z d)]
    have hG : DT fun c : Fin 1 → V => G (c 0) := .relT_HY (by prove_up) (.const Y) (.var 0) (by prove_def)
    have hGe : ∀ {x} (g : GdDeg Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x))) {f : HM (opair Y (snoc q (dgr Y x)))} {r' : classSub (HY Y (dgr Y x))},
        f = pfst (z (dgr Y x)) → r' = r → G (dgr Y x) = (gnm (g.emb g.eΘ) g.eS r' (g.emb f) : classSub (HY Y (dgr Y x))) := fun g f r' hf hr =>
      relT_eq ![g.emb g.eΘ, g.eS, r', g.emb f] fun i => by fin_cases i; exacts [rfl, g.stD_eq, hr.symm, hf.symm]
    have h4 := h.cone_strongNormality (fun d => stD Y (snoc q d) d (A d)) L G (by prove_def) hL hG (cnDat_stD hg (hL'.mono fun _ _ h => h.1)) (h3.mono fun x hx
        ⟨g, hl, f, α, r', hk, hf, hr, hff, ⟨⟨y, hy, h4, h5⟩, _⟩, hr', hα, h6⟩ => by
      have D := g.extDat hl hk
      refine (relP_iff ![g.emb g.eΘ, g.eS, g.emb (g.eΛ hl), gnm (g.emb g.eΘ) g.eS r' (g.emb f)] fun i => by
        fin_cases i; exacts [rfl, g.stD_eq, rfl, hGe g hf hr]).2 ⟨D.isFunc_gnm hr' hff, ?_⟩
      obtain ⟨b, hb⟩ := D.dat.base
      refine D.large_gnm hr' hα h6 hff (Y := Z ⟨HM (opair Y (snoc q (dgr Y x)))⟩ ![g.eκ, f]) (fun u hu => (hmZ g).trans (and_iff_right hu)) hb ?_
      exact D.large_congr hy (cf_mem hr' (D.dat.base_sub b hb)) (congrArg _ (h4.trans (h6 b hb).symm)) h5)
    obtain ⟨x, hx, ⟨g, hl, f, α, r', hk, hf, hr, hff, ⟨-, h5⟩, hr', hα, h6⟩, h7⟩ := Cn.exists hD (h3.and hD h4)
    have D := g.extDat hl hk
    obtain ⟨y₁, hy₁, h8⟩ := (relP_iff ![g.emb g.eΘ, g.eS, g.emb (g.eΛ hl), gnm (g.emb g.eΘ) g.eS r' (g.emb f)] fun i => by
        fin_cases i; exacts [rfl, g.stD_eq, rfl, hGe g hf hr]).1 h7
    obtain ⟨b, hb⟩ := D.dat.base
    exact h5 ⟨cf r' b, y₁, cf_mem hr' (D.dat.base_sub b hb), hy₁, h6 b hb, D.large_of_snEq hr' hα h6 hff hb h8⟩

/-- On a cone, `E_d` is an extender on `V_κ` with the support `V_Λ` in the model `K_p`, `p = q ⌢ d`, and it agrees with `A_d` on `V_Λ`. -/
theorem AD.cn_isExtender : Cn (DY Y) fun x => ∃ (g : GdDeg Y (snoc q (dgr Y x)) (dgr Y x) (A (dgr Y x))) (hl : L (dgr Y x) ∈ clD Y (snoc q (dgr Y x)) (dgr Y x)),
    g.eκ ∈ g.eΛ hl ∧ IsExtender (Vs g.eΘ) (g.eE hl) (power (Vs g.eκ)) (Vs g.eκ) (Vs (g.eΛ hl)) ∧
      ∀ b, b ∈ Vs (g.eΛ hl) → (b ∈ app (g.eE hl) (g.eA ∩ Vs g.eκ) ↔ b ∈ g.eA) := by
  have hD := isDegree_DY Y
  refine ((((h.cn_gdDeg hq hA').and hD hL').and hD (h.cn_dich_tvS hq hA hL hA' hL')).and hD (h.cn_norm hq hA hL hA' hL')).mono fun x hx ⟨⟨⟨g, hl, hk⟩, h1⟩, h2⟩ => ?_
  have D := g.extDat hl hk
  exact ⟨g, hl, SetModel.coe_mem_coe.1 hk, D.isExtender_E (g.emb_eE hl) (fun X _ y hy => h1 g hl X y hy) (h2 g hl), fun b hb => D.mem_E_inter (g.emb_eE hl) hb⟩

end Families

end SetModel
