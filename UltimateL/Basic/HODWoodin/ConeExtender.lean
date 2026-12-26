module

public import UltimateL.Basic.HODWoodin.ConeInaccessible
public import UltimateL.Basic.HODWoodin.StrongNormalityCore
public import UltimateL.Basic.HODWoodin.BoundedWoodin
public import UltimateL.Basic.Forcing.SmallExtensions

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

end SetModel
