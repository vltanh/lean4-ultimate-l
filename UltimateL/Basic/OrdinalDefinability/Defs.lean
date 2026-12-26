module

public import UltimateL.Basic.Determinacy.RealCodes
public import UltimateL.Basic.SetTheory.ConstructibleModel
public import UltimateL.Basic.SetTheory.UniformTerms

/-!
# Ordinal definability from a parameter

In a model of ZF, a set `z` is ordinal definable from `P` (`IsOD P z`) when for some ordinals `α`, `β` it is the only element of `V_α` with a property that
a formula defines over `(V_α, ∈)` from `P` and `β`. The formula is given by a number: `hfe` enumerates the hereditarily finite sets, and with them
the codes of formulas.

* `odc P α β n`: the set that is defined from `P` by the triple `(α, β, n)`.
* `pick P 𝒜`: the first set in the class `𝒜` that is ordinal definable from `P`, in the order of the triples (`pick_spec`).
* `IsOD.of_UT`: if one formula without parameters defines the function `f` in all models of ZF, then the value of `f` at sets that are ordinal
  definable from `P` is ordinal definable from `P`. `IsOD.of_UP` is the same for a set that is the only one with a property.
* `IsOD.trans`: ordinal definability is transitive.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### An enumeration of the hereditarily finite sets -/

/-- The hereditarily finite set with the number `n`: `hfe 0 = ∅` and `hfe (pr m k) = {hfe m} ∪ hfe k`. -/
noncomputable def hfe (n : V) : V := recV (fun n g => sep (ran g ∪ sUnion (ran g)) fun x =>
  ∃ m k, m ∈ (omega : V) ∧ k ∈ (omega : V) ∧ n = pr m k ∧ (x = app g m ∨ x ∈ app g k)) n

@[defn] protected theorem DT.hfe {f : (Fin n → V) → V} (hf : DT f) : DT fun c => hfe (f c) := by unfold SetModel.hfe; prove_def

theorem mem_hfe {n x : V} : x ∈ hfe n ↔ ∃ m k, m ∈ (omega : V) ∧ k ∈ (omega : V) ∧ n = pr m k ∧ (x = hfe m ∨ x ∈ hfe k) := by
  have h1 : hfe n = _ := recV_eq n
  rw [h1, mem_sep]
  change (x ∈ ran (lam n hfe) ∪ sUnion (ran (lam n hfe)) ∧ ∃ m k, m ∈ (omega : V) ∧ k ∈ (omega : V) ∧ n = pr m k ∧
    (x = app (lam n hfe) m ∨ x ∈ app (lam n hfe) k)) ↔ _
  have hr : ∀ {m}, m ∈ n → hfe m ∈ ran (lam n hfe) := fun hm => mem_ran.2 ⟨_, (mem_lam).2 ⟨_, hm, rfl⟩⟩
  constructor
  · rintro ⟨-, m, k, hm, hk, rfl, h⟩
    obtain ⟨h2, h3⟩ := mem_pr hm hk
    rw [app_lam h2, app_lam h3] at h
    exact ⟨m, k, hm, hk, rfl, h⟩
  · rintro ⟨m, k, hm, hk, rfl, h⟩
    obtain ⟨h2, h3⟩ := mem_pr hm hk
    refine ⟨mem_union.2 (h.imp (fun h => by rw [h]; exact hr h2) fun h => mem_sUnion.2 ⟨_, hr h3, h⟩), m, k, hm, hk, rfl, ?_⟩
    rwa [app_lam h2, app_lam h3]

theorem hfe_empty : hfe (∅ : V) = ∅ := eq_empty_iff.2 fun x hx => by
  obtain ⟨m, k, hm, hk, h, -⟩ := mem_hfe.1 hx
  exact pr_ne hm hk h.symm

theorem hfe_pr {m k : V} (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) : hfe (pr m k) = hfe k ∪ upair (hfe m) (hfe m) := ext fun x => by
  rw [mem_hfe, mem_union, mem_upair, or_self]
  constructor
  · rintro ⟨m', k', hm', hk', h, h'⟩
    obtain ⟨rfl, rfl⟩ := pr_inj hm hk hm' hk' h
    exact h'.symm
  · exact fun h => ⟨m, k, hm, hk, rfl, h.symm⟩

/-- Every hereditarily finite set has a number. -/
theorem exists_hfe {x : V} (hx : x ∈ Vs (omega : V)) : ∃ n, n ∈ (omega : V) ∧ hfe n = x := by
  have key : ∀ s, s ∈ fins (repl omega hfe) → ∃ n, n ∈ (omega : V) ∧ hfe n = s := fun s hs => by
    refine fins_induction (P := fun s => ∃ n, n ∈ (omega : V) ∧ hfe n = s) ⟨∅, empty_mem_omega, hfe_empty⟩ (fun s x _ hx ih => ?_) hs
    obtain ⟨k, hk, rfl⟩ := ih
    obtain ⟨m, hm, rfl⟩ := (mem_repl).1 hx
    exact ⟨pr m k, pr_mem hm hk, hfe_pr hm hk⟩
  refine mem_induction (P := fun x => x ∈ Vs (omega : V) → ∃ n, n ∈ (omega : V) ∧ hfe n = x) (by prove_def) (fun x ih hx => ?_) x hx
  obtain ⟨k, hk, h1⟩ := mem_Vs'.1 hx
  refine key x (mem_fins_of_subset (fins_of_subset (Vs_mem_fins hk) h1) fun y hy => ?_)
  obtain ⟨n, hn, h2⟩ := ih y hy (isTrans_Vs isOrd_omega x hx y hy)
  exact (mem_repl).2 ⟨n, hn, h2.symm⟩

theorem hfe_mem {n : V} (hn : n ∈ (omega : V)) : hfe n ∈ Vs (omega : V) := by
  refine IsOrd.induction (P := fun n => n ∈ (omega : V) → hfe n ∈ Vs (omega : V)) (fun n _ ih hn => ?_) (isOrd_of_mem_omega hn) (by prove_def) hn
  by_cases h : n = ∅
  · rw [h, hfe_empty]; exact ord_mem_Vs isLim_omega empty_mem_omega
  · obtain ⟨m, k, hm, hk, rfl⟩ := exists_pr hn h
    obtain ⟨h1, h2⟩ := mem_pr hm hk
    have h3 := ih m h1 hm
    rw [hfe_pr hm hk]; exact union_mem_Vs isLim_omega (ih k h2 hk) (upair_mem_Vs isLim_omega h3 h3)

/-- Induction on the length of a finite sequence. -/
theorem FinSeq_induction {M : V} {Q : V → Prop} (h0 : Q ∅) (h1 : ∀ s x, x ∈ M → Q s → Q (snoc s x)) {s : V} (hs : s ∈ FinSeq M)
    (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : Q s := by
  have hQ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => Q (f c) := fun hf => DP.comp₁ hQ hf
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  refine omega_induction (P := fun k => ∀ s, IsFunc s k M → Q s) (by prove_def) (fun s hs => ?_) (fun k hk ih s hs => ?_) hk s hs
  · rwa [show s = ∅ from eq_empty_iff.2 fun p hp => by
      obtain ⟨a, b, ha, -, -⟩ := mem_prod.1 (hs.1 p hp)
      exact notMem_empty a ha]
  · have hk1 : k ∈ succ k := mem_succ.2 (.inr rfl)
    have hsub : k ⊆ succ k := fun i hi => mem_succ.2 (.inl hi)
    have h2 := hs.rst hsub
    have h3 : snoc (rst s k) (app s k) = s := (isFunc_snoc h2 (hs.app_mem hk1)).ext hs fun i hi => by
      rcases mem_succ.1 hi with hi | rfl
      · rw [app_snoc_of_mem h2 (hs.app_mem hk1) hi, hs.app_rst hsub hi]
      · rw [app_snoc_last h2 (hs.app_mem hk1)]
    rw [← h3]
    exact h1 _ _ (hs.app_mem hk1) (ih _ h2)

/-! ### Sets defined from a parameter and an ordinal -/

@[defn] theorem DT.sq₃ {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => sq ![f c, g c, h c] := by
  change DT fun c => snoc (snoc (snoc ∅ (f c)) (g c)) (h c)
  prove_def

@[defnu] theorem UT.sq₃ {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => sq ![f A c, g A c, h A c] := by
  change UT fun A c => snoc (snoc (snoc ∅ (f A c)) (g A c)) (h A c)
  prove_up

/-- `z` is the only element of `V_α` for which the formula with the number `n` holds in `(V_α, ∈)` at `P`, `β` and `z`. -/
def IsDefAt (α β n P z : V) : Prop :=
  P ∈ Vs α ∧ z ∈ Vs α ∧ β ∈ Vs α ∧ ∀ y, y ∈ Vs α → (y = z ↔ sq ![P, β, y] ∈ Sat (Vs α) (hfe n))

@[defn] protected theorem DP.isDefAt {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => IsDefAt (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.IsDefAt; prove_def

/-- The set `z` is ordinal definable from `P`. -/
def IsOD (P z : V) : Prop := ∃ α β n, IsOrd α ∧ IsOrd β ∧ n ∈ (omega : V) ∧ IsDefAt α β n P z

@[defn] protected theorem DP.isOD {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsOD (f c) (g c) := by
  unfold SetModel.IsOD; prove_def

/-- The set that is defined from `P` by the triple `(α, β, n)`, or `∅` if there is none. -/
noncomputable def odc (P α β n : V) : V := sUnion (sep (Vs α) (IsDefAt α β n P))

@[defn] protected theorem DT.odc {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => odc (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.odc; prove_def

theorem IsDefAt.unique {α β n P z z' : V} (h : IsDefAt α β n P z) (h' : IsDefAt α β n P z') : z = z' :=
  (h'.2.2.2 z h.2.1).2 ((h.2.2.2 z h.2.1).1 rfl)

theorem IsDefAt.odc_eq {α β n P z : V} (h : IsDefAt α β n P z) : odc P α β n = z := ext fun x => by
  rw [odc, mem_sUnion]
  constructor
  · rintro ⟨w, hw, hx⟩
    rwa [((mem_sep).1 hw).2.unique h] at hx
  · exact fun hx => ⟨z, (mem_sep).2 ⟨h.2.1, h⟩, hx⟩

theorem IsOD.exists_odc {P z : V} (h : IsOD P z) : ∃ α β n, IsOrd α ∧ IsOrd β ∧ n ∈ (omega : V) ∧ z = odc P α β n :=
  let ⟨α, β, n, hα, hβ, hn, h⟩ := h; ⟨α, β, n, hα, hβ, hn, h.odc_eq.symm⟩

/-! ### The first ordinal definable set in a class -/

/-- The first component of the triple that defines `pick P 𝒜`. -/
noncomputable def pkA (P : V) (𝒜 : V → Prop) : V := lst fun α => ∃ β n z, IsOrd β ∧ n ∈ (omega : V) ∧ IsDefAt α β n P z ∧ 𝒜 z

/-- The second component of the triple that defines `pick P 𝒜`. -/
noncomputable def pkB (P : V) (𝒜 : V → Prop) : V := lst fun β => ∃ n z, n ∈ (omega : V) ∧ IsDefAt (pkA P 𝒜) β n P z ∧ 𝒜 z

/-- The third component of the triple that defines `pick P 𝒜`. -/
noncomputable def pkN (P : V) (𝒜 : V → Prop) : V := lst fun n => ∃ z, n ∈ (omega : V) ∧ IsDefAt (pkA P 𝒜) (pkB P 𝒜) n P z ∧ 𝒜 z

/-- The set in the class `𝒜` that is defined from `P` by the first possible triple of ordinals. -/
noncomputable def pick (P : V) (𝒜 : V → Prop) : V := odc P (pkA P 𝒜) (pkB P 𝒜) (pkN P 𝒜)

section Pick

variable {𝒜 : (Fin n → V) → V → Prop} {f : (Fin n → V) → V}

@[defn] protected theorem DT.pkA (hf : DT f) (h : DP fun c : Fin (n + 1) → V => 𝒜 (Fin.init c) (c (Fin.last n))) : DT fun c => pkA (f c) (𝒜 c) := by
  have h' := @DP.closed₁ _ _ _ 𝒜 h
  unfold SetModel.pkA; prove_def

@[defn] protected theorem DT.pkB (hf : DT f) (h : DP fun c : Fin (n + 1) → V => 𝒜 (Fin.init c) (c (Fin.last n))) : DT fun c => pkB (f c) (𝒜 c) := by
  have h' := @DP.closed₁ _ _ _ 𝒜 h
  have h1 := (DT.pkA hf h).comp_init
  unfold SetModel.pkB; prove_def

@[defn] protected theorem DT.pkN (hf : DT f) (h : DP fun c : Fin (n + 1) → V => 𝒜 (Fin.init c) (c (Fin.last n))) : DT fun c => pkN (f c) (𝒜 c) := by
  have h' := @DP.closed₁ _ _ _ 𝒜 h
  unfold SetModel.pkN; prove_def

@[defn] protected theorem DT.pick (hf : DT f) (h : DP fun c : Fin (n + 1) → V => 𝒜 (Fin.init c) (c (Fin.last n))) : DT fun c => pick (f c) (𝒜 c) :=
  DT.odc hf (.pkA hf h) (.pkB hf h) (.pkN hf h)

end Pick

/-- If some set in the class `𝒜` is ordinal definable from `P`, then `pick P 𝒜` is such a set. -/
theorem pick_spec {P : V} {𝒜 : V → Prop} (h : ∃ z, IsOD P z ∧ 𝒜 z) (h𝒜 : DP fun c : Fin 1 → V => 𝒜 (c 0) := by prove_def) :
    𝒜 (pick P 𝒜) ∧ IsOD P (pick P 𝒜) := by
  have h' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => 𝒜 (f c) := fun hf => DP.comp₁ h𝒜 hf
  obtain ⟨z, ⟨α, β, n, hα, hβ, hn, h1⟩, hz⟩ := h
  obtain ⟨hα, ⟨β, n, z, hβ, hn, h1, hz⟩, -⟩ := lst_spec (P := fun α => ∃ β n z, IsOrd β ∧ n ∈ (omega : V) ∧ IsDefAt α β n P z ∧ 𝒜 z) hα ⟨β, n, z, hβ, hn, h1, hz⟩
  obtain ⟨hβ, ⟨n, z, hn, h1, hz⟩, -⟩ := lst_spec (P := fun β => ∃ n z, n ∈ (omega : V) ∧ IsDefAt (pkA P 𝒜) β n P z ∧ 𝒜 z) hβ ⟨n, z, hn, h1, hz⟩
  obtain ⟨-, ⟨z, hn, h1, hz⟩, -⟩ := lst_spec (P := fun n => ∃ z, n ∈ (omega : V) ∧ IsDefAt (pkA P 𝒜) (pkB P 𝒜) n P z ∧ 𝒜 z) (isOrd_of_mem_omega hn) ⟨z, hn, h1, hz⟩
  have h2 : pick P 𝒜 = z := h1.odc_eq
  exact h2 ▸ ⟨hz, _, _, _, hα, hβ, hn, h1⟩

/-! ### Uniform definability -/

section Uniform

@[defnu] protected theorem UT.hfe {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => hfe (f A c) := by unfold SetModel.hfe; prove_up

@[defnu] protected theorem UP.isDefAt {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => IsDefAt (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.IsDefAt; prove_up

@[defnu] protected theorem UP.isOD {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UP fun A c => IsOD (f A c) (g A c) := by
  unfold SetModel.IsOD; prove_up

@[defnu] protected theorem UT.odc {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => odc (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.odc; prove_up

variable {𝒜 : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.pkA (hf : UT f) (h : UP fun A (c : Fin (n + 1) → A) => 𝒜 A (Fin.init c) (c (Fin.last n))) :
    UT fun A c => pkA (f A c) (𝒜 A c) := by
  have h' := @UP.closed₁ _ 𝒜 h
  unfold SetModel.pkA; prove_up

@[defnu] protected theorem UT.pkB (hf : UT f) (h : UP fun A (c : Fin (n + 1) → A) => 𝒜 A (Fin.init c) (c (Fin.last n))) :
    UT fun A c => pkB (f A c) (𝒜 A c) := by
  have h' := @UP.closed₁ _ 𝒜 h
  unfold SetModel.pkB; prove_up

@[defnu] protected theorem UT.pkN (hf : UT f) (h : UP fun A (c : Fin (n + 1) → A) => 𝒜 A (Fin.init c) (c (Fin.last n))) :
    UT fun A c => pkN (f A c) (𝒜 A c) := by
  have h' := @UP.closed₁ _ 𝒜 h
  unfold SetModel.pkN; prove_up

@[defnu] protected theorem UT.pick (hf : UT f) (h : UP fun A (c : Fin (n + 1) → A) => 𝒜 A (Fin.init c) (c (Fin.last n))) :
    UT fun A c => pick (f A c) (𝒜 A c) := .odc hf (.pkA hf h) (.pkB hf h) (.pkN hf h)

end Uniform

/-! ### Closure under uniformly definable functions -/

namespace IsOD

variable {P Q z : V}

/-- A set that a formula defines in `V` from `P` and an ordinal is ordinal definable from `P`. -/
theorem of_formula (ψ : L.BoundedFormula Empty 3) {β : V} (hβ : IsOrd β) (h : ∀ y, y = z ↔ ψ.Realize Empty.elim ![P, β, y]) : IsOD P z := by
  obtain ⟨α₀, hα₀, hc⟩ := exists_Vs_bound ![P, β, z]
  obtain ⟨Θ, hΘ, h1, -, h2⟩ := exists_reflects isReg_omega hα₀ [⟨3, ψ⟩]
  have h3 := Vs_mono hα₀ hΘ.1 (hΘ.1.1 _ h1)
  obtain ⟨n, hn, h4⟩ := exists_hfe (code_mem_Vs (V := V) ψ)
  have hP := h3 _ (hc 0); have hβ' := h3 _ (hc 1); have hz := h3 _ (hc 2)
  refine ⟨Θ, β, n, hΘ.1, hβ, hn, hP, hz, hβ', fun y hy => ?_⟩
  have h5 : ∀ i, (![P, β, y] : Fin 3 → V) i ∈ Vs Θ := fun i => by fin_cases i <;> [exact hP; exact hβ'; exact hy]
  rw [h4, sq_mem_Sat ψ h5, h2 ⟨3, ψ⟩ (by simp) _ h5, h y]

private theorem of_UT₂ {g : ∀ A : ZModel.{u}, (Fin 2 → A) → A} (hg : UT g) {β : V} (hβ : IsOrd β) : IsOD P (g ⟨V⟩ ![P, β]) := by
  obtain ⟨φ, h⟩ := hg
  refine of_formula φ hβ fun y => ?_
  rw [← h ⟨V⟩ ![P, β, y], show ![P, β] = Fin.init ![P, β, y] from funext fun i => by fin_cases i <;> rfl]
  rfl

private theorem of_UT' : ∀ {k : ℕ} {g : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → A}, UT g → ∀ {c : Fin (k + 1) → V},
    (∀ i : Fin k, IsOD (c 0) (c i.succ)) → IsOD (c 0) (g ⟨V⟩ c)
  | 0, g, hg, c, _ => by
      have h := of_UT₂ (P := c 0) (hg.subst (t := fun _ _ (d : Fin 2 → _) => d 0) fun _ => .var 0) isOrd_empty
      rwa [show (fun _ : Fin 1 => (![c 0, ∅] : Fin 2 → V) 0) = c from funext fun i => by fin_cases i; rfl] at h
  | k + 1, g, hg, c, hc => by
      by_contra hcon
      let 𝒜 : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → A → Prop := fun A d z => ¬ IsOD (d 0) (g A (Fin.snoc d z))
      have h𝒜 : UP fun A (d : Fin (k + 2) → A) => 𝒜 A (Fin.init d) (d (Fin.last (k + 1))) :=
        (UP.not (UP.isOD (.var (Fin.castSucc 0)) hg)).congr fun A d => by simp only [𝒜, Fin.snoc_init_self]; rfl
      have hg' : UT fun A (d : Fin (k + 1) → A) => g A (Fin.snoc d (pick (d 0) (𝒜 A d))) :=
        UT.closed₁' (F := fun A d z => g A (Fin.snoc d z)) (by simpa only [Fin.snoc_init_self] using hg) (t := fun i _ d => d i) (fun i => .var i)
          (.pick (.var 0) h𝒜)
      have h1 := of_UT' hg' (c := Fin.init c) fun i => hc i.castSucc
      refine (pick_spec (P := c 0) (𝒜 := 𝒜 ⟨V⟩ (Fin.init c)) ⟨c (Fin.last _), hc (Fin.last k), ?_⟩ ((h𝒜.dp ⟨V⟩).fix _)).1 h1
      change ¬ IsOD (c 0) (g ⟨V⟩ (Fin.snoc (Fin.init c) (c (Fin.last _))))
      rwa [Fin.snoc_init_self]

/-- **Closure under uniformly definable functions.** -/
theorem of_UT {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : UT f) {c : Fin k → V} (hc : ∀ i, IsOD P (c i)) : IsOD P (f ⟨V⟩ c) :=
  of_UT' (hf.rename Fin.succ) (c := Fin.cons P c) hc

/-- A set that is the only one with a uniformly definable property is ordinal definable from the parameters of the property. -/
theorem of_UP {k : ℕ} {Φ : ∀ A : ZModel.{u}, (Fin k → A) → A → Prop} (hΦ : UP fun A (c : Fin (k + 1) → A) => Φ A (Fin.init c) (c (Fin.last k)))
    {c : Fin k → V} (hc : ∀ i, IsOD P (c i)) (h : ∀ y, Φ ⟨V⟩ c y ↔ y = z) : IsOD P z := by
  have hΦ' := @UP.closed₁ _ Φ hΦ
  have h1 := of_UT (f := fun A c => sUnion (sep (Vs (lst fun α => ∃ y, y ∈ Vs α ∧ Φ A c y)) (Φ A c))) (by prove_up) hc
  obtain ⟨-, ⟨y, hy, hy'⟩, -⟩ := lst_spec (P := fun α => ∃ y, y ∈ Vs α ∧ Φ ⟨V⟩ c y) (isOrd_rk z).succ ⟨z, mem_Vs_succ_rk z, (h z).2 rfl⟩
    (by have h2 := @DP.closed₁ V _ _ (Φ ⟨V⟩) (hΦ.dp ⟨V⟩); prove_def)
  obtain rfl := (h y).1 hy'
  rwa [show sUnion (sep (Vs (lst fun α => ∃ y, y ∈ Vs α ∧ Φ ⟨V⟩ c y)) (Φ ⟨V⟩ c)) = y from ext fun x => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨w, hw, hx⟩
      rwa [(h w).1 ((mem_sep ((hΦ.dp ⟨V⟩).fix c)).1 hw).2] at hx
    · exact fun hx => ⟨y, (mem_sep ((hΦ.dp ⟨V⟩).fix c)).2 ⟨hy, hy'⟩, hx⟩] at h1

theorem self (P : V) : IsOD P P := of_UT₂ (g := fun _ c => c 0) (.var 0) isOrd_empty

theorem ord {α : V} (hα : IsOrd α) : IsOD P α := of_UT₂ (g := fun _ c => c 1) (.var 1) hα

/-- The value of a uniformly definable operation of one variable. -/
theorem op₁ {F : ∀ A : ZModel.{u}, A → A} (hF : UT fun A (c : Fin 1 → A) => F A (c 0)) {x : V} (hx : IsOD P x) : IsOD P (F ⟨V⟩ x) :=
  of_UT hF (c := ![x]) fun i => by fin_cases i; exact hx

/-- The value of a uniformly definable operation of two variables. -/
theorem op₂ {F : ∀ A : ZModel.{u}, A → A → A} (hF : UT fun A (c : Fin 2 → A) => F A (c 0) (c 1)) {x y : V} (hx : IsOD P x) (hy : IsOD P y) :
    IsOD P (F ⟨V⟩ x y) := of_UT hF (c := ![x, y]) fun i => by fin_cases i <;> [exact hx; exact hy]

/-- The value of a uniformly definable operation of three variables. -/
theorem op₃ {F : ∀ A : ZModel.{u}, A → A → A → A} (hF : UT fun A (c : Fin 3 → A) => F A (c 0) (c 1) (c 2)) {x y z : V} (hx : IsOD P x) (hy : IsOD P y)
    (hz : IsOD P z) : IsOD P (F ⟨V⟩ x y z) := of_UT hF (c := ![x, y, z]) fun i => by fin_cases i <;> [exact hx; exact hy; exact hz]

/-- **Transitivity.** -/
theorem trans (h : IsOD P Q) (h' : IsOD Q z) : IsOD P z := by
  obtain ⟨α, β, n, hα, hβ, hn, rfl⟩ := h'.exists_odc
  refine of_UT (f := fun _ c => SetModel.odc (c 0) (c 1) (c 2) (c 3)) (by prove_up) (c := ![Q, α, β, n]) fun i => ?_
  fin_cases i <;> [exact h; exact ord hα; exact ord hβ; exact ord (isOrd_of_mem_omega hn)]

theorem odc {α β n : V} (hα : IsOrd α) (hβ : IsOrd β) (hn : n ∈ (omega : V)) : IsOD P (SetModel.odc P α β n) := by
  refine of_UT (f := fun _ c => SetModel.odc (c 0) (c 1) (c 2) (c 3)) (by prove_up) (c := ![P, α, β, n]) fun i => ?_
  fin_cases i <;> [exact self P; exact ord hα; exact ord hβ; exact ord (isOrd_of_mem_omega hn)]

theorem empty : IsOD P ∅ := ord isOrd_empty

theorem omega : IsOD P (omega : V) := ord isOrd_omega

theorem upair {x y : V} (hx : IsOD P x) (hy : IsOD P y) : IsOD P (upair x y) := op₂ (F := fun _ x y => SetModel.upair x y) (by prove_up) hx hy

theorem opair {x y : V} (hx : IsOD P x) (hy : IsOD P y) : IsOD P (opair x y) := op₂ (F := fun _ x y => SetModel.opair x y) (by prove_up) hx hy

theorem union {x y : V} (hx : IsOD P x) (hy : IsOD P y) : IsOD P (x ∪ y) := op₂ (F := fun _ x y => x ∪ y) (by prove_up) hx hy

theorem inter {x y : V} (hx : IsOD P x) (hy : IsOD P y) : IsOD P (x ∩ y) := op₂ (F := fun _ x y => x ∩ y) (by prove_up) hx hy

theorem app {x y : V} (hx : IsOD P x) (hy : IsOD P y) : IsOD P (app x y) := op₂ (F := fun _ x y => SetModel.app x y) (by prove_up) hx hy

theorem sUnion {x : V} (hx : IsOD P x) : IsOD P (sUnion x) := op₁ (F := fun _ x => SetModel.sUnion x) (by prove_up) hx

theorem power {x : V} (hx : IsOD P x) : IsOD P (power x) := op₁ (F := fun _ x => SetModel.power x) (by prove_up) hx

theorem Vs {x : V} (hx : IsOD P x) : IsOD P (Vs x) := op₁ (F := fun _ x => SetModel.Vs x) (by prove_up) hx

theorem of_opair_left (h : IsOD P z) : IsOD (SetModel.opair P Q) z :=
  trans (by simpa using op₁ (F := fun _ x => SetModel.pfst x) (by prove_up) (self (SetModel.opair P Q))) h

theorem of_opair_right (h : IsOD Q z) : IsOD (SetModel.opair P Q) z :=
  trans (by simpa using op₁ (F := fun _ x => SetModel.psnd x) (by prove_up) (self (SetModel.opair P Q))) h

/-- A set that is ordinal definable without a parameter is ordinal definable from every set. -/
theorem of_empty (h : IsOD ∅ z) : IsOD P z := trans empty h

/-- Every hereditarily finite set is ordinal definable. -/
theorem of_mem_Vs_omega (h : z ∈ SetModel.Vs (SetModel.omega : V)) : IsOD P z := by
  obtain ⟨n, hn, rfl⟩ := exists_hfe h
  exact op₁ (F := fun _ x => hfe x) (by prove_up) (ord (isOrd_of_mem_omega hn))

/-- Finite sequences of ordinal definable sets are ordinal definable. -/
theorem of_mem_FinSeq {M s : V} (hM : ∀ x, x ∈ M → IsOD P x) (hs : s ∈ FinSeq M) : IsOD P s :=
  FinSeq_induction empty (fun _ _ hx ih => op₂ (F := fun _ s x => snoc s x) (by prove_up) ih (hM _ hx)) hs

/-- The part of an ordinal definable set that a uniformly definable property gives. -/
theorem sep {k : ℕ} {Φ : ∀ A : ZModel.{u}, (Fin k → A) → A → Prop} (hΦ : UP fun A (c : Fin (k + 1) → A) => Φ A (Fin.init c) (c (Fin.last k)))
    {c : Fin k → V} (hc : ∀ i, IsOD P (c i)) (hz : IsOD P z) : IsOD P (sep z (Φ ⟨V⟩ c)) := by
  have hΦ' := @UP.closed₁ _ Φ hΦ
  have h := of_UT (f := fun A (d : Fin (k + 1) → A) => SetModel.sep (d (Fin.last k)) (Φ A fun i => d i.castSucc)) (by prove_up)
    (c := Fin.snoc c z) (Fin.lastCases (by simpa using hz) fun i => by simpa using hc i)
  simpa using h

end IsOD

end SetModel
