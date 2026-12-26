module

public import UltimateL.Basic.HODWoodin.LevelFacts

/-!
# The reflection function

Let `S` be a structure on `V_Θ` with a surjection of the reals onto each ordinal below `Θ`, as in `LevelFacts`. The ordinal
`κ` is the supremum of the least stages at which the true statements about a real are satisfied. Every true `Σ₁` statement with real parameters has a
witness in `V_κ`.

## Main results

* `kp_mem`, `isStg_kp`, `kp_cof`: `κ` is a stage below `Θ` and has uncountable cofinality.
* `stability`: a `Σ₁` statement with real parameters that has a witness in `V_Θ` has one in `V_κ`.
* `Ff`, `Ff_mem_kp`: the function `F : κ → κ`. Let `ϑ` be the least stage for which there are an ordinal `λ ∈ ϑ` and a real `z` such that some level up to `ϑ`
  satisfies the statement with the code `z` about `λ` and `d`, and none does about `F e` and `e` with `e ∈ d`. Then `F d` is the least such `λ`.
* `exists_reflection`: a statement with a real parameter about an ordinal `λ ∈ Θ` and `κ` that is satisfied by a level is satisfied by
  a level for `F d` and `d`, for some `d ∈ κ`.
* `Ae`: the filter on `κ` that these statements generate, for a given `λ`. `ae_of_sg` is the reflection of a `Σ₁` statement, `Ae.exists` says that the filter is
  proper, and `Ae.forall_nat` that it is countably complete.
* `yv Θ S l y d`: the ordinal with the code `y` below `F d`, or below `λ` for `d = κ`. Its equalities and memberships at `κ` hold for almost all `d`.

## References

* [KW] P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory, Section 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n k : ℕ}

/-! ### The ordinal `κ` -/

section Defs

variable [IsZF V]

/-- The least stage that satisfies the statement with the code `z`. -/
noncomputable def gz (Θ S z : V) : V := lst fun γ => γ ∈ Θ ∧ Wt S γ z ∅ ∅

@[defn] protected theorem DT.gz {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => gz (f c) (g c) (h c) := by unfold SetModel.gz; prove_def

/-- The supremum of the least stages of the true statements about a real. -/
noncomputable def kp (Θ S : V) : V := bigU (sep (Rl V) fun z => Tr Θ S z ∅ ∅) (gz Θ S)

@[defn] protected theorem DT.kp {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => kp (f c) (g c) := by unfold SetModel.kp; prove_def

theorem mem_kp {Θ S β : V} : β ∈ kp Θ S ↔ ∃ z, (z ∈ Rl V ∧ Tr Θ S z ∅ ∅) ∧ β ∈ gz Θ S z := by
  rw [kp, mem_bigU]
  exact exists_congr fun z => and_congr_left fun _ => mem_sep

/-! ### The function `F` -/

/-- A level up to `γ` satisfies the statement with the code `z`. -/
def WtB (S γ z l d : V) : Prop := ∃ β, β ∈ succ γ ∧ Wt S β z l d

@[defn] protected theorem DP.wtB {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => WtB (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.WtB; prove_def

/-- For some code `z` the levels up to `γ` satisfy the statement about `l` and `d`, and not about `f e` and `e` for `e ∈ d`. -/
def Cd (S d f γ l : V) : Prop := ∃ z, z ∈ Rl V ∧ WtB S γ z l d ∧ ∀ e, e ∈ d → ¬ WtB S γ z (app f e) e

@[defn] protected theorem DP.cd {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => Cd (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.Cd; prove_def

/-- One step of the recursion: the least stage `γ` with `Cd S d f γ l` for some `l ∈ γ`. -/
noncomputable def vst (Θ S d f : V) : V := lst fun γ => γ ∈ Stg Θ ∧ ∃ l, l ∈ γ ∧ Cd S d f γ l

@[defn] protected theorem DT.vst {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => vst (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.vst; prove_def

/-- One step of the recursion: the least `l` for the stage `vst Θ S d f`. -/
noncomputable def fst' (Θ S d f : V) : V := lst fun l => l ∈ vst Θ S d f ∧ Cd S d f (vst Θ S d f) l

@[defn] protected theorem DT.fst' {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => fst' (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.fst'; prove_def

/-- The reflection function. -/
noncomputable def Ff (Θ S d : V) : V := recV (fst' Θ S) d

@[defn] protected theorem DT.Ff {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => Ff (f₁ c) (f₂ c) (f₃ c) := by
  unfold SetModel.Ff; prove_def

/-- The stage that belongs to the value `Ff Θ S d`. -/
noncomputable def vt (Θ S d : V) : V := vst Θ S d (lam d (Ff Θ S))

@[defn] protected theorem DT.vt {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DT fun c => vt (f₁ c) (f₂ c) (f₃ c) := by
  unfold SetModel.vt; prove_def

theorem Ff_eq (Θ S d : V) : Ff Θ S d = fst' Θ S d (lam d (Ff Θ S)) := recV_eq d

/-- The recursion has a value at `d`. -/
def Ok (Θ S d : V) : Prop := ∃ γ, γ ∈ Stg Θ ∧ ∃ l, l ∈ γ ∧ Cd S d (lam d (Ff Θ S)) γ l

@[defn] protected theorem DP.ok {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DP fun c => Ok (f₁ c) (f₂ c) (f₃ c) := by
  unfold SetModel.Ok; prove_def

theorem Cd.congr {S d f g γ l : V} (h : ∀ e, e ∈ d → app f e = app g e) : Cd S d f γ l ↔ Cd S d g γ l :=
  exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun e => forall_congr' fun he => by rw [h e he]

/-- The stage `θ` and the value of `f` at `d` satisfy the recursion at `d`. -/
def PrF (S d f θ : V) : Prop := IsStg θ ∧ app f d ∈ θ ∧ Cd S d f θ (app f d) ∧ (∀ γ, γ ∈ θ → IsStg γ → ∀ l, l ∈ γ → ¬ Cd S d f γ l) ∧
  ∀ l, l ∈ app f d → ¬ Cd S d f θ l

end Defs

section Kappa

variable [IsZFC V] {Θ S : V} (D : Dat Θ S)

include D

theorem gz_spec {z : V} (h : Tr Θ S z ∅ ∅) : gz Θ S z ∈ Θ ∧ Wt S (gz Θ S z) z ∅ ∅ ∧ ∀ γ, γ ∈ gz Θ S z → ¬ Wt S γ z ∅ ∅ := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨-, h1, h2⟩ := lst_spec (P := fun γ => γ ∈ Θ ∧ Wt S γ z ∅ ∅) (D.card.isOrd.mem hγ.1) hγ
  exact ⟨h1.1, h1.2, fun γ hγ h3 => h2 γ hγ ⟨D.card.isOrd.trans hγ h1.1, h3⟩⟩

theorem gz_subset {z γ : V} (h : γ ∈ Θ) (h' : Wt S γ z ∅ ∅) : gz Θ S z ⊆ γ :=
  lst_subset (P := fun γ => γ ∈ Θ ∧ Wt S γ z ∅ ∅) (D.card.isOrd.mem h) ⟨h, h'⟩

theorem empty_mem_VΘ : (∅ : V) ∈ Vs Θ := (Fn.empty (k := 0) (M := fun _ => True) D).1 Fin.elim0 (fun i => i.elim0) trivial

/-- A true statement `∃ y, R y` has a witness in the least stage that satisfies some code. -/
theorem exists_gz {N R : V → Prop} (h : Sg Θ S (fun c : Fin 1 → V => N (c 0)) fun c => R (c 0)) (hN : ∀ y, y ∈ Vs Θ → N y) (hR : ∃ y, y ∈ Vs Θ ∧ R y) :
    ∃ z, z ∈ Rl V ∧ Tr Θ S z ∅ ∅ ∧ ∃ y, y ∈ Vs (gz Θ S z) ∧ R y := by
  obtain ⟨m, hm, r, hr, h1⟩ := Sg.exists_code_ex D (N := fun _ _ _ y => N y) (R := fun _ _ _ y => R y) (h.comp₁ D (.var D 3) fun _ _ h => h)
  have h0 := empty_mem_VΘ D
  obtain ⟨h2, h3⟩ := h1 r hr ∅ ∅ h0 h0 hN
  have h4 := h2.1 hR
  obtain ⟨h5, h6, -⟩ := gz_spec D h4
  exact ⟨_, mk_mem hm (jn_mem hr hr), h4, h3 _ h5 h6⟩

theorem exists_gz_mem {z : V} (hz : z ∈ Rl V) (h : Tr Θ S z ∅ ∅) : ∃ z', z' ∈ Rl V ∧ Tr Θ S z' ∅ ∅ ∧ gz Θ S z ∈ gz Θ S z' := by
  obtain ⟨γ, hγ, h1⟩ := h
  obtain ⟨z', hz', h2, y, hy, h3⟩ := exists_gz D (N := fun _ => True) (R := fun y => Wt S y z ∅ ∅) (Dl.wt D (.var D 0) (.real D hz) (.empty D) (.empty D)).1
    (fun _ _ => trivial) ⟨γ, ord_mem_Vs (Fn.isLim D) hγ, h1⟩
  have h4 := (gz_spec D h2).2.1.1.isOrd
  have h5 : y ∈ gz Θ S z' := by rw [← rk_ord h3.1.isOrd]; exact (mem_Vs h4).1 hy
  exact ⟨z', hz', h2, (isOrd_lst _).mem_of_subset_of_mem h4 (gz_subset D (D.card.isOrd.trans h5 (gz_spec D h2).1) h3) h5⟩

theorem kp_mem_Stg : kp Θ S ∈ Stg Θ := by
  have hO : IsOrd (kp Θ S) := isOrd_sUnion fun x hx => by
    obtain ⟨z, -, rfl⟩ := (mem_repl).1 hx; exact isOrd_lst _
  have h1 : kp Θ S ∈ Θ := by
    obtain ⟨β, hβ, h1⟩ := D.card.bounded (a := sep (Rl V) fun z => Tr Θ S z ∅ ∅) (SmallCard.subset (fun x hx => ((mem_sep).1 hx).1) D.real) (F := gz Θ S) (by prove_def)
      fun z hz => (gz_spec D ((mem_sep).1 hz).2).1
    refine hO.mem_of_subset_of_mem D.card.isOrd (fun x hx => ?_) hβ
    obtain ⟨z, hz, h2⟩ := mem_kp.1 hx
    exact (D.card.isOrd.mem hβ).trans h2 (h1 z ((mem_sep).2 hz))
  have h2 : ∀ {z}, z ∈ Rl V → Tr Θ S z ∅ ∅ → gz Θ S z ∈ kp Θ S := fun hz h => let ⟨z', hz', h3, h4⟩ := exists_gz_mem D hz h; mem_kp.2 ⟨z', ⟨hz', h3⟩, h4⟩
  have h3 : ∀ x, x ∈ kp Θ S → ∃ γ, γ ∈ kp Θ S ∧ x ∈ γ ∧ IsStg γ := fun x hx => by
    obtain ⟨z, ⟨hz, h3⟩, h4⟩ := mem_kp.1 hx
    exact ⟨_, h2 hz h3, h4, (gz_spec D h3).2.1.1⟩
  obtain ⟨z, hz, h4, -⟩ := exists_gz D (N := fun _ => True) (R := fun y => y = y) (Dl.eq D (.var D 0) (.var D 0)).1 (fun _ _ => trivial) ⟨∅, empty_mem_VΘ D, rfl⟩
  have h5 := h2 hz h4
  refine mem_Stg.2 ⟨h1, ⟨hO, ⟨_, h5⟩, fun β hβ => ?_⟩, hO.trans (gz_spec D h4).2.1.1.2.1 h5, fun β hβ => ?_⟩
  · obtain ⟨γ, hγ, h6, h7⟩ := h3 β hβ
    exact hO.trans (h7.isLim.2.2 _ h6) hγ
  · obtain ⟨γ, hγ, h6, h7⟩ := h3 β hβ
    exact ⟨γ, hγ, h6, h7.isLim⟩

theorem kp_mem : kp Θ S ∈ Θ := (mem_Stg.1 (kp_mem_Stg D)).1

theorem isStg_kp : IsStg (kp Θ S) := (mem_Stg.1 (kp_mem_Stg D)).2

theorem gz_mem_kp {z : V} (hz : z ∈ Rl V) (h : Tr Θ S z ∅ ∅) : gz Θ S z ∈ kp Θ S :=
  let ⟨z', hz', h3, h4⟩ := exists_gz_mem D hz h; mem_kp.2 ⟨z', ⟨hz', h3⟩, h4⟩

/-- **Stability.** A true statement `∃ y, R y` has a witness in `V_κ`. The parameters of `R` are reals and ordinals below `κ` (`fn_below`). -/
theorem stability {N R : V → Prop} (h : Sg Θ S (fun c : Fin 1 → V => N (c 0)) fun c => R (c 0)) (hN : ∀ y, y ∈ Vs Θ → N y) (hR : ∃ y, y ∈ Vs Θ ∧ R y) :
    ∃ y, y ∈ Vs (kp Θ S) ∧ R y := by
  obtain ⟨z, hz, h1, y, hy, h2⟩ := exists_gz D h hN hR
  exact ⟨y, Vs_mono_mem (isStg_kp D).isOrd (gz_mem_kp D hz h1) _ hy, h2⟩

theorem fn_gz {M : (Fin k → V) → Prop} {f : (Fin k → V) → V} (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → Tr Θ S (f c) ∅ ∅) : Fn Θ S M fun c => gz Θ S (f c) := by
  refine Fn.comp₁ D (N := fun z => Tr Θ S z ∅ ∅) (.of_graph (G := fun c => Wt S (c 1) (c 0) ∅ ∅ ∧ ∀ γ, γ ∈ c 1 → ¬ Wt S γ (c 0) ∅ ∅)
    (fun c _ h => ord_mem_Vs (Fn.isLim D) (gz_spec D h).1) (Dl.and D (by prove_dl) (.ball D (.var D 1) (fun c hc h => D.sizeLt (D.ord_mem h.2.1.isOrd (hc 1))) (by prove_dl))).1
      fun c y hc hy h => ?_) hf hM
  change _ ↔ Wt S y (c 0) ∅ ∅ ∧ ∀ γ, γ ∈ y → ¬ Wt S γ (c 0) ∅ ∅
  constructor
  · rintro rfl; exact (gz_spec D h).2
  · rintro ⟨h1, h2⟩
    exact Subset.antisymm (((isOrd_lst _).mem_or_subset h1.1.isOrd).resolve_left fun h3 => h2 _ h3 (gz_spec D h).2.1) (gz_subset D (D.ord_mem h1.1.isOrd hy) h1)

/-- The ordinals below `κ` are values of functions with a witness at reals, so they can be used as parameters. -/
theorem fn_below {M : (Fin k → V) → Prop} {β : V} (hβ : β ∈ kp Θ S) : Fn Θ S M fun _ => β := by
  obtain ⟨z, ⟨hz, h1⟩, h2⟩ := mem_kp.1 hβ
  obtain ⟨x, hx, rfl⟩ := D.onto _ (gz_spec D h1).1 β h2
  exact .pv D (fn_gz D (.real D hz) fun _ _ _ => h1) (.real D hx) fun _ _ _ => ⟨(gz_spec D h1).1, hx⟩

/-- `κ` has uncountable cofinality. -/
theorem kp_cof {f : V} (hf : IsFunc f omega (kp Θ S)) : ∃ β, β ∈ kp Θ S ∧ ∀ i, i ∈ (omega : V) → app f i ∈ β := by
  obtain ⟨g, hg, h1⟩ := exists_fn (R := fun i z => (z ∈ Rl V ∧ Tr Θ S z ∅ ∅) ∧ app f i ∈ gz Θ S z) omega fun i hi => mem_kp.1 (hf.app_mem hi)
  obtain ⟨x, hx, h2⟩ := exists_row (hg.isFunc fun i hi => (h1 i hi).1.1)
  have hO := (isStg_kp D).isOrd
  obtain ⟨β, hβ, h3, h4⟩ := stability D (N := fun _ => True) (R := fun y => IsOrd y ∧ ∀ i, i ∈ (omega : V) → ∃ γ, γ ∈ y ∧ Wt S γ (row i x) ∅ ∅)
    (Dl.and D (by prove_dl) (.ball D (.omega D) (fun _ _ _ => D.card.omega_lt) (.bex D (by prove_dl) (fun c hc h => D.sizeLt (D.ord_mem h.1.2 (hc 0))) (by prove_dl)))).1
    (fun _ _ => trivial) ⟨kp Θ S, ord_mem_Vs (Fn.isLim D) (kp_mem D), hO, fun i hi => ⟨_, gz_mem_kp D (h1 i hi).1.1 (h1 i hi).1.2, by
      rw [h2 i hi]; exact (gz_spec D (h1 i hi).1.2).2.1⟩⟩
  have h5 : β ∈ kp Θ S := by rw [← rk_ord h3]; exact (mem_Vs hO).1 hβ
  refine ⟨β, h5, fun i hi => ?_⟩
  obtain ⟨γ, hγ, h6⟩ := h4 i hi
  rw [h2 i hi] at h6
  exact h3.trans (gz_subset D (D.card.isOrd.trans hγ (D.card.isOrd.trans h5 (kp_mem D))) h6 _ (h1 i hi).2) hγ

/-! ### The recursion -/

theorem ok_spec {d : V} (h : Ok Θ S d) : vt Θ S d ∈ Stg Θ ∧ Ff Θ S d ∈ vt Θ S d ∧ Cd S d (lam d (Ff Θ S)) (vt Θ S d) (Ff Θ S d) ∧
    (∀ γ, γ ∈ vt Θ S d → IsStg γ → ∀ l, l ∈ γ → ¬ Cd S d (lam d (Ff Θ S)) γ l) ∧ ∀ l, l ∈ Ff Θ S d → ¬ Cd S d (lam d (Ff Θ S)) (vt Θ S d) l := by
  obtain ⟨γ, hγ⟩ := h
  have hO := D.card.isOrd
  obtain ⟨-, ⟨h1, l, hl⟩, h2⟩ := lst_spec (P := fun γ => γ ∈ Stg Θ ∧ ∃ l, l ∈ γ ∧ Cd S d (lam d (Ff Θ S)) γ l) (mem_Stg.1 hγ.1).2.isOrd hγ
  obtain ⟨-, ⟨h3, h4⟩, h5⟩ := lst_spec (P := fun l => l ∈ vst Θ S d (lam d (Ff Θ S)) ∧ Cd S d (lam d (Ff Θ S)) (vst Θ S d (lam d (Ff Θ S))) l)
    ((mem_Stg.1 h1).2.isOrd.mem hl.1) hl
  rw [Ff_eq Θ S d]
  refine ⟨h1, h3, h4, fun γ hγ h6 l hl h7 => h2 γ hγ ⟨mem_Stg.2 ⟨hO.trans hγ (mem_Stg.1 h1).1, h6⟩, l, hl, h7⟩, fun l hl h6 => h5 l hl ⟨?_, h6⟩⟩
  exact (mem_Stg.1 h1).2.isOrd.trans hl h3

theorem pr_iff {d f θ : V} (hf : ∀ e, e ∈ d → app f e = Ff Θ S e) (hθ : θ ∈ Θ) : PrF S d f θ ↔ Ok Θ S d ∧ θ = vt Θ S d ∧ app f d = Ff Θ S d := by
  have h1 : ∀ {γ l}, Cd S d f γ l ↔ Cd S d (lam d (Ff Θ S)) γ l := fun {γ l} => Cd.congr fun e he => by rw [hf e he, app_lam he]
  unfold PrF
  simp only [h1]
  constructor
  · rintro ⟨h2, h3, h4, h5, h6⟩
    have h7 : Ok Θ S d := ⟨θ, mem_Stg.2 ⟨hθ, h2⟩, _, h3, h4⟩
    obtain ⟨h8, h9, h10, h11, h12⟩ := ok_spec D h7
    have h13 := (mem_Stg.1 h8).2
    obtain rfl : θ = vt Θ S d := (h2.isOrd.trichotomy h13.isOrd).elim (fun h => (h11 _ h h2 _ h3 h4).elim) fun h => h.elim id fun h => (h5 _ h h13 _ h9 h10).elim
    refine ⟨h7, rfl, ((h2.isOrd.mem h3).trichotomy (h2.isOrd.mem h9)).elim (fun h => (h12 _ h h4).elim) fun h => h.elim id fun h => (h6 _ h h10).elim⟩
  · rintro ⟨h2, rfl, h3⟩
    rw [h3]
    obtain ⟨h4, h5⟩ := ok_spec D h2
    exact ⟨(mem_Stg.1 h4).2, h5⟩

theorem dl_wtB {M : (Fin k → V) → Prop} {f g h i : (Fin k → V) → V} (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hh : Fn Θ S M h) (hi : Fn Θ S M i)
    (hM : ∀ c, Tpl Θ c → M c → f c ∈ Θ) : Dl Θ S M fun c => WtB S (f c) (g c) (h c) (i c) :=
  .bex D (.succ D hf) (fun c hc h => D.sizeLt (D.card.succ_mem (hM c hc h))) (.wt D (.var D _) (hg.weak D) (hh.weak D) (hi.weak D))

theorem dl_cd {M : (Fin k → V) → Prop} {f g h i : (Fin k → V) → V} (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hh : Fn Θ S M h) (hi : Fn Θ S M i)
    (hM : ∀ c, Tpl Θ c → M c → f c ∈ Θ ∧ h c ∈ Θ) : Dl Θ S M fun c => Cd S (f c) (g c) (h c) (i c) := by
  refine Dl.comp₄ D (P := Cd S) (N := fun x _ y _ => x ∈ Θ ∧ y ∈ Θ) (.bex D (.reals D) (fun _ _ _ => D.real) (.and D (dl_wtB D (.var D 2) (.var D 4) (.var D 3) (.var D 0) ?_)
    (.ball D (.var D 0) (fun c _ h => D.sizeLt h.1.1.1) (.not (dl_wtB D (.var D 2) (.var D 4) (.app D (.var D 1) (.var D 5)) (.var D 5) ?_))))) hf hg hh hi hM
  · exact fun _ _ h => h.1.2
  · exact fun _ _ h => h.1.1.1.2

theorem dl_prF {M : (Fin k → V) → Prop} {f g h : (Fin k → V) → V} (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hh : Fn Θ S M h)
    (hM : ∀ c, Tpl Θ c → M c → f c ∈ Θ) : Dl Θ S M fun c => PrF S (f c) (g c) (h c) := by
  refine Dl.comp₃ D (P := PrF S) (N := fun x _ _ => x ∈ Θ) ?_ hf hg hh hM
  have h1 : ∀ {c : Fin 3 → V}, Tpl Θ c → IsStg (c 2) → c 2 ∈ Θ := fun hc h => D.ord_mem h.isOrd (hc 2)
  refine .and D (.isStg D (.var D 2)) (.and D (.mem D (.app D (.var D 1) (.var D 0)) (.var D 2)) (.and D (dl_cd D (.var D 0) (.var D 1) (.var D 2) (.app D (.var D 1) (.var D 0)) ?_)
    (.and D (.ball D (.var D 2) ?_ (.imp D (.isStg D (.var D 3)) (.ball D (.var D 3) ?_ (.not (dl_cd D (.var D 0) (.var D 1) (.var D 3) (.var D 4) ?_)))))
      (.ball D (.app D (.var D 1) (.var D 0)) ?_ (.not (dl_cd D (.var D 0) (.var D 1) (.var D 2) (.var D 3) ?_))))))
  · exact fun c hc h => ⟨h.1.1, h1 hc h.1.2⟩
  · exact fun c hc h => D.sizeLt (h1 hc h.1.1.2)
  · exact fun c hc h => D.sizeLt (D.card.isOrd.trans h.1.2 (h1 hc.init h.1.1.1.1.2))
  · exact fun c hc h => ⟨h.1.1.1.1.1.1, D.card.isOrd.trans h.1.1.2 (h1 hc.init.init h.1.1.1.1.1.2)⟩
  · exact fun c hc h => D.sizeLt (D.card.isOrd.trans h.1.1.2 (h1 hc h.1.1.1.2))
  · exact fun c hc h => ⟨h.1.1.1.1.1, h1 hc.init h.1.1.1.1.2⟩

/-- The recursion has values up to `d`. -/
def OkUp (Θ S d : V) : Prop := d ∈ Θ ∧ ∀ e, e ∈ succ d → Ok Θ S e

theorem Ff_mem {d : V} (h : OkUp Θ S d) : Ff Θ S d ∈ Θ ∧ vt Θ S d ∈ Θ := by
  obtain ⟨h1, h2, -⟩ := ok_spec D (h.2 d (by simp))
  exact ⟨D.card.isOrd.trans h2 (mem_Stg.1 h1).1, (mem_Stg.1 h1).1⟩

theorem OkUp.of_mem {d e : V} (h : OkUp Θ S d) (he : e ∈ d) : OkUp Θ S e :=
  ⟨D.card.isOrd.trans he h.1, fun x hx => h.2 x (mem_succ.2 (.inl ((mem_succ.1 hx).elim (fun h1 => (D.card.isOrd.mem h.1).trans h1 he) fun h1 => h1 ▸ he)))⟩

/-- The relation `OkUp` has a witness, a function that satisfies the recursion. -/
theorem okUp_iff {d : V} (hd : d ∈ Θ) : OkUp Θ S d ↔ ∃ f, f ∈ Vs Θ ∧ (∀ e, e ∈ succ d → ∃ θ, θ ∈ Vs Θ ∧ PrF S e f θ) ∧ ∀ e, e ∈ succ d → app f e = Ff Θ S e := by
  have hO := D.card.isOrd.mem hd
  constructor
  · intro h
    refine ⟨lam (succ d) (Ff Θ S), D.card.mem_Vs (.mono (repl_leC _ (by prove_def)) (D.sizeLt (D.card.succ_mem hd))) fun p hp => ?_, fun e he => ⟨vt Θ S e, ?_⟩, fun e he => app_lam he⟩
    · obtain ⟨e, he, rfl⟩ := (mem_lam).1 hp
      have he' : e ∈ Θ := D.card.isOrd.trans he (D.card.succ_mem hd)
      refine opair_mem_Vs (Fn.isLim D) (ord_mem_Vs (Fn.isLim D) he') (ord_mem_Vs (Fn.isLim D) (Ff_mem D ?_).1)
      rcases mem_succ.1 he with he | rfl
      · exact h.of_mem D he
      · exact h
    · have h1 : OkUp Θ S e := (mem_succ.1 he).elim (fun he => h.of_mem D he) fun he => he ▸ h
      exact ⟨ord_mem_Vs (Fn.isLim D) (Ff_mem D h1).2, (pr_iff D (fun x hx => app_lam (hO.succ.trans hx he)) (Ff_mem D h1).2).2 ⟨h1.2 e (by simp), rfl, app_lam he⟩⟩
  · rintro ⟨f, -, h1, h2⟩
    refine ⟨hd, fun e he => ?_⟩
    obtain ⟨θ, hθ, h3⟩ := h1 e he
    exact ((pr_iff D (fun x hx => h2 x (hO.succ.trans hx he)) (D.ord_mem h3.1.isOrd hθ)).1 h3).1

theorem prF_unique {d f : V} (hd : IsOrd d) (h : ∀ e, e ∈ succ d → ∃ θ, θ ∈ Vs Θ ∧ PrF S e f θ) : ∀ e, e ∈ succ d → app f e = Ff Θ S e := by
  intro e he
  refine mem_induction (P := fun e => e ∈ succ d → app f e = Ff Θ S e) (by prove_def) (fun e ih he => ?_) e he
  obtain ⟨θ, hθ, h3⟩ := h e he
  exact ((pr_iff D (fun x hx => ih x hx (hd.succ.trans hx he)) (D.ord_mem h3.1.isOrd hθ)).1 h3).2.2

/-- "`f` satisfies the recursion up to `d`" has a witness. -/
theorem sg_prF_ball {M : (Fin k → V) → Prop} {f g : (Fin k → V) → V} (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hM : ∀ c, Tpl Θ c → M c → f c ∈ Θ) :
    Sg Θ S M fun c => ∀ e, e ∈ succ (f c) → ∃ θ, θ ∈ Vs Θ ∧ PrF S e (g c) θ :=
  .ball D (.succ D hf) (fun c hc h => D.sizeLt (D.card.succ_mem (hM c hc h)))
    (.ex D (.of_dl (dl_prF D (.var₁ D (Fin.last k)) ((hg.weak D (Q := fun c => c (Fin.last k) ∈ succ (f (Fin.init c)))).init D) (.var D _)
    fun _ hc h => D.card.isOrd.trans h.2 (D.card.succ_mem (hM _ hc.init.init h.1)))))

theorem sg_okUp {M : (Fin k → V) → Prop} {f : (Fin k → V) → V} (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → f c ∈ Θ) : Sg Θ S M fun c => OkUp Θ S (f c) :=
  (Sg.ex D (R := fun c g => ∀ e, e ∈ succ (f c) → ∃ θ, θ ∈ Vs Θ ∧ PrF S e g θ) (sg_prF_ball D (hf.init D) (.var D _) fun _ hc h => hM _ hc.init h)).congr fun c hc h => by
    rw [okUp_iff D (hM c hc h)]
    exact exists_congr fun g => and_congr_right fun _ => and_iff_left_of_imp fun h1 => prF_unique D (D.card.isOrd.mem (hM c hc h)) h1

theorem fn_Ff {M : (Fin k → V) → Prop} {f : (Fin k → V) → V} (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → OkUp Θ S (f c)) : Fn Θ S M fun c => Ff Θ S (f c) := by
  refine Fn.comp₁ D (N := OkUp Θ S) (.of_graph (G := fun c => ∃ g, g ∈ Vs Θ ∧ (∀ e, e ∈ succ (c 0) → ∃ θ, θ ∈ Vs Θ ∧ PrF S e g θ) ∧ c 1 = app g (c 0))
    (fun c _ h => ord_mem_Vs (Fn.isLim D) (Ff_mem D h).1) (.ex D (.and D (sg_prF_ball D (.var D 0) (.var D 2) fun _ _ h => h.1) (Dl.eq D (.var D 1) (.app D (.var D 2) (.var D 0))).1))
      fun c y hc hy h => ?_) hf hM
  change _ ↔ ∃ g, g ∈ Vs Θ ∧ (∀ e, e ∈ succ (c 0) → ∃ θ, θ ∈ Vs Θ ∧ PrF S e g θ) ∧ y = app g (c 0)
  constructor
  · rintro rfl
    obtain ⟨g, hg, h1, h2⟩ := (okUp_iff D h.1).1 h
    exact ⟨g, hg, h1, (h2 _ (by simp)).symm⟩
  · rintro ⟨g, hg, h1, rfl⟩
    exact prF_unique D (D.card.isOrd.mem h.1) h1 _ (by simp)

theorem fn_vt {M : (Fin k → V) → Prop} {f : (Fin k → V) → V} (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → OkUp Θ S (f c)) : Fn Θ S M fun c => vt Θ S (f c) := by
  refine Fn.comp₁ D (N := OkUp Θ S) (.of_graph (G := fun c => ∃ g, g ∈ Vs Θ ∧ (∀ e, e ∈ succ (c 0) → ∃ θ, θ ∈ Vs Θ ∧ PrF S e g θ) ∧ PrF S (c 0) g (c 1))
    (fun c _ h => ord_mem_Vs (Fn.isLim D) (Ff_mem D h).2) (.ex D (.and D (sg_prF_ball D (.var D 0) (.var D 2) fun _ _ h => h.1) (dl_prF D (.var D 0) (.var D 2) (.var D 1)
      fun _ _ h => h.1.1).1)) fun c y hc hy h => ?_) hf hM
  change _ ↔ ∃ g, g ∈ Vs Θ ∧ (∀ e, e ∈ succ (c 0) → ∃ θ, θ ∈ Vs Θ ∧ PrF S e g θ) ∧ PrF S (c 0) g y
  have hO := D.card.isOrd.mem h.1
  constructor
  · rintro rfl
    obtain ⟨g, hg, h1, h2⟩ := (okUp_iff D h.1).1 h
    exact ⟨g, hg, h1, (pr_iff D (fun x hx => h2 x (mem_succ.2 (.inl hx))) (Ff_mem D h).2).2 ⟨h.2 _ (by simp), rfl, h2 _ (by simp)⟩⟩
  · rintro ⟨g, hg, h1, h2⟩
    exact ((pr_iff D (fun x hx => prF_unique D hO h1 x (mem_succ.2 (.inl hx))) (D.ord_mem h2.1.isOrd hy)).1 h2).2.1

/-! ### The values below `κ` -/

theorem WtB.tr {γ z l d : V} (hγ : γ ∈ Θ) (h : WtB S γ z l d) : Tr Θ S z l d :=
  let ⟨γ', h1, h2⟩ := h; ⟨γ', D.card.isOrd.trans h1 (D.card.succ_mem hγ), h2⟩

theorem ok_of_mem {d : V} (hd : d ∈ kp Θ S) : Ok Θ S d := by
  have hκ := isStg_kp D
  have hκΘ := kp_mem D
  refine mem_induction (P := fun d => d ∈ kp Θ S → Ok Θ S d) (by prove_def) (fun d ih hd => ?_) d hd
  have hdΘ := D.card.isOrd.trans hd hκΘ
  have hup : ∀ e, e ∈ d → OkUp Θ S e := fun e he => ⟨D.card.isOrd.trans he hdΘ, fun x hx =>
    have hx' := (mem_succ.1 hx).elim (fun h => (hκ.isOrd.mem hd).trans h he) fun h => h ▸ he
    ih x hx' (hκ.isOrd.trans hx' hd)⟩
  -- a bound below `κ` for the values of `F` on `d`
  obtain ⟨β, hβ, h1⟩ := D.card.bounded (D.sizeLt hdΘ) (F := Ff Θ S) (by prove_def) fun e he => (Ff_mem D (hup e he)).1
  obtain ⟨σ, hσ, h2, h3⟩ := stability D (N := fun _ => True) (R := fun y => IsOrd y ∧ ∀ e, e ∈ d → Ff Θ S e ∈ y)
    (Dl.and D (.isOrd D (.var D 0)) (.ball D (fn_below D hd) (fun _ _ _ => D.sizeLt hdΘ) (.mem D (fn_Ff D (.var D 1) fun c _ h => hup _ h.2) (.var D 0)))).1
    (fun _ _ => trivial) ⟨β, ord_mem_Vs (Fn.isLim D) hβ, D.card.isOrd.mem hβ, h1⟩
  have hσκ : σ ∈ kp Θ S := by rw [← rk_ord h2]; exact (mem_Vs hκ.isOrd).1 hσ
  have hσΘ := D.card.isOrd.trans hσκ hκΘ
  -- the statement `σ ∈ l`
  obtain ⟨m, hm, r, hr, h4⟩ := Sg.exists_code D (N := fun _ _ _ => True) (R := fun _ l _ => σ ∈ l) (Dl.mem D (fn_below D hσκ) (.var D 1)).1
  have h5 : ∀ {x}, x ∈ Θ → x ∈ Vs Θ := ord_mem_Vs (Fn.isLim D)
  obtain ⟨γ, hγ, h6⟩ := (h4 r hr (succ σ) d (h5 (D.card.succ_mem hσΘ)) (h5 hdΘ) trivial).1 (by simp)
  refine ⟨γ, mem_Stg.2 ⟨hγ, h6.1⟩, succ σ, ?_, _, mk_mem hm (jn_mem hr hr), ⟨γ, by simp, h6⟩, fun e he h7 => ?_⟩
  · rw [← rk_ord h2.succ]; exact (mem_Vs h6.1.isOrd).1 h6.2.2.1
  · rw [app_lam he] at h7
    have h8 := (h4 r hr _ e (h5 (Ff_mem D (hup e he)).1) (h5 (D.card.isOrd.trans he hdΘ)) trivial).2 (WtB.tr D hγ h7)
    exact mem_irrefl _ (h2.trans h8 (h3 e he))

theorem okUp_of_mem {d : V} (hd : d ∈ kp Θ S) : OkUp Θ S d :=
  ⟨D.card.isOrd.trans hd (kp_mem D), fun _ he => ok_of_mem D ((mem_succ.1 he).elim (fun h => (isStg_kp D).isOrd.trans h hd) fun h => h ▸ hd)⟩

/-- **`F` maps `κ` to `κ`**, and the stages that belong to its values are below `κ`. -/
theorem vt_mem_kp {d : V} (hd : d ∈ kp Θ S) : vt Θ S d ∈ kp Θ S := by
  have h1 := okUp_of_mem D hd
  obtain ⟨_, hy, rfl⟩ := stability D (N := fun _ => True) (R := fun y => y = vt Θ S d) (Dl.eq D (.var D 0) (fn_vt D (fn_below D hd) fun _ _ _ => h1)).1 (fun _ _ => trivial)
    ⟨_, ord_mem_Vs (Fn.isLim D) (Ff_mem D h1).2, rfl⟩
  rw [← rk_ord (D.card.isOrd.mem (Ff_mem D h1).2)]
  exact (mem_Vs (isStg_kp D).isOrd).1 hy

theorem Ff_mem_kp {d : V} (hd : d ∈ kp Θ S) : Ff Θ S d ∈ kp Θ S := (isStg_kp D).isOrd.trans (ok_spec D (ok_of_mem D hd)).2.1 (vt_mem_kp D hd)

/-- **Reflection** [KW, 5.18]. If some level satisfies the statement with the code `z` about `l` and `κ`, then for some `d ∈ κ` some level satisfies it about `F d` and `d`. -/
theorem exists_reflection {l z : V} (hl : l ∈ Θ) (h : Tr Θ S z l (kp Θ S)) : ∃ d, d ∈ kp Θ S ∧ Tr Θ S z (Ff Θ S d) d := by
  by_contra h0
  push Not at h0
  have hκ := isStg_kp D
  have hκΘ := kp_mem D
  have h5 : ∀ {x}, x ∈ Θ → x ∈ Vs Θ := ord_mem_Vs (Fn.isLim D)
  obtain ⟨γ, hγ, h1⟩ := h
  have h2 : Ok Θ S (kp Θ S) := ⟨γ, mem_Stg.2 ⟨hγ, h1.1⟩, l, by rw [← rk_ord (D.card.isOrd.mem hl)]; exact (mem_Vs h1.1.isOrd).1 h1.2.2.1, z, h1.2.1, ⟨γ, by simp, h1⟩,
    fun e he h2 => h0 e he (WtB.tr D hγ (by rwa [app_lam he] at h2))⟩
  have h3 : OkUp Θ S (kp Θ S) := ⟨hκΘ, fun e he => (mem_succ.1 he).elim (fun h => ok_of_mem D h) fun h => h ▸ h2⟩
  obtain ⟨h4, -, ⟨z₁, hz₁, h6, h7⟩, -⟩ := ok_spec D h2
  obtain ⟨d, hd, h8, h9⟩ := stability D (N := fun _ => True) (R := fun y => (IsOrd y ∧ OkUp Θ S y) ∧ WtB S (vt Θ S y) z₁ (Ff Θ S y) y)
    (.and D (.and D (Dl.isOrd D (.var D 0)).1 (sg_okUp D (.var D 0) fun c hc h => D.ord_mem h.2 (hc 0))) (dl_wtB D (fn_vt D (.var D 0) fun _ _ h => h.2.2) (.real D hz₁)
      (fn_Ff D (.var D 0) fun _ _ h => h.2.2) (.var D 0) fun _ _ h => (Ff_mem D h.2.2).2).1) (fun _ _ => trivial) ⟨_, h5 hκΘ, ⟨hκ.isOrd, h3⟩, h6⟩
  have hdκ : d ∈ kp Θ S := by rw [← rk_ord h8.1]; exact (mem_Vs hκ.isOrd).1 hd
  refine h7 d hdκ ?_
  rw [app_lam hdκ]
  obtain ⟨β, hβ, h10⟩ := h9
  obtain ⟨β', hβ', h11⟩ := h6
  have hO := (D.card.isOrd.mem (mem_Stg.1 h4).1).succ
  have h12 : kp Θ S ∈ β' := by rw [← rk_ord hκ.isOrd]; exact (mem_Vs h11.1.isOrd).1 h11.2.2.2.1
  exact ⟨β, hO.trans (((D.card.isOrd.mem (mem_Stg.1 h4).1).succ.mem hβ').trans
    ((mem_succ.1 hβ).elim (fun h => hκ.isOrd.trans h (vt_mem_kp D hdκ)) fun h => h ▸ vt_mem_kp D hdκ) h12) hβ', h10⟩

end Kappa

/-! ### The filter -/

section Filter

section Defs

variable [IsZF V]

open Classical in
/-- The function `F` with the value `l` at `κ`. -/
noncomputable def Fl (Θ S l d : V) : V := if d = kp Θ S then l else Ff Θ S d

open Classical in
@[defn] protected theorem DT.Fl {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => Fl (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold SetModel.Fl; exact DT.ite (by prove_def) h₃ (by prove_def)

/-- The codes of the statements that some level satisfies about `F d` and `d`. The elements of `Ug Θ S l κ` are the legal reals. -/
noncomputable def Ug (Θ S l d : V) : V := sep (Rl V) fun z => Tr Θ S z (Fl Θ S l d) d

@[defn] protected theorem DT.Ug {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => Ug (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.Ug; prove_def

/-- `P d` holds for almost all `d ∈ κ`: for all `d` such that some level satisfies a certain statement about `F d` and `d`, which is true for `l` and `κ`. -/
def Ae (Θ S l : V) (P : V → Prop) : Prop := ∃ z, z ∈ Ug Θ S l (kp Θ S) ∧ ∀ d, d ∈ kp Θ S → z ∈ Ug Θ S l d → P d

/-- The ordinal with the code `y` below `F d`. -/
noncomputable def yv (Θ S l y d : V) : V := pv S (Fl Θ S l d) y

@[defn] protected theorem DT.yv {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => yv (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.yv; prove_def

theorem Fl_kp (Θ S l : V) : Fl Θ S l (kp Θ S) = l := ite_eq_left rfl

theorem Fl_of_mem {Θ S l d : V} (hd : d ∈ kp Θ S) : Fl Θ S l d = Ff Θ S d := ite_eq_right fun h => mem_irrefl _ (h ▸ hd)

theorem mem_Ug {Θ S l d z : V} : z ∈ Ug Θ S l d ↔ z ∈ Rl V ∧ Tr Θ S z (Fl Θ S l d) d := mem_sep

theorem yv_kp (Θ S l y : V) : yv Θ S l y (kp Θ S) = pv S l y := by rw [yv, Fl_kp]

/-- The domain of the statements about the pairs of `F d` and `d`. -/
def Dm (Θ S l d : V) : Prop := l ∈ Θ ∧ d ∈ succ (kp Θ S)

end Defs

variable [IsZFC V] {Θ S l : V} (D : Dat Θ S) (hl : l ∈ Θ)

include D

theorem Dm.mem {a d : V} (h : Dm Θ S a d) : d ∈ Θ := D.card.isOrd.trans h.2 (D.card.succ_mem (kp_mem D))

theorem Dm.okUp {a d e : V} (h : Dm Θ S a d) (he : e ∈ d) : OkUp Θ S e :=
  okUp_of_mem D ((mem_succ.1 h.2).elim (fun h1 => (isStg_kp D).isOrd.trans he h1) fun h1 => h1 ▸ he)

include hl

theorem dm_Fl {d : V} (hd : d ∈ succ (kp Θ S)) : Dm Θ S (Fl Θ S l d) d := by
  refine ⟨?_, hd⟩
  rcases mem_succ.1 hd with hd | rfl
  · rw [Fl_of_mem hd]; exact D.card.isOrd.trans (Ff_mem_kp D hd) (kp_mem D)
  · rwa [Fl_kp]

/-- **Reflection.** A true statement about `l` and `κ` is true about `F d` and `d` for almost all `d`. -/
theorem ae_of_sg {R : V → V → Prop} (h : Sg Θ S (fun c : Fin 2 → V => Dm Θ S (c 0) (c 1)) fun c => R (c 0) (c 1)) (hR : R l (kp Θ S)) :
    Ae Θ S l fun d => R (Fl Θ S l d) d := by
  obtain ⟨m, hm, r, hr, h1⟩ := Sg.exists_code D (N := fun _ a d => Dm Θ S a d) (R := fun _ a d => R a d) (h.comp₂ D (.var D 1) (.var D 2) fun _ _ h => h)
  have h2 : ∀ d, d ∈ succ (kp Θ S) → (R (Fl Θ S l d) d ↔ Tr Θ S (mk m (jn r r)) (Fl Θ S l d) d) := fun d hd => by
    have h3 := dm_Fl D hl hd
    exact h1 r hr _ d (ord_mem_Vs (Fn.isLim D) h3.1) (ord_mem_Vs (Fn.isLim D) (h3.mem D)) h3
  refine ⟨_, mem_Ug.2 ⟨mk_mem hm (jn_mem hr hr), (h2 _ (by simp)).1 (by rwa [Fl_kp])⟩, fun d hd h3 => (h2 d (mem_succ.2 (.inl hd))).2 (mem_Ug.1 h3).2⟩

omit D hl in
theorem Ae.mono {P Q : V → Prop} (h : Ae Θ S l P) (h' : ∀ d, d ∈ kp Θ S → P d → Q d) : Ae Θ S l Q :=
  let ⟨z, hz, h⟩ := h; ⟨z, hz, fun d hd h1 => h' d hd (h d hd h1)⟩

/-- For reals `x` with legal rows, all rows of `x` belong to `Ug Θ S l d` for almost all `d`. -/
theorem ae_rows {x : V} (hx : x ∈ Rl V) (h : ∀ i, i ∈ (omega : V) → row i x ∈ Ug Θ S l (kp Θ S)) :
    Ae Θ S l fun d => ∀ i, i ∈ (omega : V) → row i x ∈ Ug Θ S l d :=
  (ae_of_sg D hl (R := fun a d => ∀ i, i ∈ (omega : V) → Tr Θ S (row i x) a d) (.ball D (.omega D) (fun _ _ _ => D.card.omega_lt)
    (.tr D (.row D (.var D 2) (.real D hx) fun _ _ h => ⟨h.2, hx⟩) (.var D 0) (.var D 1))) fun i hi => by have := (mem_Ug.1 (h i hi)).2; rwa [Fl_kp] at this).mono
      fun _ _ h i hi => mem_Ug.2 ⟨row_mem hx hi, h i hi⟩

theorem Ae.and {P Q : V → Prop} (h : Ae Θ S l P) (h' : Ae Θ S l Q) : Ae Θ S l fun d => P d ∧ Q d := by
  obtain ⟨z, hz, h⟩ := h
  obtain ⟨z', hz', h'⟩ := h'
  have h1 := mem_Ug.1 hz
  have h2 := mem_Ug.1 hz'
  rw [Fl_kp] at h1 h2
  exact (ae_of_sg D hl (R := fun a d => Tr Θ S z a d ∧ Tr Θ S z' a d) (.and D (.tr D (.real D h1.1) (.var D 0) (.var D 1)) (.tr D (.real D h2.1) (.var D 0) (.var D 1)))
    ⟨h1.2, h2.2⟩).mono fun d hd h3 => ⟨h d hd (mem_Ug.2 ⟨h1.1, h3.1⟩), h' d hd (mem_Ug.2 ⟨h2.1, h3.2⟩)⟩

/-- The statement about almost all `d` has an instance. -/
theorem Ae.exists {P : V → Prop} (h : Ae Θ S l P) : ∃ d, d ∈ kp Θ S ∧ P d := by
  obtain ⟨z, hz, h⟩ := h
  have h1 := mem_Ug.1 hz
  rw [Fl_kp] at h1
  obtain ⟨d, hd, h2⟩ := exists_reflection D hl h1.2
  exact ⟨d, hd, h d hd (mem_Ug.2 ⟨h1.1, by rwa [Fl_of_mem hd]⟩)⟩

/-- Countably many statements about almost all `d` hold together. -/
theorem Ae.forall_nat {P : V → V → Prop} (hP : DP fun c : Fin 2 → V => P (c 0) (c 1)) (h : ∀ i, i ∈ (omega : V) → Ae Θ S l (P i)) :
    Ae Θ S l fun d => ∀ i, i ∈ (omega : V) → P i d := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hP hf hg
  obtain ⟨g, hg, h1⟩ := exists_fn (R := fun i z => z ∈ Ug Θ S l (kp Θ S) ∧ ∀ d, d ∈ kp Θ S → z ∈ Ug Θ S l d → P i d) omega h
  obtain ⟨x, hx, h2⟩ := exists_row (hg.isFunc fun i hi => (mem_Ug.1 (h1 i hi).1).1)
  exact (ae_rows D hl hx fun i hi => h2 i hi ▸ (h1 i hi).1).mono fun d hd h3 i hi => (h1 i hi).2 d hd (h2 i hi ▸ h3 i hi)

/-! ### Codes of the ordinals below `F d` -/

omit D hl in
theorem yv_of_mem {y d : V} (hd : d ∈ kp Θ S) : yv Θ S l y d = pv S (Ff Θ S d) y := by rw [yv, Fl_of_mem hd]

theorem ae_yv_eq {y y' : V} (hy : y ∈ Rl V) (hy' : y' ∈ Rl V) (h : pv S l y = pv S l y') : Ae Θ S l fun d => yv Θ S l y d = yv Θ S l y' d :=
  ae_of_sg D hl (R := fun a _ => pv S a y = pv S a y')
    (.of_dl (.eq D (.pv D (.var D 0) (.real D hy) fun _ _ h => ⟨h.1, hy⟩) (.pv D (.var D 0) (.real D hy') fun _ _ h => ⟨h.1, hy'⟩))) h

theorem ae_yv_ne {y y' : V} (hy : y ∈ Rl V) (hy' : y' ∈ Rl V) (h : pv S l y ≠ pv S l y') : Ae Θ S l fun d => yv Θ S l y d ≠ yv Θ S l y' d :=
  ae_of_sg D hl (R := fun a _ => ¬ pv S a y = pv S a y')
    (.of_dl (.not (.eq D (.pv D (.var D 0) (.real D hy) fun _ _ h => ⟨h.1, hy⟩) (.pv D (.var D 0) (.real D hy') fun _ _ h => ⟨h.1, hy'⟩)))) h

theorem ae_yv_mem {y y' : V} (hy : y ∈ Rl V) (hy' : y' ∈ Rl V) (h : pv S l y ∈ pv S l y') : Ae Θ S l fun d => yv Θ S l y d ∈ yv Θ S l y' d :=
  ae_of_sg D hl (R := fun a _ => pv S a y ∈ pv S a y')
    (.of_dl (.mem D (.pv D (.var D 0) (.real D hy) fun _ _ h => ⟨h.1, hy⟩) (.pv D (.var D 0) (.real D hy') fun _ _ h => ⟨h.1, hy'⟩))) h

/-- The code of an ordinal below `κ` is constant for almost all `d`. -/
theorem ae_yv_const {y b : V} (hy : y ∈ Rl V) (hb : b ∈ kp Θ S) (h : pv S l y = b) : Ae Θ S l fun d => yv Θ S l y d = b :=
  ae_of_sg D hl (R := fun a _ => pv S a y = b) (.of_dl (.eq D (.pv D (.var D 0) (.real D hy) fun _ _ h => ⟨h.1, hy⟩) (fn_below D hb))) h

/-- The value of `F` is almost always nonempty. -/
theorem ae_Fl_ne (h : l ≠ ∅) : Ae Θ S l fun d => Fl Θ S l d ≠ ∅ :=
  ae_of_sg D hl (R := fun a _ => ¬ a = ∅) (.of_dl (.not (.eq D (.var D 0) (.empty D)))) h

omit hl in
theorem yv_mem {y d : V} (hy : y ∈ Rl V) (h : Fl Θ S l d ∈ Θ) (h' : Fl Θ S l d ≠ ∅) : yv Θ S l y d ∈ Fl Θ S l d := D.maps _ h h' _ hy

/-! ### Uniform definability -/

section Uniform

omit [L.Structure V] [IsZFC V] D hl

@[defnu] protected theorem UT.gz {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => gz (f A c) (g A c) (h A c) := by unfold SetModel.gz; prove_up

@[defnu] protected theorem UT.kp {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => kp (f A c) (g A c) := by
  unfold SetModel.kp; prove_up

@[defnu] protected theorem UP.wtB {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => WtB (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.WtB; prove_up

@[defnu] protected theorem UP.cd {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => Cd (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.Cd; prove_up

@[defnu] protected theorem UT.vst {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => vst (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.vst; prove_up

@[defnu] protected theorem UT.fst' {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => fst' (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.fst'; prove_up

@[defnu] protected theorem UT.Ff {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => Ff (f₁ A c) (f₂ A c) (f₃ A c) := by unfold SetModel.Ff; prove_up

@[defnu] protected theorem UT.vt {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) :
    UT fun A c => vt (f₁ A c) (f₂ A c) (f₃ A c) := by unfold SetModel.vt; prove_up

open Classical in
@[defnu] protected theorem UT.Fl {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => Fl (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold SetModel.Fl; exact UT.ite (P := fun A c => f₄ A c = kp (f₁ A c) (f₂ A c)) (by prove_up) h₃ (by prove_up)

@[defnu] protected theorem UT.Ug {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => Ug (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.Ug; prove_up

@[defnu] protected theorem UT.yv {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UT fun A c => yv (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.yv; prove_up

end Uniform

end Filter

end SetModel
