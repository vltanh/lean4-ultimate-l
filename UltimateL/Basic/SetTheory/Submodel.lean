module

public import UltimateL.Basic.SetTheory.Skolem
public import UltimateL.Basic.SetTheory.Collapse

/-!
# Elementary submodels of the universe

An elementary substructure `M` of a model `V` of ZF is a model of ZF, and of ZFC if `V` is. Every notion defined without parameters has the same
meaning in `M` as in `V` (`M.subtype` with `DP2.map` and `DT2.map`). If `κ ∈ M` and the elements of `κ` in `M` are subsets of `M`,
then so are the sets of size less than `κ` in `M` (`subset_of_sizeLt`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-! ### Sizes of rank-initial segments -/

theorem Vs_eq_bigU (α : V) : Vs α = bigU α fun β => power (Vs β) := ext fun x => by
  rw [mem_Vs', mem_bigU]; simp only [mem_power]

theorem SmallCard.mem_Vs {δ : V} (hδ : SmallCard δ) {s : V} (hs : SizeLt s δ) (h : s ⊆ Vs δ) : s ∈ Vs δ := by
  obtain ⟨β, hβ, h1⟩ := hδ.bounded hs (F := rk) (by prove_def) fun x hx => (SetModel.mem_Vs hδ.isOrd).1 (h x hx)
  exact (SetModel.mem_Vs hδ.isOrd).2 ((isOrd_rk s).mem_of_subset_of_mem hδ.isOrd (rk_subset (hδ.isOrd.mem hβ) h1) hβ)

/-! ### Elementary submodels -/

namespace Sub

variable (M : L.ElementarySubstructure V)

instance : IsZF M := by
  have h : M ⊨ ZF := (M.theory_model_iff ZF).2 models_ZF
  infer_instance

/-- The inclusion, as an elementary embedding. -/
def inc : M ↪ₑ[L] V := M.subtype

omit [IsZF V] in
@[simp] theorem inc_apply (x : M) : inc M x = (x : V) := rfl

variable {M}

omit [IsZF V] in
@[simp] theorem coe_mem {x y : M} : (x : V) ∈ (y : V) ↔ x ∈ y := coe_mem_coe (M := M.toSubstructure)

theorem ext {x y : V} (hx : x ∈ M) (hy : y ∈ M) (h : ∀ z, z ∈ M → (z ∈ x ↔ z ∈ y)) : x = y := by
  have : (⟨x, hx⟩ : M) = ⟨y, hy⟩ := SetModel.ext fun z => by
    rw [← coe_mem, ← coe_mem]; exact h z z.2
  exact congrArg Subtype.val this

omit [IsZF V] in
/-- A value of an operation defined without parameters. -/
theorem mem_of₁ {F : M → M} {F' : V → V} (h : DT2 (fun c : Fin 1 → M => F (c 0)) fun c : Fin 1 → V => F' (c 0))
    {x : V} (hx : x ∈ M) : F' x ∈ M := by
  have := h.map (inc M) ![⟨x, hx⟩]
  exact this ▸ (F _).2

omit [IsZF V] in
theorem mem_of₂ {F : M → M → M} {F' : V → V → V}
    (h : DT2 (fun c : Fin 2 → M => F (c 0) (c 1)) fun c : Fin 2 → V => F' (c 0) (c 1)) {x y : V} (hx : x ∈ M)
    (hy : y ∈ M) : F' x y ∈ M := by
  have := h.map (inc M) ![⟨x, hx⟩, ⟨y, hy⟩]
  exact this ▸ (F _ _).2

omit [IsZF V] in
theorem mem_of₃ {F : M → M → M → M} {F' : V → V → V → V}
    (h : DT2 (fun c : Fin 3 → M => F (c 0) (c 1) (c 2)) fun c : Fin 3 → V => F' (c 0) (c 1) (c 2)) {x y z : V}
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) : F' x y z ∈ M := by
  have := h.map (inc M) ![⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩]
  exact this ▸ (F _ _ _).2

omit [IsZF V] in
theorem mem_of_fin {n : ℕ} {F : (Fin n → M) → M} {F' : (Fin n → V) → V} (h : DT2 F F') (c : Fin n → M) :
    F' (fun i => (c i : V)) ∈ M := by
  have := h.map (inc M) c
  exact this ▸ (F _).2

omit [IsZF V] in
/-- A notion defined without parameters has the same meaning in `M` as in `V`. -/
theorem iff₁ {P : M → Prop} {P' : V → Prop} (h : DP2 (fun c : Fin 1 → M => P (c 0)) fun c : Fin 1 → V => P' (c 0))
    (x : M) : P x ↔ P' x := (h.map (inc M) ![x]).symm

omit [IsZF V] in
theorem iff₂ {P : M → M → Prop} {P' : V → V → Prop}
    (h : DP2 (fun c : Fin 2 → M => P (c 0) (c 1)) fun c : Fin 2 → V => P' (c 0) (c 1)) (x y : M) : P x y ↔ P' x y :=
  (h.map (inc M) ![x, y]).symm

omit [IsZF V] in
theorem iff₃ {P : M → M → M → Prop} {P' : V → V → V → Prop}
    (h : DP2 (fun c : Fin 3 → M => P (c 0) (c 1) (c 2)) fun c : Fin 3 → V => P' (c 0) (c 1) (c 2)) (x y z : M) :
    P x y z ↔ P' x y z := (h.map (inc M) ![x, y, z]).symm

omit [IsZF V] in
theorem iff₄ {P : M → M → M → M → Prop} {P' : V → V → V → V → Prop}
    (h : DP2 (fun c : Fin 4 → M => P (c 0) (c 1) (c 2) (c 3)) fun c : Fin 4 → V => P' (c 0) (c 1) (c 2) (c 3))
    (x y z w : M) : P x y z w ↔ P' x y z w := (h.map (inc M) ![x, y, z, w]).symm

omit [IsZF V] in
theorem eq₁ {F : M → M} {F' : V → V} (h : DT2 (fun c : Fin 1 → M => F (c 0)) fun c : Fin 1 → V => F' (c 0))
    (x : M) : (F x : V) = F' x := (h.map (inc M) ![x]).symm

omit [IsZF V] in
theorem eq₂ {F : M → M → M} {F' : V → V → V}
    (h : DT2 (fun c : Fin 2 → M => F (c 0) (c 1)) fun c : Fin 2 → V => F' (c 0) (c 1)) (x y : M) :
    (F x y : V) = F' x y := (h.map (inc M) ![x, y]).symm

omit [IsZF V] in
theorem eq₃ {F : M → M → M → M} {F' : V → V → V → V}
    (h : DT2 (fun c : Fin 3 → M => F (c 0) (c 1) (c 2)) fun c : Fin 3 → V => F' (c 0) (c 1) (c 2)) (x y z : M) :
    (F x y z : V) = F' x y z := (h.map (inc M) ![x, y, z]).symm

theorem empty_mem : (∅ : V) ∈ M := by
  have := (by prove_same : DT2 (fun _ : Fin 0 → M => (∅ : M)) fun _ : Fin 0 → V => (∅ : V)).map (inc M) ![]
  exact this ▸ (∅ : M).2

theorem omega_mem : (omega : V) ∈ M := by
  have := (by prove_same : DT2 (fun _ : Fin 0 → M => (omega : M)) fun _ : Fin 0 → V => (omega : V)).map (inc M) ![]
  exact this ▸ (omega : M).2

theorem succ_mem {x : V} (hx : x ∈ M) : succ x ∈ M := mem_of₁ (F := succ) (by unfold succ; prove_same) hx

theorem Vs_mem {x : V} (hx : x ∈ M) : Vs x ∈ M := mem_of₁ (F := Vs) (by prove_same) hx

theorem sUnion_mem {x : V} (hx : x ∈ M) : sUnion x ∈ M := mem_of₁ (F := sUnion) (by prove_same) hx

theorem power_mem {x : V} (hx : x ∈ M) : power x ∈ M := mem_of₁ (F := power) (by prove_same) hx

theorem inter_mem {x y : V} (hx : x ∈ M) (hy : y ∈ M) : x ∩ y ∈ M := mem_of₂ (F := (· ∩ ·)) (by prove_same) hx hy

theorem union_mem {x y : V} (hx : x ∈ M) (hy : y ∈ M) : x ∪ y ∈ M := mem_of₂ (F := (· ∪ ·)) (by prove_same) hx hy

theorem app_mem {x y : V} (hx : x ∈ M) (hy : y ∈ M) : app x y ∈ M :=
  mem_of₂ (F := app) (by unfold app ran; prove_same) hx hy

theorem opair_mem {x y : V} (hx : x ∈ M) (hy : y ∈ M) : opair x y ∈ M :=
  mem_of₂ (F := opair) (by unfold opair; prove_same) hx hy

/-- A natural number is in every elementary submodel. -/
theorem nat_mem {k : V} (hk : k ∈ (omega : V)) {m : V} (hm : ∀ x, x ∈ m ↔ x ∈ M) : k ∈ M :=
  (hm k).1 (omega_induction (P := fun k => k ∈ m) (by prove_def) ((hm _).2 empty_mem)
    (fun k _ h => (hm _).2 (succ_mem ((hm k).1 h))) hk)

/-- A set of `M` that injects into an element and subset of `M` is a subset of `M`. -/
theorem subset_of_leC {α : V} (hα : α ∈ M) (hsub : ∀ ξ, ξ ∈ α → ξ ∈ M) {a : V} (ha : a ∈ M) (h : a ≼ᶜ α) :
    ∀ x, x ∈ a → x ∈ M := by
  intro x hx
  obtain ⟨i, hi⟩ := ((by unfold LeC IsInj IsFunc app ran prod opair; prove_same :
    DP2 (fun c : Fin 2 → M => c 0 ≼ᶜ c 1) fun c : Fin 2 → V => c 0 ≼ᶜ c 1).map
      (inc M) ![⟨a, ha⟩, ⟨α, hα⟩]).1 h
  have h2 : IsInj (i : V) a α := ((by unfold IsInj IsFunc app ran prod opair; prove_same :
    DP2 (fun c : Fin 3 → M => IsInj (c 0) (c 1) (c 2)) fun c : Fin 3 → V => IsInj (c 0) (c 1) (c 2)).map
      (inc M) ![i, ⟨a, ha⟩, ⟨α, hα⟩]).2 hi
  have h3 : app (i : V) x ∈ M := hsub _ (h2.1.app_mem hx)
  have h4 : ∃ y : M, y ∈ (⟨a, ha⟩ : M) ∧ app i y = ⟨_, h3⟩ := ((by unfold app ran; prove_same :
    DP2 (fun c : Fin 3 → M => ∃ y, y ∈ c 0 ∧ app (c 1) y = c 2)
      fun c : Fin 3 → V => ∃ y, y ∈ c 0 ∧ app (c 1) y = c 2).map (inc M) ![⟨a, ha⟩, i, ⟨_, h3⟩]).1 ⟨x, hx, rfl⟩
  obtain ⟨y, hy, h5⟩ := h4
  have h6 : app (i : V) (y : V) = app (i : V) x := by
    have := (by unfold app ran; prove_same : DT2 (fun c : Fin 2 → M => app (c 0) (c 1))
      fun c : Fin 2 → V => app (c 0) (c 1)).map (inc M) ![i, y]
    exact this.trans (congrArg Subtype.val h5)
  exact h2.2 _ _ (coe_mem.2 hy) hx h6 ▸ y.2

/-- The small sets of `M` are subsets of `M`. -/
theorem subset_of_sizeLt {κ : V} (hκ : κ ∈ M) (hsub : ∀ α, α ∈ κ → α ∈ M → ∀ ξ, ξ ∈ α → ξ ∈ M) {a : V} (ha : a ∈ M)
    (h : SizeLt a κ) : ∀ x, x ∈ a → x ∈ M := by
  obtain ⟨α, hα, h'⟩ := ((by unfold SizeLt LeC IsInj IsFunc app ran prod opair; prove_same :
    DP2 (fun c : Fin 2 → M => SizeLt (c 0) (c 1)) fun c : Fin 2 → V => SizeLt (c 0) (c 1)).map
      (inc M) ![⟨a, ha⟩, ⟨κ, hκ⟩]).1 h
  have h1 : a ≼ᶜ (α : V) := ((by unfold LeC IsInj IsFunc app ran prod opair; prove_same :
    DP2 (fun c : Fin 2 → M => c 0 ≼ᶜ c 1) fun c : Fin 2 → V => c 0 ≼ᶜ c 1).map
      (inc M) ![⟨a, ha⟩, α]).2 h'
  exact subset_of_leC α.2 (hsub α (coe_mem.2 hα) α.2) ha h1

/-- The countable sets of `M` are subsets of `M`. -/
theorem subset_of_countable {m : V} (hm : ∀ x, x ∈ m ↔ x ∈ M) {a : V} (ha : a ∈ M) (h : a ≼ᶜ omega) :
    ∀ x, x ∈ a → x ∈ M := subset_of_leC omega_mem (fun _ hξ => nat_mem hξ hm) ha h

/-- The collapse of a set that lists the elements of an elementary submodel. -/
noncomputable def colEmb (m : V) (hm : ∀ x, x ∈ m ↔ x ∈ M) : EndEmb M V :=
  (EndEmb.id V).colEmb M.toSubstructure m hm (fun u _ => ⟨u, rfl⟩) fun _ _ hx hy h =>
    ext ((hm _).1 hx) ((hm _).1 hy) fun z hz => h z ((hm z).2 hz)

@[simp] theorem colEmb_apply (m : V) (hm : ∀ x, x ∈ m ↔ x ∈ M) (x : M) : colEmb m hm x = col m x := rfl

end Sub

end ZF

/-! ### Models of ZFC -/

section ZFC

variable [IsZFC V]

theorem IsInacc.sizeLt_Vs {δ : V} (hδ : IsInacc δ) {ξ : V} (hξ : ξ ∈ δ) : SizeLt (Vs ξ) δ := by
  refine mem_induction (P := fun ξ => ξ ∈ δ → SizeLt (Vs ξ) δ) (by prove_def) (fun ξ ih hξ => ?_) ξ hξ
  rw [Vs_eq_bigU]
  exact hδ.smallCard.bigU ⟨ξ, hξ, .refl _⟩ (by prove_def) fun β hβ =>
    hδ.power (ih β hβ (hδ.1.1.1.trans hβ hξ))

/-- The members of `V_δ` are small. -/
theorem IsInacc.sizeLt_of_mem {δ : V} (hδ : IsInacc δ) {x : V} (hx : x ∈ Vs δ) : SizeLt x δ :=
  SmallCard.subset (isTrans_Vs (hδ.1.1.1.mem (hδ.1.1.2.2 _ ((mem_Vs hδ.1.1.1).1 hx))) x (mem_Vs_succ_rk x))
    (hδ.sizeLt_Vs (hδ.1.1.2.2 _ ((mem_Vs hδ.1.1.1).1 hx)))

instance Sub.instIsZFC (M : L.ElementarySubstructure V) : IsZFC M := by
  have h : M ⊨ ZFC := (M.theory_model_iff ZFC).2 models_ZFC
  infer_instance

end ZFC

end SetModel
