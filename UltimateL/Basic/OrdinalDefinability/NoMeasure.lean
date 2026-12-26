module

public import UltimateL.Basic.Determinacy.DependentChoice
public import UltimateL.Basic.Determinacy.UltrapowerLos
public import UltimateL.Basic.Forcing.GenericExtension
public import UltimateL.Basic.OrdinalDefinability.InL
public import UltimateL.Basic.SetTheory.Mostowski
public import UltimateL.Basic.SetTheory.ReflectingExtension
public import UltimateL.Basic.StationaryTower.InternalCollapse

/-!
# No measures for functions into the sets of reals in `L(A, ℝ)`

`IsRMeas κ D` says that `D` is a filter base on the nonempty ordinal `κ` with cofinal members, and that every function from `κ` to the sets of reals is constant on a member of `D`. Let `A` be a
set of reals. If `V = L(A, ℝ)` and dependent choice holds, then there are no such `κ` and `D` (`not_isRMeas`). So there are none in `L(A, ℝ)` when the axiom of choice holds in the universe
(`InL.not_isRMeas`).

The proof is Scott's argument, for the ultrapower of the universe by `D`.

* `Lrg D Q`: `Q` holds at all points of a member of `D`. The hypothesis on `D` gives that `D` measures every definable subset of `κ`, that it is countably complete, that functions into an image of
  the reals are constant almost everywhere, and choice almost everywhere (`IsRMeas.exists_choice`), because every set is definable from a real and ordinals.
* `IsRMeas.exists_collapse_univ`: the ultrapower has a definable transitive collapse, the union of the collapses for the functions with values in the levels `V_l`.
* `IsRMeas.los`: Łoś's theorem.
* The collapse `N` is a model of ZF that contains the ordinals. The embedding `F` fixes `⟨A, ℝ⟩`, so `N` is the universe. If `κ` is the least ordinal with such a filter, then `F(κ)` is the least
  ordinal with such a filter too, but `κ ∈ F(κ)`.

## References

* D. S. Scott, *Measurable cardinals and constructible sets*, Bull. Acad. Polon. Sci. 9 (1961), 521-524.
* A. Kanamori, *The Higher Infinite*, Section 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Measures for functions into the sets of reals -/

/-- `D` is a filter base on the nonempty ordinal `κ` with cofinal members, and each function from `κ` to the sets of reals is constant on a member of `D`. -/
structure IsRMeas (κ D : V) : Prop where
  ord : IsOrd κ
  nonempty : ∃ ζ, ζ ∈ κ
  sub : ∀ Z, Z ∈ D → Z ⊆ κ
  inter : ∀ Z, Z ∈ D → ∀ Y, Y ∈ D → ∃ T, T ∈ D ∧ T ⊆ Z ∧ T ⊆ Y
  cofinal : ∀ Z, Z ∈ D → ∀ ζ, ζ ∈ κ → ∃ ξ, ξ ∈ Z ∧ ζ ∈ ξ
  const : ∀ h, IsFunc h κ (power (Rl V)) → ∃ Z, Z ∈ D ∧ ∀ ξ, ξ ∈ Z → ∀ ξ', ξ' ∈ Z → app h ξ = app h ξ'

theorem isRMeas_iff {κ D : V} : IsRMeas κ D ↔ IsOrd κ ∧ (∃ ζ, ζ ∈ κ) ∧ (∀ Z, Z ∈ D → Z ⊆ κ) ∧ (∀ Z, Z ∈ D → ∀ Y, Y ∈ D → ∃ T, T ∈ D ∧ T ⊆ Z ∧ T ⊆ Y) ∧
    (∀ Z, Z ∈ D → ∀ ζ, ζ ∈ κ → ∃ ξ, ξ ∈ Z ∧ ζ ∈ ξ) ∧
    ∀ h, IsFunc h κ (power (Rl V)) → ∃ Z, Z ∈ D ∧ ∀ ξ, ξ ∈ Z → ∀ ξ', ξ' ∈ Z → app h ξ = app h ξ' :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

@[defn] protected theorem DP.isRMeas {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsRMeas (f c) (g c) := by
  simp only [isRMeas_iff]; prove_def

@[defnu] protected theorem UP.isRMeas {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UP fun A c => IsRMeas (f A c) (g A c) := by
  simp only [isRMeas_iff]; prove_up

/-- `Q` holds almost everywhere: at all points of a member of `D`. -/
def Lrg (D : V) (Q : V → Prop) : Prop := ∃ Z, Z ∈ D ∧ ∀ ξ, ξ ∈ Z → Q ξ

omit [IsZF V] in
@[defn] protected theorem DP.lrg {f : (Fin n → V) → V} {Q : (Fin n → V) → V → Prop} (hf : DT f)
    (hQ : DP fun c : Fin (n + 1) → V => Q (Fin.init c) (c (Fin.last n))) : DP fun c => Lrg (f c) (Q c) := by
  have h' := @DP.closed₁ _ _ _ Q hQ
  unfold SetModel.Lrg; prove_def

omit [IsZF V] in
theorem Lrg.mono {D : V} {Q R : V → Prop} (h : Lrg D Q) (h' : ∀ ξ, Q ξ → R ξ) : Lrg D R := let ⟨Z, hZ, h1⟩ := h; ⟨Z, hZ, fun ξ hξ => h' ξ (h1 ξ hξ)⟩

namespace IsRMeas

variable {κ D : V} (h : IsRMeas κ D) {Q R : V → Prop}
include h

theorem and (hQ : Lrg D Q) (hR : Lrg D R) : Lrg D fun ξ => Q ξ ∧ R ξ :=
  let ⟨Z, hZ, h1⟩ := hQ; let ⟨Y, hY, h2⟩ := hR; let ⟨T, hT, h3, h4⟩ := h.inter Z hZ Y hY
  ⟨T, hT, fun ξ hξ => ⟨h1 ξ (h3 ξ hξ), h2 ξ (h4 ξ hξ)⟩⟩

theorem exists_of_lrg (hQ : Lrg D Q) : ∃ ξ, ξ ∈ κ ∧ Q ξ :=
  let ⟨Z, hZ, h1⟩ := hQ; let ⟨ζ, hζ⟩ := h.nonempty; let ⟨ξ, hξ, _⟩ := h.cofinal Z hZ ζ hζ; ⟨ξ, h.sub Z hZ ξ hξ, h1 ξ hξ⟩

theorem lrg_const {p : Prop} : Lrg D (fun _ => p) ↔ p := ⟨fun h1 => let ⟨_, _, h2⟩ := h.exists_of_lrg h1; h2, fun h1 =>
  let ⟨Z, hZ, _⟩ := h.const (lam κ fun _ => ∅) ((isFn_lam _).isFunc fun _ hξ => by rw [app_lam hξ]; exact mem_power.2 fun z hz => (notMem_empty z hz).elim)
  ⟨Z, hZ, fun _ _ => h1⟩⟩

/-- A relation between the elements of `κ` and the reals does not depend on the element of `κ`, on a member of `D`. -/
theorem exists_const {S : V → V → Prop} (hS : DP fun c : Fin 2 → V => S (c 0) (c 1) := by prove_def) :
    ∃ Z, Z ∈ D ∧ ∀ ξ, ξ ∈ Z → ∀ ξ', ξ' ∈ Z → ∀ y, y ∈ Rl V → (S ξ y ↔ S ξ' y) := by
  have hS' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => S (f c) (g c) := fun hf hg => DP.comp₂ hS hf hg
  obtain ⟨Z, hZ, h1⟩ := h.const (lam κ fun ξ => sep (Rl V) (S ξ)) ((isFn_lam _).isFunc fun ξ hξ => by
    rw [app_lam hξ]; exact mem_power.2 fun z hz => ((mem_sep).1 hz).1)
  refine ⟨Z, hZ, fun ξ hξ ξ' hξ' y hy => ?_⟩
  have h2 := h1 ξ hξ ξ' hξ'
  rw [app_lam (h.sub Z hZ ξ hξ), app_lam (h.sub Z hZ ξ' hξ')] at h2
  have h3 : ∀ ξ, y ∈ sep (Rl V) (S ξ) ↔ S ξ y := fun ξ => (mem_sep).trans (and_iff_right hy)
  rw [← h3, ← h3, h2]

/-- `D` measures all definable subsets of `κ`. -/
theorem lrg_or (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : Lrg D Q ∨ Lrg D fun ξ => ¬ Q ξ := by
  have hQ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => Q (f c) := fun hf => DP.comp₁ hQ hf
  obtain ⟨Z, hZ, h1⟩ := h.exists_const (S := fun ξ _ => Q ξ)
  have h2 : ∀ ξ, ξ ∈ Z → ∀ ξ', ξ' ∈ Z → (Q ξ ↔ Q ξ') := fun ξ hξ ξ' hξ' => h1 ξ hξ ξ' hξ' _ (cstR_mem empty_mem_omega)
  by_cases h3 : ∃ ξ, ξ ∈ Z ∧ Q ξ
  · obtain ⟨ξ, hξ, h3⟩ := h3
    exact .inl ⟨Z, hZ, fun ξ' hξ' => (h2 ξ hξ ξ' hξ').1 h3⟩
  · exact .inr ⟨Z, hZ, fun ξ hξ h4 => h3 ⟨ξ, hξ, h4⟩⟩

theorem lrg_not_iff (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : Lrg D (fun ξ => ¬ Q ξ) ↔ ¬ Lrg D Q :=
  ⟨fun h1 h2 => let ⟨_, _, h3, h4⟩ := h.exists_of_lrg (h.and h1 h2); h3 h4, fun h1 => (h.lrg_or hQ).resolve_left h1⟩

theorem lrg_imp_iff (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) : Lrg D (fun ξ => Q ξ → R ξ) ↔ (Lrg D Q → Lrg D R) := by
  refine ⟨fun h1 h2 => (h.and h1 h2).mono fun ξ h3 => h3.1 h3.2, fun h1 => ?_⟩
  rcases h.lrg_or hQ with h2 | h2
  · exact (h1 h2).mono fun ξ h3 _ => h3
  · exact h2.mono fun ξ h3 h4 => (h3 h4).elim

/-- Countable completeness. -/
theorem lrg_forall_omega {S : V → V → Prop} (h1 : ∀ k, k ∈ (omega : V) → Lrg D (S k)) (hS : DP fun c : Fin 2 → V => S (c 0) (c 1) := by prove_def) :
    Lrg D fun ξ => ∀ k, k ∈ (omega : V) → S k ξ := by
  have hS' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => S (f c) (g c) := fun hf hg => DP.comp₂ hS hf hg
  obtain ⟨Z, hZ, h2⟩ := h.exists_const (S := fun ξ y => S (app y ∅) ξ)
  refine ⟨Z, hZ, fun ξ hξ k hk => ?_⟩
  obtain ⟨ξ', -, h3, h4⟩ := h.exists_of_lrg (h.and ⟨Z, hZ, fun _ h => h⟩ (h1 k hk))
  have h5 := h2 ξ hξ ξ' h3 _ (cstR_mem hk)
  rw [app_cstR empty_mem_omega] at h5
  exact h5.2 h4

/-- A function whose values are almost everywhere in an image of the reals is constant almost everywhere. -/
theorem lrg_const_of_isImR {a : V} (ha : IsImR a) {G : V → V} (hG : Lrg D fun ξ => G ξ ∈ a) (hGd : DT fun c : Fin 1 → V => G (c 0) := by prove_def) :
    ∃ b, b ∈ a ∧ Lrg D fun ξ => G ξ = b := by
  have hG' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf => hGd.subst (t := fun _ => _) fun _ => hf
  obtain ⟨q, hq, hq'⟩ := ha
  obtain ⟨Z, hZ, h1⟩ := h.exists_const (S := fun ξ y => app q y = G ξ)
  have h2 := h.and ⟨Z, hZ, fun _ h => h⟩ hG
  obtain ⟨ξ₀, -, h3, h4⟩ := h.exists_of_lrg h2
  obtain ⟨r, hr, h5⟩ := hq' _ h4
  exact ⟨_, h4, Z, hZ, fun ξ hξ => ((h1 ξ₀ h3 ξ hξ r hr).1 h5).symm.trans h5⟩

/-- **Choice almost everywhere**, when every set is definable from a real and ordinals. -/
theorem exists_choice {A : V} (hA : ∀ x : V, IsODR A x) {S : V → V → Prop} (h1 : Lrg D fun ξ => ∃ y, S ξ y) (hS : DP fun c : Fin 2 → V => S (c 0) (c 1) := by prove_def) :
    ∃ g, IsFn g κ ∧ Lrg D fun ξ => S ξ (app g ξ) := by
  have hS' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => S (f c) (g c) := fun hf hg => DP.comp₂ hS hf hg
  obtain ⟨Z, hZ, h2⟩ := h.exists_const (S := fun ξ r => ∃ y, IsOD (opair A r) y ∧ S ξ y)
  obtain ⟨ξ₀, -, h3, y, hy⟩ := h.exists_of_lrg (h.and ⟨Z, hZ, fun _ h => h⟩ h1)
  obtain ⟨r, hr, h4⟩ := hA y
  refine ⟨lam κ fun ξ => pick (opair A r) (S ξ), isFn_lam _, Z, hZ, fun ξ hξ => ?_⟩
  change S ξ (app (lam κ fun ξ => pick (opair A r) (S ξ)) ξ)
  rw [app_lam (h.sub Z hZ ξ hξ)]
  exact (pick_spec (P := opair A r) (𝒜 := S ξ) ((h2 ξ₀ h3 ξ hξ r hr).1 ⟨y, h4, hy⟩)).1

end IsRMeas

/-! ### The collapse of the ultrapower of the universe -/

/-- `y ∈ x` almost everywhere, for functions `y`, `x` on `κ`. -/
def MemD (D y x : V) : Prop := Lrg D fun ξ => app y ξ ∈ app x ξ

@[defn] protected theorem DP.memD {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => MemD (f c) (g c) (h c) := by
  unfold SetModel.MemD; prove_def

/-- `c` is the collapse of the relation `MemD D` on the functions from `κ` to `V_l`. -/
def IsColD (κ D l c : V) : Prop := ∀ x, x ∈ funcs κ (Vs l) → ∀ z, z ∈ app c x ↔ ∃ y, y ∈ funcs κ (Vs l) ∧ MemD D y x ∧ z = app c y

@[defn] protected theorem DP.isColD {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => IsColD (f c) (g c) (h c) (k c) := by unfold SetModel.IsColD; prove_def

namespace IsRMeas

variable {κ D : V} (h : IsRMeas κ D)
include h

/-- Under dependent choice, `MemD D` is well-founded. -/
theorem exists_minimal (hDC : DC V) {B : V} (hB : ∃ x, x ∈ B) : ∃ x, x ∈ B ∧ ∀ y, y ∈ B → ¬ MemD D y x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀⟩ := hB
  obtain ⟨f, -, -, h1⟩ := (hDC B).exists_seq (R := fun x y => MemD D y x) hx₀ hcon
  obtain ⟨ξ, -, h2⟩ := h.exists_of_lrg (h.lrg_forall_omega (S := fun k ξ => app (app f (succ k)) ξ ∈ app (app f k) ξ) h1)
  obtain ⟨z, hz, hmin⟩ := exists_disjoint (nonempty_iff.2 ⟨_, (mem_repl (F := fun k => app (app f k) ξ)).2 ⟨∅, empty_mem_omega, rfl⟩⟩)
  obtain ⟨k, hk, rfl⟩ := (mem_repl).1 hz
  exact hmin _ (h2 k hk) ((mem_repl).2 ⟨succ k, succ_mem_omega hk, rfl⟩)

theorem exists_isColD (hDC : DC V) (l : V) : ∃ c, IsColD κ D l c :=
  exists_collapse (S := funcs κ (Vs l)) (R := MemD D) (by prove_def) fun _ _ hB => h.exists_minimal hDC hB

/-- A function that is almost everywhere an element of `x` is almost everywhere equal to a function with values in the same level as those of `x`. -/
theorem exists_cut {l x y : V} (hl : IsOrd l) (hx : x ∈ funcs κ (Vs l)) (hy : MemD D y x) : ∃ y', y' ∈ funcs κ (Vs l) ∧ Lrg D fun ξ => app y ξ = app y' ξ := by
  classical
  have hx' := mem_funcs.1 hx
  have hd : DT fun c : Fin 1 → V => if app y (c 0) ∈ app x (c 0) then app y (c 0) else ∅ := .ite (by prove_def) (by prove_def) (by prove_def)
  refine ⟨lam κ fun ξ => if app y ξ ∈ app x ξ then app y ξ else ∅, mem_funcs.2 ((isFn_lam _ hd).isFunc fun ξ hξ => ?_), ?_⟩
  · rw [app_lam hξ hd]
    split
    · exact isTrans_Vs hl _ (hx'.app_mem hξ) _ ‹_›
    · exact (isTrans_Vs hl).empty_mem ⟨_, hx'.app_mem hξ⟩
  · obtain ⟨Z, hZ, h1⟩ := hy
    refine ⟨Z, hZ, fun ξ hξ => ?_⟩
    change app y ξ = app (lam κ _) ξ
    rw [app_lam (h.sub Z hZ ξ hξ) hd, ite_eq_left (h1 ξ hξ)]

/-- The collapses of the functions into different levels agree. -/
theorem isColD_agree (hDC : DC V) {l l' c c' : V} (hl : IsOrd l) (hl' : IsOrd l') (hc : IsColD κ D l c) (hc' : IsColD κ D l' c') {x x' : V} (hx : x ∈ funcs κ (Vs l))
    (hx' : x' ∈ funcs κ (Vs l')) (hxx : Lrg D fun ξ => app x ξ = app x' ξ) : app c x = app c' x' := by
  by_contra hcon
  have hB : ∀ x, x ∈ sep (funcs κ (Vs l)) (fun x => ∃ x', x' ∈ funcs κ (Vs l') ∧ (Lrg D fun ξ => app x ξ = app x' ξ) ∧ app c x ≠ app c' x') ↔
    x ∈ funcs κ (Vs l) ∧ ∃ x', x' ∈ funcs κ (Vs l') ∧ (Lrg D fun ξ => app x ξ = app x' ξ) ∧ app c x ≠ app c' x' := fun x => mem_sep
  obtain ⟨x, hx, hmin⟩ := h.exists_minimal hDC ⟨x, (hB x).2 ⟨hx, x', hx', hxx, hcon⟩⟩
  obtain ⟨hx, x', hx', hxx, hne⟩ := (hB x).1 hx
  have key : ∀ y y', y ∈ funcs κ (Vs l) → y' ∈ funcs κ (Vs l') → MemD D y x → (Lrg D fun ξ => app y ξ = app y' ξ) → app c y = app c' y' := fun y y' hy hy' h1 h2 => by
    by_contra h3
    exact hmin y ((hB y).2 ⟨hy, y', hy', h2, h3⟩) h1
  refine hne (ext fun z => ?_)
  rw [hc x hx, hc' x' hx']
  constructor
  · rintro ⟨y, hy, h1, rfl⟩
    have h2 : MemD D y x' := (h.and h1 hxx).mono fun ξ h3 => h3.2 ▸ h3.1
    obtain ⟨y', hy', h3⟩ := h.exists_cut hl' hx' h2
    exact ⟨y', hy', (h.and h2 h3).mono fun ξ h4 => h4.2 ▸ h4.1, key y y' hy hy' h1 h3⟩
  · rintro ⟨y', hy', h1, rfl⟩
    have h2 : MemD D y' x := (h.and h1 hxx).mono fun ξ h3 => h3.2.symm ▸ h3.1
    obtain ⟨y, hy, h3⟩ := h.exists_cut hl hx h2
    have h4 : MemD D y x := (h.and h2 h3).mono fun ξ h4 => h4.2 ▸ h4.1
    exact ⟨y, hy, h4, (key y y' hy hy' h4 (h3.mono fun _ h => h.symm)).symm⟩

/-- **The collapse of the ultrapower of the universe**: a definable function `π` on the functions with domain `κ`, whose values are the sets of the values of `π` at the functions that are
elements almost everywhere. -/
theorem exists_collapse_univ (hDC : DC V) : ∃ π : V → V, (DT fun c : Fin 1 → V => π (c 0)) ∧
    ∀ g, IsFn g κ → ∀ z, z ∈ π g ↔ ∃ y, IsFn y κ ∧ MemD D y g ∧ z = π y := by
  classical
  let P : V → V → Prop := fun g z => ∃ l c, IsOrd l ∧ g ∈ funcs κ (Vs l) ∧ IsColD κ D l c ∧ z = app c g
  have hlvl : ∀ g, IsFn g κ → ∃ l, IsOrd l ∧ g ∈ funcs κ (Vs l) := fun g hg => by
    refine ⟨succ (rk (ran g)), (isOrd_rk _).succ, mem_funcs.2 (hg.isFunc fun ξ hξ => ?_)⟩
    exact isTrans_Vs (isOrd_rk _).succ _ (mem_Vs_succ_rk (ran g)) _ (mem_ran.2 ⟨ξ, hg.opair_app_mem hξ⟩)
  have hrefl : ∀ g, Lrg D fun ξ => app g ξ = app g ξ := fun g => (h.lrg_const.2 trivial).mono fun _ _ => rfl
  have hPu : ∀ g z z', P g z → P g z' → z = z' := fun g z z' ⟨l, c, hl, hg, hc, h1⟩ ⟨l', c', hl', hg', hc', h2⟩ => by
    rw [h1, h2]; exact h.isColD_agree hDC hl hl' hc hc' hg hg' (hrefl g)
  have hPe : ∀ g, IsFn g κ → ∃ z, P g z := fun g hg => by
    obtain ⟨l, hl, hg⟩ := hlvl g hg
    obtain ⟨c, hc⟩ := h.exists_isColD hDC l
    exact ⟨_, l, c, hl, hg, hc, rfl⟩
  have hPf : ∀ g z, P g z → IsFn g κ := fun g z ⟨l, _, _, hg, _⟩ => (mem_funcs.1 hg).isFn
  let π : V → V := fun g => if hg : IsFn g κ then (hPe g hg).choose else ∅
  have hπ : ∀ g, IsFn g κ → P g (π g) := fun g hg => by simp only [π, dite_eq_left hg]; exact (hPe g hg).choose_spec
  refine ⟨π, .of_graph ((by prove_def : DP fun c : Fin 2 → V => P (c 0) (c 1) ∨ (¬ IsFn (c 0) κ ∧ c 1 = ∅)).congr fun c => ?_), fun g hg z => ?_⟩
  · change c 1 = π (c 0) ↔ _
    by_cases hg : IsFn (c 0) κ
    · exact ⟨fun h1 => .inl (h1 ▸ hπ _ hg), fun h1 => hPu _ _ _ (h1.resolve_right fun h2 => h2.1 hg) (hπ _ hg)⟩
    · have h1 : π (c 0) = ∅ := by simp only [π, dite_eq_right hg]
      rw [h1]
      exact ⟨fun h2 => .inr ⟨hg, h2⟩, fun h2 => (h2.resolve_left fun h3 => hg (hPf _ _ h3)).2⟩
  · obtain ⟨l, c, hl, hgl, hc, h1⟩ := hπ g hg
    have h2 : ∀ y, y ∈ funcs κ (Vs l) → π y = app c y := fun y hy => hPu _ _ _ (hπ y (mem_funcs.1 hy).isFn) ⟨l, c, hl, hy, hc, rfl⟩
    rw [h1, hc g hgl]
    constructor
    · rintro ⟨y, hy, h3, rfl⟩
      exact ⟨y, (mem_funcs.1 hy).isFn, h3, (h2 y hy).symm⟩
    · rintro ⟨y, hy, h3, rfl⟩
      obtain ⟨y', hy', h4⟩ := h.exists_cut hl hgl h3
      obtain ⟨l₁, c₁, hl₁, hy₁, hc₁, h5⟩ := hπ y hy
      exact ⟨y', hy', (h.and h3 h4).mono fun ξ h6 => h6.2 ▸ h6.1, by rw [h5]; exact h.isColD_agree hDC hl₁ hl hc₁ hc hy₁ hy' h4⟩

/-! ### Łoś's theorem -/

theorem lrg_congr {Q R : V → Prop} (h1 : ∀ ξ, ξ ∈ κ → (Q ξ ↔ R ξ)) : Lrg D Q ↔ Lrg D R :=
  ⟨fun ⟨Z, hZ, h2⟩ => ⟨Z, hZ, fun ξ hξ => (h1 ξ (h.sub Z hZ ξ hξ)).1 (h2 ξ hξ)⟩, fun ⟨Z, hZ, h2⟩ => ⟨Z, hZ, fun ξ hξ => (h1 ξ (h.sub Z hZ ξ hξ)).2 (h2 ξ hξ)⟩⟩

variable {A : V} (hA : ∀ x : V, IsODR A x) {π : V → V} (hπd : DT fun c : Fin 1 → V => π (c 0))
  (hπ : ∀ g, IsFn g κ → ∀ z, z ∈ π g ↔ ∃ y, IsFn y κ ∧ MemD D y g ∧ z = π y)
include hA hπd hπ

theorem collapse_eq_iff {g g' : V} (hg : IsFn g κ) (hg' : IsFn g' κ) : π g = π g' ↔ Lrg D fun ξ => app g ξ = app g' ξ := by
  have hπ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => π (f c) := fun hf => hπd.subst (t := fun _ => _) fun _ => hf
  constructor
  · intro h1
    refine mem_induction (P := fun z => ∀ g g', IsFn g κ → IsFn g' κ → π g = z → π g' = z → Lrg D fun ξ => app g ξ = app g' ξ) (by prove_def) (fun z ih => ?_) (π g') g g' hg hg' h1 rfl
    have key : ∀ g g', IsFn g κ → IsFn g' κ → π g = z → π g' = z → Lrg D fun ξ => ∀ y, y ∈ app g ξ → y ∈ app g' ξ := fun g g' hg hg' h1 h2 => by
      refine (h.lrg_or (Q := fun ξ => ∀ y, y ∈ app g ξ → y ∈ app g' ξ)).resolve_right fun h3 => ?_
      obtain ⟨k, hk, h4⟩ := h.exists_choice hA (S := fun ξ y => y ∈ app g ξ ∧ y ∉ app g' ξ) (h3.mono fun ξ h4 => by push Not at h4; exact h4)
      have h5 : π k ∈ π g := (hπ g hg _).2 ⟨k, hk, h4.mono fun _ h => h.1, rfl⟩
      rw [h1] at h5
      obtain ⟨k', hk', h6, h7⟩ := (hπ g' hg' _).1 (h2 ▸ h5)
      obtain ⟨ξ, -, ⟨-, h8⟩, h9, h10⟩ := h.exists_of_lrg (h.and h4 (h.and h6 (ih _ h5 k k' hk hk' rfl h7.symm)))
      exact h8 (h10 ▸ h9)
    exact fun g g' hg hg' h1 h2 => (h.and (key g g' hg hg' h1 h2) (key g' g hg' hg h2 h1)).mono fun ξ h3 => ext fun y => ⟨h3.1 y, h3.2 y⟩
  · intro h1
    refine ext fun z => ?_
    rw [hπ g hg, hπ g' hg']
    exact exists_congr fun y => and_congr_right fun _ => and_congr_left fun _ =>
      ⟨fun h2 => (h.and h1 h2).mono fun ξ h3 => h3.1 ▸ h3.2, fun h2 => (h.and h1 h2).mono fun ξ h3 => h3.1.symm ▸ h3.2⟩

theorem collapse_mem_iff {g g' : V} (hg : IsFn g κ) (hg' : IsFn g' κ) : π g ∈ π g' ↔ MemD D g g' := by
  rw [hπ g' hg']
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    exact (h.and h1 ((h.collapse_eq_iff hA hπd hπ hg hy).1 h2)).mono fun ξ h3 => h3.2.symm ▸ h3.1
  · exact fun h1 => ⟨g, hg, h1, rfl⟩

/-- **Łoś's theorem** for the ultrapower of the universe. -/
theorem los {k : ℕ} (φ : L.BoundedFormula Empty k) : ∀ {g : Fin k → V}, (∀ i, IsFn (g i) κ) →
    (RC (fun y => ∃ g, IsFn g κ ∧ y = π g) φ (fun i => π (g i)) ↔ Lrg D fun ξ => φ.Realize Empty.elim fun i => app (g i) ξ) := by
  have hd : ∀ {k : ℕ} (φ : L.BoundedFormula Empty k) (g : Fin k → V), DP fun c : Fin 1 → V => φ.Realize Empty.elim fun i => app (g i) (c 0) := fun φ g =>
    (DP.of_formula φ).subst (t := fun i c => app (g i) (c 0)) fun i => by prove_def
  induction φ with
  | falsum => exact fun _ => ⟨fun h1 => h1.elim, fun h1 => let ⟨_, _, h2⟩ := h.exists_of_lrg h1; h2⟩
  | equal t₁ t₂ =>
    intro g hg
    obtain ⟨i, rfl⟩ := exists_eq_var t₁
    obtain ⟨j, rfl⟩ := exists_eq_var t₂
    exact h.collapse_eq_iff hA hπd hπ (hg i) (hg j)
  | rel r ts =>
    cases r
    intro g hg
    obtain ⟨i, hi⟩ := exists_eq_var (ts 0)
    obtain ⟨j, hj⟩ := exists_eq_var (ts 1)
    have h1 : ∀ w : Fin _ → V, (BoundedFormula.rel Rel.mem ts : L.BoundedFormula Empty _).Realize Empty.elim w ↔ w i ∈ w j := fun w => by
      change Structure.RelMap (L := L) (M := V) Rel.mem _ ↔ Structure.RelMap (L := L) (M := V) Rel.mem _
      refine iff_of_eq (congrArg _ (funext fun k => ?_))
      fin_cases k
      · change (ts 0).realize _ = _; rw [hi]; rfl
      · change (ts 1).realize _ = _; rw [hj]; rfl
    change tv (ts 0) _ ∈ tv (ts 1) _ ↔ _
    rw [hi, hj]
    simp only [h1]
    exact h.collapse_mem_iff hA hπd hπ (hg i) (hg j)
  | imp φ ψ ih₁ ih₂ => exact fun {g} hg => (imp_congr (ih₁ hg) (ih₂ hg)).trans ((h.lrg_imp_iff (hd φ g)).symm)
  | @all k φ ih =>
    intro g hg
    have hs : ∀ y (ξ : V), (fun i => app ((Fin.snoc g y : Fin (k + 1) → V) i) ξ) = Fin.snoc (fun i => app (g i) ξ) (app y ξ) := fun y ξ => by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have h1 : ∀ y, IsFn y κ → (RC (fun y => ∃ g, IsFn g κ ∧ y = π g) φ (Fin.snoc (fun i => π (g i)) (π y)) ↔
        Lrg D fun ξ => φ.Realize Empty.elim (Fin.snoc (fun i => app (g i) ξ) (app y ξ))) := fun y hy => by
      have h2 := ih (g := Fin.snoc g y) (Fin.lastCases (by simpa using hy) fun i => by simpa using hg i)
      simp only [hs] at h2
      rw [← h2]
      refine iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hφ : DP fun c : Fin 2 → V => ¬ φ.Realize Empty.elim (Fin.snoc (fun i => app (g i) (c 0)) (c 1) : Fin (k + 1) → V) := by
      refine DP.not (((DP.of_formula φ).subst (t := Fin.snoc (α := fun _ => (Fin 2 → V) → V) (fun i c => app (g i) (c 0)) fun c => c 1) ?_).congr fun c =>
        iff_of_eq (congrArg _ (funext fun i => ?_)))
      · refine Fin.lastCases ?_ fun i => ?_
        · simpa using DT.var (V := V) (1 : Fin 2)
        · simpa using (by prove_def : DT fun c : Fin 2 → V => app (g i) (c 0))
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    constructor
    · intro h2
      refine (h.lrg_or (hd φ.all g)).resolve_right fun h3 => ?_
      obtain ⟨y, hy, h4⟩ := h.exists_choice hA (S := fun ξ y => ¬ φ.Realize Empty.elim (Fin.snoc (fun i => app (g i) ξ) y : Fin (k + 1) → V))
        (h3.mono fun ξ h4 => by rw [BoundedFormula.realize_all] at h4; push Not at h4; exact h4) hφ
      obtain ⟨ξ, -, h5, h6⟩ := h.exists_of_lrg (h.and h4 ((h1 y hy).1 (h2 _ ⟨y, hy, rfl⟩)))
      exact h5 h6
    · rintro h2 _ ⟨y, hy, rfl⟩
      exact (h1 y hy).2 (h2.mono fun ξ h3 => BoundedFormula.realize_all.1 h3 _)

end IsRMeas

/-! ### Scott's argument -/

/-- **There is no measure for the functions into the sets of reals** when every set is definable from a real and ordinals and in `L(X)`, where `X` is an element of a transitive image of the
reals, and dependent choice holds. -/
theorem not_isRMeas_of_inL {A X T : V} (hDC : DC V) (hA : ∀ x : V, IsODR A x) (hL : ∀ x : V, InL X x) (hT : IsTrans T) (hX : X ∈ T) (hTR : IsImR T) (κ D : V) :
    ¬ IsRMeas κ D := by
  intro h₀
  obtain ⟨κ, hκ, ⟨D, h⟩, hmin⟩ := h₀.ord.exists_least (P := fun κ => ∃ D, IsRMeas κ D) ⟨D, h₀⟩
  obtain ⟨π, hπd, hπ⟩ := h.exists_collapse_univ hDC
  have hπ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => π (f c) := fun hf => hπd.subst (t := fun _ => _) fun _ => hf
  let cn : V → V := fun x => lam κ fun _ => x
  have hcn : ∀ x, IsFn (cn x) κ := fun x => isFn_lam _
  have hcna : ∀ x ξ, ξ ∈ κ → app (cn x) ξ = x := fun x ξ hξ => app_lam (F := fun _ => x) hξ
  let N : V → Prop := fun y => ∃ g, IsFn g κ ∧ y = π g
  -- the ultrapower embedding is elementary
  have hel : ∀ (k : ℕ) (φ : L.BoundedFormula Empty k) (x : Fin k → V), RC N φ (fun i => π (cn (x i))) ↔ φ.Realize Empty.elim x := fun k φ x =>
    (h.los hA hπd hπ φ fun i => hcn (x i)).trans ((h.lrg_congr fun ξ hξ => by simp only [hcna _ _ hξ]).trans h.lrg_const)
  let j : V → classSub N := fun x => ⟨π (cn x), cn x, hcn x, rfl⟩
  have hj : ∀ (k : ℕ) (φ : L.BoundedFormula Empty k) (x : Fin k → V), φ.Realize Empty.elim (fun i => j (x i)) ↔ φ.Realize Empty.elim x := fun k φ x =>
    (rC_iff φ fun i => j (x i)).symm.trans (hel k φ x)
  have hZF : IsZF (classSub N) := by
    have h1 : classSub N ⊨ ZF := ((elemOf j hj).theory_model_iff ZF).1 models_ZF
    infer_instance
  have hUP : ∀ {k : ℕ} {Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop}, UP Φ → ∀ x : Fin k → V, Φ ⟨classSub N⟩ (fun i => j (x i)) ↔ Φ ⟨V⟩ x := fun ⟨φ, hφ⟩ x =>
    (hφ ⟨classSub N⟩ _).trans ((hj _ φ x).trans (hφ ⟨V⟩ x).symm)
  let e : EndEmb (classSub N) V := classEmb fun x y ⟨g, hg, hx⟩ hy => let ⟨y', hy', _, h1⟩ := (hπ g hg y).1 (hx ▸ hy); ⟨y', hy', h1⟩
  have hej : ∀ x, e (j x) = π (cn x) := fun _ => rfl
  have hmemc : ∀ {x y : V}, x ∈ y → π (cn x) ∈ π (cn y) := fun {x y} hxy => (h.collapse_mem_iff hA hπd hπ (hcn x) (hcn y)).2
    ((h.lrg_congr fun ξ hξ => by rw [hcna _ _ hξ, hcna _ _ hξ]).2 (h.lrg_const.2 hxy))
  -- the elements of `T` do not move
  have hfix : ∀ a, a ∈ T → π (cn a) = a := fun a => by
    refine mem_induction (P := fun a => a ∈ T → π (cn a) = a) (by prove_def) (fun a ih ha => ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩) a
    · obtain ⟨y, hy, h1, rfl⟩ := (hπ _ (hcn a) z).1 hz
      have h2 : Lrg D fun ξ => app y ξ ∈ a := (h.lrg_congr fun ξ hξ => by rw [hcna _ _ hξ]).1 h1
      obtain ⟨b, hb, h3⟩ := h.lrg_const_of_isImR hTR (h2.mono fun ξ h3 => hT a ha _ h3)
      obtain ⟨ξ, -, h4, h5⟩ := h.exists_of_lrg (h.and h2 h3)
      have h6 : π y = π (cn b) := (h.collapse_eq_iff hA hπd hπ hy (hcn b)).2 ((h.lrg_congr fun ξ hξ => by rw [hcna _ _ hξ]).2 h3)
      rw [h6, ih b (h5 ▸ h4) hb]; exact h5 ▸ h4
    · have h1 := hmemc hz
      rwa [ih z hz (hT a ha z hz)] at h1
  -- the embedding is increasing on the ordinals
  have hordF : ∀ α, IsOrd α → IsOrd (π (cn α)) := fun α hα =>
    e.isOrd_iff.2 ((hUP (Φ := fun _ c => IsOrd (c 0)) (by prove_up) ![α]).2 hα)
  have hle : ∀ α, IsOrd α → α ⊆ π (cn α) := fun α hα => by
    by_contra hcon
    obtain ⟨β, hβ, h1, h2⟩ := hα.exists_least (P := fun α => ¬ α ⊆ π (cn α)) hcon
    have h3 : π (cn β) ∈ β := ((hordF β hβ).mem_or_subset hβ).resolve_right h1
    have h4 := not_not.1 (h2 _ h3)
    exact mem_irrefl _ (h4 _ (hmemc h3))
  have hordN : ∀ α : V, IsOrd α → ∃ β, e β = α := fun α hα => by
    rcases (hα.subset_iff (hordF α hα)).1 (hle α hα) with h1 | h1
    · obtain ⟨w, -, h2⟩ := e.mem_map.1 ((hej α).symm ▸ h1)
      exact ⟨w, h2.symm⟩
    · exact ⟨j α, h1.symm⟩
  -- so the ultrapower is the universe
  have hall : ∀ x : V, ∃ y, e y = x := fun x => by
    have h1 : InL (e (j X)) x := by rw [hej, hfix X hX]; exact hL x
    obtain ⟨y, hy⟩ := e.exists_of_inL hordN h1
    exact ⟨y, hy.symm⟩
  -- the critical point moves
  have hκF : κ ∈ π (cn κ) := by
    have hid : IsFn (lam κ fun ξ => ξ) κ := isFn_lam _
    have hida : ∀ ξ, ξ ∈ κ → app (lam κ fun ξ => ξ) ξ = ξ := fun ξ hξ => app_lam (F := fun ξ => ξ) hξ
    have h1 : π (lam κ fun ξ => ξ) ∈ π (cn κ) := (h.collapse_mem_iff hA hπd hπ hid (hcn κ)).2
      ((h.lrg_congr fun ξ hξ => by rw [hida ξ hξ, hcna _ _ hξ]; exact iff_true_intro hξ).2 (h.lrg_const.2 trivial))
    have h2 := (hordF κ hκ).mem h1
    refine (hκ.mem_of_subset_of_mem (hordF κ hκ) (fun η hη => ?_) h1)
    have h3 : π (cn η) ∈ π (lam κ fun ξ => ξ) := (h.collapse_mem_iff hA hπd hπ (hcn η) hid).2 ((h.lrg_congr fun ξ hξ => by rw [hida ξ hξ, hcna _ _ hξ]).2 (by
      refine (h.lrg_or (Q := fun ξ => η ∈ ξ)).resolve_right fun ⟨Z, hZ, h4⟩ => ?_
      obtain ⟨ξ, hξ, h5⟩ := h.cofinal Z hZ η hη
      exact h4 ξ hξ h5))
    exact (hκ.mem hη).mem_of_subset_of_mem h2 (hle η (hκ.mem hη)) h3
  -- in the ultrapower the image of `κ` is the least ordinal with such a filter
  have hmin' : UP fun A (c : Fin 1 → A) => ∀ κ', κ' ∈ c 0 → ¬ ∃ D', IsRMeas κ' D' := by prove_up
  have h1 := (hUP hmin' ![κ]).2 fun κ' hκ' => hmin κ' hκ'
  let E : classSub N ≃[L] V := equivOfMem (Equiv.ofBijective e ⟨e.inj, hall⟩) fun x y => e.mem_iff
  obtain ⟨φ, hφ⟩ := hmin'
  have h2 : ∀ κ', κ' ∈ π (cn κ) → ¬ ∃ D', IsRMeas κ' D' := by
    refine (hφ ⟨V⟩ fun _ => π (cn κ)).2 ?_
    have h3 := (hφ ⟨classSub N⟩ fun i => j (![κ] i)).1 h1
    have h4 := (StrongHomClass.realize_boundedFormula E φ (v := Empty.elim) (xs := fun i => j (![κ] i))).2 h3
    refine (iff_of_eq (congrArg₂ _ (funext fun x => x.elim) (funext fun i => ?_))).1 h4
    fin_cases i; rfl
  exact h2 κ hκF ⟨D, h⟩

/-- The pair `⟨A, ℝ⟩` is an element of a transitive image of the reals. -/
theorem exists_trans_isImR {A : V} (hA : A ⊆ Rl V) : ∃ T : V, IsTrans T ∧ opair A (Rl V) ∈ T ∧ IsImR T := by
  let T : V := upair (opair A (Rl V)) (opair A (Rl V)) ∪ (upair (upair A A) (upair A (Rl V)) ∪ (upair A (Rl V) ∪ (Rl V ∪ Vs omega)))
  have hT : ∀ z, z ∈ T ↔ z = opair A (Rl V) ∨ (z = upair A A ∨ z = upair A (Rl V)) ∨ (z = A ∨ z = Rl V) ∨ z ∈ Rl V ∨ z ∈ Vs (omega : V) := fun z => by
    simp only [T, mem_union, mem_upair, or_self]
  refine ⟨T, fun y hy w hw => ?_, (hT _).2 (.inl rfl), (isImR_singleton _).union ((isImR_upair _ _).union ((isImR_upair _ _).union (isImR_Rl.union isImR_Vs_omega)))⟩
  rw [hT] at hy ⊢
  rcases hy with rfl | (rfl | rfl) | (rfl | rfl) | hy | hy
  · unfold opair at hw; rw [mem_upair] at hw; tauto
  · rw [mem_upair, or_self] at hw; tauto
  · rw [mem_upair] at hw; tauto
  · exact .inr (.inr (.inr (.inl (hA w hw))))
  · exact .inr (.inr (.inr (.inl hw)))
  · exact .inr (.inr (.inr (.inr (Rl_subset_Vs_omega hy w hw))))
  · exact .inr (.inr (.inr (.inr (isTrans_Vs isOrd_omega y hy w hw))))

/-- **There is no measure for the functions into the sets of reals** if `V = L(A, ℝ)` for a set `A` of reals and dependent choice holds. -/
theorem not_isRMeas {A : V} (hDC : DC V) (hA : A ⊆ Rl V) (hL : ∀ x : V, InL (opair A (Rl V)) x) (κ D : V) : ¬ IsRMeas κ D :=
  let ⟨_, hT, hX, hTR⟩ := exists_trans_isImR hA
  not_isRMeas_of_inL hDC (fun x => isODR_of_inL hA (hL x)) hL hT hX hTR κ D

/-- **`L(A, ℝ)` has no measure for the functions into the sets of reals.** -/
theorem InL.not_isRMeas {V : Type u} [L.Structure V] [IsZFC V] {A : V} (hA : A ⊆ Rl V) (κ D : classSub (InL (opair A (Rl V)))) : ¬ IsRMeas κ D := by
  refine SetModel.not_isRMeas (InL.dc hA) ?_ (InL.forall_set A) κ D
  rw [← (InL.emb (opair A (Rl V))).subset_iff, InL.emb_apply, InL.emb_apply, InL.coe_Rl]; exact hA

end SetModel
