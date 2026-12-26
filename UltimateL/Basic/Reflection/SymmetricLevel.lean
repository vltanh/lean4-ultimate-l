module

public import UltimateL.Basic.Reflection.ConeUltrapower
public import UltimateL.Basic.Reflection.SectionTrees
public import UltimateL.Basic.Determinacy.RealFormulas
public import UltimateL.Basic.Determinacy.WadgeDeterminacy
public import UltimateL.Basic.Forcing.SymmetricChain
public import UltimateL.Basic.Suslin.TraceList

/-!
# A level of a constructible hierarchy over the reals of a symmetric extension

The proof of the reflection theorem works with a model `L(A, ℝ)` of determinacy in which a real formula `ψ` holds for some set of reals, and for no set of reals that is reducible to a section of the
projection of a good tree `T`. A level of this model is also a level of the hierarchy over the tree and the reals of a symmetric extension by the Levy collapse. This file states the properties of
the level by one formula, so that they can be forced.

* `Ctr e ψ κ T κ' S x₀` is the list of the properties of the model. `T` is a good tree on `ω × κ` for the numbers `e`, its lists capture all sets of reals (`CapBy`), the complement of its projection is
  not Suslin, `S` and `κ'` are the cone ultrapowers of `T` and `κ`, and `ψ` holds at `x₀` for some set of reals but for no set `rd C_x r`, where `C_x` is the section `gsc (num (e 2)) U x` of the
  projection `U` at `x ∈ U`, and the real `r` codes a continuous function. For each `x ∈ U` the least level of `L(C_x, ℝ)` that satisfies ZF exists and satisfies AD (`LevelAD`).
* `ctL κ T κ' S x₀ R γ` is the level `γ` of the hierarchy over the tuple of these sets and the set `R` of reals. `SymCtr` says that this level satisfies ZF and `Ctr`, that `R` is the set of its reals, and
  that its ordinals are the members of `γ`.
* `symR l D G` is the set of the reals that have a name in `D` for the restriction of `G` to some `Col(ω, <α)`, `α ∈ l`, and `symD l` is a sufficient set of names.

## Main results

* `UP.ctr`, `UP.symCtr`: one formula defines these predicates in all models of ZF.
* `EndEmb.symCtr_iff`: `SymCtr` is absolute. `SymCtr.exists_model`: the level as a model of ZF in which `Ctr` holds.
* `IsImg.mem_symR`: the reals in `symR` for a generic filter on `Col(ω, <l)` are the reals of the extensions by its restrictions.

## References

* J. R. Steel, *The derived model theorem*, Sections 6 and 7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v w

/-! ### Truth in a set, uniformly -/

/-- One formula defines the truth of `φ` in a set, in all models of ZF. -/
theorem UP.rIn {n : ℕ} (φ : L.BoundedFormula Empty n) : ∀ {m : ℕ} {f : ∀ A : ZModel.{u}, (Fin m → A) → A} {v : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A},
    UT f → (∀ i, UT (v i)) → UP fun A c => RIn (f A c) φ fun i => v i A c := by
  induction φ with
  | falsum => exact fun _ _ => UP.false
  | equal t₁ t₂ => exact fun hf hv => UP.eq (UT.tv hv t₁) (UT.tv hv t₂)
  | rel r ts =>
    cases r
    exact fun hf hv => UP.mem (UT.tv hv (ts 0)) (UT.tv hv (ts 1))
  | imp φ ψ ih₁ ih₂ => exact fun hf hv => (ih₁ hf hv).imp (ih₂ hf hv)
  | @all k φ ih =>
    intro m f v hf hv
    let w : Fin (k + 1) → ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A :=
      Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A) (fun i A c => v i A (Fin.init c)) fun _ c => c (Fin.last m)
    have hw : ∀ i, UT (w i) := by
      refine Fin.lastCases ?_ fun i => ?_
      · simpa [w] using UT.var (Fin.last m)
      · simpa [w] using (hv i).comp_init
    refine UP.all (UP.imp (UP.mem (.var _) hf.comp_init) ((ih hf.comp_init hw).congr fun A c => iff_of_eq (congrArg _ ?_)))
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [w]

/-! ### The counterexample -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- On a cone of reals `x` the trace of `E` on `x` is a member of the sequence `Ξ x`. -/
def CapBy (Ξ E : V) : Prop := Cn Dg fun x => ∃ β, β ∈ dom (app Ξ x) ∧ app (app Ξ x) β = trE E x

@[defn] protected theorem DP.capBy {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => CapBy (f c) (g c) := by unfold SetModel.CapBy; prove_def

/-- The model is `L(A, ℝ)` for a set `A` of reals, it satisfies AD and DC, and it has a good tree `T` whose projection `U` has a complement that is not Suslin, with lists that capture every set of reals.
The formula `ψ` holds at `x₀` for some set of
reals, and it holds for no set of reals that is reducible to one of the sections `C_x`, `x ∈ U`, of `U`. For each `x ∈ U` the least level of `L(C_x, ℝ)` that satisfies ZF exists and satisfies AD. The
ordinal `κ'` and the tree `S` are the cone ultrapowers of `κ` and `T`. -/
structure Ctr (e : Fin 5 → ℕ) (ψ : RF 1) (κ T κ' S x₀ : V) : Prop where
  ad : AD V
  dc : DC V
  gt : ∃ Ξ, IsGT e κ T Ξ ∧ ∀ E, E ⊆ Rl V → CapBy Ξ E
  last : Last κ T
  ulO : κ' = ulO κ
  ulT : S = ulT κ T
  real : x₀ ∈ Rl V
  gen : ∃ A, A ⊆ Rl V ∧ ∀ x, InL (opair A (Rl V)) x
  lev : ∀ x, x ∈ proj T κ → LevelAD (gsc (num (e 2)) (proj T κ) x)
  ex : ∃ E, E ⊆ Rl V ∧ ψ.Real E ![x₀]
  not_rd : ∀ x, x ∈ proj T κ → ∀ r, r ∈ Rl V → IsCts (lam (Rl V) (cf (odd r))) → ¬ ψ.Real (rd (gsc (num (e 2)) (proj T κ) x) r) ![x₀]

theorem ctr_iff {e : Fin 5 → ℕ} {ψ : RF 1} {κ T κ' S x₀ : V} : Ctr e ψ κ T κ' S x₀ ↔ AD V ∧ DC V ∧ (∃ Ξ, IsGT e κ T Ξ ∧ ∀ E, E ⊆ Rl V → CapBy Ξ E) ∧ Last κ T ∧ κ' = ulO κ ∧ S = ulT κ T ∧ x₀ ∈ Rl V ∧
    (∃ A, A ⊆ Rl V ∧ ∀ x, InL (opair A (Rl V)) x) ∧ (∀ x, x ∈ proj T κ → LevelAD (gsc (num (e 2)) (proj T κ) x)) ∧ (∃ E, E ⊆ Rl V ∧ ψ.Real E ![x₀]) ∧
    ∀ x, x ∈ proj T κ → ∀ r, r ∈ Rl V → IsCts (lam (Rl V) (cf (odd r))) → ¬ ψ.Real (rd (gsc (num (e 2)) (proj T κ) x) r) ![x₀] :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

/-- The value at the set `g` of the relation `t` between elements and conditions. -/
noncomputable def vlN (g t : V) : V := sep (dom t) fun u => ∃ q, q ∈ g ∧ opair u q ∈ t

@[defn] protected theorem DT.vlN {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => vlN (f c) (g c) := by unfold SetModel.vlN; prove_def

theorem vlN_eq (g t : V) : vlN g t = ev g (selN t) := ext fun u => by
  rw [vlN, (mem_sep), mem_ev_selN]
  exact ⟨fun h => h.2, fun ⟨q, hq, h⟩ => ⟨mem_dom.2 ⟨q, h⟩, q, hq, h⟩⟩

/-- The reals of the symmetric extension: the reals with a name in `D` for the restriction of `G` to `Col(ω, <α)`, for some `α ∈ l`. -/
noncomputable def symR (l D G : V) : V := sep (Rl V) fun y => ∃ α, α ∈ l ∧ ∃ t, t ∈ D ∧ y = vlN (G ∩ colP α) t

@[defn] protected theorem DT.symR {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => symR (f c) (g c) (h c) := by unfold SetModel.symR; prove_def

end Defs

/-- `Ctr` is given by one formula in all models of ZF. -/
theorem UP.ctr (e : Fin 5 → ℕ) (ψ : RF 1) : UP.{u} fun _ (c : Fin 5 → _) => Ctr e ψ (c 0) (c 1) (c 2) (c 3) (c 4) := by
  simp only [ctr_iff]
  refine .and (by unfold AD; prove_up) (.and (by unfold DC; prove_up) (.and (by unfold CapBy; prove_up) (.and (by prove_up) (.and (by prove_up) (.and (by prove_up) (.and (by prove_up)
    (.and (by unfold InL; prove_up) (.and (by prove_up) (.and (.ex (.and (by prove_up) ?_)) (.all (.imp (by prove_up) (.all (.imp (by prove_up) (.imp ?_ (.not ?_)))))))))))))))
  · refine (UP.real ψ (.var (Fin.last 5)) (t := fun _ _ c => c 4) fun _ => .var 4).congr fun A c => iff_of_eq (congrArg _ ?_)
    ext i; fin_cases i; rfl
  · unfold IsCts; prove_up
  · refine (UP.real ψ (f := fun A (c : Fin 7 → A) => rd (gsc (num (e 2)) (proj (c 1) (c 0)) (c 5)) (c 6)) (by prove_up) (t := fun _ _ c => c 4) fun _ => .var 4).congr
      fun A c => iff_of_eq (congrArg _ ?_)
    ext i; fin_cases i; rfl

/-- A formula for `Ctr`. -/
noncomputable def ctF (e : Fin 5 → ℕ) (ψ : RF 1) : L.BoundedFormula Empty 5 := (UP.ctr.{u} e ψ).choose

section SymCtr

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The level `Lv ⟨p, R⟩ γ` of the hierarchy over the set `R` of reals and the tuple `p` of `κ`, `T`, `κ'`, `S`, `x₀`. -/
noncomputable def ctL (κ T κ' S x₀ R γ : V) : V := Lv (opair (opair (opair κ T) (opair (opair κ' S) x₀)) R) γ

@[defn] protected theorem DT.ctL {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DT fun c => ctL (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.ctL; prove_def

/-- The level `ctL κ T κ' S x₀ R γ` satisfies ZF, its ordinals are the elements of `γ`, its reals are the elements of `R`, and `Ctr` holds in it. -/
structure SymCtr (e : Fin 5 → ℕ) (ψ : RF 1) (κ T κ' S x₀ R γ : V) : Prop where
  isOrd : IsOrd γ
  zf : IsZFs (ctL κ T κ' S x₀ R γ)
  ord : ∀ α, α ∈ ctL κ T κ' S x₀ R γ → IsOrd α → α ∈ γ
  sub : R ⊆ Rl V
  real : ∀ y, y ∈ ctL κ T κ' S x₀ R γ → y ∈ Rl V → y ∈ R
  ctr : RIn (ctL κ T κ' S x₀ R γ) (ctF.{u} e ψ) ![κ, T, κ', S, x₀]

theorem symCtr_iff {e : Fin 5 → ℕ} {ψ : RF 1} {κ T κ' S x₀ R γ : V} : SymCtr e ψ κ T κ' S x₀ R γ ↔ IsOrd γ ∧ IsZFs (ctL κ T κ' S x₀ R γ) ∧
    (∀ α, α ∈ ctL κ T κ' S x₀ R γ → IsOrd α → α ∈ γ) ∧ R ⊆ Rl V ∧ (∀ y, y ∈ ctL κ T κ' S x₀ R γ → y ∈ Rl V → y ∈ R) ∧
    RIn (ctL κ T κ' S x₀ R γ) (ctF.{u} e ψ) ![κ, T, κ', S, x₀] :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

end SymCtr

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.vlN (hf : UT f) (hg : UT g) : UT fun A c => vlN (f A c) (g A c) := by unfold SetModel.vlN; prove_up

@[defnu] protected theorem UT.symR (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => symR (f A c) (g A c) (h A c) := by unfold SetModel.symR; prove_up

@[defnu] protected theorem UT.ctL {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆)
    (h₇ : UT f₇) : UT fun A c => ctL (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) := by unfold SetModel.ctL; prove_up

@[defnu] protected theorem UP.symCtr {e : Fin 5 → ℕ} {ψ : RF 1} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) (h₆ : UT f₆) (h₇ : UT f₇) : UP fun A c => SymCtr e ψ (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) := by
  simp only [symCtr_iff]
  refine .and (by prove_up) (.and (by prove_up) (.and (by prove_up) (.and (by prove_up) (.and (by prove_up) ?_))))
  refine (UP.rIn (ctF.{u} e ψ) (v := ![f₁, f₂, f₃, f₄, f₅]) (h₁.ctL h₂ h₃ h₄ h₅ h₆ h₇) fun i => ?_).congr fun A c => iff_of_eq (congrArg _ ?_)
  · fin_cases i <;> assumption
  · ext i; fin_cases i <;> rfl

end Uniform

/-! ### The level as a model -/

theorem EndEmb.map_ctL {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (i : EndEmb W U) (κ T κ' S x₀ R γ : W) :
    i (ctL κ T κ' S x₀ R γ) = ctL (i κ) (i T) (i κ') (i S) (i x₀) (i R) (i γ) := by unfold ctL; simp

/-- `SymCtr` is absolute. -/
theorem EndEmb.symCtr_iff {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (i : EndEmb W U) {e : Fin 5 → ℕ} {ψ : RF 1} {κ T κ' S x₀ R γ : W} :
    SymCtr e ψ (i κ) (i T) (i κ') (i S) (i x₀) (i R) (i γ) ↔ SymCtr e ψ κ T κ' S x₀ R γ := by
  rw [SetModel.symCtr_iff, SetModel.symCtr_iff, ← i.map_ctL, i.isOrd_iff, i.isZFs_iff, i.forall_mem, i.forall_mem]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · simp only [i.isOrd_iff, i.mem_iff]
  · exact ⟨fun h y hy => i.mem_Rl_iff.1 (h _ (i.mem_iff.2 hy)), fun h y hy => by obtain ⟨y, hy', rfl⟩ := i.mem_map.1 hy; exact i.mem_Rl_iff.2 (h y hy')⟩
  · simp only [i.mem_Rl_iff, i.mem_iff]
  · rw [← i.rIn_iff]
    refine iff_of_eq (congrArg _ ?_)
    ext j; fin_cases j <;> rfl

/-- The level of `SymCtr` as a model of ZF in which `Ctr` holds. -/
theorem SymCtr.exists_model {V : Type u} [L.Structure V] [IsZF V] {e : Fin 5 → ℕ} {ψ : RF 1} {κ T κ' S x₀ R γ : V} (h : SymCtr e ψ κ T κ' S x₀ R γ) :
    ∃ (Q : Type u) (_ : L.Structure Q) (_ : IsZF Q) (q : EndEmb Q V) (κ₁ T₁ κ₁' S₁ x₁ : Q), Ctr e ψ κ₁ T₁ κ₁' S₁ x₁ ∧ q κ₁ = κ ∧ q T₁ = T ∧ q κ₁' = κ' ∧ q S₁ = S ∧ q x₁ = x₀ ∧
      (∀ y, y ∈ Rl V → ((∃ r, y = q r) ↔ y ∈ R)) ∧ ∀ α : Q, IsOrd α → q α ∈ γ := by
  have ht : IsTrans (ctL κ T κ' S x₀ R γ) := isTrans_Lv _ _
  have := h.zf.isZF
  have h0 : opair (opair (opair κ T) (opair (opair κ' S) x₀)) R ∈ ctL κ T κ' S x₀ R γ := self_mem_Lv _ _
  obtain ⟨h2, hR⟩ := ht.of_opair_mem h0
  obtain ⟨h3, h4⟩ := ht.of_opair_mem h2
  obtain ⟨h5, h6⟩ := ht.of_opair_mem h3
  obtain ⟨h7, h8⟩ := ht.of_opair_mem h4
  obtain ⟨h9, h10⟩ := ht.of_opair_mem h7
  refine ⟨setSub (ctL κ T κ' S x₀ R γ), inferInstance, inferInstance, setEmb ht, ⟨κ, h5⟩, ⟨T, h6⟩, ⟨κ', h9⟩, ⟨S, h10⟩, ⟨x₀, h8⟩, ?_, rfl, rfl, rfl, rfl, rfl, fun y hy => ?_, fun α hα => ?_⟩
  · refine ((UP.ctr.{u} e ψ).choose_spec ⟨setSub (ctL κ T κ' S x₀ R γ)⟩ ![⟨κ, h5⟩, ⟨T, h6⟩, ⟨κ', h9⟩, ⟨S, h10⟩, ⟨x₀, h8⟩]).2 ((rIn_iff _ _).1 ?_)
    refine (iff_of_eq (congrArg _ ?_)).1 h.ctr
    ext j; fin_cases j <;> rfl
  · exact ⟨fun ⟨r, hr⟩ => h.real y (hr ▸ r.2) hy, fun h => ⟨⟨y, ht _ hR _ h⟩, rfl⟩⟩
  · exact h.ord _ α.2 ((setEmb ht).isOrd_iff.2 hα)

/-! ### The reals of the symmetric extension -/

/-- The restriction of a generic filter on `Col(ω, <l)` to `Col(ω, <α)`. -/
theorem Generic.exists_restrict_levyCol {V : Type u} [L.Structure V] [IsZF V] {α l : V} (hl : IsOrd l) (hα : α ∈ l) (H : Generic (levyCol l)) :
    ∃ k : Generic (levyCol α), ∀ q, q ∈ k ↔ q ∈ H ∧ q ∈ colP α := by
  have hαl := hl.1 _ hα
  have hαo := hl.mem hα
  have hup : ∀ {p q}, p ∈ H → q ∈ colP l → q ⊆ p → q ∈ H := fun hp hq h => H.up hp (le_colR.2 ⟨H.mem_P hp, hq, h⟩)
  have hi : ∀ {p}, p ∈ H → p ∩ colS α ∈ H ∧ p ∩ colS α ∈ colP α := fun {p} hp => by
    have h1 := inter_colS_mem (H.mem_P hp) α
    exact ⟨hup hp (colP_mono hαl _ h1) fun z hz => (mem_inter.1 hz).1, h1⟩
  refine ⟨⟨{q | q ∈ H ∧ q ∈ colP α}, fun h => h.2, fun {p q} hp h => ?_, fun {p q} hp hq => ?_, fun D hD => ?_⟩, fun q => Iff.rfl⟩
  · obtain ⟨-, hq, h1⟩ := le_colR.1 h
    exact ⟨hup hp.1 (colP_mono hαl _ hq) h1, hq⟩
  · obtain ⟨r, hr, h1, h2⟩ := H.dir hp.1 hq.1
    obtain ⟨h3, h4⟩ := hi hr
    have h5 : ∀ {p}, p ∈ colP α → Le (levyCol l).P (levyCol l).R r p → Le (levyCol α).P (levyCol α).R (r ∩ colS α) p := fun hp h =>
      le_colR.2 ⟨h4, hp, fun z hz => mem_inter.2 ⟨(le_colR.1 h).2.2 z hz, colP_subset hp hz⟩⟩
    exact ⟨_, ⟨h3, h4⟩, h5 hp.2 h1, h5 hq.2 h2⟩
  · obtain ⟨q, hq, d, hd, hdα, hdq⟩ := H.meets' (D := fun q => ∃ d, d ∈ D ∧ d ∈ colP α ∧ d ⊆ q) (by prove_def) fun q hq => by
      obtain ⟨d, hd, h1⟩ := hD _ (inter_colS_mem hq α)
      obtain ⟨hdα, -, h2⟩ := le_colR.1 h1
      have h3 := union_mem_colP hαo hαl hdα (Subset.refl d) hq h2
      exact ⟨d ∪ q, le_colR.2 ⟨h3, hq, fun z hz => mem_union.2 (.inr hz)⟩, d, hd, hdα, fun z hz => mem_union.2 (.inl hz)⟩
    exact ⟨d, hd, hup hq (colP_mono hαl _ hdα) hdq, hdα⟩

/-- The names for the reals of the symmetric extension. -/
noncomputable def symD {V : Type u} [L.Structure V] [IsZF V] (l : V) : V := power (prod (prod omega omega) (colP l))

@[defnu] protected theorem UT.symD {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => symD (f A c) := by unfold SetModel.symD; prove_up

/-- The reals of the symmetric extension are the reals that belong to an extension by the restriction of the filter to some `Col(ω, <α)`. -/
theorem IsImg.mem_symR {V U : Type u} [L.Structure V] [L.Structure U] [IsZF V] [IsZF U] {e : EndEmb V U} {l : V} (hl : IsOrd l) {H : Generic (levyCol l)} {S : U} (h : IsImg e H S)
    {y : U} : y ∈ symR (e l) (e (symD l)) S ↔ y ∈ Rl U ∧ ∃ α, α ∈ l ∧ ∃ a, y = ev (S ∩ e (colP α)) (e a) := by
  rw [symR, (mem_sep), e.exists_mem]
  refine and_congr_right fun hy => exists_congr fun α => and_congr_right fun hα => ?_
  rw [e.exists_mem, ← e.map_colP]
  simp only [vlN_eq, ← e.map_selN]
  refine ⟨fun ⟨t, _, h⟩ => ⟨_, h⟩, fun h1 => ?_⟩
  obtain ⟨k, hk⟩ := H.exists_restrict_levyCol hl hα
  have h2 : IsImg e k (S ∩ e (colP α)) := fun u => by
    rw [mem_inter, h u]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, h3⟩; exact ⟨q, (hk q).2 ⟨hq, e.mem_iff.1 h3⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨⟨q, ((hk q).1 hq).1, rfl⟩, e.mem_iff.2 ((hk q).1 hq).2⟩
  obtain ⟨t, ht, h3⟩ := h2.exists_selN (A := prod omega omega) h1 (by rw [e.map_prod, e.map_omega]; exact (mem_Rl.1 hy).1)
  refine ⟨t, mem_power.2 fun z hz => ?_, by rw [e.map_selN]; exact h3⟩
  obtain ⟨a, q, ha, hq, rfl⟩ := mem_prod.1 (mem_power.1 ht z hz)
  exact opair_mem_prod.2 ⟨ha, colP_mono (hl.1 _ hα) _ hq⟩

end SetModel
