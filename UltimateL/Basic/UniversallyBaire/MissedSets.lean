module

public import UltimateL.Basic.StationaryTower.WoodinCapturing
public import UltimateL.Basic.UniversallyBaire.CollapseReduction

/-!
# The missed sets of a tree

Let `T` be a tree on `ω × α` and `ρ` a limit ordinal. `missP T α ρ` is the set of the countable `x ⊆ V_{ρ+1}` that contain a poset `ℙ ∈ V_ρ`, a name `τ` of a real and a
condition that forces `τ ∉ p[T]`, together with a descending sequence of conditions that meets the dense sets in `x` and decides `τ` to be a real in `p[T]`. So the real `τ` of a filter
that is generic over the collapse of `x` is in `p[T]`, although the collapse of `x` misses it.

* `UP.forces`: one formula defines the forcing relation of a formula in all models of ZF.
* `AvP P R τ T α p`: the condition `p` forces that the real given by the coherent name `τ` is not in `p[T]` (`avP_iff`).

## References

* J. R. Steel, *The derived model theorem*, Section 4 (the tree production lemma).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### The forcing relation in all models -/

section Uniform

variable {n : ℕ} {f g h k l : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.fEq (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) (hl : UT l) :
    UP fun A c => FEq (f A c) (g A c) (h A c) (k A c) (l A c) := by unfold FEq Bisim Match; prove_up

@[defnu] protected theorem UP.fMem (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) (hl : UT l) :
    UP fun A c => FMem (f A c) (g A c) (h A c) (k A c) (l A c) := by unfold FMem; prove_up

@[defnu] protected theorem UT.chk (hf : UT f) : UT fun A c => chk (f A c) := by unfold SetModel.chk; prove_up

@[defnu] protected theorem UT.genN (hf : UT f) : UT fun A c => genN (f A c) := by unfold SetModel.genN SetModel.selN SetModel.nm; prove_up

theorem UT.tv {m : ℕ} {v : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A} (hv : ∀ i, UT (v i)) (t : L.Term (Empty ⊕ Fin n)) :
    UT fun A c => SetModel.tv t fun i => v i A c := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact hv i
  | func f _ => exact f.elim

/-- One formula defines the forcing relation for `φ` in all models of ZF. -/
theorem UP.forces (φ : L.BoundedFormula Empty n) : ∀ {m : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin m → A) → A} {v : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A},
    UT f → UT g → UT h → (∀ i, UT (v i)) → UP fun A c => Forces (f A c) (g A c) φ (h A c) fun i => v i A c := by
  induction φ with
  | falsum => exact fun _ _ _ _ => UP.false
  | equal t₁ t₂ => exact fun hf hg hh hv => UP.fEq hf hg hh (UT.tv hv t₁) (UT.tv hv t₂)
  | rel r ts =>
    cases r
    exact fun hf hg hh hv => UP.fMem hf hg hh (UT.tv hv (ts 0)) (UT.tv hv (ts 1))
  | imp φ ψ ih₁ ih₂ =>
    intro m f g h v hf hg hh hv
    refine (UP.mem hh hf).and (UP.all (UP.imp ?_ ((ih₁ hf.comp_init hg.comp_init (.var _) fun i => (hv i).comp_init).imp
      (ih₂ hf.comp_init hg.comp_init (.var _) fun i => (hv i).comp_init))))
    unfold Le; prove_up
  | @all k φ ih =>
    intro m f g h v hf hg hh hv
    refine (UP.mem hh hf).and (UP.all ?_)
    let w : Fin (k + 1) → ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A :=
      Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A) (fun i A c => v i A (Fin.init c)) fun _ c => c (Fin.last m)
    have hw : ∀ i, UT (w i) := by
      refine Fin.lastCases ?_ fun i => ?_
      · simpa [w] using UT.var (Fin.last m)
      · simpa [w] using (hv i).comp_init
    refine (ih hf.comp_init hg.comp_init hh.comp_init hw).congr fun A c => iff_of_eq (congrArg _ ?_)
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [w]

end Uniform

namespace NameSpace

/-! ### Conditions that avoid the projection of a tree -/

theorem UP.notMem_proj_rdn : UP.{u} fun _ (c : Fin 4 → _) => rdn (c 0) (c 1) ∉ proj (c 2) (c 3) := by prove_up

/-- A formula that says that the real given by a name and a filter is not in the projection of a tree. -/
noncomputable def avF : L.BoundedFormula Empty 4 := UP.notMem_proj_rdn.{u}.choose

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {n : ℕ} {P R T α ρ τ p : V}

/-- The condition `p` forces that the real given by the name `τ` is not in the projection of `T`. -/
def AvP (P R τ T α p : V) : Prop := Forces P R avF.{u} p ![chk τ, genN P, chk T, chk α]

@[defn] protected theorem DP.avP {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => AvP (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by
  refine (DP.forces avF.{u} (v := ![fun c => chk (f₃ c), fun c => genN (f₁ c), fun c => chk (f₄ c), fun c => chk (f₅ c)]) h₁ h₂ h₆ ?_).congr
    fun c => iff_of_eq (congrArg (Forces (f₁ c) (f₂ c) avF.{u} (f₆ c)) ?_)
  · intro i; fin_cases i
    · exact (by prove_def : DT fun c => chk (f₃ c))
    · exact (by prove_def : DT fun c => genN (f₁ c))
    · exact (by prove_def : DT fun c => chk (f₄ c))
    · exact (by prove_def : DT fun c => chk (f₅ c))
  · ext i; fin_cases i <;> rfl

@[defnu] protected theorem UP.avP {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅)
    (h₆ : UT f₆) : UP fun A c => AvP (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  refine (UP.forces avF.{u} (v := ![fun A c => chk (f₃ A c), fun A c => genN (f₁ A c), fun A c => chk (f₄ A c), fun A c => chk (f₅ A c)]) h₁ h₂ h₆ ?_).congr
    fun A c => iff_of_eq (congrArg (Forces (f₁ A c) (f₂ A c) avF.{u} (f₆ A c)) ?_)
  · intro i; fin_cases i
    · exact h₃.chk
    · exact h₁.genN
    · exact h₄.chk
    · exact h₅.chk
  · ext i; fin_cases i <;> rfl

theorem AvP.mem (h : AvP P R τ T α p) : p ∈ P := Forces.mem h

theorem AvP.mono {q : V} (hP : IsPoset P R) (h : AvP P R τ T α p) (hq : Le P R q p) : AvP P R τ T α q := Forces.mono hP h hq

/-- The truth lemma for `AvP`. -/
theorem notMem_proj_rdn_iff {ℙ : ForcingNotion V} (G : Generic ℙ) :
    rdn (G.chkEmb τ) G.gen ∉ proj (G.chkEmb T) (G.chkEmb α) ↔ ∃ p, p ∈ G ∧ AvP ℙ.P ℙ.R τ T α p := by
  have h1 := G.realize_iff avF.{u} ![chk τ, genN ℙ.P, chk T, chk α]
  rw [show (fun j => G.val ((![chk τ, genN ℙ.P, chk T, chk α] : Fin 4 → V) j)) = ![G.chkEmb τ, G.gen, G.chkEmb T, G.chkEmb α] from by
    funext j; fin_cases j <;> rfl] at h1
  exact (UP.notMem_proj_rdn.{u}.choose_spec ⟨G.Ext⟩ ![G.chkEmb τ, G.gen, G.chkEmb T, G.chkEmb α]).trans h1

/-- A condition forces that a real is not in the projection of `T` when this holds in all generic extensions by filters that contain it. -/
theorem avP_iff [Countable V] {ℙ : ForcingNotion V} :
    AvP ℙ.P ℙ.R τ T α p ↔ p ∈ ℙ.P ∧ ∀ G : Generic ℙ, p ∈ G → rdn (G.chkEmb τ) G.gen ∉ proj (G.chkEmb T) (G.chkEmb α) := by
  refine ⟨fun h => ⟨h.mem, fun G hG => (notMem_proj_rdn_iff G).2 ⟨p, hG, h⟩⟩, fun ⟨hp, h⟩ => Forces.of_dense ℙ.isPoset hp fun q hq => ?_⟩
  obtain ⟨G, hG⟩ := exists_generic ℙ hq.1
  obtain ⟨r, hr, h1⟩ := (notMem_proj_rdn_iff G).1 (h G (G.up hG hq))
  obtain ⟨s, -, h2, h3⟩ := G.dir hG hr
  exact ⟨s, h2, h1.mono ℙ.isPoset h3⟩

/-! ### The missed sets -/

/-- `D` is a dense set of conditions. -/
def Dns (P R D : V) : Prop := D ⊆ P ∧ ∀ p, p ∈ P → ∃ q, q ∈ D ∧ Le P R q p

@[defn] protected theorem DP.dns {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => Dns (f c) (g c) (h c) := by
  unfold SetModel.NameSpace.Dns; prove_def

/-- The poset `(P, R) ∈ V_ρ`, the coherent name `τ`, and the descending sequence `s` of conditions, all in `x`, witness that `x` is missed by the tree `T`: the first condition forces that
the real `τ` is not in `p[T]`, each dense set that belongs to `x` has an element in `x` above some condition of `s`, and `s` decides `τ` to be the real `y ∈ p[T]`. -/
structure IsMiss (T α ρ x P R τ s y : V) : Prop where
  poset : IsPoset P R
  P_mem : P ∈ x ∧ P ∈ Vs ρ
  R_mem : R ∈ x ∧ R ∈ Vs ρ
  τ_mem : τ ∈ x
  coh : Coh P R τ
  avoid : AvP P R τ T α (app s ∅)
  func : IsFunc s omega x
  desc : ∀ n, n ∈ (omega : V) → Le P R (app s (succ n)) (app s n)
  meets : ∀ D, D ∈ x → Dns P R D → ∃ n, n ∈ (omega : V) ∧ ∃ d, d ∈ D ∧ d ∈ x ∧ Le P R (app s n) d
  dec : ∀ n, n ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ Dec P R τ n (app y n) (app s m)
  mem : y ∈ proj T α

theorem isMiss_iff {x s y : V} : IsMiss T α ρ x P R τ s y ↔ IsPoset P R ∧ (P ∈ x ∧ P ∈ Vs ρ) ∧ (R ∈ x ∧ R ∈ Vs ρ) ∧ τ ∈ x ∧ Coh P R τ ∧ AvP P R τ T α (app s ∅) ∧
    IsFunc s omega x ∧ (∀ n, n ∈ (omega : V) → Le P R (app s (succ n)) (app s n)) ∧
    (∀ D, D ∈ x → Dns P R D → ∃ n, n ∈ (omega : V) ∧ ∃ d, d ∈ D ∧ d ∈ x ∧ Le P R (app s n) d) ∧
    (∀ n, n ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ Dec P R τ n (app y n) (app s m)) ∧ y ∈ proj T α :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

@[defn] protected theorem DP.isMiss {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆)
    (h₇ : DT f₇) (h₈ : DT f₈) (h₉ : DT f₉) : DP fun c => IsMiss (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) (f₉ c) :=
  DP.congr (by prove_def) fun _ => isMiss_iff

@[defnu] protected theorem UP.isMiss {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅)
    (h₆ : UT f₆) (h₇ : UT f₇) (h₈ : UT f₈) (h₉ : UT f₉) :
    UP fun A c => IsMiss (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) (f₈ A c) (f₉ A c) :=
  UP.congr (by unfold Coh Dns Dec IsPoset; prove_up) fun _ _ => isMiss_iff

end ZF

end NameSpace

open NameSpace

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {n : ℕ} {T α ρ x : V}

/-- The countable subsets of `V_{ρ+1}` that are missed by the tree `T` on `ω × α`. -/
noncomputable def missP (T α ρ : V) : V :=
  sep (power (Vs (succ ρ))) fun x => x ≼ᶜ omega ∧ ∃ P R τ s y, IsMiss T α ρ x P R τ s y

@[defn] protected theorem DT.missP {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => missP (f c) (g c) (h c) := by
  unfold SetModel.missP; prove_def

theorem mem_missP : x ∈ missP T α ρ ↔ x ⊆ Vs (succ ρ) ∧ x ≼ᶜ omega ∧ ∃ P R τ s y, IsMiss T α ρ x P R τ s y := by
  rw [missP, mem_sep, mem_power]

/-- One formula defines the set of the missed sets in all models of ZF. -/
@[defnu] protected theorem UT.missP {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) :
    UT fun A c => missP (f A c) (g A c) (h A c) := by unfold SetModel.missP; prove_up

/-! ### Finite sets of conditions -/

/-- Below each condition some `r` is below elements of all dense sets that belong to a given finite set, and these elements can be found in a finite set. -/
theorem exists_le_dns {P R X a p : V} (hP : IsPoset P R) (ha : a ∈ fins X) (hp : p ∈ P) :
    ∃ r, Le P R r p ∧ ∃ c, c ∈ fins P ∧ ∀ D, D ∈ a → Dns P R D → ∃ d, d ∈ D ∧ d ∈ c ∧ Le P R r d := by
  refine fins_induction (P := fun a => ∃ r, Le P R r p ∧ ∃ c, c ∈ fins P ∧ ∀ D, D ∈ a → Dns P R D → ∃ d, d ∈ D ∧ d ∈ c ∧ Le P R r d)
    ⟨p, hP.refl hp, ∅, empty_mem_fins P, fun D hD => (notMem_empty D hD).elim⟩ (fun a D _ _ ⟨r, hr, c, hc, ih⟩ => ?_) ha
  by_cases hD : Dns P R D
  · obtain ⟨q, hq, hqr⟩ := hD.2 r hr.1
    refine ⟨q, hP.trans hqr hr, c ∪ upair q q, insert_mem_fins hc hqr.1, fun E hE hEd => ?_⟩
    rcases mem_union.1 hE with hE | hE
    · obtain ⟨d, h1, h2, h3⟩ := ih E hE hEd
      exact ⟨d, h1, mem_union.2 (.inl h2), hP.trans hqr h3⟩
    · rw [mem_upair, or_self] at hE
      exact ⟨q, hE ▸ hq, by simp, hP.refl hqr.1⟩
  · refine ⟨r, hr, c, hc, fun E hE hEd => ?_⟩
    rcases mem_union.1 hE with hE | hE
    · exact ih E hE hEd
    · rw [mem_upair, or_self] at hE
      exact (hD (hE ▸ hEd)).elim

/-- The values of a function on the finite subsets of a finite set are contained in a finite set. -/
theorem exists_fins_bound {X F a : V} (hF : IsFunc F (fins X) (fins X)) (ha : a ∈ fins X) :
    ∃ b, b ∈ fins X ∧ ∀ t, t ∈ fins a → app F t ⊆ b := by
  obtain ⟨b, hb, h⟩ : ∃ b, b ∈ fins X ∧ ∀ t, t ∈ power a → t ∈ fins X → app F t ⊆ b := by
    refine fins_induction (P := fun c => ∃ b, b ∈ fins X ∧ ∀ t, t ∈ c → t ∈ fins X → app F t ⊆ b)
      ⟨∅, empty_mem_fins X, fun t ht => (notMem_empty t ht).elim⟩ (fun c t _ _ ⟨b, hb, ih⟩ => ?_) (power_mem_fins ha)
    by_cases ht : t ∈ fins X
    · refine ⟨b ∪ app F t, union_mem_fins hb (hF.app_mem ht), fun w hw hwX z hz => ?_⟩
      rcases mem_union.1 hw with hw | hw
      · exact mem_union.2 (.inl (ih w hw hwX z hz))
      · rw [mem_upair, or_self] at hw
        exact mem_union.2 (.inr (hw ▸ hz))
    · refine ⟨b, hb, fun w hw hwX => ?_⟩
      rcases mem_union.1 hw with hw | hw
      · exact ih w hw hwX
      · rw [mem_upair, or_self] at hw
        exact (ht (hw ▸ hwX)).elim
  exact ⟨b, hb, fun t ht => h t (mem_power.2 (fins_subset ht)) (fins_mono (fins_subset ha) t ht)⟩

theorem omega_subset_of_isLim {ρ : V} (hρ : IsLim ρ) : omega ⊆ ρ := fun n hn => by
  refine omega_induction (P := fun n => n ∈ ρ) (by prove_def) ?_ (fun n _ ih => hρ.2.2 n ih) hn
  obtain ⟨β, hβ⟩ := hρ.2.1
  exact isOrd_empty.mem_of_subset_of_mem hρ.1 (fun z hz => (notMem_empty z hz).elim) hβ

/-- A coherent name for a real on a poset in `V_ρ` belongs to `V_{ρ+1}`. -/
theorem NameSpace.Coh.mem_Vs {P R τ : V} (hτ : Coh P R τ) (hρ : IsLim ρ) (hP : P ∈ Vs ρ) : τ ∈ Vs (succ ρ) := by
  have hω : ∀ k, k ∈ (omega : V) → k ∈ Vs ρ := fun k hk => ord_mem_Vs hρ (omega_subset_of_isLim hρ k hk)
  rw [Vs_succ hρ.1, mem_power]
  intro z hz
  obtain ⟨q, w, hq, hw, rfl⟩ := mem_prod.1 (hτ.1 z hz)
  obtain ⟨k, m, hk, hm, rfl⟩ := mem_prod.1 hw
  exact opair_mem_Vs hρ (isTrans_Vs hρ.1 _ hP q hq) (opair_mem_Vs hρ (hω k hk) (hω m hm))

/-! ### The tree of the reals of small extensions outside the projection -/

/-- A node: the ordinal `ρ`, the poset `(P, R)`, the name `τ`, a finite set `a` and a condition `s`. -/
noncomputable def nd (ρ P R τ a s : V) : V := opair (opair ρ (opair P (opair R τ))) (opair a s)

@[defn] protected theorem DT.nd {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => nd (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.nd; prove_def

theorem nd_inj {ρ P R τ a s ρ' P' R' τ' a' s' : V} (h : nd ρ P R τ a s = nd ρ' P' R' τ' a' s') :
    ρ = ρ' ∧ P = P' ∧ R = R' ∧ τ = τ' ∧ a = a' ∧ s = s' := by
  simp only [nd, opair_inj] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The finite set `a ⊆ V_{ρ+1}` contains the poset, the name of a real and the condition `s`, which forces that the real is not in `p[T]`. -/
def MNode (T α I ρ P R τ a s : V) : Prop := ρ ∈ I ∧ IsPoset P R ∧ (P ∈ a ∧ P ∈ Vs ρ) ∧ (R ∈ a ∧ R ∈ Vs ρ) ∧ τ ∈ a ∧ Coh P R τ ∧ a ∈ fins (Vs (succ ρ)) ∧
  s ∈ a ∧ AvP P R τ T α s

@[defn] protected theorem DP.mNode {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆)
    (h₇ : DT f₇) (h₈ : DT f₈) (h₉ : DT f₉) : DP fun c => MNode (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) (f₉ c) := by
  unfold SetModel.MNode; prove_def

/-- One step: the finite set grows and becomes closed under one more application of `F`, and the condition gets below elements of the dense sets that belong to the finite set. -/
def MStep (F P R a s a' s' : V) : Prop := a ⊆ a' ∧ Le P R s' s ∧ (∀ t, t ∈ fins a → app F t ⊆ a') ∧
  ∀ D, D ∈ a → Dns P R D → ∃ d, d ∈ D ∧ d ∈ a' ∧ Le P R s' d

@[defn] protected theorem DP.mStep {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆)
    (h₇ : DT f₇) : DP fun c => MStep (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.MStep; prove_def

/-- The condition on a node of the tree, with the digit `m` at `k`. -/
def MLoc (T α I k m z : V) : Prop := ∃ ρ P R τ a s, z = nd ρ P R τ a s ∧ MNode T α I ρ P R τ a s ∧ Dec P R τ k m s

@[defn] protected theorem DP.mLoc {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => MLoc (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.MLoc; prove_def

/-- The condition on two successive nodes, for a function `Φ` that gives an operation on finite sets for each `ρ`. -/
def MStp (Φ z z' : V) : Prop := ∃ ρ P R τ a s a' s', z = nd ρ P R τ a s ∧ z' = nd ρ P R τ a' s' ∧ MStep (app Φ ρ) P R a s a' s'

@[defn] protected theorem DP.mStp {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DP fun c => MStp (f₁ c) (f₂ c) (f₃ c) := by
  unfold SetModel.MStp; prove_def

/-- The step from one node to the next one in a generic extension: conditions of the filter can be chosen as required. -/
theorem exists_mStep {ℙ : ForcingNotion V} (G : Generic ℙ) {I F τ a s q : V} (hρ : IsLim ρ) (hF : IsFunc F (fins (Vs (succ ρ))) (fins (Vs (succ ρ))))
    (h : MNode T α I ρ ℙ.P ℙ.R τ a s) (hs : s ∈ G) (hq : q ∈ G) :
    ∃ a' s', MNode T α I ρ ℙ.P ℙ.R τ a' s' ∧ s' ∈ G ∧ Le ℙ.P ℙ.R s' q ∧ MStep F ℙ.P ℙ.R a s a' s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hPV : ℙ.P ⊆ Vs (succ ρ) := fun z hz => Vs_mono hρ.1 hρ.1.succ (fun w hw => mem_succ.2 (.inl hw)) z (isTrans_Vs hρ.1 _ h3.2 z hz)
  obtain ⟨q₁, hq₁, h10, h11⟩ := G.dir hs hq
  obtain ⟨r, hr, hrq, c, hc, h12⟩ := G.meets_below (D := fun r => ∃ c, c ∈ fins ℙ.P ∧ ∀ D, D ∈ a → Dns ℙ.P ℙ.R D → ∃ d, d ∈ D ∧ d ∈ c ∧ Le ℙ.P ℙ.R r d) (by prove_def) hq₁
    fun p hp => exists_le_dns ℙ.isPoset h7 hp.1
  obtain ⟨b, hb, h13⟩ := exists_fins_bound hF h7
  have hrs := ℙ.isPoset.trans hrq h10
  have hsub : a ⊆ ((a ∪ b) ∪ c) ∪ upair r r := fun z hz => by simp [hz]
  refine ⟨((a ∪ b) ∪ c) ∪ upair r r, r, ⟨h1, h2, ⟨hsub _ h3.1, h3.2⟩, ⟨hsub _ h4.1, h4.2⟩, hsub _ h5, h6,
    insert_mem_fins (union_mem_fins (union_mem_fins h7 hb) (fins_mono hPV c hc)) (hPV r (G.mem_P hr)), by simp, h9.mono ℙ.isPoset hrs⟩, hr, ℙ.isPoset.trans hrq h11,
    hsub, hrs, fun t ht z hz => by simp [h13 t ht z hz], fun D hD hDd => ?_⟩
  obtain ⟨d, h14, h15, h16⟩ := h12 D hD hDd
  exact ⟨d, h14, by simp [h15], h16⟩

/-- A real of a generic extension is the interpretation of a coherent name. -/
theorem NameSpace.exists_coh_rdn [Countable V] {ℙ : ForcingNotion V} (G : Generic ℙ) {y : G.Ext} (hy : IsFunc y omega omega) :
    ∃ τ, Coh ℙ.P ℙ.R τ ∧ rdn (G.chkEmb τ) G.gen = y ∧ ∀ k m, k ∈ (omega : V) → app y (G.chkEmb k) = G.chkEmb m → ∃ q, q ∈ G ∧ opair q (opair k m) ∈ τ := by
  obtain ⟨τ, hτ, hτy⟩ := exists_coh G hy
  let i := G.chkEmb
  have hg : ∀ q, i q ∈ G.gen ↔ q ∈ G := fun q => G.chk_mem_gen
  refine ⟨τ, hτ, SetModel.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩, hτy⟩
  · obtain ⟨k, m, hk, hm, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨-, q, hq, h1⟩ := opair_mem_rdn.1 hz
    obtain ⟨k, hk', rfl⟩ := i.exists_omega hk
    obtain ⟨m, hm', rfl⟩ := i.exists_omega hm
    obtain ⟨q, w, h2, rfl, h3⟩ := i.opair_mem.1 h1
    rw [← i.map_opair, i.eq_iff] at h3
    subst h3
    obtain ⟨m', hm', h4⟩ := i.exists_omega (hy.app_mem hk)
    obtain ⟨q', hq', h5⟩ := hτy k m' hk' h4
    obtain ⟨r, -, h6, h7⟩ := G.dir ((hg q).1 hq) hq'
    rw [hτ.2 r q q' k m m' h6 h7 h2 h5, ← h4]
    exact hy.opair_app_mem hk
  · obtain ⟨k, m, hk, hm, rfl⟩ := mem_prod.1 (hy.1 z hz)
    have h1 := (hy.opair_mem_iff hk).1 hz
    obtain ⟨k, hk', rfl⟩ := i.exists_omega hk
    obtain ⟨m, hm', rfl⟩ := i.exists_omega hm
    obtain ⟨q, hq, h2⟩ := hτy k m hk' h1.symm
    exact opair_mem_rdn.2 ⟨⟨hk, hm⟩, i q, (hg q).2 hq, by rw [← i.map_opair, ← i.map_opair, i.mem_iff]; exact h2⟩

end ZF

end SetModel
