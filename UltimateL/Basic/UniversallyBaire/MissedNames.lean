module

public import UltimateL.Basic.UniversallyBaire.MissedSets
public import UltimateL.Basic.UniversallyBaire.HomogeneousTrees
public import UltimateL.Basic.SetTheory.UniformTerms

/-!
# The missed sets of a property of reals

Let `φ` be a formula with a parameter `c` that speaks about a real, and `ρ` a limit ordinal. `missN φ c ρ` is the set of the countable `x ⊆ V_{ρ+1}` that contain a poset `ℙ ∈ V_ρ`, a
name `τ` of a real and a condition that forces `φ(τ, c)`, together with a descending sequence of conditions that meets the dense sets in `x` and decides `τ` to be a real `y` with
`¬ φ(y, c)`. So the collapse of `x` has a generic filter for which the statement `φ(τ, c)` of the extension of the collapse is false in `V`.

* `HoldsAt φ y c`: the formula `φ` holds at the real `y` and the parameter `c`, in a given model. `exists_holdsAt`: each property that is uniformly definable has this form.
* `FcN φ P R τ c p`: the condition `p` forces `φ` at the real given by the coherent name `τ` (`fcN_iff`).
* `exists_tree_holdsAt_of`: if `missN φ c ρ` is stationary for no `ρ` in a set `I` of limit ordinals, then there is a tree `S` such that `φ` holds at the reals in `p[S]`, and each
  real of an extension by a poset in `V_ρ`, `ρ ∈ I`, at which `φ` holds is in `p[S]`.
* `exists_isCompl_holdsAt`: if neither `missN φ c ρ` nor `missN (∼φ) c ρ` is stationary, then the set of the reals at which `φ` holds has complementing trees for all posets in `V_ρ`.
* `exists_isCompl_holdsAt_sup`: the same for all posets in `V_l`, when `l` is a limit of limit ordinals `ρ` with this property.

The tree is the one of `MissedSets`: a node consists of a poset, a name `τ`, a finite set and a condition that forces `φ` at `τ`.

## References

* J. R. Steel, *The derived model theorem*, Section 4 (the tree production lemma).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

/-! ### Properties of a real and a parameter -/

section Formulas

variable {n : ℕ} {φ : L.BoundedFormula Empty 2}

/-- The formula `φ` holds at the real `y` and the parameter `c`. -/
def HoldsAt (φ : L.BoundedFormula Empty 2) (y c : V) : Prop := φ.Realize Empty.elim ![y, c]

theorem holdsAt_not {y c : V} : HoldsAt (∼φ) y c ↔ ¬ HoldsAt φ y c := BoundedFormula.realize_not

@[defnu] protected theorem UP.holdsAt (φ : L.BoundedFormula Empty 2) {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UP fun A d => HoldsAt φ (f A d) (g A d) := by
  refine (UP.subst (P := fun A d => φ.Realize Empty.elim d) ⟨φ, fun _ _ => Iff.rfl⟩ (t := ![f, g]) fun i => ?_).congr fun A d => iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  · fin_cases i
    · exact hf
    · exact hg
  · ext i; fin_cases i <;> rfl

@[defn] protected theorem DP.holdsAt (φ : L.BoundedFormula Empty 2) {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun d => HoldsAt φ (f d) (g d) := by
  refine ((DP.of_formula φ).subst (t := ![f, g]) fun i => ?_).congr fun d => iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  · fin_cases i
    · exact hf
    · exact hg
  · ext i; fin_cases i <;> rfl

/-- A property of two variables that one formula defines in all models of ZF is of the form `HoldsAt φ`. -/
theorem exists_holdsAt {Z : ∀ A : ZModel.{u}, A → A → Prop} (hZ : UP fun A (d : Fin 2 → A) => Z A (d 0) (d 1)) :
    ∃ φ : L.BoundedFormula Empty 2, ∀ (A : ZModel.{u}) (y c : A), HoldsAt φ y c ↔ Z A y c :=
  let ⟨φ, h⟩ := hZ; ⟨φ, fun A y c => (h A ![y, c]).symm⟩

end Formulas

namespace NameSpace

section ZF

variable [IsZF V] {n : ℕ} {φ : L.BoundedFormula Empty 2} {P R c ρ τ p : V}

theorem UP.holdsAt_rdn (φ : L.BoundedFormula Empty 2) : UP.{u} fun _ (d : Fin 3 → _) => HoldsAt φ (rdn (d 0) (d 1)) (d 2) := by prove_up

/-- A formula that says that `φ` holds at the real given by a name and a filter. -/
noncomputable def frF (φ : L.BoundedFormula Empty 2) : L.BoundedFormula Empty 3 := (UP.holdsAt_rdn.{u} φ).choose

/-- The condition `p` forces that `φ` holds at the real given by the name `τ`. -/
def FcN (φ : L.BoundedFormula Empty 2) (P R τ c p : V) : Prop := Forces P R (frF.{u} φ) p ![chk τ, genN P, chk c]

@[defn] protected theorem DP.fcN (φ : L.BoundedFormula Empty 2) {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun d => FcN φ (f₁ d) (f₂ d) (f₃ d) (f₄ d) (f₅ d) := by
  refine (DP.forces (frF.{u} φ) (v := ![fun d => chk (f₃ d), fun d => genN (f₁ d), fun d => chk (f₄ d)]) h₁ h₂ h₅ ?_).congr
    fun d => iff_of_eq (congrArg (Forces (f₁ d) (f₂ d) (frF.{u} φ) (f₅ d)) ?_)
  · intro i; fin_cases i
    · exact (by prove_def : DT fun d => chk (f₃ d))
    · exact (by prove_def : DT fun d => genN (f₁ d))
    · exact (by prove_def : DT fun d => chk (f₄ d))
  · ext i; fin_cases i <;> rfl

@[defnu] protected theorem UP.fcN (φ : L.BoundedFormula Empty 2) {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄)
    (h₅ : UT f₅) : UP fun A d => FcN φ (f₁ A d) (f₂ A d) (f₃ A d) (f₄ A d) (f₅ A d) := by
  refine (UP.forces (frF.{u} φ) (v := ![fun A d => chk (f₃ A d), fun A d => genN (f₁ A d), fun A d => chk (f₄ A d)]) h₁ h₂ h₅ ?_).congr
    fun A d => iff_of_eq (congrArg (Forces (f₁ A d) (f₂ A d) (frF.{u} φ) (f₅ A d)) ?_)
  · intro i; fin_cases i
    · exact h₃.chk
    · exact h₁.genN
    · exact h₄.chk
  · ext i; fin_cases i <;> rfl

theorem FcN.mem (h : FcN φ P R τ c p) : p ∈ P := Forces.mem h

theorem FcN.mono {q : V} (hP : IsPoset P R) (h : FcN φ P R τ c p) (hq : Le P R q p) : FcN φ P R τ c q := Forces.mono hP h hq

/-- The truth lemma for `FcN`. -/
theorem holdsAt_rdn_iff {ℙ : ForcingNotion V} (G : Generic ℙ) :
    HoldsAt φ (rdn (G.chkEmb τ) G.gen) (G.chkEmb c) ↔ ∃ p, p ∈ G ∧ FcN φ ℙ.P ℙ.R τ c p := by
  have h1 := G.realize_iff (frF.{u} φ) ![chk τ, genN ℙ.P, chk c]
  rw [show (fun j => G.val ((![chk τ, genN ℙ.P, chk c] : Fin 3 → V) j)) = ![G.chkEmb τ, G.gen, G.chkEmb c] from by funext j; fin_cases j <;> rfl] at h1
  exact ((UP.holdsAt_rdn.{u} φ).choose_spec ⟨G.Ext⟩ ![G.chkEmb τ, G.gen, G.chkEmb c]).trans h1

/-- A condition forces that `φ` holds at a real when this is true in all generic extensions by filters that contain it. -/
theorem fcN_iff [Countable V] {ℙ : ForcingNotion V} :
    FcN φ ℙ.P ℙ.R τ c p ↔ p ∈ ℙ.P ∧ ∀ G : Generic ℙ, p ∈ G → HoldsAt φ (rdn (G.chkEmb τ) G.gen) (G.chkEmb c) := by
  refine ⟨fun h => ⟨h.mem, fun G hG => (holdsAt_rdn_iff G).2 ⟨p, hG, h⟩⟩, fun ⟨hp, h⟩ => Forces.of_dense ℙ.isPoset hp fun q hq => ?_⟩
  obtain ⟨G, hG⟩ := exists_generic ℙ hq.1
  obtain ⟨r, hr, h1⟩ := (holdsAt_rdn_iff G).1 (h G (G.up hG hq))
  obtain ⟨s, -, h2, h3⟩ := G.dir hG hr
  exact ⟨s, h2, h1.mono ℙ.isPoset h3⟩

/-! ### The missed sets -/

/-- The poset `(P, R) ∈ V_ρ`, the coherent name `τ`, and the descending sequence `s` of conditions, all in `x`, witness that `x` is missed by the property `φ`: the first condition forces
that `φ` holds at the real `τ`, each dense set that belongs to `x` has an element in `x` above some condition of `s`, and `s` decides `τ` to be a real `y` at which `φ` fails. -/
structure IsMissN (φ : L.BoundedFormula Empty 2) (c ρ x P R τ s y : V) : Prop where
  poset : IsPoset P R
  P_mem : P ∈ x ∧ P ∈ Vs ρ
  R_mem : R ∈ x ∧ R ∈ Vs ρ
  τ_mem : τ ∈ x
  coh : Coh P R τ
  forces : FcN φ P R τ c (app s ∅)
  func : IsFunc s omega x
  desc : ∀ n, n ∈ (omega : V) → Le P R (app s (succ n)) (app s n)
  meets : ∀ D, D ∈ x → Dns P R D → ∃ n, n ∈ (omega : V) ∧ ∃ d, d ∈ D ∧ d ∈ x ∧ Le P R (app s n) d
  dec : ∀ n, n ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ Dec P R τ n (app y n) (app s m)
  fail : y ∈ Rl V ∧ ¬ HoldsAt φ y c

theorem isMissN_iff {x s y : V} : IsMissN φ c ρ x P R τ s y ↔ IsPoset P R ∧ (P ∈ x ∧ P ∈ Vs ρ) ∧ (R ∈ x ∧ R ∈ Vs ρ) ∧ τ ∈ x ∧ Coh P R τ ∧ FcN φ P R τ c (app s ∅) ∧
    IsFunc s omega x ∧ (∀ n, n ∈ (omega : V) → Le P R (app s (succ n)) (app s n)) ∧
    (∀ D, D ∈ x → Dns P R D → ∃ n, n ∈ (omega : V) ∧ ∃ d, d ∈ D ∧ d ∈ x ∧ Le P R (app s n) d) ∧
    (∀ n, n ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ Dec P R τ n (app y n) (app s m)) ∧ y ∈ Rl V ∧ ¬ HoldsAt φ y c :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

@[defn] protected theorem DP.isMissN (φ : L.BoundedFormula Empty 2) {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) : DP fun d => IsMissN φ (f₁ d) (f₂ d) (f₃ d) (f₄ d) (f₅ d) (f₆ d) (f₇ d) (f₈ d) :=
  DP.congr (by prove_def) fun _ => isMissN_iff

@[defnu] protected theorem UP.isMissN (φ : L.BoundedFormula Empty 2) {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃)
    (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) (h₇ : UT f₇) (h₈ : UT f₈) :
    UP fun A d => IsMissN φ (f₁ A d) (f₂ A d) (f₃ A d) (f₄ A d) (f₅ A d) (f₆ A d) (f₇ A d) (f₈ A d) :=
  UP.congr (by unfold Coh Dns Dec IsPoset; prove_up) fun _ _ => isMissN_iff

end ZF

end NameSpace

open NameSpace

section ZF

variable [IsZF V] {n : ℕ} {φ : L.BoundedFormula Empty 2} {c ρ x : V}

/-- The countable subsets of `V_{ρ+1}` that are missed by the property `φ` with the parameter `c`. -/
noncomputable def missN (φ : L.BoundedFormula Empty 2) (c ρ : V) : V :=
  sep (power (Vs (succ ρ))) fun x => x ≼ᶜ omega ∧ ∃ P R τ s y, IsMissN φ c ρ x P R τ s y

@[defn] protected theorem DT.missN (φ : L.BoundedFormula Empty 2) {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun d => missN φ (f d) (g d) := by
  unfold SetModel.missN; prove_def

theorem mem_missN : x ∈ missN φ c ρ ↔ x ⊆ Vs (succ ρ) ∧ x ≼ᶜ omega ∧ ∃ P R τ s y, IsMissN φ c ρ x P R τ s y := by
  rw [missN, mem_sep, mem_power]

/-- One formula defines the set of the missed sets in all models of ZF. -/
@[defnu] protected theorem UT.missN (φ : L.BoundedFormula Empty 2) {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UT fun A d => missN φ (f A d) (g A d) := by unfold SetModel.missN; prove_up

/-! ### The tree -/

/-- The finite set `a ⊆ V_{ρ+1}` contains the poset, the name of a real and the condition `s`, which forces that `φ` holds at the real. -/
def NNode (φ : L.BoundedFormula Empty 2) (c I ρ P R τ a s : V) : Prop := ρ ∈ I ∧ IsPoset P R ∧ (P ∈ a ∧ P ∈ Vs ρ) ∧ (R ∈ a ∧ R ∈ Vs ρ) ∧ τ ∈ a ∧ Coh P R τ ∧ a ∈ fins (Vs (succ ρ)) ∧
  s ∈ a ∧ FcN φ P R τ c s

@[defn] protected theorem DP.nNode (φ : L.BoundedFormula Empty 2) {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) : DP fun d => NNode φ (f₁ d) (f₂ d) (f₃ d) (f₄ d) (f₅ d) (f₆ d) (f₇ d) (f₈ d) := by
  unfold SetModel.NNode; prove_def

/-- The condition on a node of the tree, with the digit `m` at `k`. -/
def NLoc (φ : L.BoundedFormula Empty 2) (c I k m z : V) : Prop := ∃ ρ P R τ a s, z = nd ρ P R τ a s ∧ NNode φ c I ρ P R τ a s ∧ Dec P R τ k m s

@[defn] protected theorem DP.nLoc (φ : L.BoundedFormula Empty 2) {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun d => NLoc φ (f₁ d) (f₂ d) (f₃ d) (f₄ d) (f₅ d) := by unfold SetModel.NLoc; prove_def

/-- The step from one node to the next one in a generic extension: conditions of the filter can be chosen as required. -/
theorem exists_nStep {ℙ : ForcingNotion V} (G : Generic ℙ) {I F τ a s q : V} (hρ : IsLim ρ) (hF : IsFunc F (fins (Vs (succ ρ))) (fins (Vs (succ ρ))))
    (h : NNode φ c I ρ ℙ.P ℙ.R τ a s) (hs : s ∈ G) (hq : q ∈ G) :
    ∃ a' s', NNode φ c I ρ ℙ.P ℙ.R τ a' s' ∧ s' ∈ G ∧ Le ℙ.P ℙ.R s' q ∧ MStep F ℙ.P ℙ.R a s a' s' := by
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

end ZF

section ZFC

variable [IsZFC V] {φ : L.BoundedFormula Empty 2} {c I Φ : V}

/-- The sets of a branch have a union that is a missed set and that is closed under the operation. -/
theorem exists_missN_of_branch {x z : V} (hx : x ∈ Rl V ∧ ¬ HoldsAt φ x c) (h1 : ∀ k, k ∈ (omega : V) → NLoc φ c I k (app x k) (app z k))
    (h2 : ∀ k, k ∈ (omega : V) → MStp Φ (app z k) (app z (succ k))) : ∃ ρ, ρ ∈ I ∧ ∃ w, w ∈ missN φ c ρ ∧ ClosedUnder (app Φ ρ) w := by
  obtain ⟨ρ, P, R, τ, a₀, s₀, h0, hn, -⟩ := h1 ∅ empty_mem_omega
  have key : ∀ k, k ∈ (omega : V) → ∃ a s, app z k = nd ρ P R τ a s := fun k hk =>
    omega_induction (P := fun k => ∃ a s, app z k = nd ρ P R τ a s) (by prove_def) ⟨a₀, s₀, h0⟩ (fun k hk ⟨a, s, ih⟩ => by
      obtain ⟨ρ', P', R', τ', a', s', a'', s'', h3, h4, -⟩ := h2 k hk
      obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := nd_inj (ih.symm.trans h3)
      exact ⟨a'', s'', h4⟩) hk
  let A : V := lam omega fun k => pfst (psnd (app z k))
  let s : V := lam omega fun k => psnd (psnd (app z k))
  have hz : ∀ k, k ∈ (omega : V) → app z k = nd ρ P R τ (app A k) (app s k) := fun k hk => by
    obtain ⟨a, b, h⟩ := key k hk
    rw [show app A k = _ from app_lam hk, show app s k = _ from app_lam hk, h]; simp only [nd, pfst_opair, psnd_opair]
  have h3 : ∀ k, k ∈ (omega : V) → NNode φ c I ρ P R τ (app A k) (app s k) ∧ Dec P R τ k (app x k) (app s k) := fun k hk => by
    obtain ⟨ρ', P', R', τ', a', s', h3, h4, h5⟩ := h1 k hk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := nd_inj ((hz k hk).symm.trans h3)
    exact ⟨h4, h5⟩
  have h4 : ∀ k, k ∈ (omega : V) → MStep (app Φ ρ) P R (app A k) (app s k) (app A (succ k)) (app s (succ k)) := fun k hk => by
    obtain ⟨ρ', P', R', τ', a', s', a'', s'', h5, h6, h7⟩ := h2 k hk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := nd_inj ((hz k hk).symm.trans h5)
    obtain ⟨-, -, -, -, rfl, rfl⟩ := nd_inj ((hz _ (succ_mem_omega hk)).symm.trans h6)
    exact h7
  have hw : ∀ k, k ∈ (omega : V) → app A k ⊆ bigU omega (app A) := fun k hk d hd => (mem_bigU).2 ⟨k, hk, hd⟩
  have hw0 := hw ∅ empty_mem_omega
  obtain ⟨h5, h6, h7, h8, h9, h10, -, -, h11⟩ := (h3 ∅ empty_mem_omega).1
  refine ⟨ρ, h5, bigU omega (app A), mem_missN.2 ⟨fun d hd => ?_, ?_, P, R, τ, s, x, h6, ⟨hw0 _ h7.1, h7.2⟩, ⟨hw0 _ h8.1, h8.2⟩, hw0 _ h9, h10, h11,
    (isFn_lam _).isFunc fun k hk => ?_, fun k hk => (h4 k hk).2.1, fun D hD hDd => ?_, fun k hk => ⟨k, hk, (h3 k hk).2⟩, hx⟩, fun t ht => ?_⟩
  · obtain ⟨k, hk, hd⟩ := (mem_bigU).1 hd
    exact fins_subset (h3 k hk).1.2.2.2.2.2.2.1 d hd
  · exact (bigU_leC (by prove_def) fun k hk => fins_leC_omega (h3 k hk).1.2.2.2.2.2.2.1).trans omega_prod_leC
  · have h := hw k hk _ (h3 k hk).1.2.2.2.2.2.2.2.1
    exact (app_lam hk : app s k = _) ▸ h
  · obtain ⟨k, hk, hD⟩ := (mem_bigU).1 hD
    obtain ⟨d, hd, hd', h⟩ := (h4 k hk).2.2.2 D hD hDd
    exact ⟨succ k, succ_mem_omega hk, d, hd, hw _ (succ_mem_omega hk) d hd', h⟩
  · obtain ⟨k, hk, ht⟩ := exists_mem_fins_app (fun k hk => (h4 k hk).1) ht
    exact fun d hd => hw _ (succ_mem_omega hk) d ((h4 k hk).2.2.1 t ht d hd)

/-- In an extension by a poset in `V_ρ`, each real at which `φ` holds is in the projection of the tree of the nodes, for an enumeration `e` of a set that contains the nodes. -/
theorem mem_proj_nNodes [Countable V] {ℙ : ForcingNotion V} (G : Generic ℙ) {ρ β e : V} (hρI : ρ ∈ I) (hρ : IsLim ρ)
    (hF : IsFunc (app Φ ρ) (fins (Vs (succ ρ))) (fins (Vs (succ ρ)))) (hPρ : ℙ.P ∈ Vs ρ) (hRρ : ℙ.R ∈ Vs ρ) (he : IsFn e β)
    (hran : ∀ P R τ a s, NNode φ c I ρ P R τ a s → nd ρ P R τ a s ∈ ran e) {x : G.Ext} (hx : x ∈ Rl G.Ext) (hxφ : HoldsAt φ x (G.chkEmb c)) :
    x ∈ proj (G.chkEmb (mkTree β (fun k m ξ => NLoc φ c I k m (app e ξ)) fun ξ ξ' => MStp Φ (app e ξ) (app e ξ'))) (G.chkEmb β) := by
  have hP := ℙ.isPoset
  let i := G.chkEmb
  have hx' : IsFunc x omega omega := mem_Rl.1 hx
  obtain ⟨τ, hτ, hτx, hτ'⟩ := exists_coh_rdn G hx'
  rw [← hτx] at hxφ
  obtain ⟨p₀, hp₀, h1⟩ := (holdsAt_rdn_iff G).1 hxφ
  have hsub : Vs ρ ⊆ Vs (succ ρ) := Vs_mono hρ.1 hρ.1.succ fun w hw => mem_succ.2 (.inl hw)
  -- the first node
  have h0 : NNode φ c I ρ ℙ.P ℙ.R τ ((((∅ ∪ upair ℙ.P ℙ.P) ∪ upair ℙ.R ℙ.R) ∪ upair τ τ) ∪ upair p₀ p₀) p₀ :=
    ⟨hρI, hP, ⟨by simp, hPρ⟩, ⟨by simp, hRρ⟩, by simp, hτ, insert_mem_fins (insert_mem_fins (insert_mem_fins (insert_mem_fins (empty_mem_fins _)
      (hsub _ hPρ)) (hsub _ hRρ)) (hτ.mem_Vs hρ hPρ)) (hsub _ (isTrans_Vs hρ.1 _ hPρ _ (G.mem_P hp₀))), by simp, h1⟩
  -- the nodes for the given poset and name
  let N : V := sep (ran e) fun z => ∃ a s, z = nd ρ ℙ.P ℙ.R τ a s ∧ NNode φ c I ρ ℙ.P ℙ.R τ a s
  have hN : ∀ z, z ∈ N ↔ ∃ a s, z = nd ρ ℙ.P ℙ.R τ a s ∧ NNode φ c I ρ ℙ.P ℙ.R τ a s := fun z => by
    rw [mem_sep]
    refine and_iff_right_of_imp ?_
    rintro ⟨a, s, rfl, h⟩
    exact hran _ _ _ _ _ h
  let E₁ : V := sep (prod N N) fun z => MStp Φ (pfst z) (psnd z)
  let E₂ : V := sep (prod (prod omega omega) N) fun z => NLoc φ c I (pfst (pfst z)) (psnd (pfst z)) (psnd z)
  have hE₁ : ∀ z z', opair z z' ∈ E₁ ↔ (z ∈ N ∧ z' ∈ N) ∧ MStp Φ z z' := fun z z' => by
    rw [mem_sep, opair_mem_prod]; simp only [pfst_opair, psnd_opair]
  have hE₂ : ∀ k m z, opair (opair k m) z ∈ E₂ ↔ ((k ∈ (omega : V) ∧ m ∈ (omega : V)) ∧ z ∈ N) ∧ NLoc φ c I k m z := fun k m z => by
    rw [mem_sep, opair_mem_prod, opair_mem_prod]; simp only [pfst_opair, psnd_opair]
  let S : G.Ext := sep (i N) fun w => psnd (psnd w) ∈ G.gen
  have hpsnd : ∀ a s, psnd (psnd (i (nd ρ ℙ.P ℙ.R τ a s))) = i s := fun a s => by simp only [nd, i.map_opair, psnd_opair]
  have hS : ∀ w, w ∈ S ↔ ∃ a s, w = i (nd ρ ℙ.P ℙ.R τ a s) ∧ NNode φ c I ρ ℙ.P ℙ.R τ a s ∧ s ∈ G := fun w => by
    rw [mem_sep]
    constructor
    · rintro ⟨hw, hw'⟩
      obtain ⟨z, hz, rfl⟩ := i.mem_map.1 hw
      obtain ⟨a, s, rfl, h⟩ := (hN z).1 hz
      rw [hpsnd] at hw'
      exact ⟨a, s, rfl, h, G.chk_mem_gen.1 hw'⟩
    · rintro ⟨a, s, rfl, h, hs⟩
      exact ⟨i.mem_iff.2 ((hN _).2 ⟨a, s, rfl, h⟩), by rw [hpsnd]; exact G.chk_mem_gen.2 hs⟩
  obtain ⟨f, hf, -, hf'⟩ := exists_dc (S := S) (R := fun k w w' => opair w w' ∈ i E₁ ∧ opair (opair k (app x k)) w' ∈ i E₂) (by prove_def)
    ((hS _).2 ⟨_, _, rfl, h0, hp₀⟩) fun k hk w hw => by
      obtain ⟨a, s, rfl, h2, hs⟩ := (hS w).1 hw
      obtain ⟨k, hk, rfl⟩ := i.exists_omega hk
      have hkω := i.mem_omega_iff.1 hk
      obtain ⟨m, hm, hkm⟩ := i.exists_omega (hx'.app_mem hk)
      obtain ⟨q, hq, h3⟩ := hτ' k m hkω hkm
      obtain ⟨a', s', h4, hs', h5, h6⟩ := exists_nStep G hρ hF h2 hs hq
      refine ⟨i (nd ρ ℙ.P ℙ.R τ a' s'), (hS _).2 ⟨a', s', rfl, h4, hs'⟩, ?_, ?_⟩
      · rw [← i.map_opair, i.mem_iff]
        exact (hE₁ _ _).2 ⟨⟨(hN _).2 ⟨a, s, rfl, h2⟩, (hN _).2 ⟨a', s', rfl, h4⟩⟩, ρ, ℙ.P, ℙ.R, τ, a, s, a', s', rfl, rfl, h6⟩
      · rw [hkm, ← i.map_opair, ← i.map_opair, i.mem_iff]
        exact (hE₂ _ _ _).2 ⟨⟨⟨hkω, hm⟩, (hN _).2 ⟨a', s', rfl, h4⟩⟩, ρ, ℙ.P, ℙ.R, τ, a', s', rfl, h4, q, h5, h3⟩
  -- the branch
  obtain ⟨j, -, hj⟩ := exists_fn (R := fun z ξ => ξ ∈ β ∧ app e ξ = z) (ran e) fun z hz => by
    obtain ⟨ξ, hξ⟩ := mem_ran.1 hz
    have hξβ : ξ ∈ β := he.dom_eq ▸ mem_dom.2 ⟨z, hξ⟩
    exact ⟨ξ, hξβ, ((he.opair_mem_iff hξβ).1 hξ).symm⟩
  let y : G.Ext := lam omega fun k => app (i j) (app f (succ k))
  have key : ∀ k, k ∈ (omega : V) → ∃ z ξ, ξ ∈ β ∧ app f (succ (i k)) = i z ∧ app y (i k) = i ξ ∧ app e ξ = z := fun k hk => by
    have hk' := i.mem_omega_iff.2 hk
    obtain ⟨a, s, h2, h3, -⟩ := (hS _).1 (hf.app_mem (succ_mem_omega hk'))
    obtain ⟨h4, h5⟩ := hj _ (hran _ _ _ _ _ h3)
    refine ⟨_, _, h4, h2, ?_, h5⟩
    rw [show app y (i k) = _ from app_lam hk', h2, i.map_app]
  refine i.mem_proj_mkTree (y := y) (by prove_def) (by prove_def) hx' ((isFn_lam _).isFunc fun k hk => ?_)
    (fun k m ξ hk hkm hξ => ?_) fun k ξ ξ' hk hξ hξ' => ?_
  · obtain ⟨k, hk, rfl⟩ := i.exists_omega hk
    obtain ⟨z, ξ, h2, -, h3, -⟩ := key k (by assumption)
    exact h3 ▸ i.mem_iff.2 h2
  · obtain ⟨z, ξ₁, -, h2, h3, rfl⟩ := key k hk
    obtain rfl := i.eq_iff.1 (hξ.symm.trans h3)
    obtain ⟨-, h4⟩ := hf' (i k) (i.mem_omega_iff.2 hk)
    rw [h2, hkm, ← i.map_opair, ← i.map_opair, i.mem_iff] at h4
    exact ((hE₂ _ _ _).1 h4).2
  · obtain ⟨z, ξ₁, -, h2, h3, rfl⟩ := key k hk
    obtain rfl := i.eq_iff.1 (hξ.symm.trans h3)
    obtain ⟨z', ξ₂, -, h4, h5, rfl⟩ := key (succ k) (succ_mem_omega hk)
    obtain rfl := i.eq_iff.1 (hξ'.symm.trans h5)
    obtain ⟨h6, -⟩ := hf' (i (succ k)) (i.mem_omega_iff.2 (succ_mem_omega hk))
    rw [h4, i.map_succ, h2, ← i.map_opair, i.mem_iff] at h6
    exact ((hE₁ _ _).1 h6).2

/-- One tree for a set `I` of limit ordinals: if the missed sets are stationary for no `ρ ∈ I`, then there is a tree such that `φ` holds at the reals in its
projection, and that contains each real at which `φ` holds of each extension by a poset in `V_ρ` with `ρ ∈ I`. -/
theorem exists_tree_holdsAt_of [Countable V] (hI : ∀ ρ, ρ ∈ I → IsLim ρ)
    (h : ∀ ρ, ρ ∈ I → ¬ (IsStat (missN φ c ρ) ∧ sUnion (missN φ c ρ) = Vs (succ ρ))) :
    ∃ S β, IsOrd β ∧ IsTreeOn S β ∧ (∀ x, x ∈ proj S β → HoldsAt φ x c) ∧
      ∀ ρ, ρ ∈ I → ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs ρ → ℙ.R ∈ Vs ρ → ∀ (G : Generic ℙ) (x : G.Ext), x ∈ Rl G.Ext →
        HoldsAt φ x (G.chkEmb c) → x ∈ proj (G.chkEmb S) (G.chkEmb β) := by
  obtain ⟨Φ, -, hΦ⟩ := exists_fn (R := fun ρ F => IsFunc F (fins (Vs (succ ρ))) (fins (Vs (succ ρ))) ∧ ∀ x, x ⊆ Vs (succ ρ) → x ≼ᶜ omega →
    (∃ P R τ s y, IsMissN φ c ρ x P R τ s y) → ¬ ClosedUnder F x) I fun ρ hρ => exists_avoid_countable _ (by prove_def) (h ρ hρ)
  let B : V := bigU I fun ρ => Vs (succ ρ)
  have hB : ∀ ρ, ρ ∈ I → Vs (succ ρ) ⊆ B := fun ρ hρ z hz => (mem_bigU).2 ⟨ρ, hρ, hz⟩
  obtain ⟨β, e, hβ, he, hran, -⟩ := exists_ordinal_enum (prod (prod I (prod B (prod B B))) (prod (fins B) B))
  have hran' : ∀ ρ P R τ a s, NNode φ c I ρ P R τ a s → nd ρ P R τ a s ∈ ran e := fun ρ P R τ a s ⟨h1, _, h3, h4, h5, _, h7, h8, _⟩ => by
    have h9 : a ⊆ B := fun z hz => hB ρ h1 z (fins_subset h7 z hz)
    rw [hran, nd]; simp only [opair_mem_prod]
    exact ⟨⟨h1, h9 _ h3.1, h9 _ h4.1, h9 _ h5⟩, fins_mono (hB ρ h1) a h7, h9 _ h8⟩
  refine ⟨mkTree β (fun k m ξ => NLoc φ c I k m (app e ξ)) fun ξ ξ' => MStp Φ (app e ξ) (app e ξ'), β, hβ, isTreeOn_mkTree (by prove_def) (by prove_def),
    fun x hx => by_contra fun hxφ => ?_, fun ρ hρ ℙ hP hR G x hx hxφ => mem_proj_nNodes G hρ (hI ρ hρ) (hΦ ρ hρ).1 hP hR he (hran' ρ) hx hxφ⟩
  obtain ⟨y, -, h1, h2⟩ := exists_of_mem_proj_mkTree (by prove_def) (by prove_def) hx
  have hz : ∀ k, k ∈ (omega : V) → app (lam omega fun k => app e (app y k)) k = app e (app y k) := fun k hk => app_lam hk
  obtain ⟨ρ, hρ, w, hw, hw'⟩ := exists_missN_of_branch (z := lam omega fun k => app e (app y k)) ⟨mem_Rl.2 (mem_proj.1 hx).1, hxφ⟩ (fun k hk => (hz k hk).symm ▸ h1 k hk) fun k hk => by
    rw [hz k hk, hz _ (succ_mem_omega hk)]; exact h2 k hk
  obtain ⟨h3, h4, h5⟩ := mem_missN.1 hw
  exact (hΦ ρ hρ).2 w h3 h4 h5 hw'

/-- **Complementing trees from the missed sets**, for a set `I` of limit ordinals: if for no `ρ ∈ I` the sets missed by `φ` or the sets missed by the negation of `φ` are stationary,
then the set of the reals at which `φ` holds has complementing trees for all posets in the levels `V_ρ` with `ρ ∈ I`. -/
theorem exists_isCompl_holdsAt_of [Countable V] (hI : ∀ ρ, ρ ∈ I → IsLim ρ)
    (h₁ : ∀ ρ, ρ ∈ I → ¬ (IsStat (missN φ c ρ) ∧ sUnion (missN φ c ρ) = Vs (succ ρ)))
    (h₀ : ∀ ρ, ρ ∈ I → ¬ (IsStat (missN (∼φ) c ρ) ∧ sUnion (missN (∼φ) c ρ) = Vs (succ ρ))) :
    ∃ S₁ S₀ α, ∀ ρ, ρ ∈ I → ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs ρ → ℙ.R ∈ Vs ρ → IsCompl ℙ (sep (Rl V) fun y => HoldsAt φ y c) S₁ S₀ α := by
  obtain ⟨S₁, β₁, hβ₁, hS₁, h1, h2⟩ := exists_tree_holdsAt_of hI h₁
  obtain ⟨S₀, β₀, hβ₀, hS₀, h3, h4⟩ := exists_tree_holdsAt_of hI h₀
  have h5 : β₁ ⊆ β₁ ∪ β₀ := fun z hz => mem_union.2 (.inl hz)
  have h6 : β₀ ⊆ β₁ ∪ β₀ := fun z hz => mem_union.2 (.inr hz)
  refine ⟨S₁, S₀, β₁ ∪ β₀, fun ρ hρ ℙ hP hR => IsCompl.of_forall (fun y hy => ((mem_sep).1 hy).1) (hβ₁.union hβ₀) (hS₁.mono h5) (hS₀.mono h6) (fun y hy => ?_) (fun y hy hy' => ?_)
    fun G y hy => ?_⟩
  · exact (mem_sep).2 ⟨mem_Rl.2 (mem_proj.1 hy).1, h1 y (hS₁.proj_eq h5 ▸ hy)⟩
  · exact holdsAt_not.1 (h3 y (hS₀.proj_eq h6 ▸ hy)) ((mem_sep).1 hy').2
  · by_cases h7 : HoldsAt φ y (G.chkEmb c)
    · refine .inl ?_
      rw [(G.chkEmb.isTreeOn hS₁).proj_eq (G.chkEmb.subset_iff.2 h5)]
      exact h2 ρ hρ ℙ hP hR G y (mem_Rl.2 hy) h7
    · refine .inr ?_
      rw [(G.chkEmb.isTreeOn hS₀).proj_eq (G.chkEmb.subset_iff.2 h6)]
      exact h4 ρ hρ ℙ hP hR G y (mem_Rl.2 hy) (holdsAt_not.2 h7)

/-- **Complementing trees from the missed sets**: if neither the sets missed by `φ` nor the sets missed by the negation of `φ` are stationary, then the set of the reals at which `φ`
holds has complementing trees for all posets in `V_ρ`. -/
theorem exists_isCompl_holdsAt [Countable V] {ρ : V} (hρ : IsLim ρ) (h₁ : ¬ (IsStat (missN φ c ρ) ∧ sUnion (missN φ c ρ) = Vs (succ ρ)))
    (h₀ : ¬ (IsStat (missN (∼φ) c ρ) ∧ sUnion (missN (∼φ) c ρ) = Vs (succ ρ))) :
    ∃ S₁ S₀ α, ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs ρ → ℙ.R ∈ Vs ρ → IsCompl ℙ (sep (Rl V) fun y => HoldsAt φ y c) S₁ S₀ α := by
  have hI : ∀ σ, σ ∈ upair ρ ρ → σ = ρ := fun σ hσ => by rwa [mem_upair, or_self] at hσ
  obtain ⟨S₁, S₀, α, h⟩ := exists_isCompl_holdsAt_of (I := upair ρ ρ) (fun σ hσ => hI σ hσ ▸ hρ) (fun σ hσ => hI σ hσ ▸ h₁) fun σ hσ => hI σ hσ ▸ h₀
  exact ⟨S₁, S₀, α, h ρ (by simp)⟩

/-- **Complementing trees from the missed sets** for a limit `l` of limit ordinals: if for no limit ordinal `ρ ∈ l` the sets missed by `φ` or by its negation are stationary, then
two trees work for all posets in `V_l`. -/
theorem exists_isCompl_holdsAt_sup [Countable V] {l : V} (hl : IsLim l) (hl' : ∀ ξ, ξ ∈ l → ∃ ρ, ρ ∈ l ∧ IsLim ρ ∧ ξ ∈ ρ)
    (h₁ : ∀ ρ, ρ ∈ l → IsLim ρ → ¬ (IsStat (missN φ c ρ) ∧ sUnion (missN φ c ρ) = Vs (succ ρ)))
    (h₀ : ∀ ρ, ρ ∈ l → IsLim ρ → ¬ (IsStat (missN (∼φ) c ρ) ∧ sUnion (missN (∼φ) c ρ) = Vs (succ ρ))) :
    ∃ S₁ S₀ α, ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs l → ℙ.R ∈ Vs l → IsCompl ℙ (sep (Rl V) fun y => HoldsAt φ y c) S₁ S₀ α := by
  have hI : ∀ ρ, ρ ∈ sep l IsLim ↔ ρ ∈ l ∧ IsLim ρ := fun ρ => by rw [mem_sep]
  obtain ⟨S₁, S₀, α, h⟩ := exists_isCompl_holdsAt_of (I := sep l IsLim) (fun σ hσ => ((hI σ).1 hσ).2) (fun σ hσ => h₁ σ ((hI σ).1 hσ).1 ((hI σ).1 hσ).2)
    fun σ hσ => h₀ σ ((hI σ).1 hσ).1 ((hI σ).1 hσ).2
  refine ⟨S₁, S₀, α, fun ℙ hP hR => ?_⟩
  -- a limit ordinal below `l` above the ranks of the poset and of the order
  obtain ⟨ρ₁, h5, h6, h7⟩ := hl' _ ((SetModel.mem_Vs hl.1).1 hP)
  obtain ⟨ρ₂, h8, h9, h10⟩ := hl' _ ((SetModel.mem_Vs hl.1).1 hR)
  have hP' := (SetModel.mem_Vs h6.1).2 h7
  have hR' := (SetModel.mem_Vs h9.1).2 h10
  rcases h6.1.trichotomy h9.1 with h11 | rfl | h11
  · exact h ρ₂ ((hI _).2 ⟨h8, h9⟩) ℙ (Vs_mono h6.1 h9.1 (h9.1.1 _ h11) _ hP') hR'
  · exact h ρ₁ ((hI _).2 ⟨h5, h6⟩) ℙ hP' hR'
  · exact h ρ₁ ((hI _).2 ⟨h5, h6⟩) ℙ hP' (Vs_mono h9.1 h6.1 (h6.1.1 _ h11) _ hR')

end ZFC

end SetModel
