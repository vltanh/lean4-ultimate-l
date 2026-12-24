module

public import UltimateL.Basic.UniversallyBaire.Pi2
public import UltimateL.Basic.Forcing.Iteration
public import UltimateL.Basic.Forcing.Closed
public import UltimateL.Basic.SetTheory.SmallSets

/-!
# The property of Baire and closed forcing

Let `τ` be a base of a topology on `X`, closed under finite intersections, and `B = {x ∈ X : f(x) ∈ y}`. `BaseBP` says that a
union of members of `τ` differs from `B` by a union of countably many nowhere dense sets. If this holds in an extension by an
`ω₁`-directed-closed forcing notion, then it holds in the ground model (`Generic.exists_baseBP`).

The witnesses in the extension are given by names. Countably many maximal disjoint families `F_k` of members of `τ`, with conditions
attached to their members, decide more and more about the names. A point `x` in the union of each `F_k` selects a descending sequence
of conditions, whose lower bound decides whether `x` is in `B`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The members of `S ⊆ τ` and the sets `N k`, nowhere dense for the base `τ`, witness the property of Baire of the set of the
`x ∈ X` with `f(x) ∈ y`. The variable `w` stands for `ω`. -/
def BaseBP (w X τ f y S N : V) : Prop := (∀ U, U ∈ S → U ∈ τ) ∧
  (∀ k, k ∈ w → ∀ O, O ∈ τ → (∃ x, x ∈ O ∧ x ∈ O) →
    ∃ W, W ∈ τ ∧ (∃ x, x ∈ W ∧ x ∈ W) ∧ (∀ x, x ∈ W → x ∈ O) ∧ ∀ x, x ∈ W → ¬ x ∈ app N k) ∧
  ∀ x, x ∈ X → (∀ k, k ∈ w → ¬ x ∈ app N k) → ((∃ r, r ∈ y ∧ opair x r ∈ f) ↔ ∃ U, U ∈ S ∧ x ∈ U)

theorem d0_baseBP : D0.{u} fun _ (c : Fin 7 → _) => BaseBP (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) := by
  unfold BaseBP
  prove_d0

/-- `τ` is a base of a topology on `X` that contains `X` and is closed under intersections. -/
def IsBase (X τ : V) : Prop := (∀ U, U ∈ τ → ∀ x, x ∈ U → x ∈ X) ∧ X ∈ τ ∧
  ∀ U, U ∈ τ → ∀ W, W ∈ τ → ∃ Z, Z ∈ τ ∧ (∀ x, x ∈ Z → x ∈ U ∧ x ∈ W) ∧ ∀ x, x ∈ U → x ∈ W → x ∈ Z

theorem IsBase.inter {X τ : V} (h : IsBase X τ) {U W : V} (hU : U ∈ τ) (hW : W ∈ τ) : U ∩ W ∈ τ := by
  obtain ⟨Z, hZ, h1, h2⟩ := h.2.2 U hU W hW
  rwa [show U ∩ W = Z from SetModel.ext fun x => mem_inter.trans ⟨fun h => h2 x h.1 h.2, h1 x⟩]

theorem IsTop.isBase {X τ : V} (h : IsTop X τ) : IsBase X τ := by
  obtain ⟨h1, h2, h3, -⟩ := UBForm.isTop_iff.1 h ∅
  exact ⟨h1, h2, h3⟩

theorem d0_isBase : D0.{u} fun _ (c : Fin 2 → _) => IsBase (c 0) (c 1) := by
  unfold IsBase
  prove_d0

namespace BaseBP

section Families

variable {τ P R h₀ : V}

variable (τ P R h₀) in
/-- The pairs of a nonempty member of `τ` and a condition below `h₀`. -/
noncomputable def prs : V := sep (prod τ P) fun z => (∃ x, x ∈ pfst z) ∧ Le P R (psnd z) h₀

theorem mem_prs {U h : V} : opair U h ∈ prs τ P R h₀ ↔ U ∈ τ ∧ (∃ x, x ∈ U) ∧ Le P R h h₀ := by
  rw [prs, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩

theorem exists_of_mem_prs {z : V} (hz : z ∈ prs τ P R h₀) : ∃ U h, z = opair U h := by
  obtain ⟨U, h, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
  exact ⟨U, h, rfl⟩

variable (τ P R h₀) in
/-- A family of pairs whose sets are disjoint, with a union that meets every nonempty member of `τ`. -/
def Fam (F : V) : Prop := F ⊆ prs τ P R h₀ ∧
  (∀ z, z ∈ F → ∀ z', z' ∈ F → ∀ x, x ∈ pfst z → x ∈ pfst z' → z = z') ∧
  ∀ W, W ∈ τ → (∃ x, x ∈ W) → ∃ z, z ∈ F ∧ ∃ x, x ∈ W ∧ x ∈ pfst z

/-- The pair `z'` is a smaller set with a stronger condition. -/
def Ref (P R z' z : V) : Prop := pfst z' ⊆ pfst z ∧ Le P R (psnd z') (psnd z)

@[defn] protected theorem DP.fam {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hl : DT l) :
    DP fun c => Fam (f c) (g c) (h c) (k c) (l c) := by unfold SetModel.BaseBP.Fam SetModel.BaseBP.prs; prove_def

@[defn] protected theorem DP.ref {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => Ref (f c) (g c) (h c) (k c) := by unfold SetModel.BaseBP.Ref; prove_def

end Families

theorem of_empty {X τ f y w : V} (hτ : IsBase X τ) (hX : ¬ ∃ x, x ∈ X) : BaseBP w X τ f y ∅ ∅ :=
  ⟨fun U hU => (notMem_empty U hU).elim, fun _ _ O hO ⟨x, hx, _⟩ => (hX ⟨x, hτ.1 O hO x hx⟩).elim,
    fun x hx => (hX ⟨x, hx⟩).elim⟩

end BaseBP

/-! ### The topology of a base -/

/-- The topology with the base `τ`. -/
noncomputable def topOf (X τ : V) : V := sep (power X) fun O => ∀ x, x ∈ O → ∃ U, U ∈ τ ∧ x ∈ U ∧ U ⊆ O

theorem mem_topOf {X τ O : V} : O ∈ topOf X τ ↔ O ⊆ X ∧ ∀ x, x ∈ O → ∃ U, U ∈ τ ∧ x ∈ U ∧ U ⊆ O := by
  rw [topOf, mem_sep, mem_power]

theorem IsBase.mem_topOf {X τ U : V} (h : IsBase X τ) (hU : U ∈ τ) : U ∈ topOf X τ :=
  SetModel.mem_topOf.2 ⟨h.1 U hU, fun _ hx => ⟨U, hU, hx, Subset.refl _⟩⟩

theorem IsBase.isTop {X τ : V} (h : IsBase X τ) : IsTop X (topOf X τ) := by
  refine ⟨fun U hU => (SetModel.mem_topOf.1 hU).1, h.mem_topOf h.2.1, fun U W hU hW => ?_, fun S hS => ?_⟩
  · obtain ⟨hU, hU'⟩ := SetModel.mem_topOf.1 hU
    obtain ⟨hW, hW'⟩ := SetModel.mem_topOf.1 hW
    refine SetModel.mem_topOf.2 ⟨fun x hx => hU x (mem_inter.1 hx).1, fun x hx => ?_⟩
    obtain ⟨hx, hx'⟩ := mem_inter.1 hx
    obtain ⟨A, hA, hxA, hAU⟩ := hU' x hx
    obtain ⟨B, hB, hxB, hBW⟩ := hW' x hx'
    exact ⟨A ∩ B, h.inter hA hB, mem_inter.2 ⟨hxA, hxB⟩, fun z hz =>
      mem_inter.2 ⟨hAU z (mem_inter.1 hz).1, hBW z (mem_inter.1 hz).2⟩⟩
  · refine SetModel.mem_topOf.2 ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨U, hU, hx⟩ := mem_sUnion.1 hx
    · exact (SetModel.mem_topOf.1 (hS U hU)).1 x hx
    · obtain ⟨A, hA, hxA, hAU⟩ := (SetModel.mem_topOf.1 (hS U hU)).2 x hx
      exact ⟨A, hA, hxA, fun z hz => mem_sUnion.2 ⟨U, hU, hAU z hz⟩⟩

/-- For a universally Baire set `y`, the preimages under continuous functions have the property of Baire, in terms of a base. -/
theorem IsUB.exists_baseBP {X τ f y Y : V} (hy : IsUB y) (hτ : IsBase X τ) (hf : UBForm.ContD omega Y X τ f) :
    ∃ S N, BaseBP omega X τ f y S N := by
  have hf' : UBForm.ContD omega Y X (topOf X τ) f := ⟨hf.1, hf.2.1, fun x hx n hn =>
    let ⟨U, hU, h⟩ := hf.2.2 x hx n hn; ⟨U, hτ.mem_topOf hU, h⟩⟩
  have hc := UBForm.isContR_of_contD hτ.isTop hf'
  obtain ⟨U, N, hU, h1, h2⟩ := (UBForm.exists_bpD hc).2 (hy.2 X _ f hτ.isTop hc)
  have hS : ∀ W, W ∈ sep τ (fun W => W ⊆ U) ↔ W ∈ τ ∧ W ⊆ U := fun W => mem_sep
  refine ⟨sep τ fun W => W ⊆ U, N, fun W hW => ((hS W).1 hW).1, fun k hk O hO hO' => ?_, fun x hx hxN => ?_⟩
  · obtain ⟨W, hW, ⟨x, hx, -⟩, h3, h4⟩ := h1 k hk O (hτ.mem_topOf hO) hO'
    obtain ⟨A, hA, hxA, hAW⟩ := (mem_topOf.1 hW).2 x hx
    exact ⟨A, hA, ⟨x, hxA, hxA⟩, fun z hz => h3 z (hAW z hz), fun z hz => h4 z (hAW z hz)⟩
  · rw [h2 x hx hxN]
    exact ⟨fun h => let ⟨A, hA, hxA, hAU⟩ := (mem_topOf.1 hU).2 x h; ⟨A, (hS A).2 ⟨hA, hAU⟩, hxA⟩,
      fun ⟨A, hA, hxA⟩ => ((hS A).1 hA).2 x hxA⟩

theorem hasBP_of_baseBP {X τ f y S N : V} (hτ : IsTop X τ) (hf : IsContR X τ f) (h : BaseBP omega X τ f y S N) :
    HasBP X τ (pre X f y) := by
  refine (UBForm.exists_bpD hf).1 ⟨sUnion S, N, hτ.2.2.2 S h.1, h.2.1, fun x hx hxN => ?_⟩
  rw [h.2.2 x hx hxN, mem_sUnion]

/-! ### The formula -/

/-- For the tuple `a = ⟨X, τ, f, y⟩`, the set of the `x ∈ X` with `f(x) ∈ y` does not have the property of Baire with respect to
the base `τ`. -/
def NoBP (a : V) : Prop := ∀ X τ f y b c w S N, a = opair X b → b = opair τ c → c = opair f y → w = omega → ¬ BaseBP w X τ f y S N

theorem noBP_iff {X τ f y : V} : NoBP (opair X (opair τ (opair f y))) ↔ ¬ ∃ S N, BaseBP omega X τ f y S N := by
  constructor
  · rintro h ⟨S, N, h1⟩
    exact h X τ f y _ _ omega S N rfl rfl rfl rfl h1
  · rintro h X' τ' f' y' b c w S N h1 h2 h3 rfl h4
    subst h2 h3
    simp only [opair_inj] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    exact h ⟨S, N, h4⟩

theorem exists_pi2_noBP : ∃ φ : L.BoundedFormula Empty 1, IsPi2 φ ∧
    ∀ (A : ZModel.{u}) (a : A), φ.Realize Empty.elim ![a] ↔ NoBP a := by
  obtain ⟨φ, hφ, h⟩ : P2.{u} fun _ (c : Fin 1 → _) => NoBP (c 0) := by
    unfold NoBP
    refine .all (.all (.all (.all (.all (.all (.all (.all (.all (.of_s1 (.of_d0 ?_))))))))))
    unfold BaseBP
    prove_d0
  exact ⟨φ, hφ, fun A a => (h A ![a]).symm⟩

end ZF

section ZFC

variable [IsZFC V]

namespace BaseBP

section Families

variable {τ P R h₀ : V}

/-- A family can be refined to one whose members have a property that is dense. -/
theorem Fam.exists_ref {X : V} (hτ : IsBase X τ) (hP : IsPoset P R) {F : V} (hF : Fam τ P R h₀ F) {Q : V → V → Prop}
    (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1))
    (h : ∀ U p, U ∈ τ → (∃ x, x ∈ U) → Le P R p h₀ → ∃ U' p', U' ∈ τ ∧ (∃ x, x ∈ U') ∧ U' ⊆ U ∧ Le P R p' p ∧ Q p' U') :
    ∃ F', Fam τ P R h₀ F' ∧ ∀ z', z' ∈ F' → Q (psnd z') (pfst z') ∧ ∃ z, z ∈ F ∧ Ref P R z' z := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  let E : V → V → Prop := fun U p => opair U p ∈ prs τ P R h₀ ∧ Q p U ∧ ∃ z, z ∈ F ∧ Ref P R (opair U p) z
  have hE : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => E (f c) (g c) := fun hf hg => by
    simp only [E]; prove_def
  have hS : ∀ U, U ∈ sep τ (fun U => ∃ p, E U p) ↔ U ∈ τ ∧ ∃ p, E U p := fun U => mem_sep
  obtain ⟨M, hMS, hMd, hMm⟩ := exists_max_disjoint (sep τ fun U => ∃ p, E U p) fun U hU => by
    obtain ⟨-, p, h1, -⟩ := (hS U).1 hU
    exact (mem_prs.1 h1).2.1
  obtain ⟨g, -, hg⟩ := exists_fn (R := E) M fun U hU => ((hS U).1 (hMS U hU)).2
  have hm : ∀ z, z ∈ repl M (fun U => opair U (app g U)) ↔ ∃ U, U ∈ M ∧ z = opair U (app g U) := fun z => mem_repl
  refine ⟨repl M fun U => opair U (app g U), ⟨fun z hz => ?_, fun z hz z' hz' x hx hx' => ?_, fun W hW hW' => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨U, hU, rfl⟩ := (hm z).1 hz
    exact (hg U hU).1
  · obtain ⟨U, hU, rfl⟩ := (hm z).1 hz
    obtain ⟨U', hU', rfl⟩ := (hm z').1 hz'
    rw [pfst_opair] at hx hx'
    rw [hMd U U' x hU hU' hx hx']
  · obtain ⟨z, hz, x, hxW, hxz⟩ := hF.2.2 W hW hW'
    obtain ⟨U, p, rfl⟩ := exists_of_mem_prs (hF.1 z hz)
    rw [pfst_opair] at hxz
    obtain ⟨hU, -, hp⟩ := mem_prs.1 (hF.1 _ hz)
    obtain ⟨U', p', hU', hU'', h1, h2, h3⟩ := h (W ∩ U) p (hτ.inter hW hU) ⟨x, mem_inter.2 ⟨hxW, hxz⟩⟩ hp
    obtain ⟨U₁, hU₁, x', hx', hx₁⟩ := hMm U' ((hS U').2 ⟨hU', p', mem_prs.2 ⟨hU', hU'', hP.trans h2 hp⟩, h3, _, hz, by
      rw [Ref, pfst_opair, pfst_opair, psnd_opair, psnd_opair]
      exact ⟨fun x hx => (mem_inter.1 (h1 x hx)).2, h2⟩⟩)
    exact ⟨_, (hm _).2 ⟨U₁, hU₁, rfl⟩, x', (mem_inter.1 (h1 x' hx')).1, by rwa [pfst_opair]⟩
  · obtain ⟨U, hU, rfl⟩ := (hm z).1 hz
    obtain ⟨-, h1, h2⟩ := hg U hU
    rw [pfst_opair, psnd_opair]
    exact ⟨h1, h2⟩

end Families

end BaseBP

open BaseBP in
/-- An `ω₁`-directed-closed forcing notion does not create the property of Baire. -/
theorem Generic.exists_baseBP [Countable V] {ℙ : ForcingNotion V} {κ : V} (hκ : IsOmega1 κ) (hc : DirClosed κ ℙ.P ℙ.R)
    (G : Generic ℙ) {X τ f y : V} (hτ : IsBase X τ) {S N : G.Ext}
    (h : BaseBP omega (G.chkEmb X) (G.chkEmb τ) (G.chkEmb f) (G.chkEmb y) S N) : ∃ S₀ N₀, BaseBP omega X τ f y S₀ N₀ := by
  by_cases hX : ∃ x, x ∈ X
  swap
  · exact ⟨∅, ∅, .of_empty hτ hX⟩
  have hP := ℙ.isPoset
  obtain ⟨σ, rfl⟩ := G.val_surjective S
  obtain ⟨ν, rfl⟩ := G.val_surjective N
  -- a condition that forces the hypothesis
  have hU : UP.{u} fun _ (c : Fin 6 → _) => BaseBP omega (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
    unfold BaseBP; prove_up
  obtain ⟨h₀, hh₀, hB⟩ := hU.exists_forced G ![chk X, chk τ, chk f, chk y, σ, ν] h
  replace hB : ∀ H : Generic ℙ, h₀ ∈ H →
    BaseBP omega (H.chkEmb X) (H.chkEmb τ) (H.chkEmb f) (H.chkEmb y) (H.val σ) (H.val ν) := hB
  -- the decisions
  have u₁ : UP.{u} fun _ (c : Fin 2 → _) => ∃ W, W ∈ c 1 ∧ ∀ x, x ∈ c 0 → x ∈ W := by prove_up
  have u₀ : UP.{u} fun _ (c : Fin 2 → _) => ∀ W, W ∈ c 1 → ∀ x, x ∈ c 0 → x ∉ W := by prove_up
  have u₂ : UP.{u} fun _ (c : Fin 3 → _) => ∀ x, x ∈ c 0 → x ∉ app (c 1) (c 2) := by prove_up
  let Q₁ : V → V → Prop := fun p U => p ∈ ℙ.P ∧ ∀ H : Generic ℙ, p ∈ H → ∃ W, W ∈ H.val σ ∧ ∀ x, x ∈ H.chkEmb U → x ∈ W
  let Q₀ : V → V → Prop := fun p U => p ∈ ℙ.P ∧ ∀ H : Generic ℙ, p ∈ H → ∀ W, W ∈ H.val σ → ∀ x, x ∈ H.chkEmb U → x ∉ W
  let Q₂ : V → V → V → Prop := fun k p U => p ∈ ℙ.P ∧ ∀ H : Generic ℙ, p ∈ H →
    ∀ x, x ∈ H.chkEmb U → x ∉ app (H.val ν) (H.chkEmb k)
  have hck : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => chk (f c) := fun hf => by prove_def
  have hQ₁ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q₁ (f c) (g c) := fun {n f g} hf hg =>
    (u₁.forced ℙ).subst (t := ![f, fun c => chk (g c), fun _ => σ]) fun i => by
      fin_cases i <;> first | exact hf | exact hck hg | exact .const _
  have hQ₀ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q₀ (f c) (g c) := fun {n f g} hf hg =>
    (u₀.forced ℙ).subst (t := ![f, fun c => chk (g c), fun _ => σ]) fun i => by
      fin_cases i <;> first | exact hf | exact hck hg | exact .const _
  have hQ₂ : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => Q₂ (f c) (g c) (h c) :=
    fun {n f g h} hf hg hh => (u₂.forced ℙ).subst (t := ![g, fun c => chk (h c), fun _ => ν, fun c => chk (f c)]) fun i => by
      fin_cases i <;> first | exact hg | exact hck hh | exact hck hf | exact .const _
  have hne : ∀ {H : Generic ℙ} {W : V}, (∃ x, x ∈ H.chkEmb W) → ∃ x, x ∈ W := fun ⟨x, hx⟩ =>
    let ⟨x₀, h1, _⟩ := EndEmb.mem_map _ |>.1 hx; ⟨x₀, h1⟩
  have d₁ : ∀ U p, U ∈ τ → (∃ x, x ∈ U) → Le ℙ.P ℙ.R p h₀ → ∃ U' p', U' ∈ τ ∧ (∃ x, x ∈ U') ∧ U' ⊆ U ∧ Le ℙ.P ℙ.R p' p ∧
      (Q₁ p' U' ∨ Q₀ p' U') := fun U p hU hU' hp => by
    obtain ⟨H, hH⟩ := exists_generic ℙ hp.1
    have hBH := hB H (H.up hH hp)
    by_cases h1 : ∃ W, W ∈ H.val σ ∧ ∃ x, x ∈ H.chkEmb U ∧ x ∈ W
    · obtain ⟨W, hW, x, hx, hxW⟩ := h1
      obtain ⟨W, hWτ, rfl⟩ := H.chkEmb.mem_map.1 (hBH.1 W hW)
      obtain ⟨p₁, hp₁, h2⟩ := u₁.exists_forced H ![chk (U ∩ W), σ] ⟨_, hW, fun x hx => by
        change x ∈ H.chkEmb (U ∩ W) at hx
        rw [H.chkEmb.map_inter] at hx; exact (mem_inter.1 hx).2⟩
      obtain ⟨p', -, h3, h4⟩ := H.dir hH hp₁
      exact ⟨U ∩ W, p', hτ.inter hU hWτ, hne ⟨x, by rw [H.chkEmb.map_inter]; exact mem_inter.2 ⟨hx, hxW⟩⟩,
        fun z hz => (mem_inter.1 hz).1, h3, .inl ⟨h3.1, fun K hK => h2 K (K.up hK h4)⟩⟩
    · push Not at h1
      obtain ⟨p₁, hp₁, h2⟩ := u₀.exists_forced H ![chk U, σ] h1
      obtain ⟨p', -, h3, h4⟩ := H.dir hH hp₁
      exact ⟨U, p', hU, hU', Subset.refl _, h3, .inr ⟨h3.1, fun K hK => h2 K (K.up hK h4)⟩⟩
  have d₂ : ∀ k, k ∈ (omega : V) → ∀ U p, U ∈ τ → (∃ x, x ∈ U) → Le ℙ.P ℙ.R p h₀ →
      ∃ U' p', U' ∈ τ ∧ (∃ x, x ∈ U') ∧ U' ⊆ U ∧ Le ℙ.P ℙ.R p' p ∧ Q₂ k p' U' := fun k hk U p hU ⟨x, hx⟩ hp => by
    obtain ⟨H, hH⟩ := exists_generic ℙ hp.1
    have hx' := H.chkEmb.mem_iff.2 hx
    obtain ⟨W, hW, ⟨z, hz, -⟩, h1, h2⟩ := (hB H (H.up hH hp)).2.1 _ (H.chkEmb.mem_omega_iff.2 hk) _ (H.chkEmb.mem_iff.2 hU)
      ⟨_, hx', hx'⟩
    obtain ⟨W, hWτ, rfl⟩ := H.chkEmb.mem_map.1 hW
    obtain ⟨p₁, hp₁, h3⟩ := u₂.exists_forced H ![chk W, ν, chk k] h2
    obtain ⟨p', -, h4, h5⟩ := H.dir hH hp₁
    exact ⟨W, p', hWτ, hne ⟨z, hz⟩, H.chkEmb.subset_iff.1 h1, h4, h4.1, fun K hK => h3 K (K.up hK h5)⟩
  -- the families
  have hFX : Fam τ ℙ.P ℙ.R h₀ (upair (opair X h₀) (opair X h₀)) := by
    refine ⟨fun z hz => ?_, fun z hz z' hz' _ _ _ => ?_, fun W hW ⟨x, hx⟩ => ⟨_, mem_upair.2 (.inl rfl), x, hx, ?_⟩⟩
    · rw [mem_upair, or_self] at hz
      exact hz ▸ mem_prs.2 ⟨hτ.2.1, hX, hP.refl (G.mem_P hh₀)⟩
    · rw [mem_upair, or_self] at hz hz'; rw [hz, hz']
    · rw [pfst_opair]; exact hτ.1 W hW x hx
  obtain ⟨F₀, hF₀, hF₀Q⟩ := hFX.exists_ref hτ hP (Q := fun p U => Q₁ p U ∨ Q₀ p U)
    ((hQ₁ (.var 0) (.var 1)).or (hQ₀ (.var 0) (.var 1))) d₁
  have hFs : ∀ F, F ∈ sep (power (prs τ ℙ.P ℙ.R h₀)) (Fam τ ℙ.P ℙ.R h₀) ↔ Fam τ ℙ.P ℙ.R h₀ F := fun F =>
    (mem_sep).trans ⟨fun h => h.2, fun h => ⟨mem_power.2 h.1, h⟩⟩
  obtain ⟨F, hF, hF0, hFR⟩ := exists_dc (S := sep (power (prs τ ℙ.P ℙ.R h₀)) (Fam τ ℙ.P ℙ.R h₀)) (s₀ := F₀)
    (R := fun k F F' => ∀ z', z' ∈ F' → Q₂ k (psnd z') (pfst z') ∧ ∃ z, z ∈ F ∧ Ref ℙ.P ℙ.R z' z) (by prove_def)
    ((hFs _).2 hF₀) fun k hk F hF => by
      obtain ⟨F', h1, h2⟩ := ((hFs F).1 hF).exists_ref hτ hP (Q := Q₂ k) (hQ₂ (.const _) (.var 0) (.var 1)) (d₂ k hk)
      exact ⟨F', (hFs _).2 h1, h2⟩
  have hFk : ∀ k, k ∈ (omega : V) → Fam τ ℙ.P ℙ.R h₀ (app F k) := fun k hk => (hFs _).1 (hF.app_mem hk)
  -- the witnesses in the ground model
  let S₀ : V := repl (sep F₀ fun z => Q₁ (psnd z) (pfst z)) pfst
  have hS₀ : ∀ U, U ∈ S₀ ↔ ∃ z, (z ∈ F₀ ∧ Q₁ (psnd z) (pfst z)) ∧ U = pfst z := fun U =>
    (mem_repl).trans (exists_congr fun z => and_congr_left fun _ => mem_sep)
  let N₀ : V := lam omega fun k => sep X fun x => ∀ z, z ∈ app F k → x ∉ pfst z
  have hN₀ : ∀ k, k ∈ (omega : V) → ∀ x, x ∈ app N₀ k ↔ x ∈ X ∧ ∀ z, z ∈ app F k → x ∉ pfst z := fun k hk x => by
    rw [show app N₀ k = _ from app_lam hk, mem_sep]
  refine ⟨S₀, N₀, fun U hU => ?_, fun k hk O hO ⟨x, hx, _⟩ => ?_, fun x hx hxN => ?_⟩
  · obtain ⟨z, ⟨hz, -⟩, rfl⟩ := (hS₀ U).1 hU
    obtain ⟨U, p, rfl⟩ := exists_of_mem_prs (hF₀.1 z hz)
    rw [pfst_opair]; exact (mem_prs.1 (hF₀.1 _ hz)).1
  · obtain ⟨z, hz, x', h1, h2⟩ := (hFk k hk).2.2 O hO ⟨x, hx⟩
    obtain ⟨U, p, rfl⟩ := exists_of_mem_prs ((hFk k hk).1 z hz)
    rw [pfst_opair] at h2
    have h3 := mem_inter.2 ⟨h1, h2⟩
    refine ⟨O ∩ U, hτ.inter hO (mem_prs.1 ((hFk k hk).1 _ hz)).1, ⟨x', h3, h3⟩, fun z hz => (mem_inter.1 hz).1, fun w hw hw' => ?_⟩
    have := ((hN₀ k hk w).1 hw').2 _ hz
    rw [pfst_opair] at this
    exact this (mem_inter.1 hw).2
  · -- the sequence of pairs that is selected by `x`
    obtain ⟨z, -, hz⟩ := exists_fn (R := fun k z => z ∈ app F k ∧ x ∈ pfst z) omega fun k hk => by
      by_contra h1
      push Not at h1
      exact hxN k hk ((hN₀ k hk x).2 ⟨hx, h1⟩)
    have hz' : ∀ k, k ∈ (omega : V) → Q₂ k (psnd (app z (succ k))) (pfst (app z (succ k))) ∧
        Le ℙ.P ℙ.R (psnd (app z (succ k))) (psnd (app z k)) := fun k hk => by
      obtain ⟨h1, h2⟩ := hz _ (succ_mem_omega hk)
      obtain ⟨h3, z₁, hz₁, h4, h5⟩ := hFR k hk _ h1
      rw [(hFk k hk).2.1 _ hz₁ _ (hz k hk).1 x (h4 x h2) (hz k hk).2] at h5
      exact ⟨h3, h5⟩
    let q : V → V := fun k => psnd (app z k)
    have hq : ∀ k, k ∈ (omega : V) → Le ℙ.P ℙ.R (q k) h₀ := fun k hk => by
      obtain ⟨U, p, h1⟩ := exists_of_mem_prs ((hFk k hk).1 _ (hz k hk).1)
      have h2 := (hFk k hk).1 _ (hz k hk).1
      simp only [q]
      rw [h1] at h2 ⊢
      rw [psnd_opair]; exact (mem_prs.1 h2).2.2
    have hle : ∀ m, m ∈ (omega : V) → ∀ k, k ∈ succ m → Le ℙ.P ℙ.R (q m) (q k) := fun m hm =>
      omega_induction (P := fun m => ∀ k, k ∈ succ m → Le ℙ.P ℙ.R (q m) (q k)) (by simp only [q]; prove_def)
        (fun k hk => by
          rcases mem_succ.1 hk with h1 | rfl
          · exact (notMem_empty k h1).elim
          · exact hP.refl (hq _ empty_mem_omega).1)
        (fun m hm ih k hk => by
          rcases mem_succ.1 hk with h1 | rfl
          · exact hP.trans (hz' m hm).2 (ih k h1)
          · exact hP.refl (hq _ (succ_mem_omega hm)).1) hm
    have hD : ∀ p, p ∈ repl omega q ↔ ∃ k, k ∈ (omega : V) ∧ p = q k := fun p => (mem_repl (by simp only [q]; prove_def))
    obtain ⟨r, hr, hr'⟩ := hc (repl omega q) ⟨⟨_, (hD _).2 ⟨∅, empty_mem_omega, rfl⟩⟩, fun p hp => by
        obtain ⟨k, hk, rfl⟩ := (hD p).1 hp; exact (hq k hk).1, fun p p' hp hp' => by
          obtain ⟨k, hk, rfl⟩ := (hD p).1 hp
          obtain ⟨m, hm, rfl⟩ := (hD p').1 hp'
          rcases (isOrd_omega.mem hk).trichotomy (isOrd_omega.mem hm) with h1 | rfl | h1
          · exact ⟨q m, (hD _).2 ⟨m, hm, rfl⟩, hle m hm k (mem_succ.2 (.inl h1)), hle m hm m (by simp)⟩
          · exact ⟨q k, (hD _).2 ⟨k, hk, rfl⟩, hle k hk k (by simp), hle k hk k (by simp)⟩
          · exact ⟨q k, (hD _).2 ⟨k, hk, rfl⟩, hle k hk k (by simp), hle k hk m (mem_succ.2 (.inl h1))⟩⟩
      (hκ.sizeLt_iff.2 (repl_leC omega (by simp only [q]; prove_def)))
    obtain ⟨H, hH⟩ := exists_generic ℙ hr
    have hqH : ∀ k, k ∈ (omega : V) → q k ∈ H := fun k hk => H.up hH (hr' _ ((hD _).2 ⟨k, hk, rfl⟩))
    have h0 := empty_mem_omega (V := V)
    have hxi := H.chkEmb.mem_iff.2 hx
    have h1 := (hB H (H.up (hqH _ h0) (hq _ h0))).2.2 _ hxi fun k hk => by
      obtain ⟨k, hk, rfl⟩ := H.chkEmb.exists_omega hk
      exact (hz' k (by assumption)).1.2 H (hqH _ (succ_mem_omega (by assumption))) _
        (H.chkEmb.mem_iff.2 (hz _ (succ_mem_omega (by assumption))).2)
    have h2 : (∃ r, r ∈ H.chkEmb y ∧ opair (H.chkEmb x) r ∈ H.chkEmb f) ↔ ∃ r, r ∈ y ∧ opair x r ∈ f := by
      constructor
      · rintro ⟨r, hr, h3⟩
        obtain ⟨r, hr', rfl⟩ := H.chkEmb.mem_map.1 hr
        rw [← H.chkEmb.map_opair, H.chkEmb.mem_iff] at h3
        exact ⟨r, hr', h3⟩
      · rintro ⟨r, hr, h3⟩
        exact ⟨_, H.chkEmb.mem_iff.2 hr, by rw [← H.chkEmb.map_opair, H.chkEmb.mem_iff]; exact h3⟩
    rw [← h2, h1]
    obtain ⟨hz0, hxz⟩ := hz _ h0
    have hz0' : app z ∅ ∈ F₀ := hF0 ▸ hz0
    have hxz' := H.chkEmb.mem_iff.2 hxz
    rcases (hF₀Q _ hz0').1 with h3 | h3
    · obtain ⟨W, hW, h4⟩ := h3.2 H (hqH _ h0)
      exact iff_of_true ⟨W, hW, h4 _ hxz'⟩ ⟨_, (hS₀ _).2 ⟨_, ⟨hz0', h3⟩, rfl⟩, hxz⟩
    · refine iff_of_false (fun ⟨W, hW, h4⟩ => h3.2 H (hqH _ h0) W hW _ hxz' h4) fun ⟨U, hU, hxU⟩ => ?_
      obtain ⟨z₁, ⟨hz₁, h4⟩, rfl⟩ := (hS₀ U).1 hU
      rw [hF₀.2.1 _ hz₁ _ hz0' x hxU hxz] at h4
      obtain ⟨W, hW, h5⟩ := h4.2 H (hqH _ h0)
      exact h3.2 H (hqH _ h0) W hW _ hxz' (h5 _ hxz')

end ZFC

end SetModel
