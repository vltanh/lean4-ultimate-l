module

public import UltimateL.Basic.UniversallyBaire.Defs
public import UltimateL.Basic.UniversallyBaire.Absoluteness
public import UltimateL.Basic.StationaryTower.InternalCollapse

/-!
# Trees for a universally Baire set

Let `A` be universally Baire and `ℙ` a forcing notion of the countable model `V`. There are trees `T₀` and `T₁` on `ω × α`, for
an ordinal `α`, that `ℙ`-complement `A` (`IsUB.exists_isCompl`): `p[T₀] = A` and `p[T₁] = ℝ ∖ A`, and in every generic extension
by `ℙ` the projection of `T₀` is the complement of that of `T₁`.

A name for a real is given by a relation `τ` between conditions and pairs of natural numbers. The filters on `ℙ` that decide
the whole real form a space, and `τ` a continuous function on it. A filter that avoids countably many nowhere dense sets
therefore gives a real in `A` or not in `A` according to an open set, and `T₀` and `T₁` search for a real together with a name and
a descending sequence of conditions that generates such a filter.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-- The trees `T₀` and `T₁` on `ω × α` `ℙ`-complement the set of reals `A`. -/
structure IsCompl (ℙ : ForcingNotion V) (A T₀ T₁ α : V) : Prop where
  isOrd : IsOrd α
  tree₀ : IsTreeOn T₀ α
  tree₁ : IsTreeOn T₁ α
  proj₀ : proj T₀ α = A
  proj₁ : proj T₁ α = Rl V \ A
  generic : ∀ G : Generic ℙ, proj (G.chkEmb T₀) (G.chkEmb α) = Rl G.Ext \ proj (G.chkEmb T₁) (G.chkEmb α)

namespace NameSpace

variable {P R τ : V} {n : ℕ}

/-- `g` is a filter on `(P, R)`. -/
def IsFilt (P R g : V) : Prop := g ⊆ P ∧ (∃ p, p ∈ g) ∧ (∀ p q, p ∈ g → Le P R p q → q ∈ g) ∧
  ∀ p q, p ∈ g → q ∈ g → ∃ r, r ∈ g ∧ Le P R r p ∧ Le P R r q

/-- The interpretation of `τ` by `g`. -/
noncomputable def rdn (τ g : V) : V := sep (prod omega omega) fun z => ∃ q, q ∈ g ∧ opair q z ∈ τ

@[defn] protected theorem DT.rdn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => rdn (f c) (g c) := by
  unfold SetModel.NameSpace.rdn; prove_def

theorem opair_mem_rdn {g k m : V} : opair k m ∈ rdn τ g ↔ (k ∈ (omega : V) ∧ m ∈ (omega : V)) ∧
    ∃ q, q ∈ g ∧ opair q (opair k m) ∈ τ := by rw [rdn, mem_sep, opair_mem_prod]

/-- The space of the filters that give a real. -/
noncomputable def spc (P R τ : V) : V := sep (power P) fun g => IsFilt P R g ∧ IsFunc (rdn τ g) omega omega

@[defn] protected theorem DT.spc {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => spc (f c) (g c) (h c) := by unfold SetModel.NameSpace.spc IsFilt; prove_def

theorem mem_spc {g : V} : g ∈ spc P R τ ↔ IsFilt P R g ∧ IsFunc (rdn τ g) omega omega := by
  rw [spc, mem_sep (by unfold IsFilt; prove_def), mem_power]
  exact and_iff_right_of_imp fun h => h.1.1

/-- The topology of the space. -/
noncomputable def opn (P R τ : V) : V := sep (power (spc P R τ)) fun O =>
  ∀ g, g ∈ O → ∃ q, q ∈ g ∧ ∀ h, h ∈ spc P R τ → q ∈ h → h ∈ O

theorem mem_opn {O : V} : O ∈ opn P R τ ↔ O ⊆ spc P R τ ∧
    ∀ g, g ∈ O → ∃ q, q ∈ g ∧ ∀ h, h ∈ spc P R τ → q ∈ h → h ∈ O := by rw [opn, mem_sep, mem_power]

theorem isTop_opn : IsTop (spc P R τ) (opn P R τ) := by
  refine ⟨fun U hU => (mem_opn.1 hU).1, mem_opn.2 ⟨Subset.refl _, fun g hg => ?_⟩, fun U W hU hW => mem_opn.2 ⟨fun z hz =>
    (mem_opn.1 hU).1 z (mem_inter.1 hz).1, fun g hg => ?_⟩, fun S hS => mem_opn.2 ⟨fun z hz => ?_, fun g hg => ?_⟩⟩
  · obtain ⟨p, hp⟩ := (mem_spc.1 hg).1.2.1
    exact ⟨p, hp, fun h hh _ => hh⟩
  · obtain ⟨h1, h2⟩ := mem_inter.1 hg
    obtain ⟨q, hq, h3⟩ := (mem_opn.1 hU).2 g h1
    obtain ⟨q', hq', h4⟩ := (mem_opn.1 hW).2 g h2
    obtain ⟨r, hr, h5, h6⟩ := (mem_spc.1 ((mem_opn.1 hU).1 g h1)).1.2.2.2 q q' hq hq'
    refine ⟨r, hr, fun h hh hrh => mem_inter.2 ⟨h3 h hh ?_, h4 h hh ?_⟩⟩
    · exact (mem_spc.1 hh).1.2.2.1 r q hrh h5
    · exact (mem_spc.1 hh).1.2.2.1 r q' hrh h6
  · obtain ⟨U, hU, hz⟩ := mem_sUnion.1 hz
    exact (mem_opn.1 (hS U hU)).1 z hz
  · obtain ⟨U, hU, hg⟩ := mem_sUnion.1 hg
    obtain ⟨q, hq, h1⟩ := (mem_opn.1 (hS U hU)).2 g hg
    exact ⟨q, hq, fun h hh hqh => mem_sUnion.2 ⟨U, hU, h1 h hh hqh⟩⟩

/-- The function on the space given by the name. -/
noncomputable def rdF (P R τ : V) : V := lam (spc P R τ) (rdn τ)

theorem isContR_rdF (hP : IsPoset P R) : IsContR (spc P R τ) (opn P R τ) (rdF P R τ) := by
  have h0 : ∀ g, g ∈ spc P R τ → app (rdF P R τ) g = rdn τ g := fun g hg => app_lam hg
  refine ⟨(isFn_lam _).isFunc fun g hg => ?_, fun O hO => mem_opn.2 ⟨fun g hg => (mem_pre.1 hg).1, fun g hg => ?_⟩⟩
  · exact (h0 g hg).symm ▸ mem_Rl.2 (mem_spc.1 hg).2
  · obtain ⟨hgX, hgO⟩ := mem_pre.1 hg
    rw [h0 g hgX] at hgO
    obtain ⟨n, hn, h1⟩ := hO.2 _ hgO
    obtain ⟨hgf, hgr⟩ := mem_spc.1 hgX
    -- one condition of `g` decides the first `n` values
    obtain ⟨q, hq, h2⟩ : ∃ q, q ∈ g ∧ ∀ k, k ∈ n → ∃ q', Le P R q q' ∧ opair q' (opair k (app (rdn τ g) k)) ∈ τ := by
      refine omega_induction (P := fun n => ∃ q, q ∈ g ∧ ∀ k, k ∈ n → ∃ q', Le P R q q' ∧
        opair q' (opair k (app (rdn τ g) k)) ∈ τ) (by prove_def) ?_ (fun n hn ⟨q, hq, ih⟩ => ?_) hn
      · obtain ⟨q, hq⟩ := hgf.2.1
        exact ⟨q, hq, fun k hk => (notMem_empty k hk).elim⟩
      · obtain ⟨-, q', hq', h3⟩ := opair_mem_rdn.1 (hgr.opair_app_mem hn)
        obtain ⟨r, hr, h4, h5⟩ := hgf.2.2.2 q q' hq hq'
        refine ⟨r, hr, fun k hk => ?_⟩
        rcases mem_succ.1 hk with hk | rfl
        · obtain ⟨q'', h6, h7⟩ := ih k hk
          exact ⟨q'', hP.trans h4 h6, h7⟩
        · exact ⟨q', h5, h3⟩
    refine ⟨q, hq, fun h hh hqh => mem_pre.2 ⟨hh, ?_⟩⟩
    rw [h0 h hh]
    obtain ⟨hhf, hhr⟩ := mem_spc.1 hh
    have hn' := mem_omega_subset hn
    refine h1 _ (mem_Rl.2 hhr) ((hhr.rst hn').ext (hgr.rst hn') fun k hk => ?_)
    rw [hhr.app_rst hn' hk, hgr.app_rst hn' hk]
    obtain ⟨q', h3, h4⟩ := h2 k hk
    exact ((hhr.opair_mem_iff (hn' k hk)).1 (opair_mem_rdn.2 ⟨⟨hn' k hk, hgr.app_mem (hn' k hk)⟩, q',
      hhf.2.2.1 q q' hqh h3, h4⟩)).symm

/-- The filters that contain `q` are not in `N`. -/
def Avoid (P R τ N q : V) : Prop := ∀ h, h ∈ spc P R τ → q ∈ h → h ∉ N

@[defn] protected theorem DP.avoid {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k)
    (hl : DT l) : DP fun c => Avoid (f c) (g c) (h c) (k c) (l c) := by unfold SetModel.NameSpace.Avoid; prove_def

/-- The conditions of the filters of an open set. -/
theorem exists_le_of_mem {W g q : V} (hW : W ∈ opn P R τ) (hg : g ∈ W) (hq : q ∈ g) :
    ∃ r, Le P R r q ∧ ∀ h, h ∈ spc P R τ → r ∈ h → h ∈ W := by
  obtain ⟨h1, h2⟩ := mem_opn.1 hW
  obtain ⟨p, hp, h3⟩ := h2 g hg
  obtain ⟨r, -, h4, h5⟩ := (mem_spc.1 (h1 g hg)).1.2.2.2 p q hp hq
  exact ⟨r, h5, fun h hh hrh => h3 h hh ((mem_spc.1 hh).1.2.2.1 r p hrh h4)⟩

theorem exists_avoid (hP : IsPoset P R) {N q : V} (hN : IsNwd (opn P R τ) N) (hq : q ∈ P) :
    ∃ r, Le P R r q ∧ Avoid P R τ N r := by
  by_cases h : ∃ g, g ∈ spc P R τ ∧ q ∈ g
  · obtain ⟨g, hg, hqg⟩ := h
    have hO : ∀ z, z ∈ sep (spc P R τ) (fun h => q ∈ h) ↔ z ∈ spc P R τ ∧ q ∈ z := fun z => mem_sep
    obtain ⟨W, hW, ⟨g', hg'⟩, h1, h2⟩ := hN (sep (spc P R τ) fun h => q ∈ h) (mem_opn.2 ⟨fun z hz => ((hO z).1 hz).1,
      fun g hg => ⟨q, ((hO g).1 hg).2, fun h hh hqh => (hO h).2 ⟨hh, hqh⟩⟩⟩) ⟨g, (hO g).2 ⟨hg, hqg⟩⟩
    obtain ⟨r, hr, h3⟩ := exists_le_of_mem hW hg' ((hO _).1 (h1 g' hg')).2
    exact ⟨r, hr, fun h hh hrh => h2 h (h3 h hh hrh)⟩
  · exact ⟨q, hP.refl hq, fun h' hh hqh => (h ⟨h', hh, hqh⟩).elim⟩

theorem exists_decide (hP : IsPoset P R) {W q : V} (hW : W ∈ opn P R τ) (hq : q ∈ P) :
    ∃ r, Le P R r q ∧ ((∀ h, h ∈ spc P R τ → r ∈ h → h ∈ W) ∨ ∀ h, h ∈ spc P R τ → r ∈ h → h ∉ W) := by
  by_cases h : ∃ g, g ∈ W ∧ q ∈ g
  · obtain ⟨g, hg, hqg⟩ := h
    obtain ⟨r, hr, h1⟩ := exists_le_of_mem hW hg hqg
    exact ⟨r, hr, .inl h1⟩
  · exact ⟨q, hP.refl hq, .inr fun h' _ hqh hh => h ⟨h', hh, hqh⟩⟩

/-- Compatible conditions do not give different values to the real. -/
def Coh (P R τ : V) : Prop := τ ⊆ prod P (prod omega omega) ∧ ∀ r q q' k m m', Le P R r q → Le P R r q' →
  opair q (opair k m) ∈ τ → opair q' (opair k m') ∈ τ → m = m'

@[defn] protected theorem DP.coh {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => Coh (f c) (g c) (h c) := by unfold SetModel.NameSpace.Coh; prove_def

/-- The condition `q` gives the value `m` at `k`. -/
def Dec (P R τ k m q : V) : Prop := ∃ q', Le P R q q' ∧ opair q' (opair k m) ∈ τ

@[defn] protected theorem DP.dec {f g h k l m : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k)
    (hl : DT l) (hm : DT m) : DP fun c => Dec (f c) (g c) (h c) (k c) (l c) (m c) := by
  unfold SetModel.NameSpace.Dec; prove_def

/-- A descending sequence of conditions that decides the real `x` generates a filter of the space. -/
theorem exists_filter (hP : IsPoset P R) (hτ : Coh P R τ) {x q : V} (hx : IsFunc x omega omega)
    (hdec : ∀ k, k ∈ (omega : V) → Le P R (app q (succ k)) (app q k))
    (h1 : ∀ k, k ∈ (omega : V) → Dec P R τ k (app x k) (app q k)) :
    ∃ g, g ∈ spc P R τ ∧ rdn τ g = x ∧ ∀ k, k ∈ (omega : V) → app q k ∈ g := by
  have hqP : ∀ k, k ∈ (omega : V) → app q k ∈ P := fun k hk => (hdec k hk).2.1
  have hmono : ∀ j, j ∈ (omega : V) → ∀ i, i ∈ succ j → Le P R (app q j) (app q i) := fun j hj => by
    refine omega_induction (P := fun j => ∀ i, i ∈ succ j → Le P R (app q j) (app q i)) (by prove_def) (fun i hi => ?_)
      (fun j hj ih i hi => ?_) hj
    · rcases mem_succ.1 hi with h | rfl
      · exact (notMem_empty i h).elim
      · exact hP.refl (hqP _ empty_mem_omega)
    · rcases mem_succ.1 hi with h | rfl
      · exact hP.trans (hdec j hj) (ih i h)
      · exact hP.refl (hqP _ (succ_mem_omega hj))
  have hcom : ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) →
      ∃ k, k ∈ (omega : V) ∧ Le P R (app q k) (app q i) ∧ Le P R (app q k) (app q j) := fun i j hi hj => by
    rcases (isOrd_of_mem_omega hi).trichotomy (isOrd_of_mem_omega hj) with h | rfl | h
    · exact ⟨j, hj, hmono j hj i (mem_succ.2 (.inl h)), hP.refl (hqP j hj)⟩
    · exact ⟨i, hi, hP.refl (hqP i hi), hP.refl (hqP i hi)⟩
    · exact ⟨i, hi, hP.refl (hqP i hi), hmono i hi j (mem_succ.2 (.inl h))⟩
  let g : V := sep P fun p => ∃ k, k ∈ (omega : V) ∧ Le P R (app q k) p
  have hg : ∀ p, p ∈ g ↔ p ∈ P ∧ ∃ k, k ∈ (omega : V) ∧ Le P R (app q k) p := fun p => mem_sep
  have hqg : ∀ k, k ∈ (omega : V) → app q k ∈ g := fun k hk => (hg _).2 ⟨hqP k hk, k, hk, hP.refl (hqP k hk)⟩
  have hgf : IsFilt P R g := by
    refine ⟨fun p hp => ((hg p).1 hp).1, ⟨_, hqg ∅ empty_mem_omega⟩, fun p r hp hpr => ?_, fun p r hp hr => ?_⟩
    · obtain ⟨-, k, hk, h2⟩ := (hg p).1 hp
      exact (hg r).2 ⟨hpr.2.1, k, hk, hP.trans h2 hpr⟩
    · obtain ⟨-, i, hi, h2⟩ := (hg p).1 hp
      obtain ⟨-, j, hj, h3⟩ := (hg r).1 hr
      obtain ⟨k, hk, h4, h5⟩ := hcom i j hi hj
      exact ⟨_, hqg k hk, hP.trans h4 h2, hP.trans h5 h3⟩
  have hr : rdn τ g = x := SetModel.ext fun z => by
    constructor
    · intro hz
      obtain ⟨k, m, hk, hm, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
      obtain ⟨-, p, hp, h2⟩ := opair_mem_rdn.1 hz
      obtain ⟨-, i, hi, h3⟩ := (hg p).1 hp
      obtain ⟨q', h4, h5⟩ := h1 k hk
      obtain ⟨j, -, h6, h7⟩ := hcom i k hi hk
      rw [hτ.2 _ _ _ k m _ (hP.trans h6 h3) (hP.trans h7 h4) h2 h5]
      exact hx.opair_app_mem hk
    · intro hz
      obtain ⟨k, m, hk, hm, rfl⟩ := mem_prod.1 (hx.1 _ hz)
      obtain rfl := (hx.opair_mem_iff hk).1 hz
      obtain ⟨q', h4, h5⟩ := h1 k hk
      exact opair_mem_rdn.2 ⟨⟨hk, hm⟩, q', hgf.2.2.1 _ _ (hqg k hk) h4, h5⟩
  exact ⟨g, mem_spc.2 ⟨hgf, hr ▸ hx⟩, hr, hqg⟩

/-- The set of the coherent names. -/
noncomputable def nms (P R : V) : V := sep (power (prod P (prod omega omega))) (Coh P R)

theorem mem_nms : τ ∈ nms P R ↔ Coh P R τ := by
  rw [nms, mem_sep, mem_power]
  exact and_iff_right_of_imp fun h => h.1

/-- The open set `U` and the sets `N 0, N 1, …` witness the property of Baire for the preimage of `A`. That `N k` is nowhere dense is stated for conditions. -/
def WitBP (P R τ A U N : V) : Prop := U ∈ opn P R τ ∧ (∀ k, k ∈ (omega : V) → ∀ q, q ∈ P → ∃ r, Le P R r q ∧ Avoid P R τ (app N k) r) ∧
  ∀ g, g ∈ spc P R τ → (∀ k, k ∈ (omega : V) → g ∉ app N k) → (rdn τ g ∈ A ↔ g ∈ U)

@[defn] protected theorem DP.witBP {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => WitBP (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.NameSpace.WitBP opn; prove_def

/-- The function `Φ` gives, for each coherent name, witnesses for the property of Baire of the preimage of `A`. -/
def IsWit (P R A Φ : V) : Prop := ∀ τ, τ ∈ nms P R → WitBP P R τ A (pfst (app Φ τ)) (psnd (app Φ τ))

theorem _root_.SetModel.IsUB.exists_witBP (hP : IsPoset P R) {A : V} (hA : IsUB A) (τ : V) : ∃ U N, WitBP P R τ A U N := by
  obtain ⟨U, hU, N, -, h1, h2⟩ := hA.2 _ _ _ isTop_opn (isContR_rdF (τ := τ) hP)
  refine ⟨U, N, hU, fun k hk q hq => exists_avoid hP (h1 k hk) hq, fun g hg h3 => ?_⟩
  rw [← h2 g hg h3, mem_pre, and_iff_right hg, show app (rdF P R τ) g = _ from app_lam hg]

/-- The local condition for the trees, on a natural number, a value, and a pair of a name and a condition. The proposition
`b` says whether the tree is the one for the set. -/
def Loc (P R Φ : V) (b : Prop) (k m z : V) : Prop :=
  Dec P R (pfst z) k m (psnd z) ∧ Avoid P R (pfst z) (app (psnd (app Φ (pfst z))) k) (psnd z) ∧
    ∀ h, h ∈ spc P R (pfst z) → psnd z ∈ h → (h ∈ pfst (app Φ (pfst z)) ↔ b)

@[defn] protected theorem DP.loc {f g h k l m : (Fin n → V) → V} {b : Prop} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k)
    (hl : DT l) (hm : DT m) : DP fun c => Loc (f c) (g c) (h c) b (k c) (l c) (m c) := by
  unfold SetModel.NameSpace.Loc; prove_def

/-- The condition on two successive steps: the same name, and a stronger condition. -/
def Stp (P R z z' : V) : Prop := pfst z = pfst z' ∧ Le P R (psnd z') (psnd z)

@[defn] protected theorem DP.stp {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => Stp (f c) (g c) (h c) (k c) := by unfold SetModel.NameSpace.Stp; prove_def

/-- A sequence of pairs that satisfies the local conditions decides whether the real is in `A`. -/
theorem mem_iff_of_loc (hP : IsPoset P R) {A Φ x y : V} (hΦ : IsWit P R A Φ) {b : Prop} (hx : IsFunc x omega omega)
    (hy : ∀ k, k ∈ (omega : V) → pfst (app y k) ∈ nms P R) (h1 : ∀ k, k ∈ (omega : V) → Loc P R Φ b k (app x k) (app y k))
    (h2 : ∀ k, k ∈ (omega : V) → Stp P R (app y k) (app y (succ k))) : x ∈ A ↔ b := by
  let τ := pfst (app y ∅)
  have hτ : ∀ k, k ∈ (omega : V) → pfst (app y k) = τ := fun k hk =>
    omega_induction (P := fun k => pfst (app y k) = τ) (by prove_def) rfl (fun k hk ih => (h2 k hk).1.symm.trans ih) hk
  let q : V := lam omega fun k => psnd (app y k)
  have hq : ∀ k, k ∈ (omega : V) → app q k = psnd (app y k) := fun k hk => app_lam hk
  have hτn : τ ∈ nms P R := hy ∅ empty_mem_omega
  obtain ⟨g, hg, hgx, hqg⟩ := exists_filter (τ := τ) (q := q) hP (mem_nms.1 hτn) hx
    (fun k hk => by rw [hq k hk, hq _ (succ_mem_omega hk)]; exact (h2 k hk).2)
    fun k hk => by rw [hq k hk, ← hτ k hk]; exact (h1 k hk).1
  obtain ⟨-, -, h3⟩ := hΦ τ hτn
  rw [← hgx, h3 g hg fun k hk => ?_]
  · have h4 := (h1 ∅ empty_mem_omega).2.2 g hg
    exact h4 (hq _ empty_mem_omega ▸ hqg ∅ empty_mem_omega)
  · have h4 := (h1 k hk).2.1
    rw [hτ k hk] at h4
    exact h4 g hg (hq k hk ▸ hqg k hk)

/-- A real of a generic extension is given by a coherent name. -/
theorem exists_coh [Countable V] {ℙ : ForcingNotion V} (G : Generic ℙ) {x : G.Ext} (hx : IsFunc x omega omega) :
    ∃ τ, Coh ℙ.P ℙ.R τ ∧ ∀ k m, k ∈ (omega : V) → app x (G.chkEmb k) = G.chkEmb m →
      ∃ q, q ∈ G ∧ opair q (opair k m) ∈ τ := by
  obtain ⟨σ, rfl⟩ := G.val_surjective x
  obtain ⟨χ, hχ⟩ : UP.{u} fun _ (c : Fin 3 → _) => IsFunc (c 2) omega omega ∧ opair (c 0) (c 1) ∈ c 2 := by prove_up
  let F : V → V → V → Prop := fun q k m => Forces ℙ.P ℙ.R χ q ![chk k, chk m, σ]
  have hF : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => F (f c) (g c) (h c) := by
    intro n f g h hf hg hh
    refine (DP.forces χ (v := ![fun c => chk (g c), fun c => chk (h c), fun _ => σ]) (.const _) (.const _) hf ?_).congr
      fun c => iff_of_eq (congrArg (Forces ℙ.P ℙ.R χ (f c)) ?_)
    · intro i; fin_cases i
      · exact (by prove_def : DT fun c => chk (g c))
      · exact (by prove_def : DT fun c => chk (h c))
      · exact .const _
    · ext i; fin_cases i <;> rfl
  have hval : ∀ (H : Generic ℙ) (k m : V), (IsFunc (H.val σ) omega omega ∧
      opair (H.chkEmb k) (H.chkEmb m) ∈ H.val σ) ↔ ∃ q, q ∈ H ∧ F q k m := fun H k m => by
    have h1 := H.realize_iff χ ![chk k, chk m, σ]
    rw [show (fun j => H.val ((![chk k, chk m, σ] : Fin 3 → V) j)) = ![H.chkEmb k, H.chkEmb m, H.val σ] from by
      funext j; fin_cases j <;> rfl] at h1
    exact (hχ ⟨H.Ext⟩ ![H.chkEmb k, H.chkEmb m, H.val σ]).trans h1
  let τ : V := sep (prod ℙ.P (prod omega omega)) fun z => F (pfst z) (pfst (psnd z)) (psnd (psnd z))
  have hτ : ∀ q k m, opair q (opair k m) ∈ τ ↔ (q ∈ ℙ.P ∧ k ∈ (omega : V) ∧ m ∈ (omega : V)) ∧ F q k m := fun q k m => by
    rw [mem_sep, opair_mem_prod, opair_mem_prod]; simp only [pfst_opair, psnd_opair]
  refine ⟨τ, ⟨fun z hz => ((mem_sep).1 hz).1, fun r q q' k m m' hq hq' h1 h2 => ?_⟩, fun k m hk hkm => ?_⟩
  · obtain ⟨⟨-, hk, -⟩, h1⟩ := (hτ _ _ _).1 h1
    obtain ⟨-, h2⟩ := (hτ _ _ _).1 h2
    obtain ⟨H, hr⟩ := exists_generic ℙ hq.1
    obtain ⟨h3, h4⟩ := (hval H k m).2 ⟨r, hr, h1.mono ℙ.isPoset hq⟩
    obtain ⟨-, h5⟩ := (hval H k m').2 ⟨r, hr, h2.mono ℙ.isPoset hq'⟩
    have hk' := H.chkEmb.mem_omega_iff.2 hk
    exact H.chkEmb.eq_iff.1 (((h3.opair_mem_iff hk').1 h4).trans ((h3.opair_mem_iff hk').1 h5).symm)
  · have hk' := G.chkEmb.mem_omega_iff.2 hk
    have h1 := hx.opair_app_mem hk'
    have h2 := hx.app_mem hk'
    rw [hkm] at h1 h2
    obtain ⟨q, hq, h3⟩ := (hval G k m).1 ⟨hx, h1⟩
    exact ⟨q, hq, (hτ _ _ _).2 ⟨⟨G.mem_P hq, hk, G.chkEmb.mem_omega_iff.1 h2⟩, h3⟩⟩

end NameSpace

end ZF

section ZFC

variable [IsZFC V]

namespace NameSpace

variable {P R τ : V} {n : ℕ}

theorem exists_isWit {A : V} (hA : ∀ τ, τ ∈ nms P R → ∃ U N, WitBP P R τ A U N) : ∃ Φ, IsWit P R A Φ := by
  obtain ⟨Φ, -, hΦ⟩ := exists_fn (R := fun τ z => WitBP P R τ A (pfst z) (psnd z)) (nms P R) fun τ hτ => by
    obtain ⟨U, N, h⟩ := hA τ hτ
    exact ⟨opair U N, by rwa [pfst_opair, psnd_opair]⟩
  exact ⟨Φ, hΦ⟩

/-- In a generic extension, each real has a branch in one of the two trees. -/
theorem exists_branch [Countable V] {ℙ : ForcingNotion V} {A Φ α e : V} (hΦ : IsWit ℙ.P ℙ.R A Φ)
    (he : IsFn e α) (hran : ran e = prod (nms ℙ.P ℙ.R) ℙ.P) (G : Generic ℙ) {x : G.Ext}
    (hx : IsFunc x omega omega) : ∃ b : Prop, x ∈ proj (G.chkEmb (mkTree α (fun k m ξ => Loc ℙ.P ℙ.R Φ b k m (app e ξ))
      fun ξ ξ' => Stp ℙ.P ℙ.R (app e ξ) (app e ξ'))) (G.chkEmb α) := by
  have hP := ℙ.isPoset
  let i := G.chkEmb
  obtain ⟨τ, hτ, hτx⟩ := exists_coh G hx
  have hτn := mem_nms.2 hτ
  obtain ⟨hU, hN, -⟩ := hΦ τ hτn
  -- a condition in `G` that decides the tree
  obtain ⟨r₀, hr₀, b, hb⟩ : ∃ r₀, r₀ ∈ G ∧ ∃ b : Prop, ∀ h, h ∈ spc ℙ.P ℙ.R τ → r₀ ∈ h → (h ∈ pfst (app Φ τ) ↔ b) := by
    obtain ⟨r, hr, h1⟩ := G.meets' (D := fun r => (∀ h, h ∈ spc ℙ.P ℙ.R τ → r ∈ h → h ∈ pfst (app Φ τ)) ∨
      ∀ h, h ∈ spc ℙ.P ℙ.R τ → r ∈ h → h ∉ pfst (app Φ τ)) (by prove_def) fun q hq => exists_decide hP hU hq
    rcases h1 with h1 | h1
    · exact ⟨r, hr, True, fun h hh hrh => iff_true_intro (h1 h hh hrh)⟩
    · exact ⟨r, hr, False, fun h hh hrh => iff_false_intro (h1 h hh hrh)⟩
  refine ⟨b, ?_⟩
  -- the conditions that are good for a stage and a value
  let E : V := sep (prod (prod omega omega) ℙ.P) fun z => Dec ℙ.P ℙ.R τ (pfst (pfst z)) (psnd (pfst z)) (psnd z) ∧
    Avoid ℙ.P ℙ.R τ (app (psnd (app Φ τ)) (pfst (pfst z))) (psnd z)
  have hE : ∀ k m q, opair (opair k m) q ∈ E ↔ ((k ∈ (omega : V) ∧ m ∈ (omega : V)) ∧ q ∈ ℙ.P) ∧
      Dec ℙ.P ℙ.R τ k m q ∧ Avoid ℙ.P ℙ.R τ (app (psnd (app Φ τ)) k) q := fun k m q => by
    rw [mem_sep, opair_mem_prod, opair_mem_prod]; simp only [pfst_opair, psnd_opair]
  -- a descending sequence in `G`
  let S : G.Ext := sep G.gen fun p => opair p (i r₀) ∈ i ℙ.R
  have hS : ∀ p, p ∈ S ↔ ∃ q, p = i q ∧ q ∈ G ∧ Le ℙ.P ℙ.R q r₀ := fun p => by
    rw [mem_sep, G.mem_gen]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, h⟩
      refine ⟨q, rfl, hq, G.mem_P hq, G.mem_P hr₀, ?_⟩
      have h' : opair (i q) (i r₀) ∈ i ℙ.R := h
      rwa [← i.map_opair, i.mem_iff] at h'
    · rintro ⟨q, rfl, hq, h⟩
      exact ⟨⟨q, hq, rfl⟩, by rw [← i.map_opair, i.mem_iff]; exact h.2.2⟩
  obtain ⟨f, hf, -, hf'⟩ := exists_dc (S := S) (s₀ := i r₀)
    (R := fun k p p' => opair p' p ∈ i ℙ.R ∧ opair (opair k (app x k)) p' ∈ i E) (by prove_def)
    ((hS _).2 ⟨r₀, rfl, hr₀, hP.refl (G.mem_P hr₀)⟩) fun k hk p hp => by
      obtain ⟨q, rfl, hq, hqr⟩ := (hS p).1 hp
      obtain ⟨k, hk, rfl⟩ := i.exists_omega hk
      have hkω := i.mem_omega_iff.1 hk
      obtain ⟨m, hm, hkm⟩ := i.exists_omega (hx.app_mem hk)
      obtain ⟨q', hq', h1⟩ := hτx k m hkω hkm
      obtain ⟨q₁, hq₁, h2, h3⟩ := G.dir hq hq'
      obtain ⟨r, hr, hr', h4⟩ := G.meets_below (D := fun r => Avoid ℙ.P ℙ.R τ (app (psnd (app Φ τ)) k) r) (by prove_def) hq₁
        fun q hq => hN k hkω q hq.1
      have h5 := hP.trans hr' h2
      refine ⟨i r, (hS _).2 ⟨r, rfl, hr, hP.trans h5 hqr⟩, ?_, ?_⟩
      · rw [← i.map_opair, i.mem_iff]; exact h5.2.2
      · rw [hkm, ← i.map_opair, ← i.map_opair, i.mem_iff]
        exact (hE _ _ _).2 ⟨⟨⟨hkω, hm⟩, G.mem_P hr⟩, ⟨q', hP.trans hr' h3, h1⟩, h4⟩
  -- the branch
  obtain ⟨j, -, hj⟩ := exists_fn (R := fun z ξ => ξ ∈ α ∧ app e ξ = z) (prod (nms ℙ.P ℙ.R) ℙ.P) fun z hz => by
    obtain ⟨ξ, hξ⟩ := mem_ran.1 (hran ▸ hz)
    have hξα : ξ ∈ α := he.dom_eq ▸ mem_dom.2 ⟨z, hξ⟩
    exact ⟨ξ, hξα, ((he.mem_iff.1 hξ).elim fun a ⟨_, h⟩ => by obtain ⟨rfl, rfl⟩ := opair_inj.1 h; rfl)⟩
  let y : G.Ext := lam omega fun k => app (i j) (opair (i τ) (app f (succ k)))
  -- the values of the branch
  have key : ∀ k, k ∈ (omega : V) → ∃ q ξ, q ∈ G ∧ ξ ∈ α ∧ app f (succ (i k)) = i q ∧ app y (i k) = i ξ ∧
      app e ξ = opair τ q ∧ Le ℙ.P ℙ.R q r₀ := fun k hk => by
    have hk' := i.mem_omega_iff.2 hk
    obtain ⟨q, hq, hqG, hq₀⟩ := (hS _).1 (hf.app_mem (succ_mem_omega hk'))
    obtain ⟨h1, h2⟩ := hj (opair τ q) (opair_mem_prod.2 ⟨hτn, G.mem_P hqG⟩)
    refine ⟨q, app j (opair τ q), hqG, h1, hq, ?_, h2, hq₀⟩
    rw [show app y (i k) = _ from app_lam hk', hq, i.map_app, i.map_opair]
  refine i.mem_proj_mkTree (y := y) (by prove_def) (by prove_def) hx ((isFn_lam _).isFunc fun k hk => ?_)
    (fun k m ξ hk hkm hξ => ?_) fun k ξ ξ' hk hξ hξ' => ?_
  · obtain ⟨k, hk, rfl⟩ := i.exists_omega hk
    obtain ⟨q, ξ, -, h1, -, h2, -⟩ := key k (by assumption)
    exact h2 ▸ i.mem_iff.2 h1
  · obtain ⟨q, ξ₁, -, -, h1, h2, h3, h4⟩ := key k hk
    obtain rfl := i.eq_iff.1 (hξ.symm.trans h2)
    obtain ⟨-, h5⟩ := hf' (i k) (i.mem_omega_iff.2 hk)
    rw [h1, hkm, ← i.map_opair, ← i.map_opair, i.mem_iff] at h5
    obtain ⟨-, h6, h7⟩ := (hE _ _ _).1 h5
    rw [h3, Loc]; simp only [pfst_opair, psnd_opair]
    exact ⟨h6, h7, fun h hh hqh => hb h hh ((mem_spc.1 hh).1.2.2.1 q r₀ hqh h4)⟩
  · obtain ⟨q, ξ₁, hq, -, h1, h2, h3, -⟩ := key k hk
    obtain rfl := i.eq_iff.1 (hξ.symm.trans h2)
    obtain ⟨q', ξ₂, hq', -, h4, h5, h6, -⟩ := key (succ k) (succ_mem_omega hk)
    obtain rfl := i.eq_iff.1 (hξ'.symm.trans h5)
    obtain ⟨h7, -⟩ := hf' (i (succ k)) (i.mem_omega_iff.2 (succ_mem_omega hk))
    rw [h4, i.map_succ, h1, ← i.map_opair, i.mem_iff] at h7
    rw [h3, h6, Stp]; simp only [pfst_opair, psnd_opair]
    exact ⟨trivial, G.mem_P hq', G.mem_P hq, h7⟩

end NameSpace

open NameSpace in
/-- If the preimages of a set of reals in the spaces of the filters on a forcing notion have the property of Baire, there are complementing trees for the forcing notion. -/
theorem exists_isCompl_of_witBP [Countable V] {A : V} (hAR : A ⊆ Rl V) {ℙ : ForcingNotion V} (hA : ∀ τ, τ ∈ nms ℙ.P ℙ.R → ∃ U N, WitBP ℙ.P ℙ.R τ A U N) :
    ∃ T₀ T₁ α, IsCompl ℙ A T₀ T₁ α := by
  obtain ⟨Φ, hΦ⟩ := exists_isWit hA
  obtain ⟨α, e, hα, he, hran, -⟩ := exists_ordinal_enum (prod (nms ℙ.P ℙ.R) ℙ.P)
  let T : Prop → V := fun b => mkTree α (fun k m ξ => Loc ℙ.P ℙ.R Φ b k m (app e ξ)) fun ξ ξ' =>
    Stp ℙ.P ℙ.R (app e ξ) (app e ξ')
  have hT : ∀ b, IsTreeOn (T b) α := fun b => isTreeOn_mkTree (by prove_def) (by prove_def)
  -- the branches decide membership
  have h1 : ∀ b x, x ∈ proj (T b) α → (x ∈ A ↔ b) := fun b x hx => by
    obtain ⟨y, hy, h1, h2⟩ := exists_of_mem_proj_mkTree (by prove_def) (by prove_def) hx
    have hz : ∀ k, k ∈ (omega : V) → app (lam omega fun k => app e (app y k)) k = app e (app y k) := fun k hk => app_lam hk
    refine mem_iff_of_loc ℙ.isPoset (y := lam omega fun k => app e (app y k)) hΦ (mem_proj.1 hx).1 (fun k hk => ?_)
      (fun k hk => (hz k hk).symm ▸ h1 k hk) fun k hk => ?_
    · have h3 : app e (app y k) ∈ prod (nms ℙ.P ℙ.R) ℙ.P := hran ▸ he.app_mem (hy.app_mem hk)
      obtain ⟨a, q, ha, -, h4⟩ := mem_prod.1 h3
      rw [hz k hk, h4, pfst_opair]; exact ha
    · rw [hz k hk, hz _ (succ_mem_omega hk)]; exact h2 k hk
  have h2 : ∀ (G : Generic ℙ) (x : G.Ext), IsFunc x omega omega → x ∈ proj (G.chkEmb (T True)) (G.chkEmb α) ∨
      x ∈ proj (G.chkEmb (T False)) (G.chkEmb α) := fun G x hx => by
    obtain ⟨b, hb⟩ := exists_branch hΦ he hran G hx
    by_cases h : b
    · exact .inl (by rwa [eq_true h] at hb)
    · exact .inr (by rwa [eq_false h] at hb)
  have h3 : ∀ x, IsFunc x omega omega → x ∈ proj (T True) α ∨ x ∈ proj (T False) α := fun x hx => by
    obtain ⟨p, hp⟩ := ℙ.isPoset.1
    obtain ⟨G, -⟩ := exists_generic ℙ hp
    exact (h2 G _ (G.chkEmb.isReal_iff.2 hx)).imp (G.chkEmb.mem_proj_iff (hT _)).1 (G.chkEmb.mem_proj_iff (hT _)).1
  have h4 : ¬ ∃ x, x ∈ proj (T True) α ∧ x ∈ proj (T False) α := fun ⟨x, hx, hx'⟩ =>
    (h1 _ x hx').1 ((h1 _ x hx).2 trivial)
  refine ⟨T True, T False, α, hα, hT _, hT _, SetModel.ext fun x => ⟨fun hx => (h1 _ x hx).2 trivial, fun hx => ?_⟩,
    SetModel.ext fun x => ⟨fun hx => mem_sdiff.2 ⟨mem_Rl.2 (mem_proj.1 hx).1, fun h => (h1 _ x hx).1 h⟩, fun hx => ?_⟩,
    fun G => SetModel.ext fun x => ⟨fun hx => mem_sdiff.2 ⟨mem_Rl.2 (mem_proj.1 hx).1, fun h => ?_⟩, fun hx => ?_⟩⟩
  · exact (h3 x (mem_Rl.1 (hAR x hx))).resolve_right fun h => (h1 _ x h).1 hx
  · obtain ⟨hx, hxA⟩ := mem_sdiff.1 hx
    exact (h3 x (mem_Rl.1 hx)).resolve_left fun h => hxA ((h1 _ x h).2 trivial)
  · exact h4 ((G.chkEmb.disjoint_proj (hT _) (hT _)).1 ⟨x, hx, h⟩)
  · obtain ⟨hx, hxA⟩ := mem_sdiff.1 hx
    exact (h2 G x (mem_Rl.1 hx)).resolve_right hxA

/-- For a universally Baire set and a forcing notion there are complementing trees. -/
theorem IsUB.exists_isCompl [Countable V] {A : V} (hA : IsUB A) (ℙ : ForcingNotion V) : ∃ T₀ T₁ α, IsCompl ℙ A T₀ T₁ α :=
  exists_isCompl_of_witBP hA.1 fun τ _ => hA.exists_witBP ℙ.isPoset τ

end ZFC

end SetModel
