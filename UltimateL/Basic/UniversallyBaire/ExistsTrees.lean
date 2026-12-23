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

variable {V : Type u} [L.Structure V] [IsZFC V]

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

/-- The function `Φ` gives, for each coherent name, an open set and countably many nowhere dense sets that witness the property
of Baire for the preimage of `A`. -/
def IsWit (P R A Φ : V) : Prop := ∀ τ, τ ∈ nms P R → pfst (app Φ τ) ∈ opn P R τ ∧
  (∀ k, k ∈ (omega : V) → IsNwd (opn P R τ) (app (psnd (app Φ τ)) k)) ∧
    ∀ g, g ∈ spc P R τ → (∀ k, k ∈ (omega : V) → g ∉ app (psnd (app Φ τ)) k) → (rdn τ g ∈ A ↔ g ∈ pfst (app Φ τ))

theorem exists_isWit (hP : IsPoset P R) {A : V} (hA : IsUB A) : ∃ Φ, IsWit P R A Φ := by
  obtain ⟨Φ, -, hΦ⟩ := exists_fn (R := fun τ z => pfst z ∈ opn P R τ ∧
    (∀ k, k ∈ (omega : V) → IsNwd (opn P R τ) (app (psnd z) k)) ∧
    ∀ g, g ∈ spc P R τ → (∀ k, k ∈ (omega : V) → g ∉ app (psnd z) k) → (rdn τ g ∈ A ↔ g ∈ pfst z)) (nms P R)
    fun τ _ => by
      obtain ⟨U, hU, N, -, h1, h2⟩ := hA.2 _ _ _ isTop_opn (isContR_rdF (τ := τ) hP)
      refine ⟨opair U N, by simpa using hU, by simpa using h1, fun g hg h3 => ?_⟩
      rw [pfst_opair]
      rw [psnd_opair] at h3
      rw [← h2 g hg h3, mem_pre, and_iff_right hg, show app (rdF P R τ) g = _ from app_lam hg]
  exact ⟨Φ, hΦ⟩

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

end NameSpace

end SetModel
