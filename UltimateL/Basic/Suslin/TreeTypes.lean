module

public import UltimateL.Basic.SetTheory.LeastLevel
public import UltimateL.Basic.Suslin.SuslinTrees

/-!
# Types of finite sequences over a tree

Let `T` be a tree on `ω × κ`, `κ` an ordinal. For a real `x` outside `proj T κ` the tree over `x` is well-founded, and `trk T κ x` is its rank function on the finite
sequences of elements of `κ`. The type `typ T κ s` of a finite sequence `s` is the set of the reals `c` that code a true statement of one of three kinds (`TyC`):

* a number is at most the length of `s`;
* `(x ↾ k, s ↾ k) ∈ T`, for a real `x` and `k` at most the length of `s`;
* the rank of `s ↾ k` over `x` is at most the rank of `s ↾ k'` over `y`, for reals `x`, `y` outside `proj T κ` and numbers `k`, `k'` at most the length of `s`.

A set of reals `C` is a type, `IsType T κ C`, if on every countable set of reals it agrees with the type of a finite sequence (`isType_iff`). The sequences then have a common
length `m`, `IsTypeN T κ m C`, and `rsT C k` is the restriction of `C` to the numbers at most `k`.

* **Absoluteness** (`EndEmb.map_typ`, `EndEmb.isTypeN_iff`, `EndEmb.isType_iff`): types are the same in models of ZF with the same reals. The reason is that a rank function
  remains a rank function in an outer model (`EndEmb.isWfT_map`, `EndEmb.map_trk`).
* **The prewellorder of a type** (`IsTypeN.isWfT_ltT`): with dependent choice for reals, the comparisons in a type are a prewellorder of the reals `mk k x`, `k` at most the length,
  `x` outside the projection. `rnT p` is its rank function (`IsTypeN.rnT_mem_iff`, `IsTypeN.rnT_subset_iff`, `IsTypeN.rnT_eq_iff`), and `phT T κ p` is the function that
  sends `x` to the rank of `mk m x`.
* **Initial parts of the tree** (`exists_typ_trT`, `IsType.exists_trT`): if `κ` is regular and uncountable, then on a countable set of reals the type of `s` over `T` is the type
  of `s` over the part `trT T γ` of `T` with the sequences of elements of some `γ < κ`.

## References

* T. M. Wilson, *Contributions to descriptive inner model theory*, Chapter 3.
* Y. N. Moschovakis, *Descriptive set theory*, Section 2D.
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Rank functions of well-founded transitive relations -/

section Rank

/-- `R` is transitive on `S`, and every nonempty subset of `S` has a minimal element. -/
def IsWfT (R S : V) : Prop :=
  (∀ x, x ∈ S → ∀ y, y ∈ S → ∀ z, z ∈ S → opair x y ∈ R → opair y z ∈ R → opair x z ∈ R) ∧
    ∀ B, B ⊆ S → (∃ x, x ∈ B) → ∃ x, x ∈ B ∧ ∀ y, y ∈ B → opair y x ∉ R

@[defn] protected theorem DP.isWfT {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsWfT (f c) (g c) := by
  unfold SetModel.IsWfT; prove_def

variable {R S c c' x y : V}

namespace IsWfT

variable (h : IsWfT R S)

include h

theorem induction {P : V → Prop} (hs : ∀ x, x ∈ S → (∀ y, y ∈ S → opair y x ∈ R → P y) → P x) (hx : x ∈ S)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : P x := by
  by_contra hcon
  have hm : ∀ z, z ∈ sep S (fun z => ¬ P z) ↔ z ∈ S ∧ ¬ P z := fun z => mem_sep hP.not
  obtain ⟨y, hy, h1⟩ := h.2 _ (fun z hz => ((hm z).1 hz).1) ⟨x, (hm x).2 ⟨hx, hcon⟩⟩
  obtain ⟨hyS, hy⟩ := (hm y).1 hy
  exact hy (hs y hyS fun z hz hzy => not_not.1 fun hPz => h1 z ((hm z).2 ⟨hz, hPz⟩) hzy)

theorem exists_isRkOn : ∃ c, IsRkOn R S c := by
  obtain ⟨c, hc⟩ := exists_collapse (S := S) (R := fun x y => opair x y ∈ R) (by prove_def) h.2
  refine ⟨lam S fun x => app c x, isFn_lam S, fun x hx => ext fun z => ?_⟩
  rw [app_lam hx, hc x hx, mem_repl]
  refine exists_congr fun y => ?_
  rw [mem_sep, and_assoc]
  exact and_congr_right fun hy => and_congr_right fun _ => by rw [app_lam hy]

theorem isRkOn_unique (hc : IsRkOn R S c) (hc' : IsRkOn R S c') (hx : x ∈ S) : app c x = app c' x :=
  h.induction (P := fun x => app c x = app c' x) (fun x hx ih => ext fun z => by
    rw [hc.mem_iff hx, hc'.mem_iff hx]
    exact exists_congr fun y => and_congr_right fun hy => and_congr_right fun hyx => by rw [ih y hy hyx]) hx

theorem isOrd_of_isRkOn (hc : IsRkOn R S c) (hx : x ∈ S) : IsOrd (app c x) :=
  h.induction (P := fun x => IsOrd (app c x)) (fun x hx ih => ⟨fun y hy z hz => by
    obtain ⟨y, hyS, hyx, rfl⟩ := (hc.mem_iff hx).1 hy
    obtain ⟨z, hzS, hzy, rfl⟩ := (hc.mem_iff hyS).1 hz
    exact (hc.mem_iff hx).2 ⟨z, hzS, h.1 z hzS y hyS x hx hzy hyx, rfl⟩, fun y hy => by
    obtain ⟨y, hyS, hyx, rfl⟩ := (hc.mem_iff hx).1 hy
    exact (ih y hyS hyx).1⟩) hx

/-- The rank function sends each element to the set of the ranks of the elements before it. -/
theorem isRkOn_wrk : IsRkOn R S (wrk R S) := by
  obtain ⟨c, hc⟩ := h.exists_isRkOn
  have h1 : wrk R S = c := (isFn_lam S).ext hc.1 fun x hx => by
    change app (wrk R S) x = _
    rw [wrk, app_lam hx]
    obtain ⟨-, ⟨c', hc', h2⟩, -⟩ := lst_spec (P := fun α => ∃ c, IsRkOn R S c ∧ α = app c x) (h.isOrd_of_isRkOn hc hx) ⟨c, hc, rfl⟩
    rw [h2]; exact h.isRkOn_unique hc' hc hx
  rwa [h1]

theorem eq_wrk (hc : IsRkOn R S c) : c = wrk R S := hc.1.ext h.isRkOn_wrk.1 fun _ hx => h.isRkOn_unique hc h.isRkOn_wrk hx

theorem mem_wrk (hx : x ∈ S) {z : V} : z ∈ app (wrk R S) x ↔ ∃ y, y ∈ S ∧ opair y x ∈ R ∧ z = app (wrk R S) y := h.isRkOn_wrk.mem_iff hx

theorem isOrd_wrk (hx : x ∈ S) : IsOrd (app (wrk R S) x) := h.isOrd_of_isRkOn h.isRkOn_wrk hx

theorem wrk_mem (hx : x ∈ S) (hy : y ∈ S) (hyx : opair y x ∈ R) : app (wrk R S) y ∈ app (wrk R S) x := (h.mem_wrk hx).2 ⟨y, hy, hyx, rfl⟩

end IsWfT

/-- A transitive relation with a rank function is well-founded. -/
theorem IsRkOn.isWfT (ht : ∀ x, x ∈ S → ∀ y, y ∈ S → ∀ z, z ∈ S → opair x y ∈ R → opair y z ∈ R → opair x z ∈ R) (hc : IsRkOn R S c) : IsWfT R S := by
  refine ⟨ht, fun B hB ⟨x, hx⟩ => ?_⟩
  have hm : ∀ z, z ∈ repl B (fun x => app c x) ↔ ∃ x, x ∈ B ∧ z = app c x := fun z => mem_repl
  obtain ⟨y, hy, h1⟩ := exists_disjoint (nonempty_iff.2 ⟨_, (hm _).2 ⟨x, hx, rfl⟩⟩)
  obtain ⟨x, hx, rfl⟩ := (hm y).1 hy
  exact ⟨x, hx, fun y hy hyx => h1 _ ((hc.mem_iff (hB _ hx)).2 ⟨y, hB _ hy, hyx, rfl⟩) ((hm _).2 ⟨y, hy, rfl⟩)⟩

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {R S c : W}

theorem isRkOn_iff : IsRkOn (e R) (e S) (e c) ↔ IsRkOn R S c := by
  refine and_congr e.isFn_iff (e.forall_mem.trans (forall₂_congr fun x _ => ?_))
  rw [← e.map_app, ← e.map_sep (P := fun y => opair y x ∈ R) (fun w _ => by rw [← e.map_opair, e.mem_iff]),
    ← e.map_repl (F := fun y => app c y) (fun w _ => e.map_app c w), e.eq_iff]

/-- **The rank function of a well-founded relation is absolute.** -/
theorem isWfT_map (h : IsWfT R S) : IsWfT (e R) (e S) ∧ e (wrk R S) = wrk (e R) (e S) := by
  have h1 : IsWfT (e R) (e S) := by
    refine IsRkOn.isWfT (e.forall_mem.2 fun x hx => e.forall_mem.2 fun y hy => e.forall_mem.2 fun z hz => ?_) (e.isRkOn_iff.2 h.isRkOn_wrk)
    rw [← e.map_opair, ← e.map_opair, ← e.map_opair, e.mem_iff, e.mem_iff, e.mem_iff]; exact h.1 x hx y hy z hz
  exact ⟨h1, h1.eq_wrk (e.isRkOn_iff.2 h.isRkOn_wrk)⟩

end EndEmb

end Rank

/-! ### The ranks of the finite sequences in a tree over a real -/

section TreeRank

variable {T κ x s t t' : V}

/-- The relation "`t'` is a proper extension of `t` in the tree `T` over `x`". -/
noncomputable def trR (T κ x : V) : V := sep (prod (FinSeq κ) (FinSeq κ)) fun p => ∃ t', ∃ t, p = opair t' t ∧
  dom t ∈ dom t' ∧ t = rst t' (dom t) ∧ opair (rst x (dom t')) t' ∈ T

@[defn] protected theorem DT.trR {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => trR (f c) (g c) (h c) := by
  unfold SetModel.trR; prove_def

@[defnu] protected theorem UT.trR {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => trR (f A c) (g A c) (h A c) := by
  unfold SetModel.trR; prove_up

theorem opair_mem_trR : opair t' t ∈ trR T κ x ↔ (t' ∈ FinSeq κ ∧ t ∈ FinSeq κ) ∧ dom t ∈ dom t' ∧ t = rst t' (dom t) ∧ opair (rst x (dom t')) t' ∈ T := by
  rw [trR, mem_sep, opair_mem_prod]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨t', t, rfl, h⟩⟩
  rintro ⟨a, b, h, h1⟩
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h
  exact h1

/-- The rank of finite sequences in the tree `T` over `x`. -/
noncomputable def trk (T κ x : V) : V := wrk (trR T κ x) (FinSeq κ)

@[defn] protected theorem DT.trk {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => trk (f c) (g c) (h c) := by
  unfold SetModel.trk; prove_def

@[defnu] protected theorem UT.trk {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => trk (f A c) (g A c) (h A c) := by
  unfold SetModel.trk; prove_up

/-- Over a real outside the projection, the tree is well-founded. -/
theorem isWfT_trR (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hx : x ∈ Rl V) (h : x ∉ proj T κ) : IsWfT (trR T κ x) (FinSeq κ) := by
  refine ⟨fun a ha b hb c hc h1 h2 => ?_, fun B hB ⟨t₀, ht₀⟩ => ?_⟩
  · obtain ⟨-, h1, h3, h4⟩ := opair_mem_trR.1 h1
    obtain ⟨-, h5, h6, -⟩ := opair_mem_trR.1 h2
    refine opair_mem_trR.2 ⟨⟨ha, hc⟩, (isOrd_of_mem_omega (mem_FinSeq_dom ha).1).1 _ h1 _ h5, ?_, h4⟩
    exact h6.trans ((congrArg (fun z => rst z (dom c)) h3).trans (rst_rst ((isOrd_of_mem_omega (mem_FinSeq_dom hb).1).1 _ h5)))
  by_contra hcon
  push Not at hcon
  rw [mem_proj_iff_desc hT (mem_Rl.1 hx)] at h
  obtain ⟨c, hc⟩ := (WellOrderable.of_ord hκ).finSeq.exists_collapse_of_not_desc (r := stepR T x) (fun z hz => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    exact opair_mem_prod.2 ⟨hT.ran_subset _ ha, hT.ran_subset _ hb⟩) h
  -- the initial segments of the elements of `B`
  let B' : V := sep (FinSeq κ) fun r => ∃ t, t ∈ B ∧ ∃ m, m ∈ succ (dom t) ∧ r = rst t m ∧ opair (rst x m) r ∈ T
  have hB' : ∀ r, r ∈ B' ↔ r ∈ FinSeq κ ∧ ∃ t, t ∈ B ∧ ∃ m, m ∈ succ (dom t) ∧ r = rst t m ∧ opair (rst x m) r ∈ T := fun r => mem_sep
  have hm : ∀ z, z ∈ repl B' (fun x => app c x) ↔ ∃ x, x ∈ B' ∧ z = app c x := fun z => mem_repl
  obtain ⟨t₁, ht₁, h1⟩ := hcon t₀ ht₀
  have h2 : t₁ ∈ B' := by
    refine (hB' _).2 ⟨hB _ ht₁, t₁, ht₁, dom t₁, mem_succ.2 (.inr rfl), (mem_FinSeq_dom (hB _ ht₁)).2.rst_self.symm, (opair_mem_trR.1 h1).2.2.2⟩
  obtain ⟨y, hy, h3⟩ := exists_disjoint (nonempty_iff.2 ⟨_, (hm _).2 ⟨t₁, h2, rfl⟩⟩)
  obtain ⟨r, hr, rfl⟩ := (hm y).1 hy
  obtain ⟨hrF, t, ht, m, hmt, hrt, h4⟩ := (hB' r).1 hr
  obtain ⟨t', ht', h5⟩ := hcon t ht
  obtain ⟨-, h6, h7, h8⟩ := opair_mem_trR.1 h5
  obtain ⟨htω, htf⟩ := mem_FinSeq_dom (hB _ ht)
  obtain ⟨htω', htf'⟩ := mem_FinSeq_dom (hB _ ht')
  have hmω : m ∈ (omega : V) := mem_omega_subset (succ_mem_omega htω) _ hmt
  have hmt' : m ⊆ dom t := ((isOrd_of_mem_omega hmω).mem_succ_iff (isOrd_of_mem_omega htω)).1 hmt
  have hmd : m ∈ dom t' := (isOrd_of_mem_omega hmω).mem_of_subset_of_mem (isOrd_of_mem_omega htω') hmt' h6
  have hsd : succ m ⊆ dom t' := succ_subset_of_mem htω' hmd
  have h9 : rst t' m = r := by rw [hrt, h7, rst_rst hmt']
  have h10 : dom (rst t' (succ m)) = succ m := (htf'.rst hsd).dom_eq
  have h11 : dom r = m := by rw [hrt]; exact (htf.rst hmt').dom_eq
  have h12 : opair (rst x (succ m)) (rst t' (succ m)) ∈ T := by
    have := hT.2 _ _ (succ m) h8 (succ_mem_omega hmω)
    rwa [rst_rst hsd] at this
  have hms : m ⊆ succ m := fun z hz => mem_succ.2 (.inl hz)
  have h13 : rst t' (succ m) ∈ B' := (hB' _).2 ⟨mem_FinSeq.2 ⟨_, succ_mem_omega hmω, htf'.rst hsd⟩, t', ht', succ m,
    ((isOrd_of_mem_omega (succ_mem_omega hmω)).mem_succ_iff (isOrd_of_mem_omega htω')).2 hsd, rfl, h12⟩
  refine h3 _ (hc r (rst t' (succ m)) (mem_stepR.2 ?_)) ((hm _).2 ⟨_, h13, rfl⟩)
  rw [h11, h10, rst_rst hms, h9]
  exact ⟨hmω, rfl, rfl, h4, h12⟩

theorem mem_trk (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hx : x ∈ Rl V) (h : x ∉ proj T κ) (ht : t ∈ FinSeq κ) {z : V} :
    z ∈ app (trk T κ x) t ↔ ∃ t', t' ∈ FinSeq κ ∧ opair t' t ∈ trR T κ x ∧ z = app (trk T κ x) t' := (isWfT_trR hκ hT hx h).mem_wrk ht

theorem isOrd_trk (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hx : x ∈ Rl V) (h : x ∉ proj T κ) (ht : t ∈ FinSeq κ) : IsOrd (app (trk T κ x) t) :=
  (isWfT_trR hκ hT hx h).isOrd_wrk ht

/-- Ranks go down along the tree. -/
theorem trk_rst_mem (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hx : x ∈ Rl V) (h : x ∉ proj T κ) (ht : t ∈ FinSeq κ) {m : V} (hm : m ∈ dom t)
    (h1 : opair (rst x (dom t)) t ∈ T) : app (trk T κ x) t ∈ app (trk T κ x) (rst t m) := by
  obtain ⟨h2, h3⟩ := mem_FinSeq_dom ht
  have h4 := (isOrd_of_mem_omega h2).1 _ hm
  have h5 : dom (rst t m) = m := (h3.rst h4).dom_eq
  have h6 : rst t m ∈ FinSeq κ := mem_FinSeq.2 ⟨m, mem_omega_subset h2 _ hm, h3.rst h4⟩
  exact (isWfT_trR hκ hT hx h).wrk_mem h6 ht (opair_mem_trR.2 ⟨⟨ht, h6⟩, by rwa [h5], by rw [h5], h1⟩)

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {T κ x : W}

theorem map_trR : e (trR T κ x) = trR (e T) (e κ) (e x) := by
  rw [trR, trR, e.map_sep (P' := fun p => ∃ t', ∃ t, p = opair t' t ∧ dom t ∈ dom t' ∧ t = rst t' (dom t) ∧ opair (rst (e x) (dom t')) t' ∈ e T) fun w _ => ?_,
    e.map_prod, e.map_FinSeq]
  have key : ∀ t t' : W, (dom (e t) ∈ dom (e t') ∧ e t = rst (e t') (dom (e t)) ∧ opair (rst (e x) (dom (e t'))) (e t') ∈ e T) ↔
      (dom t ∈ dom t' ∧ t = rst t' (dom t) ∧ opair (rst x (dom t')) t' ∈ T) := fun t t' => by
    rw [← e.map_dom, ← e.map_dom, ← e.map_rst, ← e.map_rst, ← e.map_opair, e.mem_iff, e.mem_iff, e.eq_iff]
  constructor
  · rintro ⟨t', t, h, h1⟩
    obtain ⟨a, b, rfl, rfl, rfl⟩ := e.opair_eq h
    exact ⟨a, b, rfl, (key _ _).1 h1⟩
  · rintro ⟨t', t, rfl, h1⟩
    exact ⟨e t', e t, e.map_opair _ _, (key _ _).2 h1⟩

/-- **The rank function of a tree is absolute.** -/
theorem map_trk (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hx : x ∈ Rl W) (h : x ∉ proj T κ) : e (trk T κ x) = trk (e T) (e κ) (e x) := by
  rw [trk, (e.isWfT_map (isWfT_trR hκ hT hx h)).2, e.map_trR, e.map_FinSeq]; rfl

end EndEmb

end TreeRank

/-! ### Codes -/

section Codes

/-- The code with the tag `t`, the numbers `k`, `k'` and the reals `x`, `y`. -/
noncomputable def cdT (t k x k' y : V) : V := mk t (jn (mk k x) (mk k' y))

/-- The first number of a code. -/
noncomputable def cnL (c : V) : V := tg (evn (odd c))

/-- The first real of a code. -/
noncomputable def crL (c : V) : V := odd (evn (odd c))

/-- The second number of a code. -/
noncomputable def cnR (c : V) : V := tg (odd (odd c))

/-- The second real of a code. -/
noncomputable def crR (c : V) : V := odd (odd (odd c))

@[defn] protected theorem DT.cdT {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hl : DT l) :
    DT fun c => cdT (f c) (g c) (h c) (k c) (l c) := by unfold SetModel.cdT; prove_def
@[defn] protected theorem DT.cnL {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cnL (f c) := by unfold SetModel.cnL; prove_def
@[defn] protected theorem DT.crL {f : (Fin n → V) → V} (hf : DT f) : DT fun c => crL (f c) := by unfold SetModel.crL; prove_def
@[defn] protected theorem DT.cnR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cnR (f c) := by unfold SetModel.cnR; prove_def
@[defn] protected theorem DT.crR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => crR (f c) := by unfold SetModel.crR; prove_def

@[defnu] protected theorem UT.cnL {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => cnL (f A c) := by unfold SetModel.cnL; prove_up
@[defnu] protected theorem UT.crL {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => crL (f A c) := by unfold SetModel.crL; prove_up
@[defnu] protected theorem UT.cnR {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => cnR (f A c) := by unfold SetModel.cnR; prove_up
@[defnu] protected theorem UT.crR {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => crR (f A c) := by unfold SetModel.crR; prove_up

variable {c : V}

theorem cnL_mem (hc : c ∈ Rl V) : cnL c ∈ (omega : V) := tg_mem (evn_mem (odd_mem hc))
theorem crL_mem (hc : c ∈ Rl V) : crL c ∈ Rl V := odd_mem (evn_mem (odd_mem hc))
theorem cnR_mem (hc : c ∈ Rl V) : cnR c ∈ (omega : V) := tg_mem (odd_mem (odd_mem hc))
theorem crR_mem (hc : c ∈ Rl V) : crR c ∈ Rl V := odd_mem (odd_mem (odd_mem hc))

variable {t k x k' y : V} (ht : t ∈ (omega : V)) (hk : k ∈ (omega : V)) (hx : x ∈ Rl V) (hk' : k' ∈ (omega : V)) (hy : y ∈ Rl V)
include ht hk hx hk' hy

theorem cdT_mem : cdT t k x k' y ∈ Rl V := mk_mem ht (jn_mem (mk_mem hk hx) (mk_mem hk' hy))
theorem tg_cdT : tg (cdT t k x k' y) = t := tg_mk ht (jn_mem (mk_mem hk hx) (mk_mem hk' hy))
theorem cnL_cdT : cnL (cdT t k x k' y) = k := by
  rw [cnL, cdT, odd_mk ht (jn_mem (mk_mem hk hx) (mk_mem hk' hy)), evn_jn (mk_mem hk hx) (mk_mem hk' hy), tg_mk hk hx]
theorem crL_cdT : crL (cdT t k x k' y) = x := by
  rw [crL, cdT, odd_mk ht (jn_mem (mk_mem hk hx) (mk_mem hk' hy)), evn_jn (mk_mem hk hx) (mk_mem hk' hy), odd_mk hk hx]
theorem cnR_cdT : cnR (cdT t k x k' y) = k' := by
  rw [cnR, cdT, odd_mk ht (jn_mem (mk_mem hk hx) (mk_mem hk' hy)), odd_jn (mk_mem hk hx) (mk_mem hk' hy), tg_mk hk' hy]
theorem crR_cdT : crR (cdT t k x k' y) = y := by
  rw [crR, cdT, odd_mk ht (jn_mem (mk_mem hk hx) (mk_mem hk' hy)), odd_jn (mk_mem hk hx) (mk_mem hk' hy), odd_mk hk' hy]

end Codes

section CodesEmb

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

@[simp] theorem map_cnL (c : W) : e (cnL c) = cnL (e c) := by rw [cnL, e.map_tg, e.map_evn, e.map_odd]; rfl
@[simp] theorem map_crL (c : W) : e (crL c) = crL (e c) := by rw [crL, e.map_odd, e.map_evn, e.map_odd]; rfl
@[simp] theorem map_cnR (c : W) : e (cnR c) = cnR (e c) := by rw [cnR, e.map_tg, e.map_odd, e.map_odd]; rfl
@[simp] theorem map_crR (c : W) : e (crR c) = crR (e c) := by rw [crR, e.map_odd, e.map_odd, e.map_odd]; rfl

end EndEmb

end CodesEmb

/-! ### Types -/

section Types

variable {T κ s c C D m : V}

/-- The condition on a code: a number that is at most the length of `s`; or `s ↾ k` is in the tree over the first real; or both reals are outside the projection, and the rank
of `s ↾ k` in the tree over the first real is at most the rank of `s ↾ k'` in the tree over the second one. -/
def TyC (T κ s c : V) : Prop := (cnL c ⊆ dom s ∧ cnR c ⊆ dom s) ∧ (tg c = num 0 ∨ (tg c = num 1 ∧ opair (rst (crL c) (cnL c)) (rst s (cnL c)) ∈ T) ∨
  (tg c = num 2 ∧ (crL c ∉ proj T κ ∧ crR c ∉ proj T κ) ∧ app (trk T κ (crL c)) (rst s (cnL c)) ⊆ app (trk T κ (crR c)) (rst s (cnR c))))

@[defn] protected theorem DP.tyC {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => TyC (f c) (g c) (h c) (k c) := by
  unfold SetModel.TyC; prove_def

@[defnu] protected theorem UP.tyC {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) :
    UP fun A c => TyC (f A c) (g A c) (h A c) (k A c) := by unfold SetModel.TyC; prove_up

/-- **The type of the finite sequence `s` over the tree `T`**, a set of codes. -/
noncomputable def typ (T κ s : V) : V := sep (Rl V) fun c => TyC T κ s c

@[defn] protected theorem DT.typ {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => typ (f c) (g c) (h c) := by
  unfold SetModel.typ; prove_def

@[defnu] protected theorem UT.typ {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => typ (f A c) (g A c) (h A c) := by
  unfold SetModel.typ; prove_up

theorem mem_typ : c ∈ typ T κ s ↔ c ∈ Rl V ∧ TyC T κ s c := mem_sep

/-- The part of `C` that concerns numbers at most `m`. -/
noncomputable def rsT (C m : V) : V := sep C fun c => cnL c ⊆ m ∧ cnR c ⊆ m

@[defn] protected theorem DT.rsT {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => rsT (f c) (g c) := by unfold SetModel.rsT; prove_def

@[defnu] protected theorem UT.rsT {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => rsT (f A c) (g A c) := by
  unfold SetModel.rsT; prove_up

theorem mem_rsT : c ∈ rsT C m ↔ c ∈ C ∧ cnL c ⊆ m ∧ cnR c ⊆ m := mem_sep

/-- `C` is a type of length `m`: on every countable set of reals it agrees with the type of a sequence of length `m`. The countable sets are given as the rows of a real. -/
def IsTypeN (T κ m C : V) : Prop := C ⊆ Rl V ∧ ∀ z, z ∈ Rl V → ∃ s, s ∈ FinSeq κ ∧ dom s = m ∧ ∀ i, i ∈ (omega : V) → (row i z ∈ C ↔ row i z ∈ typ T κ s)

/-- `C` is a type. -/
def IsType (T κ C : V) : Prop := ∃ m, m ∈ (omega : V) ∧ IsTypeN T κ m C

@[defn] protected theorem DP.isTypeN {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => IsTypeN (f c) (g c) (h c) (k c) := by unfold SetModel.IsTypeN; prove_def

@[defn] protected theorem DP.isType {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => IsType (f c) (g c) (h c) := by
  unfold SetModel.IsType; prove_def

theorem singleton_leC_omega (c : V) : upair c c ≼ᶜ (omega : V) :=
  leC_of (F := fun _ => ∅) (fun _ _ => empty_mem_omega) fun a b ha hb _ => by
    rw [mem_upair, or_self] at ha hb; rw [ha, hb]

theorem union_leC_omega {a b : V} (ha : a ≼ᶜ omega) (hb : b ≼ᶜ omega) : a ∪ b ≼ᶜ (omega : V) := by
  classical
  obtain ⟨f, hf, hfi⟩ := ha
  obtain ⟨g, hg, hgi⟩ := hb
  have hd : DT fun c : Fin 1 → V => if c 0 ∈ a then opair (num 0) (app f (c 0)) else opair (num 1) (app g (c 0)) := .ite (by prove_def) (by prove_def) (by prove_def)
  refine (leC_of (y := prod omega omega) (F := fun z => if z ∈ a then opair (num 0) (app f z) else opair (num 1) (app g z)) (fun z hz => ?_) (fun z w hz hw h => ?_) hd).trans omega_prod_leC
  · by_cases h : z ∈ a
    · rw [ite_eq_left h]; exact opair_mem_prod.2 ⟨num_mem_omega 0, hf.app_mem h⟩
    · rw [ite_eq_right h]; exact opair_mem_prod.2 ⟨num_mem_omega 1, hg.app_mem ((mem_union.1 hz).resolve_left h)⟩
  · have h01 : (num 0 : V) ≠ num 1 := fun h => by cases num_inj h
    by_cases h1 : z ∈ a <;> by_cases h2 : w ∈ a <;> simp only [h1, h2, ite_true, ite_false] at h
    · exact hfi z w h1 h2 (opair_inj.1 h).2
    · exact (h01 (opair_inj.1 h).1).elim
    · exact (h01 (opair_inj.1 h).1.symm).elim
    · exact hgi z w ((mem_union.1 hz).resolve_left h1) ((mem_union.1 hw).resolve_left h2) (opair_inj.1 h).2

/-- The set of the types over `T`. -/
noncomputable def TyS (T κ : V) : V := sep (power (Rl V)) fun C => IsType T κ C

@[defn] protected theorem DT.TyS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => TyS (f c) (g c) := by unfold SetModel.TyS; prove_def

theorem mem_TyS : C ∈ TyS T κ ↔ IsType T κ C := by
  rw [TyS, mem_sep, mem_power]
  exact and_iff_right_of_imp fun ⟨_, _, h⟩ => h.1

/-- The initial segments of a sequence have the restrictions of its type. -/
theorem rsT_typ (hs : s ∈ FinSeq κ) (hms : m ⊆ dom s) : rsT (typ T κ s) m = typ T κ (rst s m) := SetModel.ext fun c => by
  have hd : dom (rst s m) = m := ((mem_FinSeq_dom hs).2.rst hms).dom_eq
  rw [mem_rsT, mem_typ, mem_typ, and_assoc]
  refine and_congr_right fun _ => ?_
  rw [TyC, TyC, hd]
  constructor
  · rintro ⟨⟨-, h⟩, h1, h2⟩
    rw [rst_rst h1, rst_rst h2]; exact ⟨⟨h1, h2⟩, h⟩
  · rintro ⟨⟨h1, h2⟩, h⟩
    rw [rst_rst h1, rst_rst h2] at h
    exact ⟨⟨⟨Subset.trans h1 hms, Subset.trans h2 hms⟩, h⟩, h1, h2⟩

theorem isTypeN_typ (hs : s ∈ FinSeq κ) : IsTypeN T κ (dom s) (typ T κ s) := ⟨fun _ hc => (mem_typ.1 hc).1, fun _ _ => ⟨s, hs, rfl, fun _ _ => Iff.rfl⟩⟩

theorem isType_typ (hs : s ∈ FinSeq κ) : IsType T κ (typ T κ s) := ⟨_, (mem_FinSeq_dom hs).1, isTypeN_typ hs⟩

/-- A type agrees with the type of a sequence on the values of a function on a countable set. -/
theorem IsTypeN.exists_on (h : IsTypeN T κ m C) {S : V} (hS : S ≼ᶜ omega) {F : V → V} (hF : ∀ a, a ∈ S → F a ∈ Rl V)
    (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : ∃ s, s ∈ FinSeq κ ∧ dom s = m ∧ ∀ a, a ∈ S → (F a ∈ C ↔ F a ∈ typ T κ s) := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  obtain ⟨f, hf, h1, h2⟩ := exists_enum_omega (cstR ∅) (repl_leC_of_leC_ord isOrd_omega hS (F := F) hd |>.trans hS)
  obtain ⟨z, hz, h3⟩ := exists_row (hf.isFunc (y := Rl V) fun k hk => by
    rcases h1 k hk with h4 | h4
    · obtain ⟨a, ha, h5⟩ := (mem_repl hd).1 h4; rw [h5]; exact hF a ha
    · rw [h4]; exact cstR_mem empty_mem_omega)
  obtain ⟨s, hs, hsm, h4⟩ := h.2 z hz
  refine ⟨s, hs, hsm, fun a ha => ?_⟩
  obtain ⟨k, hk, h5⟩ := h2 _ (mem_repl_of_mem ha hd)
  rw [← h5, ← h3 k hk]; exact h4 k hk

/-- **The definition of types with countable sets of reals.** -/
theorem isType_iff : IsType T κ C ↔ C ⊆ Rl V ∧ ∀ σ, σ ⊆ Rl V → σ ≼ᶜ omega → ∃ s, s ∈ FinSeq κ ∧ C ∩ σ = typ T κ s ∩ σ := by
  constructor
  · rintro ⟨m, -, h⟩
    refine ⟨h.1, fun σ hσ hc => ?_⟩
    obtain ⟨s, hs, -, h1⟩ := h.exists_on hc (F := fun a => a) hσ
    exact ⟨s, hs, SetModel.ext fun a => by rw [mem_inter, mem_inter]; exact and_congr_left fun ha => h1 a ha⟩
  · rintro ⟨hC, h⟩
    -- the numbers in `C` give the length
    let S : V := repl omega fun k => cdT (num 0) k (cstR ∅) k (cstR ∅)
    have h0 : (cstR ∅ : V) ∈ Rl V := cstR_mem empty_mem_omega
    have hS : ∀ k, k ∈ (omega : V) → cdT (num 0) k (cstR ∅) k (cstR ∅) ∈ S := fun k hk => (mem_repl).2 ⟨k, hk, rfl⟩
    have hSR : S ⊆ Rl V := fun a ha => by
      obtain ⟨k, hk, rfl⟩ := (mem_repl).1 ha; exact cdT_mem (num_mem_omega 0) hk h0 hk h0
    have hSc : S ≼ᶜ omega := repl_leC_of_leC_ord isOrd_omega (.refl _)
    have key : ∀ s k, k ∈ (omega : V) → (cdT (num 0) k (cstR ∅) k (cstR ∅) ∈ typ T κ s ↔ k ⊆ dom s) := fun s k hk => by
      rw [mem_typ, TyC, tg_cdT (num_mem_omega 0) hk h0 hk h0, cnL_cdT (num_mem_omega 0) hk h0 hk h0, cnR_cdT (num_mem_omega 0) hk h0 hk h0]
      exact ⟨fun h => h.2.1.1, fun h => ⟨cdT_mem (num_mem_omega 0) hk h0 hk h0, ⟨h, h⟩, .inl rfl⟩⟩
    obtain ⟨s₀, hs₀, h1⟩ := h S hSR hSc
    have hm := (mem_FinSeq_dom hs₀).1
    refine ⟨dom s₀, hm, hC, fun z hz => ?_⟩
    obtain ⟨s, hs, h2⟩ := h (S ∪ repl omega fun i => row i z) (fun a ha => by
        rcases mem_union.1 ha with ha | ha
        · exact hSR a ha
        · obtain ⟨i, hi, rfl⟩ := (mem_repl).1 ha; exact row_mem hz hi) (union_leC_omega hSc (repl_leC_of_leC_ord isOrd_omega (.refl _)))
    have h3 : ∀ a, a ∈ S ∪ repl omega (fun i => row i z) → (a ∈ C ↔ a ∈ typ T κ s) := fun a ha =>
      ⟨fun h4 => (mem_inter.1 (h2 ▸ mem_inter.2 ⟨h4, ha⟩)).1, fun h4 => (mem_inter.1 (h2.symm ▸ mem_inter.2 ⟨h4, ha⟩)).1⟩
    have h4 : ∀ a, a ∈ S → (a ∈ C ↔ a ∈ typ T κ s₀) := fun a ha =>
      ⟨fun h4 => (mem_inter.1 (h1 ▸ mem_inter.2 ⟨h4, ha⟩)).1, fun h4 => (mem_inter.1 (h1.symm ▸ mem_inter.2 ⟨h4, ha⟩)).1⟩
    have h5 : ∀ k, k ∈ (omega : V) → (k ⊆ dom s ↔ k ⊆ dom s₀) := fun k hk => by
      rw [← key s k hk, ← key s₀ k hk, ← h4 _ (hS k hk), ← h3 _ (mem_union.2 (.inl (hS k hk)))]
    refine ⟨s, hs, SetModel.ext fun z => ?_, fun i hi => h3 _ (mem_union.2 (.inr ((mem_repl).2 ⟨i, hi, rfl⟩)))⟩
    exact ⟨fun h => (h5 _ (mem_FinSeq_dom hs).1).1 (Subset.refl _) z h, fun h => (h5 _ hm).2 (Subset.refl _) z h⟩

/-- The restriction of a type. -/
theorem IsTypeN.rsT {m' : V} (h : IsTypeN T κ m C) (hm' : m' ∈ (omega : V)) (hmm : m' ⊆ m) : IsTypeN T κ m' (SetModel.rsT C m') := by
  refine ⟨fun c hc => h.1 c (mem_rsT.1 hc).1, fun z hz => ?_⟩
  obtain ⟨s, hs, hsm, h1⟩ := h.2 z hz
  have hd : m' ⊆ dom s := hsm ▸ hmm
  refine ⟨rst s m', mem_FinSeq.2 ⟨m', hm', (mem_FinSeq_dom hs).2.rst hd⟩, ((mem_FinSeq_dom hs).2.rst hd).dom_eq, fun i hi => ?_⟩
  rw [← rsT_typ hs hd, mem_rsT, mem_rsT, h1 i hi]

/-- The restriction to a number that is at least the length is the type. -/
theorem IsTypeN.rsT_eq {m' : V} (h : IsTypeN T κ m C) (hmm : m ⊆ m') : SetModel.rsT C m' = C := SetModel.ext fun c => by
  rw [mem_rsT]
  refine and_iff_left_of_imp fun hc => ?_
  obtain ⟨s, -, hsm, h1⟩ := h.exists_on (S := upair c c) (singleton_leC_omega c) (F := fun a => a)
    fun a ha => by rw [mem_upair, or_self] at ha; rw [ha]; exact h.1 c hc
  have h2 := (mem_typ.1 ((h1 c (by simp)).1 hc)).2.1
  rw [hsm] at h2
  exact ⟨Subset.trans h2.1 hmm, Subset.trans h2.2 hmm⟩

theorem rsT_rsT {m' : V} (h : m' ⊆ m) : rsT (rsT C m) m' = rsT C m' := SetModel.ext fun c => by
  rw [mem_rsT, mem_rsT, mem_rsT]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, Subset.trans h2 h, Subset.trans h3 h⟩, h2, h3⟩⟩

/-- Every restriction of a type is a type. -/
theorem IsType.rsT (h : IsType T κ C) (hm : m ∈ (omega : V)) : IsType T κ (SetModel.rsT C m) := by
  obtain ⟨m', hm', h⟩ := h
  rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hm') with h1 | h1
  · exact ⟨m, hm, h.rsT hm ((isOrd_of_mem_omega hm').1 _ h1)⟩
  · rw [h.rsT_eq h1]; exact ⟨m', hm', h⟩

/-- The only type of length `0`. -/
theorem IsTypeN.eq_typ_empty (h : IsTypeN T κ ∅ C) : C = typ T κ ∅ := SetModel.ext fun c => by
  by_cases hc : c ∈ Rl V
  · obtain ⟨s, hs, hsm, h1⟩ := h.exists_on (S := upair c c) (singleton_leC_omega c) (F := fun a => a)
      fun a ha => by rw [mem_upair, or_self] at ha; rwa [ha]
    rw [h1 c (by simp), show s = ∅ from by rw [← (mem_FinSeq_dom hs).2.rst_self, hsm, rst_empty]]
  · exact iff_of_false (fun h1 => hc (h.1 c h1)) fun h1 => hc (mem_typ.1 h1).1

end Types

/-! ### Types in models with the same reals -/

section TypesEmb

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {T κ s c m C : W}

theorem tyC_iff (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hc : c ∈ Rl W) : TyC (e T) (e κ) (e s) (e c) ↔ TyC T κ s c := by
  have hp : ∀ x : W, e x ∈ proj (e T) (e κ) ↔ x ∈ proj T κ := fun x => e.mem_proj_iff_of_ord hT (.of_ord hκ)
  rw [TyC, TyC, ← e.map_cnL, ← e.map_cnR, ← e.map_crL, ← e.map_crR, ← e.map_tg, ← e.map_dom, e.subset_iff, e.subset_iff, ← e.map_num 0, ← e.map_num 1, ← e.map_num 2,
    e.eq_iff, e.eq_iff, e.eq_iff, ← e.map_rst, ← e.map_rst, ← e.map_rst, ← e.map_opair, e.mem_iff, hp, hp]
  refine and_congr_right fun _ => or_congr_right (or_congr_right (and_congr_right fun _ => and_congr_right fun ⟨h1, h2⟩ => ?_))
  rw [← e.map_trk hκ hT (crL_mem hc) h1, ← e.map_trk hκ hT (crR_mem hc) h2, ← e.map_app, ← e.map_app, e.subset_iff]

/-- **The type of a sequence is the same in models with the same reals.** -/
theorem map_typ (hR : e (Rl W) = Rl U) (hκ : IsOrd κ) (hT : IsTreeOn T κ) : e (typ T κ s) = typ (e T) (e κ) (e s) := by
  rw [typ, typ, e.map_sep (P' := fun c => TyC (e T) (e κ) (e s) c) fun c hc => e.tyC_iff hκ hT hc, hR]

theorem isTypeN_iff (hR : e (Rl W) = Rl U) (hκ : IsOrd κ) (hT : IsTreeOn T κ) : IsTypeN (e T) (e κ) (e m) (e C) ↔ IsTypeN T κ m C := by
  refine and_congr (by rw [← hR, e.subset_iff]) ?_
  rw [← hR, e.forall_mem]
  refine forall₂_congr fun z _ => ?_
  rw [← e.map_FinSeq, e.exists_mem]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  rw [← e.map_dom, e.eq_iff, ← e.map_omega, e.forall_mem]
  refine and_congr_right fun _ => forall₂_congr fun i _ => ?_
  rw [← e.map_typ hR hκ hT, ← e.map_row, e.mem_iff, e.mem_iff]

/-- **Being a type is absolute between models with the same reals.** -/
theorem isType_iff (hR : e (Rl W) = Rl U) (hκ : IsOrd κ) (hT : IsTreeOn T κ) : IsType (e T) (e κ) (e C) ↔ IsType T κ C := by
  rw [IsType, IsType, ← e.map_omega, e.exists_mem]
  exact exists_congr fun m => and_congr_right fun _ => e.isTypeN_iff hR hκ hT

end EndEmb

end TypesEmb

/-! ### The prewellorder of a type -/

section TypeRank

variable {T κ s p m v w x y : V}

/-- The code of the comparison of `v` and `w`. -/
noncomputable def cmT (v w : V) : V := mk (num 2) (jn v w)

@[defn] protected theorem DT.cmT {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => cmT (f c) (g c) := by unfold SetModel.cmT; prove_def

@[defnu] protected theorem UT.cmT {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => cmT (f A c) (g A c) := by
  unfold SetModel.cmT; prove_up

theorem cmT_mem (hv : v ∈ Rl V) (hw : w ∈ Rl V) : cmT v w ∈ Rl V := mk_mem (num_mem_omega 2) (jn_mem hv hw)

/-- The rank of `s ↾ k` over `x`, for `v = mk k x`. -/
noncomputable def rkS (T κ s v : V) : V := app (trk T κ (odd v)) (rst s (tg v))

@[defn] protected theorem DT.rkS {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DT fun c => rkS (f c) (g c) (h c) (k c) := by
  unfold SetModel.rkS; prove_def

theorem cmT_mem_typ (hv : v ∈ Rl V) (hw : w ∈ Rl V) : cmT v w ∈ typ T κ s ↔
    (tg v ⊆ dom s ∧ tg w ⊆ dom s) ∧ (odd v ∉ proj T κ ∧ odd w ∉ proj T κ) ∧ rkS T κ s v ⊆ rkS T κ s w := by
  have h1 : odd (cmT v w) = jn v w := odd_mk (num_mem_omega 2) (jn_mem hv hw)
  have h2 : tg (cmT v w) = num 2 := tg_mk (num_mem_omega 2) (jn_mem hv hw)
  have h3 : cnL (cmT v w) = tg v := by rw [cnL, h1, evn_jn hv hw]
  have h4 : crL (cmT v w) = odd v := by rw [crL, h1, evn_jn hv hw]
  have h5 : cnR (cmT v w) = tg w := by rw [cnR, h1, odd_jn hv hw]
  have h6 : crR (cmT v w) = odd w := by rw [crR, h1, odd_jn hv hw]
  rw [mem_typ, TyC, h2, h3, h4, h5, h6, num_eq_iff, num_eq_iff]
  simp only [cmT_mem hv hw, true_and]
  exact and_congr_right fun _ => ⟨fun h => (h.resolve_left (by decide)).resolve_left fun h => absurd h.1 (by decide), fun h => .inr (.inr h)⟩

/-- The domain of the prewellorder of `p`. -/
noncomputable def dmT (p : V) : V := sep (Rl V) fun v => cmT v v ∈ p

/-- The strict order of `p`. -/
noncomputable def ltT (p : V) : V := sep (prod (dmT p) (dmT p)) fun z => cmT (psnd z) (pfst z) ∉ p

/-- The rank function of the prewellorder of `p`. -/
noncomputable def rnT (p : V) : V := wrk (ltT p) (dmT p)

@[defn] protected theorem DT.dmT {f : (Fin n → V) → V} (hf : DT f) : DT fun c => dmT (f c) := by unfold SetModel.dmT; prove_def
@[defn] protected theorem DT.ltT {f : (Fin n → V) → V} (hf : DT f) : DT fun c => ltT (f c) := by unfold SetModel.ltT; prove_def
@[defn] protected theorem DT.rnT {f : (Fin n → V) → V} (hf : DT f) : DT fun c => rnT (f c) := by unfold SetModel.rnT; prove_def

theorem opair_mem_ltT : opair v w ∈ ltT p ↔ (v ∈ dmT p ∧ w ∈ dmT p) ∧ cmT w v ∉ p := by
  rw [ltT, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]

namespace IsTypeN

variable (h : IsTypeN T κ m p)

include h

/-- A type agrees with the type of a sequence on the comparisons between countably many reals. -/
theorem exists_cmp {z : V} (hz : z ∈ Rl V) : ∃ s, s ∈ FinSeq κ ∧ dom s = m ∧
    ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → (cmT (row i z) (row j z) ∈ p ↔ cmT (row i z) (row j z) ∈ typ T κ s) := by
  obtain ⟨s, hs, hsm, h1⟩ := h.exists_on (S := prod omega omega) omega_prod_leC (F := fun q => cmT (row (pfst q) z) (row (psnd q) z)) fun a ha => by
    obtain ⟨i, j, hi, hj, rfl⟩ := mem_prod.1 ha
    rw [pfst_opair, psnd_opair]; exact cmT_mem (row_mem hz hi) (row_mem hz hj)
  refine ⟨s, hs, hsm, fun i j hi hj => ?_⟩
  have := h1 _ (opair_mem_prod.2 ⟨hi, hj⟩)
  rwa [pfst_opair, psnd_opair] at this

/-- The same for three reals. -/
theorem exists_cmp₃ {a b c : V} (ha : a ∈ Rl V) (hb : b ∈ Rl V) (hc : c ∈ Rl V) : ∃ s, s ∈ FinSeq κ ∧ dom s = m ∧
    ∀ v w, (v = a ∨ v = b ∨ v = c) → (w = a ∨ w = b ∨ w = c) → (cmT v w ∈ p ↔ cmT v w ∈ typ T κ s) := by
  have h1 := jn_mem hc hc
  have h2 := jn_mem hb h1
  obtain ⟨s, hs, hsm, h3⟩ := h.exists_cmp (jn_mem ha h2)
  have r0 : row (num 0) (jn a (jn b (jn c c))) = a := row_empty_jn ha h2
  have r1 : row (num 1) (jn a (jn b (jn c c))) = b := (row_succ_jn ha h2 empty_mem_omega).trans (row_empty_jn hb h1)
  have r2 : row (num 2) (jn a (jn b (jn c c))) = c :=
    (row_succ_jn ha h2 (num_mem_omega 1)).trans ((row_succ_jn hb h1 empty_mem_omega).trans (row_empty_jn hc hc))
  have h4 : ∀ v, (v = a ∨ v = b ∨ v = c) → ∃ i, i ∈ (omega : V) ∧ row i (jn a (jn b (jn c c))) = v := by
    rintro v (rfl | rfl | rfl)
    · exact ⟨_, num_mem_omega 0, r0⟩
    · exact ⟨_, num_mem_omega 1, r1⟩
    · exact ⟨_, num_mem_omega 2, r2⟩
  refine ⟨s, hs, hsm, fun v w hv hw => ?_⟩
  obtain ⟨i, hi, rfl⟩ := h4 v hv
  obtain ⟨j, hj, rfl⟩ := h4 w hw
  exact h3 i j hi hj

theorem mem_dmT : v ∈ dmT p ↔ v ∈ Rl V ∧ tg v ⊆ m ∧ odd v ∉ proj T κ := by
  rw [dmT, mem_sep]
  refine and_congr_right fun hv => ?_
  obtain ⟨s, hs, hsm, h1⟩ := h.exists_cmp₃ hv hv hv
  rw [h1 v v (.inl rfl) (.inl rfl), cmT_mem_typ hv hv, hsm]
  exact ⟨fun h => ⟨h.1.1, h.2.1.1⟩, fun h => ⟨⟨h.1, h.1⟩, ⟨h.2, h.2⟩, Subset.refl _⟩⟩

/-- For elements of the domain the comparison is the one of the ranks. -/
theorem cmT_mem_typ_iff (hs : dom s = m) (hv : v ∈ dmT p) (hw : w ∈ dmT p) : cmT v w ∈ typ T κ s ↔ rkS T κ s v ⊆ rkS T κ s w := by
  obtain ⟨h1, h2, h3⟩ := h.mem_dmT.1 hv
  obtain ⟨h4, h5, h6⟩ := h.mem_dmT.1 hw
  rw [cmT_mem_typ h1 h4, hs]
  exact ⟨fun h => h.2.2, fun h => ⟨⟨h2, h5⟩, ⟨h3, h6⟩, h⟩⟩

variable (hκ : IsOrd κ) (hT : IsTreeOn T κ)

include hκ hT

theorem isOrd_rkS (hs : s ∈ FinSeq κ) (hv : v ∈ dmT p) (hd : dom s = m) : IsOrd (rkS T κ s v) := by
  obtain ⟨h1, h2, h3⟩ := h.mem_dmT.1 hv
  obtain ⟨h4, h5⟩ := mem_FinSeq_dom hs
  exact isOrd_trk hκ hT (odd_mem h1) h3 (mem_FinSeq.2 ⟨_, tg_mem h1, h5.rst (hd ▸ h2)⟩)

theorem cmT_total (hv : v ∈ dmT p) (hw : w ∈ dmT p) (h1 : cmT v w ∉ p) : cmT w v ∈ p := by
  obtain ⟨s, hs, hsm, h2⟩ := h.exists_cmp₃ (h.mem_dmT.1 hv).1 (h.mem_dmT.1 hw).1 (h.mem_dmT.1 hw).1
  rw [h2 _ _ (.inl rfl) (.inr (.inl rfl)), h.cmT_mem_typ_iff hsm hv hw] at h1
  rw [h2 _ _ (.inr (.inl rfl)) (.inl rfl), h.cmT_mem_typ_iff hsm hw hv]
  exact ((h.isOrd_rkS hκ hT hs hw hsm).mem_or_subset (h.isOrd_rkS hκ hT hs hv hsm)).elim (fun h3 => (h.isOrd_rkS hκ hT hs hv hsm).1 _ h3) fun h3 => (h1 h3).elim

omit hκ hT in
theorem cmT_trans {u : V} (hu : u ∈ dmT p) (hv : v ∈ dmT p) (hw : w ∈ dmT p) (h1 : cmT u v ∈ p) (h2 : cmT v w ∈ p) : cmT u w ∈ p := by
  obtain ⟨s, -, hsm, h3⟩ := h.exists_cmp₃ (h.mem_dmT.1 hu).1 (h.mem_dmT.1 hv).1 (h.mem_dmT.1 hw).1
  rw [h3 _ _ (.inl rfl) (.inr (.inl rfl)), h.cmT_mem_typ_iff hsm hu hv] at h1
  rw [h3 _ _ (.inr (.inl rfl)) (.inr (.inr rfl)), h.cmT_mem_typ_iff hsm hv hw] at h2
  rw [h3 _ _ (.inl rfl) (.inr (.inr rfl)), h.cmT_mem_typ_iff hsm hu hw]
  exact Subset.trans h1 h2

/-- With dependent choice for reals the order of a type is well-founded: a descending sequence would descend in the ranks of the initial segments of one sequence. -/
theorem isWfT_ltT (hD : DCon (Rl V)) : IsWfT (ltT p) (dmT p) := by
  refine ⟨fun x hx y hy z hz h1 h2 => opair_mem_ltT.2 ⟨⟨hx, hz⟩, fun h3 => ?_⟩, fun B hB ⟨x₀, hx₀⟩ => ?_⟩
  · have h4 := h.cmT_total hκ hT hz hy (opair_mem_ltT.1 h2).2
    exact (opair_mem_ltT.1 h1).2 (h.cmT_trans hy hz hx h4 h3)
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, -, h1⟩ := (hD.sub fun x hx => (h.mem_dmT.1 (hB x hx)).1).exists_seq (R := fun x y => opair y x ∈ ltT p) hx₀ hcon
  obtain ⟨z, hz, h2⟩ := exists_row (hf.isFn.isFunc (y := Rl V) fun k hk => (h.mem_dmT.1 (hB _ (hf.app_mem hk))).1)
  obtain ⟨s, hs, hsm, h3⟩ := h.exists_cmp hz
  refine not_descending (c := lam (dmT p) fun v => rkS T κ s v) (f := f) fun k hk => ?_
  have hk' := succ_mem_omega hk
  have h4 := hB _ (hf.app_mem hk)
  have h5 := hB _ (hf.app_mem hk')
  rw [app_lam h4, app_lam h5]
  have h6 := (opair_mem_ltT.1 (h1 k hk)).2
  rw [← h2 k hk, ← h2 _ hk', h3 k _ hk hk', h2 k hk, h2 _ hk', h.cmT_mem_typ_iff hsm h4 h5] at h6
  exact ((h.isOrd_rkS hκ hT hs h5 hsm).mem_or_subset (h.isOrd_rkS hκ hT hs h4 hsm)).resolve_right h6

variable (hD : DCon (Rl V))

include hD

theorem isOrd_rnT (hv : v ∈ dmT p) : IsOrd (app (rnT p) v) := (h.isWfT_ltT hκ hT hD).isOrd_wrk hv

/-- **The rank function of a type reflects its order.** -/
theorem rnT_mem_iff (hv : v ∈ dmT p) (hw : w ∈ dmT p) : app (rnT p) v ∈ app (rnT p) w ↔ cmT w v ∉ p := by
  have hwf := h.isWfT_ltT hκ hT hD
  refine ⟨fun h1 h2 => ?_, fun h1 => hwf.wrk_mem hw hv (opair_mem_ltT.2 ⟨⟨hv, hw⟩, h1⟩)⟩
  refine mem_irrefl _ (((hwf.mem_wrk hv).2 ?_ : app (rnT p) v ∈ app (rnT p) v))
  obtain ⟨u, hu, h3, h4⟩ := (hwf.mem_wrk hw).1 h1
  exact ⟨u, hu, opair_mem_ltT.2 ⟨⟨hu, hv⟩, fun h5 => (opair_mem_ltT.1 h3).2 (h.cmT_trans hw hv hu h2 h5)⟩, h4⟩

theorem rnT_subset_iff (hv : v ∈ dmT p) (hw : w ∈ dmT p) : app (rnT p) v ⊆ app (rnT p) w ↔ cmT v w ∈ p := by
  rw [← not_iff_not, ← h.rnT_mem_iff hκ hT hD hw hv]
  have h1 := h.isOrd_rnT hκ hT hD hv
  have h2 := h.isOrd_rnT hκ hT hD hw
  exact ⟨fun h3 => (h2.mem_or_subset h1).resolve_right h3, fun h3 h4 => mem_irrefl _ (h4 _ h3)⟩

theorem rnT_eq_iff (hv : v ∈ dmT p) (hw : w ∈ dmT p) : app (rnT p) v = app (rnT p) w ↔ cmT v w ∈ p ∧ cmT w v ∈ p := by
  rw [← h.rnT_subset_iff hκ hT hD hv hw, ← h.rnT_subset_iff hκ hT hD hw hv]
  exact ⟨fun h => ⟨h ▸ Subset.refl _, h ▸ Subset.refl _⟩, fun h => Subset.antisymm h.1 h.2⟩

end IsTypeN

/-- The code of the number `k`. -/
noncomputable def ncT (k : V) : V := cdT (num 0) k (cstR ∅) k (cstR ∅)

/-- The code of the initial segment of length `k` of the real `x`. -/
noncomputable def icT (k x : V) : V := cdT (num 1) k x k x

/-- The length of a type. -/
noncomputable def lenT (p : V) : V := sUnion (sep omega fun k => ncT k ∈ p)

/-- The function `x ↦` rank of `(x, len p)` on the reals outside the projection. -/
noncomputable def phT (T κ p : V) : V := lam (Rl V \ proj T κ) fun x => app (rnT p) (mk (lenT p) x)

@[defn] protected theorem DT.ncT {f : (Fin n → V) → V} (hf : DT f) : DT fun c => ncT (f c) := by unfold SetModel.ncT; prove_def
@[defn] protected theorem DT.icT {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => icT (f c) (g c) := by unfold SetModel.icT; prove_def
@[defn] protected theorem DT.lenT {f : (Fin n → V) → V} (hf : DT f) : DT fun c => lenT (f c) := by unfold SetModel.lenT; prove_def
@[defn] protected theorem DT.phT {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => phT (f c) (g c) (h c) := by
  unfold SetModel.phT; prove_def

theorem ncT_mem {k : V} (hk : k ∈ (omega : V)) : ncT k ∈ Rl V := cdT_mem (num_mem_omega 0) hk (cstR_mem empty_mem_omega) hk (cstR_mem empty_mem_omega)

theorem icT_mem {k : V} (hk : k ∈ (omega : V)) (hx : x ∈ Rl V) : icT k x ∈ Rl V := cdT_mem (num_mem_omega 1) hk hx hk hx

theorem ncT_mem_typ {k : V} (hk : k ∈ (omega : V)) : ncT k ∈ typ T κ s ↔ k ⊆ dom s := by
  have h0 : (cstR ∅ : V) ∈ Rl V := cstR_mem empty_mem_omega
  rw [mem_typ, TyC, ncT, tg_cdT (num_mem_omega 0) hk h0 hk h0, cnL_cdT (num_mem_omega 0) hk h0 hk h0, cnR_cdT (num_mem_omega 0) hk h0 hk h0]
  exact ⟨fun h => h.2.1.1, fun h => ⟨ncT_mem hk, ⟨h, h⟩, .inl rfl⟩⟩

theorem icT_mem_typ {k : V} (hk : k ∈ (omega : V)) (hx : x ∈ Rl V) : icT k x ∈ typ T κ s ↔ k ⊆ dom s ∧ opair (rst x k) (rst s k) ∈ T := by
  rw [mem_typ, TyC, icT, tg_cdT (num_mem_omega 1) hk hx hk hx, cnL_cdT (num_mem_omega 1) hk hx hk hx, cnR_cdT (num_mem_omega 1) hk hx hk hx,
    crL_cdT (num_mem_omega 1) hk hx hk hx, num_eq_iff, num_eq_iff, num_eq_iff]
  exact ⟨fun h => ⟨h.2.1.1, ((h.2.2.resolve_left (by decide)).resolve_right fun h => absurd h.1 (by decide)).2⟩,
    fun h => ⟨icT_mem hk hx, ⟨h.1, h.1⟩, .inr (.inl ⟨rfl, h.2⟩)⟩⟩

theorem IsTypeN.mem_iff (h : IsTypeN T κ m p) {c : V} (hc : c ∈ Rl V) : ∃ s, s ∈ FinSeq κ ∧ dom s = m ∧ (c ∈ p ↔ c ∈ typ T κ s) := by
  obtain ⟨s, hs, hsm, h1⟩ := h.exists_on (singleton_leC_omega c) (F := fun a => a) fun a ha => by rw [mem_upair, or_self] at ha; rwa [ha]
  exact ⟨s, hs, hsm, h1 c (by simp)⟩

theorem IsTypeN.ncT_mem_iff (h : IsTypeN T κ m p) {k : V} (hk : k ∈ (omega : V)) : ncT k ∈ p ↔ k ⊆ m := by
  obtain ⟨s, -, hsm, h1⟩ := h.mem_iff (ncT_mem hk)
  rw [h1, ncT_mem_typ hk, hsm]

theorem IsTypeN.lenT_eq (h : IsTypeN T κ m p) (hm : m ∈ (omega : V)) : lenT p = m := SetModel.ext fun z => by
  have h1 : ∀ k, k ∈ sep omega (fun k => ncT k ∈ p) ↔ k ∈ (omega : V) ∧ k ⊆ m := fun k => by
    rw [mem_sep]; exact and_congr_right fun hk => h.ncT_mem_iff hk
  rw [lenT, mem_sUnion]
  exact ⟨fun ⟨k, hk, hz⟩ => ((h1 k).1 hk).2 z hz, fun hz => ⟨m, (h1 m).2 ⟨hm, Subset.refl _⟩, hz⟩⟩

/-- The length of a type is determined by the type. -/
theorem IsTypeN.unique {m' : V} (h : IsTypeN T κ m p) (h' : IsTypeN T κ m' p) (hm : m ∈ (omega : V)) (hm' : m' ∈ (omega : V)) : m = m' :=
  (h.lenT_eq hm).symm.trans (h'.lenT_eq hm')

theorem IsTypeN.mk_mem_dmT (h : IsTypeN T κ m p) {k : V} (hk : k ∈ (omega : V)) (hkm : k ⊆ m) (hx : x ∈ Rl V) (hxp : x ∉ proj T κ) : mk k x ∈ dmT p :=
  h.mem_dmT.2 ⟨mk_mem hk hx, by rwa [tg_mk hk hx], by rwa [odd_mk hk hx]⟩

theorem app_phT (hx : x ∈ Rl V) (hxp : x ∉ proj T κ) : app (phT T κ p) x = app (rnT p) (mk (lenT p) x) :=
  app_lam (F := fun x => app (rnT p) (mk (lenT p) x)) (mem_sdiff.2 ⟨hx, hxp⟩)

end TypeRank

/-! ### Regular cardinals -/

section Regular

variable {κ α S : V}

/-- A definable function from a set that injects into an element of a regular cardinal is bounded. -/
theorem IsReg.exists_bound (hκ : IsReg κ) (hα : α ∈ κ) (hS : S ≼ᶜ α) {F : V → V} (hF : ∀ a, a ∈ S → F a ∈ κ)
    (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : ∃ β, β ∈ κ ∧ ∀ a, a ∈ S → F a ∈ β := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  obtain ⟨g, hg, hgi⟩ := hS
  obtain ⟨β₀, hβ₀⟩ := hκ.1.2.1
  obtain ⟨f, hf, h1⟩ := exists_fn_of_unique (R := fun ξ y => (∃ a, a ∈ S ∧ app g a = ξ ∧ y = F a) ∨ (¬ ∃ a, a ∈ S ∧ app g a = ξ) ∧ y = β₀) α (fun ξ _ => by
      by_cases h : ∃ a, a ∈ S ∧ app g a = ξ
      · obtain ⟨a, ha, h1⟩ := h; exact ⟨_, .inl ⟨a, ha, h1, rfl⟩⟩
      · exact ⟨β₀, .inr ⟨h, rfl⟩⟩) (by
      rintro ξ - y y' (⟨a, ha, h1, rfl⟩ | ⟨h1, rfl⟩) (⟨b, hb, h2, rfl⟩ | ⟨h2, rfl⟩)
      · rw [hgi a b ha hb (h1.trans h2.symm)]
      · exact (h2 ⟨a, ha, h1⟩).elim
      · exact (h1 ⟨b, hb, h2⟩).elim
      · rfl)
  obtain ⟨β, hβ, h2⟩ := hκ.2 α hα f (hf.isFunc fun ξ hξ => by
    rcases h1 ξ hξ with ⟨a, ha, -, h2⟩ | ⟨-, h2⟩
    · rw [h2]; exact hF a ha
    · rwa [h2])
  refine ⟨β, hβ, fun a ha => ?_⟩
  have h3 := hg.app_mem ha
  rcases h1 _ h3 with ⟨b, hb, h4, h5⟩ | ⟨h4, -⟩
  · rw [← hgi b a hb ha h4, ← h5]; exact h2 _ h3
  · exact (h4 ⟨a, ha, rfl⟩).elim

/-- Conditions indexed by a small set that hold for large elements of a regular cardinal hold together for a large element. -/
theorem IsReg.exists_uniform (hκ : IsReg κ) (hα : α ∈ κ) (hS : S ≼ᶜ α) {Q : V → V → Prop} (h : ∀ a, a ∈ S → ∃ δ, δ ∈ κ ∧ Q a δ)
    (hm : ∀ a, a ∈ S → ∀ δ δ', δ ⊆ δ' → Q a δ → Q a δ') (hd : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by prove_def) : ∃ δ, δ ∈ κ ∧ ∀ a, a ∈ S → Q a δ := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hd hf hg
  have h1 : ∀ a, a ∈ S → lst (fun δ => δ ∈ κ ∧ Q a δ) ∈ κ ∧ Q a (lst fun δ => δ ∈ κ ∧ Q a δ) := fun a ha => by
    obtain ⟨δ, hδ, h1⟩ := h a ha
    exact (lst_spec (P := fun δ => δ ∈ κ ∧ Q a δ) (hκ.1.1.mem hδ) ⟨hδ, h1⟩).2.1
  obtain ⟨β, hβ, h2⟩ := hκ.exists_bound hα hS (F := fun a => lst fun δ => δ ∈ κ ∧ Q a δ) fun a ha => (h1 a ha).1
  exact ⟨β, hβ, fun a ha => hm a ha _ _ ((hκ.1.1.mem hβ).1 _ (h2 a ha)) (h1 a ha).2⟩

/-- Closure points of a relation below an uncountable regular cardinal. -/
theorem IsReg.exists_closure {α₀ : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hα₀ : α₀ ∈ κ) {C : V → V → Prop} (h : ∀ β, β ∈ κ → ∃ β', β' ∈ κ ∧ C β β')
    (hd : DP fun c : Fin 2 → V => C (c 0) (c 1) := by prove_def) :
    ∃ γ, γ ∈ κ ∧ IsLim γ ∧ α₀ ∈ γ ∧ ∀ β, β ∈ γ → ∃ β₁, β₁ ∈ γ ∧ β ∈ β₁ ∧ ∃ β', β' ∈ γ ∧ C β₁ β' := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => C (f c) (g c) := fun hf hg => DP.comp₂ hd hf hg
  have h1 : ∀ β, β ∈ κ → lst (fun δ => δ ∈ κ ∧ C β δ) ∈ κ ∧ C β (lst fun δ => δ ∈ κ ∧ C β δ) := fun β hβ => by
    obtain ⟨δ, hδ, h1⟩ := h β hβ
    exact (lst_spec (P := fun δ => δ ∈ κ ∧ C β δ) (hκ.1.1.mem hδ) ⟨hδ, h1⟩).2.1
  obtain ⟨f, hf, hf0, hfs⟩ := exists_rec_omega (succ α₀) (T := fun _ r => succ (r ∪ lst fun δ => δ ∈ κ ∧ C r δ)) (by prove_def)
  have h2 : ∀ k, k ∈ (omega : V) → app f k ∈ κ := fun k hk => omega_induction (P := fun k => app f k ∈ κ) (by prove_def)
    (by rw [hf0]; exact hκ.1.2.2 _ hα₀) (fun k hk ih => by rw [hfs k hk]; exact hκ.1.2.2 _ (hκ.1.1.union_mem ih (h1 _ ih).1)) hk
  have h3 : ∀ k, k ∈ (omega : V) → app f k ∈ app f (succ k) ∧ lst (fun δ => δ ∈ κ ∧ C (app f k) δ) ∈ app f (succ k) := fun k hk => by
    have hu := hκ.1.1.mem (hκ.1.1.union_mem (h2 k hk) (h1 _ (h2 k hk)).1)
    rw [hfs k hk]
    exact ⟨((hκ.1.1.mem (h2 k hk)).mem_succ_iff hu).2 fun z hz => mem_union.2 (.inl hz),
      ((hκ.1.1.mem (h1 _ (h2 k hk)).1).mem_succ_iff hu).2 fun z hz => mem_union.2 (.inr hz)⟩
  obtain ⟨β, hβ, h4⟩ := hκ.2 omega hω f (hf.isFunc h2)
  have hβo := hκ.1.1.mem hβ
  have hm : ∀ z, z ∈ bigU omega (fun k => app f k) ↔ ∃ k, k ∈ (omega : V) ∧ z ∈ app f k := fun z => mem_bigU
  have hγo : IsOrd (bigU omega fun k => app f k) := isOrd_sUnion fun a ha => by
    obtain ⟨k, hk, rfl⟩ := (mem_repl).1 ha; exact hκ.1.1.mem (h2 k hk)
  have h5 : ∀ k, k ∈ (omega : V) → app f k ∈ bigU omega fun k => app f k := fun k hk => (hm _).2 ⟨_, succ_mem_omega hk, (h3 k hk).1⟩
  refine ⟨bigU omega fun k => app f k, hγo.mem_of_subset_of_mem hκ.1.1 (fun z hz => ?_) hβ, ⟨hγo, ⟨_, h5 _ empty_mem_omega⟩, fun a ha => ?_⟩,
    (hm _).2 ⟨∅, empty_mem_omega, by rw [hf0]; exact mem_succ.2 (.inr rfl)⟩, fun a ha => ?_⟩
  · obtain ⟨k, hk, h6⟩ := (hm z).1 hz
    exact hβo.1 _ (h4 k hk) z h6
  · obtain ⟨k, hk, h6⟩ := (hm a).1 ha
    have h7 := hκ.1.1.mem (h2 k hk)
    refine (hm _).2 ⟨_, succ_mem_omega hk, ((h7.mem h6).succ).mem_of_subset_of_mem (hκ.1.1.mem (h2 _ (succ_mem_omega hk))) (fun z hz => ?_) (h3 k hk).1⟩
    rcases mem_succ.1 hz with h8 | rfl
    · exact h7.1 _ h6 z h8
    · exact h6
  · obtain ⟨k, hk, h6⟩ := (hm a).1 ha
    exact ⟨_, h5 k hk, h6, _, (hm _).2 ⟨_, succ_mem_omega hk, (h3 k hk).2⟩, (h1 _ (h2 k hk)).2⟩

/-- A finite sequence of elements of a limit ordinal is a sequence of elements of a smaller ordinal. -/
theorem IsLim.exists_mem_FinSeq {s : V} (hα : IsLim α) (hs : s ∈ FinSeq α) : ∃ β, β ∈ α ∧ s ∈ FinSeq β := by
  obtain ⟨m, hm, h⟩ := mem_FinSeq.1 hs
  have h1 : ∀ k, k ∈ (omega : V) → k ⊆ m → ∃ β, β ∈ α ∧ ∀ i, i ∈ k → app s i ∈ β := fun k hk => by
    refine omega_induction (P := fun k => k ⊆ m → ∃ β, β ∈ α ∧ ∀ i, i ∈ k → app s i ∈ β) (by prove_def)
      (fun _ => ⟨_, hα.2.1.choose_spec, fun i hi => (notMem_empty i hi).elim⟩) (fun k hk ih hkm => ?_) hk
    obtain ⟨β, hβ, h1⟩ := ih fun z hz => hkm z (mem_succ.2 (.inl hz))
    have h2 := hα.2.2 _ (h.app_mem (hkm k (mem_succ.2 (.inr rfl))))
    refine ⟨β ∪ succ (app s k), hα.1.union_mem hβ h2, fun i hi => ?_⟩
    rcases mem_succ.1 hi with hi | rfl
    · exact mem_union.2 (.inl (h1 i hi))
    · exact mem_union.2 (.inr (mem_succ.2 (.inr rfl)))
  obtain ⟨β, hβ, h2⟩ := h1 m hm (Subset.refl _)
  exact ⟨β, hβ, mem_FinSeq.2 ⟨m, hm, h.isFn.isFunc h2⟩⟩

end Regular

/-! ### Initial parts of a tree -/

section Reflect

variable {T κ s γ x : V}

/-- The part of a tree with the sequences of elements of `γ`. -/
noncomputable def trT (T γ : V) : V := sep T fun z => psnd z ∈ FinSeq γ

@[defn] protected theorem DT.trT {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => trT (f c) (g c) := by unfold SetModel.trT; prove_def

@[defnu] protected theorem UT.trT {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => trT (f A c) (g A c) := by
  unfold SetModel.trT; prove_up

theorem opair_mem_trT {t : V} : opair s t ∈ trT T γ ↔ opair s t ∈ T ∧ t ∈ FinSeq γ := by rw [trT, mem_sep, psnd_opair]

theorem rst_mem_FinSeq_num {X t m : V} (ht : t ∈ FinSeq X) (hm : m ∈ (omega : V)) : rst t m ∈ FinSeq X := by
  obtain ⟨h1, h2⟩ := mem_FinSeq_dom ht
  rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega h1) with h | h
  · exact mem_FinSeq.2 ⟨m, hm, h2.rst ((isOrd_of_mem_omega h1).1 _ h)⟩
  · rwa [show rst t m = t from SetModel.ext fun p => by
      rw [mem_rst_iff]
      refine and_iff_left_of_imp fun hp => ?_
      obtain ⟨i, y, hi, -, rfl⟩ := mem_prod.1 (h2.1 p hp)
      exact ⟨i, h i hi, y, rfl⟩]

theorem isTreeOn_trT (hT : IsTreeOn T κ) : IsTreeOn (trT T γ) γ := by
  refine ⟨fun z hz => ?_, fun s t m h hm => ?_⟩
  · obtain ⟨h1, h2⟩ := (mem_sep).1 hz
    obtain ⟨m, hm, s, t, hs, ht, rfl⟩ := hT.1 z h1
    rw [psnd_opair] at h2
    have h3 := (mem_FinSeq_dom h2).2
    rw [ht.dom_eq] at h3
    exact ⟨m, hm, s, t, hs, h3, rfl⟩
  · obtain ⟨h1, h2⟩ := opair_mem_trT.1 h
    exact opair_mem_trT.2 ⟨hT.2 _ _ _ h1 hm, rst_mem_FinSeq_num h2 hm⟩

theorem proj_trT_subset (hγ : γ ⊆ κ) : proj (trT T γ) γ ⊆ proj T κ := fun x hx => by
  obtain ⟨h1, y, hy, h2⟩ := mem_proj.1 hx
  exact mem_proj.2 ⟨h1, y, hy.isFn.isFunc fun k hk => hγ _ (hy.app_mem hk), fun k hk => (opair_mem_trT.1 (h2 k hk)).1⟩

theorem opair_mem_trR_trT {r t : V} (hγ : γ ⊆ κ) : opair r t ∈ trR (trT T γ) γ x ↔ (r ∈ FinSeq γ ∧ t ∈ FinSeq γ) ∧ opair r t ∈ trR T κ x := by
  rw [opair_mem_trR, opair_mem_trR, opair_mem_trT]
  exact ⟨fun ⟨h, h1, h2, h3, _⟩ => ⟨h, ⟨FinSeq_mono hγ _ h.1, FinSeq_mono hγ _ h.2⟩, h1, h2, h3⟩, fun ⟨h, _, h1, h2, h3⟩ => ⟨h, h1, h2, h3, h.1⟩⟩

/-- `γ` is closed for the rows of `z`: it contains a branch over each row in the projection, and over the other rows every comparison `ρ_j(t') < ρ_i(t)` between sequences
of elements of `γ` is witnessed by an extension of `t` with elements in `γ`. -/
def IsClT (T κ z γ : V) : Prop := (∀ i, i ∈ (omega : V) → row i z ∈ proj T κ → row i z ∈ proj (trT T γ) γ) ∧
  ∀ i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → row i z ∉ proj T κ → row j z ∉ proj T κ → ∀ t, t ∈ FinSeq γ → ∀ t', t' ∈ FinSeq γ →
    app (trk T κ (row j z)) t' ∈ app (trk T κ (row i z)) t →
      ∃ r, r ∈ FinSeq γ ∧ opair r t ∈ trR T κ (row i z) ∧ app (trk T κ (row i z)) r = app (trk T κ (row j z)) t'

variable {z i j : V}

/-- Over a closed ordinal the ranks in the part of the tree are compared like the ranks in the whole tree. -/
theorem IsClT.trk_subset_iff (hcl : IsClT T κ z γ) (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hγ : γ ∈ κ) (hz : z ∈ Rl V) (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V))
    (hip : row i z ∉ proj T κ) (hjp : row j z ∉ proj T κ) {t t' : V} (ht : t ∈ FinSeq γ) (ht' : t' ∈ FinSeq γ) :
    app (trk (trT T γ) γ (row i z)) t ⊆ app (trk (trT T γ) γ (row j z)) t' ↔ app (trk T κ (row i z)) t ⊆ app (trk T κ (row j z)) t' := by
  have hγκ := hκ.1 _ hγ
  have hγo := hκ.mem hγ
  have hT' := isTreeOn_trT (γ := γ) hT
  have hp : ∀ i, row i z ∉ proj T κ → row i z ∉ proj (trT T γ) γ := fun i h h1 => h (proj_trT_subset hγκ _ h1)
  have hF := FinSeq_mono hγκ
  -- equal ranks remain equal
  have key : ∀ α i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → row i z ∉ proj T κ → row j z ∉ proj T κ → ∀ t, t ∈ FinSeq γ → ∀ t', t' ∈ FinSeq γ →
      app (trk T κ (row i z)) t = α → app (trk T κ (row j z)) t' = α → app (trk (trT T γ) γ (row i z)) t ⊆ app (trk (trT T γ) γ (row j z)) t' := fun α => by
    refine mem_induction (P := fun α => ∀ i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → row i z ∉ proj T κ → row j z ∉ proj T κ → ∀ t, t ∈ FinSeq γ → ∀ t', t' ∈ FinSeq γ →
      app (trk T κ (row i z)) t = α → app (trk T κ (row j z)) t' = α → app (trk (trT T γ) γ (row i z)) t ⊆ app (trk (trT T γ) γ (row j z)) t') (by prove_def)
      (fun α ih i hi j hj hip hjp t ht t' ht' h1 h2 a ha => ?_) α
    obtain ⟨r, hr, h3, rfl⟩ := (mem_trk hγo hT' (row_mem hz hi) (hp i hip) ht).1 ha
    have h4 := ((opair_mem_trR_trT hγκ).1 h3).2
    have h5 : app (trk T κ (row i z)) r ∈ α := h1 ▸ (mem_trk hκ hT (row_mem hz hi) hip (hF _ ht)).2 ⟨r, hF _ hr, h4, rfl⟩
    obtain ⟨r', hr', h6, h7⟩ := hcl.2 j hj i hi hjp hip t' ht' r hr (h2.symm ▸ h5)
    refine (mem_trk hγo hT' (row_mem hz hj) (hp j hjp) ht').2 ⟨r', hr', (opair_mem_trR_trT hγκ).2 ⟨⟨hr', ht'⟩, h6⟩, ?_⟩
    exact Subset.antisymm (ih _ h5 i hi j hj hip hjp r hr r' hr' rfl h7) (ih _ h5 j hj i hi hjp hip r' hr' r hr h7 rfl)
  have key' : ∀ {i j t t'}, i ∈ (omega : V) → j ∈ (omega : V) → row i z ∉ proj T κ → row j z ∉ proj T κ → t ∈ FinSeq γ → t' ∈ FinSeq γ →
      app (trk T κ (row j z)) t' ∈ app (trk T κ (row i z)) t → app (trk (trT T γ) γ (row j z)) t' ∈ app (trk (trT T γ) γ (row i z)) t := fun {i j t t'} hi hj hip hjp ht ht' h => by
    obtain ⟨r, hr, h1, h2⟩ := hcl.2 i hi j hj hip hjp t ht t' ht' h
    exact (mem_trk hγo hT' (row_mem hz hi) (hp i hip) ht).2 ⟨r, hr, (opair_mem_trR_trT hγκ).2 ⟨⟨hr, ht⟩, h1⟩,
      Subset.antisymm (key _ j hj i hi hjp hip t' ht' r hr rfl h2) (key _ i hi j hj hip hjp r hr t' ht' h2 rfl)⟩
  have o1 := isOrd_trk hκ hT (row_mem hz hi) hip (hF _ ht)
  have o2 := isOrd_trk hκ hT (row_mem hz hj) hjp (hF _ ht')
  have o3 := isOrd_trk hγo hT' (row_mem hz hj) (hp j hjp) ht'
  constructor
  · intro h
    refine (o2.mem_or_subset o1).resolve_left fun h1 => ?_
    exact mem_irrefl _ (h _ (key' hi hj hip hjp ht ht' h1))
  · intro h
    rcases (o1.subset_iff o2).1 h with h1 | h1
    · exact o3.1 _ (key' hj hi hjp hip ht' ht h1)
    · exact key _ i hi j hj hip hjp t ht t' ht' h1 rfl

/-- **Closed ordinals exist** below an uncountable regular cardinal. -/
theorem exists_isClT {α₀ : V} (hκ : IsReg κ) (hω : omega ∈ κ) (hT : IsTreeOn T κ) (hz : z ∈ Rl V) (hα₀ : α₀ ∈ κ) :
    ∃ γ, γ ∈ κ ∧ IsLim γ ∧ α₀ ∈ γ ∧ IsClT T κ z γ := by
  have hκo := hκ.1.1
  -- a bound for the branches
  obtain ⟨δ₀, hδ₀, h1⟩ := hκ.exists_uniform (S := omega) hω (.refl _) (Q := fun i δ => row i z ∈ proj T κ → ∃ y, IsFunc y omega δ ∧ ∀ k, k ∈ (omega : V) → opair (rst (row i z) k) (rst y k) ∈ T)
    (fun i _ => by
      by_cases h : row i z ∈ proj T κ
      · obtain ⟨-, y, hy, h2⟩ := mem_proj.1 h
        obtain ⟨β, hβ, h3⟩ := hκ.2 omega hω y hy
        exact ⟨β, hβ, fun _ => ⟨y, hy.isFn.isFunc h3, h2⟩⟩
      · exact ⟨_, hω, fun h1 => (h h1).elim⟩)
    fun i _ δ δ' hδ h h1 => by
      obtain ⟨y, hy, h2⟩ := h h1
      exact ⟨y, hy.isFn.isFunc fun k hk => hδ _ (hy.app_mem hk), h2⟩
  -- one step for the comparisons
  have h2 : ∀ β, β ∈ κ → ∃ δ, δ ∈ κ ∧ ∀ i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → row i z ∉ proj T κ → row j z ∉ proj T κ → ∀ t, t ∈ FinSeq β → ∀ t', t' ∈ FinSeq β →
      app (trk T κ (row j z)) t' ∈ app (trk T κ (row i z)) t →
        ∃ r, r ∈ FinSeq δ ∧ opair r t ∈ trR T κ (row i z) ∧ app (trk T κ (row i z)) r = app (trk T κ (row j z)) t' := fun β hβ => by
    have hβ' := hκo.union_mem hβ hω
    have hF : FinSeq β ≼ᶜ β ∪ omega := (leC_of_subset (FinSeq_mono fun z hz => mem_union.2 (.inl hz))).trans
      (FinSeq_leC_ord (hκo.mem hβ') fun z hz => mem_union.2 (.inr hz))
    refine hκ.exists_uniform (S := omega) hω (.refl _) (Q := fun i δ => ∀ j, j ∈ (omega : V) → row i z ∉ proj T κ → row j z ∉ proj T κ → ∀ t, t ∈ FinSeq β → ∀ t', t' ∈ FinSeq β →
      app (trk T κ (row j z)) t' ∈ app (trk T κ (row i z)) t →
        ∃ r, r ∈ FinSeq δ ∧ opair r t ∈ trR T κ (row i z) ∧ app (trk T κ (row i z)) r = app (trk T κ (row j z)) t') (fun i hi => ?_)
      fun i _ δ δ' hδ h j hj hip hjp t ht t' ht' h1 => let ⟨r, hr, h2⟩ := h j hj hip hjp t ht t' ht' h1; ⟨r, FinSeq_mono hδ _ hr, h2⟩
    refine hκ.exists_uniform (S := omega) hω (.refl _) (Q := fun j δ => row i z ∉ proj T κ → row j z ∉ proj T κ → ∀ t, t ∈ FinSeq β → ∀ t', t' ∈ FinSeq β →
      app (trk T κ (row j z)) t' ∈ app (trk T κ (row i z)) t →
        ∃ r, r ∈ FinSeq δ ∧ opair r t ∈ trR T κ (row i z) ∧ app (trk T κ (row i z)) r = app (trk T κ (row j z)) t') (fun j hj => ?_)
      fun j _ δ δ' hδ h hip hjp t ht t' ht' h1 => let ⟨r, hr, h2⟩ := h hip hjp t ht t' ht' h1; ⟨r, FinSeq_mono hδ _ hr, h2⟩
    by_cases hip : row i z ∈ proj T κ
    · exact ⟨_, hω, fun h => (h hip).elim⟩
    by_cases hjp : row j z ∈ proj T κ
    · exact ⟨_, hω, fun _ h => (h hjp).elim⟩
    suffices h : ∃ δ, δ ∈ κ ∧ ∀ t, t ∈ FinSeq β → ∀ t', t' ∈ FinSeq β → app (trk T κ (row j z)) t' ∈ app (trk T κ (row i z)) t →
        ∃ r, r ∈ FinSeq δ ∧ opair r t ∈ trR T κ (row i z) ∧ app (trk T κ (row i z)) r = app (trk T κ (row j z)) t' from
      let ⟨δ, hδ, h⟩ := h; ⟨δ, hδ, fun _ _ => h⟩
    refine hκ.exists_uniform (S := FinSeq β) hβ' hF (Q := fun t δ => ∀ t', t' ∈ FinSeq β → app (trk T κ (row j z)) t' ∈ app (trk T κ (row i z)) t →
        ∃ r, r ∈ FinSeq δ ∧ opair r t ∈ trR T κ (row i z) ∧ app (trk T κ (row i z)) r = app (trk T κ (row j z)) t') (fun t ht => ?_)
      fun t _ δ δ' hδ h t' ht' h1 => let ⟨r, hr, h2⟩ := h t' ht' h1; ⟨r, FinSeq_mono hδ _ hr, h2⟩
    refine hκ.exists_uniform (S := FinSeq β) hβ' hF (Q := fun t' δ => app (trk T κ (row j z)) t' ∈ app (trk T κ (row i z)) t →
        ∃ r, r ∈ FinSeq δ ∧ opair r t ∈ trR T κ (row i z) ∧ app (trk T κ (row i z)) r = app (trk T κ (row j z)) t') (fun t' _ => ?_)
      fun t' _ δ δ' hδ h h1 => let ⟨r, hr, h2⟩ := h h1; ⟨r, FinSeq_mono hδ _ hr, h2⟩
    by_cases h : app (trk T κ (row j z)) t' ∈ app (trk T κ (row i z)) t
    · obtain ⟨r, hr, h3, h4⟩ := (mem_trk hκo hT (row_mem hz hi) hip (FinSeq_mono (hκo.1 _ hβ) _ ht)).1 h
      obtain ⟨δ, hδ, h5⟩ := hκ.1.exists_mem_FinSeq hr
      exact ⟨δ, hδ, fun _ => ⟨r, h5, h3, h4.symm⟩⟩
    · exact ⟨_, hω, fun h1 => (h h1).elim⟩
  obtain ⟨γ, hγ, hlim, hγ₀, h3⟩ := hκ.exists_closure hω (hκo.union_mem hα₀ hδ₀) h2
  have hγo := hlim.1
  have hsub : α₀ ∪ δ₀ ⊆ γ := hγo.1 _ hγ₀
  refine ⟨γ, hγ, hlim, (hκo.mem hα₀).mem_of_subset_of_mem hγo (fun z hz => mem_union.2 (.inl hz)) hγ₀, fun i hi h4 => ?_, fun i hi j hj hip hjp t ht t' ht' h4 => ?_⟩
  · obtain ⟨y, hy, h5⟩ := h1 i hi h4
    have hy' : IsFunc y omega γ := hy.isFn.isFunc fun k hk => hsub _ (mem_union.2 (.inr (hy.app_mem hk)))
    exact mem_proj.2 ⟨(mem_proj.1 h4).1, y, hy', fun k hk => opair_mem_trT.2 ⟨h5 k hk, hy'.rst_mem_FinSeq hk⟩⟩
  · obtain ⟨β, hβ, h5⟩ := hlim.exists_mem_FinSeq ht
    obtain ⟨β', hβ', h5'⟩ := hlim.exists_mem_FinSeq ht'
    obtain ⟨β₁, hβ₁, h6, δ, hδ, h7⟩ := h3 _ (hγo.union_mem hβ hβ')
    have h8 := (hγo.mem hβ₁).1 _ h6
    obtain ⟨r, hr, h9⟩ := h7 i hi j hj hip hjp t (FinSeq_mono (fun z hz => h8 z (mem_union.2 (.inl hz))) _ h5) t' (FinSeq_mono (fun z hz => h8 z (mem_union.2 (.inr hz))) _ h5') h4
    exact ⟨r, FinSeq_mono (hγo.1 _ hδ) _ hr, h9⟩

/-- The types over a closed ordinal agree on the codes whose reals are rows of `z`. -/
theorem IsClT.mem_typ_iff (hcl : IsClT T κ z γ) (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hγ : γ ∈ κ) (hz : z ∈ Rl V) (hs : s ∈ FinSeq γ) {c : V} (hc : c ∈ Rl V)
    (h1 : ∃ i, i ∈ (omega : V) ∧ row i z = crL c) (h2 : ∃ j, j ∈ (omega : V) ∧ row j z = crR c) : c ∈ typ (trT T γ) γ s ↔ c ∈ typ T κ s := by
  obtain ⟨i, hi, h1⟩ := h1
  obtain ⟨j, hj, h2⟩ := h2
  have hp : ∀ i, i ∈ (omega : V) → (row i z ∈ proj (trT T γ) γ ↔ row i z ∈ proj T κ) := fun i hi => ⟨fun h => proj_trT_subset (hκ.1 _ hγ) _ h, hcl.1 i hi⟩
  rw [mem_typ, mem_typ, TyC, TyC, ← h1, ← h2, hp i hi, hp j hj, opair_mem_trT, and_iff_left (rst_mem_FinSeq_num hs (cnL_mem hc))]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr_right (or_congr_right (and_congr_right fun _ => and_congr_right fun ⟨h3, h4⟩ => ?_))
  exact hcl.trk_subset_iff hκ hT hγ hz hi hj h3 h4 (rst_mem_FinSeq_num hs (cnL_mem hc)) (rst_mem_FinSeq_num hs (cnR_mem hc))

/-- **Types are types over initial parts of the tree** (`κ` regular and uncountable): on the rows of a real, the type of `s` agrees with the type of `s` over `T ↾ γ` for some
`γ < κ`. -/
theorem exists_typ_trT (hκ : IsReg κ) (hω : omega ∈ κ) (hT : IsTreeOn T κ) (hs : s ∈ FinSeq κ) (hz : z ∈ Rl V) :
    ∃ γ, γ ∈ κ ∧ s ∈ FinSeq γ ∧ ∀ i, i ∈ (omega : V) → (row i z ∈ typ (trT T γ) γ s ↔ row i z ∈ typ T κ s) := by
  -- the reals of the codes
  obtain ⟨w, hw, h1⟩ := exists_row (f := lam omega fun i => crL (row i z)) ((isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact crL_mem (row_mem hz hi))
  obtain ⟨w', hw', h1'⟩ := exists_row (f := lam omega fun i => crR (row i z)) ((isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact crR_mem (row_mem hz hi))
  obtain ⟨u, hu, h2⟩ := exists_enum_omega (cstR ∅) (union_leC_omega (repl_leC_of_leC_ord isOrd_omega (.refl omega) (F := fun i => row i w))
    (repl_leC_of_leC_ord isOrd_omega (.refl omega) (F := fun i => row i w')))
  obtain ⟨v, hv, h3⟩ := exists_row (hu.isFunc (y := Rl V) fun k hk => by
    rcases h2.1 k hk with h4 | h4
    · rcases mem_union.1 h4 with h5 | h5 <;> obtain ⟨i, hi, h6⟩ := (mem_repl).1 h5
      · rw [h6]; exact row_mem hw hi
      · rw [h6]; exact row_mem hw' hi
    · rw [h4]; exact cstR_mem empty_mem_omega)
  obtain ⟨α₀, hα₀, h4⟩ := hκ.1.exists_mem_FinSeq hs
  obtain ⟨γ, hγ, hlim, hγ₀, hcl⟩ := exists_isClT hκ hω hT hv hα₀
  have hsγ := FinSeq_mono (hlim.1.1 _ hγ₀) _ h4
  refine ⟨γ, hγ, hsγ, fun i hi => hcl.mem_typ_iff hκ.1.1 hT hγ hv hsγ (row_mem hz hi) ?_ ?_⟩
  · obtain ⟨k, hk, h5⟩ := h2.2 (row i w) (mem_union.2 (.inl ((mem_repl).2 ⟨i, hi, rfl⟩)))
    exact ⟨k, hk, by rw [h3 k hk, h5, h1 i hi, app_lam hi]⟩
  · obtain ⟨k, hk, h5⟩ := h2.2 (row i w') (mem_union.2 (.inr ((mem_repl).2 ⟨i, hi, rfl⟩)))
    exact ⟨k, hk, by rw [h3 k hk, h5, h1' i hi, app_lam hi]⟩

/-- A type agrees on the rows of a real with the type of a sequence over an initial part of the tree. -/
theorem IsType.exists_trT {C : V} (h : IsType T κ C) (hκ : IsReg κ) (hω : omega ∈ κ) (hT : IsTreeOn T κ) (hz : z ∈ Rl V) :
    ∃ γ, γ ∈ κ ∧ ∃ s, s ∈ FinSeq γ ∧ ∀ i, i ∈ (omega : V) → (row i z ∈ C ↔ row i z ∈ typ (trT T γ) γ s) := by
  obtain ⟨m, -, h⟩ := h
  obtain ⟨s, hs, -, h1⟩ := h.2 z hz
  obtain ⟨γ, hγ, hsγ, h2⟩ := exists_typ_trT hκ hω hT hs hz
  exact ⟨γ, hγ, s, hsγ, fun i hi => (h1 i hi).trans (h2 i hi).symm⟩

end Reflect

end SetModel
