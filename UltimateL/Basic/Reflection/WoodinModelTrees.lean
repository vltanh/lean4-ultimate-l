module

public import UltimateL.Basic.HODWoodin.ConeInaccessible
public import UltimateL.Basic.HODWoodin.WoodinModel
public import UltimateL.Basic.Suslin.GoodTreeDefs
public import UltimateL.Basic.Determinacy.ScaleUniformization
public import UltimateL.Basic.UniversallyBaire.InitialTrees
public import UltimateL.Basic.Forcing.SymmetricChain
public import UltimateL.Basic.StationaryTower.HullPair

/-!
# Trees in the model with infinitely many Woodin cardinals

Let `N` and `W` be submodels of `U`, with end embeddings `e : N → U` and `i : W → U`, and let `l` be a limit ordinal of `N` such that the levels `V_ξ` of `N`, `ξ < l`, are countable sets of `W`
(`CtblLevels e i l`). The model `N` of a `WoodinModel` over `V` has this property, with `W = V` and `U` the extension of `V` (`WoodinModel.ctblLevels`). The ordinal `l` can be singular in `N`.

* For each forcing notion of `N` in `V_l` there are filters in `W` that are generic over `N` (`CtblLevels.exists_generic`), and the reals of the extension of `N` by such a filter are reals of `W`
  (`CtblLevels.exists_real_of_inExt`; `CtblLevels.exists_eq_of_inExt` for the subsets of a set in `V_l`).
* Trees of `N` with disjoint projections that cover the reals of `W` complement each other in the extensions of `N` by the forcing notions in `V_l` (`CtblLevels.isCompl`, `WoodinModel.isCompl`).
* `IsTrace e i C' C`: the set `C'` of `N` consists of the reals of `N` in the set `C` of `W`. A scale on `E` coded by `C` in `W` gives a scale in `N` on the trace of `E` (`ScaleOn.of_isTrace`).
* Let `T` be a good tree of `V` that belongs to the model `N` of a `WoodinModel`, and `X` its projection in `N`. In `N` there are norms for the relations given by `X`
  (`WoodinModel.exists_isGTNorms`), and for `x ∈ X` the section of `X` at `⟨e₂, x⟩` codes a scale on the set of the reals `z` with `x ≤₀ z` (`WoodinModel.scaleOn`). The first norm in `N` need
  not be onto the ordinal of the tree, because `N` can have fewer reals than `V`.
* `Generic.isInacc_submodel`, `WoodinModel.isInacc`: let `W` be a submodel of a model `V` of ZFC, and `μ` inaccessible in `V`. Then `μ` is inaccessible in every submodel of a generic
  extension `W[G]` that satisfies ZFC, if the forcing notion belongs to `V_μ`. A function of `W[G]` from `α` to `μ` has its values among those of a function
  of `W` on `α × ℙ` (`Generic.exists_cover`), and an injection of `μ` into the power set of `α` in `W[G]` gives one of `μ` into the power set of `α × ℙ` in `W`.

## References

* J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Generic filters for countable forcing notions -/

section Countable

variable {V : Type u} [L.Structure V] [IsZF V]

/-- For a countable forcing notion and countably many dense sets there is a generic filter that contains a given condition. -/
theorem exists_genIn {P R 𝒟 q : V} (hP : IsPoset P R) (hPc : P ≼ᶜ omega) (hD : 𝒟 ≼ᶜ omega) (hq : q ∈ P) : ∃ s, q ∈ s ∧ GenIn P R 𝒟 s := by
  obtain ⟨f, -, hf, hf'⟩ := exists_enum_omega ∅ hD
  obtain ⟨g, hg, hg0, hg1⟩ := exists_dc_of_leC_ord isOrd_omega hPc (s₀ := q)
    (R := fun n x y => Le P R y x ∧ ((∃ z, z ∈ app f n ∧ Le P R z x) → ∃ z, z ∈ app f n ∧ Le P R y z)) (by prove_def) hq fun n _ x hx => by
      by_cases h : ∃ z, z ∈ app f n ∧ Le P R z x
      · obtain ⟨z, hz, h1⟩ := h
        exact ⟨z, h1.1, h1, fun _ => ⟨z, hz, hP.refl h1.1⟩⟩
      · exact ⟨x, hx, hP.refl hx, fun h' => (h h').elim⟩
  have hle : ∀ {n m : V}, n ∈ (omega : V) → m ∈ (omega : V) → n ⊆ m → Le P R (app g m) (app g n) := fun hn hm h => le_of_desc hP (fun n hn => (hg1 n hn).1) hn hm h
  have hs : ∀ p, p ∈ sep P (fun p => ∃ n, n ∈ (omega : V) ∧ Le P R (app g n) p) ↔ p ∈ P ∧ ∃ n, n ∈ (omega : V) ∧ Le P R (app g n) p := fun p => mem_sep
  refine ⟨sep P fun p => ∃ n, n ∈ (omega : V) ∧ Le P R (app g n) p, (hs _).2 ⟨hq, ∅, empty_mem_omega, by rw [hg0]; exact hP.refl hq⟩, fun p hp => ((hs p).1 hp).1,
    fun p hp q hpq => ?_, fun p hp q hq => ?_, fun D hD hd => ?_⟩
  · obtain ⟨-, n, hn, h1⟩ := (hs p).1 hp
    exact (hs q).2 ⟨hpq.2.1, n, hn, hP.trans h1 hpq⟩
  · obtain ⟨-, n, hn, h1⟩ := (hs p).1 hp
    obtain ⟨-, m, hm, h2⟩ := (hs q).1 hq
    rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hm) with h | h
    · have h3 := hle hn hm ((isOrd_of_mem_omega hm).1 _ h)
      exact ⟨app g m, (hs _).2 ⟨h2.1, m, hm, hP.refl h2.1⟩, hP.trans h3 h1, h2⟩
    · have h3 := hle hm hn h
      exact ⟨app g n, (hs _).2 ⟨h1.1, n, hn, hP.refl h1.1⟩, h1, hP.trans h3 h2⟩
  · obtain ⟨n, hn, rfl⟩ := hf' D hD
    obtain ⟨d, h1, h2⟩ := hd (app g n) (hg.app_mem hn)
    obtain ⟨z, h3, h4⟩ := (hg1 n hn).2 ⟨d, h1, h2⟩
    exact ⟨z, h3, (hs z).2 ⟨h4.2.1, succ n, succ_mem_omega hn, h4⟩⟩

end Countable

variable {N W U : Type u} [L.Structure N] [L.Structure W] [L.Structure U] [IsZF N] [IsZF W] [IsZF U]

theorem EndEmb.genIn {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (i : EndEmb W U) {P R 𝒟 s : W} (h : GenIn P R 𝒟 s) :
    GenIn (i P) (i R) (i 𝒟) (i s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨i.forall_mem.2 fun p hp => i.mem_iff.2 (h1 p hp), i.forall_mem.2 fun p hp q hq => ?_, i.forall_mem.2 fun p hp => i.forall_mem.2 fun q hq => ?_,
    i.forall_mem.2 fun D hD hd => ?_⟩
  · obtain ⟨q, -, rfl⟩ := i.mem_map.1 hq.2.1
    exact i.mem_iff.2 (h2 p hp q (i.le_iff.1 hq))
  · obtain ⟨r, hr, h5, h6⟩ := h3 p hp q hq
    exact ⟨i r, i.mem_iff.2 hr, i.le_iff.2 h5, i.le_iff.2 h6⟩
  · obtain ⟨d, h5, h6⟩ := h4 D hD fun p hp => by
      obtain ⟨d, hd', h5⟩ := hd (i p) (i.mem_iff.2 hp)
      obtain ⟨d, -, rfl⟩ := i.mem_map.1 h5.1
      exact ⟨d, i.mem_iff.1 hd', i.le_iff.1 h5⟩
    exact ⟨i d, i.mem_iff.2 h5, i.mem_iff.2 h6⟩

/-- `N` and `W` are submodels of `U`, and the levels of the cumulative hierarchy of `N` below the limit ordinal `l` of `N` are countable sets of `W`. -/
structure CtblLevels (e : EndEmb N U) (i : EndEmb W U) (l : N) : Prop where
  isLim : IsLim l
  omega_mem : omega ∈ l
  level : ∀ ξ, ξ ∈ l → ∃ R : W, R ≼ᶜ omega ∧ i R = e (Vs ξ)

namespace CtblLevels

variable {e : EndEmb N U} {i : EndEmb W U} {l : N} (h : CtblLevels e i l)

include h

omit [IsZF U] in
/-- The sets in `V_l` of `N` are countable sets of `W`. -/
theorem exists_eq {x : N} (hx : x ∈ Vs l) : ∃ y : W, y ≼ᶜ omega ∧ i y = e x := by
  obtain ⟨ξ, hξ, h1⟩ := mem_Vs'.1 hx
  obtain ⟨R, hR, h2⟩ := h.level ξ hξ
  obtain ⟨R', -, h3⟩ := h.level _ (h.isLim.2.2 ξ hξ)
  have h4 : e x ∈ i R' := by rw [h3, e.mem_iff, Vs_succ (h.isLim.1.mem hξ)]; exact mem_power.2 h1
  obtain ⟨y, -, h5⟩ := i.mem_map.1 h4
  refine ⟨y, (leC_of_subset ?_).trans hR, h5.symm⟩
  rw [← i.subset_iff, ← h5, h2, e.subset_iff]; exact h1

omit [IsZF U] in
theorem Rl_mem : Rl N ∈ Vs l := by
  have h1 := prod_mem_Vs h.isLim (ord_mem_Vs h.isLim h.omega_mem) (ord_mem_Vs h.isLim h.omega_mem)
  exact isTrans_mem_Vs h.isLim (fun x hx => mem_power.2 (mem_Rl.1 hx).1) (power_mem_Vs h.isLim h1)

/-- The reals of `N` are reals of `W`. -/
theorem exists_real {x : N} (hx : x ∈ Rl N) : ∃ z, z ∈ Rl W ∧ i z = e x := by
  obtain ⟨z, -, h1⟩ := h.exists_eq ((isTrans_Vs h.isLim.1) _ h.Rl_mem _ hx)
  exact ⟨z, i.mem_Rl_iff.1 (h1 ▸ e.mem_Rl_iff.2 hx), h1⟩

/-- For each forcing notion of `N` in `V_l` there are filters in `W` that are generic over `N`. -/
theorem exists_generic {ℚ : ForcingNotion N} (hQ : ℚ.P ∈ Vs l) {q : N} (hq : q ∈ ℚ.P) : ∃ (k : Generic ℚ) (s : W), q ∈ k ∧ IsImg e k (i s) := by
  have hr : ∀ a b, Le ℚ.P (sep (prod ℚ.P ℚ.P) fun z => z ∈ ℚ.R) a b ↔ Le ℚ.P ℚ.R a b := fun a b => by
    unfold Le; rw [mem_sep, opair_mem_prod]; tauto
  have hrV : sep (prod ℚ.P ℚ.P) (fun z => z ∈ ℚ.R) ∈ Vs l := isTrans_mem_Vs h.isLim (fun z hz => ((mem_sep).1 hz).1) (prod_mem_Vs h.isLim hQ hQ)
  generalize sep (prod ℚ.P ℚ.P) (fun z => z ∈ ℚ.R) = r at hr hrV
  have hP : IsPoset ℚ.P r := by
    unfold IsPoset; simp only [hr]; exact ℚ.isPoset
  obtain ⟨P', hP'c, hP'⟩ := h.exists_eq hQ
  obtain ⟨r', -, hr'⟩ := h.exists_eq hrV
  obtain ⟨D', hD'c, hD'⟩ := h.exists_eq (power_mem_Vs h.isLim hQ)
  have h1 : IsPoset P' r' := i.isPoset_iff.1 (by rw [hP', hr']; exact e.isPoset_iff.2 hP)
  obtain ⟨q', hq', hqe⟩ := i.mem_map.1 (hP' ▸ e.mem_iff.2 hq : e q ∈ i P')
  obtain ⟨s, hs, h2⟩ := exists_genIn h1 hP'c hD'c hq'
  have h3 := i.genIn h2
  rw [hP', hr', hD'] at h3
  have hr2 : ∀ a b, Le (e ℚ.P) (e r) a b ↔ Le (e ℚ.P) (e ℚ.R) a b := fun a b => by
    constructor
    · intro h4
      obtain ⟨a, -, rfl⟩ := e.mem_map.1 h4.1
      obtain ⟨b, -, rfl⟩ := e.mem_map.1 h4.2.1
      exact e.le_iff.2 ((hr a b).1 (e.le_iff.1 h4))
    · intro h4
      obtain ⟨a, -, rfl⟩ := e.mem_map.1 h4.1
      obtain ⟨b, -, rfl⟩ := e.mem_map.1 h4.2.1
      exact e.le_iff.2 ((hr a b).2 (e.le_iff.1 h4))
  unfold GenIn at h3
  simp only [hr2] at h3
  obtain ⟨k, hk⟩ := e.genIn_iff.1 (show GenIn (e ℚ.P) (e ℚ.R) (e (power ℚ.P)) (i s) from h3)
  refine ⟨k, s, ?_, hk⟩
  obtain ⟨q₁, h4, h5⟩ := (hk _).1 (hqe ▸ i.mem_iff.2 hs : e q ∈ i s)
  rwa [e.eq_iff.1 h5]

/-- The subsets of a set in `V_l` of `N` in an extension of `N` by a filter in `W` belong to `W`, for forcing notions in `V_l`. -/
theorem exists_eq_of_inExt {ℚ : ForcingNotion N} (hQ : ℚ.P ∈ Vs l) {k : Generic ℚ} {s : W} (hs : IsImg e k (i s)) {A : N} (hA : A ∈ Vs l) {y : U} (hy : y ⊆ e A)
    (h1 : InExt e (i s) y) : ∃ y', y = i y' := by
  obtain ⟨t, ht, rfl⟩ := hs.exists_selN h1 hy
  obtain ⟨t', -, h3⟩ := h.exists_eq (isTrans_mem_Vs h.isLim (mem_power.1 ht) (prod_mem_Vs h.isLim hA hQ))
  exact ⟨ev s (selN t'), by rw [i.map_ev, i.map_selN, h3]⟩

/-- The reals of an extension of `N` by a filter in `W` belong to `W`, for forcing notions in `V_l`. -/
theorem exists_real_of_inExt {ℚ : ForcingNotion N} (hQ : ℚ.P ∈ Vs l) {k : Generic ℚ} {s : W} (hs : IsImg e k (i s)) {y : U} (hy : y ∈ Rl U) (h1 : InExt e (i s) y) :
    ∃ z, z ∈ Rl W ∧ y = i z := by
  have h2 := ord_mem_Vs h.isLim h.omega_mem
  obtain ⟨z, rfl⟩ := h.exists_eq_of_inExt hQ hs (prod_mem_Vs h.isLim h2 h2) (by rw [e.map_prod, e.map_omega]; exact (mem_Rl.1 hy).1) h1
  exact ⟨z, i.mem_Rl_iff.1 hy, rfl⟩

end CtblLevels

/-- Trees of `N` with disjoint projections that cover the reals of `W` complement each other in the extensions of `N` by the forcing notions in `V_l`. -/
theorem CtblLevels.isCompl {N : Type u} [L.Structure N] [IsZFC N] [Countable N] {e : EndEmb N U} {i : EndEmb W U} {l : N} (h : CtblLevels e i l) {S₀ S₁ α : N} (hα : IsOrd α) (hS₀ : IsTreeOn S₀ α) (hS₁ : IsTreeOn S₁ α) (hd : ∀ x, x ∈ proj S₀ α → x ∉ proj S₁ α)
    (hc : ∀ z, z ∈ Rl W → i z ∈ proj (e S₀) (e α) ∨ i z ∈ proj (e S₁) (e α)) {ℚ : ForcingNotion N} (hQ : ℚ.P ∈ Vs l) : IsCompl ℚ (proj S₀ α) S₀ S₁ α := by
  refine IsCompl.of_forall (fun x hx => mem_Rl.2 (mem_proj.1 hx).1) hα hS₀ hS₁ (fun _ h => h) (fun x h1 h0 => hd x h0 h1) fun G x hx => ?_
  by_contra hcon
  obtain ⟨a, rfl⟩ := G.val_surjective x
  have hU : UP.{u} fun _ (c : Fin 4 → _) => IsFunc (c 0) omega omega ∧ ¬ (c 0 ∈ proj (c 1) (c 3) ∨ c 0 ∈ proj (c 2) (c 3)) := by prove_up
  obtain ⟨q, hq, h1⟩ := hU.exists_forced G ![a, chk S₀, chk S₁, chk α] ⟨hx, hcon⟩
  obtain ⟨k, s, hk, hs⟩ := h.exists_generic hQ (G.mem_P hq)
  obtain ⟨h2, h3⟩ : IsFunc (k.val a) omega omega ∧ ¬ (k.val a ∈ proj (k.chkEmb S₀) (k.chkEmb α) ∨ k.val a ∈ proj (k.chkEmb S₁) (k.chkEmb α)) := h1 k hk
  obtain ⟨z, hz, h4⟩ := h.exists_real_of_inExt hQ hs (hs.emb.mem_Rl_iff.2 (mem_Rl.2 h2)) (hs.inExt_iff.2 ⟨_, rfl⟩)
  refine h3 ((hc z hz).imp ?_ ?_) <;> rw [← h4, ← hs.emb_chk, ← hs.emb_chk]
  · exact (hs.emb.mem_proj_iff (k.chkEmb.isTreeOn hS₀)).1
  · exact (hs.emb.mem_proj_iff (k.chkEmb.isTreeOn hS₁)).1

/-! ### Scales in a submodel with fewer reals -/

/-- `N` and `W` are submodels of `U`, and `C'` consists of the reals of `N` that belong to the set `C` of reals of `W`. -/
structure IsTrace (e : EndEmb N U) (i : EndEmb W U) (C' : N) (C : W) : Prop where
  sub : C' ⊆ Rl N
  sub' : C ⊆ Rl W
  mem_iff : ∀ x z, x ∈ Rl N → i z = e x → (x ∈ C' ↔ z ∈ C)

section Scale

variable {e : EndEmb N U} {i : EndEmb W U} {C' E' x y m : N} {C E x₁ y₁ m₁ : W}

theorem mem_Rl_of_eq (h : i x₁ = e x) : x₁ ∈ Rl W ↔ x ∈ Rl N := by rw [← i.mem_Rl_iff, h, e.mem_Rl_iff]

theorem mem_omega_of_eq (h : i m₁ = e m) : m₁ ∈ (omega : W) ↔ m ∈ (omega : N) := by rw [← i.mem_omega_iff, h, e.mem_omega_iff]

theorem jn_eq (hx : x ∈ Rl N) (hy : y ∈ Rl N) (h1 : i x₁ = e x) (h2 : i y₁ = e y) : i (jn x₁ y₁) = e (jn x y) := by
  rw [i.map_jn ((mem_Rl_of_eq h1).2 hx) ((mem_Rl_of_eq h2).2 hy), e.map_jn hx hy, h1, h2]

theorem mk_eq (hm : m ∈ (omega : N)) (hx : x ∈ Rl N) (h1 : i m₁ = e m) (h2 : i x₁ = e x) : i (mk m₁ x₁) = e (mk m x) := by
  rw [i.map_mk ((mem_omega_of_eq h1).2 hm) ((mem_Rl_of_eq h2).2 hx), e.map_mk hm hx, h1, h2]

theorem num_eq (j : ℕ) : i (num j) = e (num j) := by rw [i.map_num, e.map_num]

theorem exists_eq_omega (i : EndEmb W U) (e : EndEmb N U) (hm : m ∈ (omega : N)) : ∃ m₁, m₁ ∈ (omega : W) ∧ i m₁ = e m := by
  obtain ⟨m₁, h1, h2⟩ := i.exists_omega (e.mem_omega_iff.2 hm)
  exact ⟨m₁, h1, h2.symm⟩

theorem IsTrace.scLe (h : IsTrace e i C' C) (hm : m ∈ (omega : N)) (hx : x ∈ Rl N) (hy : y ∈ Rl N) (h0 : i m₁ = e m) (h1 : i x₁ = e x) (h2 : i y₁ = e y) :
    ScLe C' m x y ↔ ScLe C m₁ x₁ y₁ := h.mem_iff _ _ (mk_mem hm (jn_mem hx hy)) (mk_eq hm (jn_mem hx hy) h0 (jn_eq hx hy h1 h2))

theorem IsTrace.leN (h : IsTrace e i C' C) (j : ℕ) (hm : m ∈ (omega : N)) (hx : x ∈ Rl N) (hy : y ∈ Rl N) (h0 : i m₁ = e m) (h1 : i x₁ = e x) (h2 : i y₁ = e y) :
    LeN (num j) C' m x y ↔ LeN (num j) C m₁ x₁ y₁ :=
  h.mem_iff _ _ (mk_mem (num_mem_omega j) (mk_mem hm (jn_mem hx hy))) (mk_eq (num_mem_omega j) (mk_mem hm (jn_mem hx hy)) (num_eq j) (mk_eq hm (jn_mem hx hy) h0 (jn_eq hx hy h1 h2)))

/-- The projection of a tree on `ω × κ` that belongs to both models. -/
theorem IsTrace.proj {T' κ' : N} {T κ : W} (hT' : IsTreeOn T' κ') (hκ' : IsOrd κ') (hT : i T = e T') (hκ : i κ = e κ') : IsTrace e i (proj T' κ') (proj T κ) := by
  have h1 : IsOrd κ := by rw [← i.isOrd_iff, hκ, e.isOrd_iff]; exact hκ'
  have h2 : IsTreeOn T κ := i.isTreeOn_iff.1 (by rw [hT, hκ]; exact e.isTreeOn hT')
  refine ⟨fun x hx => mem_Rl.2 (mem_proj.1 hx).1, fun x hx => mem_Rl.2 (mem_proj.1 hx).1, fun x z _ hz => ?_⟩
  rw [← e.mem_proj_iff_of_ord hT' (.of_ord hκ'), ← i.mem_proj_iff_of_ord h2 (.of_ord h1), hz, hT, hκ]

variable (hRl : ∀ x, x ∈ Rl N → ∃ z, z ∈ Rl W ∧ i z = e x)

include hRl

/-- The sequences of reals of `N` belong to `W`. -/
theorem exists_eq_seq (h : IsTrace e i C' C) {s : N} (hs : IsFunc s omega C') : ∃ s₁, IsFunc s₁ omega C ∧ i s₁ = e s := by
  obtain ⟨r, hr, h1⟩ := exists_row (hs.isFn.isFunc fun m hm => h.sub _ (hs.app_mem hm))
  obtain ⟨r₁, hr₁, h2⟩ := hRl r hr
  have h3 : ∀ {m m₁}, m ∈ (omega : N) → i m₁ = e m → i (row m₁ r₁) = e (app s m) := fun hm h0 => by rw [i.map_row, h0, h2, ← e.map_row, h1 _ hm]
  have h4 : i (lam omega fun m => row m r₁) = e s := by
    refine (i.isFn_iff.2 (isFn_lam _)).ext (by rw [i.map_omega, ← e.map_omega]; exact e.isFn_iff.2 hs.isFn) fun u hu => ?_
    obtain ⟨m, hm, rfl⟩ := e.exists_omega (by rwa [i.map_omega] at hu)
    obtain ⟨m₁, hm₁, h5⟩ := exists_eq_omega i e hm
    rw [← h5, ← i.map_app, app_lam hm₁, h3 hm h5, h5, e.map_app]
  refine ⟨_, (isFn_lam _).isFunc fun m₁ hm₁ => ?_, h4⟩
  obtain ⟨m, hm, h5⟩ := e.exists_omega (i.mem_omega_iff.2 hm₁)
  rw [app_lam hm₁]
  exact (h.mem_iff _ _ (h.sub _ (hs.app_mem hm)) (h3 hm h5)).1 (hs.app_mem hm)

omit [IsZF N] hRl in
/-- A nonempty set of `N` has an element with the least value of a function of `W` to the ordinals. -/
theorem exists_least_app {X : N} {g : W} (hX : ∃ a, a ∈ X) (hg : ∀ a, a ∈ X → ∃ z, i z = e a ∧ IsOrd (app g z)) :
    ∃ a, a ∈ X ∧ ∀ b z w, b ∈ X → i z = e a → i w = e b → app g z ⊆ app g w := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨z, hz, h1⟩ := hg a ha
  obtain ⟨β, h2, ⟨u, hu, rfl⟩, h3⟩ := (i.isOrd_iff.2 h1).exists_least (P := fun β => ∃ a, a ∈ e X ∧ app (i g) a = β) ⟨e a, e.mem_iff.2 ha, by rw [← hz, i.map_app]⟩
  obtain ⟨a, ha, rfl⟩ := e.mem_map.1 hu
  refine ⟨a, ha, fun b z w hb hz hw => ?_⟩
  obtain ⟨w', hw', h4⟩ := hg b hb
  obtain rfl := i.eq_iff.1 (hw'.trans hw.symm)
  rw [← hz, ← i.map_app, i.isOrd_iff] at h2
  refine (h4.not_mem_iff h2).1 fun h5 => h3 (i (app g w')) ?_ ⟨e b, e.mem_iff.2 hb, by rw [← hw, i.map_app]⟩
  rw [← hz, ← i.map_app]; exact i.mem_iff.2 h5

/-- A scale of `W` gives a scale in the submodel `N`. -/
theorem ScaleOn.of_isTrace (hC : IsTrace e i C' C) (hE : IsTrace e i E' E) (h : ScaleOn C E) : ScaleOn C' E' := by
  have hz : ∀ {x}, x ∈ E' → ∃ z, z ∈ E ∧ i z = e x := fun {x} hx => by
    obtain ⟨z, -, h1⟩ := hRl x (hE.sub x hx)
    exact ⟨z, (hE.mem_iff x z (hE.sub x hx) h1).1 hx, h1⟩
  refine ⟨hC.sub, hE.sub, fun m a b hm ha hb h1 => ?_, fun m a b c hm ha hb hc h1 h2 => ?_, fun m a b hm ha hb => ?_, fun m X hm hX hne => ?_, fun a x ha hx h1 h2 => ?_⟩
  · obtain ⟨m₁, hm₁, hme⟩ := exists_eq_omega i e hm
    obtain ⟨a₁, ha₁, hae⟩ := hRl a ha
    obtain ⟨b₁, hb₁, hbe⟩ := hRl b hb
    exact (h.field m₁ a₁ b₁ hm₁ ha₁ hb₁ ((hC.scLe hm ha hb hme hae hbe).1 h1)).imp (hE.mem_iff _ _ ha hae).2 (hE.mem_iff _ _ hb hbe).2
  · obtain ⟨m₁, hm₁, hme⟩ := exists_eq_omega i e hm
    obtain ⟨a₁, ha₁, hae⟩ := hz ha
    obtain ⟨b₁, hb₁, hbe⟩ := hz hb
    obtain ⟨c₁, hc₁, hce⟩ := hz hc
    exact (hC.scLe hm (hE.sub _ ha) (hE.sub _ hc) hme hae hce).2 (h.trans m₁ a₁ b₁ c₁ hm₁ ha₁ hb₁ hc₁ ((hC.scLe hm (hE.sub _ ha) (hE.sub _ hb) hme hae hbe).1 h1)
      ((hC.scLe hm (hE.sub _ hb) (hE.sub _ hc) hme hbe hce).1 h2))
  · obtain ⟨m₁, hm₁, hme⟩ := exists_eq_omega i e hm
    obtain ⟨a₁, ha₁, hae⟩ := hz ha
    obtain ⟨b₁, hb₁, hbe⟩ := hz hb
    exact (h.total m₁ a₁ b₁ hm₁ ha₁ hb₁).imp (hC.scLe hm (hE.sub _ ha) (hE.sub _ hb) hme hae hbe).2 (hC.scLe hm (hE.sub _ hb) (hE.sub _ ha) hme hbe hae).2
  · obtain ⟨m₁, hm₁, hme⟩ := exists_eq_omega i e hm
    obtain ⟨g, α, hg, h1⟩ := exists_norm (R := fun x y => ScLe C m₁ x y) (h.total m₁ · · hm₁) (h.trans m₁ · · · hm₁) (h.least m₁ · hm₁)
    obtain ⟨a, ha, h2⟩ := exists_least_app (i := i) (e := e) (g := g) hne fun a ha => by
      obtain ⟨a₁, ha₁, hae⟩ := hz (hX a ha)
      exact ⟨a₁, hae, hg.1.mem (hg.2.1.app_mem ha₁)⟩
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨a₁, ha₁, hae⟩ := hz (hX a ha)
    obtain ⟨b₁, hb₁, hbe⟩ := hz (hX b hb)
    exact (hC.scLe hm (hE.sub _ (hX a ha)) (hE.sub _ (hX b hb)) hme hae hbe).2 ((h1 a₁ b₁ ha₁ hb₁).2 (h2 b a₁ b₁ hb hae hbe))
  · obtain ⟨a₁, ha₁, hae⟩ := exists_eq_seq hRl hE ha
    obtain ⟨x₁, hx₁, hxe⟩ := hRl x hx
    have h3 : ConvR a₁ x₁ := by rw [← i.convR_iff, hae, hxe, e.convR_iff]; exact h1
    have h4 : ∀ {j j₁}, i j₁ = e j → i (app a₁ j₁) = e (app a j) := fun hj => by rw [i.map_app, hae, hj, e.map_app]
    obtain ⟨h5, h6⟩ := h.lim a₁ x₁ ha₁ hx₁ h3 fun m₁ hm₁ => by
      obtain ⟨m, hm, hme⟩ := e.exists_omega (i.mem_omega_iff.2 hm₁)
      obtain ⟨n, hn, h5⟩ := h2 m hm
      obtain ⟨n₁, hn₁, hne⟩ := exists_eq_omega i e hn
      refine ⟨n₁, hn₁, fun j₁ k₁ hj₁ hk₁ hnj hnk => ?_⟩
      obtain ⟨j, hj, hje⟩ := e.exists_omega (i.mem_omega_iff.2 hj₁)
      obtain ⟨k, hk, hke⟩ := e.exists_omega (i.mem_omega_iff.2 hk₁)
      exact (hC.scLe hm (hE.sub _ (ha.app_mem hj)) (hE.sub _ (ha.app_mem hk)) hme (h4 hje) (h4 hke)).1
        (h5 j k hj hk (by rwa [← e.subset_iff, ← hne, ← hje, i.subset_iff]) (by rwa [← e.subset_iff, ← hne, ← hke, i.subset_iff]))
    refine ⟨(hE.mem_iff _ _ hx hxe).2 h5, fun m hm => ?_⟩
    obtain ⟨m₁, hm₁, hme⟩ := exists_eq_omega i e hm
    obtain ⟨n₁, hn₁, h7⟩ := h6 m₁ hm₁
    obtain ⟨n, hn, hne⟩ := e.exists_omega (i.mem_omega_iff.2 hn₁)
    refine ⟨n, hn, fun j hj hnj => ?_⟩
    obtain ⟨j₁, hj₁, hje⟩ := exists_eq_omega i e hj
    exact (hC.scLe hm hx (hE.sub _ (ha.app_mem hj)) hme hxe (h4 hje)).2 (h7 j₁ hj₁ (by rwa [← i.subset_iff, hne, hje, e.subset_iff]))

/-- The norms on `C` induce norms on the set of the reals of `N` in `C`. The length of the first norm can be smaller. -/
theorem IsGTNorms.of_isTrace {j k : ℕ} {κ φ : W} (hC : IsTrace e i C' C) (h : IsGTNorms (num j) (num k) κ C φ) : ∃ κ' φ', IsOrd κ' ∧ IsGTNorms (num j) (num k) κ' C' φ' := by
  have hz : ∀ {x}, x ∈ C' → ∃ z, z ∈ C ∧ i z = e x := fun {x} hx => by
    obtain ⟨z, -, h1⟩ := hRl x (hC.sub x hx)
    exact ⟨z, (hC.mem_iff x z (hC.sub x hx) h1).1 hx, h1⟩
  have hle : ∀ {m m₁ x x₁ y y₁}, m ∈ (omega : N) → x ∈ C' → y ∈ C' → i m₁ = e m → i x₁ = e x → i y₁ = e y →
      (LeN (num j) C' m x y ↔ app (app φ m₁) x₁ ⊆ app (app φ m₁) y₁) := fun {m m₁ x x₁ y y₁} hm hx hy hme hxe hye => by
    have hx₁ := (hC.mem_iff x x₁ (hC.sub x hx) hxe).1 hx
    have hy₁ := (hC.mem_iff y y₁ (hC.sub y hy) hye).1 hy
    rw [hC.leN j hm (hC.sub x hx) (hC.sub y hy) hme hxe hye, h.le m₁ x₁ y₁ ((mem_omega_of_eq hme).2 hm) (hC.sub' _ hx₁) (hC.sub' _ hy₁)]
    exact ⟨fun h1 => h1.2.resolve_left fun h2 => h2 hy₁, fun h1 => ⟨hx₁, .inr h1⟩⟩
  have hO : ∀ {m₁ x₁}, m₁ ∈ (omega : W) → x₁ ∈ C → IsOrd (app (app φ m₁) x₁) := fun hm hx => h.semi.isOrd _ _ hm hx
  obtain ⟨φ', hφ', h1⟩ := exists_fn_of_unique (R := fun m g => ∃ α, IsNm C' g α ∧ ∀ x y, x ∈ C' → y ∈ C' → (LeN (num j) C' m x y ↔ app g x ⊆ app g y)) (omega : N)
    (fun m hm => by
      obtain ⟨m₁, hm₁, hme⟩ := exists_eq_omega i e hm
      refine exists_norm (X := C') (R := fun x y => LeN (num j) C' m x y) (fun x y hx hy => ?_) (fun x y z hx hy hz' h1 h2 => ?_) fun B hB hne => ?_
      · obtain ⟨x₁, hx₁, hxe⟩ := hz hx
        obtain ⟨y₁, hy₁, hye⟩ := hz hy
        rw [hle hm hx hy hme hxe hye, hle hm hy hx hme hye hxe]
        exact ((hO hm₁ hx₁).mem_or_subset (hO hm₁ hy₁)).imp_left ((hO hm₁ hy₁).1 _)
      · obtain ⟨x₁, hx₁, hxe⟩ := hz hx
        obtain ⟨y₁, hy₁, hye⟩ := hz hy
        obtain ⟨z₁, hz₁, hze⟩ := hz hz'
        exact (hle hm hx hz' hme hxe hze).2 (Subset.trans ((hle hm hx hy hme hxe hye).1 h1) ((hle hm hy hz' hme hye hze).1 h2))
      · obtain ⟨a, ha, h2⟩ := exists_least_app (i := i) (e := e) (g := app φ m₁) hne fun a ha => by
          obtain ⟨a₁, ha₁, hae⟩ := hz (hB a ha)
          exact ⟨a₁, hae, hO hm₁ ha₁⟩
        refine ⟨a, ha, fun b hb => ?_⟩
        obtain ⟨a₁, ha₁, hae⟩ := hz (hB a ha)
        obtain ⟨b₁, hb₁, hbe⟩ := hz (hB b hb)
        exact (hle hm (hB a ha) (hB b hb) hme hae hbe).2 (h2 b a₁ b₁ hb hae hbe))
    fun m _ g g' ⟨α, hg, h1⟩ ⟨α', hg', h2⟩ => (hg.unique hg' fun x y hx hy => (h1 x y hx hy).symm.trans (h2 x y hx hy)).1
  have hO' : ∀ {m x}, m ∈ (omega : N) → x ∈ C' → IsOrd (app (app φ' m) x) := fun {m x} hm hx => by
    obtain ⟨α, hg, -⟩ := h1 m hm
    exact hg.1.mem (hg.2.1.app_mem hx)
  have hle' : ∀ {m m₁ x x₁ y y₁}, m ∈ (omega : N) → x ∈ C' → y ∈ C' → i m₁ = e m → i x₁ = e x → i y₁ = e y →
      (app (app φ' m) x ⊆ app (app φ' m) y ↔ app (app φ m₁) x₁ ⊆ app (app φ m₁) y₁) := fun {m m₁ x x₁ y y₁} hm hx hy hme hxe hye => by
    obtain ⟨α, -, h2⟩ := h1 m hm
    exact (h2 x y hx hy).symm.trans (hle hm hx hy hme hxe hye)
  -- limits of sequences in `N`
  have hlim : ∀ s x, IsFunc s omega C' → x ∈ Rl N → ConvR s x → (∀ m, m ∈ (omega : N) → EvConst (app φ' m) s) →
      ∃ s₁ x₁, IsFunc s₁ omega C ∧ x₁ ∈ Rl W ∧ i s₁ = e s ∧ i x₁ = e x ∧ ConvR s₁ x₁ ∧ ∀ m₁, m₁ ∈ (omega : W) → EvConst (app φ m₁) s₁ := fun s x hs hx hc hv => by
    obtain ⟨s₁, hs₁, hse⟩ := exists_eq_seq hRl hC hs
    obtain ⟨x₁, hx₁, hxe⟩ := hRl x hx
    refine ⟨s₁, x₁, hs₁, hx₁, hse, hxe, by rw [← i.convR_iff, hse, hxe, e.convR_iff]; exact hc, fun m₁ hm₁ => ?_⟩
    obtain ⟨m, hm, hme⟩ := e.exists_omega (i.mem_omega_iff.2 hm₁)
    obtain ⟨n, hn, h2⟩ := hv m hm
    obtain ⟨n₁, hn₁, hne⟩ := exists_eq_omega i e hn
    have h4 : ∀ {j j₁}, i j₁ = e j → i (app s₁ j₁) = e (app s j) := fun hj => by rw [i.map_app, hse, hj, e.map_app]
    refine ⟨n₁, hn₁, fun l₁ hl₁ hnl => ?_⟩
    obtain ⟨l, hl, hle₁⟩ := e.exists_omega (i.mem_omega_iff.2 hl₁)
    have h3 := h2 l hl (by rwa [← e.subset_iff, ← hne, ← hle₁, i.subset_iff])
    exact Subset.antisymm ((hle' hm (hs.app_mem hl) (hs.app_mem hn) hme (h4 hle₁) (h4 hne)).1 (h3 ▸ Subset.refl _))
      ((hle' hm (hs.app_mem hn) (hs.app_mem hl) hme (h4 hne) (h4 hle₁)).1 (h3 ▸ Subset.refl _))
  obtain ⟨κ', hκ', -⟩ := h1 ∅ empty_mem_omega
  refine ⟨κ', φ', hκ'.1, ⟨hC.sub, fun m hm => ?_, fun m x hm hx => hO' hm hx, fun s x hs hx hc hv => ?_⟩, fun s x m hm hs hx hc hv => ?_, fun β => ⟨hκ'.2.2 β, ?_⟩, fun m x y hm hx hy => ?_,
    fun m x y hm hx hy => ?_⟩
  · obtain ⟨α, hg, -⟩ := h1 m hm; exact hg.2.1.isFn
  · obtain ⟨s₁, x₁, hs₁, hx₁, -, hxe, h2, h3⟩ := hlim s x hs hx hc hv
    exact (hC.mem_iff x x₁ hx hxe).2 (h.semi.lim s₁ x₁ hs₁ hx₁ h2 h3)
  · obtain ⟨s₁, x₁, hs₁, hx₁, hse, hxe, h2, h3⟩ := hlim s x hs hx hc hv
    obtain ⟨m₁, hm₁, hme⟩ := exists_eq_omega i e hm
    obtain ⟨n₁, hn₁, h4⟩ := h.lsc s₁ x₁ m₁ hm₁ hs₁ hx₁ h2 h3
    obtain ⟨n, hn, hne⟩ := e.exists_omega (i.mem_omega_iff.2 hn₁)
    refine ⟨n, hn, fun l hl hnl => ?_⟩
    obtain ⟨l₁, hl₁, hle₁⟩ := exists_eq_omega i e hl
    exact (hle' hm ((hC.mem_iff x x₁ hx hxe).2 (h.semi.lim s₁ x₁ hs₁ hx₁ h2 h3)) (hs.app_mem hl) hme hxe (by rw [i.map_app, hse, hle₁, e.map_app])).2
      (h4 l₁ hl₁ (by rwa [← i.subset_iff, hne, hle₁, e.subset_iff]))
  · rintro ⟨x, hx, rfl⟩; exact hκ'.2.1.app_mem hx
  · obtain ⟨m₁, hm₁, hme⟩ := exists_eq_omega i e hm
    obtain ⟨x₁, hx₁, hxe⟩ := hRl x hx
    obtain ⟨y₁, hy₁, hye⟩ := hRl y hy
    rw [hC.leN j hm hx hy hme hxe hye, h.le m₁ x₁ y₁ hm₁ hx₁ hy₁, ← hC.mem_iff x x₁ hx hxe, ← hC.mem_iff y y₁ hy hye]
    refine and_congr_right fun hx' => ?_
    by_cases hy' : y ∈ C'
    · rw [hle' hm hx' hy' hme hxe hye]
    · exact iff_of_true (.inl hy') (.inl hy')
  · obtain ⟨m₁, hm₁, hme⟩ := exists_eq_omega i e hm
    obtain ⟨x₁, hx₁, hxe⟩ := hRl x hx
    obtain ⟨y₁, hy₁, hye⟩ := hRl y hy
    rw [hC.leN k hm hx hy hme hxe hye, h.lt m₁ x₁ y₁ hm₁ hx₁ hy₁, ← hC.mem_iff x x₁ hx hxe, ← hC.mem_iff y y₁ hy hye]
    refine and_congr_right fun hx' => ?_
    by_cases hy' : y ∈ C'
    · have h2 := (hC.mem_iff x x₁ hx hxe).1 hx'
      have h3 := (hC.mem_iff y y₁ hy hye).1 hy'
      rw [← not_iff_not, not_or, not_or, (hO hm₁ h2).not_mem_iff (hO hm₁ h3), (hO' hm hx').not_mem_iff (hO' hm hy'), hle' hm hy' hx' hme hye hxe]
    · exact iff_of_true (.inl hy') (.inl hy')

theorem IsTrace.inC {a : ℕ} {v : N} {v₁ : W} (hC : IsTrace e i C' C) (hx : x ∈ Rl N) (hv : v ∈ Rl N) (hxe : i x₁ = e x) (hve : i v₁ = e v) :
    InC (num a) C' x v ↔ InC (num a) C x₁ v₁ := by
  have h0 := empty_mem_omega (V := N)
  have h0e : i (∅ : W) = e ∅ := by rw [i.map_empty, e.map_empty]
  have h2 : ∀ {z}, z ∈ Rl N → SetModel.mk (num a) (SetModel.mk ∅ (jn x z)) ∈ Rl N := fun hz => mk_mem (num_mem_omega a) (mk_mem h0 (jn_mem hx hz))
  have h3 : ∀ {z z₁}, z ∈ Rl N → i z₁ = e z → i (SetModel.mk (num a) (SetModel.mk ∅ (jn x₁ z₁))) = e (SetModel.mk (num a) (SetModel.mk ∅ (jn x z))) := fun hz hze =>
    mk_eq (num_mem_omega a) (mk_mem h0 (jn_mem hx hz)) (num_eq a) (mk_eq h0 (jn_mem hx hz) h0e (jn_eq hx hz hxe hze))
  have key : ∀ {m m₁ z z₁ w w₁}, m ∈ (omega : N) → z ∈ Rl N → w ∈ Rl N → i m₁ = e m → i z₁ = e z → i w₁ = e w →
      (LeN (num a) C' ∅ x z ∧ LeN (num a) C' ∅ x w ∧ LeN (num a) C' m (SetModel.mk (num a) (SetModel.mk ∅ (jn x z))) (SetModel.mk (num a) (SetModel.mk ∅ (jn x w))) ↔
        LeN (num a) C ∅ x₁ z₁ ∧ LeN (num a) C ∅ x₁ w₁ ∧ LeN (num a) C m₁ (SetModel.mk (num a) (SetModel.mk ∅ (jn x₁ z₁))) (SetModel.mk (num a) (SetModel.mk ∅ (jn x₁ w₁)))) :=
    fun hm hz hw hme hze hwe => by
      rw [hC.leN a h0 hx hz h0e hxe hze, hC.leN a h0 hx hw h0e hxe hwe, hC.leN a hm (h2 hz) (h2 hw) hme (h3 hz hze) (h3 hw hwe)]
  constructor
  · rintro ⟨m, z, w, hm, hz, hw, rfl, h4⟩
    obtain ⟨m₁, hm₁, hme⟩ := exists_eq_omega i e hm
    obtain ⟨z₁, hz₁, hze⟩ := hRl z hz
    obtain ⟨w₁, hw₁, hwe⟩ := hRl w hw
    exact ⟨m₁, z₁, w₁, hm₁, hz₁, hw₁, i.eq_iff.1 (hve.trans (mk_eq hm (jn_mem hz hw) hme (jn_eq hz hw hze hwe)).symm), (key hm hz hw hme hze hwe).1 h4⟩
  · rintro ⟨m₁, z₁, w₁, hm₁, hz₁, hw₁, rfl, h4⟩
    have hj := jn_mem hz₁ hw₁
    have h5 : i z₁ = e (evn (odd v)) := by rw [e.map_evn, e.map_odd, ← hve, ← i.map_odd, ← i.map_evn, odd_mk hm₁ hj, evn_jn hz₁ hw₁]
    have h6 : i w₁ = e (odd (odd v)) := by rw [e.map_odd, e.map_odd, ← hve, ← i.map_odd, ← i.map_odd, odd_mk hm₁ hj, odd_jn hz₁ hw₁]
    have h7 : i m₁ = e (tg v) := by rw [e.map_tg, ← hve, ← i.map_tg, tg_mk hm₁ hj]
    have hz := evn_mem (odd_mem hv)
    have hw := odd_mem (odd_mem hv)
    exact ⟨tg v, _, _, tg_mem hv, hz, hw, e.eq_iff.1 (hve.symm.trans (mk_eq (tg_mem hv) (jn_mem hz hw) h7 (jn_eq hz hw h5 h6))), (key (tg_mem hv) hz hw h7 h5 h6).2 h4⟩

/-- The sections that code the scales pass to the submodel `N`. -/
theorem IsGTCodes.of_isTrace {a c c' : ℕ} (hC : IsTrace e i C' C) (h : IsGTCodes (num a) (num c) (num c') C) : IsGTCodes (num a) (num c) (num c') C' := fun x v hx hv => by
  obtain ⟨x₁, -, hxe⟩ := hRl x (hC.sub x hx)
  obtain ⟨v₁, hv₁, hve⟩ := hRl v hv
  have h1 : ∀ j : ℕ, SetModel.mk (num j) (jn x v) ∈ C' ↔ SetModel.mk (num j) (jn x₁ v₁) ∈ C := fun j =>
    hC.mem_iff _ _ (mk_mem (num_mem_omega j) (jn_mem (hC.sub x hx) hv)) (mk_eq (num_mem_omega j) (jn_mem (hC.sub x hx) hv) (num_eq j) (jn_eq (hC.sub x hx) hv hxe hve))
  rw [h1, h1, hC.inC hRl (hC.sub x hx) hv hxe hve]
  exact h x₁ v₁ ((hC.mem_iff x x₁ (hC.sub x hx) hxe).1 hx) hv₁

end Scale

/-! ### The scales given by a good tree -/

/-- For `x ∈ X` the section of `X` at `⟨c, x⟩` codes a scale on the set of the reals `z` with `x ≤₀ z`. -/
theorem IsGTNorms.scaleOn {a b c c' κ X φ x : W} (h : IsGTNorms a b κ X φ) (hc : IsGTCodes a c c' X) (ha : a ∈ (omega : W)) (hx : x ∈ X) :
    ScaleOn (sep (Rl W) fun v => SetModel.mk c (jn x v) ∈ X) (sep (Rl W) fun z => LeN a X ∅ x z) := by
  have h0 := empty_mem_omega (V := W)
  have hxR := h.semi.sub x hx
  have hs : ∀ {z}, z ∈ Rl W → SetModel.mk a (SetModel.mk ∅ (jn x z)) ∈ Rl W := fun hz => mk_mem ha (mk_mem h0 (jn_mem hxR hz))
  have hE : ∀ z, z ∈ sep (Rl W) (fun z => LeN a X ∅ x z) ↔ z ∈ Rl W ∧ SetModel.mk a (SetModel.mk ∅ (jn x z)) ∈ X := fun z => mem_sep
  have hE' : ∀ {z}, z ∈ sep (Rl W) (fun z => LeN a X ∅ x z) → z ∈ Rl W ∧ SetModel.mk a (SetModel.mk ∅ (jn x z)) ∈ X := fun {z} hz => (hE z).1 hz
  -- the relations given by the section
  have key : ∀ m p q, m ∈ (omega : W) → p ∈ Rl W → q ∈ Rl W → (ScLe (sep (Rl W) fun v => SetModel.mk c (jn x v) ∈ X) m p q ↔
      SetModel.mk a (SetModel.mk ∅ (jn x p)) ∈ X ∧ SetModel.mk a (SetModel.mk ∅ (jn x q)) ∈ X ∧
        app (app φ m) (SetModel.mk a (SetModel.mk ∅ (jn x p))) ⊆ app (app φ m) (SetModel.mk a (SetModel.mk ∅ (jn x q)))) := fun m p q hm hp hq => by
    have h1 := mk_mem hm (jn_mem hp hq)
    unfold ScLe
    rw [mem_sep, and_iff_right h1, (hc x _ hx h1).1]
    constructor
    · rintro ⟨m', p', q', hm', hp', hq', he, h2, h3, h4⟩
      obtain ⟨rfl, h5⟩ : m = m' ∧ jn p q = jn p' q' :=
        ⟨by rw [← tg_mk hm (jn_mem hp hq), he, tg_mk hm' (jn_mem hp' hq')], by rw [← odd_mk hm (jn_mem hp hq), he, odd_mk hm' (jn_mem hp' hq')]⟩
      obtain ⟨rfl, rfl⟩ := jn_inj hp hq hp' hq' h5
      exact ⟨h2, h3, ((h.le m _ _ hm (hs hp) (hs hq)).1 h4).2.resolve_left fun h6 => h6 h3⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨m, p, q, hm, hp, hq, rfl, h2, h3, (h.le m _ _ hm (hs hp) (hs hq)).2 ⟨h2, .inr h4⟩⟩
  refine ⟨fun v hv => ((mem_sep).1 hv).1, fun z hz => ((mem_sep).1 hz).1, fun m p q hm hp hq h1 => ?_, fun m p q r hm hp hq hr h1 h2 => ?_, fun m p q hm hp hq => ?_, fun m Y hm hY hne => ?_,
    fun s z hs' hz h1 h2 => ?_⟩
  · obtain ⟨h2, h3, -⟩ := (key m p q hm hp hq).1 h1
    exact ⟨(hE p).2 ⟨hp, h2⟩, (hE q).2 ⟨hq, h3⟩⟩
  · obtain ⟨h3, -, h4⟩ := (key m p q hm (hE' hp).1 (hE' hq).1).1 h1
    obtain ⟨-, h5, h6⟩ := (key m q r hm (hE' hq).1 (hE' hr).1).1 h2
    exact (key m p r hm (hE' hp).1 (hE' hr).1).2 ⟨h3, h5, Subset.trans h4 h6⟩
  · rw [key m p q hm (hE' hp).1 (hE' hq).1, key m q p hm (hE' hq).1 (hE' hp).1]
    exact (((h.semi.isOrd m _ hm (hE' hp).2).mem_or_subset (h.semi.isOrd m _ hm (hE' hq).2)).imp_left ((h.semi.isOrd m _ hm (hE' hq).2).1 _)).imp
      (fun h1 => ⟨(hE' hp).2, (hE' hq).2, h1⟩) fun h1 => ⟨(hE' hq).2, (hE' hp).2, h1⟩
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨β, h1, ⟨p, hp, rfl⟩, h3⟩ := (h.semi.isOrd m _ hm (hE' (hY p hp)).2).exists_least
      (P := fun β => ∃ p, p ∈ Y ∧ app (app φ m) (SetModel.mk a (SetModel.mk ∅ (jn x p))) = β) ⟨p, hp, rfl⟩
    exact ⟨p, hp, fun q hq => (key m p q hm (hE' (hY p hp)).1 (hE' (hY q hq)).1).2 ⟨(hE' (hY p hp)).2, (hE' (hY q hq)).2,
      ((h.semi.isOrd m _ hm (hE' (hY q hq)).2).not_mem_iff h1).1 fun h4 => h3 _ h4 ⟨q, hq, rfl⟩⟩⟩
  · have ht : ∀ j, j ∈ (omega : W) → app s j ∈ Rl W ∧ SetModel.mk a (SetModel.mk ∅ (jn x (app s j))) ∈ X := fun j hj => hE' (hs'.app_mem hj)
    have hsR : IsFunc s omega (Rl W) := hs'.isFn.isFunc fun j hj => (ht j hj).1
    -- the images of the sequence converge to the image of the limit
    have hcv : ∀ {t z c}, IsFunc t omega (Rl W) → z ∈ Rl W → c ∈ Rl W → ConvR t z → IsFunc (lam omega fun j => jn c (app t j)) omega (Rl W) ∧ ConvR (lam omega fun j => jn c (app t j)) (jn c z) :=
      fun ht hz hc h3 => ⟨(isFn_lam _).isFunc fun j hj => by rw [app_lam hj]; exact jn_mem hc (ht.app_mem hj), h3.jn hc hz ht⟩
    have hxz := jn_mem hxR hz
    obtain ⟨h3, h4⟩ := hcv hsR hz hxR h1
    obtain ⟨h3, h4⟩ := hcv h3 hxz (cstR_mem h0) h4
    obtain ⟨h3, h4⟩ := hcv h3 (mk_mem h0 hxz) (cstR_mem ha) h4
    obtain ⟨g, hg, hg'⟩ : ∃ g, (∀ j, j ∈ (omega : W) → app g j = SetModel.mk a (SetModel.mk ∅ (jn x (app s j)))) ∧ (IsFn g omega ∧ ConvR g (SetModel.mk a (SetModel.mk ∅ (jn x z)))) :=
      ⟨_, fun j hj => by rw [app_lam hj, app_lam hj, app_lam hj]; rfl, h3.isFn, h4⟩
    have h4 : IsFunc g omega X := hg'.1.isFunc fun j hj => by rw [hg j hj]; exact (ht j hj).2
    have h5 : ∀ m, m ∈ (omega : W) → EvConst (app φ m) g := fun m hm => by
      obtain ⟨n, hn, h6⟩ := h2 m hm
      refine ⟨n, hn, fun j hj hnj => ?_⟩
      rw [hg j hj, hg n hn]
      exact Subset.antisymm ((key m _ _ hm (ht j hj).1 (ht n hn).1).1 (h6 j n hj hn hnj (Subset.refl _))).2.2
        ((key m _ _ hm (ht n hn).1 (ht j hj).1).1 (h6 n j hn hj (Subset.refl _) hnj)).2.2
    have h6 := h.semi.lim _ _ h4 (hs hz) hg'.2 h5
    refine ⟨(hE z).2 ⟨hz, h6⟩, fun m hm => ?_⟩
    obtain ⟨n, hn, h7⟩ := h.lsc _ _ m hm h4 (hs hz) hg'.2 h5
    refine ⟨n, hn, fun j hj hnj => (key m _ _ hm hz (ht j hj).1).2 ⟨h6, (ht j hj).2, ?_⟩⟩
    have h8 := h7 j hj hnj
    rwa [hg j hj] at h8

/-! ### Inaccessible cardinals in submodels of an extension of a submodel -/

section Inaccessible

variable {ℙ : ForcingNotion W} (G : Generic ℙ)

/-- The values of a function in the extension are among the values of a function on `a × ℙ` of the ground model. -/
theorem Generic.exists_cover {a b b₀ : W} (hb₀ : b₀ ∈ b) {f : G.Ext} (hf : IsFunc f (G.chkEmb a) (G.chkEmb b)) :
    ∃ g, IsFunc g (prod a ℙ.P) b ∧ ∀ ξ, ξ ∈ a → ∃ q, q ∈ ℙ.P ∧ app f (G.chkEmb ξ) = G.chkEmb (app g (opair ξ q)) := by
  obtain ⟨Q, hQ, hQ'⟩ := G.exists_decides_mem f
  have hQd : ∀ {n : ℕ} {f g : (Fin n → W) → W}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  obtain ⟨S, hS, hSd⟩ : ∃ S : W → W → Prop, (∀ z y, S z y ↔ y ∈ b ∧ Q (psnd z) (opair (pfst z) y) ∧ ∀ y', y' ∈ b → Q (psnd z) (opair (pfst z) y') → y' = y) ∧
      DP fun c : Fin 2 → W => S (c 0) (c 1) := ⟨_, fun _ _ => Iff.rfl, by prove_def⟩
  have hSd' : ∀ {n : ℕ} {f g : (Fin n → W) → W}, DT f → DT g → DP fun c => S (f c) (g c) := fun hf hg => DP.comp₂ hSd hf hg
  have hSu : ∀ {z y y'}, S z y → S z y' → y = y' := fun h1 h2 => ((hS _ _).1 h2).2.2 _ ((hS _ _).1 h1).1 ((hS _ _).1 h1).2.1
  obtain ⟨g, hg, hg'⟩ := exists_fn_of_unique (R := fun z y => S z y ∨ (¬ ∃ y, S z y) ∧ y = b₀) (prod a ℙ.P) (fun z _ => by
      by_cases h : ∃ y, S z y
      · exact h.imp fun _ => .inl
      · exact ⟨b₀, .inr ⟨h, rfl⟩⟩) fun z _ y y' h1 h2 => by
    rcases h1 with h1 | ⟨h1, rfl⟩ <;> rcases h2 with h2 | ⟨h2, rfl⟩
    · exact hSu h1 h2
    · exact (h2 ⟨_, h1⟩).elim
    · exact (h1 ⟨_, h2⟩).elim
    · rfl
  refine ⟨g, hg.isFunc fun z hz => (hg' z hz).elim (fun h => ((hS _ _).1 h).1) fun h => h.2 ▸ hb₀, fun ξ hξ => ?_⟩
  obtain ⟨y, hy, h1⟩ := G.chkEmb.mem_map.1 (hf.app_mem (G.chkEmb.mem_iff.2 hξ))
  obtain ⟨q, hq, h2⟩ := (hQ' (opair ξ y)).2 (by rw [G.chkEmb.map_opair, ← h1]; exact hf.opair_app_mem (G.chkEmb.mem_iff.2 hξ))
  have h3 : S (opair ξ q) y := (hS _ _).2 ⟨hy, by rwa [psnd_opair, pfst_opair], fun y' _ h3 => by
    rw [psnd_opair, pfst_opair] at h3
    have h4 := (hQ' (opair ξ y')).1 ⟨q, hq, h3⟩
    rw [G.chkEmb.map_opair, hf.opair_mem_iff (G.chkEmb.mem_iff.2 hξ), h1, G.chkEmb.eq_iff] at h4
    exact h4⟩
  refine ⟨q, G.mem_P hq, ?_⟩
  rw [h1]
  rcases hg' (opair ξ q) (opair_mem_prod.2 ⟨hξ, G.mem_P hq⟩) with h4 | ⟨h4, -⟩
  · rw [hSu h3 h4]
  · exact (h4 ⟨y, h3⟩).elim

variable {N V : Type u} [L.Structure N] [L.Structure V] [IsZFC N] [IsZFC V]

/-- **Inaccessible cardinals.** Let `W` be a submodel of a model `V` of ZFC, `μ` an inaccessible cardinal of `V` that belongs to `W`, `ℙ` a forcing notion of `W` in `V_μ`, and `G` generic over
`W`. Then `μ` is inaccessible in every submodel `N` of `W[G]` that satisfies ZFC. The filter `G` need not be generic over `V`. -/
theorem Generic.isInacc_submodel (e : EndEmb N G.Ext) (j : EndEmb W V) {μ : W} (hμ : IsInacc (j μ)) (hP : ℙ.P ∈ Vs μ) {μ' : N} (hμ' : e μ' = G.chkEmb μ) : IsInacc μ' := by
  have hs := hμ.smallCard
  have hl : IsLim μ := j.isLim_iff.1 hμ.1.1
  have hP' : SizeLt (j ℙ.P) (j μ) := hμ.sizeLt_of_mem ((j.mem_Vs_iff hl.1).2 hP)
  have hl' : IsLim μ' := by rw [← e.isLim_iff, hμ', G.chkEmb.isLim_iff]; exact hl
  -- the elements of `μ'`
  have h0 : ∀ {α}, α ∈ μ' → ∃ β, β ∈ μ ∧ e α = G.chkEmb β := fun {α} hα => G.chkEmb.mem_map.1 (hμ' ▸ e.mem_iff.2 hα)
  have hr : IsReg μ' := by
    refine ⟨hl', fun α hα f hf => ?_⟩
    obtain ⟨β, hβ, h1⟩ := h0 hα
    obtain ⟨g, hg, h2⟩ := G.exists_cover (empty_mem_lim hl) (a := β) (b := μ) (f := e f) (by rw [← h1, ← hμ']; exact e.isFunc_iff.2 hf)
    have h3 := j.isFunc_iff.2 hg
    rw [j.map_prod] at h3
    obtain ⟨γ, hγ, h4⟩ := hs.bounded (hs.prod ⟨j β, j.mem_iff.2 hβ, .refl _⟩ hP') (F := app (j g)) (by prove_def) fun z hz => h3.app_mem hz
    obtain ⟨γ, hγ', rfl⟩ := j.mem_map.1 hγ
    obtain ⟨δ, hδ, h5⟩ := e.mem_map.1 (hμ' ▸ G.chkEmb.mem_iff.2 hγ' : G.chkEmb γ ∈ e μ')
    refine ⟨δ, hδ, fun ξ hξ => ?_⟩
    obtain ⟨ξ₀, hξ₀, h6⟩ := G.chkEmb.mem_map.1 (h1 ▸ e.mem_iff.2 hξ : e ξ ∈ G.chkEmb β)
    obtain ⟨q, hq, h7⟩ := h2 ξ₀ hξ₀
    rw [← e.mem_iff, ← h5, e.map_app, h6, h7, G.chkEmb.mem_iff, ← j.mem_iff, j.map_app]
    exact h4 _ (by rw [j.map_opair]; exact opair_mem_prod.2 ⟨j.mem_iff.2 hξ₀, j.mem_iff.2 hq⟩)
  refine ⟨hr, ?_, fun α hα => ?_⟩
  · rw [← e.mem_iff, hμ', e.map_omega, ← G.chkEmb.map_omega, G.chkEmb.mem_iff, ← j.mem_iff, j.map_omega]; exact hμ.2.1
  · rw [hr.isCard.sizeLt_iff]
    rintro ⟨h, hh, hinj⟩
    obtain ⟨β, hβ, h1⟩ := h0 hα
    -- the set of the pairs `(ξ, η)` with `η ∈ h ξ`, for the injection `h` of `μ` into the power set
    obtain ⟨Q, hQ, hQ'⟩ := G.exists_decides_mem (sep (prod (G.chkEmb μ) (G.chkEmb β)) fun z => psnd z ∈ app (e h) (pfst z))
    have hQd : ∀ {n : ℕ} {f g : (Fin n → W) → W}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
    have h2 : ∀ {ξ η}, ξ ∈ μ → η ∈ β → ((∃ q, q ∈ G ∧ Q q (opair ξ η)) ↔ G.chkEmb η ∈ app (e h) (G.chkEmb ξ)) := fun hξ hη => by
      rw [hQ', mem_sep, G.chkEmb.map_opair, opair_mem_prod, pfst_opair, psnd_opair, G.chkEmb.mem_iff, G.chkEmb.mem_iff]
      exact and_iff_right ⟨hξ, hη⟩
    have h3 : ∀ ξ η q, opair η q ∈ sep (prod β ℙ.P) (fun z => Q (psnd z) (opair ξ (pfst z))) ↔ (η ∈ β ∧ q ∈ ℙ.P) ∧ Q q (opair ξ η) := fun ξ η q => by
      rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
    have h4 : ∀ {ξ ξ'}, ξ ∈ μ → ξ' ∈ μ → sep (prod β ℙ.P) (fun z => Q (psnd z) (opair ξ (pfst z))) = sep (prod β ℙ.P) (fun z => Q (psnd z) (opair ξ' (pfst z))) →
        app (e h) (G.chkEmb ξ) ⊆ app (e h) (G.chkEmb ξ') := fun {ξ ξ'} hξ hξ' h4 u hu => by
      obtain ⟨ζ, hζ, h5⟩ := e.mem_map.1 (hμ' ▸ G.chkEmb.mem_iff.2 hξ : G.chkEmb ξ ∈ e μ')
      have h6 : app (e h) (G.chkEmb ξ) ⊆ G.chkEmb β := by rw [h5, ← e.map_app, ← h1, e.subset_iff]; exact mem_power.1 (hh.app_mem hζ)
      obtain ⟨η, hη, rfl⟩ := G.chkEmb.mem_map.1 (h6 u hu)
      obtain ⟨q, hq, h7⟩ := (h2 hξ hη).2 hu
      exact (h2 hξ' hη).1 ⟨q, hq, ((h3 ξ' η q).1 (h4 ▸ (h3 ξ η q).2 ⟨⟨hη, G.mem_P hq⟩, h7⟩)).2⟩
    have h5 : μ ≼ᶜ power (prod β ℙ.P) := leC_of (F := fun ξ => sep (prod β ℙ.P) fun z => Q (psnd z) (opair ξ (pfst z))) (fun ξ _ => mem_power.2 fun z hz => ((mem_sep).1 hz).1)
      fun ξ ξ' hξ hξ' h5 => by
        obtain ⟨ζ, hζ, h6⟩ := e.mem_map.1 (hμ' ▸ G.chkEmb.mem_iff.2 hξ : G.chkEmb ξ ∈ e μ')
        obtain ⟨ζ', hζ', h7⟩ := e.mem_map.1 (hμ' ▸ G.chkEmb.mem_iff.2 hξ' : G.chkEmb ξ' ∈ e μ')
        have h8 := Subset.antisymm (h4 hξ hξ' h5) (h4 hξ' hξ h5.symm)
        rw [h6, h7, ← e.map_app, ← e.map_app, e.eq_iff] at h8
        rw [← G.chkEmb.eq_iff, h6, h7, hinj _ _ hζ hζ' h8]
    have h6 : j (power (prod β ℙ.P)) ⊆ power (prod (j β) (j ℙ.P)) := fun u hu => by
      obtain ⟨w, hw, rfl⟩ := j.mem_map.1 hu
      rw [mem_power, ← j.map_prod, j.subset_iff]; exact mem_power.1 hw
    exact hs.1.isCard.sizeLt_iff.1 (hμ.power (hs.prod ⟨j β, j.mem_iff.2 hβ, .refl _⟩ hP')) ((j.leC h5).trans (leC_of_subset h6))

end Inaccessible

/-! ### The model with Woodin cardinals -/

namespace WoodinModel

variable {V : Type u} [L.Structure V] [IsZF V] {h : AD V} {Y l : V} (M : WoodinModel h Y l) {l' : classSub (InL M.X)}

/-- The levels of the model below `l` are countable sets of `V`. -/
theorem ctblLevels (hl : IsLim l) (hω : omega ∈ l) (hl' : (l' : M.G.Ext) = M.G.chkEmb l) : CtblLevels (InL.emb M.X) M.G.chkEmb l' := by
  obtain ⟨e, he⟩ : ∃ e : EndEmb (classSub (InL M.X)) M.G.Ext, e = InL.emb M.X := ⟨_, rfl⟩
  have he' : ∀ z, e z = (z : M.G.Ext) := fun z => by rw [he]; rfl
  rw [← he]
  rw [← he'] at hl'
  have h1 : IsLim l' := by rw [← e.isLim_iff, hl', M.G.chkEmb.isLim_iff]; exact hl
  refine ⟨h1, by rw [← e.mem_iff, hl', e.map_omega, ← M.G.chkEmb.map_omega, M.G.chkEmb.mem_iff]; exact hω, fun ξ hξ => ?_⟩
  obtain ⟨ξ₀, hξ₀, h2⟩ := M.G.chkEmb.mem_map.1 (hl' ▸ e.mem_iff.2 hξ : e ξ ∈ M.G.chkEmb l)
  obtain ⟨η, hη, hξη, R, hR, h3⟩ := M.level ξ₀ hξ₀
  have hs : ∀ w, w ∈ sep R (fun w => rk w ∈ ξ₀) ↔ w ∈ R ∧ rk w ∈ ξ₀ := fun w => mem_sep
  refine ⟨sep R fun w => rk w ∈ ξ₀, (leC_of_subset fun w hw => ((hs w).1 hw).1).trans hR, M.G.chkEmb.eq_of fun u => ?_⟩
  have h4 : ∀ w, w ∈ Vs ξ ↔ rk (e w) ∈ M.G.chkEmb ξ₀ := fun w => by rw [mem_Vs (h1.1.mem hξ), ← e.map_rk, ← h2, e.mem_iff]
  constructor
  · intro hu
    obtain ⟨w, hw, rfl⟩ := e.mem_map.1 hu
    have h5 := (h4 w).1 hw
    have h6 : e w ∈ M.G.chkEmb R := (h3 _).2 ⟨by rw [he']; exact w.2, (M.G.chkEmb.isOrd_iff.2 (hl.1.mem hη)).trans h5 (M.G.chkEmb.mem_iff.2 hξη)⟩
    obtain ⟨v, hv, h7⟩ := M.G.chkEmb.mem_map.1 h6
    exact ⟨v, (hs v).2 ⟨hv, by rwa [h7, ← M.G.chkEmb.map_rk, M.G.chkEmb.mem_iff] at h5⟩, h7⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hv, h5⟩ := (hs v).1 hv
    obtain ⟨h6, -⟩ := (h3 _).1 (M.G.chkEmb.mem_iff.2 hv)
    have h7 : M.G.chkEmb v = e ⟨_, h6⟩ := (he' ⟨_, h6⟩).symm
    rw [h7, e.mem_iff, h4, ← h7, ← M.G.chkEmb.map_rk, M.G.chkEmb.mem_iff]
    exact h5

/-- The reals of the model are reals of `V`. -/
theorem exists_real (hl : IsLim l) (hω : omega ∈ l) (x : classSub (InL M.X)) (hx : x ∈ Rl (classSub (InL M.X))) : ∃ z, z ∈ Rl V ∧ M.G.chkEmb z = InL.emb M.X x :=
  (M.ctblLevels (l' := ⟨_, InL.ord _ (M.G.chkEmb.isOrd_iff.2 hl.1)⟩) hl hω rfl).exists_real hx

/-- Trees of the model with disjoint projections that cover the reals of `V` complement each other for the forcing notions of the model in `V_l`. -/
theorem isCompl [Countable V] (hl : IsLim l) (hω : omega ∈ l) (hl' : (l' : M.G.Ext) = M.G.chkEmb l) {S₀ S₁ α : classSub (InL M.X)} (hα : IsOrd α) (hS₀ : IsTreeOn S₀ α)
    (hS₁ : IsTreeOn S₁ α) (hd : ∀ x, x ∈ proj S₀ α → x ∉ proj S₁ α)
    (hc : ∀ z, z ∈ Rl V → M.G.chkEmb z ∈ proj (S₀ : M.G.Ext) (α : M.G.Ext) ∨ M.G.chkEmb z ∈ proj (S₁ : M.G.Ext) (α : M.G.Ext)) {ℚ : ForcingNotion (classSub (InL M.X))}
    (hQ : ℚ.P ∈ Vs l') : IsCompl ℚ (proj S₀ α) S₀ S₁ α := by
  have := M.zfc
  exact (M.ctblLevels hl hω hl').isCompl hα hS₀ hS₁ hd hc hQ

variable {T κ : V} {T' κ' : classSub (InL M.X)}

/-- The projection of a tree of `V` that belongs to the model. -/
theorem isTrace_proj (hT : IsTreeOn T κ) (hκ : IsOrd κ) (hT' : (T' : M.G.Ext) = M.G.chkEmb T) (hκ' : (κ' : M.G.Ext) = M.G.chkEmb κ) :
    IsTrace (InL.emb M.X) M.G.chkEmb (proj T' κ') (proj T κ) := by
  obtain ⟨e, he⟩ : ∃ e : EndEmb (classSub (InL M.X)) M.G.Ext, e = InL.emb M.X := ⟨_, rfl⟩
  have he' : ∀ z, e z = (z : M.G.Ext) := fun z => by rw [he]; rfl
  rw [← he]
  rw [← he'] at hT' hκ'
  exact .proj (e.isTreeOn_iff.1 (by rw [hT', hκ']; exact M.G.chkEmb.isTreeOn hT)) (e.isOrd_iff.1 (by rw [hκ']; exact M.G.chkEmb.isOrd_iff.2 hκ)) hT'.symm hκ'.symm

variable {e : Fin 5 → ℕ} {Ξ : V}

/-- In the model there are norms for the relations given by a good tree of `V`. -/
theorem exists_isGTNorms (hl : IsLim l) (hω : omega ∈ l) (hG : IsGT e κ T Ξ) (hT' : (T' : M.G.Ext) = M.G.chkEmb T) (hκ' : (κ' : M.G.Ext) = M.G.chkEmb κ) :
    ∃ κ₁ φ, IsOrd κ₁ ∧ IsGTNorms (num (e 0)) (num (e 1)) κ₁ (proj T' κ') φ := by
  obtain ⟨φ, hφ⟩ := hG.norms
  exact hφ.of_isTrace (M.exists_real hl hω) (M.isTrace_proj hG.tree hG.ord hT' hκ')

/-- In the model the sections of `p[T]` at `⟨e₂, x⟩` and `⟨e₃, x⟩`, for `x ∈ p[T]`, are the set of the codes and its complement. -/
theorem isGTCodes (hl : IsLim l) (hω : omega ∈ l) (hG : IsGT e κ T Ξ) (hT' : (T' : M.G.Ext) = M.G.chkEmb T) (hκ' : (κ' : M.G.Ext) = M.G.chkEmb κ) :
    IsGTCodes (num (e 0)) (num (e 2)) (num (e 3)) (proj T' κ') := hG.codes.of_isTrace (M.exists_real hl hω) (M.isTrace_proj hG.tree hG.ord hT' hκ')

/-- In the model the section of `p[T]` at `⟨e₂, x⟩`, for `x ∈ p[T]`, codes a scale on the set of the reals `z` with `x ≤₀ z`. -/
theorem scaleOn (hl : IsLim l) (hω : omega ∈ l) (hG : IsGT e κ T Ξ) (hT' : (T' : M.G.Ext) = M.G.chkEmb T) (hκ' : (κ' : M.G.Ext) = M.G.chkEmb κ) {x : classSub (InL M.X)}
    (hx : x ∈ proj T' κ') :
    ScaleOn (sep (Rl (classSub (InL M.X))) fun v => SetModel.mk (num (e 2)) (jn x v) ∈ proj T' κ') (sep (Rl (classSub (InL M.X))) fun z => LeN (num (e 0)) (proj T' κ') ∅ x z) := by
  obtain ⟨κ₁, φ, -, hφ⟩ := M.exists_isGTNorms hl hω hG hT' hκ'
  exact hφ.scaleOn (M.isGTCodes hl hω hG hT' hκ') (num_mem_omega _) hx

/-- An inaccessible cardinal `μ` of a model `V'` of ZFC that has `V` as a submodel is inaccessible in the model with Woodin cardinals, if the forcing notion belongs to `V_μ`. -/
theorem isInacc {V' : Type u} [L.Structure V'] [IsZFC V'] (j : EndEmb V V') {μ : V} (hμ : IsInacc (j μ)) (hP : M.ℙ.P ∈ Vs μ) {μ' : classSub (InL M.X)}
    (hμ' : (μ' : M.G.Ext) = M.G.chkEmb μ) : IsInacc μ' := by
  have := M.zfc
  exact M.G.isInacc_submodel (InL.emb M.X) j hμ hP hμ'

end WoodinModel

end SetModel
