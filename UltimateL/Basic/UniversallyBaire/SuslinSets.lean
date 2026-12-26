module

public import UltimateL.Basic.Determinacy.RealCodes
public import UltimateL.Basic.UniversallyBaire.InitialTrees
public import UltimateL.Basic.UniversallyBaire.TreeAbsoluteness

/-!
# Suslin sets of reals in models of ZF

A set of reals is Suslin if it is the projection of a tree on `ω × α` for an ordinal `α` (`IsSuslin`), and `SCS E` says that `E` and its complement are Suslin. In every model of ZF:

* the projection of a tree on `ω × Y` is Suslin if `Y` injects into an ordinal (`isSuslin_proj`);
* the Suslin sets are closed under intersections, unions, continuous preimages and existential quantification over the reals (`IsSuslin.inter`, `IsSuslin.union`, `IsSuslin.pre`, `IsSuslin.ex`);
* open sets are Suslin and co-Suslin (`IsOpenR.scs`), and `SCS` is closed under complements, intersections, unions and continuous preimages;
* the sets with a code `r` relative to a Suslin and co-Suslin set are Suslin and co-Suslin, for every real `r` (`SCS.of_code`).

The trees for the intersection, the union, the transfer to an ordinal and the quantifier define the same operations in every outer model (`EndEmb.proj_interTree`, `EndEmb.proj_unionTree`,
`EndEmb.proj_ordTree`, `EndEmb.mem_proj_exTree`).

## References

* Y. N. Moschovakis, *Descriptive set theory*, Section 2B.
* A. S. Kechris, *Classical descriptive set theory*, Section 31.
-/

@[expose] public section

namespace SetModel

universe u v

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Sequences of pairs -/

/-- The first components of a sequence of pairs. -/
noncomputable def fsq (t : V) : V := lam (dom t) fun j => pfst (app t j)

/-- The second components of a sequence of pairs. -/
noncomputable def snq (t : V) : V := lam (dom t) fun j => psnd (app t j)

@[defn] protected theorem DT.fsq {f : (Fin n → V) → V} (hf : DT f) : DT fun c => fsq (f c) := by unfold SetModel.fsq; prove_def

@[defn] protected theorem DT.snq {f : (Fin n → V) → V} (hf : DT f) : DT fun c => snq (f c) := by unfold SetModel.snq; prove_def

variable {A B t m l j : V}

theorem app_fsq (ht : IsFunc t l (prod A B)) (hj : j ∈ l) : app (fsq t) j = pfst (app t j) := app_lam (F := fun j => pfst (app t j)) (ht.dom_eq.symm ▸ hj)

theorem app_snq (ht : IsFunc t l (prod A B)) (hj : j ∈ l) : app (snq t) j = psnd (app t j) := app_lam (F := fun j => psnd (app t j)) (ht.dom_eq.symm ▸ hj)

theorem isFunc_fsq (ht : IsFunc t l (prod A B)) : IsFunc (fsq t) l A := by
  have h : IsFn (fsq t) l := ht.dom_eq ▸ isFn_lam (F := fun j => pfst (app t j)) (dom t)
  refine h.isFunc fun j hj => ?_
  obtain ⟨a, b, ha, -, h⟩ := mem_prod.1 (ht.app_mem hj)
  rw [app_fsq ht hj, h, pfst_opair]; exact ha

theorem isFunc_snq (ht : IsFunc t l (prod A B)) : IsFunc (snq t) l B := by
  have h : IsFn (snq t) l := ht.dom_eq ▸ isFn_lam (F := fun j => psnd (app t j)) (dom t)
  refine h.isFunc fun j hj => ?_
  obtain ⟨a, b, -, hb, h⟩ := mem_prod.1 (ht.app_mem hj)
  rw [app_snq ht hj, h, psnd_opair]; exact hb

theorem rst_fsq (ht : IsFunc t l (prod A B)) (hm : m ⊆ l) : rst (fsq t) m = fsq (rst t m) :=
  ((isFunc_fsq ht).rst hm).ext (isFunc_fsq (ht.rst hm)) fun j hj => by
    rw [(isFunc_fsq ht).app_rst hm hj, app_fsq ht (hm j hj), app_fsq (ht.rst hm) hj, ht.app_rst hm hj]

theorem rst_snq (ht : IsFunc t l (prod A B)) (hm : m ⊆ l) : rst (snq t) m = snq (rst t m) :=
  ((isFunc_snq ht).rst hm).ext (isFunc_snq (ht.rst hm)) fun j hj => by
    rw [(isFunc_snq ht).app_rst hm hj, app_snq ht (hm j hj), app_snq (ht.rst hm) hj, ht.app_rst hm hj]

/-- Two sequences are the components of a sequence of pairs. -/
theorem exists_zip {a b : V} (ha : IsFunc a l A) (hb : IsFunc b l B) : ∃ y, IsFunc y l (prod A B) ∧ fsq y = a ∧ snq y = b := by
  have h : ∀ j, j ∈ l → app (lam l fun j => opair (app a j) (app b j)) j = opair (app a j) (app b j) := fun j hj => app_lam hj
  have hy : IsFunc (lam l fun j => opair (app a j) (app b j)) l (prod A B) := (isFn_lam _).isFunc fun j hj => by
    rw [h j hj]; exact opair_mem_prod.2 ⟨ha.app_mem hj, hb.app_mem hj⟩
  exact ⟨_, hy, (isFunc_fsq hy).ext ha fun j hj => by rw [app_fsq hy hj, h j hj, pfst_opair],
    (isFunc_snq hy).ext hb fun j hj => by rw [app_snq hy hj, h j hj, psnd_opair]⟩

theorem empty_mem_succ {k : V} (hk : k ∈ (omega : V)) : (∅ : V) ∈ succ k := by
  rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
  · exact mem_succ.2 (.inr rfl)
  · exact mem_succ.2 (.inl ((isOrd_empty.mem_succ_iff (isOrd_of_mem_omega hj)).2 fun z hz => (notMem_empty z hz).elim))

/-- A sequence is a branch if its proper initial segments of positive length are in the tree. -/
theorem IsTreeOn.mem_proj_of_succ {T Y Z x b : V} (hT : IsTreeOn T Y) (hx : IsFunc x omega omega) (hb : IsFunc b omega Z)
    (h : ∀ k, k ∈ (omega : V) → opair (rst x (succ k)) (rst b (succ k)) ∈ T) : x ∈ proj T Y := by
  have hs : ∀ k : V, k ⊆ succ k := fun k z hz => mem_succ.2 (.inl hz)
  refine mem_proj.2 ⟨hx, b, hb.isFn.isFunc fun k hk => ?_, fun k hk => ?_⟩
  · have hk1 := mem_omega_subset (succ_mem_omega hk)
    obtain ⟨m, -, -, h1⟩ := hT.exists_of_mem (h k hk)
    have h2 := (hb.rst hk1).dom_eq.symm.trans h1.dom_eq
    rw [← hb.app_rst hk1 (mem_succ.2 (.inr rfl))]
    exact h1.app_mem (h2 ▸ mem_succ.2 (.inr rfl))
  · have h1 := hT.2 _ _ k (h k hk) hk
    rwa [rst_rst (hs k), rst_rst (hs k)] at h1

end ZF

/-! ### Branches in outer models -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem map_fsq {t l A B : W} (ht : IsFunc t l (prod A B)) : e (fsq t) = fsq (e t) := by
  rw [fsq, e.map_lam (F' := fun j => pfst (app (e t) j)) fun j hj => ?_, e.map_dom]; · rfl
  obtain ⟨a, b, -, -, h⟩ := mem_prod.1 (ht.app_mem (ht.dom_eq ▸ hj))
  rw [← e.map_app, h, pfst_opair, e.map_opair, pfst_opair]

theorem map_snq {t l A B : W} (ht : IsFunc t l (prod A B)) : e (snq t) = snq (e t) := by
  rw [snq, e.map_lam (F' := fun j => psnd (app (e t) j)) fun j hj => ?_, e.map_dom]; · rfl
  obtain ⟨a, b, -, -, h⟩ := mem_prod.1 (ht.app_mem (ht.dom_eq ▸ hj))
  rw [← e.map_app, h, psnd_opair, e.map_opair, psnd_opair]

/-- The initial segments of a sequence of `U` of elements of `W` belong to `W`. -/
theorem exists_rst {Y k : W} {y : U} (hy : IsFunc y omega (e Y)) (hk : k ∈ (omega : W)) : ∃ t, IsFunc t (succ k) Y ∧ e t = rst y (e (succ k)) := by
  have hk1 := succ_mem_omega hk
  obtain ⟨t, ht, h⟩ := e.exists_fin_func hk1 (hy.rst (mem_omega_subset (e.mem_omega_iff.2 hk1)))
  exact ⟨t, ht, h.symm⟩

theorem exists_rst_real {k : W} {x : U} (hx : IsFunc x omega omega) (hk : k ∈ (omega : W)) : ∃ s, IsFunc s (succ k) omega ∧ e s = rst x (e (succ k)) :=
  e.exists_rst (Y := omega) (by rwa [e.map_omega]) hk

variable {Y : W} {C : W → W → W → Prop}

/-- The projection of the tree of a condition on the initial segments, in an outer model. -/
theorem mem_proj_iniTree_iff (hC : DP fun c : Fin 3 → W => C (c 0) (c 1) (c 2)) {x : U} :
    x ∈ proj (e (iniTree Y C)) (e Y) ↔ IsFunc x omega omega ∧ ∃ y, IsFunc y omega (e Y) ∧
      ∀ k s t, k ∈ (omega : W) → IsFunc s (succ k) omega → IsFunc t (succ k) Y → e s = rst x (e (succ k)) → e t = rst y (e (succ k)) → C k s t := by
  refine ⟨fun h => ?_, fun ⟨hx, y, hy, h⟩ => e.mem_proj_iniTree hC hx hy h⟩
  obtain ⟨hx, y, hy, h⟩ := mem_proj.1 h
  refine ⟨hx, y, hy, fun k s t hk hs ht hs' ht' => ?_⟩
  have h1 := h _ (e.mem_omega_iff.2 (succ_mem_omega hk))
  rw [← hs', ← ht', ← e.map_opair, e.mem_iff] at h1
  obtain ⟨m, -, s', t', hs1, -, h2, h3⟩ := (mem_iniTree hC).1 h1
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
  have h4 := h3 k (hs.dom_eq.symm.trans hs1.dom_eq ▸ mem_succ.2 (.inr rfl))
  rwa [hs.rst_self, ht.rst_self] at h4

end EndEmb

/-! ### The trees -/

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Y Z S T : V} {C : V → V → V → Prop}

/-- The projection of the tree of a condition on the initial segments. -/
theorem mem_proj_iniTree_iff (hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2)) {x : V} :
    x ∈ proj (iniTree Y C) Y ↔ IsFunc x omega omega ∧ ∃ y, IsFunc y omega Y ∧ ∀ k, k ∈ (omega : V) → C k (rst x (succ k)) (rst y (succ k)) := by
  refine ((EndEmb.id V).mem_proj_iniTree_iff hC).trans (and_congr_right fun hx => exists_congr fun y => and_congr_right fun hy =>
    ⟨fun h k hk => ?_, fun h k s t hk _ _ hs ht => ?_⟩)
  · have hk1 := mem_omega_subset (succ_mem_omega hk)
    exact h k _ _ hk (hx.rst hk1) (IsFunc.rst hy hk1) rfl rfl
  · rw [show s = _ from hs, show t = _ from ht]; exact h k hk

/-- The tree `T` on `ω × Y`, moved to `ω × α` along an injection `f` of `Y` into `α`. -/
noncomputable def ordTree (f T Y α : V) : V :=
  iniTree α fun k s t => ∃ t', IsFunc t' (succ k) Y ∧ opair s t' ∈ T ∧ ∀ j, j ∈ succ k → app t j = app f (app t' j)

/-- The tree of the pairs of branches of `S` and `T` over the same real. -/
noncomputable def interTree (S T Y Z : V) : V := iniTree (prod Y Z) fun _ s t => opair s (fsq t) ∈ S ∧ opair s (snq t) ∈ T

/-- The tree of the branches of `S` or `T`, with a tag. -/
noncomputable def unionTree (S T Y Z : V) : V := iniTree (prod omega (Y ∪ Z)) fun _ s t =>
  (app (fsq t) ∅ = ∅ ∧ opair s (snq t) ∈ S) ∨ (app (fsq t) ∅ ≠ ∅ ∧ opair s (snq t) ∈ T)

/-- The tree of the attempts to build over a real `x` a real `w` and a branch of `T` over `w` such that `D` holds of the initial segments of `x` and `w`. -/
noncomputable def imgTree (T Y : V) (D : V → V → V → Prop) : V := iniTree (prod omega Y) fun k s t => opair (fsq t) (snq t) ∈ T ∧ D k s (fsq t)

/-- The tree of the attempts to build over a real `y` a real `w` with the even part `y` and a branch of `T` over `w`. -/
noncomputable def exTree (T Y : V) : V := imgTree T Y fun k s r => ∀ j, j ∈ (omega : V) → dbl j ∈ succ k → app r (dbl j) = app s j

theorem isTreeOn_ordTree (f T Y α : V) : IsTreeOn (ordTree f T Y α) α := isTreeOn_iniTree (by prove_def)

theorem isTreeOn_interTree (S T Y Z : V) : IsTreeOn (interTree S T Y Z) (prod Y Z) := isTreeOn_iniTree (by prove_def)

theorem isTreeOn_unionTree (S T Y Z : V) : IsTreeOn (unionTree S T Y Z) (prod omega (Y ∪ Z)) := isTreeOn_iniTree (by prove_def)

theorem dp_imgTree {D : V → V → V → Prop} (hD : DP fun c : Fin 3 → V => D (c 0) (c 1) (c 2)) (T : V) :
    DP fun c : Fin 3 → V => opair (fsq (c 2)) (snq (c 2)) ∈ T ∧ D (c 0) (c 1) (fsq (c 2)) := by
  have hD' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => D (f c) (g c) (h c) :=
    fun hf hg hh => (hD.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  prove_def

theorem isTreeOn_imgTree {D : V → V → V → Prop} (hD : DP fun c : Fin 3 → V => D (c 0) (c 1) (c 2)) : IsTreeOn (imgTree T Y D) (prod omega Y) :=
  isTreeOn_iniTree (dp_imgTree hD T)

theorem isTreeOn_exTree (T Y : V) : IsTreeOn (exTree T Y) (prod omega Y) := isTreeOn_imgTree (by prove_def)

end ZF

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {S T Y Z : W}

/-- The tree on an ordinal has the same projection in every outer model. -/
theorem proj_ordTree {f α : W} (hT : IsTreeOn T Y) (hf : IsInj f Y α) : proj (e (ordTree f T Y α)) (e α) = proj (e T) (e Y) := SetModel.ext fun x => by
  have hf' := e.isInj_iff.2 hf
  rw [ordTree, e.mem_proj_iniTree_iff (by prove_def), mem_proj]
  refine and_congr_right fun hx => ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨b, hb, h⟩ => ?_⟩
  · have key : ∀ k, k ∈ (omega : W) → ∃ t', IsFunc t' (succ k) Y ∧ opair (rst x (e (succ k))) (e t') ∈ e T ∧
        ∀ j, j ∈ succ k → app y (e j) = app (e f) (app (e t') (e j)) := fun k hk => by
      obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hx hk
      obtain ⟨t, ht, ht'⟩ := e.exists_rst hy hk
      obtain ⟨t', h1, h2, h3⟩ := h k s t hk hs ht hs' ht'
      refine ⟨t', h1, by rw [← hs', ← e.map_opair, e.mem_iff]; exact h2, fun j hj => ?_⟩
      rw [← e.map_app, ← e.map_app, ← h3 j hj, e.map_app, ht', hy.app_rst (mem_omega_subset (e.mem_omega_iff.2 (succ_mem_omega hk))) (e.mem_iff.2 hj)]
    obtain ⟨b, hb, h1⟩ := exists_fn_of_unique (R := fun k v => v ∈ e Y ∧ app y k = app (e f) v) (omega : U) (fun k hk => by
      obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
      obtain ⟨t', h2, -, h3⟩ := key k hk'
      exact ⟨_, (e.isFunc_iff.2 h2).app_mem (e.mem_iff.2 (mem_succ.2 (.inr rfl))), h3 k (mem_succ.2 (.inr rfl))⟩)
      fun k _ v w hv hw => hf'.2 _ _ hv.1 hw.1 (hv.2.symm.trans hw.2)
    have hb' : IsFunc b omega (e Y) := hb.isFunc fun k hk => (h1 k hk).1
    refine (mem_proj.1 ((e.isTreeOn hT).mem_proj_of_succ hx hb' fun k hk => ?_)).2
    obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
    obtain ⟨t', h2, h3, h4⟩ := key k hk'
    have h5 := mem_omega_subset (succ_mem_omega hk)
    rw [← e.map_succ] at h5 ⊢
    rwa [show rst b (e (succ k)) = e t' from (hb'.rst h5).ext (e.isFunc_iff.2 h2) fun j hj => ?_]
    obtain ⟨j, hj', rfl⟩ := e.mem_map.1 hj
    rw [hb'.app_rst h5 hj]
    exact hf'.2 _ _ (h1 _ (h5 _ hj)).1 ((e.isFunc_iff.2 h2).app_mem hj) ((h1 _ (h5 _ hj)).2.symm.trans (h4 j hj'))
  · have h1 : ∀ k, k ∈ (omega : U) → app (lam omega fun k => app (e f) (app b k)) k = app (e f) (app b k) := fun k hk => app_lam hk
    have hy : IsFunc (lam omega fun k => app (e f) (app b k)) omega (e α) := (isFn_lam _).isFunc fun k hk => by rw [h1 k hk]; exact hf'.1.app_mem (hb.app_mem hk)
    refine ⟨_, hy, fun k s t hk hs ht hs' ht' => ?_⟩
    obtain ⟨t', h2, h3⟩ := e.exists_rst hb hk
    have h4 := e.mem_omega_iff.2 (succ_mem_omega hk)
    refine ⟨t', h2, ?_, fun j hj => e.eq_iff.1 ?_⟩
    · rw [← e.mem_iff, e.map_opair, hs', h3]; exact h _ h4
    · have hj' := e.mem_iff.2 hj
      rw [e.map_app, e.map_app, e.map_app, ht', h3, hy.app_rst (mem_omega_subset h4) hj', hb.app_rst (mem_omega_subset h4) hj', h1 _ (mem_omega_subset h4 _ hj')]

/-- The projection of `interTree` is the intersection of the projections, in every outer model. -/
theorem proj_interTree (hS : IsTreeOn S Y) (hT : IsTreeOn T Z) :
    proj (e (interTree S T Y Z)) (e (prod Y Z)) = proj (e S) (e Y) ∩ proj (e T) (e Z) := SetModel.ext fun x => by
  rw [interTree, e.mem_proj_iniTree_iff (by prove_def), mem_inter, e.map_prod]
  constructor
  · rintro ⟨hx, y, hy, h⟩
    have key : ∀ k, k ∈ (omega : U) → opair (rst x (succ k)) (rst (fsq y) (succ k)) ∈ e S ∧ opair (rst x (succ k)) (rst (snq y) (succ k)) ∈ e T := fun k hk => by
      obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
      obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hx hk'
      obtain ⟨t, ht, ht'⟩ := e.exists_rst (Y := prod Y Z) (by rwa [e.map_prod]) hk'
      have h1 := h k s t hk' hs ht hs' ht'
      have h2 := mem_omega_subset (succ_mem_omega hk)
      rw [rst_fsq hy h2, rst_snq hy h2, ← e.map_succ, ← hs', ← ht', ← e.map_fsq ht, ← e.map_snq ht, ← e.map_opair, ← e.map_opair, e.mem_iff, e.mem_iff]
      exact h1
    exact ⟨(e.isTreeOn hS).mem_proj_of_succ hx (isFunc_fsq hy) fun k hk => (key k hk).1, (e.isTreeOn hT).mem_proj_of_succ hx (isFunc_snq hy) fun k hk => (key k hk).2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨hx, a, ha, h1⟩ := mem_proj.1 h1
    obtain ⟨-, b, hb, h2⟩ := mem_proj.1 h2
    obtain ⟨y, hy, rfl, rfl⟩ := exists_zip ha hb
    refine ⟨hx, y, hy, fun k s t hk hs ht hs' ht' => ?_⟩
    have h3 := e.mem_omega_iff.2 (succ_mem_omega hk)
    have h4 := mem_omega_subset h3
    rw [← e.mem_iff, ← e.mem_iff (y := T), e.map_opair, e.map_opair, e.map_fsq ht, e.map_snq ht, hs', ht', ← rst_fsq hy h4, ← rst_snq hy h4]
    exact ⟨h1 _ h3, h2 _ h3⟩

/-- The projection of `unionTree` is the union of the projections, in every outer model. -/
theorem proj_unionTree (hS : IsTreeOn S Y) (hT : IsTreeOn T Z) :
    proj (e (unionTree S T Y Z)) (e (prod omega (Y ∪ Z))) = proj (e S) (e Y) ∪ proj (e T) (e Z) := SetModel.ext fun x => by
  have h0 : ∀ k, k ∈ (omega : W) → (∅ : U) ∈ e (succ k) := fun k hk => by rw [← e.map_empty, e.mem_iff]; exact empty_mem_succ hk
  rw [unionTree, e.mem_proj_iniTree_iff (by prove_def), mem_union, e.map_prod, e.map_union, e.map_omega]
  constructor
  · rintro ⟨hx, y, hy, h⟩
    have key : ∀ k, k ∈ (omega : U) → (app (fsq y) ∅ = ∅ ∧ opair (rst x (succ k)) (rst (snq y) (succ k)) ∈ e S) ∨
        (app (fsq y) ∅ ≠ ∅ ∧ opair (rst x (succ k)) (rst (snq y) (succ k)) ∈ e T) := fun k hk => by
      obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
      obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hx hk'
      obtain ⟨t, ht, ht'⟩ := e.exists_rst (Y := prod omega (Y ∪ Z)) (by rwa [e.map_prod, e.map_union, e.map_omega]) hk'
      have h1 := h k s t hk' hs ht hs' ht'
      have h2 := mem_omega_subset (succ_mem_omega hk)
      rw [← e.map_succ] at h2 ⊢
      rw [← (isFunc_fsq hy).app_rst h2 (h0 k (by assumption)), rst_fsq hy h2, rst_snq hy h2, ← hs', ← ht', ← e.map_fsq ht, ← e.map_snq ht, ← e.map_opair, ← e.map_empty, ← e.map_app,
        e.mem_iff, e.mem_iff, Ne, e.eq_iff]
      exact h1
    by_cases h1 : app (fsq y) ∅ = ∅
    · exact .inl ((e.isTreeOn hS).mem_proj_of_succ hx (isFunc_snq hy) fun k hk => ((key k hk).resolve_right fun h2 => h2.1 h1).2)
    · exact .inr ((e.isTreeOn hT).mem_proj_of_succ hx (isFunc_snq hy) fun k hk => ((key k hk).resolve_left fun h2 => h1 h2.1).2)
  · -- a branch with a constant tag
    have key : ∀ (i : U) b, IsFunc x omega omega → i ∈ (omega : U) → IsFunc b omega (e Y ∪ e Z) → (∀ k, k ∈ (omega : U) →
        (i = ∅ ∧ opair (rst x k) (rst b k) ∈ e S) ∨ (i ≠ ∅ ∧ opair (rst x k) (rst b k) ∈ e T)) →
        IsFunc x omega omega ∧ ∃ y, IsFunc y omega (prod omega (e Y ∪ e Z)) ∧ ∀ k s t, k ∈ (omega : W) → IsFunc s (succ k) omega →
          IsFunc t (succ k) (prod omega (Y ∪ Z)) → e s = rst x (e (succ k)) → e t = rst y (e (succ k)) →
          (app (fsq t) ∅ = ∅ ∧ opair s (snq t) ∈ S) ∨ (app (fsq t) ∅ ≠ ∅ ∧ opair s (snq t) ∈ T) := fun i b hx hi hb h => by
      obtain ⟨y, hy, h1, h2⟩ := exists_zip (mem_Rl.1 (cstR_mem hi)) hb
      refine ⟨hx, y, hy, fun k s t hk hs ht hs' ht' => ?_⟩
      have h3 := e.mem_omega_iff.2 (succ_mem_omega hk)
      have h4 := mem_omega_subset h3
      have h5 := h _ h3
      rw [← app_cstR (n := i) empty_mem_omega, ← h1, ← h2, ← (isFunc_fsq hy).app_rst h4 (h0 k (by assumption)), rst_fsq hy h4, rst_snq hy h4, ← hs', ← ht', ← e.map_fsq ht, ← e.map_snq ht,
        ← e.map_opair, ← e.map_empty, ← e.map_app, e.mem_iff, e.mem_iff, Ne, e.eq_iff] at h5
      exact h5
    rintro (h | h)
    · obtain ⟨hx, b, hb, h⟩ := mem_proj.1 h
      exact key ∅ b hx empty_mem_omega (hb.isFn.isFunc fun k hk => mem_union.2 (.inl (hb.app_mem hk))) fun k hk => .inl ⟨rfl, h k hk⟩
    · obtain ⟨hx, b, hb, h⟩ := mem_proj.1 h
      exact key (succ ∅) b hx (succ_mem_omega empty_mem_omega) (hb.isFn.isFunc fun k hk => mem_union.2 (.inr (hb.app_mem hk)))
        fun k hk => .inr ⟨succ_ne_empty _, h k hk⟩

/-- The projection of `imgTree`, in every outer model. -/
theorem mem_proj_imgTree (hT : IsTreeOn T Y) {D : W → W → W → Prop} (hD : DP fun c : Fin 3 → W => D (c 0) (c 1) (c 2)) {x : U} :
    x ∈ proj (e (imgTree T Y D)) (e (prod omega Y)) ↔ IsFunc x omega omega ∧ ∃ w, w ∈ proj (e T) (e Y) ∧
      ∀ k s r, k ∈ (omega : W) → IsFunc s (succ k) omega → IsFunc r (succ k) omega → e s = rst x (e (succ k)) → e r = rst w (e (succ k)) → D k s r := by
  rw [imgTree, e.mem_proj_iniTree_iff (dp_imgTree hD T), e.map_prod, e.map_omega]
  refine and_congr_right fun hx => ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨w, hw, h⟩ => ?_⟩
  · have key : ∀ k, k ∈ (omega : W) → ∃ s t, IsFunc s (succ k) omega ∧ IsFunc t (succ k) (prod omega Y) ∧ e s = rst x (e (succ k)) ∧ e t = rst y (e (succ k)) :=
      fun k hk => by
        obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hx hk
        obtain ⟨t, ht, ht'⟩ := e.exists_rst (Y := prod omega Y) (by rwa [e.map_prod, e.map_omega]) hk
        exact ⟨s, t, hs, ht, hs', ht'⟩
    refine ⟨fsq y, (e.isTreeOn hT).mem_proj_of_succ (isFunc_fsq hy) (isFunc_snq hy) fun k hk => ?_, fun k s r hk hs hr hs' hr' => ?_⟩
    · obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
      obtain ⟨s, t, hs, ht, hs', ht'⟩ := key k hk'
      have h2 := mem_omega_subset (succ_mem_omega hk)
      rw [rst_fsq hy h2, rst_snq hy h2, ← e.map_succ, ← ht', ← e.map_fsq ht, ← e.map_snq ht, ← e.map_opair, e.mem_iff]
      exact (h k s t hk' hs ht hs' ht').1
    · obtain ⟨s₁, t, -, ht, -, ht'⟩ := key k hk
      have h2 := mem_omega_subset (e.mem_omega_iff.2 (succ_mem_omega hk))
      rw [rst_fsq hy h2, ← ht', ← e.map_fsq ht, e.eq_iff] at hr'
      rw [hr']
      exact (h k s t hk hs ht hs' ht').2
  · obtain ⟨hw, b, hb, h1⟩ := mem_proj.1 hw
    obtain ⟨y, hy, rfl, rfl⟩ := exists_zip hw hb
    refine ⟨y, hy, fun k s t hk hs ht hs' ht' => ?_⟩
    have h3 := e.mem_omega_iff.2 (succ_mem_omega hk)
    have h4 := mem_omega_subset h3
    have h5 : e (fsq t) = rst (fsq y) (e (succ k)) := by rw [e.map_fsq ht, ht', rst_fsq hy h4]
    refine ⟨?_, h k s _ hk hs (isFunc_fsq ht) hs' h5⟩
    rw [← e.mem_iff, e.map_opair, h5, e.map_snq ht, ht', ← rst_snq hy h4]
    exact h1 _ h3

/-- **The tree for a real quantifier**: in every outer model, `y` is in the projection of `exTree T Y` if and only if `jn y z` is in the projection of `T` for some real `z`. -/
theorem mem_proj_exTree (hT : IsTreeOn T Y) {y : U} :
    y ∈ proj (e (exTree T Y)) (e (prod omega Y)) ↔ y ∈ Rl U ∧ ∃ z, z ∈ Rl U ∧ jn y z ∈ proj (e T) (e Y) := by
  rw [exTree, e.mem_proj_imgTree hT (by prove_def), mem_Rl]
  refine and_congr_right fun hy => ⟨fun ⟨w, hw, h⟩ => ?_, fun ⟨z, hz, h⟩ => ⟨_, h, fun k s r hk hs hr hs' hr' j hj hjk => ?_⟩⟩
  · have hw' := mem_Rl.2 (mem_proj.1 hw).1
    refine ⟨odd w, odd_mem hw', ?_⟩
    rwa [show y = evn w from Rl_ext (mem_Rl.2 hy) (evn_mem hw') fun j hj => ?_, jn_evn_odd hw']
    obtain ⟨j, hj', rfl⟩ := e.exists_omega hj
    have h1 := dbl_mem hj'
    obtain ⟨s, hs, hs'⟩ := e.exists_rst_real hy h1
    obtain ⟨r, hr, hr'⟩ := e.exists_rst_real (mem_Rl.1 hw') h1
    have h2 := e.eq_iff.2 (h _ s r h1 hs hr hs' hr' j hj' (mem_succ.2 (.inr rfl)))
    have h3 := mem_omega_subset (e.mem_omega_iff.2 (succ_mem_omega h1))
    have h4 : j ∈ succ (dbl j) := ((isOrd_of_mem_omega hj').mem_succ_iff (isOrd_of_mem_omega h1)).2 (subset_dbl hj')
    rw [e.map_app, e.map_app, hs', hr', hy.app_rst h3 (e.mem_iff.2 h4), (mem_Rl.1 hw').app_rst h3 (e.mem_iff.2 (mem_succ.2 (.inr rfl))), e.map_dbl] at h2
    rw [app_evn hj, h2]
  · have hy' := mem_Rl.2 hy
    have h1 := succ_mem_omega hk
    have h3 := mem_omega_subset (e.mem_omega_iff.2 h1)
    have h4 : j ∈ succ k := by
      have h5 := (isOrd_of_mem_omega h1).1 _ hjk
      rcases (isOrd_of_mem_omega hj).trichotomy (isOrd_of_mem_omega (dbl_mem hj)) with h6 | h6 | h6
      · exact h5 j h6
      · exact h6 ▸ hjk
      · exact (mem_irrefl _ (subset_dbl hj _ h6)).elim
    refine e.eq_iff.1 ?_
    rw [e.map_app, e.map_app, hs', hr', hy.app_rst h3 (e.mem_iff.2 h4), (mem_Rl.1 (jn_mem hy' hz)).app_rst h3 (e.mem_iff.2 hjk), e.map_dbl,
      app_jn_dbl hy' hz (e.mem_omega_iff.2 hj)]

end EndEmb

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Suslin sets -/

/-- Suslin sets of reals: the projections of the trees on `ω × α` for ordinals `α`. -/
def IsSuslin (E : V) : Prop := ∃ T α, IsOrd α ∧ IsTreeOn T α ∧ E = proj T α

/-- Suslin and co-Suslin sets of reals. -/
def SCS (E : V) : Prop := IsSuslin E ∧ IsSuslin (Rl V \ E)

@[defn] protected theorem DP.isSuslin {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsSuslin (f c) := by unfold SetModel.IsSuslin; prove_def

@[defn] protected theorem DP.sCS {f : (Fin n → V) → V} (hf : DT f) : DP fun c => SCS (f c) := by unfold SetModel.SCS; prove_def

variable {E F O T Y f : V}

theorem IsSuslin.subset (hE : IsSuslin E) : E ⊆ Rl V := by
  obtain ⟨T, α, -, -, rfl⟩ := hE
  exact fun x hx => mem_Rl.2 (mem_proj.1 hx).1

/-- The projection of a tree on `ω × Y` is Suslin if `Y` injects into an ordinal. -/
theorem isSuslin_proj (hT : IsTreeOn T Y) (hY : WellOrderable Y) : IsSuslin (proj T Y) := by
  obtain ⟨α, hα, g, hg⟩ := hY
  exact ⟨_, α, hα, isTreeOn_ordTree g T Y α, ((EndEmb.id V).proj_ordTree hT hg).symm⟩

theorem IsSuslin.inter (hE : IsSuslin E) (hF : IsSuslin F) : IsSuslin (E ∩ F) := by
  obtain ⟨S, α, hα, hS, rfl⟩ := hE
  obtain ⟨T, β, hβ, hT, rfl⟩ := hF
  rw [← show proj (interTree S T α β) (prod α β) = proj S α ∩ proj T β from (EndEmb.id V).proj_interTree hS hT]
  exact isSuslin_proj (isTreeOn_interTree S T α β) ((WellOrderable.of_ord hα).prod (.of_ord hβ))

theorem IsSuslin.union (hE : IsSuslin E) (hF : IsSuslin F) : IsSuslin (E ∪ F) := by
  obtain ⟨S, α, hα, hS, rfl⟩ := hE
  obtain ⟨T, β, hβ, hT, rfl⟩ := hF
  rw [← show proj (unionTree S T α β) (prod omega (α ∪ β)) = proj S α ∪ proj T β from (EndEmb.id V).proj_unionTree hS hT]
  refine isSuslin_proj (isTreeOn_unionTree S T α β) ((WellOrderable.of_ord isOrd_omega).prod (.of_ord ?_))
  rw [show α ∪ β = sUnion (upair α β) from SetModel.ext fun z => by simp]
  exact isOrd_sUnion fun c hc => (mem_upair.1 hc).elim (· ▸ hα) (· ▸ hβ)

/-- **The Suslin sets are closed under existential quantification over the reals.** -/
theorem IsSuslin.ex (hE : IsSuslin E) : IsSuslin (sep (Rl V) fun y => ∃ z, z ∈ Rl V ∧ jn y z ∈ E) := by
  obtain ⟨T, α, hα, hT, rfl⟩ := hE
  rw [show sep (Rl V) (fun y => ∃ z, z ∈ Rl V ∧ jn y z ∈ proj T α) = proj (exTree T α) (prod omega α) from SetModel.ext fun y => by
    rw [mem_sep]; exact ((EndEmb.id V).mem_proj_exTree hT).symm]
  exact isSuslin_proj (isTreeOn_exTree T α) ((WellOrderable.of_ord isOrd_omega).prod (.of_ord hα))

/-- The projection of `imgTree`. -/
theorem mem_proj_imgTree (hT : IsTreeOn T Y) {D : V → V → V → Prop} (hD : DP fun c : Fin 3 → V => D (c 0) (c 1) (c 2)) {x : V} :
    x ∈ proj (imgTree T Y D) (prod omega Y) ↔ IsFunc x omega omega ∧ ∃ w, w ∈ proj T Y ∧ ∀ k, k ∈ (omega : V) → D k (rst x (succ k)) (rst w (succ k)) := by
  refine ((EndEmb.id V).mem_proj_imgTree hT hD).trans (and_congr_right fun hx => exists_congr fun w => and_congr_right fun hw =>
    ⟨fun h k hk => ?_, fun h k s r hk _ _ hs hr => ?_⟩)
  · have hk1 := mem_omega_subset (succ_mem_omega hk)
    exact h k _ _ hk (hx.rst hk1) ((mem_proj.1 hw).1.rst hk1) rfl rfl
  · rw [show s = _ from hs, show r = _ from hr]; exact h k hk

theorem rst_eq_of_subset {x y a b : V} (h : a ⊆ b) (h' : rst y b = rst x b) : rst y a = rst x a := by rw [← rst_rst h, h', rst_rst h]

/-- **The continuous preimage of a Suslin set is Suslin.** -/
theorem IsSuslin.pre (hE : IsSuslin E) (hf : IsCts f) : IsSuslin (pre (Rl V) f E) := by
  obtain ⟨T, α, hα, hT, rfl⟩ := hE
  let D : V → V → V → Prop := fun k s r => ∃ x', x' ∈ Rl V ∧ rst x' (succ k) = s ∧ rst (app f x') (succ k) = r
  have hD : DP fun c : Fin 3 → V => D (c 0) (c 1) (c 2) := by prove_def
  rw [show SetModel.pre (Rl V) f (proj T α) = proj (imgTree T α D) (prod omega α) from SetModel.ext fun x => ?_]
  · exact isSuslin_proj (isTreeOn_imgTree hD) ((WellOrderable.of_ord isOrd_omega).prod (.of_ord hα))
  rw [mem_pre, mem_proj_imgTree hT hD, mem_Rl]
  refine and_congr_right fun hx => ⟨fun h => ⟨_, h, fun k _ => ⟨x, mem_Rl.2 hx, rfl, rfl⟩⟩, fun ⟨w, hw, h⟩ => ?_⟩
  have hx' := mem_Rl.2 hx
  rwa [show app f x = w from Rl_ext (hf.1.app_mem hx') (mem_Rl.2 (mem_proj.1 hw).1) fun k hk => ?_]
  obtain ⟨m, hm, h1⟩ := hf.exists_digits hx' hk
  obtain ⟨N, hN, hmN, hkN⟩ := exists_omega_max hm hk
  obtain ⟨x', h2, h3, h4⟩ := h N hN
  have h5 : ∀ {z : V}, z ⊆ N → z ⊆ succ N := fun hz w hw => mem_succ.2 (.inl (hz w hw))
  rw [← h1 x' h2 (rst_eq_of_subset (h5 hmN) h3)]
  have h6 := mem_omega_subset (succ_mem_omega hN)
  have h7 := mem_succ.2 (.inl hkN)
  rw [← (mem_Rl.1 (hf.1.app_mem h2)).app_rst h6 h7, h4, (mem_proj.1 hw).1.app_rst h6 h7]

/-- The complement of an open set of reals is Suslin. -/
theorem IsOpenR.isSuslin_compl (hO : IsOpenR O) : IsSuslin (Rl V \ O) := by
  let C : V → V → V → Prop := fun k s _ => ∃ x', x' ∈ Rl V ∧ x' ∉ O ∧ rst x' (succ k) = s
  have hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2) := by prove_def
  rw [show Rl V \ O = proj (iniTree omega C) omega from SetModel.ext fun x => ?_]
  · exact isSuslin_proj (isTreeOn_iniTree hC) (.of_ord isOrd_omega)
  rw [mem_sdiff, mem_proj_iniTree_iff hC, mem_Rl]
  refine and_congr_right fun hx => ⟨fun h => ⟨x, hx, fun k _ => ⟨x, mem_Rl.2 hx, h, rfl⟩⟩, fun ⟨_, _, h⟩ hxO => ?_⟩
  obtain ⟨m, hm, h1⟩ := hO.2 x hxO
  obtain ⟨x', h2, h3, h4⟩ := h m hm
  exact h3 (h1 x' h2 (rst_eq_of_subset (fun z hz => mem_succ.2 (.inl hz)) h4))

/-- An open set of reals is Suslin. -/
theorem IsOpenR.isSuslin (hO : IsOpenR O) : IsSuslin O := by
  let C : V → V → V → Prop := fun k s t => app t ∅ ⊆ succ k → ∀ x', x' ∈ Rl V → rst x' (app t ∅) = rst s (app t ∅) → x' ∈ O
  have hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2) := by prove_def
  rw [show O = proj (iniTree omega C) omega from SetModel.ext fun x => ?_]
  · exact isSuslin_proj (isTreeOn_iniTree hC) (.of_ord isOrd_omega)
  have h0 : ∀ {y k : V}, IsFunc y omega omega → k ∈ (omega : V) → app (rst y (succ k)) ∅ = app y ∅ := fun hy hk =>
    hy.app_rst (mem_omega_subset (succ_mem_omega hk)) (empty_mem_succ hk)
  rw [mem_proj_iniTree_iff hC]
  refine ⟨fun h => ?_, fun ⟨hx, y, hy, h⟩ => ?_⟩
  · obtain ⟨m, hm, h1⟩ := hO.2 x h
    have hy := mem_Rl.1 (cstR_mem hm)
    refine ⟨mem_Rl.1 (hO.1 x h), _, hy, fun k hk hmk x' hx' h2 => ?_⟩
    rw [h0 hy hk, app_cstR empty_mem_omega] at hmk h2
    exact h1 x' hx' (h2.trans (rst_rst hmk))
  · have h1 := hy.app_mem empty_mem_omega
    have h2 : app y ∅ ⊆ succ (app y ∅) := fun z hz => mem_succ.2 (.inl hz)
    refine h _ h1 ?_ x (mem_Rl.2 hx) ?_
    · rwa [h0 hy h1]
    · rw [h0 hy h1, rst_rst h2]

/-! ### Suslin and co-Suslin sets -/

theorem SCS.subset (hE : SCS E) : E ⊆ Rl V := hE.1.subset

/-- Open sets are Suslin and co-Suslin. -/
theorem IsOpenR.scs (hO : IsOpenR O) : SCS O := ⟨hO.isSuslin, hO.isSuslin_compl⟩

theorem SCS.compl (hE : SCS E) : SCS (Rl V \ E) := ⟨hE.2, by rw [sdiff_sdiff_Rl hE.subset]; exact hE.1⟩

theorem SCS.inter (hE : SCS E) (hF : SCS F) : SCS (E ∩ F) := by
  refine ⟨hE.1.inter hF.1, ?_⟩
  rw [show Rl V \ (E ∩ F) = (Rl V \ E) ∪ (Rl V \ F) from SetModel.ext fun x => by simp only [mem_sdiff, mem_union, mem_inter]; tauto]
  exact hE.2.union hF.2

theorem SCS.union (hE : SCS E) (hF : SCS F) : SCS (E ∪ F) := by
  refine ⟨hE.1.union hF.1, ?_⟩
  rw [show Rl V \ (E ∪ F) = (Rl V \ E) ∩ (Rl V \ F) from SetModel.ext fun x => by simp only [mem_sdiff, mem_union, mem_inter]; tauto]
  exact hE.2.inter hF.2

theorem SCS.pre (hE : SCS E) (hf : IsCts f) : SCS (pre (Rl V) f E) := by
  refine ⟨hE.1.pre hf, ?_⟩
  rw [show Rl V \ SetModel.pre (Rl V) f E = SetModel.pre (Rl V) f (Rl V \ E) from SetModel.ext fun x => ?_]
  · exact hE.2.pre hf
  · rw [mem_sdiff, mem_pre, mem_pre, mem_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hf.1.app_mem h1, fun h3 => h2 ⟨h1, h3⟩⟩, fun ⟨h1, _, h2⟩ => ⟨h1, fun h3 => h2 h3.2⟩⟩

/-! ### Codes of continuous functions -/

/-- The first `n` digits of the halves of a real depend on its first `dbl n` digits. -/
theorem rst_halves_eq {x y n : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hn : n ∈ (omega : V)) (h : rst y (dbl n) = rst x (dbl n)) :
    rst (evn y) n = rst (evn x) n ∧ rst (odd y) n = rst (odd x) n := by
  have h1 := mem_omega_subset (dbl_mem hn)
  have h2 := mem_omega_subset hn
  have h3 : ∀ j, j ∈ dbl n → app y j = app x j := fun j hj => by rw [← (mem_Rl.1 hy).app_rst h1 hj, h, (mem_Rl.1 hx).app_rst h1 hj]
  constructor
  · refine ((mem_Rl.1 (evn_mem hy)).rst h2).ext ((mem_Rl.1 (evn_mem hx)).rst h2) fun j hj => ?_
    rw [(mem_Rl.1 (evn_mem hy)).app_rst h2 hj, (mem_Rl.1 (evn_mem hx)).app_rst h2 hj, app_evn (h2 j hj), app_evn (h2 j hj), h3 _ (dbl_lt' hn hj)]
  · refine ((mem_Rl.1 (odd_mem hy)).rst h2).ext ((mem_Rl.1 (odd_mem hx)).rst h2) fun j hj => ?_
    rw [(mem_Rl.1 (odd_mem hy)).app_rst h2 hj, (mem_Rl.1 (odd_mem hx)).app_rst h2 hj, app_odd (h2 j hj), app_odd (h2 j hj), h3 _ (dbl_lt hn j hj)]

/-- The preimage of a Suslin set under the function with the code `c` is Suslin. The function need not be continuous, since the code may leave digits undecided. -/
theorem IsSuslin.cf_pre {c : V} (hE : IsSuslin E) (hc : c ∈ Rl V) : IsSuslin (sep (Rl V) fun x => cf c x ∈ E) := by
  -- `N k n x`: the first `n` digits of `x` decide the digit `k` of the value
  let N : V → V → V → Prop := fun k n x => app c (pr k (encn x n)) ≠ ∅
  have hN : ∀ {k n x y}, x ∈ Rl V → y ∈ Rl V → n ∈ (omega : V) → rst y n = rst x n → (N k n y ↔ N k n x) := fun hx hy hn h => by
    show app c _ ≠ ∅ ↔ app c _ ≠ ∅
    rw [encn_congr hy hx hn h]
  let Φ : V → V := fun w => lam omega fun k => sUnion (app c (pr k (encn (evn w) (sUnion (app (odd w) k)))))
  have hp : ∀ {w k}, w ∈ Rl V → k ∈ (omega : V) → sUnion (app (odd w) k) ∈ (omega : V) := fun hw hk => sUnion_mem_omega ((mem_Rl.1 (odd_mem hw)).app_mem hk)
  have hΦa : ∀ {w k}, k ∈ (omega : V) → app (Φ w) k = sUnion (app c (pr k (encn (evn w) (sUnion (app (odd w) k))))) := fun hk => app_lam hk
  -- a bound for the digits of `w` on which the conditions depend
  have hdig : ∀ w, w ∈ Rl V → ∀ k, k ∈ (omega : V) → ∀ n, n ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ ∀ y, y ∈ Rl V → rst y m = rst w m →
      app (odd y) k = app (odd w) k ∧ rst (evn y) n = rst (evn w) n ∧ rst (evn y) (sUnion (app (odd w) k)) = rst (evn w) (sUnion (app (odd w) k)) :=
    fun w hw k hk n hn => by
      obtain ⟨M, hM, h1, h2⟩ := exists_omega_max (hp hw hk) hk
      obtain ⟨M', hM', h3, h4⟩ := exists_omega_max hn hM
      have h5 := (isOrd_of_mem_omega hM').1 _ h4
      refine ⟨dbl M', dbl_mem hM', fun y hy h => ?_⟩
      obtain ⟨h6, h7⟩ := rst_halves_eq hw hy hM' h
      refine ⟨?_, rst_eq_of_subset h3 h6, rst_eq_of_subset (fun z hz => h5 z (h1 z hz)) h6⟩
      have h8 := mem_omega_subset hM'
      rw [← (mem_Rl.1 (odd_mem hy)).app_rst h8 (h5 k h2), h7, (mem_Rl.1 (odd_mem hw)).app_rst h8 (h5 k h2)]
  have hΦ : IsCts (lam (Rl V) Φ) := isCts_of_digits (fun w hw => mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by
      rw [app_lam hk]; exact sUnion_mem_omega ((mem_Rl.1 hc).app_mem (pr_mem hk (encn_mem (evn_mem hw) (hp hw hk)))))) fun w hw k hk => by
    obtain ⟨m, hm, h⟩ := hdig w hw k hk k hk
    refine ⟨m, hm, fun y hy hyw => ?_⟩
    obtain ⟨h1, -, h2⟩ := h y hy hyw
    rw [hΦa hk, hΦa hk, h1, encn_congr (evn_mem hy) (evn_mem hw) (hp hw hk) h2]
  -- the open set of the pairs of a real `x` and a real that is not the sequence of the numbers of digits of `x` that are used
  let B : V → V → V → Prop := fun k n w => (app (odd w) k = ∅ ∧ N k n (evn w)) ∨
    (app (odd w) k ≠ ∅ ∧ (¬ N k (sUnion (app (odd w) k)) (evn w) ∨ n ∈ sUnion (app (odd w) k) ∧ N k n (evn w)))
  let O : V := sep (Rl V) fun w => ∃ k, k ∈ (omega : V) ∧ ∃ n, n ∈ (omega : V) ∧ B k n w
  have hO : IsOpenR O := by
    refine ⟨fun w hw => ((mem_sep).1 hw).1, fun w hw => ?_⟩
    obtain ⟨hw, k, hk, n, hn, hB⟩ := (mem_sep).1 hw
    obtain ⟨m, hm, h⟩ := hdig w hw k hk n hn
    refine ⟨m, hm, fun y hy hyw => (mem_sep).2 ⟨hy, k, hk, n, hn, ?_⟩⟩
    obtain ⟨h1, h2, h3⟩ := h y hy hyw
    show (_ ∧ _) ∨ _
    rw [h1, hN (evn_mem hw) (evn_mem hy) hn h2, hN (evn_mem hw) (evn_mem hy) (hp hw hk) h3]
    exact hB
  have hBO : ∀ {w}, w ∈ Rl V \ O → ∀ k, k ∈ (omega : V) → ∀ n, n ∈ (omega : V) → ¬ B k n w := fun hw k hk n hn h =>
    (mem_sdiff.1 hw).2 ((mem_sep).2 ⟨(mem_sdiff.1 hw).1, k, hk, n, hn, h⟩)
  rw [show sep (Rl V) (fun x => cf c x ∈ E) = sep (Rl V) (fun x => ∃ m, m ∈ Rl V ∧ jn x m ∈ SetModel.pre (Rl V) (lam (Rl V) Φ) E ∩ (Rl V \ O)) from
    SetModel.ext fun x => ?_]
  · exact ((hE.pre hΦ).inter hO.isSuslin_compl).ex
  rw [mem_sep, mem_sep]
  refine and_congr_right fun hx => ?_
  -- the value of `Φ` outside `O`
  have key : ∀ m, m ∈ Rl V → jn x m ∈ Rl V \ O → Φ (jn x m) = cf c x := fun m hm h => by
    have hw := jn_mem hx hm
    have h1 : app (lam (Rl V) Φ) (jn x m) = Φ (jn x m) := app_lam hw
    refine Rl_ext (h1 ▸ hΦ.1.app_mem hw) (cf_mem hc hx) fun k hk => ?_
    have h2 := hBO h k hk
    have h3 := hp hw hk
    rw [hΦa hk, app_cf hk]
    simp only [B, evn_jn hx hm, odd_jn hx hm] at h2 h3 ⊢
    by_cases h4 : app m k = ∅
    · have h5 : ∀ n, n ∈ (omega : V) → app c (pr k (encn x n)) = ∅ := fun n hn => by_contra fun h5 => h2 n hn (.inl ⟨h4, h5⟩)
      rw [h5 _ h3, h5 _ (dcd_mem c x k)]
    · rw [show dcd c x k = sUnion (app m k) from (lst_eq_iff.2 (.inl ⟨isOrd_of_mem_omega h3, ⟨h3, by_contra fun h5 => h2 _ h3 (.inr ⟨h4, .inl h5⟩)⟩,
        fun n hn h5 => h2 n h5.1 (.inr ⟨h4, .inr ⟨hn, h5.2⟩⟩)⟩)).symm]
  constructor
  · intro h
    obtain ⟨m, hm, h1⟩ := exists_fn_of_unique (R := fun k v => ((∀ n, n ∈ (omega : V) → app c (pr k (encn x n)) = ∅) ∧ v = ∅) ∨
      ((∃ n, n ∈ (omega : V) ∧ app c (pr k (encn x n)) ≠ ∅) ∧ v = succ (dcd c x k))) (omega : V) (fun k _ => by
        by_cases h1 : ∃ n, n ∈ (omega : V) ∧ app c (pr k (encn x n)) ≠ ∅
        · exact ⟨_, .inr ⟨h1, rfl⟩⟩
        · exact ⟨_, .inl ⟨fun n hn => by_contra fun h2 => h1 ⟨n, hn, h2⟩, rfl⟩⟩)
      (by
        rintro k - v w (⟨h1, rfl⟩ | ⟨h1, rfl⟩) (⟨h2, rfl⟩ | ⟨h2, rfl⟩)
        · rfl
        · obtain ⟨n, hn, h2⟩ := h2; exact (h2 (h1 n hn)).elim
        · obtain ⟨n, hn, h1⟩ := h1; exact (h1 (h2 n hn)).elim
        · rfl)
    have hm' : m ∈ Rl V := mem_Rl.2 (hm.isFunc fun k hk => by
      rcases h1 k hk with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
      · exact empty_mem_omega
      · exact succ_mem_omega (dcd_mem c x k))
    have hw := jn_mem hx hm'
    have h2 : jn x m ∈ Rl V \ O := mem_sdiff.2 ⟨hw, fun h2 => by
      obtain ⟨-, k, hk, n, hn, h3⟩ := (mem_sep).1 h2
      simp only [B, evn_jn hx hm', odd_jn hx hm'] at h3
      rcases h1 k hk with ⟨h4, h5⟩ | ⟨⟨n', hn', h4⟩, h5⟩
      · rcases h3 with ⟨-, h3⟩ | ⟨h3, -⟩
        · exact h3 (h4 n hn)
        · exact h3 h5
      · have h6 := lst_spec (P := fun n => n ∈ (omega : V) ∧ app c (pr k (encn x n)) ≠ ∅) (isOrd_of_mem_omega hn') ⟨hn', h4⟩
        rw [h5, sUnion_succ (isOrd_of_mem_omega (dcd_mem c x k)).1] at h3
        rcases h3 with ⟨h3, -⟩ | ⟨-, h3 | ⟨h3, h7⟩⟩
        · exact succ_ne_empty _ h3
        · exact h3 h6.2.1.2
        · exact h6.2.2 n h3 ⟨hn, h7⟩⟩
    refine ⟨m, hm', mem_inter.2 ⟨mem_pre.2 ⟨hw, ?_⟩, h2⟩⟩
    rw [app_lam hw, key m hm' h2]; exact h
  · rintro ⟨m, hm, h⟩
    obtain ⟨h1, h2⟩ := mem_inter.1 h
    have h3 := (mem_pre.1 h1).2
    rwa [app_lam (jn_mem hx hm), key m hm h2] at h3

/-- The preimage of a Suslin and co-Suslin set under the function with the code `c`. -/
theorem SCS.cf_pre {c : V} (hE : SCS E) (hc : c ∈ Rl V) : SCS (sep (Rl V) fun x => cf c x ∈ E) := by
  refine ⟨hE.1.cf_pre hc, ?_⟩
  rw [show Rl V \ sep (Rl V) (fun x => cf c x ∈ E) = sep (Rl V) (fun x => cf c x ∈ Rl V \ E) from SetModel.ext fun x => ?_]
  · exact hE.2.cf_pre hc
  · rw [mem_sdiff, mem_sep, mem_sep, mem_sdiff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, cf_mem hc h1, fun h3 => h2 ⟨h1, h3⟩⟩, fun ⟨h1, _, h2⟩ => ⟨h1, fun h3 => h2 h3.2⟩⟩

/-- The set with the code `r` relative to a Suslin and co-Suslin set, for each real `r`. -/
theorem SCS.of_code {r : V} (hE : SCS E) (hr : r ∈ Rl V) : SCS (sep (Rl V) fun x => tg r = ∅ ↔ cf (odd r) x ∈ E) := by
  have h1 := hE.cf_pre (odd_mem hr)
  by_cases h : tg r = ∅
  · rwa [show sep (Rl V) (fun x => tg r = ∅ ↔ cf (odd r) x ∈ E) = sep (Rl V) (fun x => cf (odd r) x ∈ E) from SetModel.ext fun x => by
      rw [mem_sep, mem_sep, iff_true_left h]]
  · have h2 := h1.compl
    rwa [show Rl V \ sep (Rl V) (fun x => cf (odd r) x ∈ E) = sep (Rl V) (fun x => tg r = ∅ ↔ cf (odd r) x ∈ E) from SetModel.ext fun x => by
      rw [mem_sdiff, mem_sep, mem_sep, iff_false_left h]
      exact ⟨fun ⟨h3, h4⟩ => ⟨h3, fun h5 => h4 ⟨h3, h5⟩⟩, fun ⟨h3, h4⟩ => ⟨h3, fun h5 => h4 h5.2⟩⟩] at h2

end ZF

end SetModel
