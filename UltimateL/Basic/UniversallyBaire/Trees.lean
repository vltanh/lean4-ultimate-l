module

public import UltimateL.Basic.SetTheory.Uniform
public import UltimateL.Basic.SetTheory.EndEmbedding
public import UltimateL.Basic.SetTheory.Mostowski

/-!
# Trees of finite sequences and their projections

`Rl` is the set of the reals of a model of set theory: the functions from `ω` to `ω`. A tree on `ω × Y` is a set of pairs of finite
sequences of the same length, closed under restriction (`IsTreeOn`), and `proj T Y` is the set of the reals `x` such that for
some `y : ω → Y` all pairs `(x ↾ n, y ↾ n)` belong to `T`.

An end embedding of a model of ZFC in a model of ZF preserves and reflects the existence of infinite branches (`EndEmb.desc_iff`), hence
membership in a projection (`EndEmb.mem_proj_iff`) and the disjointness of two projections (`EndEmb.disjoint_proj`).
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### Restrictions and sets of functions -/

/-- The restriction of the function `f` to `a`. -/
noncomputable def rst (f a : V) : V := sep f fun p => ∃ x, x ∈ a ∧ ∃ y, p = opair x y

@[defn] protected theorem DT.rst {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => rst (f c) (g c) := by
  unfold SetModel.rst; prove_def

theorem opair_mem_rst {f a x y : V} : opair x y ∈ rst f a ↔ opair x y ∈ f ∧ x ∈ a := by
  rw [rst, mem_sep]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨x, h, y, rfl⟩⟩
  rintro ⟨x', h, y', e⟩
  exact (opair_inj.1 e).1 ▸ h

theorem rst_subset {f a : V} : rst f a ⊆ f := fun _ h => ((mem_sep).1 h).1

theorem mem_rst_iff {f a p : V} : p ∈ rst f a ↔ p ∈ f ∧ ∃ x, x ∈ a ∧ ∃ y, p = opair x y := by rw [rst, mem_sep]

/-- The set of the functions from `x` to `y`. -/
noncomputable def funcs (x y : V) : V := sep (power (prod x y)) fun f => IsFunc f x y

@[defn] protected theorem DT.funcs {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => funcs (f c) (g c) := by
  unfold SetModel.funcs; prove_def

@[simp] theorem mem_funcs {f x y : V} : f ∈ funcs x y ↔ IsFunc f x y := by
  rw [funcs, mem_sep, mem_power]
  exact and_iff_right_of_imp fun h => h.1

theorem IsFunc.rst {f x y a : V} (hf : IsFunc f x y) (ha : a ⊆ x) : IsFunc (rst f a) a y := by
  refine ⟨fun p hp => ?_, fun u hu => ?_⟩
  · obtain ⟨h1, u, hu, w, rfl⟩ := mem_rst_iff.1 hp
    exact opair_mem_prod.2 ⟨hu, (opair_mem_prod.1 (hf.1 _ h1)).2⟩
  · refine ⟨app f u, opair_mem_rst.2 ⟨hf.opair_app_mem (ha u hu), hu⟩, fun w hw => ?_⟩
    exact (hf.opair_mem_iff (ha u hu)).1 (opair_mem_rst.1 hw).1

theorem IsFunc.app_rst {f x y a u : V} (hf : IsFunc f x y) (ha : a ⊆ x) (hu : u ∈ a) : app (SetModel.rst f a) u = app f u :=
  ((hf.rst ha).opair_mem_iff hu).1 (opair_mem_rst.2 ⟨hf.opair_app_mem (ha u hu), hu⟩) |>.symm

theorem rst_rst {f a b : V} (h : a ⊆ b) : rst (rst f b) a = rst f a := ext fun p => by
  rw [mem_rst_iff, mem_rst_iff, mem_rst_iff]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, x, hx, h2⟩ => ⟨⟨h1, x, h x hx, h2⟩, x, hx, h2⟩⟩

theorem IsFunc.rst_self {f x y : V} (hf : IsFunc f x y) : SetModel.rst f x = f := SetModel.ext fun p => by
  rw [mem_rst_iff]
  refine and_iff_left_of_imp fun hp => ?_
  obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (hf.1 _ hp)
  exact ⟨a, ha, b, rfl⟩

theorem mem_omega_subset {n : V} (hn : n ∈ (omega : V)) : n ⊆ omega := isOrd_omega.1 n hn

/-- Two functions on `ω` with the same finite restrictions are equal. -/
theorem IsFunc.eq_of_rst {f g y z : V} (hf : IsFunc f omega y) (hg : IsFunc g omega z)
    (h : ∀ n, n ∈ (omega : V) → SetModel.rst f n = SetModel.rst g n) : f = g := hf.ext hg fun k hk => by
  have h1 := mem_omega_subset (succ_mem_omega hk)
  have h2 : k ∈ succ k := by simp
  rw [← hf.app_rst h1 h2, ← hg.app_rst h1 h2, h _ (succ_mem_omega hk)]

theorem sUnion_succ {n : V} (hn : IsTrans n) : sUnion (succ n) = n := ext fun z => by
  rw [mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    rcases mem_succ.1 hy with h | rfl
    · exact hn y h z hz
    · exact hz
  · exact fun hz => ⟨n, by simp, hz⟩

/-- Recursion along `ω`, for a definable operation that depends on the stage. -/
theorem exists_rec_omega (s₀ : V) {T : V → V → V} (hT : DT fun c : Fin 2 → V => T (c 0) (c 1)) :
    ∃ f, IsFn f omega ∧ app f ∅ = s₀ ∧ ∀ n, n ∈ (omega : V) → app f (succ n) = T n (app f n) := by
  classical
  have hT' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => T (f c) (g c) :=
    fun hf hg => hT.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  let s : V → V := recV fun n g => if n = ∅ then s₀ else T (sUnion n) (app g (sUnion n))
  have hs : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => s (f c) := fun hf => by prove_def
  refine ⟨lam omega s, isFn_lam _, ?_, fun n hn => ?_⟩
  · rw [app_lam empty_mem_omega]
    change recV _ _ = _
    rw [recV_eq, ite_eq_left rfl]
  · rw [app_lam hn, app_lam (succ_mem_omega hn)]
    change recV _ _ = _
    rw [recV_eq, ite_eq_right (succ_ne_empty n), sUnion_succ (isOrd_of_mem_omega hn).1, app_lam (by simp)]

/-! ### Infinite descending sequences -/

/-- The relation `r` has an infinite descending sequence. -/
def Desc (r : V) : Prop := ∃ f, IsFn f omega ∧ ∀ n, n ∈ (omega : V) → opair (app f (succ n)) (app f n) ∈ r

@[defn] protected theorem DP.desc {f : (Fin n → V) → V} (hf : DT f) : DP fun c => Desc (f c) := by
  unfold SetModel.Desc; prove_def

/-- No function descends in the membership relation. -/
theorem not_descending {c f : V} (h : ∀ n, n ∈ (omega : V) → app c (app f (succ n)) ∈ app c (app f n)) : False := by
  let B := repl omega fun n => app c (app f n)
  have hB : ∀ z, z ∈ B ↔ ∃ n, n ∈ (omega : V) ∧ z = app c (app f n) := fun z => mem_repl
  obtain ⟨y, hy, h1⟩ := exists_disjoint (x := B) (nonempty_iff.2 ⟨_, (hB _).2 ⟨∅, empty_mem_omega, rfl⟩⟩)
  obtain ⟨n, hn, rfl⟩ := (hB y).1 hy
  exact h1 _ (h n hn) ((hB _).2 ⟨_, succ_mem_omega hn, rfl⟩)

/-! ### Trees -/

variable (V) in
/-- The set of the reals: the functions from `ω` to `ω`. -/
noncomputable def Rl : V := funcs omega omega

@[defn] protected theorem DT.Rl : DT fun _ : Fin n → V => Rl V := .const _

@[simp] theorem mem_Rl {x : V} : x ∈ Rl V ↔ IsFunc x omega omega := mem_funcs

/-- `T` is a tree on `ω × Y`: a set of pairs of finite sequences of the same length, closed under restriction. -/
def IsTreeOn (T Y : V) : Prop :=
  (∀ z, z ∈ T → ∃ n, n ∈ (omega : V) ∧ ∃ s, ∃ t, IsFunc s n omega ∧ IsFunc t n Y ∧ z = opair s t) ∧
    ∀ s t n, opair s t ∈ T → n ∈ (omega : V) → opair (rst s n) (rst t n) ∈ T

@[defn] protected theorem DP.isTreeOn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsTreeOn (f c) (g c) := by unfold SetModel.IsTreeOn; prove_def

/-- `y` is a branch of `T` over the real `x`. -/
def IsBranch (T Y x y : V) : Prop := IsFunc y omega Y ∧ ∀ n, n ∈ (omega : V) → opair (rst x n) (rst y n) ∈ T

@[defn] protected theorem DP.isBranch {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => IsBranch (f c) (g c) (h c) (k c) := by unfold SetModel.IsBranch; prove_def

/-- The projection of a tree on `ω × Y`: the reals `x` with a branch over `x`. -/
noncomputable def proj (T Y : V) : V := sep (Rl V) fun x => ∃ y, IsBranch T Y x y

@[defn] protected theorem DT.proj {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => proj (f c) (g c) := by
  unfold SetModel.proj; prove_def

theorem mem_proj {T Y x : V} : x ∈ proj T Y ↔ IsFunc x omega omega ∧ ∃ y, IsBranch T Y x y := by
  rw [proj, mem_sep, mem_Rl]

theorem IsTreeOn.exists_of_mem {T Y s t : V} (hT : IsTreeOn T Y) (h : opair s t ∈ T) :
    ∃ n, n ∈ (omega : V) ∧ IsFunc s n omega ∧ IsFunc t n Y := by
  obtain ⟨n, hn, s', t', h1, h2, h3⟩ := hT.1 _ h
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
  exact ⟨n, hn, h1, h2⟩

/-- Finite sequences of increasing length, each a restriction of the next one, have a common extension. -/
theorem exists_glue {c Y : V} (hc : ∀ i, i ∈ (omega : V) → dom (app c i) ∈ (omega : V) ∧ IsFunc (app c i) (dom (app c i)) Y ∧
    dom (app c (succ i)) = succ (dom (app c i)) ∧ app c i = rst (app c (succ i)) (dom (app c i))) :
    ∃ x, IsFunc x omega Y ∧ (∀ i, i ∈ (omega : V) → app c i = rst x (dom (app c i))) ∧
      ∀ i, i ∈ (omega : V) → i ⊆ dom (app c i) := by
  have h1 : ∀ i, i ∈ (omega : V) → i ⊆ dom (app c i) := fun i hi => by
    refine omega_induction (P := fun i => i ⊆ dom (app c i)) (by prove_def) (fun z hz => (notMem_empty z hz).elim)
      (fun i hi ih => ?_) hi
    rw [(hc i hi).2.2.1]
    have h2 := isOrd_of_mem_omega (hc i hi).1
    intro z hz
    rcases mem_succ.1 hz with h | rfl
    · exact mem_succ.2 (.inl (ih z h))
    · exact ((isOrd_of_mem_omega hi).mem_succ_iff h2).2 ih
  have h2 : ∀ j, j ∈ (omega : V) → ∀ i, i ∈ j → ∀ k, k ∈ dom (app c i) →
      k ∈ dom (app c j) ∧ app (app c j) k = app (app c i) k := fun j hj => by
    refine omega_induction (P := fun j => ∀ i, i ∈ j → ∀ k, k ∈ dom (app c i) →
      k ∈ dom (app c j) ∧ app (app c j) k = app (app c i) k) (by prove_def) (fun i hi => (notMem_empty i hi).elim)
      (fun j hj ih i hi k hk => ?_) hj
    obtain ⟨-, h3, h4, h5⟩ := hc j hj
    have h6 : ∀ k, k ∈ dom (app c j) → k ∈ dom (app c (succ j)) ∧ app (app c (succ j)) k = app (app c j) k := fun k hk => by
      have h7 : dom (app c j) ⊆ dom (app c (succ j)) := by rw [h4]; exact fun z hz => mem_succ.2 (.inl hz)
      refine ⟨h7 k hk, ?_⟩
      have := (hc _ (succ_mem_omega hj)).2.1.app_rst h7 hk
      rw [← this, ← h5]
    rcases mem_succ.1 hi with h | rfl
    · obtain ⟨h7, h8⟩ := ih i h k hk
      exact ⟨(h6 k h7).1, (h6 k h7).2.trans h8⟩
    · exact h6 k hk
  have h3 : ∀ i j k, i ∈ (omega : V) → j ∈ (omega : V) → k ∈ dom (app c i) → k ∈ dom (app c j) →
      app (app c i) k = app (app c j) k := fun i j k hi hj hki hkj => by
    rcases (isOrd_of_mem_omega hi).trichotomy (isOrd_of_mem_omega hj) with h | rfl | h
    · exact (h2 j hj i h k hki).2.symm
    · rfl
    · exact (h2 i hi j h k hkj).2
  let x : V := lam omega fun k => app (app c (succ k)) k
  have h4 : ∀ k, k ∈ (omega : V) → k ∈ dom (app c (succ k)) := fun k hk => h1 _ (succ_mem_omega hk) k (by simp)
  have hx : IsFunc x omega Y := (isFn_lam _).isFunc fun k hk => by
    rw [app_lam hk]; exact (hc _ (succ_mem_omega hk)).2.1.app_mem (h4 k hk)
  refine ⟨x, hx, fun i hi => ?_, h1⟩
  have h5 := mem_omega_subset (hc i hi).1
  refine (hc i hi).2.1.ext (hx.rst h5) fun k hk => ?_
  rw [hx.app_rst h5 hk, app_lam (h5 k hk)]
  exact h3 _ _ _ hi (succ_mem_omega (h5 k hk)) hk (h4 k (h5 k hk))

/-- The relation "one step longer, in the tree `T` over `x`" on finite sequences. -/
noncomputable def stepR (T x : V) : V := sep (prod (ran T) (ran T)) fun z => ∃ t, ∃ t', z = opair t' t ∧
  dom t ∈ (omega : V) ∧ dom t' = succ (dom t) ∧ t = rst t' (dom t) ∧ opair (rst x (dom t)) t ∈ T ∧
    opair (rst x (dom t')) t' ∈ T

theorem mem_stepR {T x t t' : V} : opair t' t ∈ stepR T x ↔ dom t ∈ (omega : V) ∧ dom t' = succ (dom t) ∧
    t = rst t' (dom t) ∧ opair (rst x (dom t)) t ∈ T ∧ opair (rst x (dom t')) t' ∈ T := by
  rw [stepR, mem_sep, opair_mem_prod]
  constructor
  · rintro ⟨-, t₁, t₁', h, h1⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    exact h1
  · exact fun h => ⟨⟨mem_ran.2 ⟨_, h.2.2.2.2⟩, mem_ran.2 ⟨_, h.2.2.2.1⟩⟩, t, t', rfl, h⟩

/-- A real is in the projection of a tree when the tree over it has an infinite descending sequence. -/
theorem mem_proj_iff_desc {T Y x : V} (hT : IsTreeOn T Y) (hx : IsFunc x omega omega) :
    x ∈ proj T Y ↔ Desc (stepR T x) := by
  rw [mem_proj, and_iff_right hx]
  constructor
  · rintro ⟨y, hy, h⟩
    refine ⟨lam omega fun n => rst y n, isFn_lam _, fun n hn => ?_⟩
    have h1 := (hy.rst (mem_omega_subset hn)).dom_eq
    have h2 := (hy.rst (mem_omega_subset (succ_mem_omega hn))).dom_eq
    rw [app_lam hn, app_lam (succ_mem_omega hn), mem_stepR, h1, h2]
    exact ⟨hn, rfl, (rst_rst fun z hz => mem_succ.2 (.inl hz)).symm, h n hn, h _ (succ_mem_omega hn)⟩
  · rintro ⟨c, -, hc⟩
    have hc' := fun i hi => mem_stepR.1 (hc i hi)
    have h0 : ∀ i, i ∈ (omega : V) → IsFunc (app c i) (dom (app c i)) Y := fun i hi => by
      obtain ⟨m, -, -, h1⟩ := hT.exists_of_mem (hc' i hi).2.2.2.1
      rw [h1.dom_eq]; exact h1
    obtain ⟨y, hy, h1, h2⟩ := exists_glue (Y := Y) fun i hi => ⟨(hc' i hi).1, h0 i hi, (hc' i hi).2.1, (hc' i hi).2.2.1⟩
    refine ⟨y, hy, fun n hn => ?_⟩
    have h3 := hT.2 _ _ n (hc' n hn).2.2.2.1 hn
    rwa [h1 n hn, rst_rst (h2 n hn), (hy.rst (mem_omega_subset (hc' n hn).1)).dom_eq, rst_rst (h2 n hn)] at h3

/-- The relation "one step longer, in both trees" on triples of finite sequences. -/
noncomputable def stepR₂ (S T : V) : V :=
  sep (prod (prod (dom S) (prod (ran S) (ran T))) (prod (dom S) (prod (ran S) (ran T)))) fun z =>
    ∃ s, ∃ t, ∃ u, ∃ s', ∃ t', ∃ u', z = opair (opair s' (opair t' u')) (opair s (opair t u)) ∧ dom s ∈ (omega : V) ∧
      dom t = dom s ∧ dom u = dom s ∧ dom s' = succ (dom s) ∧ dom t' = succ (dom s) ∧ dom u' = succ (dom s) ∧
      s = rst s' (dom s) ∧ t = rst t' (dom s) ∧ u = rst u' (dom s) ∧ opair s t ∈ S ∧ opair s u ∈ T ∧ opair s' t' ∈ S ∧
      opair s' u' ∈ T

/-- Two trees have intersecting projections when the tree of pairs of branches over the same real has an infinite descending
sequence. -/
theorem exists_mem_proj_iff_desc {S T Y Z : V} (hS : IsTreeOn S Y) (hT : IsTreeOn T Z) :
    (∃ x, x ∈ proj S Y ∧ x ∈ proj T Z) ↔ Desc (stepR₂ S T) := by
  constructor
  · rintro ⟨x, h1, h2⟩
    obtain ⟨hx, y, hy, h3⟩ := mem_proj.1 h1
    obtain ⟨-, z, hz, h4⟩ := mem_proj.1 h2
    refine ⟨lam omega fun n => opair (rst x n) (opair (rst y n) (rst z n)), isFn_lam _, fun n hn => ?_⟩
    have hd : ∀ {y Y n : V}, IsFunc y omega Y → n ∈ (omega : V) → dom (rst y n) = n := fun hy hn =>
      (hy.rst (mem_omega_subset hn)).dom_eq
    have hn' := succ_mem_omega hn
    have hr : ∀ y : V, rst y n = rst (rst y (succ n)) n := fun y => (rst_rst fun z hz => mem_succ.2 (.inl hz)).symm
    rw [app_lam hn, app_lam hn', stepR₂, mem_sep]
    refine ⟨?_, _, _, _, _, _, _, rfl, ?_⟩
    · simp only [opair_mem_prod]
      exact ⟨⟨mem_dom.2 ⟨_, h3 _ hn'⟩, mem_ran.2 ⟨_, h3 _ hn'⟩, mem_ran.2 ⟨_, h4 _ hn'⟩⟩,
        mem_dom.2 ⟨_, h3 _ hn⟩, mem_ran.2 ⟨_, h3 _ hn⟩, mem_ran.2 ⟨_, h4 _ hn⟩⟩
    · rw [hd hx hn, hd hy hn, hd hz hn, hd hx hn', hd hy hn', hd hz hn']
      exact ⟨hn, rfl, rfl, rfl, rfl, rfl, hr x, hr y, hr z, h3 n hn, h4 n hn, h3 _ hn', h4 _ hn'⟩
  · rintro ⟨c, -, hc⟩
    have hc' : ∀ i, i ∈ (omega : V) → ∃ s t u s' t' u', app c i = opair s (opair t u) ∧
        app c (succ i) = opair s' (opair t' u') ∧ dom s ∈ (omega : V) ∧ dom t = dom s ∧ dom u = dom s ∧
        dom s' = succ (dom s) ∧ dom t' = succ (dom s) ∧ dom u' = succ (dom s) ∧ s = rst s' (dom s) ∧
        t = rst t' (dom s) ∧ u = rst u' (dom s) ∧ opair s t ∈ S ∧ opair s u ∈ T := fun i hi => by
      obtain ⟨-, s, t, u, s', t', u', h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -⟩ := (mem_sep).1 (hc i hi)
      obtain ⟨e1, e2⟩ := opair_inj.1 h
      exact ⟨s, t, u, s', t', u', e2, e1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    -- the three components
    let c₁ : V := lam omega fun i => pfst (app c i)
    let c₂ : V := lam omega fun i => pfst (psnd (app c i))
    let c₃ : V := lam omega fun i => psnd (psnd (app c i))
    have e1 : ∀ i, i ∈ (omega : V) → app c₁ i = pfst (app c i) := fun i hi => app_lam hi
    have e2 : ∀ i, i ∈ (omega : V) → app c₂ i = pfst (psnd (app c i)) := fun i hi => app_lam hi
    have e3 : ∀ i, i ∈ (omega : V) → app c₃ i = psnd (psnd (app c i)) := fun i hi => app_lam hi
    have key : ∀ i, i ∈ (omega : V) → (dom (app c₁ i) ∈ (omega : V) ∧ IsFunc (app c₁ i) (dom (app c₁ i)) omega ∧
        dom (app c₁ (succ i)) = succ (dom (app c₁ i)) ∧ app c₁ i = rst (app c₁ (succ i)) (dom (app c₁ i))) ∧
        (dom (app c₂ i) ∈ (omega : V) ∧ IsFunc (app c₂ i) (dom (app c₂ i)) Y ∧
        dom (app c₂ (succ i)) = succ (dom (app c₂ i)) ∧ app c₂ i = rst (app c₂ (succ i)) (dom (app c₂ i))) ∧
        (dom (app c₃ i) ∈ (omega : V) ∧ IsFunc (app c₃ i) (dom (app c₃ i)) Z ∧
        dom (app c₃ (succ i)) = succ (dom (app c₃ i)) ∧ app c₃ i = rst (app c₃ (succ i)) (dom (app c₃ i))) ∧
        dom (app c₂ i) = dom (app c₁ i) ∧ dom (app c₃ i) = dom (app c₁ i) ∧
        opair (app c₁ i) (app c₂ i) ∈ S ∧ opair (app c₁ i) (app c₃ i) ∈ T := fun i hi => by
      obtain ⟨s, t, u, s', t', u', a1, a2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hc' i hi
      have hi' := succ_mem_omega hi
      rw [e1 i hi, e2 i hi, e3 i hi, e1 _ hi', e2 _ hi', e3 _ hi', a1, a2]
      simp only [pfst_opair, psnd_opair]
      obtain ⟨m, -, b1, b2⟩ := hS.exists_of_mem h10
      obtain ⟨m', -, b3, b4⟩ := hT.exists_of_mem h11
      refine ⟨⟨h1, b1.dom_eq ▸ b1, h4, h7⟩, ⟨h2 ▸ h1, b2.dom_eq ▸ b2, h2 ▸ h5, h2 ▸ h8⟩,
        ⟨h3 ▸ h1, b4.dom_eq ▸ b4, h3 ▸ h6, h3 ▸ h9⟩, h2, h3, h10, h11⟩
    obtain ⟨x, hx, x1, x2⟩ := exists_glue (Y := omega) fun i hi => (key i hi).1
    obtain ⟨y, hy, y1, y2⟩ := exists_glue (Y := Y) fun i hi => (key i hi).2.1
    obtain ⟨z, hz, z1, z2⟩ := exists_glue (Y := Z) fun i hi => (key i hi).2.2.1
    refine ⟨x, mem_proj.2 ⟨hx, y, hy, fun n hn => ?_⟩, mem_proj.2 ⟨hx, z, hz, fun n hn => ?_⟩⟩
    · have h3 := hS.2 _ _ n (key n hn).2.2.2.2.2.1 hn
      rwa [x1 n hn, y1 n hn, rst_rst (x2 n hn), rst_rst (y2 n hn)] at h3
    · have h3 := hT.2 _ _ n (key n hn).2.2.2.2.2.2 hn
      rwa [x1 n hn, z1 n hn, rst_rst (x2 n hn), rst_rst (z2 n hn)] at h3

/-! ### Dependent choice -/

/-- A sequence of dependent choices, from a function that makes the choices. -/
theorem exists_dc_of_fn {S s₀ C : V} {R : V → V → V → Prop} (hR : DP fun c : Fin 3 → V => R (c 0) (c 1) (c 2)) (h0 : s₀ ∈ S)
    (hC : ∀ n, n ∈ (omega : V) → ∀ x, x ∈ S → app C (opair n x) ∈ S ∧ R n x (app C (opair n x))) :
    ∃ f, IsFunc f omega S ∧ app f ∅ = s₀ ∧ ∀ n, n ∈ (omega : V) → R n (app f n) (app f (succ n)) := by
  have hR' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => R (f c) (g c) (h c) :=
    fun hf hg hh => (hR.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  obtain ⟨f, hf, h1, h2⟩ := exists_rec_omega s₀ (T := fun n x => app C (opair n x)) (by prove_def)
  have hS : ∀ n, n ∈ (omega : V) → app f n ∈ S := fun n hn => by
    refine omega_induction (P := fun n => app f n ∈ S) (by prove_def) (h1 ▸ h0) (fun n hn ih => ?_) hn
    rw [h2 n hn]
    exact (hC n hn _ ih).1
  exact ⟨f, hf.isFunc hS, h1, fun n hn => by rw [h2 n hn]; exact (hC n hn _ (hS n hn)).2⟩

/-- **Dependent choice** in a set that injects into an ordinal, for a relation that depends on the stage. -/
theorem exists_dc_of_leC_ord {S α s₀ : V} (hα : IsOrd α) (hSα : S ≼ᶜ α) {R : V → V → V → Prop} (hR : DP fun c : Fin 3 → V => R (c 0) (c 1) (c 2))
    (h0 : s₀ ∈ S) (h : ∀ n, n ∈ (omega : V) → ∀ x, x ∈ S → ∃ y, y ∈ S ∧ R n x y) :
    ∃ f, IsFunc f omega S ∧ app f ∅ = s₀ ∧ ∀ n, n ∈ (omega : V) → R n (app f n) (app f (succ n)) := by
  have hR' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => R (f c) (g c) (h c) :=
    fun hf hg hh => (hR.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  obtain ⟨C, -, hC⟩ := exists_fn_of_leC_ord hα hSα (R := fun z y => R (pfst z) (psnd z) y) (prod omega S) fun z hz => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
    simpa using h a ha b hb
  exact exists_dc_of_fn hR h0 fun n hn x hx => by simpa using hC _ (opair_mem_prod.2 ⟨hn, hx⟩)

end ZF

/-! ### Dependent choice and descending sequences in models of ZFC -/

section ZFC

variable [IsZFC V]

/-- **Dependent choice**, for a relation that depends on the stage. -/
theorem exists_dc {S s₀ : V} {R : V → V → V → Prop} (hR : DP fun c : Fin 3 → V => R (c 0) (c 1) (c 2)) (h0 : s₀ ∈ S)
    (h : ∀ n, n ∈ (omega : V) → ∀ x, x ∈ S → ∃ y, y ∈ S ∧ R n x y) :
    ∃ f, IsFunc f omega S ∧ app f ∅ = s₀ ∧ ∀ n, n ∈ (omega : V) → R n (app f n) (app f (succ n)) := by
  have hR' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => R (f c) (g c) (h c) :=
    fun hf hg hh => (hR.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  obtain ⟨C, -, hC⟩ := exists_fn (R := fun z y => y ∈ S ∧ R (pfst z) (psnd z) y) (prod omega S) fun z hz => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
    simpa using h a ha b hb
  exact exists_dc_of_fn hR h0 fun n hn x hx => by simpa using hC _ (opair_mem_prod.2 ⟨hn, hx⟩)

/-- A relation without infinite descending sequences has a collapsing function. -/
theorem exists_collapse_of_not_desc {r : V} (h : ¬ Desc r) :
    ∃ c : V, ∀ x y, opair y x ∈ r → app c y ∈ app c x := by
  let S := sUnion (sUnion r)
  obtain ⟨c, hc⟩ := exists_collapse (S := S) (R := fun y x => opair y x ∈ r) (by prove_def) fun B hB ⟨x₀, hx₀⟩ => by
    by_contra hcon
    push Not at hcon
    obtain ⟨f, hf, -, h1⟩ := exists_dc (S := B) (R := fun _ x y => opair y x ∈ r) (by prove_def) hx₀
      fun _ _ x hx => hcon x hx
    exact h ⟨f, hf.isFn, h1⟩
  exact ⟨c, fun x y hyx => (hc x (mem_sUnion_sUnion_right hyx) _).2 ⟨y, mem_sUnion_sUnion_left hyx, hyx, rfl⟩⟩

/-- The existence of an infinite descending sequence is absolute for end embeddings. -/
theorem EndEmb.desc_iff {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZFC W] [IsZF U] (e : EndEmb W U)
    {r : W} : Desc (e r) ↔ Desc r := by
  constructor
  · rintro ⟨f, hf, h⟩
    by_contra hcon
    obtain ⟨c, hc⟩ := exists_collapse_of_not_desc hcon
    refine not_descending (c := e c) (f := f) fun n hn => ?_
    obtain ⟨y, x, hyx, h1, h2⟩ := e.opair_mem.1 (h n hn)
    rw [h1, h2, ← e.map_app, ← e.map_app, e.mem_iff]
    exact hc x y hyx
  · rintro ⟨f, hf, h⟩
    refine ⟨e f, by rw [← e.map_omega, e.isFn_iff]; exact hf, fun n hn => ?_⟩
    rw [← e.map_omega] at hn
    obtain ⟨n, hn, rfl⟩ := e.mem_map.1 hn
    rw [← e.map_succ, ← e.map_app, ← e.map_app, ← e.map_opair, e.mem_iff]
    exact h n (e.mem_iff.1 hn)

end ZFC

end SetModel
