module

public import UltimateL.Basic.UniversallyBaire.Trees

/-!
# Projections of trees in two models

For an end embedding `e` of a model `W` of ZFC in a model `U` of ZF and trees `S` and `T` of `W`:

* a real `x` of `W` is in the projection of `T` in `W` if and only if it is in the projection of `e T` in `U`
  (`EndEmb.mem_proj_iff`);
* the projections of `S` and `T` are disjoint in `W` if and only if those of `e S` and `e T` are disjoint in `U`
  (`EndEmb.disjoint_proj`).

`mkTree Y P Q` is the tree of the pairs `(s, t)` of finite sequences that satisfy the condition `P(k, s(k), t(k))` at each `k`
and `Q(t(k), t(k+1))` at each step.
-/

@[expose] public section

namespace SetModel

universe u v

theorem mem_stepR₂ {V : Type u} [L.Structure V] [IsZF V] {S T s t u s' t' u' : V} :
    opair (opair s' (opair t' u')) (opair s (opair t u)) ∈ stepR₂ S T ↔ dom s ∈ (omega : V) ∧
      dom t = dom s ∧ dom u = dom s ∧ dom s' = succ (dom s) ∧ dom t' = succ (dom s) ∧ dom u' = succ (dom s) ∧
      s = rst s' (dom s) ∧ t = rst t' (dom s) ∧ u = rst u' (dom s) ∧ opair s t ∈ S ∧ opair s u ∈ T ∧ opair s' t' ∈ S ∧
      opair s' u' ∈ T := by
  rw [stepR₂, mem_sep]
  constructor
  · rintro ⟨-, s₁, t₁, u₁, s₂, t₂, u₂, e1, h⟩
    simp only [opair_inj] at e1
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := e1
    exact h
  · intro h
    refine ⟨?_, s, t, u, s', t', u', rfl, h⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2, h3, h4⟩ := h
    simp only [opair_mem_prod]
    exact ⟨⟨mem_dom.2 ⟨_, h3⟩, mem_ran.2 ⟨_, h3⟩, mem_ran.2 ⟨_, h4⟩⟩, mem_dom.2 ⟨_, h1⟩, mem_ran.2 ⟨_, h1⟩,
      mem_ran.2 ⟨_, h2⟩⟩

/-- A finite sequence is a finite set. -/
theorem IsFunc.mem_fins {V : Type u} [L.Structure V] [IsZF V] {t n Y : V} (ht : IsFunc t n Y) (hn : n ∈ (omega : V)) : t ∈ fins (prod n Y) := by
  have h2 : IsFunc (lam n fun k => opair k (app t k)) n (prod n Y) :=
    (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact opair_mem_prod.2 ⟨hk, ht.app_mem hk⟩
  have h3 : ran (lam n fun k => opair k (app t k)) = t := SetModel.ext fun p => by
    rw [mem_ran, ht.isFn.mem_iff]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨k', hk', h4⟩ := (mem_lam).1 hk
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h4
      exact ⟨_, hk', rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, (mem_lam).2 ⟨k, hk, rfl⟩⟩
  exact h3 ▸ ran_mem_fins hn h2

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U]

section ZF

variable [IsZF W] [IsZF U] (e : EndEmb W U)

theorem map_rst (f a : W) : e (rst f a) = rst (e f) (e a) := e.eq_of fun u => by
  rw [mem_rst_iff]
  constructor
  · rintro ⟨h, x, hx, y, rfl⟩
    obtain ⟨x, y, h1, rfl, rfl⟩ := e.opair_mem.1 h
    exact ⟨_, opair_mem_rst.2 ⟨h1, e.mem_iff.1 hx⟩, (e.map_opair x y).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, x, hx, y, rfl⟩ := mem_rst_iff.1 hw
    exact ⟨e.mem_iff.2 h1, e x, e.mem_iff.2 hx, e y, e.map_opair x y⟩

/-- A finite sequence of `U` of elements of `W` belongs to `W`. -/
theorem exists_fin_func {n Y : W} (hn : n ∈ (omega : W)) {t : U} (ht : IsFunc t (e n) (e Y)) :
    ∃ t₀, IsFunc t₀ n Y ∧ t = e t₀ := by
  have hn' : e n ∈ (omega : U) := by rw [← e.map_omega]; exact e.mem_iff.2 hn
  have h1 := ht.mem_fins hn'
  rw [← e.map_prod, ← e.map_fins] at h1
  obtain ⟨t₀, -, rfl⟩ := e.mem_map.1 h1
  exact ⟨t₀, e.isFunc_iff.1 ht, rfl⟩

theorem mem_omega_iff {n : W} : e n ∈ (omega : U) ↔ n ∈ (omega : W) := by rw [← e.map_omega, e.mem_iff]

theorem exists_omega {n : U} (hn : n ∈ (omega : U)) : ∃ m, m ∈ (omega : W) ∧ n = e m := by
  rw [← e.map_omega] at hn; exact e.mem_map.1 hn

theorem isReal_iff {x : W} : IsFunc (e x) omega omega ↔ IsFunc x omega omega := by rw [← e.map_omega, e.isFunc_iff]

theorem isTreeOn {T Y : W} (h : IsTreeOn T Y) : IsTreeOn (e T) (e Y) := by
  refine ⟨fun z hz => ?_, fun s t n h1 hn => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := e.mem_map.1 hz
    obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := h.1 w hw
    exact ⟨e n, e.mem_omega_iff.2 hn, e s, e t, by rw [← e.map_omega, e.isFunc_iff]; exact hs, e.isFunc_iff.2 ht,
      e.map_opair s t⟩
  · obtain ⟨s, t, h1, rfl, rfl⟩ := e.opair_mem.1 h1
    obtain ⟨n, hn, rfl⟩ := e.exists_omega hn
    rw [← e.map_rst, ← e.map_rst, ← e.map_opair, e.mem_iff]
    exact h.2 s t n (by rwa [← e.map_opair, e.mem_iff] at h1) (e.mem_omega_iff.1 hn)

theorem map_stepR (T x : W) : e (stepR T x) = stepR (e T) (e x) := e.eq_of fun u => by
  have h : ∀ t t' : W, opair (e t') (e t) ∈ stepR (e T) (e x) ↔ opair t' t ∈ stepR T x := fun t t' => by
    rw [mem_stepR, mem_stepR]
    simp only [← e.map_dom, ← e.map_succ, ← e.map_rst, ← e.map_opair, e.mem_iff, e.eq_iff, e.mem_omega_iff]
  constructor
  · intro hu
    obtain ⟨t, t', rfl, h1⟩ := ((mem_sep).1 hu).2
    obtain ⟨-, t₁, -, -, rfl⟩ := e.opair_mem.1 h1.2.2.2.1
    obtain ⟨-, t₂, -, -, rfl⟩ := e.opair_mem.1 h1.2.2.2.2
    exact ⟨_, (h t₁ t₂).1 hu, (e.map_opair _ _).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨t, t', rfl, -⟩ := ((mem_sep).1 hw).2
    rw [e.map_opair]; exact (h t t').2 hw

theorem map_stepR₂ (S T : W) : e (stepR₂ S T) = stepR₂ (e S) (e T) := e.eq_of fun z => by
  have h : ∀ s t u s' t' u' : W, opair (opair (e s') (opair (e t') (e u'))) (opair (e s) (opair (e t) (e u))) ∈
      stepR₂ (e S) (e T) ↔ opair (opair s' (opair t' u')) (opair s (opair t u)) ∈ stepR₂ S T := fun s t u s' t' u' => by
    rw [mem_stepR₂, mem_stepR₂]
    simp only [← e.map_dom, ← e.map_succ, ← e.map_rst, ← e.map_opair, e.mem_iff, e.eq_iff, e.mem_omega_iff]
  constructor
  · intro hz
    obtain ⟨s, t, u, s', t', u', rfl, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4⟩ := ((mem_sep).1 hz).2
    obtain ⟨s, t, -, rfl, rfl⟩ := e.opair_mem.1 h1
    obtain ⟨-, u, -, -, rfl⟩ := e.opair_mem.1 h2
    obtain ⟨s', t', -, rfl, rfl⟩ := e.opair_mem.1 h3
    obtain ⟨-, u', -, -, rfl⟩ := e.opair_mem.1 h4
    exact ⟨_, (h s t u s' t' u').1 hz, by simp only [e.map_opair]⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨s, t, u, s', t', u', rfl, -⟩ := ((mem_sep).1 hw).2
    simp only [e.map_opair]; exact (h s t u s' t' u').2 hw

end ZF

/-! ### Projections, in models with choice -/

section ZFC

variable [IsZFC W] [IsZF U] (e : EndEmb W U)

/-- **Absoluteness of membership in a projection.** -/
theorem mem_proj_iff {T Y x : W} (hT : IsTreeOn T Y) : e x ∈ proj (e T) (e Y) ↔ x ∈ proj T Y := by
  by_cases hx : IsFunc x omega omega
  · rw [mem_proj_iff_desc (e.isTreeOn hT) (e.isReal_iff.2 hx), mem_proj_iff_desc hT hx, ← e.map_stepR, e.desc_iff]
  · exact iff_of_false (fun h => hx (e.isReal_iff.1 (mem_proj.1 h).1)) fun h => hx (mem_proj.1 h).1

/-- **Absoluteness of the disjointness of two projections.** -/
theorem disjoint_proj {S T Y Z : W} (hS : IsTreeOn S Y) (hT : IsTreeOn T Z) :
    (∃ x, x ∈ proj (e S) (e Y) ∧ x ∈ proj (e T) (e Z)) ↔ ∃ x, x ∈ proj S Y ∧ x ∈ proj T Z := by
  rw [exists_mem_proj_iff_desc (e.isTreeOn hS) (e.isTreeOn hT), exists_mem_proj_iff_desc hS hT, ← e.map_stepR₂, e.desc_iff]

end ZFC

end EndEmb

section LocalTree

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The local condition of `mkTree` on a pair of sequences. -/
def Local (P : V → V → V → Prop) (Q : V → V → Prop) (n s t : V) : Prop :=
  (∀ k, k ∈ n → P k (app s k) (app t k)) ∧ ∀ k, succ k ∈ n → Q (app t k) (app t (succ k))

/-- The tree of the pairs `(s, t)` of finite sequences that satisfy local conditions. -/
noncomputable def mkTree (Y : V) (P : V → V → V → Prop) (Q : V → V → Prop) : V :=
  sep (bigU omega fun n => prod (funcs n omega) (funcs n Y)) fun z => ∃ n, n ∈ (omega : V) ∧ ∃ s, ∃ t,
    IsFunc s n omega ∧ IsFunc t n Y ∧ z = opair s t ∧ Local P Q n s t

variable {Y : V} {P : V → V → V → Prop} {Q : V → V → Prop}

theorem mem_mkTree (hP : DP fun c : Fin 3 → V => P (c 0) (c 1) (c 2)) (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1))
    {z : V} : z ∈ mkTree Y P Q ↔ ∃ n, n ∈ (omega : V) ∧ ∃ s, ∃ t, IsFunc s n omega ∧ IsFunc t n Y ∧ z = opair s t ∧
      Local P Q n s t := by
  have hP' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => P (f c) (g c) (h c) :=
    fun hf hg hh => (hP.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) :=
    fun hf hg => DP.comp₂ hQ hf hg
  rw [mkTree, mem_sep]
  refine and_iff_right_of_imp fun ⟨n, hn, s, t, hs, ht, h, _⟩ => (mem_bigU).2 ⟨n, hn, ?_⟩
  rw [h, opair_mem_prod]
  exact ⟨mem_funcs.2 hs, mem_funcs.2 ht⟩

theorem isTreeOn_mkTree (hP : DP fun c : Fin 3 → V => P (c 0) (c 1) (c 2))
    (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1)) : IsTreeOn (mkTree Y P Q) Y := by
  refine ⟨fun z hz => ?_, fun s t m h hm => ?_⟩
  · obtain ⟨n, hn, s, t, hs, ht, h, -⟩ := (mem_mkTree hP hQ).1 hz
    exact ⟨n, hn, s, t, hs, ht, h⟩
  · obtain ⟨n, hn, s', t', hs, ht, h1, h2, h3⟩ := (mem_mkTree hP hQ).1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    -- the smaller of the two lengths
    obtain ⟨l, hl, hln, h4⟩ : ∃ l, l ∈ (omega : V) ∧ l ⊆ n ∧ ∀ f y, IsFunc f n y → rst f m = rst f l := by
      rcases (isOrd_of_mem_omega hm).trichotomy (isOrd_of_mem_omega hn) with h | rfl | h
      · exact ⟨m, hm, (isOrd_of_mem_omega hn).1 m h, fun _ _ _ => rfl⟩
      · exact ⟨m, hm, Subset.refl _, fun _ _ _ => rfl⟩
      · refine ⟨n, hn, Subset.refl _, fun f y hf => ?_⟩
        have h5 := (isOrd_of_mem_omega hm).1 n h
        rw [hf.rst_self]
        refine SetModel.ext fun p => mem_rst_iff.trans (and_iff_left_of_imp fun hp => ?_)
        obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 (hf.1 _ hp)
        exact ⟨a, h5 a ha, b, rfl⟩
    rw [h4 s _ hs, h4 t _ ht]
    refine (mem_mkTree hP hQ).2 ⟨l, hl, _, _, hs.rst hln, ht.rst hln, rfl, fun k hk => ?_, fun k hk => ?_⟩
    · rw [hs.app_rst hln hk, ht.app_rst hln hk]; exact h2 k (hln k hk)
    · have h5 : k ∈ l := (isOrd_of_mem_omega hl).trans (by simp) hk
      rw [ht.app_rst hln h5, ht.app_rst hln hk]; exact h3 k (hln _ hk)

theorem exists_of_mem_proj_mkTree (hP : DP fun c : Fin 3 → V => P (c 0) (c 1) (c 2))
    (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1)) {x : V} (hx : x ∈ proj (mkTree Y P Q) Y) :
    ∃ y, IsFunc y omega Y ∧ (∀ k, k ∈ (omega : V) → P k (app x k) (app y k)) ∧
      ∀ k, k ∈ (omega : V) → Q (app y k) (app y (succ k)) := by
  obtain ⟨hx, y, hy, h⟩ := mem_proj.1 hx
  have key : ∀ n, n ∈ (omega : V) → Local P Q n (rst x n) (rst y n) := fun n hn => by
    obtain ⟨m, -, s, t, hs, -, h1, h2⟩ := (mem_mkTree hP hQ).1 (h n hn)
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    exact (hx.rst (mem_omega_subset hn)).dom_eq.symm.trans hs.dom_eq ▸ h2
  refine ⟨y, hy, fun k hk => ?_, fun k hk => ?_⟩
  · have hk' := succ_mem_omega hk
    have := (key _ hk').1 k (by simp)
    rwa [hx.app_rst (mem_omega_subset hk') (by simp), hy.app_rst (mem_omega_subset hk') (by simp)] at this
  · have hk' := succ_mem_omega (succ_mem_omega hk)
    have := (key _ hk').2 k (by simp)
    rwa [hy.app_rst (mem_omega_subset hk') (mem_succ.2 (.inl (by simp))),
      hy.app_rst (mem_omega_subset hk') (by simp)] at this

/-- A sequence in an outer model that satisfies the local conditions is a branch. -/
theorem EndEmb.mem_proj_mkTree {U : Type v} [L.Structure U] [IsZF U] (e : EndEmb V U)
    (hP : DP fun c : Fin 3 → V => P (c 0) (c 1) (c 2)) (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1)) {x y : U}
    (hx : IsFunc x omega omega) (hy : IsFunc y omega (e Y))
    (h1 : ∀ k m ξ, k ∈ (omega : V) → app x (e k) = e m → app y (e k) = e ξ → P k m ξ)
    (h2 : ∀ k ξ ξ', k ∈ (omega : V) → app y (e k) = e ξ → app y (e (succ k)) = e ξ' → Q ξ ξ') :
    x ∈ proj (e (mkTree Y P Q)) (e Y) := by
  refine mem_proj.2 ⟨hx, y, hy, fun n hn => ?_⟩
  have hnω := mem_omega_subset hn
  obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
  have hx' := hx.rst hnω
  rw [← e.map_omega] at hx'
  obtain ⟨s, hs, hs'⟩ := e.exists_fin_func hn' hx'
  obtain ⟨t, ht, ht'⟩ := e.exists_fin_func hn' (hy.rst hnω)
  have h3 : ∀ k, k ∈ n → app x (e k) = e (app s k) := fun k hk => by
    rw [e.map_app, ← hs', hx.app_rst hnω (e.mem_iff.2 hk)]
  have h4 : ∀ k, k ∈ n → app y (e k) = e (app t k) := fun k hk => by
    rw [e.map_app, ← ht', hy.app_rst hnω (e.mem_iff.2 hk)]
  rw [hs', ht', ← e.map_opair, e.mem_iff]
  have h5 := mem_omega_subset hn'
  refine (mem_mkTree hP hQ).2 ⟨n, hn', s, t, hs, ht, rfl, fun k hk => h1 k _ _ (h5 k hk) (h3 k hk) (h4 k hk),
    fun k hk => ?_⟩
  have hk' : k ∈ n := (isOrd_of_mem_omega hn').trans (by simp) hk
  exact h2 k _ _ (h5 k hk') (h4 k hk') (h4 _ hk)

end LocalTree

end SetModel
