module

public import UltimateL.Basic.Suslin.BoundingLemma
public import UltimateL.Basic.Suslin.CodeClasses
public import UltimateL.Basic.Suslin.EvaluatedCodes

/-!
# The relation that codes the number of the classes of a code at a real

Let `S` be a code on `l`. Under AD there are countably many classes of nodes of `S` at each real `x`, and `app (gmN S l) x` is the order type of the set of their first nodes. The relation
`clQ S l` consists of the pairs `jn x u` such that the real `u` codes a prewellorder of `ω` of this length.

* `AD.exists_jn_mem_clQ`: the relation `clQ S l` is total.
* `AD.inP_trN`, `AD.inP_clN`, `AD.inP_fsN`: let `Γ` be a pointclass that is closed under complements and contains the prewellorder of a map `π` of a set of reals onto `l`. In terms of the codes of
  nodes, the relations "`i` and `j` have the same trace at `x`", "`i` and `j` have the same class at `x`" and "`i` is the first node of its class at `x`" are in `Γ`.
* `AD.clQ_mem`: **the relation `clQ S l` is in `Γ`**.
* `AD.hasNm_of_clQ`: **if a function in `Γ` uniformizes `clQ S l`, the rank of `gmN S l` in the order modulo the cone filter is the length of a prewellorder in `Γ`**, by the bounding lemma.
  `EndEmb.exists_hasNm_of_unif` is the version for a code and a function of a submodel with the same reals, where the rank is computed in the larger model.
* `EndEmb.app_gmN_mem_supNm`: for a good class `Λ` of the submodel and a code on an ordinal below `supNm Λ` the rank is below `supNm Λ`.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Chapters 9 and 11.
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The pairs `jn x u` such that `u` codes a prewellorder of `ω` whose length is the number of the classes of the code `S` at `x`, in the order of their first nodes. -/
noncomputable def clQ (S l : V) : V := sep (Rl V) fun v => ∃ g, IsOmNm (odd v) g (app (gmN S l) (evn v))

@[defn] protected theorem DT.clQ {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => clQ (f c) (g c) := by unfold SetModel.clQ; prove_def

variable {Γ X π S l κ c f u x α : V}

theorem jn_mem_clQ (hx : x ∈ Rl V) (hu : u ∈ Rl V) : jn x u ∈ clQ S l ↔ ∃ g, IsOmNm u g (app (gmN S l) x) := by
  rw [clQ, mem_sep, and_iff_right (jn_mem hx hu), evn_jn hx hu, odd_jn hx hu]

/-! ### The relation is total -/

/-- Every nonzero countable ordinal is the length of a prewellorder of `ω` that is coded by a real. -/
theorem exists_isOmNm (hα : IsOrd α) (h0 : ∃ β, β ∈ α) (h : α ≼ᶜ omega) : ∃ u, u ∈ Rl V ∧ ∃ g, IsOmNm u g α := by
  obtain ⟨β₀, h0⟩ := h0
  obtain ⟨g, hg, h1, h2⟩ := exists_enum_omega β₀ h
  have h3 : ∀ k, k ∈ (omega : V) → app g k ∈ α := fun k hk => (h1 k hk).elim id fun h => h ▸ h0
  have hm : ∀ m z : V, z ∈ sep (succ (∅ : V)) (fun _ => app g (prl m) ⊆ app g (prr m)) ↔ z ∈ succ (∅ : V) ∧ app g (prl m) ⊆ app g (prr m) := fun m z => mem_sep
  refine ⟨lam omega fun m => sep (succ (∅ : V)) fun _ => app g (prl m) ⊆ app g (prr m), mem_Rl.2 ((isFn_lam _).isFunc fun m hm' => ?_), g, ⟨hα, hg.isFunc h3, h2⟩, fun i j hi hj => ?_⟩
  · rw [app_lam hm']
    by_cases h4 : app g (prl m) ⊆ app g (prr m)
    · rw [show sep (succ (∅ : V)) (fun _ => app g (prl m) ⊆ app g (prr m)) = succ ∅ from SetModel.ext fun z => by rw [hm]; exact and_iff_left h4]
      exact succ_mem_omega empty_mem_omega
    · rw [show sep (succ (∅ : V)) (fun _ => app g (prl m) ⊆ app g (prr m)) = ∅ from eq_empty_iff.2 fun z hz => h4 ((hm m z).1 hz).2]
      exact empty_mem_omega
  · rw [OmLe, app_lam (pr_mem hi hj), nonempty_iff]
    have h5 := hm (pr i j)
    simp only [prl_pr hi hj, prr_pr hi hj] at h5 ⊢
    exact ⟨fun ⟨z, h⟩ => ((h5 z).1 h).2, fun h => ⟨∅, (h5 ∅).2 ⟨mem_succ.2 (.inr rfl), h⟩⟩⟩

/-- There is a class at each real. -/
theorem IsCode.exists_mem_gmN (hS : IsCode S l) (hx : x ∈ Rl V) : ∃ β, β ∈ app (gmN S l) x := by
  rw [app_gmN hx]
  have h1 := (frN_spec hS.isOrd (hS.omega_subset _ empty_mem_omega) S x).1
  exact ⟨_, col_mem_col h1 h1⟩

/-- **The relation `clQ S l` is total.** -/
theorem AD.exists_jn_mem_clQ (h : AD V) (hS : IsCode S l) (hx : x ∈ Rl V) : ∃ u, u ∈ Rl V ∧ jn x u ∈ clQ S l := by
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
  obtain ⟨h1, h2⟩ := (hκ.2 _).1 ((mem_Fnd.1 (h.isIndexing_std hκ hS).bd).1.app_mem hx)
  obtain ⟨u, hu, h3⟩ := exists_isOmNm h1 (hS.exists_mem_gmN hx) h2
  exact ⟨u, hu, (jn_mem_clQ hx hu).2 h3⟩

/-! ### The complexity of the classes -/

section Complexity

variable {a b y : V → V} (h : AD V) (hΓ : IsSdPtCl Γ) (hπ : IsNmIn Γ X π l) (hS : IsCode S l)

include h hΓ hπ hS

/-- The relation "the nodes with the codes `a`, `b` have the same trace at `y`". -/
theorem AD.inP_trN (hy : InR Γ y) (ha : InR Γ a) (hb : InR Γ b) : InP Γ fun v => (a v ∈ X ∧ b v ∈ X) ∧ trN S (y v) (app π (a v)) = trN S (y v) (app π (b v)) := by
  have hΓ' := hΓ.toIsPtCl
  have hX := hπ.dom
  have h1 : InP Γ fun v => (a v ∈ X ∧ b v ∈ X) ∧ ∀ z, z ∈ Rl V → Dg z (y v) → ((a v ∈ X ∧ Tru S z (app π (a v))) ↔ (b v ∈ X ∧ Tru S z (app π (b v)))) := by
    refine hΓ'.and (by prove_inp) (hΓ.all' (P := fun v z => Dg z (y v) → ((a v ∈ X ∧ Tru S z (app π (a v))) ↔ (b v ∈ X ∧ Tru S z (app π (b v))))) ?_)
    refine hΓ.imp (hΓ.inP_dg ?_ ?_) (hΓ.iff (h.inP_tru hΓ hπ hS (y := odd) (b := fun w => a (evn w)) ?_ ?_) (h.inP_tru hΓ hπ hS (y := odd) (b := fun w => b (evn w)) ?_ ?_)) <;> prove_inp
  refine h1.congr fun v _ => and_congr_right fun ⟨h2, h3⟩ => ⟨fun h4 z hz hzy => ?_, fun h4 => SetModel.ext fun z => ?_⟩
  · have h5 := mem_trN (S := S) (x := y v) (z := z) (i := app π (a v))
    rw [h4, mem_trN, mem_sgR, and_iff_right ⟨hz, hzy⟩] at h5
    rw [and_iff_right h2, and_iff_right h3]; exact (h5.trans (and_iff_right ⟨hz, hzy⟩)).symm
  · rw [mem_trN, mem_trN, mem_sgR]
    refine and_congr_right fun ⟨hz, hzy⟩ => ?_
    have h5 := h4 z hz hzy
    rwa [and_iff_right h2, and_iff_right h3] at h5

/-- The relation "each trace of a successor of the node with the code `a` is the trace of a successor of the node with the code `b`, at `y`". -/
theorem AD.inP_faN (hy : InR Γ y) (ha : InR Γ a) (hb : InR Γ b) : InP Γ fun v => (a v ∈ X ∧ b v ∈ X) ∧ faN S (y v) (app π (a v)) ⊆ faN S (y v) (app π (b v)) := by
  have hΓ' := hΓ.toIsPtCl
  have hX := hπ.dom
  have hl : ∀ i, i ∈ l → app S i ⊆ l := fun i hi j hj => hS.mem_of_mem hi hj
  -- the successors of a node, and the atoms
  have hs : ∀ {a c : V → V}, InR Γ a → InR Γ c → InP Γ fun v => a v ∈ X ∧ c v ∈ X ∧ app π (c v) ∈ app S (app π (a v)) := fun ha hc => h.inP_mem_app hΓ' hπ hl ha hc
  have ho : ∀ {a : V → V}, InR Γ a → InP Γ fun v => ∃ n, n ∈ (omega : V) ∧ a v ∈ X ∧ app π (a v) = n := fun {a} ha =>
    hΓ'.exN (P := fun v n => a v ∈ X ∧ app π (a v) = n) (hπ.inP_eqN hΓ' (b := fun w => a (evn w)) (by prove_inp) (by prove_inp))
  have ho' : ∀ {a}, a ∈ X → ((∃ n, n ∈ (omega : V) ∧ a ∈ X ∧ app π a = n) ↔ app π a ∈ (omega : V)) := fun ha => ⟨fun ⟨n, hn, _, h1⟩ => h1 ▸ hn, fun h1 => ⟨_, h1, ha, rfl⟩⟩
  have h1 : InP Γ fun v => (a v ∈ X ∧ b v ∈ X) ∧ ∀ c, c ∈ Rl V → (a v ∈ X ∧ c ∈ X ∧ app π c ∈ app S (app π (a v))) → (∃ n, n ∈ (omega : V) ∧ a v ∈ X ∧ app π (a v) = n) ∨
      (¬ (∃ n, n ∈ (omega : V) ∧ b v ∈ X ∧ app π (b v) = n) ∧ ∃ d, d ∈ Rl V ∧ (b v ∈ X ∧ d ∈ X ∧ app π d ∈ app S (app π (b v))) ∧
        (c ∈ X ∧ d ∈ X) ∧ trN S (y v) (app π c) = trN S (y v) (app π d)) := by
    refine hΓ'.and (by prove_inp) (hΓ.all' (P := fun v c => (a v ∈ X ∧ c ∈ X ∧ app π c ∈ app S (app π (a v))) → (∃ n, n ∈ (omega : V) ∧ a v ∈ X ∧ app π (a v) = n) ∨
      (¬ (∃ n, n ∈ (omega : V) ∧ b v ∈ X ∧ app π (b v) = n) ∧ ∃ d, d ∈ Rl V ∧ (b v ∈ X ∧ d ∈ X ∧ app π d ∈ app S (app π (b v))) ∧
        (c ∈ X ∧ d ∈ X) ∧ trN S (y v) (app π c) = trN S (y v) (app π d))) ?_)
    refine hΓ.imp (hs (a := fun w => a (evn w)) (c := odd) (by prove_inp) (by prove_inp))
      (hΓ'.or (ho (a := fun w => a (evn w)) (by prove_inp)) (hΓ'.and (hΓ.not (ho (a := fun w => b (evn w)) (by prove_inp))) ?_))
    refine hΓ'.ex' (P := fun w d => (b (evn w) ∈ X ∧ d ∈ X ∧ app π d ∈ app S (app π (b (evn w)))) ∧ (odd w ∈ X ∧ d ∈ X) ∧ trN S (y (evn w)) (app π (odd w)) = trN S (y (evn w)) (app π d)) ?_
    exact hΓ'.and (hs (a := fun w => b (evn (evn w))) (c := odd) (by prove_inp) (by prove_inp))
      (h.inP_trN hΓ hπ hS (y := fun w => y (evn (evn w))) (a := fun w => odd (evn w)) (b := odd) (by prove_inp) (by prove_inp) (by prove_inp))
  refine h1.congr fun v _ => and_congr_right fun ⟨h2, h3⟩ => ?_
  simp only [ho' h2, ho' h3]
  constructor
  · intro h4 c _ ⟨_, hc, h5⟩
    refine or_iff_not_imp_left.2 fun h6 => ?_
    obtain ⟨h7, j, hj, h8⟩ := mem_faN.1 (h4 _ (mem_faN.2 ⟨h6, _, h5, rfl⟩))
    obtain ⟨d, hd, rfl⟩ := hπ.exists_code (hS.mem_of_mem (hπ.nm.2.1.app_mem h3) hj)
    exact ⟨h7, d, hπ.sub hΓ' d hd, ⟨h3, hd, hj⟩, ⟨hc, hd⟩, h8⟩
  · intro h4 t ht
    obtain ⟨h5, i, hi, rfl⟩ := mem_faN.1 ht
    obtain ⟨c, hc, rfl⟩ := hπ.exists_code (hS.mem_of_mem (hπ.nm.2.1.app_mem h2) hi)
    obtain ⟨h6, d, -, ⟨_, _, h7⟩, -, h8⟩ := (h4 c (hπ.sub hΓ' c hc) ⟨h2, hc, hi⟩).resolve_left h5
    exact mem_faN.2 ⟨h6, _, h7, h8⟩

/-- **The relation "the nodes with the codes `a`, `b` have the same class at `y`"** is in the pointclass. -/
theorem AD.inP_clN (hy : InR Γ y) (ha : InR Γ a) (hb : InR Γ b) : InP Γ fun v => (a v ∈ X ∧ b v ∈ X) ∧ clN S (y v) (app π (a v)) = clN S (y v) (app π (b v)) := by
  refine (hΓ.and (h.inP_trN hΓ hπ hS hy ha hb) (hΓ.and (h.inP_faN hΓ hπ hS hy ha hb) (h.inP_faN hΓ hπ hS hy hb ha))).congr fun v _ => ?_
  rw [clN, clN, opair_inj]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3 ▸ Subset.refl _⟩, h1.symm, h3 ▸ Subset.refl _⟩, fun ⟨⟨h1, h2⟩, ⟨_, h3⟩, _, h4⟩ => ⟨h1, h2, Subset.antisymm h3 h4⟩⟩

/-- **The relation "the node with the code `a` is the first node of its class at `y`"** is in the pointclass. -/
theorem AD.inP_fsN (hy : InR Γ y) (ha : InR Γ a) : InP Γ fun v => a v ∈ X ∧ app π (a v) ∈ fsN S l (y v) := by
  have hΓ' := hΓ.toIsPtCl
  have hX := hπ.dom
  have h1 : InP Γ fun v => a v ∈ X ∧ ∀ c, c ∈ Rl V → (c ∈ X ∧ (a v ∉ X ∨ app π c ∈ app π (a v))) → ¬ ((c ∈ X ∧ a v ∈ X) ∧ clN S (y v) (app π c) = clN S (y v) (app π (a v))) := by
    refine hΓ'.and (by prove_inp) (hΓ.all' (P := fun v c => (c ∈ X ∧ (a v ∉ X ∨ app π c ∈ app π (a v))) → ¬ ((c ∈ X ∧ a v ∈ X) ∧ clN S (y v) (app π c) = clN S (y v) (app π (a v)))) ?_)
    exact hΓ.imp (hπ.lt_rel hΓ' (x := odd) (y := fun w => a (evn w)) (by prove_inp) (by prove_inp))
      (hΓ.not (h.inP_clN hΓ hπ hS (y := fun w => y (evn w)) (a := odd) (b := fun w => a (evn w)) (by prove_inp) (by prove_inp) (by prove_inp)))
  refine h1.congr fun v _ => and_congr_right fun h2 => ?_
  rw [mem_fsN, and_iff_right (hπ.nm.2.1.app_mem h2)]
  constructor
  · exact fun h3 c _ ⟨_, h4⟩ h5 => h3 _ (h4.resolve_left (not_not.2 h2)) h5.2
  · intro h3 j hj h4
    obtain ⟨c, hc, rfl⟩ := hπ.exists_code (hS.isOrd.1 _ (hπ.nm.2.1.app_mem h2) _ hj)
    exact h3 c (hπ.sub hΓ' c hc) ⟨hc, .inr hj⟩ ⟨⟨hc, h2⟩, h4⟩

omit hΓ in
/-- A real codes a prewellorder of the length of the classes at `x` if and only if some real codes a sequence of first nodes that contains all of them and has this prewellorder. -/
theorem AD.jn_mem_clQ_iff (hX : X ⊆ Rl V) (hx : x ∈ Rl V) (hu : u ∈ Rl V) : jn x u ∈ clQ S l ↔ ∃ s, s ∈ Rl V ∧ (∀ k, k ∈ (omega : V) → row k s ∈ X ∧ app π (row k s) ∈ fsN S l x) ∧
    (∀ a, a ∈ Rl V → a ∈ X ∧ app π a ∈ fsN S l x → ∃ k, k ∈ (omega : V) ∧ row k s ∈ X ∧ a ∈ X ∧ app π (row k s) = app π a) ∧
      ∀ i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → (OmLe u i j ↔ ¬ (row j s ∈ X ∧ (row i s ∉ X ∨ app π (row j s) ∈ app π (row i s)))) := by
  have hO : ∀ i, i ∈ fsN S l x → IsOrd i := fun i hi => hS.isOrd.mem (mem_fsN.1 hi).1
  have hE := isExt_of_isOrd hO
  have hC : ∀ i, i ∈ fsN S l x → IsOrd (col (fsN S l x) i) := fun i hi => (isOrd_otp hO).mem (col_mem_col hi hi)
  have hle : ∀ i j, i ∈ fsN S l x → j ∈ fsN S l x → (col (fsN S l x) i ⊆ col (fsN S l x) j ↔ j ∉ i) := fun i j hi hj => by
    rw [← (hC j hj).not_mem_iff (hC i hi), hE.col_mem_iff hj]
  rw [jn_mem_clQ hx hu, app_gmN hx]
  constructor
  · rintro ⟨g, h1, h2⟩
    obtain ⟨F, hF, h3⟩ := h.exists_seq (P := fun k a => (a ∈ X ∧ app π a ∈ fsN S l x) ∧ col (fsN S l x) (app π a) = app g k) fun k hk => by
      obtain ⟨i, hi, -, h3⟩ := mem_col.1 (h1.2.1.app_mem hk)
      obtain ⟨a, ha, rfl⟩ := hπ.exists_code (mem_fsN.1 hi).1
      exact ⟨a, hX a ha, ⟨ha, hi⟩, h3.symm⟩
    obtain ⟨s, hs, h4⟩ := exists_row hF
    refine ⟨s, hs, fun k hk => ?_, fun a _ ⟨ha, h5⟩ => ?_, fun i hi j hj => ?_⟩
    · rw [h4 k hk]; exact (h3 k hk).1
    · obtain ⟨k, hk, h6⟩ := h1.2.2 _ (col_mem_col h5 h5)
      obtain ⟨⟨h7, h8⟩, h9⟩ := h3 k hk
      refine ⟨k, hk, ?_⟩
      rw [h4 k hk]; exact ⟨h7, ha, hE.col_inj h8 h5 (h9.trans h6)⟩
    · obtain ⟨⟨h7, h8⟩, h9⟩ := h3 i hi
      obtain ⟨⟨h7', h8'⟩, h9'⟩ := h3 j hj
      rw [h4 i hi, h4 j hj, h2 i j hi hj, ← h9, ← h9', hle _ _ h8 h8', and_iff_right h7', or_iff_right (not_not.2 h7)]
  · rintro ⟨s, -, h1, h2, h3⟩
    have hg : ∀ k, k ∈ (omega : V) → app (lam omega fun k => col (fsN S l x) (app π (row k s))) k = col (fsN S l x) (app π (row k s)) := fun k hk => app_lam hk
    refine ⟨lam omega fun k => col (fsN S l x) (app π (row k s)), ⟨isOrd_otp hO, (isFn_lam _).isFunc fun k hk => by rw [hg k hk]; exact col_mem_col (h1 k hk).2 (h1 k hk).2, fun β hβ => ?_⟩,
      fun i j hi hj => ?_⟩
    · obtain ⟨i, hi, -, rfl⟩ := mem_col.1 hβ
      obtain ⟨a, ha, rfl⟩ := hπ.exists_code (mem_fsN.1 hi).1
      obtain ⟨k, hk, -, -, h4⟩ := h2 a (hX a ha) ⟨ha, hi⟩
      exact ⟨k, hk, by rw [hg k hk, h4]⟩
    · rw [h3 i hi j hj, hg i hi, hg j hj, hle _ _ (h1 i hi).2 (h1 j hj).2, and_iff_right (h1 j hj).1, or_iff_right (not_not.2 (h1 i hi).1)]

/-- **The relation `clQ S l` is in every pointclass** that is closed under complements and contains a prewellorder of length `l`. -/
theorem AD.clQ_mem : clQ S l ∈ Γ := by
  have hΓ' := hΓ.toIsPtCl
  have hX := hπ.dom
  refine InP.mem hΓ' (InP.congr (P := fun v => ∃ s, s ∈ Rl V ∧ (∀ k, k ∈ (omega : V) → row k s ∈ X ∧ app π (row k s) ∈ fsN S l (evn v)) ∧
    (∀ a, a ∈ Rl V → a ∈ X ∧ app π a ∈ fsN S l (evn v) → ∃ k, k ∈ (omega : V) ∧ row k s ∈ X ∧ a ∈ X ∧ app π (row k s) = app π a) ∧
      ∀ i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → (OmLe (odd v) i j ↔ ¬ (row j s ∈ X ∧ (row i s ∉ X ∨ app π (row j s) ∈ app π (row i s))))) ?_ fun v hv => ?_) fun v hv => ((mem_sep).1 hv).1
  · refine hΓ'.ex' (P := fun v s => (∀ k, k ∈ (omega : V) → row k s ∈ X ∧ app π (row k s) ∈ fsN S l (evn v)) ∧
      (∀ a, a ∈ Rl V → a ∈ X ∧ app π a ∈ fsN S l (evn v) → ∃ k, k ∈ (omega : V) ∧ row k s ∈ X ∧ a ∈ X ∧ app π (row k s) = app π a) ∧
        ∀ i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → (OmLe (odd v) i j ↔ ¬ (row j s ∈ X ∧ (row i s ∉ X ∨ app π (row j s) ∈ app π (row i s))))) (hΓ'.and ?_ (hΓ'.and ?_ ?_))
    · refine hΓ'.allN (P := fun w k => row k (odd w) ∈ X ∧ app π (row k (odd w)) ∈ fsN S l (evn (evn w)))
        (h.inP_fsN hΓ hπ hS (y := fun w => evn (evn (evn w))) (a := fun w => row (tg (odd w)) (odd (evn w))) ?_ ?_) <;> prove_inp
    · refine hΓ.all' (P := fun w a => a ∈ X ∧ app π a ∈ fsN S l (evn (evn w)) → ∃ k, k ∈ (omega : V) ∧ row k (odd w) ∈ X ∧ a ∈ X ∧ app π (row k (odd w)) = app π a)
        (hΓ.imp (h.inP_fsN hΓ hπ hS (y := fun w => evn (evn (evn w))) (a := odd) ?_ ?_)
          (hΓ'.exN (P := fun w k => row k (odd (evn w)) ∈ X ∧ odd w ∈ X ∧ app π (row k (odd (evn w))) = app π (odd w))
            (hπ.eq_rel hΓ' (x := fun w => row (tg (odd w)) (odd (evn (evn w)))) (y := fun w => odd (evn w)) ?_ ?_))) <;> prove_inp
    · refine hΓ'.allN (P := fun w i => ∀ j, j ∈ (omega : V) → (OmLe (odd (evn w)) i j ↔ ¬ (row j (odd w) ∈ X ∧ (row i (odd w) ∉ X ∨ app π (row j (odd w)) ∈ app π (row i (odd w))))))
        (hΓ'.allN (P := fun w j => (OmLe (odd (evn (evn w))) (tg (odd w)) j ↔ ¬ (row j (odd (evn w)) ∈ X ∧ (row (tg (odd w)) (odd (evn w)) ∉ X ∨
          app π (row j (odd (evn w))) ∈ app π (row (tg (odd w)) (odd (evn w)))))))
            (hΓ.iff ?_ (hΓ.not (hπ.lt_rel hΓ' (x := fun w => row (tg (odd w)) (odd (evn (evn w)))) (y := fun w => row (tg (odd (evn w))) (odd (evn (evn w)))) ?_ ?_))))
      · unfold OmLe; prove_inp
      all_goals prove_inp
  · conv_lhs => rw [← jn_evn_odd hv]
    exact h.jn_mem_clQ_iff hπ hS (hπ.sub hΓ') (evn_mem hv) (odd_mem hv)

end Complexity

/-! ### The bound -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem isOmNm_iff {x g α : W} : IsOmNm (e x) (e g) (e α) ↔ IsOmNm x g α := by
  unfold IsOmNm IsNm
  rw [e.isOrd_iff, ← e.map_omega, e.isFunc_iff, e.forall_mem]
  refine and_congr (and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun β _ => ?_) ?_
  · rw [e.exists_mem]; simp only [← e.map_app, e.eq_iff]
  · constructor
    · intro h i j hi hj
      have := h (e i) (e j) (e.mem_iff.2 hi) (e.mem_iff.2 hj)
      rwa [e.omLe_iff, ← e.map_app, ← e.map_app, e.subset_iff] at this
    · intro h i j hi hj
      obtain ⟨i, hi', rfl⟩ := e.mem_map.1 hi
      obtain ⟨j, hj', rfl⟩ := e.mem_map.1 hj
      rw [e.omLe_iff, ← e.map_app, ← e.map_app, e.subset_iff]; exact h i j hi' hj'

variable (hR : e (Rl W) = Rl U)

include hR

theorem map_sgR (x : W) : e (sgR x) = sgR (e x) := by
  rw [sgR, sgR, ← hR]; exact e.map_sep fun z _ => e.dg_iff

theorem map_trN (S x i : W) : e (trN S x i) = trN (e S) (e x) (e i) := by
  rw [trN, trN, ← e.map_sgR hR]; exact e.map_sep fun z _ => e.tru_iff

theorem map_faN (S x i : W) : e (faN S x i) = faN (e S) (e x) (e i) := by
  rw [faN, faN, e.map_repl (F' := trN (e S) (e x)) fun j _ => e.map_trN hR S x j, e.map_sep (P' := fun _ => e i ∉ (omega : U)) fun j _ => by rw [← e.map_omega, e.mem_iff], e.map_app]

theorem map_clN (S x i : W) : e (clN S x i) = clN (e S) (e x) (e i) := by rw [clN, clN, e.map_opair, e.map_trN hR, e.map_faN hR]

theorem map_fsN (S l x : W) : e (fsN S l x) = fsN (e S) (e l) (e x) := e.map_sep fun i _ => by
  rw [e.forall_mem]; exact forall₂_congr fun j _ => by rw [← e.map_clN hR, ← e.map_clN hR, Ne, e.eq_iff]

/-- The number of the classes at a real is absolute between models with the same reals. -/
theorem map_gmN (S l : W) : e (gmN S l) = gmN (e S) (e l) := by
  rw [gmN, gmN, e.map_lam (F' := fun x => col (fsN (e S) (e l) x) (fsN (e S) (e l) x)) fun x _ => by rw [e.map_col, e.map_fsN hR], hR]

/-- **The bound for a code of a submodel.** Let `W` be a submodel of `U` with the same reals, `S` a code of `W` and `f` a function of `W` in the pointclass `Γ` of `W` that uniformizes `clQ S l`.
Then the rank of `gmN S l`, computed in `U`, is the length of a prewellorder in `Γ`. -/
theorem exists_hasNm_of_clQ (h : AD U) {Γ S l f : W} {κ c : U} (hΓ : IsSdPtCl Γ) (hS : IsCode S l) (hκ : IsOmega1 κ) (hc : IsUltRk κ c) (hf : InR Γ (app f))
    (hQ : ∀ x, x ∈ Rl W → jn x (app f x) ∈ clQ S l) : ∃ α, HasNm Γ α ∧ e α = app c (gmN (e S) (e l)) := by
  have hS' := e.isCode_iff.2 hS
  have hγ := (h.isIndexing_std hκ hS').bd
  obtain ⟨g, α, hg, h1, h2⟩ := e.exists_isNm_bndC hR h (f := f) hκ.1 hc hγ fun x hx => by
    rw [← hR] at hx
    obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
    obtain ⟨g, hg⟩ := (jn_mem_clQ hx' (hf.mem hx')).1 (hQ x hx')
    exact ⟨e g, by rw [← e.map_app, ← e.map_gmN hR, ← e.map_app]; exact e.isOmNm_iff.2 hg⟩
  refine ⟨α, .of_isNm hΓ bndC_subset hg (fun h3 => ?_) (by rw [pwR, ← bndR_eq h2]; exact (hΓ.bndR_mem hf).2), h1⟩
  -- the constant function `0` is below the number of the classes
  have h4 : ∅ ∈ κ := (hκ.2 _).2 ⟨isOrd_empty, leC_of_subset (isOrd_omega.1 _ empty_mem_omega)⟩
  have h5 : lam (Rl U) (fun _ => (∅ : U)) ∈ Fnd κ := mem_Fnd.2 ⟨(isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact h4, fun x hx y hy _ _ => by rw [app_lam hx, app_lam hy]⟩
  have h6 := (hc.mem_iff hγ).2 ⟨_, h5, ⟨_, cstR_mem empty_mem_omega, fun x hx _ => by
    beta_reduce
    rw [app_lam hx]
    obtain ⟨β, hβ⟩ := hS'.exists_mem_gmN hx
    have h7 := hκ.1.mem ((mem_Fnd.1 hγ).1.app_mem hx)
    exact (isOrd_empty.mem_or_subset h7).resolve_right fun h8 => notMem_empty _ (h8 _ hβ)⟩, rfl⟩
  rw [← h1, h3, e.map_empty] at h6
  exact notMem_empty _ h6

/-- The bound for a code of a submodel and a function whose graph is given as a set of reals. -/
theorem exists_hasNm_of_unif (h : AD U) {Γ S l f : W} {κ c : U} (hΓ : IsSdPtCl Γ) (hS : IsCode S l) (hκ : IsOmega1 κ) (hc : IsUltRk κ c) (hf : IsFunc f (Rl W) (Rl W))
    (hg : sep (Rl W) (fun w => odd w = app f (evn w)) ∈ Γ) (hQ : ∀ x, x ∈ Rl W → jn x (app f x) ∈ clQ S l) : ∃ α, HasNm Γ α ∧ e α = app c (gmN (e S) (e l)) :=
  e.exists_hasNm_of_clQ hR h hΓ hS hκ hc ⟨fun v hv => ⟨_, hf.app_mem hv, rfl⟩, inP_sep hg⟩ hQ

/-- The bound for a code of a submodel and a uniformization that is given as a set of pairs. -/
theorem exists_hasNm_of_unifSet (h : AD U) {Γ S l F : W} {κ c : U} (hΓ : IsSdPtCl Γ) (hS : IsCode S l) (hκ : IsOmega1 κ) (hc : IsUltRk κ c) (hF : F ∈ Γ) (hFQ : F ⊆ clQ S l)
    (hu : ∀ x, x ∈ Rl W → ∃! z, z ∈ Rl W ∧ jn x z ∈ F) : ∃ α, HasNm Γ α ∧ e α = app c (gmN (e S) (e l)) := by
  obtain ⟨f, hf, h3⟩ := exists_fn_of_unique (R := fun x z => z ∈ Rl W ∧ jn x z ∈ F) (Rl W) (fun x hx => (hu x hx).exists) fun x hx z z' h4 h5 => (hu x hx).unique h4 h5
  refine e.exists_hasNm_of_unif hR h hΓ hS hκ hc (hf.isFunc fun x hx => (h3 x hx).1) (InP.sep_mem hΓ.toIsPtCl ((InP.of_mem hF).congr fun w hw => ?_)) fun x hx => hFQ _ (h3 x hx).2
  have h6 := h3 _ (evn_mem hw)
  constructor
  · intro h7
    rw [← h7, jn_evn_odd hw] at h6; exact h6.2
  · intro h7
    exact (hu _ (evn_mem hw)).unique ⟨odd_mem hw, by rwa [jn_evn_odd hw]⟩ h6

/-- **The bound for a good class.** Let `Λ` be a good class of a submodel `W` of `U` with the same reals, and `S` a code of `W` on an ordinal below `supNm Λ`. Then the rank of `gmN S l`, computed in
`U`, is below `supNm Λ`. -/
theorem app_gmN_mem_supNm (hW : AD W) (h : AD U) {Λ S l : W} {κ c : U} (hΛ : IsGoodCl Λ) (hS : IsCode S l) (hl : l ∈ supNm Λ) (hκ : IsOmega1 κ) (hc : IsUltRk κ c) :
    app c (gmN (e S) (e l)) ∈ e (supNm Λ) := by
  have hΓ := hΛ.1
  obtain ⟨g, hg⟩ := ((hasNm_iff hΓ (nonempty_iff.2 ⟨_, hS.omega_subset _ empty_mem_omega⟩)).2 hl).exists_isNmIn hΓ
  obtain ⟨F, hF, hFQ, h1⟩ := hΛ.exists_unif hW (hW.clQ_mem hΓ hg hS)
  obtain ⟨α, h4, h5⟩ := e.exists_hasNm_of_unifSet hR h hΓ hS hκ hc hF hFQ fun x hx => h1 x hx (hW.exists_jn_mem_clQ hS hx)
  exact h5 ▸ e.mem_iff.2 (h4.mem_supNm hΓ.toIsPtCl)

end EndEmb

/-- **The bound.** If a function in the pointclass `Γ` uniformizes `clQ S l`, then the rank of `gmN S l` in the order modulo the cone filter is the length of a prewellorder in `Γ`. -/
theorem AD.hasNm_of_clQ (h : AD V) (hΓ : IsSdPtCl Γ) (hS : IsCode S l) (hκ : IsOmega1 κ) (hc : IsUltRk κ c) (hf : InR Γ (app f)) (hQ : ∀ x, x ∈ Rl V → jn x (app f x) ∈ clQ S l) :
    HasNm Γ (app c (gmN S l)) := by
  obtain ⟨α, h1, h2⟩ := (EndEmb.id V).exists_hasNm_of_clQ rfl h hΓ hS hκ hc hf hQ
  exact h2 ▸ h1

/-- The bound for a function whose graph is given as a set of reals. -/
theorem AD.hasNm_of_unif (h : AD V) (hΓ : IsSdPtCl Γ) (hS : IsCode S l) (hκ : IsOmega1 κ) (hc : IsUltRk κ c) (hf : IsFunc f (Rl V) (Rl V))
    (hg : sep (Rl V) (fun w => odd w = app f (evn w)) ∈ Γ) (hQ : ∀ x, x ∈ Rl V → jn x (app f x) ∈ clQ S l) : HasNm Γ (app c (gmN S l)) :=
  h.hasNm_of_clQ hΓ hS hκ hc ⟨fun v hv => ⟨_, hf.app_mem hv, rfl⟩, inP_sep hg⟩ hQ

end SetModel
