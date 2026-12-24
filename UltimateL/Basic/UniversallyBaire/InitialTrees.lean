module

public import UltimateL.Basic.UniversallyBaire.OfTrees

/-!
# Trees given by a condition on every initial segment

`iniTree Y C` is the tree on `ω × Y` of the pairs `(s, t)` of finite sequences of the same length whose initial segments satisfy `C`. Its
branches over a real `x` are the sequences `y` with `C k (x ↾ (k + 1)) (y ↾ (k + 1))` for all `k` (`exists_of_mem_proj_iniTree`), also in an
outer model (`EndEmb.mem_proj_iniTree`).

`IsCompl.of_forall` gives complementing trees from two trees that decide the membership in `A`, and whose projections cover the reals of every `ℙ`-generic extension.
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-- The pairs `(s, t)` of finite sequences whose initial segments satisfy `C`. -/
noncomputable def iniTree (Y : V) (C : V → V → V → Prop) : V :=
  sep (bigU omega fun n => prod (funcs n omega) (funcs n Y)) fun z => ∃ n, n ∈ (omega : V) ∧ ∃ s, ∃ t,
    IsFunc s n omega ∧ IsFunc t n Y ∧ z = opair s t ∧ ∀ k, k ∈ n → C k (rst s (succ k)) (rst t (succ k))

variable {Y : V} {C : V → V → V → Prop}

theorem mem_iniTree (hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2)) {z : V} : z ∈ iniTree Y C ↔ ∃ n, n ∈ (omega : V) ∧ ∃ s, ∃ t,
    IsFunc s n omega ∧ IsFunc t n Y ∧ z = opair s t ∧ ∀ k, k ∈ n → C k (rst s (succ k)) (rst t (succ k)) := by
  have hC' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => C (f c) (g c) (h c) :=
    fun hf hg hh => (hC.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  rw [iniTree, mem_sep]
  refine and_iff_right_of_imp fun ⟨n, hn, s, t, hs, ht, h, _⟩ => (mem_bigU).2 ⟨n, hn, ?_⟩
  rw [h, opair_mem_prod]
  exact ⟨mem_funcs.2 hs, mem_funcs.2 ht⟩

theorem succ_subset_of_mem {n k : V} (hn : n ∈ (omega : V)) (hk : k ∈ n) : succ k ⊆ n := fun z hz => by
  have h := isOrd_of_mem_omega hn
  rcases mem_succ.1 hz with hz | rfl
  · exact h.trans hz hk
  · exact hk

theorem isTreeOn_iniTree (hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2)) : IsTreeOn (iniTree Y C) Y := by
  refine ⟨fun z hz => ?_, fun s t m h hm => ?_⟩
  · obtain ⟨n, hn, s, t, hs, ht, h, -⟩ := (mem_iniTree hC).1 hz
    exact ⟨n, hn, s, t, hs, ht, h⟩
  · obtain ⟨n, hn, s', t', hs, ht, h1, h2⟩ := (mem_iniTree hC).1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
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
    refine (mem_iniTree hC).2 ⟨l, hl, _, _, hs.rst hln, ht.rst hln, rfl, fun k hk => ?_⟩
    rw [rst_rst (succ_subset_of_mem hl hk), rst_rst (succ_subset_of_mem hl hk)]; exact h2 k (hln k hk)

theorem exists_of_mem_proj_iniTree (hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2)) {x : V} (hx : x ∈ proj (iniTree Y C) Y) :
    ∃ y, IsFunc y omega Y ∧ ∀ k, k ∈ (omega : V) → C k (rst x (succ k)) (rst y (succ k)) := by
  obtain ⟨hx, y, hy, h⟩ := mem_proj.1 hx
  refine ⟨y, hy, fun k hk => ?_⟩
  have hk' := succ_mem_omega hk
  obtain ⟨m, -, s, t, hs, -, h1, h2⟩ := (mem_iniTree hC).1 (h _ hk')
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
  have hm := (hx.rst (mem_omega_subset hk')).dom_eq.symm.trans hs.dom_eq
  have h3 := h2 k (hm ▸ mem_succ.2 (.inr rfl))
  rwa [rst_rst (Subset.refl _), rst_rst (Subset.refl _)] at h3

/-- A sequence in an outer model whose initial segments satisfy the condition is a branch. -/
theorem EndEmb.mem_proj_iniTree {U : Type v} [L.Structure U] [IsZF U] (e : EndEmb V U) (hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2)) {x y : U}
    (hx : IsFunc x omega omega) (hy : IsFunc y omega (e Y))
    (h : ∀ k s t, k ∈ (omega : V) → IsFunc s (succ k) omega → IsFunc t (succ k) Y → e s = rst x (e (succ k)) → e t = rst y (e (succ k)) → C k s t) :
    x ∈ proj (e (iniTree Y C)) (e Y) := by
  refine mem_proj.2 ⟨hx, y, hy, fun n hn => ?_⟩
  obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
  have hnω := mem_omega_subset hn
  obtain ⟨s, hs, hs'⟩ := e.exists_fin_func hn' (by rw [e.map_omega]; exact hx.rst hnω)
  obtain ⟨t, ht, ht'⟩ := e.exists_fin_func hn' (hy.rst hnω)
  rw [hs', ht', ← e.map_opair, e.mem_iff]
  refine (mem_iniTree hC).2 ⟨n, hn', s, t, hs, ht, rfl, fun k hk => ?_⟩
  have hk1 := succ_subset_of_mem hn' hk
  exact h k _ _ (mem_omega_subset hn' k hk) (hs.rst hk1) (ht.rst hk1) (by rw [e.map_rst, ← hs', rst_rst (e.subset_iff.2 hk1)])
    (by rw [e.map_rst, ← ht', rst_rst (e.subset_iff.2 hk1)])

end ZF

section ZFC

variable [IsZFC V]

section

variable {Y : V} {C : V → V → V → Prop}

/-- Two trees that decide the membership in `A` and whose projections cover the reals of the `ℙ`-generic extensions are complementing trees. -/
theorem IsCompl.of_forall [Countable V] {ℙ : ForcingNotion V} {A T₀ T₁ α : V} (hA : A ⊆ Rl V) (hα : IsOrd α) (hT₀ : IsTreeOn T₀ α) (hT₁ : IsTreeOn T₁ α)
    (h₀ : ∀ x, x ∈ proj T₀ α → x ∈ A) (h₁ : ∀ x, x ∈ proj T₁ α → x ∉ A)
    (h : ∀ (G : Generic ℙ) (x : G.Ext), IsFunc x omega omega → x ∈ proj (G.chkEmb T₀) (G.chkEmb α) ∨ x ∈ proj (G.chkEmb T₁) (G.chkEmb α)) :
    IsCompl ℙ A T₀ T₁ α := by
  have h3 : ∀ x, IsFunc x omega omega → x ∈ proj T₀ α ∨ x ∈ proj T₁ α := fun x hx => by
    obtain ⟨p, hp⟩ := ℙ.isPoset.1
    obtain ⟨G, -⟩ := exists_generic ℙ hp
    exact (h G _ (G.chkEmb.isReal_iff.2 hx)).imp (G.chkEmb.mem_proj_iff hT₀).1 (G.chkEmb.mem_proj_iff hT₁).1
  have h4 : ¬ ∃ x, x ∈ proj T₀ α ∧ x ∈ proj T₁ α := fun ⟨x, hx, hx'⟩ => h₁ x hx' (h₀ x hx)
  refine ⟨hα, hT₀, hT₁, SetModel.ext fun x => ⟨h₀ x, fun hx => (h3 x (mem_Rl.1 (hA x hx))).resolve_right fun h => h₁ x h hx⟩,
    SetModel.ext fun x => ⟨fun hx => mem_sdiff.2 ⟨mem_Rl.2 (mem_proj.1 hx).1, h₁ x hx⟩, fun hx => ?_⟩,
    fun G => SetModel.ext fun x => ⟨fun hx => mem_sdiff.2 ⟨mem_Rl.2 (mem_proj.1 hx).1, fun h => ?_⟩, fun hx => ?_⟩⟩
  · obtain ⟨hx, hxA⟩ := mem_sdiff.1 hx
    exact (h3 x (mem_Rl.1 hx)).resolve_left fun h => hxA (h₀ x h)
  · exact h4 ((G.chkEmb.disjoint_proj hT₀ hT₁).1 ⟨x, hx, h⟩)
  · obtain ⟨hx, hxA⟩ := mem_sdiff.1 hx
    exact (h G x (mem_Rl.1 hx)).resolve_right hxA

end

end ZFC

end SetModel
