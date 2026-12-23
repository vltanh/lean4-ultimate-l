module

public import UltimateL.Section2.Poset
public import UltimateL.Basic.SetTheory.Magidor
public import UltimateL.Basic.SetTheory.Lift

/-!
# The two algebras and the projection

A `Frame` is the setting of Section 2.2 of the paper: the supercompact cardinal `δ`, the cardinal `κ` of the closure (`δ`
for the full tower, `ω₁` for the countable one), an ordinal `Θ` such that `V_Θ` reflects every formula and
contains its subsets of size less than `δ`, a normal measure `U` on `Pk δ V_Θ`, and the algebras
`𝒜^* = (V_Λ, ∈, g, c)`, with `Θ < Λ`, and `𝒜_* = (V_l, ∈, g₀, c₀)`, with `δ < l < Θ`. The parameters of the argument are
values of constant Skolem functions of `𝒜^*`.

The paper takes `Θ` regular, which does not suffice for its claim that `𝒳[G]` contains `V_Θ`; see `Frame`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- The conditions of the tower at `δ` whose elements have size less than `κ`: the full tower for `κ = δ`, the
countable tower for `κ = ω₁`. -/
noncomputable def condK (κ δ : V) : V := sep (Vs δ) fun a => IsStat a ∧ ∀ x, x ∈ a → SizeLt x κ

@[defn] protected theorem DT.condK {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => condK (f c) (g c) := by unfold UltimateL.condK; prove_def

theorem mem_condK {κ δ a : V} : a ∈ condK κ δ ↔ a ∈ Vs δ ∧ IsStat a ∧ ∀ x, x ∈ a → SizeLt x κ := by
  rw [condK, mem_sep]

theorem condP_eq {δ : V} (hδ : IsInacc δ) : condP δ = condK δ δ := ext fun a => by
  rw [mem_condP, mem_condK]
  exact and_congr_right fun ha => (and_iff_left fun x hx =>
    hδ.sizeLt_of_mem (isTrans_Vs hδ.1.1.1 a ha x hx)).symm

theorem condQ_eq {κ δ : V} (hκ : IsOmega1 κ) : condQ δ = condK κ δ := ext fun a => by
  rw [mem_condQ, mem_condK]; simp only [hκ.sizeLt_iff]

/-- `A` is predense: every condition is compatible with an element of `A`. Maximal antichains and dense
sets are predense. -/
def Predense (P A : V) : Prop := A ⊆ P ∧ ∀ a, a ∈ P → ∃ b, b ∈ A ∧ ∃ d, d ∈ P ∧ Pr d a ∧ Pr d b

@[defn] protected theorem DP.predense {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => Predense (f c) (g c) := by unfold Predense; prove_def

variable (V) in
/-- The setting of Section 2.2.

Departure from the paper: the paper takes for `Θ` "a big enough regular cardinal". The claim that `V_Θ ⊆ 𝒳̄[G]` needs `V_Θ` to be closed under subsets
of size less than `δ` and to satisfy the instances of replacement that the generic ultrapower uses. Here `V_Θ` reflects every formula (`refl`),
because the library compares generic extensions of `𝒳` and of `V_Θ` as extensions of models of ZFC; a beth fixed point `Θ` of cofinality at least `δ` would also
repair the step. Such a `Θ` need not exist in `V`. It exists in an elementary extension of `V` (`exists_reflecting_extension`), to which a counterexample is
transferred. -/
structure Frame where
  /-- The supercompact cardinal. -/
  δ : V
  /-- The cardinal of the closure. -/
  κ : V
  /-- The height of the reflecting rank-initial segment. -/
  Θ : V
  /-- The height of the algebra `𝒜^*`. -/
  Λ : V
  /-- The choice function of `𝒜^*`. -/
  g : V
  /-- The constant of `𝒜^*`. -/
  c : V
  /-- The base of the height of `𝒜_*`. -/
  l₀ : V
  /-- The height of the algebra `𝒜_*`. -/
  l : V
  /-- The choice function of `𝒜_*`. -/
  g₀ : V
  /-- The constant of `𝒜_*`. -/
  c₀ : V
  /-- The normal measure on `Pk δ V_Θ`. -/
  U : V
  sc : IsSupercompact δ
  κ_eq : κ = δ ∨ IsOmega1 κ
  limΘ : IsLim Θ
  refl : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ
  closedΘ : ∀ s, s ⊆ Vs Θ → SizeLt s δ → s ∈ Vs Θ
  limΛ : IsLim Λ
  Θ_mem : Θ ∈ Λ
  alg : IsAlg (Vs Λ) g c
  lim_l : IsLim l
  cof_l : ∀ α, α ∈ l → ∃ k, k ∈ (omega : V) ∧ α ⊆ addN l₀ k ∧ addN l₀ k ∈ l
  δ_mem : δ ∈ l
  l_mem : l ∈ Θ
  alg₀ : IsAlg (Vs l) g₀ c₀
  g₀_mem : g₀ ∈ Vs Θ
  meas : IsNormalMeasure U δ (Vs Θ)
  skδ : SkF (Vs Λ) g c fun _ => δ
  skκ : SkF (Vs Λ) g c fun _ => κ
  skΘ : SkF (Vs Λ) g c fun _ => Vs Θ
  skl₀ : SkF (Vs Λ) g c fun _ => l₀
  skl : SkF (Vs Λ) g c fun _ => l
  skg₀ : SkF (Vs Λ) g c fun _ => g₀
  skc₀ : SkF (Vs Λ) g c fun _ => c₀
  skU : SkF (Vs Λ) g c fun _ => U
  skδ₀ : SkF (Vs l) g₀ c₀ fun _ => δ

namespace Frame

variable (F : Frame V)

theorem inacc : IsInacc F.δ := F.sc.isInacc

theorem ordδ : IsOrd F.δ := F.sc.1

theorem smallδ : SmallCard F.δ := F.sc.smallCard

theorem smallκ : SmallCard F.κ := by
  rcases F.κ_eq with h | h
  · rw [h]; exact F.smallδ
  · exact h.smallCard

theorem limκ : IsLim F.κ := F.smallκ.1.1

theorem ordκ : IsOrd F.κ := F.limκ.1

theorem cardκ : IsCard F.κ := F.smallκ.1.isCard

theorem κ_subset : F.κ ⊆ F.δ := by
  rcases F.κ_eq with h | h
  · rw [h]; exact Subset.refl _
  · exact F.ordδ.1 _ (F.sc.hartogs_mem F.sc.2.1 h.isCard h.2)

theorem κ_mem_or : F.κ = F.δ ∨ F.κ ∈ F.δ :=
  F.κ_eq.imp id fun h => F.sc.hartogs_mem F.sc.2.1 h.isCard h.2

theorem sizeLt_δ {x : V} (h : SizeLt x F.κ) : SizeLt x F.δ :=
  let ⟨α, hα, h⟩ := h; ⟨α, F.κ_subset α hα, h⟩

theorem VsΘ_mem : Vs F.Θ ∈ Vs F.Λ := F.skΘ.mem F.alg F.alg.const_mem

theorem VsΘ_subset : Vs F.Θ ⊆ Vs F.Λ := F.alg.trans _ F.VsΘ_mem

theorem Vsl_subset : Vs F.l ⊆ Vs F.Θ := Vs_mono F.lim_l.1 F.limΘ.1 (F.limΘ.1.1 _ F.l_mem)

theorem Vsδ_subset : Vs F.δ ⊆ Vs F.l := Vs_mono F.ordδ F.lim_l.1 (F.lim_l.1.1 _ F.δ_mem)

theorem δ_memΘ : F.δ ∈ F.Θ := F.limΘ.1.trans F.δ_mem F.l_mem

theorem ord_memΘ {α : V} (h : α ∈ F.Θ) : α ∈ Vs F.Θ := ord_mem_Vs F.limΘ h

theorem δ_subset : F.δ ⊆ Vs F.δ := fun _ h => ord_mem_Vs F.sc.isLim h

theorem κ_memΘ : F.κ ∈ Vs F.Θ := by
  rcases F.κ_mem_or with h | h
  · rw [h]; exact F.ord_memΘ F.δ_memΘ
  · exact F.ord_memΘ (F.limΘ.1.trans h F.δ_memΘ)

theorem l₀_mem : F.l₀ ∈ Vs F.Θ := by
  obtain ⟨k, hk, h1, h2⟩ := F.cof_l _ F.δ_mem
  -- `l₀` is a subset of `l₀ + k`
  have h3 : F.l₀ ⊆ addN F.l₀ k := fun z hz => by rw [addN_eq]; simp [hz]
  exact F.Vsl_subset _ (isTrans_mem_Vs F.lim_l h3 (ord_mem_Vs F.lim_l h2))

/-! ### Elementary submodels of `𝒜^*` -/

section Sub

variable {F} {X : V → Prop} (hX : SkClosed (Vs F.Λ) F.g F.c X)

/-- The elements in `V_Θ` of an elementary submodel of `𝒜^*`, as an elementary submodel of the universe. -/
noncomputable def sub : L.ElementarySubstructure V := hX.elementary F.alg F.skΘ F.refl

theorem mem_sub {x : V} : x ∈ F.sub hX ↔ X x ∧ x ∈ Vs F.Θ := Iff.rfl

theorem δ_sub : F.δ ∈ F.sub hX := ⟨let ⟨_, h⟩ := hX.nonempty; hX.skF F.skδ h, F.ord_memΘ F.δ_memΘ⟩

theorem κ_sub : F.κ ∈ F.sub hX := ⟨let ⟨_, h⟩ := hX.nonempty; hX.skF F.skκ h, F.κ_memΘ⟩

theorem l_sub : F.l ∈ F.sub hX := ⟨let ⟨_, h⟩ := hX.nonempty; hX.skF F.skl h, F.ord_memΘ F.l_mem⟩

theorem l₀_sub : F.l₀ ∈ F.sub hX := ⟨let ⟨_, h⟩ := hX.nonempty; hX.skF F.skl₀ h, F.l₀_mem⟩

theorem g₀_sub : F.g₀ ∈ F.sub hX := ⟨let ⟨_, h⟩ := hX.nonempty; hX.skF F.skg₀ h, F.g₀_mem⟩

theorem c₀_sub : F.c₀ ∈ F.sub hX :=
  ⟨let ⟨_, h⟩ := hX.nonempty; hX.skF F.skc₀ h, F.Vsl_subset _ F.alg₀.const_mem⟩

end Sub

/-- The elementary submodel of the universe given by an internal elementary submodel of `𝒜^*`. -/
noncomputable abbrev sb {F : Frame V} {X : V} (hX : IsElem (Vs F.Λ) F.g F.c X) : L.ElementarySubstructure V :=
  F.sub (isElem_iff.1 hX)

theorem mem_sb {F : Frame V} {X x : V} (hX : IsElem (Vs F.Λ) F.g F.c X) : x ∈ F.sb hX ↔ x ∈ X ∧ x ∈ Vs F.Θ := Iff.rfl

theorem mem_inter_sb {F : Frame V} {X : V} (hX : IsElem (Vs F.Λ) F.g F.c X) (x : V) :
    x ∈ X ∩ Vs F.Θ ↔ x ∈ F.sb hX := mem_inter

/-! ### The projection -/

theorem dl_inter {δ X W : V} (h : δ ⊆ W) : dl δ (X ∩ W) = dl δ X := by
  unfold dl
  rw [show X ∩ W ∩ δ = X ∩ δ from ext fun z => by
    simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h' => ⟨⟨h'.1, h z h'.2⟩, h'.2⟩⟩]

/-- The trace of a condition of `𝕏^*` is a condition of `𝕏_*`. -/
theorem inter_mem {X : V} (hX : X ∈ xP F.κ (Vs F.Λ) F.g F.c) : X ∩ Vs F.l ∈ xP F.κ (Vs F.l) F.g₀ F.c₀ := by
  obtain ⟨hE, hs⟩ := mem_xP.1 hX
  have hm := F.mem_inter_sb hE
  have hSk : Sk (Vs F.l) F.g₀ F.c₀ ∈ F.sb hE := by
    have h1 : DT2 (fun d : Fin 3 → F.sb hE => Sk (Vs (d 0)) (d 1) (d 2))
        fun d : Fin 3 → V => Sk (Vs (d 0)) (d 1) (d 2) := by
      unfold Sk clo cloN cloStep skOp skBase pfst psnd tr lam app ran opair succ; prove_same
    have h2 := h1.map (Sub.inc (F.sb hE)) ![⟨_, F.l_sub _⟩, ⟨_, F.g₀_sub _⟩, ⟨_, F.c₀_sub _⟩]
    exact h2 ▸ (Sk (Vs _) _ _ : F.sb hE).2
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  have h1 := Sub.subset_of_countable hm hSk (hω₁.sizeLt_iff.1 (sizeLt_Sk hω₁.smallCard))
  refine mem_xP.2 ⟨⟨fun z hz => (mem_inter.1 hz).2, ⟨∅, mem_inter.2 ⟨(Sub.empty_mem (M := F.sb hE)).1,
    F.alg₀.empty_mem⟩⟩, fun x y hx hy => ?_, fun f hf x hx => ?_⟩, SmallCard.subset (fun z hz => (mem_inter.1 hz).1) hs⟩
  · obtain ⟨hx, hx'⟩ := mem_inter.1 hx
    obtain ⟨hy, hy'⟩ := mem_inter.1 hy
    exact mem_inter.2 ⟨hE.2.2.1 x y hx hy, F.alg₀.opair_mem x y hx' hy'⟩
  · obtain ⟨hx, hx'⟩ := mem_inter.1 hx
    exact mem_inter.2 ⟨(Sub.app_mem (M := F.sb hE) (h1 f hf) ⟨hx, F.Vsl_subset x hx'⟩).1, Sk.app_mem F.alg₀ hf hx'⟩

/-- The projection preserves the order. -/
theorem endExt_inter {X Y : V} (h : EndExt F.δ Y X) : EndExt F.δ (Y ∩ Vs F.l) (X ∩ Vs F.l) := by
  have hδl : F.δ ⊆ Vs F.l := Subset.trans F.δ_subset F.Vsδ_subset
  refine .of_mem (fun z hz => mem_inter.2 ⟨h.1 z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩) fun z hz hzV => ?_
  rw [dl_inter hδl] at hzV
  exact mem_inter.2 ⟨(h.mem_iff hzV).2 (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩

/-- The value of a cut function. -/
theorem app_cut {f x W W' y : V} (hy : y ∈ W) (h : app f (opair x y) ∈ W') :
    app (cut f (opair x (opair W W'))) y = app f (opair x y) := ext fun w => by
  rw [mem_app]
  constructor
  · rintro ⟨v, hv, hw⟩; exact (opair_mem_cut.1 hv).2.2 ▸ hw
  · exact fun hw => ⟨_, opair_mem_cut.2 ⟨hy, h, rfl⟩, hw⟩

theorem cut_subset (f x W W' : V) : cut f (opair x (opair W W')) ⊆ prod W W' := fun p hp => by
  obtain ⟨u, h1, h2, rfl⟩ := mem_cut.1 hp
  exact opair_mem_prod.2 ⟨h1, h2⟩

/-- **Lemma 2.6** (`lemma:projection`). `X ↦ X ∩ V_l` is a projection from `𝕏^*` to `𝕏_*`: every extension `Y` of
`X ∩ V_l` is the trace of an extension of `X`, the hull of `X ∪ Y`. -/
theorem projection {X Y : V} (hX : X ∈ xP F.κ (Vs F.Λ) F.g F.c) (hY : Y ∈ xP F.κ (Vs F.l) F.g₀ F.c₀)
    (h : EndExt F.δ Y (X ∩ Vs F.l)) :
    ∃ X', X' ∈ xP F.κ (Vs F.Λ) F.g F.c ∧ EndExt F.δ X' X ∧ X' ∩ Vs F.l = Y := by
  obtain ⟨hE, hs⟩ := mem_xP.1 hX
  obtain ⟨hE₀, hs₀⟩ := mem_xP.1 hY
  have hYB : Y ⊆ Vs F.Λ := Subset.trans hE₀.1 (Subset.trans F.Vsl_subset F.VsΘ_subset)
  have hX' := isElem_hul_pair F.alg hE hYB hE₀.2.1 hE₀.2.2.1
  have hsk := isElem_iff.1 hE
  have key : hul (Vs F.Λ) F.g F.c X Y ∩ Vs F.l = Y := by
    refine Subset.antisymm (fun z hz => ?_) fun z hz =>
      mem_inter.2 ⟨subset_hul_right F.alg hE.1 hYB hE.2.1 z hz, hE₀.1 z hz⟩
    obtain ⟨hz, hzl⟩ := mem_inter.1 hz
    obtain ⟨f, hf, x, hx, y, hy, rfl⟩ := mem_hul.1 hz
    -- a stage of `V_l`, coded in `X`, that contains the argument and the value
    obtain ⟨β, hβ, hβX, h1, h2⟩ : ∃ β, β ∈ F.l ∧ β ∈ F.sb hE ∧ y ∈ Vs β ∧ app f (opair x y) ∈ Vs β := by
      have h3 := (mem_Vs F.lim_l.1).1 (hE₀.1 y hy)
      have h4 := (mem_Vs F.lim_l.1).1 hzl
      have hα : succ (rk y) ∪ succ (rk (app f (opair x y))) ∈ F.l := by
        have := (mem_Vs F.lim_l.1).1 (union_mem_Vs F.lim_l (ord_mem_Vs F.lim_l (F.lim_l.2.2 _ h3))
          (ord_mem_Vs F.lim_l (F.lim_l.2.2 _ h4)))
        rwa [rk_ord ((isOrd_rk _).succ.union (isOrd_rk _).succ)] at this
      obtain ⟨k, hk, h5, h6⟩ := F.cof_l _ hα
      have hO := F.lim_l.1.mem h6
      have h7 : ∀ k, k ∈ (omega : V) → addN F.l₀ k ∈ Vs F.Θ → addN F.l₀ k ∈ X := fun k hk =>
        omega_induction (P := fun k => addN F.l₀ k ∈ Vs F.Θ → addN F.l₀ k ∈ X) (by unfold addN; prove_def)
          (fun _ => by rw [addN_zero]; exact (F.l₀_sub hsk).1) (fun k _ ih h => by
            rw [addN_succ] at h ⊢
            have h8 := isTrans_Vs F.limΘ.1 _ h (addN F.l₀ k) (by simp)
            exact (Sub.succ_mem (M := F.sb hE) ⟨ih h8, h8⟩).1) hk
      have h8 := F.Vsl_subset _ (ord_mem_Vs F.lim_l h6)
      exact ⟨_, h6, ⟨h7 k hk h8, h8⟩, (mem_Vs hO).2 (h5 _ (by simp)), (mem_Vs hO).2 (h5 _ (by simp))⟩
    have hW := (Sub.Vs_mem hβX).1
    have hC := hsk.cut F.alg hf hx hW hW
    have hVl := Vs_mem_Vs F.lim_l hβ
    have hCl : cut f (opair x (opair (Vs β) (Vs β))) ∈ Vs F.l :=
      isTrans_mem_Vs F.lim_l (cut_subset _ _ _ _) (prod_mem_Vs F.lim_l hVl hVl)
    have hCY := h.1 _ (mem_inter.2 ⟨hC, hCl⟩)
    rw [← app_cut h1 h2]
    exact (isElem_iff.1 hE₀).app_mem F.lim_l F.alg₀ hCY hy
  have hδl : F.δ ⊆ Vs F.l := Subset.trans F.δ_subset F.Vsδ_subset
  refine ⟨_, mem_xP.2 ⟨hX', sizeLt_hul F.smallκ hs hs₀⟩, .of_mem (subset_hul_left F.alg hE.1 hYB hE₀.2.1)
    fun z hz hzV => ?_, key⟩
  have hzδ : z ∈ Vs F.δ := Vs_mono (isOrd_dl F.ordδ X) F.ordδ (dl_subset F.ordδ X) z hzV
  have hzY : z ∈ Y := key ▸ mem_inter.2 ⟨hz, F.Vsδ_subset z hzδ⟩
  exact (mem_inter.1 ((h.mem_iff (by rwa [dl_inter hδl])).2 hzY)).1

end Frame

end UltimateL
