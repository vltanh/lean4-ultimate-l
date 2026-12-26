module

public import UltimateL.Basic.Suslin.SuslinCoreDefs
public import UltimateL.Basic.Suslin.SuslinTopDefs
public import UltimateL.Basic.Suslin.WellorderedUnions
public import UltimateL.Basic.Suslin.GoodTreeDefs
public import UltimateL.Basic.Determinacy.NormedTrees

/-!
# The structure of the class of the Suslin sets

Let AD and dependent choice for sets of reals hold. Let `𝒮` be the set `susC` of the Suslin sets of reals and `Λ = gdM V` the largest good class, with `δ = supNm Λ`.

* `AD.isPtCl_susC`, `AD.isPtCl_dlC_susC`: the class `𝒮` and the class `dlC 𝒮` of the complements are pointclasses (`IsPtCl`). For `dlC 𝒮` the closure under the existential quantifier over the
  reals comes from second periodicity. `AD.isSdPtCl_scsC`: the common sets of the two classes form a pointclass that is closed under complements.
* `AD.exists_pre_of_isSuslin`: a Suslin set whose complement is not Suslin is complete for `𝒮` under continuous preimages.
* `AD.bigU_mem_dlC`: if there is such a set, then `dlC 𝒮` is closed under unions of length less than `δ`.

Let `X` be a Suslin set with a complement that is not Suslin, and `φ` a norm of `X` onto the regular cardinal `δ` with Suslin relations and with initial segments in `Λ` (`IsSuslinCore X φ`).

* `IsSuslinCore.isSuslin_bigU`: `𝒮` is closed under unions of length `δ`.
* `IsSuslinCore.gdM_eq`: `Λ` is the set `scsC` of the sets of reals that are Suslin and co-Suslin. A set `E` that is Suslin and co-Suslin is the increasing union of the projections of the parts of a
  tree on `ω × γ`, `γ < δ`. If it is not one of them, then it has a norm with relations in `dlC 𝒮` and values that are unbounded in `δ`, so `X` is in `dlC 𝒮`.
* `IsSuslinCore.suslinTop`: these data give a term of `SuslinTop V`.

For a term `S` of `SuslinTop V`:

* `SuslinTop.exists_eq_of_subset`, `SuslinTop.exists_eq_tree`: each model of ZF that is embedded in `V` with the same reals and contains `S.X` contains every subset of `S.δ` and the tree `S.T`.
* `SuslinTop.isGood`: the class of the Suslin and co-Suslin sets is good in the sense of `IsGood`: it is closed under the operations of real formulas and has uniformizations.

## References

* A. S. Kechris, W. H. Woodin and others, *Scales and Suslin cardinals*, Cabal Seminar.
* Y. N. Moschovakis, *Descriptive set theory*, 6C and 7D.
* P. B. Larson, *Extensions of the axiom of determinacy*, 2023.
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The branches of a tree with bounded values -/

section Bounded

variable {T γ γ' δ x : V}

/-- The reals with a branch in a tree on `ω × δ` that has values in `γ` form the projection of a tree on `ω × γ`. -/
theorem IsTreeOn.isSus_proj_sub (hT : IsTreeOn T δ) (γ : V) : IsSus γ (proj T γ) := by
  have hm : ∀ s t, opair s t ∈ sep T (fun z => psnd z ∈ FinSeq γ) ↔ opair s t ∈ T ∧ t ∈ FinSeq γ := fun s t => by rw [mem_sep, psnd_opair]
  refine ⟨sep T fun z => psnd z ∈ FinSeq γ, ⟨fun z hz => ?_, fun s t m h hm' => ?_⟩, SetModel.ext fun x => ?_⟩
  · obtain ⟨m, hmω, s, t, hs, ht, rfl⟩ := hT.1 z ((mem_sep).1 hz).1
    obtain ⟨k, -, ht'⟩ := mem_FinSeq.1 ((hm s t).1 hz).2
    refine ⟨m, hmω, s, t, hs, ?_, rfl⟩
    rwa [← ht'.dom_eq, ht.dom_eq] at ht'
  · obtain ⟨h1, h2⟩ := (hm s t).1 h
    exact (hm _ _).2 ⟨hT.2 s t m h1 hm', rst_mem_FinSeq_num h2 hm'⟩
  · rw [mem_proj, mem_proj]
    exact and_congr_right fun _ => exists_congr fun y => and_congr_right fun hy => forall₂_congr fun m hm' => by
      rw [hm, and_iff_left (hy.rst_mem_FinSeq hm')]

theorem proj_mono (T : V) (h : γ ⊆ γ') : proj T γ ⊆ proj T γ' := fun x hx => by
  obtain ⟨hx, y, hy, h1⟩ := mem_proj.1 hx
  exact mem_proj.2 ⟨hx, y, hy.isFn.isFunc fun k hk => h _ (hy.app_mem hk), h1⟩

/-- Every branch of a tree on `ω × δ`, `δ` regular and uncountable, has bounded values. -/
theorem IsReg.mem_proj_iff (hδ : IsReg δ) (hω : omega ∈ δ) (T : V) : x ∈ proj T δ ↔ ∃ γ, γ ∈ δ ∧ x ∈ proj T γ := by
  constructor
  · intro hx
    obtain ⟨hx, y, hy, h1⟩ := mem_proj.1 hx
    obtain ⟨β, hβ, h2⟩ := hδ.2 _ hω y hy
    exact ⟨β, hβ, mem_proj.2 ⟨hx, y, hy.isFn.isFunc h2, h1⟩⟩
  · rintro ⟨γ, hγ, hx⟩; exact proj_mono T (hδ.1.1.1 _ hγ) x hx

end Bounded

/-! ### The Suslin sets as a pointclass -/

section Suslin

variable {A F X Y : V}

/-- The class of all sets of reals. -/
theorem isSdPtCl_power : IsSdPtCl (power (Rl V)) where
  sub _ hA := mem_power.1 hA
  pre f A _ _ := mem_power.2 fun _ hx => ((mem_sep).1 hx).1
  clopen O hO _ := mem_power.2 hO.1
  union X hX := mem_power.2 fun x hx => let ⟨i, hi, h⟩ := (mem_bigU).1 hx; mem_power.1 (hX i hi) x h
  inter X _ := mem_power.2 fun _ hx => ((mem_sep).1 hx).1
  ex A _ := mem_power.2 fun _ hx => ((mem_sep).1 hx).1
  compl A _ := mem_power.2 fun _ hx => (mem_sdiff.1 hx).1

/-- A Suslin set is the projection of a tree on an infinite ordinal that is the length of a norm of the reals. -/
theorem IsSuslin.exists_mem_supNm (hA : IsSuslin A) : ∃ l, l ∈ supNm (power (Rl V)) ∧ omega ⊆ l ∧ IsSus l A := by
  obtain ⟨κ, T, hκ, hω, ⟨g, hg, hs⟩, hT, h⟩ := hA.exists_tree_isImR
  exact ⟨κ, HasNm.mem_supNm isSdPtCl_power.toIsPtCl ⟨g, ⟨hκ, hg, hs⟩, mem_power.2 (nmR_subset g)⟩, hω, T, hT, h⟩

/-- **A sequence of Suslin sets has a sequence of trees on one ordinal**, under AD and dependent choice for sets of reals. -/
theorem AD.exists_trees_of_isSuslin (h : AD V) (hD : DCon (power (Rl V))) (hF : ∀ i, i ∈ (omega : V) → IsSuslin (app F i)) :
    ∃ l 𝒯 : V, IsOrd l ∧ omega ⊆ l ∧ ∀ i, i ∈ (omega : V) → IsTreeOn (app 𝒯 i) l ∧ app F i = proj (app 𝒯 i) l := by
  let P : V → V → Prop := fun i l => l ∈ supNm (power (Rl V)) ∧ IsSus l (app F i)
  have hP : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => by prove_def
  have h1 : ∀ i, i ∈ (omega : V) → app (lam omega fun i => lst (P i)) i = lst (P i) := fun i hi => app_lam (F := fun i => lst (P i)) hi
  have h2 : ∀ i, i ∈ (omega : V) → P i (lst (P i)) := fun i hi => by
    obtain ⟨l, hl, -, h2⟩ := (hF i hi).exists_mem_supNm
    exact (lst_spec (P := P i) ((isOrd_supNm _).mem hl) ⟨hl, h2⟩ (hP (by prove_def) (by prove_def))).2.1
  obtain ⟨β, hβ, h3⟩ := supNm_cof hD isSdPtCl_power.toIsPtCl (h := lam omega fun i => lst (P i)) fun i hi => by rw [h1 i hi]; exact (h2 i hi).1
  obtain ⟨l, hln, -, hω, hβl⟩ := exists_hasNm_above isSdPtCl_power hβ
  obtain ⟨𝒯, h4⟩ := h.exists_trees hln.isOrd hω hln.isImR (F := F) fun i hi =>
    (h2 i hi).2.mono (leC_of_subset (Subset.trans (((isOrd_supNm _).mem hβ).1 _ (h1 i hi ▸ h3 i hi)) hβl))
  exact ⟨l, 𝒯, hln.isOrd, hω, h4⟩

theorem AD.isSuslin_iUnion (h : AD V) (hD : DCon (power (Rl V))) (hF : ∀ i, i ∈ (omega : V) → IsSuslin (app F i)) : IsSuslin (bigU omega (app F)) := by
  obtain ⟨l, 𝒯, hl, hω, h1⟩ := h.exists_trees_of_isSuslin hD hF
  rw [show bigU omega (app F) = bigU omega fun i => proj (app 𝒯 i) l from SetModel.ext fun x => by
    rw [mem_bigU, mem_bigU]; exact exists_congr fun i => and_congr_right fun hi => by rw [(h1 i hi).2]]
  exact (isSus_iUnion hl hω fun i hi => (h1 i hi).1).isSuslin hl

theorem AD.isSuslin_iInter (h : AD V) (hD : DCon (power (Rl V))) (hF : ∀ i, i ∈ (omega : V) → IsSuslin (app F i)) :
    IsSuslin (sep (Rl V) fun x => ∀ i, i ∈ (omega : V) → x ∈ app F i) := by
  obtain ⟨l, 𝒯, hl, -, h1⟩ := h.exists_trees_of_isSuslin hD hF
  rw [show (sep (Rl V) fun x => ∀ i, i ∈ (omega : V) → x ∈ app F i) = sep (Rl V) fun x => ∀ i, i ∈ (omega : V) → x ∈ proj (app 𝒯 i) l from SetModel.ext fun x => by
    rw [mem_sep, mem_sep]; exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [(h1 i hi).2]]
  exact (isSus_iInter hl).isSuslin hl

/-- **The Suslin sets form a pointclass**, under AD and dependent choice for sets of reals. -/
theorem AD.isPtCl_susC (h : AD V) (hD : DCon (power (Rl V))) : IsPtCl (susC V) where
  sub _ hA := (mem_susC.1 hA).subset
  pre _ _ hf hA := mem_susC.2 ((mem_susC.1 hA).pre hf)
  clopen _ hO _ := mem_susC.2 hO.scs.1
  union _ hX := mem_susC.2 (h.isSuslin_iUnion hD fun i hi => mem_susC.1 (hX i hi))
  inter _ hX := mem_susC.2 (h.isSuslin_iInter hD fun i hi => mem_susC.1 (hX i hi))
  ex _ hA := mem_susC.2 (mem_susC.1 hA).ex

end Suslin

/-! ### The class of the complements -/

/-- The class of the complements of the sets in `Γ`. -/
noncomputable def dlC (Γ : V) : V := sep (power (Rl V)) fun A => Rl V \ A ∈ Γ

@[defn] protected theorem DT.dlC {f : (Fin n → V) → V} (hf : DT f) : DT fun c => dlC (f c) := by unfold SetModel.dlC; prove_def

section Dual

variable {Γ Λ A B E X Y U γ : V}

theorem mem_dlC : A ∈ dlC Γ ↔ A ⊆ Rl V ∧ Rl V \ A ∈ Γ := by rw [dlC, mem_sep, mem_power]

/-- The class of the complements of a pointclass that is closed under universal quantifiers over the reals is a pointclass. -/
theorem IsPtCl.dlC (hΓ : IsPtCl Γ) (ha : ∀ A, A ∈ Γ → sep (Rl V) (fun x => ∀ y, y ∈ Rl V → jn x y ∈ A) ∈ Γ) : IsPtCl (SetModel.dlC Γ) where
  sub _ hA := (mem_dlC.1 hA).1
  pre f A hf hA := mem_dlC.2 ⟨fun _ hx => ((mem_sep).1 hx).1, by rw [compl_pre hf.1]; exact hΓ.pre f _ hf (mem_dlC.1 hA).2⟩
  clopen O hO hO' := mem_dlC.2 ⟨hO.1, hΓ.clopen _ hO' (by rwa [compl_compl_Rl hO.1])⟩
  union X hX := by
    refine mem_dlC.2 ⟨fun x hx => let ⟨i, hi, h⟩ := (mem_bigU).1 hx; (mem_dlC.1 (hX i hi)).1 x h, ?_⟩
    have h1 : ∀ i, i ∈ (omega : V) → app (lam omega fun i => Rl V \ app X i) i = Rl V \ app X i := fun i hi => app_lam hi
    have h2 := hΓ.inter (lam omega fun i => Rl V \ app X i) fun i hi => by rw [h1 i hi]; exact (mem_dlC.1 (hX i hi)).2
    rwa [show sep (Rl V) (fun x => ∀ i, i ∈ (omega : V) → x ∈ app (lam omega fun i => Rl V \ app X i) i) = Rl V \ bigU omega (app X) from SetModel.ext fun x => ?_] at h2
    rw [mem_sep, mem_sdiff, mem_bigU]
    refine and_congr_right fun hx => ⟨fun h3 ⟨i, hi, h4⟩ => ?_, fun h3 i hi => ?_⟩
    · have h5 := h3 i hi; rw [h1 i hi] at h5; exact (mem_sdiff.1 h5).2 h4
    · rw [h1 i hi]; exact mem_sdiff.2 ⟨hx, fun h4 => h3 ⟨i, hi, h4⟩⟩
  inter X hX := by
    refine mem_dlC.2 ⟨fun x hx => ((mem_sep).1 hx).1, ?_⟩
    have h1 : ∀ i, i ∈ (omega : V) → app (lam omega fun i => Rl V \ app X i) i = Rl V \ app X i := fun i hi => app_lam hi
    have h2 := hΓ.union (lam omega fun i => Rl V \ app X i) fun i hi => by rw [h1 i hi]; exact (mem_dlC.1 (hX i hi)).2
    rwa [show bigU omega (app (lam omega fun i => Rl V \ app X i)) = Rl V \ sep (Rl V) (fun x => ∀ i, i ∈ (omega : V) → x ∈ app X i) from SetModel.ext fun x => ?_] at h2
    rw [mem_sdiff, mem_sep, mem_bigU]
    constructor
    · rintro ⟨i, hi, h3⟩; rw [h1 i hi, mem_sdiff] at h3; exact ⟨h3.1, fun h4 => h3.2 (h4.2 i hi)⟩
    · rintro ⟨h3, h4⟩
      by_contra h5
      exact h4 ⟨h3, fun i hi => by_contra fun h6 => h5 ⟨i, hi, by rw [h1 i hi, mem_sdiff]; exact ⟨h3, h6⟩⟩⟩
  ex A hA := by
    refine mem_dlC.2 ⟨fun x hx => ((mem_sep).1 hx).1, ?_⟩
    have h2 := ha _ (mem_dlC.1 hA).2
    rwa [show sep (Rl V) (fun x => ∀ y, y ∈ Rl V → jn x y ∈ Rl V \ A) = Rl V \ sep (Rl V) (fun x => ∃ y, y ∈ Rl V ∧ jn x y ∈ A) from SetModel.ext fun x => ?_] at h2
    rw [mem_sep, mem_sdiff, mem_sep]
    refine and_congr_right fun hx => ⟨fun h3 ⟨_, y, hy, h4⟩ => (mem_sdiff.1 (h3 y hy)).2 h4, fun h3 y hy => mem_sdiff.2 ⟨jn_mem hx hy, fun h4 => h3 ⟨hx, y, hy, h4⟩⟩⟩

/-- **The complements of the Suslin sets form a pointclass.** -/
theorem AD.isPtCl_dlC_susC (h : AD V) (hD : DCon (power (Rl V))) : IsPtCl (dlC (susC V)) :=
  (h.isPtCl_susC hD).dlC fun _ hA => mem_susC.2 (h.isSuslin_all hD.real (mem_susC.1 hA))

theorem mem_dlC_susC : A ∈ dlC (susC V) ↔ A ⊆ Rl V ∧ IsSuslin (Rl V \ A) := by rw [mem_dlC, mem_susC]

theorem mem_scsC_iff : A ∈ scsC V ↔ A ∈ susC V ∧ A ∈ dlC (susC V) := by
  rw [mem_scsC, mem_susC, mem_dlC_susC]; exact ⟨fun h => ⟨h.1, h.subset, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- **The Suslin and co-Suslin sets form a pointclass that is closed under complements.** -/
theorem AD.isSdPtCl_scsC (h : AD V) (hD : DCon (power (Rl V))) : IsSdPtCl (scsC V) := by
  have h1 := h.isPtCl_susC hD
  have h2 := h.isPtCl_dlC_susC hD
  have h3 := fun {A : V} (hA : A ∈ scsC V) => mem_scsC_iff.1 hA
  exact
  { sub := fun A hA => (mem_scsC.1 hA).subset
    pre := fun f A hf hA => mem_scsC.2 ((mem_scsC.1 hA).pre hf)
    clopen := fun O hO _ => mem_scsC.2 hO.scs
    union := fun X hX => mem_scsC_iff.2 ⟨h1.union X fun i hi => (h3 (hX i hi)).1, h2.union X fun i hi => (h3 (hX i hi)).2⟩
    inter := fun X hX => mem_scsC_iff.2 ⟨h1.inter X fun i hi => (h3 (hX i hi)).1, h2.inter X fun i hi => (h3 (hX i hi)).2⟩
    ex := fun A hA => mem_scsC_iff.2 ⟨h1.ex A (h3 hA).1, h2.ex A (h3 hA).2⟩
    compl := fun A hA => mem_scsC.2 (mem_scsC.1 hA).compl }

/-- A norm in a class is a norm in each larger class. -/
theorem IsNmIn.mono {l π : V} (h : IsNmIn Γ X π l) (hΓ : Γ ⊆ Λ) : IsNmIn Λ X π l := ⟨h.nm, hΓ _ h.dom, hΓ _ h.eqv, hΓ _ h.lt⟩

/-- **A Suslin set whose complement is not Suslin is complete**: every Suslin set is a continuous preimage of it. -/
theorem AD.exists_pre_of_isSuslin (h : AD V) (hY : Y ⊆ Rl V) (hn : ¬ IsSuslin (Rl V \ Y)) (hA : IsSuslin A) : ∃ f, IsCts f ∧ A = pre (Rl V) f Y := by
  refine (h.wadge hA.subset hY).resolve_right ?_
  rintro ⟨f, hf, h1⟩
  exact hn (by rw [h1, compl_pre hf.1, compl_compl_Rl hA.subset]; exact hA.pre hf)

/-- The complements of the Suslin sets have a universal set if some Suslin set has a complement that is not Suslin. -/
theorem AD.exists_isUniv_dlC (h : AD V) (hD : DCon (power (Rl V))) (hY : IsSuslin Y) (hn : ¬ IsSuslin (Rl V \ Y)) : ∃ U, IsUniv (dlC (susC V)) U := by
  refine (h.isPtCl_dlC_susC hD).exists_univ (X := Rl V \ Y) (mem_dlC_susC.2 ⟨fun _ hx => (mem_sdiff.1 hx).1, by rwa [compl_compl_Rl hY.subset]⟩) fun A hA => ?_
  obtain ⟨hA, h1⟩ := mem_dlC_susC.1 hA
  obtain ⟨f, hf, h2⟩ := h.exists_pre_of_isSuslin hY.subset hn h1
  exact ⟨f, hf, by rw [← compl_pre hf.1, ← h2, compl_compl_Rl hA]⟩

/-- The sets in a good class are complements of Suslin sets. -/
theorem IsGoodCl.subset_dlC (hΛ : IsGoodCl Λ) : Λ ⊆ dlC (susC V) := fun _ hA => mem_dlC_susC.2 ⟨(hΛ.scs hA).subset, (hΛ.scs hA).2⟩

/-- **Closure of the complements of the Suslin sets under short unions.** If some Suslin set has a complement that is not Suslin, then the class of the complements of the Suslin sets is closed under
unions whose length is less than the supremum of the lengths of the norms in a good class. -/
theorem AD.bigU_mem_dlC (h : AD V) (hD : DCon (power (Rl V))) (hY : IsSuslin Y) (hn : ¬ IsSuslin (Rl V \ Y)) (hΛ : IsGoodCl Λ) (hγ : γ ∈ supNm Λ)
    (hB : ∀ α, α ∈ γ → app B α ∈ dlC (susC V)) : bigU γ (app B) ∈ dlC (susC V) := by
  have hΓ := h.isPtCl_dlC_susC hD
  by_cases h0 : γ = ∅
  · subst h0
    exact InP.mem hΓ ((hΓ.const False).congr fun x _ => iff_of_false (fun h1 => let ⟨i, hi, _⟩ := (mem_bigU).1 h1; notMem_empty i hi) id) fun x h1 =>
      let ⟨i, hi, _⟩ := (mem_bigU).1 h1; (notMem_empty i hi).elim
  · obtain ⟨g, hg⟩ := ((hasNm_iff hΛ.1 h0).2 hγ).exists_isNmIn hΛ.1
    obtain ⟨U, hU⟩ := h.exists_isUniv_dlC hD hY hn
    exact h.bigU_mem hΓ hU (hg.mono hΛ.subset_dlC) hB

end Dual

/-! ### The Suslin sets of a core -/

section Core

variable {X φ E B Q : V}

/-- The norm of a core is a norm in the class of the Suslin sets. -/
theorem IsSuslinCore.isNmIn (h : IsSuslinCore X φ) (hΓ : IsPtCl (susC V)) : IsNmIn (susC V) X φ (supNm (gdM V)) :=
  .of_le_lt hΓ h.norm h.sub (mem_susC.2 (h.le_sus.isSuslin h.reg.1.1)) (mem_susC.2 (h.lt_sus.isSuslin h.reg.1.1))

theorem IsSuslinCore.isSuslin (h : IsSuslinCore X φ) : IsSuslin X := h.isSus.isSuslin h.reg.1.1

/-- **The Suslin sets are closed under unions of the length of the norm of a core.** -/
theorem IsSuslinCore.isSuslin_bigU (hX : IsSuslinCore X φ) (h : AD V) (hD : DCon (power (Rl V))) (hB : ∀ α, α ∈ supNm (gdM V) → IsSuslin (app B α)) :
    IsSuslin (bigU (supNm (gdM V)) (app B)) := by
  have hΓ := h.isPtCl_susC hD
  obtain ⟨U, hU⟩ := hΓ.exists_univ (mem_susC.2 hX.isSuslin) fun A hA => h.exists_pre_of_isSuslin hX.sub hX.not_sus (mem_susC.1 hA)
  exact mem_susC.1 (h.bigU_mem hΓ hU (hX.isNmIn hΓ) fun α hα => mem_susC.2 (hB α hα))

/-- **A set that is Suslin and co-Suslin is in the largest good class.** The set `E` is the union of the projections of the parts of a tree on `ω × γ`, `γ < δ`, which are in the largest good class.
If one of them is `E`, then `E` is in the class. Otherwise the least `γ` gives a norm of `E` with relations whose complements are Suslin and with values that are not bounded in `δ`. Then `X` is a
union, of the length of this norm, of complements of Suslin sets, and its complement is Suslin. -/
theorem IsSuslinCore.mem_gdM (hX : IsSuslinCore X φ) (h : AD V) (hD : DCon (power (Rl V))) (hE : SCS E) : E ∈ gdM V := by
  have hΛ := h.isGoodCl_gdM hD
  have hΓ := h.isPtCl_susC hD
  have hΓ' := h.isPtCl_dlC_susC hD
  have hω : omega ∈ supNm (gdM V) := omega_mem_supNm hΛ.1.toIsPtCl
  have hδ := hX.reg.1.1
  have hXs := hX.isSuslin
  have hns : ∀ {a b : V}, IsOrd a → IsOrd b → (¬ a ⊆ b ↔ b ∈ a) := fun ha hb => by rw [← hb.not_mem_iff ha, not_not]
  -- a tree for `E`
  obtain ⟨T, hT, hET⟩ : IsSus (supNm (gdM V)) E := by
    obtain ⟨f, hf, h1⟩ := h.exists_pre_of_isSuslin hX.sub hX.not_sus hE.1
    rw [h1]; exact hX.isSus.pre hf
  have hp : ∀ γ, γ ∈ supNm (gdM V) → proj T γ ∈ gdM V := fun γ hγ => h.mem_of_isSus hΛ.1 hγ (hT.isSus_proj_sub γ)
  -- the least ordinal that bounds a branch
  let N : V → V := fun x => lst fun γ => x ∈ proj T γ
  have h1 : ∀ x, x ∈ E → N x ∈ supNm (gdM V) ∧ x ∈ proj T (N x) ∧ ∀ γ, γ ∈ N x → x ∉ proj T γ := fun x hx => by
    obtain ⟨γ, hγ, h2⟩ := (hX.reg.mem_proj_iff hω T).1 (hET ▸ hx)
    obtain ⟨h3, h4, h5⟩ := lst_spec (P := fun γ => x ∈ proj T γ) (hδ.mem hγ) h2
    refine ⟨?_, h4, h5⟩
    exact h3.mem_of_subset_of_mem hδ (((hδ.mem hγ).not_mem_iff h3).1 fun h6 => h5 γ h6 h2) hγ
  have hO : ∀ x, x ∈ E → IsOrd (N x) := fun x hx => hδ.mem (h1 x hx).1
  have h2 : ∀ x γ, x ∈ E → γ ∈ supNm (gdM V) → (x ∈ proj T γ ↔ N x ⊆ γ) := fun x γ hx hγ =>
    ⟨fun h3 => ((hδ.mem hγ).not_mem_iff (hO x hx)).1 fun h4 => (h1 x hx).2.2 γ h4 h3, fun h3 => proj_mono T h3 x (h1 x hx).2.1⟩
  have h2' : ∀ x γ, γ ∈ supNm (gdM V) → x ∈ proj T γ → x ∈ E := fun x γ hγ hx => hET ▸ (hX.reg.mem_proj_iff hω T).2 ⟨γ, hγ, hx⟩
  by_cases hb : ∃ γ, γ ∈ supNm (gdM V) ∧ ∀ x, x ∈ E → N x ⊆ γ
  · obtain ⟨γ, hγ, h3⟩ := hb
    rw [show E = proj T γ from SetModel.ext fun x => ⟨fun hx => (h2 x γ hx hγ).2 (h3 x hx), h2' x γ hγ⟩]
    exact hp γ hγ
  push Not at hb
  exfalso
  -- the norm of `E`
  obtain ⟨g, α, hg, h3⟩ := exists_norm (X := E) (R := fun x y => N x ⊆ N y) (fun x y hx hy => (((hO x hx).mem_or_subset (hO y hy)).imp (fun h => (hO y hy).1 _ h) id))
    (fun _ _ _ _ _ _ h4 h5 => Subset.trans h4 h5) fun B hB ⟨x₀, hx₀⟩ => by
      obtain ⟨-, -, ⟨x, hx, rfl⟩, h4⟩ := (hO x₀ (hB _ hx₀)).exists_least (P := fun ξ => ∃ x, x ∈ B ∧ N x = ξ) ⟨x₀, hx₀, rfl⟩
      exact ⟨x, hx, fun y hy => ((hO y (hB _ hy)).not_mem_iff (hO x (hB _ hx))).1 fun h5 => h4 _ h5 ⟨y, hy, rfl⟩⟩
  have h4 : ∀ x y, x ∈ E → y ∈ E → (app g x ∈ app g y ↔ N x ∈ N y) := fun x y hx hy => by
    rw [hg.mem_iff hx hy, ← h3 y x hy hx, hns (hO y hy) (hO x hx)]
  have hE0 : InP (susC V) fun w => evn w ∉ E := (hΓ.mem (mem_susC.2 hE.2) (hΓ.inR_evn hΓ.inR_id)).congr fun w hw => by rw [mem_sdiff, and_iff_right (evn_mem hw)]
  have hpO : ∀ γ, γ ∈ supNm (gdM V) → InP (susC V) fun w => odd w ∈ proj T γ := fun γ hγ => hΓ.mem (mem_susC.2 (hΛ.scs (hp γ hγ)).1) (hΓ.inR_odd hΓ.inR_id)
  have hsE : ∀ {A}, A ∈ dlC (susC V) → InP (susC V) fun w => evn w ∉ A := fun {A} hA =>
    (hΓ.mem (mem_dlC.1 hA).2 (hΓ.inR_evn hΓ.inR_id)).congr fun w hw => by rw [mem_sdiff, and_iff_right (evn_mem hw)]
  -- unions of length `δ`
  have hU : ∀ {P : V → V → Prop}, (DP fun c : Fin 2 → V => P (c 0) (c 1)) → (∀ γ, γ ∈ supNm (gdM V) → InP (susC V) (P γ)) → InP (susC V) fun w => ∃ γ, γ ∈ supNm (gdM V) ∧ P γ w := by
    intro P hP hPγ
    have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hP hf hg
    have h5 : ∀ γ, γ ∈ supNm (gdM V) → app (lam (supNm (gdM V)) fun γ => sep (Rl V) (P γ)) γ = sep (Rl V) (P γ) := fun γ hγ => app_lam hγ
    refine ⟨_, mem_susC.2 (hX.isSuslin_bigU h hD (B := lam (supNm (gdM V)) fun γ => sep (Rl V) (P γ)) fun γ hγ => by rw [h5 γ hγ]; exact mem_susC.1 ((hPγ γ hγ).sep_mem hΓ (by prove_def))), fun v hv => ?_⟩
    rw [mem_bigU]
    refine exists_congr fun γ => and_congr_right fun hγ => ?_
    rw [h5 γ hγ, mem_sep (by prove_def), and_iff_right hv]
  have hnm : IsNmIn (dlC (susC V)) E g α := by
    refine .of_le_lt hΓ' hg hE.subset (mem_dlC.2 ⟨fun _ hw => ((mem_sep).1 hw).1, ?_⟩) (mem_dlC.2 ⟨fun _ hw => ((mem_sep).1 hw).1, ?_⟩)
    · refine InP.mem hΓ ((hΓ.or hE0 (hU (P := fun γ w => odd w ∈ proj T γ ∧ evn w ∉ proj T γ) (by prove_def) fun γ hγ =>
        hΓ.and (hpO γ hγ) (hsE (hΛ.subset_dlC _ (hp γ hγ))))).congr fun w hw => ?_) fun _ hx => (mem_sdiff.1 hx).1
      rw [mem_sdiff, pwW, mem_sep, and_iff_right hw, and_iff_right hw]
      by_cases h5 : evn w ∈ E
      · by_cases h6 : odd w ∈ E
        · simp only [h5, h6, true_and, not_true_eq_false, false_or]
          rw [← h3 _ _ h5 h6, hns (hO _ h5) (hO _ h6)]
          constructor
          · exact fun h7 => ⟨_, (h1 _ h6).1, (h1 _ h6).2.1, (h1 _ h5).2.2 _ h7⟩
          · rintro ⟨γ, hγ, h7, h8⟩
            rw [h2 _ _ h6 hγ] at h7
            rw [h2 _ _ h5 hγ, hns (hO _ h5) (hδ.mem hγ)] at h8
            exact (hO _ h6).mem_of_subset_of_mem (hO _ h5) h7 h8
        · simp only [h5, h6, true_and, not_false_eq_true, true_or, not_true_eq_false, false_or, false_iff]
          rintro ⟨γ, hγ, h7, -⟩; exact h6 (h2' _ γ hγ h7)
      · simp only [h5, false_and, not_false_eq_true, true_or]
    · refine InP.mem hΓ ((hΓ.or hE0 (hU (P := fun γ w => odd w ∈ proj T γ ∧ evn w ∉ bigU γ (proj T)) (by prove_def) fun γ hγ =>
        hΓ.and (hpO γ hγ) (hsE ?_))).congr fun w hw => ?_) fun _ hx => (mem_sdiff.1 hx).1
      · have h5 := h.bigU_mem_dlC (B := lam γ (proj T)) hD hXs hX.not_sus hΛ hγ fun β hβ => by rw [app_lam hβ]; exact hΛ.subset_dlC _ (hp β (hδ.trans hβ hγ))
        rwa [show bigU γ (app (lam γ (proj T))) = bigU γ (proj T) from SetModel.ext fun x => by
          rw [mem_bigU, mem_bigU]; exact exists_congr fun β => and_congr_right fun hβ => by rw [app_lam hβ]] at h5
      rw [mem_sdiff, pwL, mem_sep, and_iff_right hw, and_iff_right hw]
      by_cases h5 : evn w ∈ E
      · by_cases h6 : odd w ∈ E
        · simp only [h5, h6, true_and, not_true_eq_false, false_or]
          rw [h4 _ _ h5 h6, (hO _ h5).not_mem_iff (hO _ h6)]
          constructor
          · exact fun h7 => ⟨_, (h1 _ h6).1, (h1 _ h6).2.1, fun h8 => let ⟨β, hβ, h9⟩ := (mem_bigU).1 h8; (h1 _ h5).2.2 β (h7 β hβ) h9⟩
          · rintro ⟨γ, hγ, h7, h8⟩
            rw [h2 _ _ h6 hγ] at h7
            refine Subset.trans h7 (((hO _ h5).not_mem_iff (hδ.mem hγ)).1 fun h9 => h8 ((mem_bigU).2 ⟨_, h9, (h1 _ h5).2.1⟩))
        · simp only [h5, h6, true_and, not_false_eq_true, true_or, not_true_eq_false, false_or, false_iff]
          rintro ⟨γ, hγ, h7, -⟩; exact h6 (h2' _ γ hγ h7)
      · simp only [h5, false_and, not_false_eq_true, true_or]
  -- `X` is a union of the length `α`
  obtain ⟨U, hU'⟩ := h.exists_isUniv_dlC hD hXs hX.not_sus
  have h5 : ∀ ξ, ξ ∈ α → app (lam α fun ξ => sep X fun x => ∃ a, a ∈ E ∧ app g a = ξ ∧ app φ x ∈ N a) ξ = sep X fun x => ∃ a, a ∈ E ∧ app g a = ξ ∧ app φ x ∈ N a := fun ξ hξ => app_lam hξ
  have h6 := h.bigU_mem (B := lam α fun ξ => sep X fun x => ∃ a, a ∈ E ∧ app g a = ξ ∧ app φ x ∈ N a) hΓ' hU' hnm fun ξ hξ => by
    rw [h5 ξ hξ]
    obtain ⟨a, ha, rfl⟩ := hg.2.2 ξ hξ
    rw [show sep X (fun x => ∃ b, b ∈ E ∧ app g b = app g a ∧ app φ x ∈ N b) = sep X fun x => app φ x ∈ N a from SetModel.ext fun x => by
      rw [mem_sep, mem_sep]
      refine and_congr_right fun _ => ⟨fun ⟨b, hb, h6, h7⟩ => ?_, fun h6 => ⟨a, ha, rfl, h6⟩⟩
      exact (h3 b a hb ha).2 (h6 ▸ Subset.refl _) _ h7]
    exact hΛ.subset_dlC _ (hX.init _ (h1 a ha).1)
  rw [show bigU α (app (lam α fun ξ => sep X fun x => ∃ a, a ∈ E ∧ app g a = ξ ∧ app φ x ∈ N a)) = X from SetModel.ext fun x => ?_] at h6
  · exact hX.not_sus (mem_dlC_susC.1 h6).2
  rw [mem_bigU]
  constructor
  · rintro ⟨ξ, hξ, h7⟩; rw [h5 ξ hξ] at h7; exact ((mem_sep).1 h7).1
  · intro hx
    obtain ⟨a, ha, h7⟩ := hb _ (hX.norm.2.1.app_mem hx)
    refine ⟨app g a, hg.2.1.app_mem ha, ?_⟩
    rw [h5 _ (hg.2.1.app_mem ha)]
    exact (mem_sep).2 ⟨hx, a, ha, rfl, (hns (hO a ha) (hX.norm.isOrd_app hx)).1 h7⟩

/-- **The largest good class is the class of the Suslin and co-Suslin sets.** -/
theorem IsSuslinCore.gdM_eq (hX : IsSuslinCore X φ) (h : AD V) (hD : DCon (power (Rl V))) : gdM V = scsC V :=
  SetModel.ext fun _ => ⟨fun hE => mem_scsC.2 ((h.isGoodCl_gdM hD).scs hE), fun hE => hX.mem_gdM h hD (mem_scsC.1 hE)⟩

/-- **The structure of the class of the Suslin sets**, from a Suslin set that is not co-Suslin and has a norm of the length of the largest good class. -/
noncomputable def IsSuslinCore.suslinTop (hX : IsSuslinCore X φ) (h : AD V) (hD : DCon (power (Rl V))) : SuslinTop V where
  δ := supNm (gdM V)
  X := X
  φ := φ
  T := Classical.choose hX.isSus
  reg := hX.reg
  unc := omega_mem_supNm (h.isGoodCl_gdM hD).1.toIsPtCl
  lt_theta _ hθ := h.supNm_mem_theta (h.isGoodCl_gdM hD).1 hθ hX.sub fun h1 => hX.not_sus ((h.isGoodCl_gdM hD).scs h1).2
  sub := hX.sub
  norm := hX.norm
  tree := (Classical.choose_spec hX.isSus).1
  proj_eq := (Classical.choose_spec hX.isSus).2
  not_sus := hX.not_sus
  le_sus := hX.le_sus.isSuslin hX.reg.1.1
  lt_sus := hX.lt_sus.isSuslin hX.reg.1.1
  ptCl := h.isPtCl_susC hD
  all _ hA := h.isSuslin_all hD.real hA
  union _ hB := hX.isSuslin_bigU h hD hB
  union_lt _ hγ _ hB := (mem_dlC_susC.1 (h.bigU_mem_dlC hD hX.isSuslin hX.not_sus (h.isGoodCl_gdM hD) hγ fun α hα => mem_dlC_susC.2 (hB α hα))).2
  complete _ hA := h.exists_pre_of_isSuslin hX.sub hX.not_sus hA
  small _ hA := (h.isGoodCl_gdM hD).2 _ (hX.mem_gdM h hD hA)
  unif _ hE :=
    let hΛ := h.isGoodCl_gdM hD
    let ⟨F, hF, h1⟩ := hΛ.exists_unif h (hX.mem_gdM h hD hE)
    ⟨F, hΛ.scs hF, h1⟩

end Core

/-! ### Models that contain the complete set -/

section Models

variable {W : Type v} [L.Structure W] [IsZF W] {A : V}

/-- The norm of the complete set belongs to every submodel with the same reals that contains the complete set. -/
theorem SuslinTop.exists_isNm (S : SuslinTop V) (e : EndEmb W V) (hR : e (Rl W) = Rl V) {X : W} (hX : e X = S.X) : ∃ φ δ, IsNm X φ δ ∧ e φ = S.φ ∧ e δ = S.δ := by
  have hX' : X ⊆ Rl W := e.subset_iff.1 (by rw [hX, hR]; exact S.sub)
  obtain ⟨f, hf, h1⟩ := S.complete _ S.le_sus
  obtain ⟨f, -, rfl⟩ := e.exists_isCts hR hf
  -- the relation of the norm in the submodel
  have h2 : ∀ x y, x ∈ X → y ∈ X → (jn x y ∈ pre (Rl W) f X ↔ app S.φ (e x) ⊆ app S.φ (e y)) := fun x y hx hy => by
    have hx1 : e x ∈ S.X := hX ▸ e.mem_iff.2 hx
    have hy1 : e y ∈ S.X := hX ▸ e.mem_iff.2 hy
    rw [← e.mem_iff, e.map_pre, hR, hX, ← h1, e.map_jn_all, mem_sep, and_iff_right (jn_mem (S.sub _ hx1) (S.sub _ hy1)), evn_jn (S.sub _ hx1) (S.sub _ hy1),
      odd_jn (S.sub _ hx1) (S.sub _ hy1), and_iff_right hx1, or_iff_right (not_not.2 hy1)]
  have hO : ∀ x, x ∈ X → IsOrd (app S.φ (e x)) := fun x hx => S.norm.isOrd_app (hX ▸ e.mem_iff.2 hx)
  obtain ⟨φ, δ, hφ, h3⟩ := exists_norm (X := X) (R := fun x y => jn x y ∈ pre (Rl W) f X)
    (fun x y hx hy => by rw [h2 x y hx hy, h2 y x hy hx]; exact ((hO x hx).mem_or_subset (hO y hy)).imp (fun h => (hO y hy).1 _ h) id)
    (fun x y z hx hy hz => by rw [h2 x y hx hy, h2 y z hy hz, h2 x z hx hz]; exact Subset.trans) fun B hB ⟨x₀, hx₀⟩ => by
      obtain ⟨-, -, ⟨b, hb, rfl⟩, h4⟩ := (hO x₀ (hB _ hx₀)).exists_least (P := fun ξ => ∃ b, b ∈ e B ∧ app S.φ b = ξ) ⟨e x₀, e.mem_iff.2 hx₀, rfl⟩
      obtain ⟨x, hx, rfl⟩ := e.mem_map.1 hb
      exact ⟨x, hx, fun y hy => (h2 x y (hB _ hx) (hB _ hy)).2 (((hO y (hB _ hy)).not_mem_iff (hO x (hB _ hx))).1 fun h5 => h4 _ h5 ⟨_, e.mem_iff.2 hy, rfl⟩)⟩
  have h4 : IsNm S.X (e φ) (e δ) := by
    rw [← hX]
    refine ⟨e.isOrd_iff.2 hφ.1, e.isFunc_iff.2 hφ.2.1, fun β hβ => ?_⟩
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    obtain ⟨x, hx, rfl⟩ := hφ.2.2 β hβ'
    exact ⟨e x, e.mem_iff.2 hx, (e.map_app _ _).symm⟩
  obtain ⟨h5, h6⟩ := h4.unique S.norm fun u v hu hv => by
    rw [← hX] at hu hv
    obtain ⟨x, hx, rfl⟩ := e.mem_map.1 hu
    obtain ⟨y, hy, rfl⟩ := e.mem_map.1 hv
    rw [← e.map_app, ← e.map_app, e.subset_iff, ← h3 x y hx hy, h2 x y hx hy]
  exact ⟨φ, δ, hφ, h5, h6⟩

/-- **Every subset of `δ` belongs to every submodel with the same reals that contains the complete set**, under AD. -/
theorem SuslinTop.exists_eq_of_subset (S : SuslinTop V) (h : AD V) (e : EndEmb W V) (hR : e (Rl W) = Rl V) {X : W} (hX : e X = S.X) (hA : A ⊆ S.δ) : ∃ A', e A' = A := by
  obtain ⟨φ, δ, hφ, -, hδ⟩ := S.exists_isNm e hR hX
  obtain ⟨A', -, h1⟩ := e.exists_eq_of_subset_of_AD hR h (e.subset_iff.1 (by rw [hX, hR]; exact S.sub)) hφ (hδ ▸ hA)
  exact ⟨A', h1.symm⟩

/-- **The tree of the complete set belongs to every submodel with the same reals that contains the complete set**, under AD. -/
theorem SuslinTop.exists_eq_tree (S : SuslinTop V) (h : AD V) (e : EndEmb W V) (hR : e (Rl W) = Rl V) {X : W} (hX : e X = S.X) : ∃ T, e T = S.T := by
  obtain ⟨φ, δ, hφ, -, hδ⟩ := S.exists_isNm e hR hX
  have hω : omega ⊆ δ := e.subset_iff.1 (by rw [e.map_omega, hδ]; exact S.reg.1.1.1 _ S.unc)
  have h1 : prod (FinSeq omega) (FinSeq δ) ≼ᶜ δ :=
    (prod_leC ((FinSeq_leC_ord isOrd_omega (Subset.refl _)).trans (leC_of_subset hω)) (FinSeq_leC_ord hφ.1 hω)).trans (square_leC_ord hφ.1 hω)
  obtain ⟨T, -, h2⟩ := e.exists_eq_of_subset_of_AD' hR h (e.subset_iff.1 (by rw [hX, hR]; exact S.sub)) hφ h1 (S := S.T) fun z hz => by
    obtain ⟨k, hk, s, t, hs, ht, rfl⟩ := S.tree.1 z hz
    rw [e.map_prod, e.map_FinSeq, e.map_FinSeq, e.map_omega, hδ]
    exact opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨k, hk, hs⟩, mem_FinSeq.2 ⟨k, hk, ht⟩⟩
  exact ⟨T, h2.symm⟩

end Models

/-! ### The class of the Suslin and co-Suslin sets is good -/

/-- The Suslin and co-Suslin sets are closed under the operations of real formulas. -/
theorem SuslinTop.isRealClass (S : SuslinTop V) : IsRealClass (SCS (V := V)) := by
  have h1 := S.isSdPtCl.isRealClass
  simpa only [mem_scsC] using h1

/-- **The class of the Suslin and co-Suslin sets is good**: it is closed under the operations of real formulas and has uniformizations. -/
theorem SuslinTop.isGood (S : SuslinTop V) : IsGood (SCS (V := V)) where
  sub _ hE := hE.subset
  arith φ _ := S.isRealClass.real (S.isRealClass.opn _ isOpenR_empty) φ
  compl _ hE := hE.compl
  inter _ _ hE hF := hE.inter hF
  pre _ _ hE hf := hE.pre hf
  ex := S.isRealClass.ex
  unif := S.unif

end SetModel
