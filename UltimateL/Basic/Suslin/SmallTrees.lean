module

public import UltimateL.Basic.Suslin.SuslinTopDefs
public import UltimateL.Basic.Suslin.TreeTypes

/-!
# Trees below the largest Suslin cardinal

Let `S : SuslinTop V` be a largest class of Suslin sets, `δ = S.δ`, `𝒮` the class of the Suslin sets and `Λ` the class of the sets that are Suslin and co-Suslin. Let `T` be a tree on `ω × γ`,
`γ < δ`.

* `SuslinTop.ex_sus`, `SuslinTop.ex_scs`, `SuslinTop.all_scs`: `𝒮` is closed under unions indexed by sets that inject into `δ`, and `Λ` under unions and intersections indexed by sets that inject
  into an ordinal below `δ`.
* `RkLe T κ x t β`: the rank of the finite sequence `t` in the tree `T` over the real `x` is defined and at most `β`. This is defined by a function that decreases along the tree, and it satisfies
  the recursion for ranks (`rkLe_iff`). Off the projection it compares `β` with the rank function `trk` (`rkLe_iff_trk`).
* `SuslinTop.inP_proj`: the projection of `T` is in `Λ`. A real is outside of the projection if and only if the rank of the empty sequence is at most some `β < δ`, and the sets of the reals with
  this property are in `Λ` by induction on `β`.
* `SuslinTop.inP_trk`: the comparison of the ranks of two fixed sequences over two reals is in `Λ`.
* `SuslinTop.inP_tsc_le`, `SuslinTop.inP_tsc_lt`: the relations of the scale of `T` are in `Λ`.

The coding lemma is not used.

## References

* Y. N. Moschovakis, *Descriptive set theory*, Sections 2F, 4C.
* A. S. Kechris, *AD and projective ordinals*, Cabal Seminar.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Well-ordered unions -/

section Unions

/-- A union indexed by a set `I` that injects into `γ` is the union of a sequence of length `γ` with the same members and the empty set. -/
theorem exists_family {I γ : V} (hI : I ≼ᶜ γ) {P : V → V → Prop} (hP : DP fun c : Fin 2 → V => P (c 0) (c 1)) :
    ∃ B : V, (∀ α, α ∈ γ → (∀ v, v ∉ app B α) ∨ ∃ i, i ∈ I ∧ ∀ v, v ∈ app B α ↔ v ∈ Rl V ∧ P i v) ∧ ∀ v, v ∈ Rl V → (v ∈ bigU γ (app B) ↔ ∃ i, i ∈ I ∧ P i v) := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => hP.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  obtain ⟨g, hg, hinj⟩ := hI
  have h1 : ∀ α, α ∈ γ → ∀ v, v ∈ app (lam γ fun α => sep (Rl V) fun v => ∃ i, i ∈ I ∧ app g i = α ∧ P i v) α ↔ v ∈ Rl V ∧ ∃ i, i ∈ I ∧ app g i = α ∧ P i v := fun α hα v => by
    rw [app_lam hα, mem_sep]
  refine ⟨lam γ fun α => sep (Rl V) fun v => ∃ i, i ∈ I ∧ app g i = α ∧ P i v, fun α hα => ?_, fun v hv => ?_⟩
  · by_cases h2 : ∃ i, i ∈ I ∧ app g i = α
    · obtain ⟨i, hi, rfl⟩ := h2
      exact .inr ⟨i, hi, fun v => (h1 _ hα v).trans (and_congr_right fun _ => ⟨fun ⟨j, hj, h3, h4⟩ => hinj _ _ hj hi h3 ▸ h4, fun h4 => ⟨i, hi, rfl, h4⟩⟩)⟩
    · exact .inl fun v hv => by obtain ⟨-, i, hi, h3, -⟩ := (h1 _ hα v).1 hv; exact h2 ⟨i, hi, h3⟩
  · rw [mem_bigU]
    constructor
    · rintro ⟨α, hα, h2⟩; obtain ⟨-, i, hi, -, h3⟩ := (h1 _ hα v).1 h2; exact ⟨i, hi, h3⟩
    · rintro ⟨i, hi, h2⟩; exact ⟨_, hg.app_mem hi, (h1 _ (hg.app_mem hi) v).2 ⟨hv, i, hi, rfl, h2⟩⟩

namespace SuslinTop

variable (S : SuslinTop V) {I : V} {P : V → V → Prop}

/-- **Unions of length `δ` of Suslin sets are Suslin.** -/
theorem ex_sus (hI : I ≼ᶜ S.δ) (h : ∀ i, i ∈ I → InP (susC V) (P i)) (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    InP (susC V) fun v => ∃ i, i ∈ I ∧ P i v := by
  obtain ⟨B, h1, h2⟩ := exists_family hI hP
  refine ⟨_, mem_susC.2 (S.union B fun α hα => mem_susC.1 ?_), h2⟩
  rcases h1 α hα with h3 | ⟨i, hi, h3⟩
  · exact ((S.ptCl.const False).congr (Q := fun v => v ∈ app B α) fun v _ => iff_false_intro (h3 v)).mem S.ptCl fun v hv => (h3 v hv).elim
  · exact ((h i hi).congr (Q := fun v => v ∈ app B α) fun v hv => (h3 v).trans (and_iff_right hv)).mem S.ptCl fun v hv => ((h3 v).1 hv).1

theorem isOrd_δ : IsOrd S.δ := S.reg.1.1

theorem sizeLt_leC (hI : SizeLt I S.δ) : I ≼ᶜ S.δ := let ⟨_, hα, h⟩ := hI; h.trans (leC_of_subset (S.isOrd_δ.1 _ hα))

/-- **Unions of length less than `δ` of sets in `Λ` are in `Λ`.** -/
theorem ex_scs (hI : SizeLt I S.δ) (h : ∀ i, i ∈ I → InP (scsC V) (P i)) (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    InP (scsC V) fun v => ∃ i, i ∈ I ∧ P i v := by
  refine inP_scsC_iff.2 ⟨S.ex_sus (S.sizeLt_leC hI) (fun i hi => (h i hi).sus) hP, ?_⟩
  obtain ⟨γ, hγ, hI⟩ := hI
  obtain ⟨B, h1, h2⟩ := exists_family hI hP
  refine ⟨_, mem_susC.2 (S.union_lt γ hγ B fun α hα => ?_), fun v hv => by rw [mem_sdiff, and_iff_right hv, h2 v hv]⟩
  rcases h1 α hα with h3 | ⟨i, hi, h3⟩
  · refine ⟨fun v hv => (h3 v hv).elim, mem_susC.1 (((S.ptCl.const True).congr (Q := fun v => v ∈ Rl V \ app B α) fun v hv => ?_).mem S.ptCl fun v hv => (mem_sdiff.1 hv).1)⟩
    exact iff_true_intro (mem_sdiff.2 ⟨hv, h3 v⟩)
  · refine ⟨fun v hv => ((h3 v).1 hv).1, mem_susC.1 (((h i hi).sus_not.congr (Q := fun v => v ∈ Rl V \ app B α) fun v hv => ?_).mem S.ptCl fun v hv => (mem_sdiff.1 hv).1)⟩
    rw [mem_sdiff, and_iff_right hv, h3 v, and_iff_right hv]

/-- **Intersections of length less than `δ` of sets in `Λ` are in `Λ`.** -/
theorem all_scs (hI : SizeLt I S.δ) (h : ∀ i, i ∈ I → InP (scsC V) (P i)) (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    InP (scsC V) fun v => ∀ i, i ∈ I → P i v := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => hP.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  exact (S.isSdPtCl.not (S.ex_scs (P := fun i v => ¬ P i v) hI fun i hi => S.isSdPtCl.not (h i hi))).congr fun v _ => by push Not; rfl

theorem sizeLt_ord {γ : V} (hγ : γ ∈ S.δ) : SizeLt γ S.δ := ⟨γ, hγ, .refl γ⟩

theorem sizeLt_omega : SizeLt (omega : V) S.δ := S.sizeLt_ord S.unc

theorem sizeLt_of_leC_omega (h : I ≼ᶜ omega) : SizeLt I S.δ := ⟨omega, S.unc, h⟩

/-- An ordinal below `δ` has fewer than `δ` finite sequences. -/
theorem sizeLt_FinSeq {γ : V} (hγ : γ ∈ S.δ) : SizeLt (FinSeq γ) S.δ := by
  have hγo := S.isOrd_δ.mem hγ
  rcases hγo.mem_or_subset isOrd_omega with h | h
  · exact ⟨omega, S.unc, (leC_of_subset (FinSeq_mono (isOrd_omega.1 _ h))).trans (FinSeq_leC_ord isOrd_omega (Subset.refl _))⟩
  · exact ⟨γ, hγ, FinSeq_leC_ord hγo h⟩

theorem sizeLt_funcs {γ m : V} (hγ : γ ∈ S.δ) (hm : m ∈ (omega : V)) : SizeLt (funcs m γ) S.δ :=
  .mono (leC_of_subset fun _ hs => mem_FinSeq.2 ⟨m, hm, mem_funcs.1 hs⟩) (S.sizeLt_FinSeq hγ)

end SuslinTop

/-- A property of a fixed initial segment of a real is clopen. -/
theorem IsPtCl.inP_rst {Γ : V} (hΓ : IsPtCl Γ) {k : V} (hk : k ∈ (omega : V)) {Q : V → Prop} (hQ : DP fun c : Fin 1 → V => Q (c 0) := by prove_def) :
    InP Γ fun x => Q (rst x k) := hΓ.of_nbd (F := fun x => rst x k) (fun _ hv => CtT.id.nbd_rst hv hk) hQ

end Unions

/-! ### Bounds for ranks in a tree -/

section RkLe

/-- The rank of `t` in the tree `T` over `x` is at most `β`: some function with ordinal values decreases along the tree over `x` above `t`, and its value at `t` is at most `β`. -/
def RkLe (T κ x t β : V) : Prop := ∃ f, IsFn f (FinSeq κ) ∧ (∀ s, s ∈ FinSeq κ → IsOrd (app f s)) ∧
  (∀ r s, (s = t ∨ opair s t ∈ trR T κ x) → opair r s ∈ trR T κ x → app f r ∈ app f s) ∧ app f t ⊆ β

@[defn] protected theorem DP.rkLe {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hl : DT l) :
    DP fun c => RkLe (f c) (g c) (h c) (k c) (l c) := by unfold SetModel.RkLe; prove_def

variable {T κ x r s t β β' : V}

theorem trR_trans (h : opair r s ∈ trR T κ x) (h' : opair s t ∈ trR T κ x) : opair r t ∈ trR T κ x := by
  obtain ⟨⟨hr, hs⟩, h1, h3, h4⟩ := opair_mem_trR.1 h
  obtain ⟨⟨-, ht⟩, h5, h6, -⟩ := opair_mem_trR.1 h'
  refine opair_mem_trR.2 ⟨⟨hr, ht⟩, (isOrd_of_mem_omega (mem_FinSeq_dom hr).1).1 _ h1 _ h5, ?_, h4⟩
  exact h6.trans ((congrArg (fun z => rst z (dom t)) h3).trans (rst_rst ((isOrd_of_mem_omega (mem_FinSeq_dom hs).1).1 _ h5)))

theorem ne_of_mem_trR (h : opair s t ∈ trR T κ x) : s ≠ t := by rintro rfl; exact mem_irrefl _ (opair_mem_trR.1 h).2.1

theorem RkLe.mono (h : RkLe T κ x t β) (hβ : β ⊆ β') : RkLe T κ x t β' := let ⟨f, h1, h2, h3, h4⟩ := h; ⟨f, h1, h2, h3, Subset.trans h4 hβ⟩

/-- **The recursion for ranks**: the rank of `t` is at most `β` if and only if every extension of `t` in the tree has a rank less than `β`. -/
theorem rkLe_iff (ht : t ∈ FinSeq κ) (hβ : IsOrd β) : RkLe T κ x t β ↔ ∀ r, opair r t ∈ trR T κ x → ∃ β', β' ∈ β ∧ RkLe T κ x r β' := by
  classical
  have key : ∀ {t β}, RkLe T κ x t β → ∀ r, opair r t ∈ trR T κ x → ∃ β', β' ∈ β ∧ RkLe T κ x r β' := by
    rintro t β ⟨f, hf, h1, h2, h3⟩ r hr
    exact ⟨_, h3 _ (h2 r t (.inl rfl) hr), f, hf, h1, fun r' s hs hr' => h2 r' s (.inr (by rcases hs with rfl | hs; exacts [hr, trR_trans hs hr])) hr', Subset.refl _⟩
  refine ⟨key, fun h => ?_⟩
  -- the least bounds for the extensions
  have hl : ∀ {s β'}, β' ∈ β → RkLe T κ x s β' → RkLe T κ x s (lst fun b => RkLe T κ x s b) ∧ lst (fun b => RkLe T κ x s b) ⊆ β' := fun {s β'} hβ' hs => by
    obtain ⟨h1, h2, h3⟩ := lst_spec (P := fun b => RkLe T κ x s b) (hβ.mem hβ') hs
    exact ⟨h2, (h1.mem_or_subset (hβ.mem hβ')).elim (fun h4 => (hβ.mem hβ').1 _ h4) fun h4 => ((hβ.mem hβ').mem_or_subset h1).elim (fun h5 => (h3 _ h5 hs).elim) id⟩
  have ho : ∀ s, IsOrd (lst fun b => RkLe T κ x s b) := fun s => isOrd_lst _
  have hf : ∀ s, s ∈ FinSeq κ → app (lam (FinSeq κ) fun s => if s = t then β else lst fun b => RkLe T κ x s b) s = if s = t then β else lst fun b => RkLe T κ x s b := fun s hs =>
    app_lam hs
  refine ⟨lam (FinSeq κ) fun s => if s = t then β else lst fun b => RkLe T κ x s b, isFn_lam _, fun s hs => ?_, fun r s hs hr => ?_, by rw [hf t ht, ite_eq_left rfl]; exact Subset.refl _⟩
  · rw [hf s hs]; split_ifs; exacts [hβ, ho s]
  · obtain ⟨⟨hrF, hsF⟩, -⟩ := opair_mem_trR.1 hr
    rw [hf r hrF, hf s hsF]
    rcases hs with rfl | hs
    · rw [ite_eq_left rfl, ite_eq_right (ne_of_mem_trR hr)]
      obtain ⟨β', hβ', h1⟩ := h r hr
      exact (ho r).mem_of_subset_of_mem hβ (hl hβ' h1).2 hβ'
    · rw [ite_eq_right (ne_of_mem_trR hs), ite_eq_right (ne_of_mem_trR (trR_trans hr hs))]
      obtain ⟨β', hβ', h1⟩ := h s hs
      obtain ⟨β'', hβ'', h2⟩ := key (hl hβ' h1).1 r hr
      have h3 : β'' ∈ β := hβ.1 _ hβ' _ ((hl hβ' h1).2 _ hβ'')
      exact (ho r).mem_of_subset_of_mem (ho s) (hl h3 h2).2 hβ''

/-- Off the projection of the tree, `RkLe` compares with the rank function. -/
theorem rkLe_iff_trk (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hx : x ∈ Rl V) (h : x ∉ proj T κ) (ht : t ∈ FinSeq κ) : RkLe T κ x t β ↔ app (trk T κ x) t ⊆ β := by
  have hW := isWfT_trR hκ hT hx h
  constructor
  · rintro ⟨f, hf, h1, h2, h3⟩
    refine Subset.trans ?_ h3
    refine hW.induction (P := fun s => (s = t ∨ opair s t ∈ trR T κ x) → app (trk T κ x) s ⊆ app f s) (fun s hs ih hst z hz => ?_) ht (by prove_def) (.inl rfl)
    obtain ⟨r, hr, hrs, rfl⟩ := (mem_trk hκ hT hx h hs).1 hz
    refine (isOrd_trk hκ hT hx h hr).mem_of_subset_of_mem (h1 s hs) (ih r hr hrs (.inr ?_)) (h2 r s hst hrs)
    rcases hst with rfl | hst
    exacts [hrs, trR_trans hrs hst]
  · refine fun h1 => ⟨trk T κ x, isFn_lam _, fun s hs => isOrd_trk hκ hT hx h hs, fun r s _ hrs => ?_, h1⟩
    obtain ⟨⟨hr, hs⟩, -⟩ := opair_mem_trR.1 hrs
    exact hW.wrk_mem hs hr hrs

/-- Over a real in the projection the empty sequence has no rank. -/
theorem not_rkLe_empty (h : x ∈ proj T κ) : ¬ RkLe T κ x ∅ β := by
  obtain ⟨-, b, hb, h1⟩ := mem_proj.1 h
  rintro ⟨f, -, -, h2, -⟩
  have hF : ∀ {m}, m ∈ (omega : V) → rst b m ∈ FinSeq κ ∧ dom (rst b m) = m := fun hm => ⟨mem_FinSeq.2 ⟨_, hm, hb.rst (mem_omega_subset hm)⟩, (hb.rst (mem_omega_subset hm)).dom_eq⟩
  have h3 : ∀ m, m ∈ (omega : V) → opair (rst b (succ m)) (rst b m) ∈ trR T κ x := fun m hm => by
    have hm' := succ_mem_omega hm
    refine opair_mem_trR.2 ⟨⟨(hF hm').1, (hF hm).1⟩, ?_⟩
    rw [(hF hm').2, (hF hm).2, rst_rst fun z hz => mem_succ.2 (.inl hz)]
    exact ⟨mem_succ.2 (.inr rfl), rfl, h1 _ hm'⟩
  have h4 : ∀ m, m ∈ (omega : V) → rst b m = ∅ ∨ opair (rst b m) ∅ ∈ trR T κ x := fun m hm => by
    by_cases h5 : m = ∅
    · left; rw [h5]; exact rst_empty b
    · right
      refine opair_mem_trR.2 ⟨⟨(hF hm).1, empty_mem_FinSeq κ⟩, ?_⟩
      rw [(hF hm).2, dom_empty, rst_empty]
      exact ⟨((isOrd_of_mem_omega hm).trichotomy (isOrd_of_mem_omega empty_mem_omega)).elim (fun h => (notMem_empty _ h).elim) fun h => h.resolve_left h5, rfl, h1 m hm⟩
  have hm : ∀ z, z ∈ repl omega (fun m => app f (rst b m)) ↔ ∃ m, m ∈ (omega : V) ∧ z = app f (rst b m) := fun z => mem_repl
  obtain ⟨z, hz, h5⟩ := exists_disjoint (nonempty_iff.2 ⟨_, (hm _).2 ⟨∅, empty_mem_omega, rfl⟩⟩)
  obtain ⟨m, hmω, rfl⟩ := (hm z).1 hz
  exact h5 _ (h2 _ _ (h4 m hmω) (h3 m hmω)) ((hm _).2 ⟨_, succ_mem_omega hmω, rfl⟩)

end RkLe

/-! ### Relations of small trees -/

/-- The tree of the branches of `T` with the initial segment `t`. -/
noncomputable def sbT (T γ t : V) : V := iniTree γ fun k s r => opair s r ∈ T ∧ ∀ i, i ∈ succ k → i ∈ dom t → app r i = app t i

@[defn] protected theorem DT.sbT {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => sbT (f c) (g c) (h c) := by
  unfold SetModel.sbT; prove_def

theorem isTreeOn_sbT (T γ t : V) : IsTreeOn (sbT T γ t) γ := isTreeOn_iniTree (by prove_def)

theorem mem_proj_sbT {T γ t m x : V} (hT : IsTreeOn T γ) (hm : m ∈ (omega : V)) (ht : t ∈ funcs m γ) : x ∈ proj (sbT T γ t) γ ↔ x ∈ Rl V ∧ ∃ b, IsBranch T γ x b ∧ rst b m = t := by
  have ht := mem_funcs.1 ht
  rw [sbT, mem_proj_iniTree_iff (by prove_def), mem_Rl]
  refine and_congr_right fun hx => exists_congr fun b => ?_
  constructor
  · rintro ⟨hb, h1⟩
    refine ⟨⟨hb, fun k hk => ?_⟩, (hb.rst (mem_omega_subset hm)).ext ht fun i hi => ?_⟩
    · have hs : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
      have h2 := hT.2 _ _ k (h1 k hk).1 hk
      rwa [rst_rst hs, rst_rst hs] at h2
    · have hi' := mem_omega_subset hm i hi
      have h2 := (h1 i hi').2 i (mem_succ.2 (.inr rfl)) (ht.dom_eq.symm ▸ hi)
      rwa [hb.app_rst (mem_omega_subset (succ_mem_omega hi')) (mem_succ.2 (.inr rfl)), ← hb.app_rst (mem_omega_subset hm) hi] at h2
  · rintro ⟨hb, h1⟩
    refine ⟨hb.1, fun k hk => ⟨hb.2 _ (succ_mem_omega hk), fun i hi hit => ?_⟩⟩
    rw [ht.dom_eq] at hit
    rw [hb.1.app_rst (mem_omega_subset (succ_mem_omega hk)) hi, ← h1, hb.1.app_rst (mem_omega_subset hm) hit]

/-- The initial segment of the leftmost branch is the least one of the initial segments of branches. -/
theorem rst_lmb_eq_iff {T γ t m x : V} (hT : IsTreeOn T γ) (hγ : IsOrd γ) (hm : m ∈ (omega : V)) (ht : t ∈ funcs m γ) :
    x ∈ proj T γ ∧ rst (lmb T γ x) m = t ↔ x ∈ proj (sbT T γ t) γ ∧ ∀ t', t' ∈ funcs m γ → opair t' t ∈ kbR (memR γ) γ → x ∉ proj (sbT T γ t') γ := by
  rw [mem_proj_sbT hT hm ht]
  have hW := isWellOn_kbR_funcs hγ hm
  -- a branch does not have a smaller initial segment
  have key : ∀ b, x ∈ proj T γ → IsBranch T γ x b → opair (rst b m) (rst (lmb T γ x) m) ∉ kbR (memR γ) γ := fun b hx hb h => by
    have hl := isLeftmost_lmb hγ hx
    obtain ⟨k, hk, h1, h2⟩ := (rst_kbR_iff hm hb.1 hl.1.1).1 h
    exact mem_irrefl _ (hl.2 b hb k (mem_omega_subset hm k hk) h1.symm _ h2)
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨⟨((mem_sep).1 hx).1, _, (isLeftmost_lmb hγ hx).1, rfl⟩, fun t' ht' h1 h2 => ?_⟩
    obtain ⟨-, b, hb, rfl⟩ := (mem_proj_sbT hT hm ht').1 h2
    exact key b hx hb h1
  · rintro ⟨⟨hx, b, hb, rfl⟩, h1⟩
    have hx' : x ∈ proj T γ := mem_proj.2 ⟨mem_Rl.1 hx, b, hb⟩
    have hl := rst_lmb_mem (T := T) hγ hm hx'
    refine ⟨hx', ?_⟩
    rcases hW.2.1 _ hl _ ht with h2 | h2 | h2
    · exact (h1 _ hl h2 ((mem_proj_sbT hT hm hl).2 ⟨hx, _, (isLeftmost_lmb hγ hx').1, rfl⟩)).elim
    · exact h2
    · exact (key b hx' hb h2).elim


section SmallTrees

namespace SuslinTop

variable (S : SuslinTop V) {T γ t t' m β : V} (hγ : γ ∈ S.δ) (hT : IsTreeOn T γ)

include hγ

/-- For a fixed sequence and a fixed ordinal, the set of the reals over which the rank of the sequence is at most the ordinal is in `Λ`. -/
theorem inP_rkLe (T : V) (hβ : β ∈ S.δ) : ∀ t, t ∈ FinSeq γ → InP (scsC V) fun x => RkLe T γ x t β := by
  have hΛ := S.isSdPtCl
  refine IsOrd.induction (P := fun β => β ∈ S.δ → ∀ t, t ∈ FinSeq γ → InP (scsC V) fun x => RkLe T γ x t β) (fun β hβo ih hβ t ht => ?_) (S.isOrd_δ.mem hβ)
    (by unfold InP; prove_def) hβ
  refine (S.all_scs (P := fun r x => ¬ opair r t ∈ trR T γ x ∨ ∃ β', β' ∈ β ∧ RkLe T γ x r β') (S.sizeLt_FinSeq hγ) fun r hr => hΛ.or (hΛ.not ?_)
    (S.ex_scs (P := fun β' x => RkLe T γ x r β') (S.sizeLt_ord hβ) fun β' hβ' => ih β' hβ' (S.isOrd_δ.1 _ hβ _ hβ') r hr)).congr fun x _ => ?_
  · have h1 := hΛ.inP_rst (mem_FinSeq_dom hr).1 (Q := fun s => (r ∈ FinSeq γ ∧ t ∈ FinSeq γ) ∧ dom t ∈ dom r ∧ t = rst r (dom t) ∧ opair s r ∈ T)
    exact h1.congr fun x _ => opair_mem_trR
  · rw [rkLe_iff ht hβo]
    constructor
    · intro h r hr
      by_cases h1 : opair r t ∈ trR T γ x
      exacts [.inr (h r h1), .inl h1]
    · intro h r hr
      exact (h r (opair_mem_trR.1 hr).1.1).resolve_left fun h1 => h1 hr

include hT

/-- The ranks in a tree on `ω × γ` are below `δ`. -/
theorem trk_mem {x : V} (hx : x ∈ Rl V) (h : x ∉ proj T γ) (ht : t ∈ FinSeq γ) : app (trk T γ x) t ∈ S.δ := by
  have hγo := S.isOrd_δ.mem hγ
  refine ((isOrd_trk hγo hT hx h ht).mem_or_subset S.isOrd_δ).resolve_right fun h1 => ?_
  obtain ⟨α, hα, h2⟩ := S.sizeLt_FinSeq hγ
  refine S.reg.isCard.2 α hα ((leC_of_subset (y := repl (FinSeq γ) (app (trk T γ x))) fun z hz => ?_).trans
    ((repl_leC_of_leC_ord (S.isOrd_δ.mem hα) h2).trans h2))
  obtain ⟨r, hr, -, rfl⟩ := (mem_trk hγo hT hx h ht).1 (h1 _ hz)
  exact mem_repl_of_mem hr

/-- **The projection of a tree on `ω × γ`, `γ < δ`, is in `Λ`.** -/
theorem inP_proj : InP (scsC V) fun x => x ∈ proj T γ := by
  have hγo := S.isOrd_δ.mem hγ
  refine inP_scsC_iff.2 ⟨.of_mem (mem_susC.2 ⟨T, γ, hγo, hT, rfl⟩), (S.ex_sus (P := fun β x => RkLe T γ x ∅ β) (.refl _) fun β hβ =>
    (S.inP_rkLe hγ T hβ ∅ (empty_mem_FinSeq γ)).sus).congr fun x hx => ⟨fun h => ?_, fun ⟨β, _, h⟩ h1 => not_rkLe_empty h1 h⟩⟩
  exact ⟨_, S.trk_mem hγ hT hx h (empty_mem_FinSeq γ), (rkLe_iff_trk hγo hT hx h (empty_mem_FinSeq γ)).2 (Subset.refl _)⟩

/-- **The comparison of the ranks of two sequences over two reals is in `Λ`.** -/
theorem inP_trk (ht : t ∈ FinSeq γ) (ht' : t' ∈ FinSeq γ) :
    InP (scsC V) fun w => (evn w ∉ proj T γ ∧ odd w ∉ proj T γ) ∧ app (trk T γ (evn w)) t ⊆ app (trk T γ (odd w)) t' := by
  have hγo := S.isOrd_δ.mem hγ
  have hΛ := S.isSdPtCl
  have hΓ := S.ptCl
  have hE : ∀ {P : V → Prop}, InP (scsC V) P → InP (scsC V) fun w => P (evn w) := fun h => hΛ.comp h (hΛ.inR_evn hΛ.inR_id)
  have hO : ∀ {P : V → Prop}, InP (scsC V) P → InP (scsC V) fun w => P (odd w) := fun h => hΛ.comp h (hΛ.inR_odd hΛ.inR_id)
  have hp := S.inP_proj hγ hT
  have h1 : ∀ β, β ∈ S.δ → InP (scsC V) fun w => RkLe T γ (evn w) t β ∧ ¬ ∃ β', β' ∈ β ∧ RkLe T γ (odd w) t' β' := fun β hβ =>
    hΛ.and (hE (S.inP_rkLe hγ T hβ t ht)) (hΛ.not (S.ex_scs (P := fun β' w => RkLe T γ (odd w) t' β') (S.sizeLt_ord hβ) fun β' hβ' =>
      hO (S.inP_rkLe hγ T (S.isOrd_δ.1 _ hβ _ hβ') t' ht')))
  have h2 : ∀ β, β ∈ S.δ → InP (scsC V) fun w => RkLe T γ (odd w) t' β ∧ ¬ RkLe T γ (evn w) t β := fun β hβ =>
    hΛ.and (hO (S.inP_rkLe hγ T hβ t' ht')) (hΛ.not (hE (S.inP_rkLe hγ T hβ t ht)))
  refine inP_scsC_iff.2 ⟨(hΓ.and (hΓ.and (hE hp).sus_not (hO hp).sus_not) (S.ex_sus (P := fun β w => RkLe T γ (evn w) t β ∧ ¬ ∃ β', β' ∈ β ∧ RkLe T γ (odd w) t' β') (.refl _)
      fun β hβ => (h1 β hβ).sus)).congr fun w hw => and_congr_right fun ⟨h3, h4⟩ => ?_,
    (hΓ.or (hΓ.or (hE hp).sus (hO hp).sus) (S.ex_sus (P := fun β w => RkLe T γ (odd w) t' β ∧ ¬ RkLe T γ (evn w) t β) (.refl _) fun β hβ => (h2 β hβ).sus)).congr
      fun w hw => ?_⟩
  · have e1 := fun β : V => rkLe_iff_trk (β := β) hγo hT (evn_mem hw) h3 ht
    have e2 := fun β : V => rkLe_iff_trk (β := β) hγo hT (odd_mem hw) h4 ht'
    have o1 := isOrd_trk hγo hT (evn_mem hw) h3 ht
    have o2 := isOrd_trk hγo hT (odd_mem hw) h4 ht'
    constructor
    · intro h5
      refine ⟨_, S.trk_mem hγ hT (evn_mem hw) h3 ht, (e1 _).2 (Subset.refl _), ?_⟩
      rintro ⟨β', hβ', h6⟩
      exact mem_irrefl _ (h5 _ (o2.mem_of_subset_of_mem o1 ((e2 _).1 h6) hβ'))
    · rintro ⟨β, hβ, h5, h6⟩
      have hβo := S.isOrd_δ.mem hβ
      refine Subset.trans ((e1 _).1 h5) ((o2.not_mem_iff hβo).1 fun h7 => h6 ⟨_, h7, (e2 _).2 (Subset.refl _)⟩)
  · by_cases h3 : evn w ∈ proj T γ
    · exact iff_of_true (fun h => h.1.1 h3) (.inl (.inl h3))
    by_cases h4 : odd w ∈ proj T γ
    · exact iff_of_true (fun h => h.1.2 h4) (.inl (.inr h4))
    have e1 := fun β : V => rkLe_iff_trk (β := β) hγo hT (evn_mem hw) h3 ht
    have e2 := fun β : V => rkLe_iff_trk (β := β) hγo hT (odd_mem hw) h4 ht'
    rw [and_iff_right ⟨h3, h4⟩, or_iff_right fun h => h.elim h3 h4]
    constructor
    · exact fun h5 => ⟨_, S.trk_mem hγ hT (odd_mem hw) h4 ht', (e2 _).2 (Subset.refl _), fun h6 => h5 ((e1 _).1 h6)⟩
    · rintro ⟨β, -, h5, h6⟩ h7; exact h6 ((e1 _).2 (Subset.trans h7 ((e2 _).1 h5)))

/-- The set of the reals whose leftmost branch has a fixed initial segment is in `Λ`. -/
theorem inP_lmb (hm : m ∈ (omega : V)) (ht : t ∈ funcs m γ) : InP (scsC V) fun x => x ∈ proj T γ ∧ rst (lmb T γ x) m = t := by
  have hΛ := S.isSdPtCl
  refine (hΛ.and (S.inP_proj hγ (isTreeOn_sbT T γ t)) (S.all_scs (P := fun t' x => opair t' t ∈ kbR (memR γ) γ → x ∉ proj (sbT T γ t') γ) (S.sizeLt_funcs hγ hm)
    fun t' _ => hΛ.imp (hΛ.const _) (hΛ.not (S.inP_proj hγ (isTreeOn_sbT T γ t'))))).congr fun x _ => rst_lmb_eq_iff hT (S.isOrd_δ.mem hγ) hm ht

/-- The strict relation of the scale of a tree on `ω × γ`, `γ < δ`, is in `Λ`. -/
theorem inP_tsc_mem (hm : m ∈ (omega : V)) : InP (scsC V) fun w => (evn w ∈ proj T γ ∧ odd w ∈ proj T γ) ∧ app (app (tsc T γ) m) (evn w) ∈ app (app (tsc T γ) m) (odd w) := by
  have hΛ := S.isSdPtCl
  have hγo := S.isOrd_δ.mem hγ
  have hm' := succ_mem_omega hm
  have hE : ∀ {P : V → Prop}, InP (scsC V) P → InP (scsC V) fun w => P (evn w) := fun h => hΛ.comp h (hΛ.inR_evn hΛ.inR_id)
  have hO : ∀ {P : V → Prop}, InP (scsC V) P → InP (scsC V) fun w => P (odd w) := fun h => hΛ.comp h (hΛ.inR_odd hΛ.inR_id)
  have hs := S.sizeLt_funcs hγ hm'
  refine (S.ex_scs (P := fun t w => ∃ t', t' ∈ funcs (succ m) γ ∧ (opair t t' ∈ kbR (memR γ) γ ∧ (evn w ∈ proj T γ ∧ rst (lmb T γ (evn w)) (succ m) = t) ∧
      odd w ∈ proj T γ ∧ rst (lmb T γ (odd w)) (succ m) = t')) hs fun t ht =>
    S.ex_scs (P := fun t' w => opair t t' ∈ kbR (memR γ) γ ∧ (evn w ∈ proj T γ ∧ rst (lmb T γ (evn w)) (succ m) = t) ∧ odd w ∈ proj T γ ∧ rst (lmb T γ (odd w)) (succ m) = t') hs
      fun t' ht' => hΛ.and (hΛ.const _) (hΛ.and (hE (S.inP_lmb hγ hT hm' ht)) (hO (S.inP_lmb hγ hT hm' ht')))).congr fun w _ => ?_
  have h1 : ∀ hx : evn w ∈ proj T γ, ∀ hy : odd w ∈ proj T γ, (app (app (tsc T γ) m) (evn w) ∈ app (app (tsc T γ) m) (odd w) ↔
      opair (rst (lmb T γ (evn w)) (succ m)) (rst (lmb T γ (odd w)) (succ m)) ∈ kbR (memR γ) γ) := fun hx hy => by
    rw [app_tsc hm hx, app_tsc hm hy, (isWellOn_kbR_funcs hγo hm').wrk_mem_iff (rst_lmb_mem hγo hm' hx) (rst_lmb_mem hγo hm' hy)]
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    exact ⟨_, rst_lmb_mem hγo hm' hx, _, rst_lmb_mem hγo hm' hy, (h1 hx hy).1 h, ⟨hx, rfl⟩, hy, rfl⟩
  · rintro ⟨t, -, t', -, h, ⟨hx, rfl⟩, hy, rfl⟩
    exact ⟨⟨hx, hy⟩, (h1 hx hy).2 h⟩

/-- **The relations of the scale of a tree on `ω × γ`, `γ < δ`, are in `Λ`.** -/
theorem inP_tsc_lt (hm : m ∈ (omega : V)) :
    InP (scsC V) fun w => evn w ∈ proj T γ ∧ (odd w ∉ proj T γ ∨ app (app (tsc T γ) m) (evn w) ∈ app (app (tsc T γ) m) (odd w)) := by
  have hΛ := S.isSdPtCl
  have hp := S.inP_proj hγ hT
  have hE : InP (scsC V) fun w => evn w ∈ proj T γ := hΛ.comp hp (hΛ.inR_evn hΛ.inR_id)
  have hO : InP (scsC V) fun w => odd w ∈ proj T γ := hΛ.comp hp (hΛ.inR_odd hΛ.inR_id)
  exact (hΛ.and hE (hΛ.or (hΛ.not hO) (S.inP_tsc_mem hγ hT hm))).congr fun w _ => by tauto

theorem inP_tsc_le (hm : m ∈ (omega : V)) :
    InP (scsC V) fun w => evn w ∈ proj T γ ∧ (odd w ∉ proj T γ ∨ app (app (tsc T γ) m) (evn w) ⊆ app (app (tsc T γ) m) (odd w)) := by
  have hΛ := S.isSdPtCl
  have hγo := S.isOrd_δ.mem hγ
  have hp := S.inP_proj hγ hT
  have hE : InP (scsC V) fun w => evn w ∈ proj T γ := hΛ.comp hp (hΛ.inR_evn hΛ.inR_id)
  have hO : InP (scsC V) fun w => odd w ∈ proj T γ := hΛ.comp hp (hΛ.inR_odd hΛ.inR_id)
  have h1 := hΛ.comp (S.inP_tsc_mem hγ hT hm) (hΛ.inR_jn (hΛ.inR_odd hΛ.inR_id) (hΛ.inR_evn hΛ.inR_id))
  refine (hΛ.and hE (hΛ.or (hΛ.not hO) (hΛ.not h1))).congr fun w hw => and_congr_right fun hx => ?_
  rw [evn_jn (odd_mem hw) (evn_mem hw), odd_jn (odd_mem hw) (evn_mem hw)]
  by_cases hy : odd w ∈ proj T γ
  · rw [← (isOrd_tsc hγo hm hy).not_mem_iff (isOrd_tsc hγo hm hx)]; tauto
  · exact iff_of_true (.inl hy) (.inl hy)

end SuslinTop

end SmallTrees

end SetModel
