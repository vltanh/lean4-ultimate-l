module

public import UltimateL.Basic.Determinacy.ExistsPartitionCardinals
public import UltimateL.Basic.Determinacy.NotExists
public import UltimateL.Basic.Determinacy.MeasureCoding

/-!
# Trees on an ordinal are weakly homogeneous

Let `κ` be an infinite ordinal below `Θ` such that the ultrafilters on `FinSeq κ` form an image of the reals. Under AD and dependent choice, for every tree `T` on `ω × κ` there is a homogeneity
system `ν` with support `κ` such that the projection of `T` consists of the reals `fd z` with `z` in the set of `ν` (`AD.exists_sys_of_tree`). Here `fd z` is the real of the first components of
the digits of `z`, as codes of pairs of numbers.

* `sqS κ T E`: the system that belongs to `T` and a sequence `E` of ultrafilters. At a node `w` the first components of the elements of `w` form a sequence `s`, the second components choose
  ultrafilters from `E`; they have to be coherent and to contain the sections of `T` at the initial segments of `s` (`isSys_sqS`). `fd_mem_proj`: a real in the set of this system gives a real in
  the projection of `T`.
* Positions are finite sequences of quadruples `(U, k, a, b)` of an ultrafilter, a number, an element of `κ` and a represented ordinal. In a set `G` with the property `ClsP κ T l σ` every
  ultrafilter in `σ` that can follow a position (`Poss`) has a correct answer `(k, a, b)` (`Lgl`): the numbers and the elements of `κ` form a node of `T`, and the ordinals descend. `bigG κ T l σ` is the
  largest such set, and `run κ T l G S m` the position after the least answers to the first `m` ultrafilters of `S`.
* `AD.exists_clsP`: if a real in the projection of `T` is not given by the system for the sequence `E`, there is such a set `G` for the range of `E`. It comes from the ranks of the nodes over this
  real (`AD.exists_ranks`).
* `AD.not_forall_clsP`: there is no assignment of sets `σ(d)` with sets `G` to the reals `d` that depends only on the degree of `d` and has every ultrafilter in `σ(d)` on a cone. Otherwise the
  elements of `κ` of the runs define a tower of ultrafilters, by the cone filter, that is countably complete and has a descending sequence of represented ordinals.
* `IsHomTr l ρ S ν`: `S` is a homogeneous tree on `ω × ρ`, by the total system `ν` of ultrafilters that are closed under intersections of fewer than `l` sets. `AD.exists_isHomTr`: the operator
  `nexR D` gives such a tree for every system with values in an image of the reals.
* `AD.exists_isHomTr_compl`, `AD.exists_isHomTr_proj`: the complement of the projection of a tree on `ω × κ`, and the projection itself, are projections of homogeneous trees on ordinals below `Θ`.
  `AD.exists_isHomTr_of_isNormed`: both statements for the normed ordinals of a good class.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, Theorem 13.9.
* J. R. Steel, *The derived model theorem*, Logic Colloquium 2006, Section 7.
-/

@[expose] public section

namespace SetModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### First components of reals and sequences -/

/-- The real of the first components of the digits of `z`, as codes of pairs. The first component of `0` is `0`. -/
noncomputable def fd (z : V) : V := lam omega fun k => prl (app z k)

@[defn] protected theorem DT.fd {f : (Fin n → V) → V} (hf : DT f) : DT fun c => fd (f c) := by unfold SetModel.fd; prove_def

/-- The sequence of the first components of a finite sequence of numbers. -/
noncomputable def fds (w : V) : V := lam (dom w) fun k => prl (app w k)

@[defn] protected theorem DT.fds {f : (Fin n → V) → V} (hf : DT f) : DT fun c => fds (f c) := by unfold SetModel.fds; prove_def

/-- The tree of the pairs `(s, w)` of finite sequences of numbers of the same length such that `s` consists of the first components of `w`. -/
noncomputable def fdT : V := sep (prod (FinSeq omega) (FinSeq omega)) fun p => pfst p = fds (psnd p)

@[defn] protected theorem DT.fdT : DT fun _ : Fin n → V => fdT (V := V) := .const _

/-! ### The system of a tree and a sequence of ultrafilters -/

/-- The section at `s` of the tree `T` on `ω × κ`. -/
noncomputable def secT (κ T s : V) : V := sep (FinSeq κ) fun t => opair s t ∈ T

@[defn] protected theorem DT.secT {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => secT (f c) (g c) (h c) := by
  unfold SetModel.secT; prove_def

/-- The value at the sequence `w`: the ultrafilter of the sets that contain `∅`, if `w` is empty, and `E_e` if `e` is the second component of the last element of `w`. -/
noncomputable def sqU (κ E w : V) : V := sep (power (FinSeq κ)) fun X => (dom w = ∅ ∧ ∅ ∈ X) ∨ ∃ i, dom w = succ i ∧ X ∈ app E (prr (app w i))

@[defn] protected theorem DT.sqU {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => sqU (f c) (g c) (h c) := by
  unfold SetModel.sqU; prove_def

/-- The ultrafilters at the initial segments of `w` are coherent, and contain the sections of `T` at the sequences of the first components. -/
def SqN (κ T E w : V) : Prop := ∀ k, k ∈ succ (dom w) → secT κ T (fds (rst w k)) ∈ sqU κ E (rst w k) ∧
  ∀ j, j ∈ k → ∀ X, X ∈ sqU κ E (rst w j) → sep (FinSeq κ) (fun u => rst u j ∈ X) ∈ sqU κ E (rst w k)

@[defn] protected theorem DP.sqN {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => SqN (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold SetModel.SqN; prove_def

/-- **The system of the tree `T` and the sequence `E` of ultrafilters**: the first components of a node are a node of `T`, and the second components choose ultrafilters from `E`. -/
noncomputable def sqS (κ T E : V) : V := lam (sep (FinSeq omega) (SqN κ T E)) (sqU κ E)

@[defn] protected theorem DT.sqS {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => sqS (f c) (g c) (h c) := by
  unfold SetModel.sqS; prove_def

end Defs

section Uniform

variable {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.fd (hf : UT f) : UT fun A c => fd (f A c) := by unfold SetModel.fd; prove_up

@[defnu] protected theorem UT.fds (hf : UT f) : UT fun A c => fds (f A c) := by unfold SetModel.fds; prove_up

@[defnu] protected theorem UT.fdT : UT fun A (_ : Fin n → A) => fdT (V := A) := by unfold SetModel.fdT; prove_up

end Uniform

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {κ T E M N f a s w x z k m : V}

/-! ### Images of finite sequences -/

theorem lam_dom_empty {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : lam (dom (∅ : V)) F = ∅ := by
  have h := (isFn_lam (dom (∅ : V)) hF).rst_self
  rw [dom_empty, rst_empty] at h
  rw [dom_empty]; exact h.symm

/-- The composition of a function with an operation commutes with restrictions. -/
theorem lam_app_rst {F : V → V} (hf : IsFn f x) (ha : a ⊆ x) (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    lam (dom (rst f a)) (fun i => F (app (rst f a) i)) = rst (lam x fun i => F (app f i)) a := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  rw [(hf.rst ha).dom_eq]
  refine (isFn_lam _).ext ((isFn_lam _).rst ha) fun i hi => ?_
  rw [app_lam hi, (isFn_lam x).app_rst ha hi, app_lam (ha i hi), hf.app_rst ha hi]

theorem lam_app_snoc {F : V → V} (hs : s ∈ FinSeq M) (ha : a ∈ M) (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    lam (dom (snoc s a)) (fun i => F (app (snoc s a) i)) = snoc (lam (dom s) fun i => F (app s i)) (F a) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  have h1 := (mem_FinSeq_dom hs).2
  have h2 : IsFunc (lam (dom s) fun i => F (app s i)) (dom s) (ran (lam (dom s) fun i => F (app s i)) ∪ upair (F a) (F a)) := (isFn_lam _).isFunc fun i hi =>
    mem_union.2 (.inl (mem_ran.2 ⟨i, (isFn_lam (dom s)).opair_app_mem hi⟩))
  have h3 : F a ∈ ran (lam (dom s) fun i => F (app s i)) ∪ upair (F a) (F a) := mem_union.2 (.inr (by simp))
  rw [dom_snoc hs ha]
  refine (isFn_lam _).ext (isFunc_snoc h2 h3).isFn fun i hi => ?_
  rw [app_lam hi]
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc_of_mem h1 ha hi, app_snoc_of_mem h2 h3 hi, app_lam hi]
  · rw [app_snoc_last h1 ha, app_snoc_last h2 h3]

theorem lam_app_mem_FinSeq {F : V → V} (hs : s ∈ FinSeq M) (h : ∀ a, a ∈ M → F a ∈ N) (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    lam (dom s) (fun i => F (app s i)) ∈ FinSeq N := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨h1, h2⟩ := mem_FinSeq_dom hs
  exact mem_FinSeq.2 ⟨_, h1, (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact h _ (h2.app_mem hi)⟩

/-! ### First components -/

theorem lst_mem_of {P : V → Prop} (h0 : ∅ ∈ a) (h : ∀ b, P b → b ∈ a) : lst P ∈ a := by
  rcases lst_eq_iff.1 (rfl : lst P = lst P) with h1 | ⟨-, h1⟩
  · exact h _ h1.2.1
  · rwa [h1]

theorem prl_mem (k : V) : prl k ∈ (omega : V) := lst_mem_of empty_mem_omega fun _ ⟨_, _, h, _⟩ => h

theorem prr_mem (k : V) : prr k ∈ (omega : V) := lst_mem_of empty_mem_omega fun _ ⟨_, _, h, _⟩ => h

theorem fd_mem (z : V) : fd z ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact prl_mem _)

theorem dom_fds (w : V) : dom (fds w) = dom w := (isFn_lam _).dom_eq

theorem fds_mem (hw : w ∈ FinSeq (omega : V)) : fds w ∈ FinSeq (omega : V) := lam_app_mem_FinSeq hw fun _ _ => prl_mem _

theorem fds_rst (hz : IsFn z omega) (hm : m ∈ (omega : V)) : fds (rst z m) = rst (fd z) m := lam_app_rst (F := prl) hz (mem_omega_subset hm)

theorem fds_rst_seq (hw : w ∈ FinSeq (omega : V)) (hk : k ⊆ dom w) : fds (rst w k) = rst (fds w) k := lam_app_rst (F := prl) (mem_FinSeq_dom hw).2.isFn hk

theorem opair_mem_fdT : opair s w ∈ fdT (V := V) ↔ w ∈ FinSeq (omega : V) ∧ s = fds w := by
  rw [fdT, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2 ▸ fds_mem h.1, h.1⟩, h.2⟩⟩

/-- The closed relation of the tree `fdT` is the graph of `fd`. -/
theorem forall_mem_fdT_iff (hx : x ∈ Rl V) (hz : z ∈ Rl V) : (∀ m, m ∈ (omega : V) → opair (rst x m) (rst z m) ∈ fdT (V := V)) ↔ fd z = x := by
  have hz' := mem_Rl.1 hz
  constructor
  · intro h
    refine (mem_Rl.1 (fd_mem z)).eq_of_rst (mem_Rl.1 hx) fun m hm => ?_
    rw [← fds_rst hz'.isFn hm, (opair_mem_fdT.1 (h m hm)).2]
  · rintro rfl m hm
    exact opair_mem_fdT.2 ⟨hz'.rst_mem_FinSeq hm, (fds_rst hz'.isFn hm).symm⟩

/-! ### The system of a tree and a sequence of ultrafilters -/

theorem mem_secT {t : V} : t ∈ secT κ T s ↔ t ∈ FinSeq κ ∧ opair s t ∈ T := mem_sep

theorem IsTreeOn.dom_eq {t : V} (hT : IsTreeOn T κ) (h : opair s t ∈ T) : dom t = dom s ∧ s ∈ FinSeq (omega : V) ∧ t ∈ FinSeq κ := by
  obtain ⟨m, hm, h1, h2⟩ := hT.exists_of_mem h
  exact ⟨h2.dom_eq.trans h1.dom_eq.symm, mem_FinSeq.2 ⟨m, hm, h1⟩, mem_FinSeq.2 ⟨m, hm, h2⟩⟩

theorem sqU_of_dom_empty (hw : dom w = ∅) {X : V} : X ∈ sqU κ E w ↔ X ⊆ FinSeq κ ∧ ∅ ∈ X := by
  rw [sqU, mem_sep, mem_power]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => .inl ⟨hw, h⟩⟩
  rcases h with h | ⟨i, h, -⟩
  · exact h.2
  · exact (succ_ne_empty i (h.symm.trans hw)).elim

theorem sqU_of_dom_succ (hE : IsFunc E omega (Ults (FinSeq κ))) (hw : dom w = succ m) : sqU κ E w = app E (prr (app w m)) := SetModel.ext fun X => by
  rw [sqU, mem_sep, mem_power]
  constructor
  · rintro ⟨-, ⟨h, -⟩ | ⟨i, h, h1⟩⟩
    · exact (succ_ne_empty m (hw.symm.trans h)).elim
    · rwa [succ_inj (hw.symm.trans h)]
  · exact fun h => ⟨(mem_Ults.1 (hE.app_mem (prr_mem _))).sub X h, .inr ⟨m, hw, h⟩⟩

theorem isUltOn_sqU (hE : IsFunc E omega (Ults (FinSeq κ))) (hw : w ∈ FinSeq (omega : V)) : IsUltOn (FinSeq κ) (sqU κ E w) := by
  rcases omega_cases (mem_FinSeq_dom hw).1 with h | ⟨m, -, h⟩
  · have h1 := isUltOn_principal (empty_mem_FinSeq κ)
    rwa [show sqU κ E w = sep (power (FinSeq κ)) fun X => ∅ ∈ X from SetModel.ext fun X => by rw [sqU_of_dom_empty h, mem_sep, mem_power]]
  · rw [sqU_of_dom_succ hE h]; exact mem_Ults.1 (hE.app_mem (prr_mem _))

theorem app_sqS (hw : w ∈ FinSeq (omega : V)) (h : SqN κ T E w) : app (sqS κ T E) w = sqU κ E w := app_lam ((mem_sep).2 ⟨hw, h⟩)

theorem mem_dom_sqS : w ∈ dom (sqS κ T E) ↔ w ∈ FinSeq (omega : V) ∧ SqN κ T E w := by rw [sqS, (isFn_lam _).dom_eq, mem_sep]

theorem SqN.rst (hw : w ∈ FinSeq (omega : V)) (h : SqN κ T E w) (hk : k ∈ dom w) : SqN κ T E (rst w k) := fun i hi => by
  obtain ⟨h1, h2⟩ := mem_FinSeq_dom hw
  have hdO := isOrd_of_mem_omega h1
  have hkO := hdO.mem hk
  rw [(h2.rst (hdO.1 k hk)).dom_eq] at hi
  have hik := ((hkO.succ.mem hi).mem_succ_iff hkO).1 hi
  obtain ⟨h3, h4⟩ := h i (mem_succ.2 (.inl ((hkO.succ.mem hi).mem_of_subset_of_mem hdO hik hk)))
  rw [rst_rst hik]
  refine ⟨h3, fun j hj X hX => h4 j hj X ?_⟩
  rwa [rst_rst fun z hz => hik z ((hkO.succ.mem hi).trans hz hj)] at hX

theorem SqN.secT_mem (hw : w ∈ FinSeq (omega : V)) (h : SqN κ T E w) : secT κ T (fds w) ∈ sqU κ E w := by
  have h1 := (h _ (mem_succ.2 (.inr rfl))).1
  rwa [rst_dom_self hw] at h1

theorem SqN.coh (hw : w ∈ FinSeq (omega : V)) (h : SqN κ T E w) (hk : k ∈ dom w) {X : V} (hX : X ∈ sqU κ E (SetModel.rst w k)) :
    sep (FinSeq κ) (fun u => SetModel.rst u k ∈ X) ∈ sqU κ E w := by
  have h1 := (h _ (mem_succ.2 (.inr rfl))).2 k hk X hX
  rwa [rst_dom_self hw] at h1

variable (hT : IsTreeOn T κ) (h0 : opair ∅ ∅ ∈ T) (hE : IsFunc E omega (Ults (FinSeq κ)))

include hT h0 hE

/-- The ultrafilters at the nodes form a system. -/
theorem isSys_sqS : IsSys κ (sqS κ T E) where
  fn := ⟨_, isFn_lam _, fun w hw => ((mem_sep).1 hw).1⟩
  root := mem_dom_sqS.2 ⟨empty_mem_FinSeq _, fun k hk => by
    rw [dom_empty] at hk
    obtain rfl := (mem_succ.1 hk).resolve_left (notMem_empty k)
    refine ⟨(sqU_of_dom_empty (by rw [rst_empty, dom_empty])).2 ⟨fun t ht => (mem_secT.1 ht).1, mem_secT.2 ⟨empty_mem_FinSeq κ, ?_⟩⟩, fun j hj => (notMem_empty j hj).elim⟩
    rwa [rst_empty, fds, lam_dom_empty]⟩
  restr s k hs hk := by
    obtain ⟨h1, h2⟩ := mem_dom_sqS.1 hs
    exact mem_dom_sqS.2 ⟨(rst_mem_FinSeq h1 (mem_succ.2 (.inl hk))).1, h2.rst h1 hk⟩
  ult s hs := by
    obtain ⟨h1, h2⟩ := mem_dom_sqS.1 hs
    rw [app_sqS h1 h2]
    refine ⟨isUltOn_sqU hE h1, (isUltOn_sqU hE h1).sep_of (h2.secT_mem h1) (by prove_def) fun t ht => ?_⟩
    rw [(hT.dom_eq (mem_secT.1 ht).2).1, dom_fds]
  coh s hs k hk X hX := by
    obtain ⟨h1, h2⟩ := mem_dom_sqS.1 hs
    rw [app_sqS (rst_mem_FinSeq h1 (mem_succ.2 (.inl hk))).1 (h2.rst h1 hk)] at hX
    rw [app_sqS h1 h2]; exact h2.coh h1 hk hX

/-- The first components of a real in the set of the system are in the projection of the tree. -/
theorem fd_mem_proj (hz : z ∈ SS (sqS κ T E)) : fd z ∈ proj T κ := by
  obtain ⟨hz, h1, h2⟩ := (isSys_sqS hT h0 hE).mem_SS_iff.1 hz
  have hz' := mem_Rl.1 hz
  have hB : ∀ {m}, m ∈ (omega : V) → app (lam omega fun m => secT κ T (rst (fd z) m)) m = secT κ T (rst (fd z) m) := fun hm => app_lam hm
  obtain ⟨t, ht, h3⟩ := h2 (lam omega fun m => secT κ T (rst (fd z) m)) fun m hm => by
    obtain ⟨h3, h4⟩ := mem_dom_sqS.1 (h1 m hm)
    have h5 := h4.secT_mem h3
    rwa [fds_rst hz'.isFn hm, ← hB hm, ← app_sqS h3 h4] at h5
  refine mem_proj.2 ⟨mem_Rl.1 (fd_mem z), t, ht, fun m hm => ?_⟩
  have h4 := h3 m hm
  rw [hB hm] at h4
  exact (mem_secT.1 h4).2

omit hT h0 hE

/-! ### Positions -/

section Positions

/-- The numbers of a position. -/
noncomputable def psK (q : V) : V := lam (dom q) fun i => psnd (pfst (app q i))

@[defn] protected theorem DT.psK {f : (Fin n → V) → V} (hf : DT f) : DT fun c => psK (f c) := by unfold SetModel.psK; prove_def

/-- The elements of `κ` of a position. -/
noncomputable def psA (q : V) : V := lam (dom q) fun i => pfst (psnd (app q i))

@[defn] protected theorem DT.psA {f : (Fin n → V) → V} (hf : DT f) : DT fun c => psA (f c) := by unfold SetModel.psA; prove_def

/-- The ultrafilters of a position. -/
noncomputable def psU (q : V) : V := lam (dom q) fun i => pfst (pfst (app q i))

@[defn] protected theorem DT.psU {f : (Fin n → V) → V} (hf : DT f) : DT fun c => psU (f c) := by unfold SetModel.psU; prove_def

/-- The set of the quadruples of an ultrafilter on `FinSeq κ`, a number, an element of `κ` and a represented ordinal. -/
noncomputable def Mvs (κ l : V) : V := prod (prod (Ults (FinSeq κ)) omega) (prod κ (jS (FinSeq κ) l (Ults (FinSeq κ))))

@[defn] protected theorem DT.Mvs {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => Mvs (f c) (g c) := by unfold SetModel.Mvs; prove_def

/-- The ultrafilter `U` in `σ` can follow the position `q`: it projects to the ultrafilters of `q` and contains the section of `T` at the numbers of `q`. -/
def Poss (κ T σ q U : V) : Prop := U ∈ σ ∧ secT κ T (psK q) ∈ U ∧ ∀ i, i ∈ dom q → ∀ X, X ∈ pfst (pfst (app q i)) → sep (FinSeq κ) (fun u => rst u i ∈ X) ∈ U

@[defn] protected theorem DP.poss {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => Poss (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.Poss; prove_def

/-- The number `k`, the element `a` of `κ` and the ordinal `b` are a correct answer to the ultrafilter `U` after the position `q`: they extend the node of `T`, and `b` is represented modulo `U`
and below the image of the last ordinal of `q`. -/
def Lgl (κ T l q U k a b : V) : Prop := (k ∈ (omega : V) ∧ a ∈ κ ∧ b ∈ jO (FinSeq κ) l U) ∧ opair (snoc (psK q) k) (snoc (psA q) a) ∈ T ∧
  ∀ m, dom q = succ m → b ∈ jj (FinSeq κ) l (pfst (pfst (app q m))) U m (psnd (psnd (app q m)))

@[defn] protected theorem DP.lgl {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆)
    (h₇ : DT f₇) (h₈ : DT f₈) : DP fun c => Lgl (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by unfold SetModel.Lgl; prove_def

/-- The set `G` of positions contains `∅`, and each ultrafilter that can follow a position in `G` has a correct answer that leads to a position in `G`. -/
def ClsP (κ T l σ G : V) : Prop := ∅ ∈ G ∧ ∀ q, q ∈ G → ∀ U, Poss κ T σ q U → ∃ k a b, Lgl κ T l q U k a b ∧ snoc q (opair (opair U k) (opair a b)) ∈ G

@[defn] protected theorem DP.clsP {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => ClsP (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.ClsP; prove_def

/-- The largest set of positions with the property `ClsP`, if there is one. -/
noncomputable def bigG (κ T l σ : V) : V := sUnion (sep (power (FinSeq (Mvs κ l))) (ClsP κ T l σ))

@[defn] protected theorem DT.bigG {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => bigG (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.bigG; prove_def

/-- The least number of a correct answer that leads to a position in `G`. -/
noncomputable def anK (κ T l G q U : V) : V := lst fun k => ∃ a b, Lgl κ T l q U k a b ∧ snoc q (opair (opair U k) (opair a b)) ∈ G

@[defn] protected theorem DT.anK {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => anK (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.anK; prove_def

/-- The least element of `κ` of a correct answer with the least number. -/
noncomputable def anA (κ T l G q U : V) : V := lst fun a => ∃ b, Lgl κ T l q U (anK κ T l G q U) a b ∧ snoc q (opair (opair U (anK κ T l G q U)) (opair a b)) ∈ G

@[defn] protected theorem DT.anA {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => anA (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.anA; prove_def

/-- The least ordinal of a correct answer with the least number and the least element of `κ`. -/
noncomputable def anB (κ T l G q U : V) : V :=
  lst fun b => Lgl κ T l q U (anK κ T l G q U) (anA κ T l G q U) b ∧ snoc q (opair (opair U (anK κ T l G q U)) (opair (anA κ T l G q U) b)) ∈ G

@[defn] protected theorem DT.anB {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => anB (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.anB; prove_def

/-- The canonical answer, together with the ultrafilter. -/
noncomputable def ans (κ T l G q U : V) : V := opair (opair U (anK κ T l G q U)) (opair (anA κ T l G q U) (anB κ T l G q U))

@[defn] protected theorem DT.ans {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => ans (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.ans; prove_def

/-- The position after the canonical answers to the first `m` ultrafilters of the sequence `S`. -/
noncomputable def run (κ T l G S m : V) : V := natRec ∅ (fun i q => snoc q (ans κ T l G q (app S i))) m

@[defn] protected theorem DT.run {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => run (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.run; prove_def

variable {l σ G q p U S S' i k a b : V}

theorem dom_psK (q : V) : dom (psK q) = dom q := (isFn_lam _).dom_eq
theorem dom_psA (q : V) : dom (psA q) = dom q := (isFn_lam _).dom_eq
theorem dom_psU (q : V) : dom (psU q) = dom q := (isFn_lam _).dom_eq

theorem mem_Mvs : opair (opair U k) (opair a b) ∈ Mvs κ l ↔ (IsUltOn (FinSeq κ) U ∧ k ∈ (omega : V)) ∧ a ∈ κ ∧ b ∈ jS (FinSeq κ) l (Ults (FinSeq κ)) := by
  rw [Mvs, opair_mem_prod, opair_mem_prod, opair_mem_prod, mem_Ults]

theorem psK_mem (hq : q ∈ FinSeq (Mvs κ l)) : psK q ∈ FinSeq (omega : V) := lam_app_mem_FinSeq (F := fun p => psnd (pfst p)) hq fun p hp => by
  obtain ⟨x, y, hx, -, rfl⟩ := mem_prod.1 hp
  obtain ⟨U, k, -, hk, rfl⟩ := mem_prod.1 hx
  rwa [pfst_opair, psnd_opair]

theorem psA_mem (hq : q ∈ FinSeq (Mvs κ l)) : psA q ∈ FinSeq κ := lam_app_mem_FinSeq (F := fun p => pfst (psnd p)) hq fun p hp => by
  obtain ⟨x, y, -, hy, rfl⟩ := mem_prod.1 hp
  obtain ⟨a, b, ha, -, rfl⟩ := mem_prod.1 hy
  rwa [psnd_opair, pfst_opair]

theorem psU_mem (hq : q ∈ FinSeq (Mvs κ l)) : psU q ∈ FinSeq (Ults (FinSeq κ)) := lam_app_mem_FinSeq (F := fun p => pfst (pfst p)) hq fun p hp => by
  obtain ⟨x, y, hx, -, rfl⟩ := mem_prod.1 hp
  obtain ⟨U, k, hU, -, rfl⟩ := mem_prod.1 hx
  rwa [pfst_opair, pfst_opair]

theorem psK_snoc (hq : q ∈ FinSeq (Mvs κ l)) (hp : opair (opair U k) (opair a b) ∈ Mvs κ l) : psK (snoc q (opair (opair U k) (opair a b))) = snoc (psK q) k := by
  have h := lam_app_snoc (F := fun p => psnd (pfst p)) hq hp
  rwa [pfst_opair, psnd_opair] at h

theorem psA_snoc (hq : q ∈ FinSeq (Mvs κ l)) (hp : opair (opair U k) (opair a b) ∈ Mvs κ l) : psA (snoc q (opair (opair U k) (opair a b))) = snoc (psA q) a := by
  have h := lam_app_snoc (F := fun p => pfst (psnd p)) hq hp
  rwa [psnd_opair, pfst_opair] at h

theorem psU_snoc (hq : q ∈ FinSeq (Mvs κ l)) (hp : opair (opair U k) (opair a b) ∈ Mvs κ l) : psU (snoc q (opair (opair U k) (opair a b))) = snoc (psU q) U := by
  have h := lam_app_snoc (F := fun p => pfst (pfst p)) hq hp
  rwa [pfst_opair, pfst_opair] at h

theorem psA_rst (hq : q ∈ FinSeq (Mvs κ l)) (hk : k ⊆ dom q) : psA (rst q k) = rst (psA q) k :=
  lam_app_rst (F := fun p => pfst (psnd p)) (mem_FinSeq_dom hq).2.isFn hk

/-- The union of the sets with the property `ClsP` has it, if there is one. -/
theorem clsP_bigG (h : ∃ G, G ⊆ FinSeq (Mvs κ l) ∧ ClsP κ T l σ G) : ClsP κ T l σ (bigG κ T l σ) ∧ bigG κ T l σ ⊆ FinSeq (Mvs κ l) := by
  have hm : ∀ {q}, q ∈ bigG κ T l σ ↔ ∃ G, (G ⊆ FinSeq (Mvs κ l) ∧ ClsP κ T l σ G) ∧ q ∈ G := fun {q} => by
    rw [bigG, mem_sUnion]
    exact exists_congr fun G => and_congr_left fun _ => by rw [mem_sep, mem_power]
  obtain ⟨G, hG, h1⟩ := h
  refine ⟨⟨hm.2 ⟨G, ⟨hG, h1⟩, h1.1⟩, fun q hq U hU => ?_⟩, fun q hq => ?_⟩
  · obtain ⟨G, hG, h2⟩ := hm.1 hq
    obtain ⟨k, a, b, h3, h4⟩ := hG.2.2 q h2 U hU
    exact ⟨k, a, b, h3, hm.2 ⟨G, hG, h4⟩⟩
  · obtain ⟨G, hG, h2⟩ := hm.1 hq
    exact hG.1 q h2

theorem anK_mem : anK κ T l G q U ∈ (omega : V) := lst_mem_of empty_mem_omega fun _ ⟨_, _, h, _⟩ => h.1.1

theorem anA_mem (h0 : ∅ ∈ κ) : anA κ T l G q U ∈ κ := lst_mem_of h0 fun _ ⟨_, h, _⟩ => h.1.2.1

theorem ans_mem (hκ0 : ∅ ∈ κ) (hO : ∅ ∈ jS (FinSeq κ) l (Ults (FinSeq κ))) (hU : IsUltOn (FinSeq κ) U) : ans κ T l G q U ∈ Mvs κ l :=
  mem_Mvs.2 ⟨⟨hU, anK_mem⟩, anA_mem hκ0, lst_mem_of hO fun _ ⟨h, _⟩ => mem_jS.2 ⟨U, mem_Ults.2 hU, h.1.2.2⟩⟩

/-- If there is a correct answer that leads to a position in `G`, the canonical answer is one. -/
theorem ans_spec (hκ : IsOrd κ) (hU : IsUlp (FinSeq κ) l U) (h : ∃ k a b, Lgl κ T l q U k a b ∧ snoc q (opair (opair U k) (opair a b)) ∈ G) :
    Lgl κ T l q U (anK κ T l G q U) (anA κ T l G q U) (anB κ T l G q U) ∧ snoc q (ans κ T l G q U) ∈ G := by
  obtain ⟨k, a, b, h1⟩ := h
  obtain ⟨-, ⟨a', b', h2⟩, -⟩ := lst_spec (P := fun k => ∃ a b, Lgl κ T l q U k a b ∧ snoc q (opair (opair U k) (opair a b)) ∈ G) (isOrd_of_mem_omega h1.1.1.1) ⟨a, b, h1⟩
  obtain ⟨-, ⟨b'', h3⟩, -⟩ := lst_spec (P := fun a => ∃ b, Lgl κ T l q U (anK κ T l G q U) a b ∧ snoc q (opair (opair U (anK κ T l G q U)) (opair a b)) ∈ G) (hκ.mem h2.1.1.2.1) ⟨b', h2⟩
  exact (lst_spec (P := fun b => Lgl κ T l q U (anK κ T l G q U) (anA κ T l G q U) b ∧ snoc q (opair (opair U (anK κ T l G q U)) (opair (anA κ T l G q U) b)) ∈ G)
    (hU.isOrd_jO.mem h3.1.1.2.2) h3).2.1

theorem run_empty : run κ T l G S ∅ = ∅ := natRec_empty (by prove_def)

theorem run_succ (hm : m ∈ (omega : V)) : run κ T l G S (succ m) = snoc (run κ T l G S m) (ans κ T l G (run κ T l G S m) (app S m)) :=
  natRec_succ (H := fun i q => snoc q (ans κ T l G q (app S i))) (by prove_def) hm

theorem run_congr (hm : m ∈ (omega : V)) (h : ∀ i, i ∈ m → app S i = app S' i) : run κ T l G S m = run κ T l G S' m := by
  refine omega_induction (P := fun m => (∀ i, i ∈ m → app S i = app S' i) → run κ T l G S m = run κ T l G S' m) (by prove_def) (fun _ => by rw [run_empty, run_empty])
    (fun m hm ih h => ?_) hm h
  rw [run_succ hm, run_succ hm, ih fun i hi => h i (mem_succ.2 (.inl hi)), h m (mem_succ.2 (.inr rfl))]

section Run

variable (hκ0 : ∅ ∈ κ) (hO : ∅ ∈ jS (FinSeq κ) l (Ults (FinSeq κ)))

include hκ0 hO

theorem run_mem (hm : m ∈ (omega : V)) (hS : ∀ i, i ∈ m → IsUltOn (FinSeq κ) (app S i)) : run κ T l G S m ∈ FinSeq (Mvs κ l) ∧ dom (run κ T l G S m) = m := by
  refine omega_induction (P := fun m => (∀ i, i ∈ m → IsUltOn (FinSeq κ) (app S i)) → run κ T l G S m ∈ FinSeq (Mvs κ l) ∧ dom (run κ T l G S m) = m) (by prove_def)
    (fun _ => by rw [run_empty]; exact ⟨empty_mem_FinSeq _, dom_empty⟩) (fun m hm ih h => ?_) hm hS
  obtain ⟨h1, h2⟩ := ih fun i hi => h i (mem_succ.2 (.inl hi))
  have h3 := ans_mem (T := T) (G := G) (q := run κ T l G S m) hκ0 hO (h m (mem_succ.2 (.inr rfl)))
  rw [run_succ hm]
  exact ⟨snoc_mem_FinSeq h1 h3, by rw [dom_snoc h1 h3, h2]⟩

theorem run_rst (hm : m ∈ (omega : V)) (hS : ∀ i, i ∈ m → IsUltOn (FinSeq κ) (app S i)) (hk : k ∈ m) : rst (run κ T l G S m) k = run κ T l G S k := by
  refine omega_induction (P := fun m => (∀ i, i ∈ m → IsUltOn (FinSeq κ) (app S i)) → ∀ k, k ∈ m → rst (run κ T l G S m) k = run κ T l G S k) (by prove_def)
    (fun _ k hk => (notMem_empty k hk).elim) (fun m hm ih h k hk => ?_) hm hS k hk
  have h' : ∀ i, i ∈ m → IsUltOn (FinSeq κ) (app S i) := fun i hi => h i (mem_succ.2 (.inl hi))
  obtain ⟨h1, h2⟩ := run_mem (T := T) (G := G) hκ0 hO hm h'
  have h3 := ans_mem (T := T) (G := G) (q := run κ T l G S m) hκ0 hO (h m (mem_succ.2 (.inr rfl)))
  rw [run_succ hm]
  rcases mem_succ.1 hk with hk | rfl
  · rw [rst_snoc_of_subset h1 h3 (h2.symm ▸ (isOrd_of_mem_omega hm).1 k hk)]; exact ih h' k hk
  · rw [rst_snoc_of_subset h1 h3 (h2.symm ▸ Subset.refl _)]
    have h4 := rst_dom_self h1
    rwa [h2] at h4

theorem app_run (hm : m ∈ (omega : V)) (hS : ∀ i, i ∈ m → IsUltOn (FinSeq κ) (app S i)) (hi : i ∈ m) :
    app (run κ T l G S m) i = ans κ T l G (run κ T l G S i) (app S i) := by
  have hiω := isOrd_omega.trans hi hm
  have hmO := isOrd_of_mem_omega hm
  have hS' : ∀ j, j ∈ succ i → IsUltOn (FinSeq κ) (app S j) := fun j hj => hS j ((mem_succ.1 hj).elim (fun h => hmO.trans h hi) fun h => h ▸ hi)
  obtain ⟨h1, h2⟩ := run_mem (T := T) (G := G) hκ0 hO hm hS
  obtain ⟨h3, h4⟩ := run_mem (T := T) (G := G) hκ0 hO hiω fun j hj => hS' j (mem_succ.2 (.inl hj))
  have h5 := ans_mem (T := T) (G := G) (q := run κ T l G S i) hκ0 hO (hS i hi)
  have h6 : app (run κ T l G S (succ i)) i = app (run κ T l G S m) i := by
    rcases mem_succ.1 (((isOrd_of_mem_omega hiω).succ.mem_succ_iff hmO).2 fun z hz => (mem_succ.1 hz).elim (fun h => hmO.trans h hi) fun h => h ▸ hi) with h7 | h7
    · rw [← run_rst hκ0 hO hm hS h7]
      exact (mem_FinSeq_dom h1).2.isFn.app_rst (h2.symm ▸ hmO.1 _ h7) (mem_succ.2 (.inr rfl))
    · rw [h7]
  rw [← h6, run_succ hiω]
  have h7 := (mem_FinSeq_dom h3).2
  rw [h4] at h7
  exact app_snoc_last h7 h5

end Run

/-- **A set of positions from ranks.** Let `σ` be the range of the sequence `E` of ultrafilters. If a real `x` in the projection of `T` is not `fd z` for a real `z` in the set of the system of `T`
and `E`, there is a set of positions with the property `ClsP`: the answers are the digits of `x`, the elements of a branch of `T` over `x`, and the ranks of the nodes of the system over `x`. -/
theorem AD.exists_clsP {θ : V} (h : AD V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hω : omega ⊆ κ) (hl : IsCard l) (hκl : κ ∈ l) (hD : DCon (funcs (FinSeq κ) l)) (hT : IsTreeOn T κ)
    (hE : IsFunc E omega (Ults (FinSeq κ))) (hσ : ∀ U, U ∈ σ ↔ ∃ e, e ∈ (omega : V) ∧ app E e = U) (hx : x ∈ proj T κ) (hx' : ∀ z, z ∈ SS (sqS κ T E) → fd z ≠ x) :
    ∃ G, G ⊆ FinSeq (Mvs κ l) ∧ ClsP κ T l σ G := by
  obtain ⟨hx, g, hg, hxg⟩ := mem_proj.1 hx
  have h0 : opair ∅ ∅ ∈ T := by have h1 := hxg ∅ empty_mem_omega; rwa [rst_empty, rst_empty] at h1
  have hν := isSys_sqS hT h0 hE
  have hU : ∀ {U}, U ∈ Ults (FinSeq κ) → IsUlp (FinSeq κ) l U := fun hU => h.isUlp (mem_Ults.1 hU) hl.1 hD
  -- the nodes over `x`
  have hN₀ : ∀ {w}, w ∈ sep (dom (sqS κ T E)) (fun w => fds w = rst x (dom w)) ↔ (w ∈ FinSeq (omega : V) ∧ SqN κ T E w) ∧ fds w = rst x (dom w) := fun {w} => by
    rw [mem_sep, mem_dom_sqS]
  obtain ⟨π, -, hπ⟩ := h.exists_ranks hθ hκ hω hν hl hκl hD (S := sep (dom (sqS κ T E)) fun w => fds w = rst x (dom w)) (fun w hw => ((mem_sep).1 hw).1)
    (fun w hw k hk => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hN₀.1 hw
      have h4 := (isOrd_of_mem_omega (mem_FinSeq_dom h1).1).1 k hk
      refine hN₀.2 ⟨⟨(rst_mem_FinSeq h1 (mem_succ.2 (.inl hk))).1, h2.rst h1 hk⟩, ?_⟩
      rw [fds_rst_seq h1 h4, h3, rst_rst h4, ((mem_FinSeq_dom h1).2.rst h4).dom_eq])
    fun z hz h1 h2 => hx' z (mem_SS.2 ⟨hz, fun m hm => mem_dom_sqS.2 (hN₀.1 (h1 m hm)).1, h2⟩) ((mem_Rl.1 (fd_mem z)).eq_of_rst hx fun m hm => by
      have hz' := mem_Rl.1 hz
      rw [← fds_rst hz'.isFn hm, (hN₀.1 (h1 m hm)).2, (hz'.rst (mem_omega_subset hm)).dom_eq])
  generalize sep (dom (sqS κ T E)) (fun w => fds w = rst x (dom w)) = N₀ at hN₀ hπ
  -- the node that belongs to a sequence of ultrafilters
  let ix : V → V := fun U => lst fun e => e ∈ (omega : V) ∧ app E e = U
  have hix : ∀ U, ix U ∈ (omega : V) := fun U => lst_mem_of empty_mem_omega fun _ h => h.1
  have hixE : ∀ {U}, U ∈ σ → app E (ix U) = U := fun hU => by
    obtain ⟨e, he, h1⟩ := (hσ _).1 hU
    exact (lst_spec (P := fun e => e ∈ (omega : V) ∧ app E e = _) (isOrd_of_mem_omega he) ⟨he, h1⟩).2.1.2
  let W : V → V → V := fun u i => lam i fun j => pr (app x j) (ix (app u (succ j)))
  have hWd : DT fun c : Fin 2 → V => W (c 0) (c 1) := by prove_def
  have hWd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => W (f c) (g c) := fun {_ f g} hf hg => hWd.subst (t := ![f, g]) fun i => by fin_cases i <;> assumption
  have hWa : ∀ {u i j}, j ∈ i → app (W u i) j = pr (app x j) (ix (app u (succ j))) := fun hj => app_lam hj
  have hW : ∀ u i, i ∈ (omega : V) → W u i ∈ FinSeq (omega : V) ∧ dom (W u i) = i ∧ fds (W u i) = rst x i ∧ ∀ k, k ∈ i → rst (W u i) k = W u k := fun u i hi => by
    have hF : IsFn (W u i) i := isFn_lam _
    have hiω := mem_omega_subset hi
    refine ⟨mem_FinSeq.2 ⟨i, hi, hF.isFunc fun j hj => ?_⟩, hF.dom_eq, ?_, fun k hk => ?_⟩
    · rw [hWa hj]; exact pr_mem (hx.app_mem (hiω j hj)) (hix _)
    · rw [fds, hF.dom_eq]
      refine (isFn_lam _).ext (hx.rst hiω).isFn fun j hj => ?_
      rw [app_lam hj, hx.app_rst hiω hj, hWa hj, prl_pr (hx.app_mem (hiω j hj)) (hix _)]
    · have hki := (isOrd_of_mem_omega hi).1 k hk
      exact (hF.rst hki).ext (isFn_lam _) fun j hj => by rw [hF.app_rst hki hj, hWa (hki j hj)]; exact (hWa hj).symm
  have hWc : ∀ {u u' i}, (∀ j, j ∈ i → app u (succ j) = app u' (succ j)) → W u i = W u' i := fun h1 => (isFn_lam _).ext (isFn_lam _) fun j hj => by
    rw [app_lam hj, app_lam hj, h1 j hj]
  have hG : ∀ {q}, q ∈ sep (FinSeq (Mvs κ l)) (fun q => ∀ i, i ∈ dom q → (psnd (pfst (app q i)) = app x i ∧ pfst (psnd (app q i)) = app g i ∧
      psnd (psnd (app q i)) = app π (W (psU q) i)) ∧ W (psU q) i ∈ N₀ ∧ sqU κ E (W (psU q) i) = pfst (pfst (app q i))) ↔ q ∈ FinSeq (Mvs κ l) ∧
      ∀ i, i ∈ dom q → (psnd (pfst (app q i)) = app x i ∧ pfst (psnd (app q i)) = app g i ∧ psnd (psnd (app q i)) = app π (W (psU q) i)) ∧ W (psU q) i ∈ N₀ ∧
        sqU κ E (W (psU q) i) = pfst (pfst (app q i)) := mem_sep
  refine ⟨_, fun q hq => (hG.1 hq).1, hG.2 ⟨empty_mem_FinSeq _, fun i hi => (notMem_empty i (by rwa [dom_empty] at hi)).elim⟩, fun q hq U hP => ?_⟩
  obtain ⟨hq, h1⟩ := hG.1 hq
  obtain ⟨hUσ, hUs, hUc⟩ := hP
  obtain ⟨hdω, hqf⟩ := mem_FinSeq_dom hq
  have hdO := isOrd_of_mem_omega hdω
  have hdx := mem_omega_subset hdω
  have hUU : U ∈ Ults (FinSeq κ) := by
    obtain ⟨e, he, rfl⟩ := (hσ _).1 hUσ
    exact hE.app_mem he
  have hUu := mem_Ults.1 hUU
  have hK : psK q = rst x (dom q) := (isFn_lam _).ext (hx.rst hdx).isFn fun i hi => by rw [app_lam hi, hx.app_rst hdx hi, (h1 i hi).1.1]
  have hA : psA q = rst g (dom q) := (isFn_lam _).ext (hg.rst hdx).isFn fun i hi => by rw [app_lam hi, hg.app_rst hdx hi, (h1 i hi).1.2.1]
  have huf := (mem_FinSeq_dom (psU_mem hq)).2
  rw [dom_psU] at huf
  have hun : app (snoc (psU q) U) (dom q) = U := app_snoc_last huf hUU
  have hui : ∀ i, i ∈ dom q → app (snoc (psU q) U) i = pfst (pfst (app q i)) := fun i hi => by rw [app_snoc_of_mem huf hUU hi]; exact app_lam hi
  have hWi : ∀ i, i ∈ dom q → W (snoc (psU q) U) i = W (psU q) i := fun i hi => hWc fun j hj => app_snoc_of_mem huf hUU (by
    have hiO := hdO.mem hi
    exact (hiO.mem hj).succ.mem_of_subset_of_mem hdO (fun z hz => (mem_succ.1 hz).elim (fun h => hiO.trans h hj) fun h => h ▸ hj) hi)
  obtain ⟨hN1, hN2, hN3, hN4⟩ := hW (snoc (psU q) U) (dom q) hdω
  -- the ultrafilter of the last node
  have hNU : sqU κ E (W (snoc (psU q) U) (dom q)) = U := by
    rcases omega_cases hdω with h2 | ⟨m, hm, h2⟩
    · have h3 : ∀ t, t ∈ secT κ T (psK q) → t = ∅ := fun t ht => by
        obtain ⟨h3, -, h4⟩ := hT.dom_eq (mem_secT.1 ht).2
        rw [dom_psK, h2] at h3
        rw [← rst_dom_self h4, h3, rst_empty]
      refine SetModel.ext fun X => ?_
      rw [sqU_of_dom_empty (hN2.trans h2)]
      refine ⟨fun h4 => hUu.up _ _ hUs (fun t ht => h3 t ht ▸ h4.2) h4.1, fun h4 => ⟨hUu.sub X h4, ?_⟩⟩
      obtain ⟨t, ht⟩ := hUu.nonempty (hUu.inter _ _ hUs h4)
      exact h3 t (mem_inter.1 ht).1 ▸ (mem_inter.1 ht).2
    · rw [sqU_of_dom_succ hE (hN2.trans h2), hWa (h2 ▸ mem_succ.2 (.inr rfl)), prr_pr (hx.app_mem hm) (hix _), ← h2, hun, hixE hUσ]
  have hNi : ∀ i, i ∈ dom q → sqU κ E (rst (W (snoc (psU q) U) (dom q)) i) = pfst (pfst (app q i)) := fun i hi => by rw [hN4 i hi, hWi i hi]; exact (h1 i hi).2.2
  have hNN : W (snoc (psU q) U) (dom q) ∈ N₀ := hN₀.2 ⟨⟨hN1, fun k hk => by
    rw [hN2] at hk
    rcases mem_succ.1 hk with hk | rfl
    · have h2 := (hN₀.1 (h1 k hk).2.1).1
      have h3 := (hW (psU q) k (isOrd_omega.trans hk hdω)).2.1
      rw [hN4 k hk, hWi k hk]
      refine ⟨h2.2.secT_mem h2.1, fun j hj X hX => h2.2.coh h2.1 (by rwa [h3]) ?_⟩
      rwa [← hWi k hk, ← hN4 k hk, rst_rst ((hdO.mem hk).1 j hj)]
    · have h2 := rst_dom_self hN1
      rw [hN2] at h2
      rw [h2, hNU, hN3, ← hK]
      exact ⟨hUs, fun j hj X hX => hUc j hj X (by rwa [hNi j hj] at hX)⟩⟩, by rw [hN3, hN2]⟩
  have hν' : ∀ {w}, w ∈ N₀ → app (sqS κ T E) w = sqU κ E w := fun hw => app_sqS (hN₀.1 hw).1.1 (hN₀.1 hw).1.2
  obtain ⟨h2, h3⟩ := hπ _ hNN
  rw [hν' hNN, hNU] at h2
  have hp : opair (opair U (app x (dom q))) (opair (app g (dom q)) (app π (W (snoc (psU q) U) (dom q)))) ∈ Mvs κ l :=
    mem_Mvs.2 ⟨⟨hUu, hx.app_mem hdω⟩, hg.app_mem hdω, mem_jS.2 ⟨U, hUU, h2⟩⟩
  refine ⟨_, _, _, ⟨⟨hx.app_mem hdω, hg.app_mem hdω, h2⟩, ?_, fun m hm => ?_⟩, hG.2 ⟨snoc_mem_FinSeq hq hp, fun i hi => ?_⟩⟩
  · rw [hK, hA, hx.snoc_rst hdω, hg.snoc_rst hdω]; exact hxg _ (succ_mem_omega hdω)
  · have hmq : m ∈ dom q := hm ▸ mem_succ.2 (.inr rfl)
    have h4 := h3 m (by rwa [hN2])
    rw [hN4 m hmq, hν' hNN, hNU, hWi m hmq, hν' (h1 m hmq).2.1, (h1 m hmq).2.2, ← (h1 m hmq).1.2.2] at h4
    exact h4
  · rw [psU_snoc hq hp]
    rw [dom_snoc hq hp] at hi
    rcases mem_succ.1 hi with hi | rfl
    · rw [app_snoc_of_mem hqf hp hi, hWi i hi]; exact h1 i hi
    · rw [app_snoc_last hqf hp]
      simp only [pfst_opair, psnd_opair, and_self, true_and]
      exact ⟨hNN, hNU⟩

/-- For every real `d` let `σ(d)` be a countable set of ultrafilters that depends only on the degree of `d`. It is not possible that every ultrafilter on `FinSeq κ` is in `σ(d)` for all `d` in a
cone and that there is a set of positions with the property `ClsP` for each `σ(d)`: the canonical answers would give a tower with threads that has a descending sequence of represented ordinals. -/
theorem AD.not_forall_clsP (h : AD V) (hdc : DC V) (hκ : IsOrd κ) (hω : omega ⊆ κ) (hl : IsCard l) (hl0 : ∅ ∈ l) (h0 : opair ∅ ∅ ∈ T) {σ : V → V}
    (hσd : DT fun c : Fin 1 → V => σ (c 0)) (hinv : ∀ d d', Dg d d' → Dg d' d → σ d = σ d') (hcn : ∀ U, U ∈ Ults (FinSeq κ) → Cn Dg fun d => U ∈ σ d)
    (hG : ∀ d, d ∈ Rl V → ∃ G, G ⊆ FinSeq (Mvs κ l) ∧ ClsP κ T l (σ d) G) : False := by
  have hσd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => σ (f c) := fun hf => hσd.subst (t := fun _ => _) fun _ => hf
  have hD : IsDegree (Dg : V → V → Prop) := isDegree_Dg
  have hUl : ∀ {U}, IsUltOn (FinSeq κ) U → IsUlp (FinSeq κ) l U := fun hU => h.isUlp hU hl.1 (hdc _)
  have hκ0 : ∅ ∈ κ := hω _ empty_mem_omega
  have hO : ∅ ∈ jS (FinSeq κ) l (Ults (FinSeq κ)) := by
    have h1 := isUltOn_principal (empty_mem_FinSeq κ)
    have h2 : lam (FinSeq κ) (fun _ => ∅) ∈ funcs (FinSeq κ) l := mem_funcs.2 ((isFn_lam _).isFunc fun u hu => by rwa [app_lam hu])
    have h3 := (hUl h1).ur_mem_jO h2
    exact mem_jS.2 ⟨_, mem_Ults.2 h1, (isOrd_empty.mem_or_subset (hUl h1).isOrd_jO).resolve_right fun h4 => notMem_empty _ (h4 _ h3)⟩
  let R : V → V → V → V := fun d S m => run κ T l (bigG κ T l (σ d)) S m
  have hRd : DT fun c : Fin 3 → V => R (c 0) (c 1) (c 2) := by prove_def
  have hRd' : ∀ {n : ℕ} {f g k : (Fin n → V) → V}, DT f → DT g → DT k → DT fun c => R (f c) (g c) (k c) :=
    fun {_ f g k} hf hg hk => hRd.subst (t := ![f, g, k]) fun i => by fin_cases i <;> assumption
  have hRi : ∀ {d d'}, Dg d d' → Dg d' d → R d = R d' := fun h1 h2 => by simp only [R, hinv _ _ h1 h2]
  -- the tower
  have hm : ∀ {s X}, X ∈ sep (power (FinSeq κ)) (fun X => Cn Dg fun d => psA (R d s (dom s)) ∈ X) ↔ X ⊆ FinSeq κ ∧ Cn Dg fun d => psA (R d s (dom s)) ∈ X := fun {s X} => by
    rw [mem_sep, mem_power]
  obtain ⟨S, hS, hS1⟩ := exists_play (M := Ults (FinSeq κ)) (fun s => sep (power (FinSeq κ)) fun X => Cn Dg fun d => psA (R d s (dom s)) ∈ X) (by prove_def) fun s hs => by
    obtain ⟨hs1, hs2⟩ := mem_FinSeq_dom hs
    have h1 : ∀ d, psA (R d s (dom s)) ∈ FinSeq κ := fun d => psA_mem (run_mem hκ0 hO hs1 fun i hi => mem_Ults.1 (hs2.app_mem hi)).1
    refine mem_Ults.2 ⟨fun X hX => (hm.1 hX).1, fun X Y hX hXY hY => hm.2 ⟨hY, (hm.1 hX).2.mono fun _ _ h2 => hXY _ h2⟩, fun X Y hX hY => ?_, fun X hX => ?_, fun h2 => ?_⟩
    · exact hm.2 ⟨fun u hu => (hm.1 hX).1 u (mem_inter.1 hu).1, (Cn.and hD (hm.1 hX).2 (hm.1 hY).2).mono fun _ _ h2 => mem_inter.2 h2⟩
    · refine (Cn.dich h hD (P := fun d => psA (R d s (dom s)) ∈ X) fun d d' _ _ h2 h3 h4 => by rwa [← hRi h2 h3]).imp (fun h2 => hm.2 ⟨hX, h2⟩) fun h2 => hm.2 ⟨fun u hu => (mem_sdiff.1 hu).1, ?_⟩
      exact h2.mono fun d _ h3 => mem_sdiff.2 ⟨h1 d, h3⟩
    · obtain ⟨d, -, h3⟩ := Cn.exists hD (hm.1 h2).2
      exact notMem_empty _ h3
  have hSu : ∀ {m}, m ∈ (omega : V) → IsUltOn (FinSeq κ) (app S m) := fun hm => mem_Ults.1 (hS.app_mem hm)
  have hSi : ∀ {m}, m ∈ (omega : V) → ∀ i, i ∈ m → IsUltOn (FinSeq κ) (app S i) := fun hm i hi => hSu (isOrd_omega.trans hi hm)
  have hR1 : ∀ {d m}, m ∈ (omega : V) → R d S m ∈ FinSeq (Mvs κ l) ∧ dom (R d S m) = m := fun hm => run_mem hκ0 hO hm (hSi hm)
  have hR2 : ∀ {d m i}, m ∈ (omega : V) → i ∈ m → app (R d S m) i = ans κ T l (bigG κ T l (σ d)) (R d S i) (app S i) := fun hm hi => app_run hκ0 hO hm (hSi hm) hi
  have hSm : ∀ {m X}, m ∈ (omega : V) → (X ∈ app S m ↔ X ⊆ FinSeq κ ∧ Cn Dg fun d => psA (R d S m) ∈ X) := fun {m X} hm' => by
    have h1 : ∀ d, R d (rst S m) (dom (rst S m)) = R d S m := fun d => by
      rw [(hS.rst (mem_omega_subset hm')).dom_eq]
      exact run_congr hm' fun i hi => hS.app_rst (mem_omega_subset hm') hi
    rw [hS1 m hm', hm]
    simp only [h1]
  have hA1 : ∀ {d m k}, m ∈ (omega : V) → k ∈ m → rst (psA (R d S m)) k = psA (R d S k) := fun {d m k} hm hk => by
    have h1 := hR1 (d := d) hm
    rw [← psA_rst h1.1 (h1.2.symm ▸ (isOrd_of_mem_omega hm).1 k hk)]
    exact congrArg psA (run_rst hκ0 hO hm (hSi hm) hk)
  have hcoh : ∀ m, m ∈ (omega : V) → ∀ k, k ∈ m → ∀ X, X ∈ app S k → sep (FinSeq κ) (fun u => rst u k ∈ X) ∈ app S m := fun m hm k hk X hX =>
    (hSm hm).2 ⟨fun u hu => ((mem_sep).1 hu).1, ((hSm (isOrd_omega.trans hk hm)).1 hX).2.mono fun d _ h1 =>
      (mem_sep).2 ⟨psA_mem (hR1 hm).1, by rwa [hA1 hm hk]⟩⟩
  -- the numbers are constant on a cone
  obtain ⟨x, hx, hxc⟩ := h.cn_const_Rl hD (F := fun d => lam omega fun m => psnd (pfst (app (R d S (succ m)) m)))
    (.of_forall fun d _ => mem_Rl.2 ((isFn_lam _).isFunc fun m hm => by
      rw [app_lam hm, hR2 (succ_mem_omega hm) (mem_succ.2 (.inr rfl)), ans, pfst_opair, psnd_opair]; exact anK_mem)) fun d d' _ _ h1 h2 => by simp only [hRi h1 h2]
  have hK : ∀ {d m}, m ∈ (omega : V) → lam omega (fun m => psnd (pfst (app (R d S (succ m)) m))) = x → psK (R d S m) = rst x m := fun {d m} hm h1 => by
    have hmω := mem_omega_subset hm
    rw [psK, (hR1 hm).2]
    refine (isFn_lam _).ext ((mem_Rl.1 hx).rst hmω).isFn fun i hi => ?_
    rw [app_lam hi, (mem_Rl.1 hx).app_rst hmω hi, ← h1, app_lam (hmω i hi), hR2 hm hi, hR2 (succ_mem_omega (hmω i hi)) (mem_succ.2 (.inr rfl))]
  -- the runs stay in the sets of positions
  have hB : ∀ m, m ∈ (omega : V) → (Cn Dg fun d => R d S m ∈ bigG κ T l (σ d) ∧ opair (psK (R d S m)) (psA (R d S m)) ∈ T) →
      Cn Dg fun d => Lgl κ T l (R d S m) (app S m) (anK κ T l (bigG κ T l (σ d)) (R d S m) (app S m)) (anA κ T l (bigG κ T l (σ d)) (R d S m) (app S m))
        (anB κ T l (bigG κ T l (σ d)) (R d S m) (app S m)) ∧ R d S (succ m) ∈ bigG κ T l (σ d) := fun m hm h1 => by
    have h2 : secT κ T (rst x m) ∈ app S m := (hSm hm).2 ⟨fun u hu => (mem_secT.1 hu).1, (Cn.and hD h1 hxc).mono fun d _ h2 =>
      mem_secT.2 ⟨psA_mem (hR1 hm).1, by rw [← hK hm h2.2]; exact h2.1.2⟩⟩
    refine (Cn.and hD (Cn.and hD h1 hxc) (hcn _ (hS.app_mem hm))).mono fun d hd h3 => ?_
    have h4 := (clsP_bigG (hG d hd)).1.2 _ h3.1.1.1 (app S m) ⟨h3.2, by rw [hK hm h3.1.2]; exact h2, fun i hi X hX => by
      rw [(hR1 hm).2] at hi
      rw [hR2 hm hi, ans, pfst_opair, pfst_opair] at hX
      exact hcoh m hm i hi X hX⟩
    have h5 := ans_spec hκ (hUl (hSu hm)) h4
    refine ⟨h5.1, ?_⟩
    rw [show R d S (succ m) = _ from run_succ hm]
    exact h5.2
  have hB' : ∀ m, m ∈ (omega : V) → Cn Dg fun d => R d S m ∈ bigG κ T l (σ d) ∧ opair (psK (R d S m)) (psA (R d S m)) ∈ T := fun m hm =>
    omega_induction (P := fun m => Cn Dg fun d => R d S m ∈ bigG κ T l (σ d) ∧ opair (psK (R d S m)) (psA (R d S m)) ∈ T) (by prove_def)
      (.of_forall fun d hd => by
        have h1 : R d S ∅ = ∅ := run_empty
        rw [h1, psK, psA, lam_dom_empty, lam_dom_empty]
        exact ⟨(clsP_bigG (hG d hd)).1.1, h0⟩) (fun m hm ih => (hB m hm ih).mono fun d hd h1 => ⟨h1.2, by
        have h2 := ans_mem (T := T) (G := bigG κ T l (σ d)) (q := R d S m) hκ0 hO (hSu hm)
        rw [show R d S (succ m) = _ from run_succ hm, ans, psK_snoc (hR1 hm).1 h2, psA_snoc (hR1 hm).1 h2]
        exact h1.1.2.1⟩) hm
  have hCS : IsCohSeq κ S := ⟨fun m hm => ⟨hSu hm, (hSm hm).2 ⟨fun u hu => ((mem_sep).1 hu).1, .of_forall fun d _ =>
    (mem_sep).2 ⟨psA_mem (hR1 hm).1, (dom_psA _).trans (hR1 hm).2⟩⟩⟩, hcoh⟩
  -- the elements of `κ` of a run are a thread
  have hCC : CC S := hCS.cc_iff.2 fun B hB => by
    obtain ⟨d, -, h1⟩ := Cn.exists hD (Cn.all h hD (P := fun m d => psA (R d S m) ∈ app B m) fun m hm => ((hSm hm).1 (hB m hm)).2)
    have ht : IsFunc (lam omega fun m => pfst (psnd (app (R d S (succ m)) m))) omega κ := (isFn_lam _).isFunc fun m hm => by
      rw [app_lam hm, hR2 (succ_mem_omega hm) (mem_succ.2 (.inr rfl)), ans, psnd_opair, pfst_opair]; exact anA_mem hκ0
    refine ⟨_, ht, fun m hm => ?_⟩
    have hmω := mem_omega_subset hm
    rw [show rst (lam omega fun m => pfst (psnd (app (R d S (succ m)) m))) m = psA (R d S m) from ?_]
    · exact h1 m hm
    rw [psA, (hR1 hm).2]
    refine (ht.rst hmω).isFn.ext (isFn_lam _) fun i hi => ?_
    rw [app_lam hi, ht.app_rst hmω hi, app_lam (hmω i hi), hR2 hm hi, hR2 (succ_mem_omega (hmω i hi)) (mem_succ.2 (.inr rfl))]
  -- the ordinals of a run descend
  obtain ⟨d, -, h1⟩ := Cn.exists hD (Cn.all h hD (P := fun m d => Lgl κ T l (R d S m) (app S m) (anK κ T l (bigG κ T l (σ d)) (R d S m) (app S m))
    (anA κ T l (bigG κ T l (σ d)) (R d S m) (app S m)) (anB κ T l (bigG κ T l (σ d)) (R d S m) (app S m))) fun m hm => (hB m hm (hB' m hm)).mono fun _ _ h => h.1)
  refine hCS.not_descending (fun m hm => hUl (hSu hm)) (hdc _) hCC (a := lam omega fun m => psnd (psnd (app (R d S (succ m)) m))) fun m hm => ?_
  have hsm := succ_mem_omega hm
  have h2 := (h1 _ hsm).2.2 m (hR1 hsm).2
  rw [app_lam hm, app_lam hsm, hR2 (succ_mem_omega hsm) (mem_succ.2 (.inr rfl)), ans, psnd_opair, psnd_opair]
  rwa [show pfst (pfst (app (R d S (succ m)) m)) = app S m by rw [hR2 hsm (mem_succ.2 (.inr rfl)), ans, pfst_opair, pfst_opair]] at h2

end Positions

/-! ### Weak homogeneity -/

/-- The system whose only node is `∅` defines the empty set. -/
theorem exists_isSys_SS_empty (κ : V) : ∃ ν, IsSys κ ν ∧ ∀ z, z ∉ SS ν := by
  have h1 := isUltOn_principal (empty_mem_FinSeq κ)
  have hd : ∀ {s : V}, s ∈ dom (lam (upair ∅ ∅) fun _ => sep (power (FinSeq κ)) fun X => ∅ ∈ X) ↔ s = ∅ := fun {s} => by rw [(isFn_lam _).dom_eq, mem_upair, or_self]
  have hk : ∀ {s k : V}, s = ∅ → k ∉ dom s := fun h2 h3 => by rw [h2, dom_empty] at h3; exact notMem_empty _ h3
  refine ⟨lam (upair ∅ ∅) fun _ => sep (power (FinSeq κ)) fun X => ∅ ∈ X, ⟨⟨_, isFn_lam _, fun s hs => ?_⟩, hd.2 rfl, fun s k hs h2 => (hk (hd.1 hs) h2).elim, fun s hs => ?_,
    fun s hs k h2 => (hk (hd.1 hs) h2).elim⟩, fun z hz => ?_⟩
  · rw [mem_upair, or_self] at hs
    rw [hs]; exact empty_mem_FinSeq _
  · obtain rfl := hd.1 hs
    rw [app_lam (by simp)]
    exact ⟨h1, (mem_sep).2 ⟨mem_power.2 fun u hu => ((mem_sep).1 hu).1, (mem_sep).2 ⟨empty_mem_FinSeq κ, rfl⟩⟩⟩
  · obtain ⟨hz, h2, -⟩ := mem_SS.1 hz
    have h3 := succ_mem_omega (empty_mem_omega (V := V))
    have h4 := ((mem_Rl.1 hz).rst (mem_omega_subset h3)).dom_eq
    rw [hd.1 (h2 _ h3), dom_empty] at h4
    exact succ_ne_empty _ h4.symm

/-- **Trees on `ω × κ` are weakly homogeneous.** Under AD and dependent choice, let `κ ∈ Θ` be an infinite ordinal such that the set of the ultrafilters on `FinSeq κ` is an image of the reals.
For each tree `T` on `ω × κ` there is a system `ν` with support `κ` such that the projection of `T` consists of the reals `fd z` for `z` in the set of `ν`. -/
theorem AD.exists_sys_of_tree {θ : V} (h : AD V) (hdc : DC V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hω : omega ⊆ κ) (hI : IsImR (Ults (FinSeq κ))) (hT : IsTreeOn T κ) :
    ∃ ν, IsSys κ ν ∧ ∀ x, x ∈ proj T κ ↔ ∃ z, z ∈ SS ν ∧ fd z = x := by
  by_cases hp : ∃ x, x ∈ proj T κ
  swap
  · obtain ⟨ν, h1, h2⟩ := exists_isSys_SS_empty κ
    exact ⟨ν, h1, fun x => ⟨fun h3 => (hp ⟨x, h3⟩).elim, fun ⟨z, h3, _⟩ => (h2 z h3).elim⟩⟩
  obtain ⟨x₀, hx₀⟩ := hp
  have h0 : opair ∅ ∅ ∈ T := by
    obtain ⟨-, g, -, h1⟩ := mem_proj.1 hx₀
    have h2 := h1 ∅ empty_mem_omega
    rwa [rst_empty, rst_empty] at h2
  have hκO := hθ.isOrd.mem hκ
  obtain ⟨g, hg, hg1⟩ := hI
  obtain ⟨l, hl, hl1⟩ := exists_hartogs κ
  have hκl := (hl1 κ).2 ⟨hκO, .refl _⟩
  by_contra hcon
  have hE : ∀ d, d ∈ Rl V → IsFunc (lam omega fun e => app g (tvD d e)) omega (Ults (FinSeq κ)) := fun d hd => (isFn_lam _).isFunc fun e he => by
    rw [app_lam he]; exact hg.app_mem (tvD_mem hd he)
  refine h.not_forall_clsP hdc hκO hω hl (hl.1.trans (hω _ empty_mem_omega) hκl) h0 (σ := fun d => repl omega fun e => app g (tvD d e)) (by prove_def)
    (fun d d' h1 h2 => ?_) (fun U hU => ?_) fun d hd => ?_
  · have key : ∀ {d d'}, Dg d d' → repl omega (fun e => app g (tvD d e)) ⊆ repl omega fun e => app g (tvD d' e) := fun {d d'} h1 U hU => by
      obtain ⟨e, he, rfl⟩ := (mem_repl).1 hU
      obtain ⟨e', he', h2⟩ := Dg.trans ⟨e, he, rfl⟩ h1
      exact (mem_repl).2 ⟨e', he', by rw [h2]⟩
    exact SetModel.ext fun U => ⟨key h1 U, key h2 U⟩
  · obtain ⟨r, hr, rfl⟩ := hg1 U hU
    refine (cn_cone hr).mono fun d _ ⟨e, he, h1⟩ => (mem_repl).2 ⟨e, he, by rw [← h1]⟩
  · by_contra h1
    refine hcon ⟨sqS κ T (lam omega fun e => app g (tvD d e)), isSys_sqS hT h0 (hE d hd), fun x => ⟨fun hx => ?_, fun ⟨z, hz, h2⟩ => h2 ▸ fd_mem_proj hT h0 (hE d hd) hz⟩⟩
    by_contra h2
    push Not at h2
    refine h1 (h.exists_clsP hθ hκ hω hl hκl (hdc _) hT (hE d hd) (fun U => ?_) hx h2)
    rw [mem_repl]
    exact exists_congr fun e => and_congr_right fun he => by rw [app_lam he, eq_comm]

/-! ### Homogeneous trees -/

/-- `S` is a homogeneous tree on `ω × ρ`: the total system `ν` with support `ρ` consists of ultrafilters that are closed under intersections of fewer than `l` sets and contain the sections of `S`,
and it defines the projection of `S`. -/
structure IsHomTr (l ρ S ν : V) : Prop where
  tree : IsTreeOn S ρ
  sys : IsSys ρ ν
  total : dom ν = FinSeq omega
  large : ∀ s, s ∈ FinSeq (omega : V) → secT ρ S s ∈ app ν s
  complete : ∀ s, s ∈ FinSeq (omega : V) → ∀ I F, SizeLt I l → (∀ i, i ∈ I → app F i ∈ app ν s) → sep (FinSeq ρ) (fun a => ∀ i, i ∈ I → a ∈ app F i) ∈ app ν s
  proj_eq : proj S ρ = SS ν

section Homogeneous

variable {θ l U Z D ν μ Y : V}

/-- Every ordinal below `l` is below the ordinal that is represented by the constant function with this value. -/
theorem IsUlp.subset_jO (h : IsUlp Z l U) : l ⊆ jO Z l U := fun α hα => by
  have hc : ∀ {α}, α ∈ l → lam Z (fun _ => α) ∈ funcs Z l := fun hα => mem_funcs.2 ((isFn_lam _).isFunc fun u hu => by rwa [app_lam hu])
  have h1 : α ∈ l → α ⊆ ur Z l U (lam Z fun _ => α) := IsOrd.induction (P := fun α => α ∈ l → α ⊆ ur Z l U (lam Z fun _ => α)) (fun α _ ih hα β hβ => by
    have hβl := h.ord.trans hβ hα
    have h2 : ur Z l U (lam Z fun _ => β) ∈ ur Z l U (lam Z fun _ => α) := (h.ur_mem_iff (hc hβl) (hc hα)).2 (h.ult.sep_of h.ult.top_mem (by prove_def) fun u hu => by
      rwa [app_lam hu, app_lam hu])
    exact (h.ord.mem hβl).mem_of_subset_of_mem (h.isOrd_ur (hc hα)) (ih β hβ hβl) h2) (h.ord.mem hα) (by prove_def)
  exact (h.ord.mem hα).mem_of_subset_of_mem h.isOrd_jO (h1 hα) (h.ur_mem_jO (hc hα))

/-- **Homogeneous trees for complements of projections.** Let the system `ν` with support `κ` have its values in a set of ultrafilters that is an image of the reals, and let `D` be a tree of pairs
of finite sequences. The set of the reals `x` for which there is no `y` in the set of `ν` with `(x, y)` in the closed relation of `D` is the projection of a homogeneous tree on an ordinal below `Θ`,
with ultrafilters that are closed under intersections of `μ` sets, for any `μ < Θ`. -/
theorem AD.exists_isHomTr (h : AD V) (hdc : DC V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hω : omega ⊆ κ) (hν : IsSys κ ν) (hY : IsImR Y) (hνY : ∀ u, u ∈ dom ν → app ν u ∈ Y)
    (hYU : ∀ U, U ∈ Y → IsUltOn (FinSeq κ) U) (hD : IsPairTree D) (hμ : μ ∈ θ) :
    ∃ l ρ S ν', (l ∈ θ ∧ μ ∈ l ∧ ρ ∈ θ ∧ omega ⊆ ρ) ∧ IsHomTr l ρ S ν' ∧ SS ν' = nexR D (SS ν) := by
  obtain ⟨l, hl, hm, hpc, -⟩ := h.exists_isPC hθ (hθ.isOrd.union_mem hκ hμ)
  have hκO := hθ.isOrd.mem hκ
  have hlO := hpc.smallCard.isOrd
  have hκl : κ ∈ l := hκO.mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inl hz)) hm
  have hμl : μ ∈ l := (hθ.isOrd.mem hμ).mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inr hz)) hm
  have hN := h.nexHyp hdc hpc hν hω hκl hνY
  have hul : ∀ U, U ∈ Y → IsUlp (FinSeq κ) l U := fun U hU => h.isUlp (hYU U hU) hlO (hdc _)
  have h0 : (∅ : V) ∈ l := hlO.trans empty_mem_omega hpc.2.1
  refine ⟨l, jS (FinSeq κ) l Y, ms κ l (jS (FinSeq κ) l Y) D ν, nex κ l (jS (FinSeq κ) l Y) D ν, ⟨hl, hμl, jS_mem_theta hθ hY (h.isImR_funcs_FinSeq hθ hκ hl ⟨_, h0⟩) hul, fun z hz => ?_⟩, ?_, ?_⟩
  · obtain ⟨U, hU⟩ := hY.nonempty
    exact mem_jS.2 ⟨U, hU, (hul U hU).subset_jO z (hlO.trans hz hpc.2.1)⟩
  · exact ⟨hN.isTreeOn_ms, hN.isSys, dom_nex, fun s hs => hN.ms_mem hs, fun s hs I F hI hF => hN.complete hs hI (by prove_def) hF, by
      rw [h.proj_ms hdc hθ hκ hN hD, h.SS_nex hdc hθ hκ hN hD]⟩
  · exact h.SS_nex hdc hθ hκ hN hD

theorem isPairTree_fdT : IsPairTree (fdT (V := V)) := fun s w hsw k hk => by
  obtain ⟨hw, rfl⟩ := opair_mem_fdT.1 hsw
  exact opair_mem_fdT.2 ⟨(rst_mem_FinSeq hw (mem_succ.2 (.inl hk))).1, (fds_rst_seq hw ((isOrd_of_mem_omega (mem_FinSeq_dom hw).1).1 k hk)).symm⟩

/-- **The complement of the projection of a tree on `ω × κ` is the projection of a homogeneous tree** on an ordinal below `Θ`, under AD and dependent choice, if the ultrafilters on `FinSeq κ` form an
image of the reals. The ultrafilters are closed under intersections of `μ` sets, for any given `μ < Θ`. -/
theorem AD.exists_isHomTr_compl (h : AD V) (hdc : DC V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hω : omega ⊆ κ) (hI : IsImR (Ults (FinSeq κ))) (hT : IsTreeOn T κ) (hμ : μ ∈ θ) :
    ∃ l ρ S ν, (l ∈ θ ∧ μ ∈ l ∧ ρ ∈ θ ∧ omega ⊆ ρ) ∧ IsHomTr l ρ S ν ∧ SS ν = Rl V \ proj T κ := by
  obtain ⟨ν, hν, h1⟩ := h.exists_sys_of_tree hdc hθ hκ hω hI hT
  obtain ⟨l, ρ, S, ν', h2, h3, h4⟩ := h.exists_isHomTr hdc hθ hκ hω hν hI (fun u hu => mem_Ults.2 (hν.ult u hu).1) (fun U hU => mem_Ults.1 hU) isPairTree_fdT hμ
  refine ⟨l, ρ, S, ν', h2, h3, h4.trans (SetModel.ext fun x => ?_)⟩
  rw [mem_nexR, mem_sdiff, h1]
  refine and_congr_right fun hx => not_congr (exists_congr fun z => and_congr_right fun hz => ?_)
  exact forall_mem_fdT_iff hx (mem_SS.1 hz).1

/-- **The projection of a tree on `ω × κ` is the projection of a homogeneous tree** on an ordinal below `Θ`, under the same hypotheses. -/
theorem AD.exists_isHomTr_proj (h : AD V) (hdc : DC V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hω : omega ⊆ κ) (hI : IsImR (Ults (FinSeq κ))) (hT : IsTreeOn T κ) (hμ : μ ∈ θ) :
    ∃ l ρ S ν, (l ∈ θ ∧ μ ∈ l ∧ ρ ∈ θ ∧ omega ⊆ ρ) ∧ IsHomTr l ρ S ν ∧ SS ν = proj T κ := by
  obtain ⟨l₀, ρ, S₀, ν, ⟨-, -, hρ, hρω⟩, hh, h1⟩ := h.exists_isHomTr_compl hdc hθ hκ hω hI hT hμ
  have hm : ∀ {s u : V}, opair s u ∈ sep (prod (FinSeq omega) (FinSeq omega)) (fun p => pfst p = psnd p) ↔ (s ∈ FinSeq (omega : V) ∧ u ∈ FinSeq (omega : V)) ∧ s = u := fun {s u} => by
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  obtain ⟨l, ρ', S, ν', h2, h3, h4⟩ := h.exists_isHomTr (Y := repl (FinSeq omega) (app ν)) (D := sep (prod (FinSeq omega) (FinSeq omega)) fun p => pfst p = psnd p) hdc hθ hρ hρω hh.sys
    (isImR_omega.FinSeq.image (F := app ν) (fun s hs => (mem_repl).2 ⟨s, hs, rfl⟩) fun U hU => by
      obtain ⟨s, hs, rfl⟩ := (mem_repl).1 hU
      exact ⟨s, hs, rfl⟩)
    (fun u hu => (mem_repl).2 ⟨u, hh.total ▸ hu, rfl⟩) (fun U hU => by
      obtain ⟨s, hs, rfl⟩ := (mem_repl).1 hU
      exact (hh.sys.ult s (hh.total.symm ▸ hs)).1) (fun s u hsu k hk => by
      obtain ⟨⟨h5, -⟩, rfl⟩ := hm.1 hsu
      have h6 := (rst_mem_FinSeq h5 (mem_succ.2 (.inl hk))).1
      exact hm.2 ⟨⟨h6, h6⟩, rfl⟩) hμ
  refine ⟨l, ρ', S, ν', h2, h3, h4.trans (SetModel.ext fun x => ?_)⟩
  rw [mem_nexR, h1]
  constructor
  · rintro ⟨hx, h5⟩
    by_contra h6
    exact h5 ⟨x, mem_sdiff.2 ⟨hx, h6⟩, fun m hm' => hm.2 ⟨⟨(mem_Rl.1 hx).rst_mem_FinSeq hm', (mem_Rl.1 hx).rst_mem_FinSeq hm'⟩, rfl⟩⟩
  · intro hx
    refine ⟨mem_Rl.2 (mem_proj.1 hx).1, fun ⟨y, hy, h5⟩ => ?_⟩
    obtain ⟨hy, h6⟩ := mem_sdiff.1 hy
    refine h6 ?_
    rwa [← (mem_proj.1 hx).1.eq_of_rst (mem_Rl.1 hy) fun m hm' => (hm.1 (h5 m hm')).2]

variable {𝒟 : V → Prop}

/-- **Homogeneous trees for projections of trees on normed ordinals.** Let `𝒟` be a good class and `κ` a `𝒟`-normed ordinal. Under AD and dependent choice, the projection of a tree on `ω × κ` and its
complement are projections of homogeneous trees on ordinals below `Θ`, with ultrafilters that are closed under intersections of `μ` sets, for any given `μ < Θ`. -/
theorem AD.exists_isHomTr_of_isNormed (h : AD V) (hdc : DC V) (h𝒟 : IsGood 𝒟) (hκ : IsNormed 𝒟 κ) (hθ : IsTheta θ) (hT : IsTreeOn T κ) (hμ : μ ∈ θ) :
    (∃ l ρ S ν, (l ∈ θ ∧ μ ∈ l ∧ ρ ∈ θ ∧ omega ⊆ ρ) ∧ IsHomTr l ρ S ν ∧ SS ν = proj T κ) ∧
      ∃ l ρ S ν, (l ∈ θ ∧ μ ∈ l ∧ ρ ∈ θ ∧ omega ⊆ ρ) ∧ IsHomTr l ρ S ν ∧ SS ν = Rl V \ proj T κ :=
  have hκθ := hθ.mem_of_isImR hκ.isOrd hκ.isImR
  have hI := h.isImR_ult_FinSeq h𝒟 hκ
  ⟨h.exists_isHomTr_proj hdc hθ hκθ hκ.1 hI hT hμ, h.exists_isHomTr_compl hdc hθ hκθ hκ.1 hI hT hμ⟩

end Homogeneous

end SetModel
