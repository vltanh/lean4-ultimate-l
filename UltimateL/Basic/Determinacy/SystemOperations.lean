module

public import UltimateL.Basic.Determinacy.WeakHomogeneity
public import UltimateL.Basic.Determinacy.ScaleUniformization

/-!
# Real formulas act on homogeneity systems

Let `κ` be an infinite ordinal below `Θ` such that the ultrafilters on `FinSeq κ` form an image of the reals. For each real formula `φ` this file defines an operation that sends a homogeneity system
`ν` with support `κ` to a system for the set of the reals `y` such that `φ` holds at the sections of `y`, with the predicate for the set of the reals `fd z`, `z ∈ SS ν`.

* `Cl`: names for closed relations `R(x, y)` between reals, and `Cl.rel`, `Cl.tree` the relation and its tree. `Cl.closed`, `Cl.forall_mem_tree_iff`: the relations are closed, so the relation is
  given by its tree.
* `Op`: names for operations on sets of reals: the given set, the set of all reals, two sets side by side, and "there is no `y` in the set with `R(x, y)`". `a.sem B` is the value of the operation at
  `B`. `Op.compl`, `Op.inter`: complements and intersections.
* `RF.pos`, `RF.neg`: the operations for a real formula and for its negation. `RF.mem_sem`: they give the set of the reals `y` such that the formula holds, or fails, at the sections of `y`.
* `a.su κ`, `a.Ys κ`, `a.ev κ ν`: the support, a set of ultrafilters, and the system that the operation `a` gives for the system `ν`. `AD.op_spec`: under AD and DC the support is below `Θ`, the
  ultrafilters form an image of the reals, and `a.ev κ ν` is a system with these data.
* `AD.SS_ev`: the set of the system `a.ev κ ν` is `a.sem (SS ν)`. `AD.mem_SS_pos`, `AD.mem_SS_neg`: the case of a real formula.
* `AD.ev_local`: the value of `a.ev κ ν` at a node depends only on the values of `ν` at finitely many nodes.

All sets are defined by the same formulas in all models of ZF.

## References

* J. R. Steel, *The derived model theorem*, Logic Colloquium 2006, Section 7.
* P. B. Larson, *Extensions of the axiom of determinacy*, Chapter 13.
-/

@[expose] public section

namespace SetModel

universe u

/-! ### Closed relations between reals -/

/-- Names for closed relations `R(x, y)` between reals. -/
inductive Cl : Type
  /-- `x = y`. -/
  | eq
  /-- `x` is the real of the first components of `y`. -/
  | fd
  /-- `y` is the odd half of `x`. -/
  | odd
  /-- `x` is the odd half of `y`. -/
  | half
  /-- `y` is the section `i` of `x`. -/
  | sec (i : ℕ)
  /-- The sections `i < n` of `x` and `y` are equal. -/
  | init (n : ℕ)
  /-- `x = y`, and the sections `j` and `k` of `x` are the even and the odd half of the section `i`. -/
  | atJn (i j k : ℕ)
  /-- `x = y`, and the section `i` of `x` is the section of the section `j` whose number is the first digit of the section `k`. -/
  | atSec (i j k : ℕ)
  /-- `x = y`, and the value of the section `i` of `x` at the first digit of the section `j` is the first digit of the section `k`. -/
  | atVal (i j k : ℕ)
  /-- `x = y`, and the first digit of the section `j` of `x` is the successor of the first digit of the section `i`. -/
  | atSuc (i j : ℕ)

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The closed relation with the name `R`. -/
def Cl.rel : Cl → V → V → Prop
  | .eq, x, y => x = y
  | .fd, x, y => SetModel.fd y = x
  | .odd, x, y => y = SetModel.odd x
  | .half, x, y => SetModel.odd y = x
  | .sec i, x, y => y = sc x (num i)
  | .init n, x, y => ∀ i, i ∈ (num n : V) → sc y i = sc x i
  | .atJn i j k, x, y => x = y ∧ evn (sc x (num i)) = sc x (num j) ∧ SetModel.odd (sc x (num i)) = sc x (num k)
  | .atSec i j k, x, y => x = y ∧ sc x (num i) = sc (sc x (num j)) (app (sc x (num k)) ∅)
  | .atVal i j k, x, y => x = y ∧ app (sc x (num i)) (app (sc x (num j)) ∅) = app (sc x (num k)) ∅
  | .atSuc i j, x, y => x = y ∧ app (sc x (num j)) ∅ = succ (app (sc x (num i)) ∅)

@[defn] protected theorem DP.clRel (R : Cl) {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => R.rel (f c) (g c) := by
  cases R <;> simp only [Cl.rel] <;> prove_def

/-- The tree of the pairs `(x ↾ m, y ↾ m)` for the reals `x`, `y` in the relation `R`. -/
noncomputable def Cl.tree (R : Cl) : V := sep (prod (FinSeq omega) (FinSeq omega)) fun p => ∃ x y m, x ∈ Rl V ∧ y ∈ Rl V ∧ m ∈ (omega : V) ∧ R.rel x y ∧ p = opair (rst x m) (rst y m)

@[defn] protected theorem DT.clTree (R : Cl) : DT fun _ : Fin n → V => R.tree (V := V) := .const _

end Defs

section Uniform

variable {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.clRel (R : Cl) (hf : UT f) (hg : UT g) : UP fun A c => R.rel (f A c) (g A c) := by
  cases R <;> simp only [Cl.rel] <;> prove_up

@[defnu] protected theorem UT.clTree (R : Cl) : UT fun A (_ : Fin n → A) => R.tree (V := A) := by unfold SetModel.Cl.tree; prove_up

end Uniform

section Closed

variable {V : Type u} [L.Structure V] [IsZF V] {P Q : V → Prop} {F G : V → V} {v x y k B : V}

/-- The property `P` of reals is closed: a real without the property has a neighborhood of reals without the property. -/
def ClsdP (P : V → Prop) : Prop := ∀ v, v ∈ Rl V → ¬ P v → Nbd v fun w => ¬ P w

theorem ClsdP.and (h : ClsdP P) (h' : ClsdP Q) : ClsdP fun v => P v ∧ Q v := fun v hv hn => by
  by_cases h1 : P v
  · exact (h' v hv fun h2 => hn ⟨h1, h2⟩).mono fun _ _ h3 h4 => h3 h4.2
  · exact (h v hv h1).mono fun _ _ h3 h4 => h3 h4.1

theorem ClsdP.all {ι : Sort*} {P : ι → V → Prop} (h : ∀ i, ClsdP (P i)) : ClsdP fun v => ∀ i, P i v := fun v hv hn => by
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  exact (h i v hv hi).mono fun _ _ h3 h4 => h3 (h4 i)

/-- Two locally constant functions are equal on a closed set. -/
theorem ClsdP.eq_digit (hF : ∀ v, v ∈ Rl V → Nbd v fun w => F w = F v) (hG : ∀ v, v ∈ Rl V → Nbd v fun w => G w = G v) : ClsdP fun v => F v = G v :=
  fun v hv hn => ((hF v hv).and (hG v hv)).mono fun _ _ h2 h3 => hn (h2.1.symm.trans (h3.trans h2.2))

/-- The digits of a continuous function are locally constant. -/
theorem nbd_digit (hF : IsCts (lam (Rl V) F)) (hv : v ∈ Rl V) (hk : k ∈ (omega : V)) (hF' : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    Nbd v fun w => app (F w) k = app (F v) k := (hF.nbd hv hk).mono fun w hw h => by rwa [app_lam hw, app_lam hv] at h

/-- Two continuous functions are equal on a closed set. -/
theorem ClsdP.eq (hF : IsCts (lam (Rl V) F)) (hG : IsCts (lam (Rl V) G)) (hF' : DT fun c : Fin 1 → V => F (c 0) := by prove_def)
    (hG' : DT fun c : Fin 1 → V => G (c 0) := by prove_def) : ClsdP fun v => F v = G v := fun v hv hn => by
  have h1 := hF.1.app_mem hv
  have h2 := hG.1.app_mem hv
  rw [app_lam hv] at h1 h2
  obtain ⟨k, hk, h3⟩ : ∃ k, k ∈ (omega : V) ∧ app (F v) k ≠ app (G v) k := by
    by_contra hcon
    exact hn (Rl_ext h1 h2 fun k hk => by_contra fun h3 => hcon ⟨k, hk, h3⟩)
  exact ((nbd_digit hF hv hk).and (nbd_digit hG hv hk)).mono fun w _ h4 h5 => h3 (by rw [← h4.1, h5, h4.2])

theorem isCts_comp (hF : IsCts (lam (Rl V) F)) (hG : IsCts (lam (Rl V) G)) (hF' : DT fun c : Fin 1 → V => F (c 0) := by prove_def)
    (hG' : DT fun c : Fin 1 → V => G (c 0) := by prove_def) : IsCts (lam (Rl V) fun v => F (G v)) := by
  have hF'' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF'.subst (t := fun _ => _) fun _ => hf
  have h := hF.comp hG
  rwa [lam_congr (F' := fun v => F (G v)) fun v hv => by
    have h1 := hG.1.app_mem hv
    rw [app_lam hv] at h1 ⊢
    exact app_lam h1] at h

theorem isCts_fd : IsCts (lam (Rl V) fun x => fd x) := isCts_of_digits (fun x _ => fd_mem x) fun x hx k hk =>
  ⟨succ k, succ_mem_omega hk, fun y hy h => by rw [fd, app_lam hk, fd, app_lam hk, app_eq_of_rst hx hy hk h]⟩

/-- The section of a continuous function is continuous. -/
theorem isCts_sc_num (hF : IsCts (lam (Rl V) F)) (i : ℕ) (hF' : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsCts (lam (Rl V) fun x => sc (F x) (num i)) :=
  isCts_comp (F := fun x => sc x (num i)) (isCts_row (num_mem_omega i)) hF

/-- **The relations with names are closed.** -/
theorem Cl.closed (R : Cl) : ClsdP fun w : V => R.rel (evn w) (SetModel.odd w) := by
  have he := isCts_evn (V := V)
  have ho := isCts_odd (V := V)
  have hs := fun i => isCts_sc_num (V := V) he i
  have hd := fun (i : ℕ) (v : V) (hv : v ∈ Rl V) => nbd_digit (hs i) hv empty_mem_omega
  cases R with
  | eq => exact .eq he ho
  | fd => exact .eq (isCts_comp isCts_fd ho) he
  | odd => exact .eq ho (isCts_comp ho he)
  | half => exact .eq (isCts_comp ho ho) he
  | sec i => exact .eq ho (hs i)
  | init n =>
    refine .all fun i => .all fun hi => ?_
    obtain ⟨j, rfl⟩ := mem_num_iff.1 hi
    exact .eq (isCts_sc_num ho j) (hs j)
  | atJn i j k => exact (ClsdP.eq he ho).and ((ClsdP.eq (isCts_comp he (hs i)) (hs j)).and (ClsdP.eq (isCts_comp ho (hs i)) (hs k)))
  | atSec i j k =>
    refine (ClsdP.eq he ho).and (ClsdP.eq (hs i) ?_)
    have h1 := isCts_sc (hs j) (hs k)
    rwa [lam_congr (F' := fun v => sc (sc (evn v) (num j)) (app (sc (evn v) (num k)) ∅)) fun v hv => by rw [app_lam hv, app_lam hv]] at h1
  | atVal i j k =>
    refine (ClsdP.eq he ho).and (ClsdP.eq_digit (fun v hv => ?_) (hd k))
    refine ((hd j v hv).and (nbd_digit (hs i) hv (tg_mem (sc_mem (evn_mem hv) (num_mem_omega j))))).mono fun w _ h => ?_
    rw [h.1]; exact h.2
  | atSuc i j => exact (ClsdP.eq he ho).and (ClsdP.eq_digit (hd j) fun v hv => (hd i v hv).mono fun w _ h => by rw [h])

theorem Cl.opair_mem_tree {R : Cl} {s t : V} : opair s t ∈ R.tree (V := V) ↔ ∃ x y m, x ∈ Rl V ∧ y ∈ Rl V ∧ m ∈ (omega : V) ∧ R.rel x y ∧ s = rst x m ∧ t = rst y m := by
  rw [Cl.tree, mem_sep, opair_mem_prod]
  constructor
  · rintro ⟨-, x, y, m, hx, hy, hm, h1, h2⟩
    exact ⟨x, y, m, hx, hy, hm, h1, opair_inj.1 h2⟩
  · rintro ⟨x, y, m, hx, hy, hm, h1, rfl, rfl⟩
    exact ⟨⟨(mem_Rl.1 hx).rst_mem_FinSeq hm, (mem_Rl.1 hy).rst_mem_FinSeq hm⟩, x, y, m, hx, hy, hm, h1, rfl⟩

theorem Cl.isPairTree_tree (R : Cl) : IsPairTree (R.tree (V := V)) := fun s u h k hk => by
  obtain ⟨x, y, m, hx, hy, hm, h1, rfl, rfl⟩ := Cl.opair_mem_tree.1 h
  rw [((mem_Rl.1 hy).rst (mem_omega_subset hm)).dom_eq] at hk
  have h2 := (isOrd_of_mem_omega hm).1 k hk
  rw [rst_rst h2, rst_rst h2]
  exact Cl.opair_mem_tree.2 ⟨x, y, k, hx, hy, mem_omega_subset hm k hk, h1, rfl, rfl⟩

/-- The closed relation of the tree of `R` is `R`. -/
theorem Cl.forall_mem_tree_iff {R : Cl} (hx : x ∈ Rl V) (hy : y ∈ Rl V) : (∀ m, m ∈ (omega : V) → opair (rst x m) (rst y m) ∈ R.tree (V := V)) ↔ R.rel x y := by
  refine ⟨fun h => by_contra fun h1 => ?_, fun h m hm => Cl.opair_mem_tree.2 ⟨x, y, m, hx, hy, hm, h, rfl, rfl⟩⟩
  have hw := jn_mem hx hy
  obtain ⟨m, hm, h2⟩ := R.closed (jn x y) hw (by beta_reduce; rwa [evn_jn hx hy, odd_jn hx hy])
  obtain ⟨x', y', j, hx', hy', hj, h3, h4, h5⟩ := Cl.opair_mem_tree.1 (h m hm)
  have hjm : m = j := by
    have h6 := congrArg dom h4
    rwa [((mem_Rl.1 hx).rst (mem_omega_subset hm)).dom_eq, ((mem_Rl.1 hx').rst (mem_omega_subset hj)).dom_eq] at h6
  subst hjm
  have hms := mem_omega_subset hm
  have hd : ∀ {z z' i}, z ∈ Rl V → z' ∈ Rl V → rst z m = rst z' m → i ∈ m → app z' i = app z i := fun hz hz' h6 hi => by
    rw [← (mem_Rl.1 hz').app_rst hms hi, ← h6, (mem_Rl.1 hz).app_rst hms hi]
  have hw' := jn_mem hx' hy'
  refine h2 (jn x' y') hw' (((mem_Rl.1 hw').rst hms).ext ((mem_Rl.1 hw).rst hms) fun i hi => ?_) (by beta_reduce; rwa [evn_jn hx' hy', odd_jn hx' hy'])
  rw [(mem_Rl.1 hw').app_rst hms hi, (mem_Rl.1 hw).app_rst hms hi]
  have hmO := isOrd_of_mem_omega hm
  obtain ⟨a, ha, h6 | h6⟩ := dbl_cases (hms i hi)
  · rw [h6, app_jn_dbl hx' hy' ha, app_jn_dbl hx hy ha]
    exact hd hx hx' h4 ((isOrd_of_mem_omega ha).mem_of_subset_of_mem hmO (subset_dbl ha) (h6 ▸ hi))
  · rw [h6, app_jn_succ_dbl hx' hy' ha, app_jn_succ_dbl hx hy ha]
    exact hd hy hy' h5 ((isOrd_of_mem_omega ha).mem_of_subset_of_mem hmO (Subset.trans (subset_dbl ha) fun z hz => mem_succ.2 (.inl hz)) (h6 ▸ hi))

theorem mem_nexR_tree {R : Cl} (hB : B ⊆ Rl V) : x ∈ nexR R.tree B ↔ x ∈ Rl V ∧ ¬ ∃ y, y ∈ B ∧ R.rel x y := by
  rw [mem_nexR]
  exact and_congr_right fun hx => not_congr (exists_congr fun y => and_congr_right fun hy => Cl.forall_mem_tree_iff hx (hB y hy))

end Closed

/-! ### Operations on sets of reals -/

/-- Names for operations on sets of reals. -/
inductive Op : Type
  /-- The given set. -/
  | base
  /-- The set of all reals. -/
  | full
  /-- The reals in the first set that begin with `0`, and the reals in the second set that do not. -/
  | glue (a b : Op)
  /-- The reals `x` for which there is no `y` in the set with `R(x, y)`. -/
  | nex (R : Cl) (a : Op)

/-- The complement of the set. -/
def Op.compl (a : Op) : Op := .nex .eq a

/-- The intersection of the sets: the reals `x` that are not the odd half of a real `z`, where `z` begins with `0` and `x` is not in the first set, or `z` does not begin with `0` and `x` is not
in the second set. -/
def Op.inter (a b : Op) : Op := .nex .half (.glue (.nex .odd a) (.nex .odd b))

mutual

/-- The operation that gives the set of the reals `y` whose sections satisfy the formula. -/
def RF.pos : ∀ {n : ℕ}, RF n → Op
  | _, .falsum => .compl .full
  | _, .mem i => .nex (.sec i) (.nex .fd .base)
  | _, .jn i j k => .compl (.nex (.atJn i j k) .full)
  | _, .sec i j k => .compl (.nex (.atSec i j k) .full)
  | _, .val i j k => .compl (.nex (.atVal i j k) .full)
  | _, .suc i j => .compl (.nex (.atSuc i j) .full)
  | _, .imp φ χ => .compl (.inter φ.pos χ.neg)
  | n, .all χ => .nex (.init n) χ.neg

/-- The operation that gives the set of the reals `y` whose sections do not satisfy the formula. -/
def RF.neg : ∀ {n : ℕ}, RF n → Op
  | _, .falsum => .full
  | _, .mem i => .compl (.nex (.sec i) (.nex .fd .base))
  | _, .jn i j k => .nex (.atJn i j k) .full
  | _, .sec i j k => .nex (.atSec i j k) .full
  | _, .val i j k => .nex (.atVal i j k) .full
  | _, .suc i j => .nex (.atSuc i j) .full
  | _, .imp φ χ => .inter φ.pos χ.neg
  | n, .all χ => .compl (.nex (.init n) χ.neg)

end

section Semantics

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The set of the reals that the operation gives for the set `B`. -/
noncomputable def Op.sem (B : V) : Op → V
  | .base => B
  | .full => Rl V
  | .glue a b => sep (Rl V) fun y => (app y ∅ = ∅ ∧ y ∈ a.sem B) ∨ (app y ∅ ≠ ∅ ∧ y ∈ b.sem B)
  | .nex R a => sep (Rl V) fun x => ¬ ∃ y, y ∈ a.sem B ∧ R.rel x y

@[defn] protected theorem DT.opSem (a : Op) : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => a.sem (f c) := by
  induction a with
  | base => exact id
  | full => exact fun _ => .const _
  | glue a b iha ihb => intro n f hf; simp only [Op.sem]; prove_def
  | nex R a ih => intro n f hf; simp only [Op.sem]; prove_def

variable {x y z B : V} {R : Cl} {a b : Op}

theorem Op.mem_sem_glue : y ∈ (Op.glue a b).sem B ↔ y ∈ Rl V ∧ ((app y ∅ = ∅ ∧ y ∈ a.sem B) ∨ (app y ∅ ≠ ∅ ∧ y ∈ b.sem B)) := by rw [Op.sem, mem_sep]

theorem Op.mem_sem_nex : x ∈ (Op.nex R a).sem B ↔ x ∈ Rl V ∧ ¬ ∃ y, y ∈ a.sem B ∧ R.rel x y := by rw [Op.sem, mem_sep]

theorem Op.sem_subset (hB : B ⊆ Rl V) : ∀ a : Op, a.sem B ⊆ Rl V
  | .base => hB
  | .full => Subset.refl _
  | .glue _ _ => fun _ hy => (Op.mem_sem_glue.1 hy).1
  | .nex _ _ => fun _ hy => (Op.mem_sem_nex.1 hy).1

theorem Op.mem_sem_compl : x ∈ a.compl.sem B ↔ x ∈ Rl V ∧ x ∉ a.sem B := by
  rw [Op.compl, Op.mem_sem_nex]
  exact and_congr_right fun _ => not_congr ⟨fun ⟨y, hy, h⟩ => (show x = y from h) ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem Op.mem_sem_inter : x ∈ (a.inter b).sem B ↔ x ∈ Rl V ∧ x ∈ a.sem B ∧ x ∈ b.sem B := by
  have h1 : ∀ {c : Op} {z}, z ∈ (Op.nex .odd c).sem B ↔ z ∈ Rl V ∧ SetModel.odd z ∉ c.sem B := fun {c z} => by
    rw [Op.mem_sem_nex]
    exact and_congr_right fun _ => not_congr ⟨fun ⟨y, hy, h⟩ => (show y = SetModel.odd z from h) ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  rw [Op.inter, Op.mem_sem_nex]
  refine and_congr_right fun hx => ⟨fun h => ?_, fun ⟨h2, h3⟩ ⟨z, hz, h4⟩ => ?_⟩
  · have h0 := empty_mem_omega (V := V)
    have h0' := succ_mem_omega h0
    constructor
    · by_contra h2
      refine h ⟨mk ∅ x, Op.mem_sem_glue.2 ⟨mk_mem h0 hx, .inl ⟨tg_mk h0 hx, h1.2 ⟨mk_mem h0 hx, ?_⟩⟩⟩, odd_mk h0 hx⟩
      rwa [odd_mk h0 hx]
    · by_contra h2
      refine h ⟨mk (succ ∅) x, Op.mem_sem_glue.2 ⟨mk_mem h0' hx, .inr ⟨fun h3 => succ_ne_empty _ ((tg_mk h0' hx).symm.trans h3), h1.2 ⟨mk_mem h0' hx, ?_⟩⟩⟩, odd_mk h0' hx⟩
      rwa [odd_mk h0' hx]
  · have h4 : SetModel.odd z = x := h4
    rcases (Op.mem_sem_glue.1 hz).2 with ⟨-, h5⟩ | ⟨-, h5⟩
    · exact (h1.1 h5).2 (h4.symm ▸ h2)
    · exact (h1.1 h5).2 (h4.symm ▸ h3)

/-- **Real formulas are given by operations.** For a set `B` of reals the operation `φ.pos` gives the set of the reals `y` such that `φ` holds for the set of the reals `fd z`, `z ∈ B`, at the
sections of `y`, and `φ.neg` gives the set of the other reals. -/
theorem RF.mem_sem : ∀ {n : ℕ} (φ : RF n) (y : V), (y ∈ φ.pos.sem B ↔ y ∈ Rl V ∧ φ.Real (repl B fd) fun i => sc y (num i)) ∧
    (y ∈ φ.neg.sem B ↔ y ∈ Rl V ∧ ¬ φ.Real (repl B fd) fun i => sc y (num i)) := by
  -- one of the two operations is the complement of the other
  have hc : ∀ {a : Op} {y : V} {P : Prop}, (y ∈ a.sem B ↔ y ∈ Rl V ∧ P) → (y ∈ a.compl.sem B ↔ y ∈ Rl V ∧ ¬ P) := fun h => by
    rw [Op.mem_sem_compl, h]; exact and_congr_right fun hy => not_congr (and_iff_right hy)
  have hc' : ∀ {a : Op} {y : V} {P : Prop}, (y ∈ a.sem B ↔ y ∈ Rl V ∧ ¬ P) → (y ∈ a.compl.sem B ↔ y ∈ Rl V ∧ P) := fun h => by
    rw [hc h, not_not]
  have hat : ∀ {R : Cl} {y : V} {P : Prop}, (∀ z, R.rel y z ↔ y = z ∧ P) → (y ∈ (Op.nex R .full).sem B ↔ y ∈ Rl V ∧ ¬ P) := fun {R y P} h => by
    rw [Op.mem_sem_nex]
    exact and_congr_right fun hy => not_congr ⟨fun ⟨z, _, h1⟩ => ((h z).1 h1).2, fun h1 => ⟨y, hy, (h y).2 ⟨rfl, h1⟩⟩⟩
  have hp : ∀ {n : ℕ} {φ : RF n} {y : V}, φ.pos = φ.neg.compl → (y ∈ φ.neg.sem B ↔ y ∈ Rl V ∧ ¬ φ.Real (repl B fd) fun i => sc y (num i)) →
      (y ∈ φ.pos.sem B ↔ y ∈ Rl V ∧ φ.Real (repl B fd) fun i => sc y (num i)) ∧ (y ∈ φ.neg.sem B ↔ y ∈ Rl V ∧ ¬ φ.Real (repl B fd) fun i => sc y (num i)) := fun h h1 => ⟨h ▸ hc' h1, h1⟩
  have hn : ∀ {n : ℕ} {φ : RF n} {y : V}, φ.neg = φ.pos.compl → (y ∈ φ.pos.sem B ↔ y ∈ Rl V ∧ φ.Real (repl B fd) fun i => sc y (num i)) →
      (y ∈ φ.pos.sem B ↔ y ∈ Rl V ∧ φ.Real (repl B fd) fun i => sc y (num i)) ∧ (y ∈ φ.neg.sem B ↔ y ∈ Rl V ∧ ¬ φ.Real (repl B fd) fun i => sc y (num i)) := fun h h1 => ⟨h1, h ▸ hc h1⟩
  intro n φ
  induction φ with
  | falsum => exact fun y => hp (by simp only [RF.pos, RF.neg]) (by simp only [RF.neg, Op.sem, RF.Real, not_false_eq_true, and_true])
  | mem i => exact fun y => hn (by simp only [RF.pos, RF.neg]) (by
      rw [RF.pos, Op.mem_sem_nex]
      refine and_congr_right fun hy => ?_
      have hs := sc_mem hy (num_mem_omega (V := V) i)
      rw [RF.Real, mem_repl]
      have h1 : (∃ z, z ∈ (Op.nex .fd .base).sem B ∧ (Cl.sec i).rel y z) ↔ sc y (num i) ∈ (Op.nex .fd .base).sem B :=
        ⟨fun ⟨z, hz, h⟩ => (show z = sc y (num i) from h) ▸ hz, fun h => ⟨_, h, rfl⟩⟩
      rw [h1, Op.mem_sem_nex, and_iff_right hs, not_not]
      exact exists_congr fun z => and_congr_right fun _ => eq_comm)
  | jn i j k => exact fun y => hp (by simp only [RF.pos, RF.neg]) (by rw [RF.neg]; exact hat fun z => Iff.rfl)
  | sec i j k => exact fun y => hp (by simp only [RF.pos, RF.neg]) (by rw [RF.neg]; exact hat fun z => Iff.rfl)
  | val i j k => exact fun y => hp (by simp only [RF.pos, RF.neg]) (by rw [RF.neg]; exact hat fun z => Iff.rfl)
  | suc i j => exact fun y => hp (by simp only [RF.pos, RF.neg]) (by rw [RF.neg]; exact hat fun z => Iff.rfl)
  | imp φ χ ihφ ihχ => exact fun y => hp (by simp only [RF.pos, RF.neg]) (by
      rw [RF.neg, Op.mem_sem_inter, (ihφ y).1, (ihχ y).2, RF.Real, Classical.not_imp]
      tauto)
  | @all n χ ih =>
    refine fun y => hn (by simp only [RF.pos, RF.neg]) ?_
    rw [RF.pos, Op.mem_sem_nex]
    refine and_congr_right fun hy => ⟨fun h w hw => by_contra fun h1 => ?_, fun h => ?_⟩
    · classical
      obtain ⟨z, hz, h2⟩ := exists_sc_of (F := fun i => if i ∈ (num n : V) then sc y i else w) (fun i hi => by
        by_cases h3 : i ∈ (num n : V)
        · rw [ite_eq_left h3]; exact sc_mem hy hi
        · rwa [ite_eq_right h3]) (.ite (by prove_def) (by prove_def) (by prove_def))
      have h3 : (fun i : Fin (n + 1) => sc z (num i)) = Fin.snoc (fun i : Fin n => sc y (num i)) w := funext fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last, h2 _ (num_mem_omega _), Fin.val_last]; exact ite_eq_right (mem_irrefl _)
        · rw [Fin.snoc_castSucc, h2 _ (num_mem_omega _), Fin.val_castSucc]; exact ite_eq_left (num_mem_num i.2)
      refine h ⟨z, ((ih z).2).2 ⟨hz, by rwa [h3]⟩, fun i hi => ?_⟩
      rw [h2 i (mem_omega_subset (num_mem_omega n) i hi)]; exact ite_eq_left hi
    · rintro ⟨z, hz, h1⟩
      obtain ⟨hz, h2⟩ := ((ih z).2).1 hz
      refine h2 ?_
      have h3 : (fun i : Fin (n + 1) => sc z (num i)) = Fin.snoc (fun i : Fin n => sc y (num i)) (sc z (num n)) := funext fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last, Fin.val_last]
        · rw [Fin.snoc_castSucc, Fin.val_castSucc]; exact h1 _ (num_mem_num i.2)
      rw [h3]
      exact h _ (sc_mem hz (num_mem_omega n))

end Semantics

/-! ### Operations on systems -/

section Systems

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The least partition cardinal above `μ`. -/
noncomputable def lPC (μ : V) : V := lst fun l => μ ∈ l ∧ IsPC l

@[defn] protected theorem DT.lPC {f : (Fin n → V) → V} (hf : DT f) : DT fun c => lPC (f c) := by unfold SetModel.lPC; prove_def

/-- The ultrafilters on `FinSeq κ'` that are given by the ultrafilters on `FinSeq κ` in `Y`. -/
noncomputable def pshY (κ κ' Y : V) : V := repl Y fun U => sep (power (FinSeq κ')) fun X => X ∩ FinSeq κ ∈ U

@[defn] protected theorem DT.pshY {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => pshY (f c) (g c) (h c) := by
  unfold SetModel.pshY; prove_def

mutual

/-- The support of the systems that the operation gives for the systems with support `κ`. -/
noncomputable def Op.su (κ : V) : Op → V
  | .base => κ
  | .full => κ
  | .glue a b => a.su κ ∪ b.su κ
  | .nex _ a => jS (FinSeq (a.su κ)) (lPC (a.su κ)) (a.Ys κ)

/-- A set of ultrafilters on `FinSeq (a.su κ)` that contains the values of the systems that the operation `a` gives for the systems with support `κ`. -/
noncomputable def Op.Ys (κ : V) : Op → V
  | .base => Ults (FinSeq κ)
  | .full => Ults (FinSeq κ)
  | .glue a b => pshY (a.su κ) (a.su κ ∪ b.su κ) (a.Ys κ) ∪ pshY (b.su κ) (a.su κ ∪ b.su κ) (b.Ys κ)
  | .nex R a => nexY (a.su κ) (lPC (a.su κ)) (jS (FinSeq (a.su κ)) (lPC (a.su κ)) (a.Ys κ)) R.tree (a.Ys κ)

end

/-- **The system that the operation gives for the system `ν`** with support `κ`. -/
noncomputable def Op.ev (κ ν : V) : Op → V
  | .base => ν
  | .full => fullSys κ
  | .glue a b => glueSys (pushSys (a.su κ) (a.su κ ∪ b.su κ) (a.ev κ ν)) (pushSys (b.su κ) (a.su κ ∪ b.su κ) (b.ev κ ν))
  | .nex R a => SetModel.nex (a.su κ) (lPC (a.su κ)) (jS (FinSeq (a.su κ)) (lPC (a.su κ)) (a.Ys κ)) R.tree (a.ev κ ν)

theorem Op.dt_su_Ys (a : Op) : (∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => a.su (f c)) ∧ ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => a.Ys (f c) := by
  induction a with
  | base => exact ⟨id, fun hf => by simp only [Op.Ys]; prove_def⟩
  | full => exact ⟨id, fun hf => by simp only [Op.Ys]; prove_def⟩
  | glue a b iha ihb =>
    obtain ⟨h1, h2⟩ := iha
    obtain ⟨h3, h4⟩ := ihb
    exact ⟨fun hf => by simp only [Op.su]; prove_def, fun hf => by simp only [Op.Ys]; prove_def⟩
  | nex R a ih =>
    obtain ⟨h1, h2⟩ := ih
    exact ⟨fun hf => by simp only [Op.su]; prove_def, fun hf => by simp only [Op.Ys]; prove_def⟩

@[defn] protected theorem DT.opSu (a : Op) {f : (Fin n → V) → V} (hf : DT f) : DT fun c => a.su (f c) := a.dt_su_Ys.1 hf

@[defn] protected theorem DT.opYs (a : Op) {f : (Fin n → V) → V} (hf : DT f) : DT fun c => a.Ys (f c) := a.dt_su_Ys.2 hf

@[defn] protected theorem DT.opEv (a : Op) : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => a.ev (f c) (g c) := by
  induction a with
  | base => exact fun _ hg => hg
  | full => intro n f g hf hg; simp only [Op.ev]; prove_def
  | glue a b iha ihb => intro n f g hf hg; simp only [Op.ev]; prove_def
  | nex R a ih => intro n f g hf hg; simp only [Op.ev]; prove_def

variable {θ κ ν ν' μ s u x y : V}

theorem AD.lPC_spec (h : AD V) (hθ : IsTheta θ) (hμ : μ ∈ θ) : lPC μ ∈ θ ∧ μ ∈ lPC μ ∧ IsPC (lPC μ) := by
  obtain ⟨l, hl, h1, h2, -⟩ := h.exists_isPC hθ hμ
  have hlO := hθ.isOrd.mem hl
  obtain ⟨h3, h4, -⟩ := lst_spec (P := fun l => μ ∈ l ∧ IsPC l) hlO ⟨h1, h2⟩
  exact ⟨h3.mem_of_subset_of_mem hθ.isOrd (lst_subset (P := fun l => μ ∈ l ∧ IsPC l) hlO ⟨h1, h2⟩) hl, h4⟩

theorem mem_pshY {κ' Y U : V} : U ∈ pshY κ κ' Y ↔ ∃ U₀, U₀ ∈ Y ∧ U = sep (power (FinSeq κ')) fun X => X ∩ FinSeq κ ∈ U₀ := mem_repl

theorem app_pushSys_mem {κ' Y : V} (hu : u ∈ dom ν) (h : app ν u ∈ Y) : app (pushSys κ κ' ν) u ∈ pshY κ κ' Y := mem_pshY.2 ⟨_, h, by rw [pushSys, app_lam hu]⟩

/-- **The operations on systems.** Under AD and DC let `κ ∈ Θ` be infinite, such that the ultrafilters on `FinSeq κ` form an image of the reals. Then the support `a.su κ` is infinite and below
`Θ`, the set `a.Ys κ` is an image of the reals and consists of ultrafilters on `FinSeq (a.su κ)`, and `a.ev κ ν` is a system with support `a.su κ` and values in `a.Ys κ` for each system `ν` with
support `κ`. -/
theorem AD.op_spec (h : AD V) (hdc : DC V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hω : omega ⊆ κ) (hI : IsImR (Ults (FinSeq κ))) : ∀ a : Op,
    (a.su κ ∈ θ ∧ omega ⊆ a.su κ) ∧ IsImR (a.Ys κ) ∧ (∀ U, U ∈ a.Ys κ → IsUltOn (FinSeq (a.su κ)) U) ∧
      ∀ ν, IsSys κ ν → IsSys (a.su κ) (a.ev κ ν) ∧ ∀ u, u ∈ dom (a.ev κ ν) → app (a.ev κ ν) u ∈ a.Ys κ := by
  have hv : ∀ {ν}, IsSys κ ν → IsSys κ ν ∧ ∀ u, u ∈ dom ν → app ν u ∈ Ults (FinSeq κ) := fun hν => ⟨hν, fun u hu => mem_Ults.2 (hν.ult u hu).1⟩
  have hfull := isSys_fullSys (hω _ empty_mem_omega)
  intro a
  induction a with
  | base => exact ⟨⟨hκ, hω⟩, hI, fun U hU => mem_Ults.1 hU, fun ν hν => hv hν⟩
  | full => exact ⟨⟨hκ, hω⟩, hI, fun U hU => mem_Ults.1 hU, fun ν _ => hv hfull⟩
  | glue a b iha ihb =>
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := iha
    obtain ⟨⟨h1', h2'⟩, h3', h4', h5'⟩ := ihb
    have hsa : a.su κ ⊆ a.su κ ∪ b.su κ := fun z hz => mem_union.2 (.inl hz)
    have hsb : b.su κ ⊆ a.su κ ∪ b.su κ := fun z hz => mem_union.2 (.inr hz)
    have hi : ∀ {κ κ' Y : V}, IsImR Y → IsImR (pshY κ κ' Y) := fun {κ κ' Y} hY => hY.image (F := fun U => sep (power (FinSeq κ')) fun X => X ∩ FinSeq κ ∈ U)
      (fun U hU => mem_pshY.2 ⟨U, hU, rfl⟩) fun U hU => let ⟨U₀, h6, h7⟩ := mem_pshY.1 hU; ⟨U₀, h6, h7.symm⟩
    simp only [Op.su, Op.Ys, Op.ev]
    refine ⟨⟨hθ.isOrd.union_mem h1 h1', Subset.trans h2 hsa⟩, (hi h3).union (hi h3'), fun U hU => ?_, fun ν hν => ⟨((h5 ν hν).1.push hsa).glue ((h5' ν hν).1.push hsb), fun u hu => ?_⟩⟩
    · rcases mem_union.1 hU with hU | hU
      · obtain ⟨U₀, h6, rfl⟩ := mem_pshY.1 hU
        exact (h4 U₀ h6).push (FinSeq_mono hsa)
      · obtain ⟨U₀, h6, rfl⟩ := mem_pshY.1 hU
        exact (h4' U₀ h6).push (FinSeq_mono hsb)
    · rcases (mem_dom_glueSys.1 hu).2 with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · rw [app_glueSys_zero hu h6]
        rw [dom_pushSys] at h7
        exact mem_union.2 (.inl (app_pushSys_mem h7 ((h5 ν hν).2 u h7)))
      · rw [app_glueSys_ne hu h6]
        rw [dom_pushSys] at h7
        exact mem_union.2 (.inr (app_pushSys_mem h7 ((h5' ν hν).2 u h7)))
  | nex R a ih =>
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := ih
    obtain ⟨hl, hκl, hpc⟩ := h.lPC_spec hθ h1
    have hlO := hpc.smallCard.isOrd
    have h0 : (∅ : V) ∈ lPC (a.su κ) := hlO.trans empty_mem_omega hpc.2.1
    have hul : ∀ U, U ∈ a.Ys κ → IsUlp (FinSeq (a.su κ)) (lPC (a.su κ)) U := fun U hU => h.isUlp (h4 U hU) hlO (hdc _)
    have hN : ∀ {ν}, IsSys (a.su κ) ν → (∀ u, u ∈ dom ν → app ν u ∈ a.Ys κ) → NexHyp (a.su κ) (lPC (a.su κ)) (jS (FinSeq (a.su κ)) (lPC (a.su κ)) (a.Ys κ)) ν :=
      fun hν hY => h.nexHyp hdc hpc hν h2 hκl hY
    simp only [Op.su, Op.Ys, Op.ev]
    refine ⟨⟨jS_mem_theta hθ h3 (h.isImR_funcs_FinSeq hθ h1 hl ⟨_, h0⟩) hul, fun z hz => ?_⟩, isImR_nexY h3 ⟨_, h5 _ hfull⟩, fun U hU => ?_, fun ν hν => ?_⟩
    · obtain ⟨U, hU⟩ := h3.nonempty
      exact mem_jS.2 ⟨U, hU, (hul U hU).subset_jO z (hlO.trans hz hpc.2.1)⟩
    · obtain ⟨-, ν, s, hν, hνY, hs, rfl⟩ := (mem_sep).1 hU
      exact ((hN hν hνY).isSys.ult s (by rwa [dom_nex])).1
    · obtain ⟨h6, h7⟩ := h5 ν hν
      exact ⟨(hN h6 h7).isSys, fun u hu => app_nex_mem_nexY h6 h7 (by rwa [dom_nex] at hu)⟩

/-- The value of `pushSys κ κ' ν` at a node depends only on the value of `ν` there. -/
theorem app_pushSys_congr {κ' : V} (hν : IsSys κ ν) (hν' : IsSys κ ν') (he : app ν s = app ν' s) : app (pushSys κ κ' ν) s = app (pushSys κ κ' ν') s := by
  have h1 : s ∈ dom ν ↔ s ∈ dom ν' := by rw [hν.mem_dom_iff, hν'.mem_dom_iff, he]
  by_cases hs : s ∈ dom ν
  · rw [pushSys, pushSys, app_lam hs, app_lam (h1.1 hs), he]
  · rw [app_eq_empty_of_notMem (by rwa [dom_pushSys]), app_eq_empty_of_notMem (by rw [dom_pushSys]; exact fun h2 => hs (h1.2 h2))]

/-- The value of `glueSys ν μ` at a node depends only on the values of `ν` and `μ` there. -/
theorem app_glueSys_congr {μ' : V} (hν : IsSys κ ν) (hμ : IsSys κ μ) (hν' : IsSys κ ν') (hμ' : IsSys κ μ') (he : app ν s = app ν' s) (he' : app μ s = app μ' s) :
    app (glueSys ν μ) s = app (glueSys ν' μ') s := by
  have h1 : s ∈ dom (glueSys ν μ) ↔ s ∈ dom (glueSys ν' μ') := by
    rw [mem_dom_glueSys, mem_dom_glueSys, hν.mem_dom_iff, hν'.mem_dom_iff, hμ.mem_dom_iff, hμ'.mem_dom_iff, he, he']
  by_cases hs : s ∈ dom (glueSys ν μ)
  · by_cases h0 : app s ∅ = ∅
    · rw [app_glueSys_zero hs h0, app_glueSys_zero (h1.1 hs) h0, he]
    · rw [app_glueSys_ne hs h0, app_glueSys_ne (h1.1 hs) h0, he']
  · rw [app_eq_empty_of_notMem hs, app_eq_empty_of_notMem fun h2 => hs (h1.2 h2)]

section Theorems

variable (h : AD V) (hdc : DC V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hω : omega ⊆ κ) (hI : IsImR (Ults (FinSeq κ)))

include h hdc hθ hκ hω hI

theorem AD.isSys_ev (hν : IsSys κ ν) (a : Op) : IsSys (a.su κ) (a.ev κ ν) := ((h.op_spec hdc hθ hκ hω hI a).2.2.2 ν hν).1

/-- **The set of the system that the operation gives** is the result of the operation for the set of the system `ν`. -/
theorem AD.SS_ev (hν : IsSys κ ν) (a : Op) : SS (a.ev κ ν) = a.sem (SS ν) := by
  have hsub : ∀ {ν : V}, SS ν ⊆ Rl V := fun x hx => (mem_SS.1 hx).1
  induction a with
  | base => rfl
  | full => simp only [Op.ev, Op.sem, SS_fullSys]
  | glue a b iha ihb =>
    have hsa : a.su κ ⊆ a.su κ ∪ b.su κ := fun z hz => mem_union.2 (.inl hz)
    have hsb : b.su κ ⊆ a.su κ ∪ b.su κ := fun z hz => mem_union.2 (.inr hz)
    have h1 := h.isSys_ev hdc hθ hκ hω hI hν a
    have h2 := h.isSys_ev hdc hθ hκ hω hI hν b
    refine SetModel.ext fun x => ?_
    rw [Op.mem_sem_glue, Op.ev, SS_glueSys (h1.push hsa) (h2.push hsb), SS_pushSys h1 hsa, SS_pushSys h2 hsb, ← iha, ← ihb]
    exact (and_iff_right_of_imp fun h3 => h3.elim (fun h3 => hsub _ h3.2) fun h3 => hsub _ h3.2).symm
  | nex R a ih =>
    obtain ⟨⟨h1, h2⟩, -, -, h5⟩ := h.op_spec hdc hθ hκ hω hI a
    obtain ⟨-, hκl, hpc⟩ := h.lPC_spec hθ h1
    obtain ⟨h6, h7⟩ := h5 ν hν
    rw [Op.ev, h.SS_nex hdc hθ h1 (h.nexHyp hdc hpc h6 h2 hκl h7) R.isPairTree_tree, ih]
    exact SetModel.ext fun x => (mem_nexR_tree (Op.sem_subset hsub a)).trans Op.mem_sem_nex.symm

/-- **Locality.** For each node `s` the value of `a.ev κ ν` at `s` depends only on the values of `ν` at finitely many nodes, those with a code below some number `N`. -/
theorem AD.ev_local (a : Op) : ∀ {s : V}, s ∈ FinSeq (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ ν ν', IsSys κ ν → IsSys κ ν' →
    (∀ u, u ∈ FinSeq (omega : V) → cod u ∈ N → app ν u = app ν' u) → app (a.ev κ ν) s = app (a.ev κ ν') s := by
  have hS : ∀ {ν : V} (a : Op), IsSys κ ν → IsSys (a.su κ) (a.ev κ ν) := fun a hν => h.isSys_ev hdc hθ hκ hω hI hν a
  have hmax : ∀ {M N : V}, M ∈ (omega : V) → N ∈ (omega : V) → ∃ K, K ∈ (omega : V) ∧ M ⊆ K ∧ N ⊆ K := fun hM hN => by
    obtain ⟨K, hK, h1, h2⟩ := exists_omega_max hM hN
    exact ⟨K, hK, h1, (isOrd_of_mem_omega hK).1 _ h2⟩
  induction a with
  | base => exact fun {s} hs => ⟨succ (cod s), succ_mem_omega (cod_mem hs), fun _ _ _ _ h1 => h1 s hs (mem_succ.2 (.inr rfl))⟩
  | full => exact fun _ => ⟨∅, empty_mem_omega, fun _ _ _ _ _ => rfl⟩
  | glue a b iha ihb =>
    intro s hs
    obtain ⟨M, hM, h1⟩ := iha hs
    obtain ⟨N, hN, h2⟩ := ihb hs
    obtain ⟨K, hK, h3, h4⟩ := hmax hM hN
    refine ⟨K, hK, fun ν ν' hν hν' h5 => ?_⟩
    have hsa : a.su κ ⊆ a.su κ ∪ b.su κ := fun z hz => mem_union.2 (.inl hz)
    have hsb : b.su κ ⊆ a.su κ ∪ b.su κ := fun z hz => mem_union.2 (.inr hz)
    exact app_glueSys_congr ((hS a hν).push hsa) ((hS b hν).push hsb) ((hS a hν').push hsa) ((hS b hν').push hsb)
      (app_pushSys_congr (hS a hν) (hS a hν') (h1 ν ν' hν hν' fun u hu huM => h5 u hu (h3 _ huM)))
      (app_pushSys_congr (hS b hν) (hS b hν') (h2 ν ν' hν hν' fun u hu huN => h5 u hu (h4 _ huN)))
  | nex R a ih =>
    intro s hs
    -- one number for all nodes with a code below `d`
    have key : ∀ d, d ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ ∀ ν ν', IsSys κ ν → IsSys κ ν' → (∀ u, u ∈ FinSeq (omega : V) → cod u ∈ N → app ν u = app ν' u) →
        ∀ u, u ∈ FinSeq (omega : V) → cod u ∈ d → app (a.ev κ ν) u = app (a.ev κ ν') u := fun d hd => by
      refine omega_induction (P := fun d => ∃ N, N ∈ (omega : V) ∧ ∀ ν ν', IsSys κ ν → IsSys κ ν' → (∀ u, u ∈ FinSeq (omega : V) → cod u ∈ N → app ν u = app ν' u) →
        ∀ u, u ∈ FinSeq (omega : V) → cod u ∈ d → app (a.ev κ ν) u = app (a.ev κ ν') u) (by prove_def)
        ⟨∅, empty_mem_omega, fun _ _ _ _ _ _ _ h1 => (notMem_empty _ h1).elim⟩ (fun d _ ⟨M, hM, h1⟩ => ?_) hd
      by_cases h2 : ∃ u, u ∈ FinSeq (omega : V) ∧ cod u = d
      · obtain ⟨u₀, hu₀, rfl⟩ := h2
        obtain ⟨N, hN, h3⟩ := ih hu₀
        obtain ⟨K, hK, h4, h5⟩ := hmax hM hN
        refine ⟨K, hK, fun ν ν' hν hν' h6 u hu h7 => ?_⟩
        rcases mem_succ.1 h7 with h7 | h7
        · exact h1 ν ν' hν hν' (fun v hv hvM => h6 v hv (h4 _ hvM)) u hu h7
        · rw [cod_inj hu hu₀ h7]; exact h3 ν ν' hν hν' fun v hv hvN => h6 v hv (h5 _ hvN)
      · exact ⟨M, hM, fun ν ν' hν hν' h6 u hu h7 => (mem_succ.1 h7).elim (h1 ν ν' hν hν' h6 u hu) fun h7 => (h2 ⟨u, hu, h7⟩).elim⟩
    obtain ⟨N, hN, h1⟩ := key _ (mem_FinSeq_dom hs).1
    exact ⟨N, hN, fun ν ν' hν hν' h2 => nex_congr (hS a hν).mem_dom_iff (hS a hν').mem_dom_iff (h1 ν ν' hν hν' h2)⟩

/-- **A real formula acts on systems.** The system `φ.pos.ev κ ν` defines the set of the reals `y` such that `φ` holds for the set of the reals `fd z`, `z ∈ SS ν`, at the sections of `y`. -/
theorem AD.mem_SS_pos {n : ℕ} (hν : IsSys κ ν) (φ : RF n) (y : V) : y ∈ SS (φ.pos.ev κ ν) ↔ y ∈ Rl V ∧ φ.Real (repl (SS ν) fd) fun i => sc y (num i) := by
  rw [h.SS_ev hdc hθ hκ hω hI hν]; exact (φ.mem_sem y).1

/-- The system `φ.neg.ev κ ν` defines the set of the reals `y` such that `φ` fails for the set of the reals `fd z`, `z ∈ SS ν`, at the sections of `y`. -/
theorem AD.mem_SS_neg {n : ℕ} (hν : IsSys κ ν) (φ : RF n) (y : V) : y ∈ SS (φ.neg.ev κ ν) ↔ y ∈ Rl V ∧ ¬ φ.Real (repl (SS ν) fd) fun i => sc y (num i) := by
  rw [h.SS_ev hdc hθ hκ hω hI hν]; exact (φ.mem_sem y).2

end Theorems

/-- The systems for a formula are defined at all finite sequences of numbers. -/
theorem RF.dom_ev_pos (φ : RF n) : dom (φ.pos.ev κ ν) = FinSeq omega := by
  cases φ <;> simp only [RF.pos, Op.compl, Op.ev] <;> exact dom_nex

/-- The systems for the negation of a formula are defined at all finite sequences of numbers. -/
theorem RF.dom_ev_neg (φ : RF n) : dom (φ.neg.ev κ ν) = FinSeq omega := by
  cases φ
  case falsum => exact dom_fullSys
  all_goals simp only [RF.neg, Op.compl, Op.inter, Op.ev]; exact dom_nex

end Systems

/-! ### Uniform definitions -/

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.opSem (a : Op) : ∀ {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT f → UT fun A c => a.sem (f A c) := by
  have key : ∀ {S T : ∀ A : ZModel.{u}, A → A}, (∀ {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT f → UT fun A c => S A (f A c)) →
      (∀ {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT f → UT fun A c => T A (f A c)) → ∀ {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT f →
        UT fun A c => sep (Rl A) fun y => (app y ∅ = ∅ ∧ y ∈ S A (f A c)) ∨ (app y ∅ ≠ ∅ ∧ y ∈ T A (f A c)) := fun hS hT _ _ hf => by prove_up
  have key' : ∀ (R : Cl) {S : ∀ A : ZModel.{u}, A → A}, (∀ {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT f → UT fun A c => S A (f A c)) →
      ∀ {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT f → UT fun A c => sep (Rl A) fun x => ¬ ∃ y, y ∈ S A (f A c) ∧ R.rel x y := fun R _ hS _ _ hf => by prove_up
  induction a with
  | base => exact id
  | full => intro n f hf; simp only [Op.sem]; prove_up
  | glue a b iha ihb => exact key (S := fun A x => a.sem x) (T := fun A x => b.sem x) iha ihb
  | nex R a ih => exact key' R (S := fun A x => a.sem x) ih

@[defnu] protected theorem UT.lPC (hf : UT f) : UT fun A c => lPC (f A c) := by unfold SetModel.lPC; prove_up

@[defnu] protected theorem UT.pshY (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => pshY (f A c) (g A c) (h A c) := by unfold SetModel.pshY; prove_up

theorem Op.ut_su_Ys (a : Op) : (∀ {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT f → UT fun A c => a.su (f A c)) ∧
    ∀ {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT f → UT fun A c => a.Ys (f A c) := by
  induction a with
  | base => exact ⟨id, fun hf => by simp only [Op.Ys]; prove_up⟩
  | full => exact ⟨id, fun hf => by simp only [Op.Ys]; prove_up⟩
  | glue a b iha ihb =>
    obtain ⟨h1, h2⟩ := iha
    obtain ⟨h3, h4⟩ := ihb
    exact ⟨fun hf => (h1 hf).union (h3 hf), fun hf => (UT.pshY (h1 hf) ((h1 hf).union (h3 hf)) (h2 hf)).union (.pshY (h3 hf) ((h1 hf).union (h3 hf)) (h4 hf))⟩
  | nex R a ih =>
    obtain ⟨h1, h2⟩ := ih
    have hj : ∀ {n : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT f → UT fun A c => jS (FinSeq (a.su (f A c))) (lPC (a.su (f A c))) (a.Ys (f A c)) := fun hf =>
      .jS (.FinSeq (h1 hf)) (.lPC (h1 hf)) (h2 hf)
    exact ⟨hj, fun hf => .nexY (h1 hf) (.lPC (h1 hf)) (hj hf) (.clTree R) (h2 hf)⟩

@[defnu] protected theorem UT.opSu (a : Op) (hf : UT f) : UT fun A c => a.su (f A c) := a.ut_su_Ys.1 hf

@[defnu] protected theorem UT.opYs (a : Op) (hf : UT f) : UT fun A c => a.Ys (f A c) := a.ut_su_Ys.2 hf

@[defnu] protected theorem UT.opEv (a : Op) : ∀ {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT f → UT g → UT fun A c => a.ev (f A c) (g A c) := by
  induction a with
  | base => exact fun _ hg => hg
  | full => intro n f g hf hg; simp only [Op.ev]; prove_up
  | glue a b iha ihb =>
    exact fun hf hg => .glueSys (.pushSys (.opSu a hf) (.union (.opSu a hf) (.opSu b hf)) (iha hf hg)) (.pushSys (.opSu b hf) (.union (.opSu a hf) (.opSu b hf)) (ihb hf hg))
  | nex R a ih => exact fun hf hg => .nex (.opSu a hf) (.lPC (.opSu a hf)) (.jS (.FinSeq (.opSu a hf)) (.lPC (.opSu a hf)) (.opYs a hf)) (.clTree R) (ih hf hg)

end Uniform

end SetModel
