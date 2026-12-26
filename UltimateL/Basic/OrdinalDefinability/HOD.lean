module

public import UltimateL.Basic.OrdinalDefinability.Defs

/-!
# The hereditarily ordinal definable sets are a model of ZFC

`HD P` is the class of the sets that are hereditarily ordinal definable from `P`: every element of the transitive closure of `{x}` is ordinal
definable from `P`. The structure `HM P` is a model of ZFC with all ordinals (`isZFC_HM`), for every parameter `P` in a model of ZF.

* `isZF_classSub`: a transitive class with separation, in which every set of elements of the class is covered by an element of the class, is a
  model of ZF.
* `relT N F c` is the value of the uniformly definable function `F` in the inner model `N`. It is uniformly definable when `N` is (`UT.relT`),
  so a notion of an inner model is a notion of the universe. `relP` is the same for predicates.
* `exists_ord_code`: a set whose transitive closure injects into an ordinal is in every transitive model of ZF that contains the ordinals and a certain
  relation on an ordinal.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### Truth in a class, uniformly -/

theorem UT.tv {m n : ℕ} {w : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A} (hw : ∀ i, UT (w i)) (t : L.Term (Empty ⊕ Fin n)) :
    UT fun A c => SetModel.tv t fun i => w i A c := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact hw i
  | func f _ => exact f.elim

/-- Truth in a uniformly definable class is uniformly definable. -/
theorem UP.rC {N : ∀ A : ZModel.{u}, A → A → Prop} (hN : UP fun A (c : Fin 2 → A) => N A (c 0) (c 1)) {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∀ {m : ℕ} {p : ∀ A : ZModel.{u}, (Fin m → A) → A} {w : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A}, UT p → (∀ i, UT (w i)) →
      UP fun A c => RC (N A (p A c)) φ fun i => w i A c := by
  have hN' : ∀ {m : ℕ} {f g : ∀ A : ZModel.{u}, (Fin m → A) → A}, UT f → UT g → UP fun A c => N A (f A c) (g A c) := fun {m f g} hf hg =>
    hN.subst (t := ![f, g]) fun i => by fin_cases i <;> [exact hf; exact hg]
  induction φ with
  | falsum => exact fun _ _ => UP.false
  | equal s t => intro m p w _ hw; exact UP.eq (UT.tv hw s) (UT.tv hw t)
  | rel r ts =>
    cases r
    intro m p w _ hw; exact UP.mem (UT.tv hw (ts 0)) (UT.tv hw (ts 1))
  | imp φ ψ ih₁ ih₂ => intro m p w hp hw; exact (ih₁ hp hw).imp (ih₂ hp hw)
  | @all n φ ih =>
    intro m p w hp hw
    refine UP.all (P := fun A c x => N A (p A c) x → RC (N A (p A c)) φ (Fin.snoc (fun i => w i A c) x)) (UP.imp (hN' hp.comp_init (.var _)) ?_)
    have := ih (w := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A) (fun i A c => w i A (Fin.init c)) fun A c => c (Fin.last m))
      hp.comp_init fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using UT.var _
        · simpa using (hw i).comp_init
    refine this.congr fun A c => iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem UP.forall_fin : ∀ {k : ℕ} {P : Fin k → ∀ A : ZModel.{u}, (Fin n → A) → Prop}, (∀ i, UP (P i)) → UP fun A c => ∀ i, P i A c
  | 0, _, _ => UP.true.congr fun _ _ => ⟨fun _ => trivial, fun _ i => i.elim0⟩
  | _ + 1, _, h => ((UP.forall_fin fun i => h i.castSucc).and (h (Fin.last _))).congr fun _ _ => Fin.forall_fin_succ'

@[defnu] theorem UT.vecCons {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin n → A) → A} {w : ∀ A : ZModel.{u}, (Fin n → A) → Fin k → A} (hf : UT f)
    (hw : ∀ j, UT fun A c => w A c j) (i : Fin (k + 1)) : UT fun A c => Matrix.vecCons (f A c) (w A c) i :=
  Fin.cases hf hw i

@[defnu] theorem UT.vecEmpty (i : Fin 0) : UT fun A (_ : Fin n → A) => (Matrix.vecEmpty : Fin 0 → A) i := i.elim0

@[defn] theorem DT.vecCons {k : ℕ} {f : (Fin n → V) → V} {w : (Fin n → V) → Fin k → V} (hf : DT f) (hw : ∀ j, DT fun c => w c j) (i : Fin (k + 1)) :
    DT fun c => Matrix.vecCons (f c) (w c) i := Fin.cases hf hw i

@[defn] theorem DT.vecEmpty (i : Fin 0) : DT fun _ : Fin n → V => (Matrix.vecEmpty : Fin 0 → V) i := i.elim0

/-! ### Transitive classes that are models of ZF -/

/-- **A criterion for inner models of ZF.** -/
theorem isZF_classSub [IsZF V] {N : V → Prop} (hN : DP fun c : Fin 1 → V => N (c 0)) (htr : ∀ x y, N x → y ∈ x → N y) (hω : N omega)
    (hsep : ∀ P : classSub N → Prop, DP (fun c : Fin 1 → classSub N => P (c 0)) → ∀ a : classSub N, ∃ b : classSub N, ∀ x, x ∈ b ↔ x ∈ a ∧ P x)
    (hbd : ∀ a : V, ∃ b, N b ∧ ∀ x, x ∈ a → N x → x ∈ b) : IsZF (classSub N) := by
  have hco : ∀ {x y : classSub N}, (x : V) ∈ (y : V) ↔ x ∈ y := SetModel.coe_mem_coe
  have key : ∀ a : V, ∀ P : classSub N → Prop, DP (fun c : Fin 1 → classSub N => P (c 0)) → (∀ x, P x → (x : V) ∈ a) →
      ∃ b : classSub N, ∀ x, x ∈ b ↔ P x := fun a P hP h => by
    obtain ⟨b, hb, h1⟩ := hbd a
    obtain ⟨b', hb'⟩ := hsep P hP ⟨b, hb⟩
    exact ⟨b', fun x => (hb' x).trans ⟨fun h2 => h2.2, fun h2 => ⟨hco.1 (h1 x (h x h2) x.2), h2⟩⟩⟩
  exact {
    ext := fun x y h => Subtype.ext (SetModel.ext fun z => ⟨fun hz => hco.2 ((h ⟨z, htr _ _ x.2 hz⟩).1 (hco.1 hz)),
      fun hz => hco.2 ((h ⟨z, htr _ _ y.2 hz⟩).2 (hco.1 hz))⟩)
    pair := fun x y => key (upair (x : V) y) (fun z => z = x ∨ z = y) (by prove_def) fun z hz => by rcases hz with rfl | rfl <;> simp
    union := fun x => key (sUnion (x : V)) (fun z => ∃ y, y ∈ x ∧ z ∈ y) (by prove_def) fun z ⟨y, hy, hz⟩ => mem_sUnion.2 ⟨y, hco.2 hy, hco.2 hz⟩
    power := fun x => key (power (x : V)) (fun y => ∀ z, z ∈ y → z ∈ x) (by prove_def) fun y hy =>
      mem_power.2 fun z hz => hco.2 (hy ⟨z, htr _ _ y.2 hz⟩ (hco.1 hz))
    infinity := by
      refine ⟨⟨omega, hω⟩, ⟨⟨∅, htr _ _ hω empty_mem_omega⟩, hco.1 empty_mem_omega, fun z hz => notMem_empty _ (hco.2 hz)⟩, fun x hx => ?_⟩
      have h1 := succ_mem_omega (hco.2 hx)
      refine ⟨⟨succ (x : V), htr _ _ hω h1⟩, hco.1 h1, fun z => ?_⟩
      rw [← hco, ← hco, Subtype.ext_iff]
      exact mem_succ
    foundation := fun x ⟨y, hy⟩ => by
      obtain ⟨z, hz, h⟩ := IsZ.foundation (x : V) ⟨y, hco.2 hy⟩
      exact ⟨⟨z, htr _ _ x.2 hz⟩, hco.1 hz, fun w hw hw' => h w (hco.2 hw) (hco.2 hw')⟩
    sep := hsep
    replacement := fun F hF a hfun => by
      obtain ⟨F', hF', hFF⟩ := DP.exists_lift hN hF
      have hF2 : ∀ x y : classSub N, F' ![(x : V), (y : V)] ↔ F x y := fun x y => by
        rw [← show (fun i => ((![x, y] : Fin 2 → classSub N) i : V)) = ![(x : V), (y : V)] from funext fun i => by fin_cases i <;> rfl]
        exact hFF ![x, y]
      have hF3 : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => F' ![f c, g c] := fun {m f g} hf hg =>
        (hF'.subst (t := ![f, g]) fun i => by fin_cases i <;> [exact hf; exact hg]).congr fun c =>
          iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
      have hN' : ∀ {m : ℕ} {f : (Fin m → V) → V}, DT f → DP fun c => N (f c) := fun hf => DP.comp₁ hN hf
      obtain ⟨b, hb⟩ := exists_collection (F := fun x y => (∃ y', N y' ∧ F' ![x, y']) → N y ∧ F' ![x, y]) (a : V) (fun x _ => by
        by_cases h : ∃ y', N y' ∧ F' ![x, y']
        · obtain ⟨y', h⟩ := h; exact ⟨y', fun _ => h⟩
        · exact ⟨∅, fun h' => (h h').elim⟩) (by prove_def)
      refine key b (fun y => ∃ x, x ∈ a ∧ F x y) (by
        have hF4 : ∀ {m : ℕ} {f g : (Fin m → classSub N) → classSub N}, DT f → DT g → DP fun c => F (f c) (g c) := fun hf hg => DP.comp₂ hF hf hg
        prove_def) fun y ⟨x, hx, hxy⟩ => ?_
      obtain ⟨y', hy', h1⟩ := hb x (hco.2 hx)
      obtain ⟨h2, h3⟩ := h1 ⟨y, y.2, (hF2 x y).2 hxy⟩
      rw [hfun x hx y ⟨y', h2⟩ hxy ((hF2 x ⟨y', h2⟩).1 h3)]
      exact hy' }

/-! ### The class -/

variable [IsZF V]

/-- The set `z` is hereditarily ordinal definable from `P`. -/
def HD (P z : V) : Prop := ∀ u, u ∈ tc (upair z z) → IsOD P u

@[defn] protected theorem DP.hD {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => HD (f c) (g c) := by unfold SetModel.HD; prove_def

@[defnu] protected theorem UP.hD {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UP fun A c => HD (f A c) (g A c) := by
  unfold SetModel.HD; prove_up

/-- The structure of the sets that are hereditarily ordinal definable from `P`. -/
abbrev HM (P : V) : L.Substructure V := classSub (HD P)

namespace HD

variable {P Q x y z : V}

theorem isOD (h : HD P z) : IsOD P z := h z (subset_tc _ _ (by simp))

theorem mem (h : HD P z) (hx : x ∈ z) : HD P x := fun u hu => h u (by
  have h1 : x ∈ tc (SetModel.upair z z) := isTrans_tc _ z (subset_tc _ _ (by simp)) x hx
  exact tc_subset (isTrans_tc _) (fun w hw => by rw [mem_upair, or_self] at hw; exact hw ▸ h1) u hu)

theorem of_subset (h : IsOD P z) (h' : ∀ u, u ∈ z → HD P u) : HD P z := fun u hu => by
  rcases mem_tc.1 hu with h1 | ⟨y, hy, h1⟩
  · rw [mem_upair, or_self] at h1; exact h1 ▸ h
  · rw [mem_upair, or_self] at hy; subst hy
    rcases mem_tc.1 h1 with h2 | ⟨w, hw, h2⟩
    · exact (h' u h2).isOD
    · exact h' w hw u (mem_tc.2 (.inr ⟨w, by simp, h2⟩))

theorem ord {α : V} (hα : IsOrd α) : HD P α :=
  IsOrd.induction (P := fun α => HD P α) (fun _ hα ih => of_subset (.ord hα) ih) hα

theorem trans (h : IsOD P Q) (h' : HD Q z) : HD P z := fun u hu => h.trans (h' u hu)

theorem empty : HD P ∅ := ord isOrd_empty

theorem upair (hx : HD P x) (hy : HD P y) : HD P (upair x y) := of_subset (hx.isOD.upair hy.isOD) fun u hu => by
  rcases mem_upair.1 hu with rfl | rfl <;> assumption

theorem opair (hx : HD P x) (hy : HD P y) : HD P (opair x y) := (hx.upair hx).upair (hx.upair hy)

theorem union (hx : HD P x) (hy : HD P y) : HD P (x ∪ y) := of_subset (hx.isOD.union hy.isOD) fun _ hu =>
  (mem_union.1 hu).elim hx.mem hy.mem

theorem sUnion (hx : HD P x) : HD P (sUnion x) := of_subset hx.isOD.sUnion fun _ hu =>
  let ⟨_, hy, hu⟩ := mem_sUnion.1 hu; (hx.mem hy).mem hu

/-- Every hereditarily finite set is hereditarily ordinal definable. -/
theorem of_mem_Vs_omega (hx : x ∈ Vs (omega : V)) : HD P x := fun u hu => .of_mem_Vs_omega
  (tc_subset (isTrans_Vs isOrd_omega) (fun w hw => by rw [mem_upair, or_self] at hw; exact hw ▸ hx) u hu)

/-- The part of `V_α` in the class is an element of the class. -/
theorem sep_Vs {α : V} (hα : IsOrd α) : HD P (sep (Vs α) (HD P)) :=
  of_subset (IsOD.sep (Φ := fun A (c : Fin 1 → A) y => HD (c 0) y) (by prove_up) (c := ![P]) (fun i => by fin_cases i; exact .self P) (IsOD.ord hα).Vs)
    fun _ hu => ((mem_sep).1 hu).2

/-- A relation on an ordinal that is ordinal definable is hereditarily ordinal definable. -/
theorem of_subset_prod {ν ν' : V} (hν : IsOrd ν) (hν' : IsOrd ν') (hy : y ⊆ prod ν ν') (h : IsOD P y) : HD P y := of_subset h fun u hu => by
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hy u hu)
  exact (ord (hν.mem ha)).opair (ord (hν'.mem hb))

/-- The value of a uniformly definable function is in the class if its elements are. -/
theorem of_UT {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : UT f) {c : Fin k → V} (hc : ∀ i, HD P (c i)) (h : ∀ u, u ∈ f ⟨V⟩ c → HD P u) :
    HD P (f ⟨V⟩ c) := of_subset (.of_UT hf fun i => (hc i).isOD) h

end HD

/-- The inclusion of `HM P`. -/
def HM.emb (P : V) : EndEmb (HM P) V := classEmb fun _ _ h hy => h.mem hy

@[simp] theorem HM.emb_apply (P : V) (x : HM P) : HM.emb P x = x := rfl

theorem HM.exists_ord (P : V) {α : V} (hα : IsOrd α) : ∃ β, HM.emb P β = α := ⟨⟨α, .ord hα⟩, rfl⟩

instance isZF_HM (P : V) : IsZF (HM P) := by
  refine isZF_classSub (by prove_def) (fun _ _ h hy => h.mem hy) (.ord isOrd_omega) (fun Q hQ a => ?_) fun a =>
    ⟨_, .sep_Vs (isOrd_rk a), fun x hx hxP => (mem_sep).2 ⟨(mem_Vs (isOrd_rk a)).2 (rk_mem hx), hxP⟩⟩
  obtain ⟨m, φ, d, hφ⟩ := hQ.exists_formula
  let Φ : ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A → Prop := fun A c x => RC (HD (c 0)) φ (Fin.append (fun i => c i.succ) fun _ => x)
  have hΦ : UP fun A (c : Fin (m + 2) → A) => Φ A (Fin.init c) (c (Fin.last _)) := by
    refine (UP.rC (N := fun _ P x => HD P x) (by prove_up) φ (p := fun _ c => c 0) (w := Fin.append (α := ∀ A : ZModel.{u}, (Fin (m + 2) → A) → A)
      (fun i _ c => c i.succ.castSucc) fun _ _ c => c (Fin.last _)) (.var 0) ?_).congr fun A c => iff_of_eq (congrArg _ (funext fun i => ?_))
    · exact Fin.addCases (fun i => by simpa using UT.var _) fun i => by simpa using UT.var _
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Fin.init]
  have hΦV := (hΦ.dp ⟨V⟩).fix (Fin.cons P fun i => (d i : V))
  have h1 : HD P (sep (a : V) (Φ ⟨V⟩ (Fin.cons P fun i => (d i : V)))) :=
    .of_subset (.sep hΦ (Fin.cases (.self P) fun i => (d i).2.isOD) a.2.isOD) fun u hu => a.2.mem ((mem_sep hΦV).1 hu).1
  refine ⟨⟨_, h1⟩, fun x => ?_⟩
  rw [← SetModel.coe_mem_coe, ← SetModel.coe_mem_coe, mem_sep hΦV, hφ fun _ => x, ← rC_iff]
  refine and_congr_right fun _ => iff_of_eq (congrArg _ (funext fun i => ?_))
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- **The hereditarily ordinal definable sets are a model of ZFC.** -/
instance isZFC_HM (P : V) : IsZFC (HM P) where
  choice a hne hd := by
    have hco : ∀ {x y : HM P}, (x : V) ∈ (y : V) ↔ x ∈ y := SetModel.coe_mem_coe
    have hp : ∀ x : V, x ∈ (a : V) → pick P (fun z => z ∈ x) ∈ x := fun x hx => by
      obtain ⟨y, hy⟩ := hne ⟨x, a.2.mem hx⟩ (hco.1 hx)
      exact (pick_spec (P := P) (𝒜 := fun z => z ∈ x) ⟨y, y.2.isOD, hco.2 hy⟩).1
    have h1 : HD P (repl (a : V) fun x => pick P fun z => z ∈ x) := by
      refine .of_subset (IsOD.op₂ (F := fun _ P a => repl a fun x => pick P fun z => z ∈ x) (by prove_up) (.self P) a.2.isOD) fun u hu => ?_
      obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hu
      exact (a.2.mem hx).mem (hp x hx)
    refine ⟨⟨_, h1⟩, fun x hx => ⟨⟨_, x.2.mem (hp x (hco.2 hx))⟩, fun z => ?_⟩⟩
    rw [← hco, ← hco, Subtype.ext_iff, mem_repl]
    constructor
    · rintro ⟨⟨y, hy, h2⟩, hz⟩
      have h3 := hd ⟨y, a.2.mem hy⟩ x (hco.1 hy) hx ⟨z, hco.1 (by rw [h2]; exact hp y hy), hco.1 hz⟩
      have h4 : y = (x : V) := congrArg Subtype.val h3
      rw [h2, h4]
    · intro h2
      exact ⟨⟨x, hco.2 hx, h2⟩, h2 ▸ hp x (hco.2 hx)⟩

/-! ### Notions of an inner model -/

section Rel

variable {k : ℕ}

open Classical in
/-- The value of `F` in the model `N` at `c`, or `∅` if `c` is not in `N`. -/
noncomputable def relT (N : V → Prop) [IsZF (classSub N)] (F : ∀ A : ZModel.{u}, (Fin k → A) → A) (c : Fin k → V) : V :=
  if h : ∀ i, N (c i) then ((F ⟨classSub N⟩ fun i => ⟨c i, h i⟩ : classSub N) : V) else ∅

/-- The arguments `c` are in the model `N` and have the property `Φ` there. -/
def relP (N : V → Prop) [IsZF (classSub N)] (Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop) (c : Fin k → V) : Prop :=
  ∃ h : ∀ i, N (c i), Φ ⟨classSub N⟩ fun i => ⟨c i, h i⟩

variable {N : V → Prop} [IsZF (classSub N)] {F : ∀ A : ZModel.{u}, (Fin k → A) → A} {Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop}

theorem relT_of {c : Fin k → V} (h : ∀ i, N (c i)) : relT N F c = (F ⟨classSub N⟩ fun i => ⟨c i, h i⟩ : classSub N) := dite_eq_left h

theorem relT_of_not {c : Fin k → V} (h : ¬ ∀ i, N (c i)) : relT N F c = ∅ := dite_eq_right h

theorem relT_coe (c : Fin k → classSub N) : relT N F (fun i => (c i : V)) = (F ⟨classSub N⟩ c : classSub N) :=
  relT_of (N := N) fun i => (c i).2

omit [IsZF V] in
theorem relP_coe (c : Fin k → classSub N) : relP N Φ (fun i => (c i : V)) ↔ Φ ⟨classSub N⟩ c := ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun i => (c i).2, h⟩⟩

theorem relT_mem {c : Fin k → V} (h : ∀ i, N (c i)) : N (relT N F c) := by rw [relT_of h]; exact Subtype.property _

end Rel

section UniformRel

variable {k : ℕ} {N : ∀ A : ZModel.{u}, A → A → Prop} [∀ A P, IsZF (classSub (N A P))] (hN : UP fun A (c : Fin 2 → A) => N A (c 0) (c 1))
  {F : ∀ A : ZModel.{u}, (Fin k → A) → A} {Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop} {p : ∀ A : ZModel.{u}, (Fin n → A) → A}
  {w : Fin k → ∀ A : ZModel.{u}, (Fin n → A) → A}

include hN

/-- **Notions of a uniformly definable inner model are uniformly definable.** -/
theorem UP.relP (hΦ : UP Φ) (hp : UT p) (hw : ∀ i, UT (w i)) : UP fun A c => relP (N A (p A c)) Φ fun i => w i A c := by
  obtain ⟨φ, h⟩ := hΦ
  refine ((UP.forall_fin fun i => hN.subst (t := ![p, w i]) fun j => by fin_cases j <;> [exact hp; exact hw i]).and (UP.rC hN φ hp hw)).congr fun A c => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (rC_iff φ fun i => (⟨w i A c, h1 i⟩ : classSub (N A (p A c)))).2 ((h _ _).1 h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (h _ _).2 ((rC_iff φ fun i => (⟨w i A c, h1 i⟩ : classSub (N A (p A c)))).1 h2)⟩

theorem UT.relT (hF : UT F) (hp : UT p) (hw : ∀ i, UT (w i)) : UT fun A c => relT (N A (p A c)) F fun i => w i A c := by
  have h1 : UP fun A (c : Fin n → A) => ∀ i, N A (p A c) (w i A c) :=
    UP.forall_fin fun i => hN.subst (t := ![p, w i]) fun j => by fin_cases j <;> [exact hp; exact hw i]
  have h2 := UP.relP hN (Φ := fun A c => c (Fin.last k) = F A (Fin.init c)) hF hp.comp_init
    (w := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (n + 1) → A) → A) (fun i A c => w i A (Fin.init c)) fun A c => c (Fin.last n))
    (Fin.lastCases (by simpa using UT.var _) fun i => by simpa using (hw i).comp_init)
  refine (h2.or (h1.init.not.and (UP.eq (.var (Fin.last n)) .empty))).congr fun A c => ?_
  by_cases h : ∀ i, N A (p A (Fin.init c)) (w i A (Fin.init c))
  · have h0 := relT_of (F := F) h
    have key : ∀ g : Fin (k + 1) → classSub (N A (p A (Fin.init c))), (∀ i : Fin k, (g i.castSucc : A) = w i A (Fin.init c)) →
        (g (Fin.last k) : A) = c (Fin.last n) →
        (g (Fin.last k) = F ⟨classSub (N A (p A (Fin.init c)))⟩ (Fin.init g) ↔
          c (Fin.last n) = SetModel.relT (N A (p A (Fin.init c))) F fun i => w i A (Fin.init c)) := fun g h3 h4 => by
      have h5 : (Fin.init g : Fin k → classSub (N A (p A (Fin.init c)))) = fun i => ⟨w i A (Fin.init c), h i⟩ :=
        funext fun i => Subtype.ext (h3 i)
      rw [h0, h5, ← h4]
      exact Subtype.ext_iff
    constructor
    · intro h3
      have h4 : N A (p A (Fin.init c)) (c (Fin.last n)) := h3 ▸ relT_mem h
      have h5 : ∀ i, N A (p A (Fin.init c)) (Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (n + 1) → A) → A) (fun i A c => w i A (Fin.init c))
          (fun A c => c (Fin.last n)) i A c) := Fin.lastCases (by simpa using h4) fun i => by simpa using h i
      refine .inl ⟨h5, (key (fun i => ⟨_, h5 i⟩) ?_ ?_).2 h3⟩
      · intro i; simp
      · simp
    · rintro (⟨h3, h4⟩ | ⟨h3, -⟩)
      · refine (key (fun i => ⟨_, h3 i⟩) ?_ ?_).1 h4
        · intro i; simp
        · simp
      · exact (h3 h).elim
  · have h0 := relT_of_not (F := F) h
    refine ⟨fun h3 => .inr ⟨h, h3.trans h0⟩, ?_⟩
    rintro (⟨h3, -⟩ | ⟨-, h3⟩)
    · exact (h fun i => by simpa using h3 i.castSucc).elim
    · exact h3.trans h0.symm

end UniformRel

section RelHD

variable {k : ℕ} {F : ∀ A : ZModel.{u}, (Fin k → A) → A} {Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop}

@[defnu] theorem UT.relT_HD {p : ∀ A : ZModel.{u}, (Fin n → A) → A} {w : ∀ A : ZModel.{u}, (Fin n → A) → Fin k → A} (hF : UT F) (hp : UT p)
    (hw : ∀ i, UT fun A c => w A c i) : UT fun A c => SetModel.relT (HD (p A c)) F (w A c) :=
  UT.relT (N := fun _ P x => HD P x) (by prove_up) hF hp (w := fun i A c => w A c i) hw

@[defnu] theorem UP.relP_HD {p : ∀ A : ZModel.{u}, (Fin n → A) → A} {w : ∀ A : ZModel.{u}, (Fin n → A) → Fin k → A} (hΦ : UP Φ) (hp : UT p)
    (hw : ∀ i, UT fun A c => w A c i) : UP fun A c => SetModel.relP (HD (p A c)) Φ (w A c) :=
  UP.relP (N := fun _ P x => HD P x) (by prove_up) hΦ hp (w := fun i A c => w A c i) hw

@[defn] theorem DT.relT_HD {p : (Fin n → V) → V} {w : (Fin n → V) → Fin k → V} (hF : UT F) (hp : DT p) (hw : ∀ i, DT fun c => w c i) :
    DT fun c => SetModel.relT (HD (p c)) F (w c) :=
  ((UT.relT_HD (p := fun _ c => c 0) (w := fun _ (c : Fin (k + 1) → _) i => c i.succ) hF (.var 0) fun i => .var i.succ).dt ⟨V⟩).subst
    (t := Fin.cons p fun i c => w c i) (Fin.cases hp hw)

@[defn] theorem DP.relP_HD {p : (Fin n → V) → V} {w : (Fin n → V) → Fin k → V} (hΦ : UP Φ) (hp : DT p) (hw : ∀ i, DT fun c => w c i) :
    DP fun c => SetModel.relP (HD (p c)) Φ (w c) :=
  ((UP.relP_HD (p := fun _ c => c 0) (w := fun _ (c : Fin (k + 1) → _) i => c i.succ) hΦ (.var 0) fun i => .var i.succ).dp ⟨V⟩).subst
    (t := Fin.cons p fun i c => w c i) (Fin.cases hp hw)

end RelHD

/-! ### Sets coded by relations on ordinals -/

/-- **Codes.** Let the transitive closure of `{T}` inject into an ordinal. Then some relation `Y` on an ordinal codes `T`: each transitive model of ZF that
contains `Y` and all ordinals contains `T`. -/
theorem exists_ord_code {T α : V} (hα : IsOrd α) (h : tc (upair T T) ≼ᶜ α) : ∃ ν Y : V, IsOrd ν ∧ Y ⊆ prod ν ν ∧
    ∀ {M : Type v} [L.Structure M] [IsZF M] (e : EndEmb M V), (∀ β : V, IsOrd β → ∃ b, e b = β) → (∃ y, e y = Y) → ∃ t, e t = T := by
  obtain ⟨i, hi, hinj⟩ := h
  have htr := isTrans_tc (upair T T)
  have hT : T ∈ tc (upair T T) := subset_tc _ _ (by simp)
  generalize tc (upair T T) = S at hi hinj htr hT
  let Y : V := sep (prod (succ α) (succ α)) fun p => (∃ x y, x ∈ S ∧ y ∈ S ∧ x ∈ y ∧ p = opair (app i x) (app i y)) ∨ ∃ x, x ∈ S ∧ p = opair α (app i x)
  have hiα : ∀ {x}, x ∈ S → app i x ∈ succ α := fun hx => mem_succ.2 (.inl (hi.app_mem hx))
  have hne : ∀ {x}, x ∈ S → app i x ≠ α := fun hx h => mem_irrefl α (by have := hi.app_mem hx; rwa [h] at this)
  have hY1 : ∀ {x y}, x ∈ S → y ∈ S → (opair (app i x) (app i y) ∈ Y ↔ x ∈ y) := fun {x y} hx hy => by
    rw [mem_sep]
    constructor
    · rintro ⟨-, ⟨x', y', hx', hy', h1, h2⟩ | ⟨x', -, h2⟩⟩
      · obtain ⟨h3, h4⟩ := opair_inj.1 h2
        rwa [hinj _ _ hx hx' h3, hinj _ _ hy hy' h4]
      · exact (hne hx (opair_inj.1 h2).1).elim
    · exact fun h1 => ⟨opair_mem_prod.2 ⟨hiα hx, hiα hy⟩, .inl ⟨x, y, hx, hy, h1, rfl⟩⟩
  have hY2 : ∀ {d}, opair α d ∈ Y ↔ ∃ x, x ∈ S ∧ d = app i x := fun {d} => by
    rw [mem_sep]
    constructor
    · rintro ⟨-, ⟨x', y', hx', -, -, h2⟩ | ⟨x', hx', h2⟩⟩
      · exact (hne hx' (opair_inj.1 h2).1.symm).elim
      · exact ⟨x', hx', (opair_inj.1 h2).2⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨opair_mem_prod.2 ⟨mem_succ.2 (.inr rfl), hiα hx⟩, .inr ⟨x, hx, rfl⟩⟩
  refine ⟨succ α, Y, hα.succ, fun p hp => ((mem_sep).1 hp).1, fun {M} _ _ e he ⟨y, hy⟩ => ?_⟩
  obtain ⟨a, ha⟩ := he α hα
  -- the field of the relation in `M`
  have hD : ∀ d, d ∈ sep (ran y) (fun d => opair a d ∈ y) ↔ ∃ x, x ∈ S ∧ e d = app i x := fun d => by
    rw [mem_sep, ← hY2, ← hy, ← ha, ← e.map_opair, e.mem_iff, and_iff_right_of_imp fun h => mem_ran.2 ⟨a, h⟩]
  have hD' : ∀ {x}, x ∈ S → ∃ d, d ∈ sep (ran y) (fun d => opair a d ∈ y) ∧ e d = app i x := fun {x} hx => by
    have h1 : opair α (app i x) ∈ e y := hy ▸ hY2.2 ⟨x, hx, rfl⟩
    obtain ⟨-, d, -, -, h2⟩ := e.opair_mem.1 h1
    exact ⟨d, (hD d).2 ⟨x, hx, h2.symm⟩, h2.symm⟩
  have hR : ∀ {d d' : M} {x x' : V}, x ∈ S → x' ∈ S → e d = app i x → e d' = app i x' → (opair d d' ∈ y ↔ x ∈ x') := fun hx hx' h1 h2 => by
    rw [← e.mem_iff, e.map_opair, h1, h2, hy, hY1 hx hx']
  obtain ⟨c, hc⟩ := exists_collapse (S := sep (ran y) (fun d => opair a d ∈ y)) (R := fun d d' => opair d d' ∈ y) (by prove_def) fun B hB ⟨d₀, hd₀⟩ => by
    have hB' : ∀ x, x ∈ sep S (fun x => app i x ∈ e B) ↔ x ∈ S ∧ app i x ∈ e B := fun x => mem_sep
    obtain ⟨x₀, hx₀, h0⟩ := (hD d₀).1 (hB d₀ hd₀)
    obtain ⟨x, hx, hmin⟩ := exists_disjoint (nonempty_iff.2 ⟨x₀, (hB' x₀).2 ⟨hx₀, by rw [← h0, e.mem_iff]; exact hd₀⟩⟩)
    obtain ⟨hxS, hxB⟩ := (hB' x).1 hx
    obtain ⟨d, hd, h1⟩ := e.mem_map.1 hxB
    refine ⟨d, hd, fun d' hd' hR' => ?_⟩
    obtain ⟨x', hx', h2⟩ := (hD d').1 (hB d' hd')
    exact hmin x' ((hR hx' hxS h2 h1.symm).1 hR') ((hB' x').2 ⟨hx', by rw [← h2, e.mem_iff]; exact hd'⟩)
  have key : ∀ x, x ∈ S → app (e c) (app i x) = x := fun x hx => by
    refine mem_induction (P := fun x => x ∈ S → app (e c) (app i x) = x) (by prove_def) (fun x ih hx => ext fun z => ?_) x hx
    obtain ⟨d, hd, h1⟩ := hD' hx
    rw [← h1, ← e.map_app, e.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨d', hd', hdd, rfl⟩ := (hc d hd w).1 hw
      obtain ⟨x', hx', h2⟩ := (hD d').1 hd'
      have h3 := (hR hx' hx h2 h1).1 hdd
      rwa [e.map_app, h2, ih x' h3 hx']
    · intro hz
      have hzS := htr x hx z hz
      obtain ⟨d', hd', h2⟩ := hD' hzS
      exact ⟨app c d', (hc d hd _).2 ⟨d', hd', (hR hzS hx h2 h1).2 hz, rfl⟩, by rw [e.map_app, h2, ih z hz hzS]⟩
  obtain ⟨d, -, h1⟩ := hD' hT
  exact ⟨app c d, by rw [e.map_app, h1, key T hT]⟩

end SetModel
