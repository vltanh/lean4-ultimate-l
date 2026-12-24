module

public import UltimateL.Basic.SetTheory.Choice

/-!
# Ultrapowers of a model by a tower ultrafilter

A set `a` of `V` is seen as a set of subsets of `⋃ a`. For `c` with `⋃ a ⊆ ⋃ c`, the relation
`Pr c a` says that intersection with `⋃ a` maps `c` into `a`.

A `TowerUF V` is a family `J` of sets of `V`, not necessarily in `V`, that is directed for `Pr` and
decides every subset of its members, such as the generic filter of a stationary tower. The ultrapower `J.Ult` consists of the functions of `V` with
domain in `J`, up to equality on a member of `J`. Łoś's theorem is `TowerUF.los`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section Pr

variable [IsZ V] {a b c : V} {n : ℕ}

/-- Intersection with `⋃ a` maps `c` into `a`, and `⋃ a ⊆ ⋃ c`. -/
def Pr (c a : V) : Prop := sUnion a ⊆ sUnion c ∧ ∀ x, x ∈ c → x ∩ sUnion a ∈ a

@[defn] protected theorem DP.pr {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => Pr (f c) (g c) := by unfold Pr; prove_def

theorem subset_sUnion {x a : V} (h : x ∈ a) : x ⊆ sUnion a := fun _ hz => mem_sUnion.2 ⟨x, h, hz⟩

theorem inter_eq_left_of {x y : V} (h : x ⊆ y) : x ∩ y = x := ext fun z => by
  rw [mem_inter]; exact ⟨fun h => h.1, fun hz => ⟨hz, h z hz⟩⟩

theorem inter_inter_of {x y z : V} (h : z ⊆ y) : x ∩ y ∩ z = x ∩ z := ext fun w => by
  simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h' => ⟨⟨h'.1, h w h'.2⟩, h'.2⟩⟩

theorem Pr.refl (a : V) : Pr a a :=
  ⟨Subset.refl _, fun x hx => by rwa [inter_eq_left_of (subset_sUnion hx)]⟩

theorem Pr.trans (h : Pr c b) (h' : Pr b a) : Pr c a :=
  ⟨Subset.trans h'.1 h.1, fun x hx => by
    have := h'.2 _ (h.2 x hx); rwa [inter_inter_of h'.1] at this⟩

end Pr

variable (V) in
/-- A directed family of sets of `V` that decides every subset of its members. -/
structure TowerUF [IsZF V] where
  /-- The members of the family. -/
  J : Set V
  exists_mem : ∃ a, a ∈ J
  empty_notMem : (∅ : V) ∉ J
  dir : ∀ a b, a ∈ J → b ∈ J → ∃ c, c ∈ J ∧ Pr c a ∧ Pr c b
  ultra : ∀ a, a ∈ J → ∀ D : V, ∃ b, b ∈ J ∧ Pr b a ∧
    ((∀ x, x ∈ b → x ∩ sUnion a ∈ D) ∨ ∀ x, x ∈ b → x ∩ sUnion a ∉ D)

namespace TowerUF

variable [IsZF V] (J : TowerUF V)

/-- The functions of `V` with domain in the family. -/
def Fnc : Type u := {f : V // ∃ a, a ∈ J.J ∧ IsFn f a}

variable {J}

/-- The domain of a function of the ultrapower. -/
noncomputable def Fnc.dm (f : J.Fnc) : V := dom f.1

theorem Fnc.isFn (f : J.Fnc) : IsFn f.1 f.dm := by
  obtain ⟨a, -, h⟩ := f.2
  rw [Fnc.dm, h.dom_eq]; exact h

theorem Fnc.dm_mem (f : J.Fnc) : f.dm ∈ J.J := by
  obtain ⟨a, ha, h⟩ := f.2
  rw [Fnc.dm, h.dom_eq]; exact ha

/-- The value of a function at a set, through its intersection with the union of the domain. -/
noncomputable def Fnc.ev (f : J.Fnc) (x : V) : V := app f.1 (x ∩ sUnion f.dm)

theorem Fnc.ev_def {n : ℕ} (f : J.Fnc) {g : (Fin n → V) → V} (hg : DT g) :
    DT fun c => f.ev (g c) := by unfold Fnc.ev; prove_def

theorem Fnc.ev_inter (f : J.Fnc) {c x : V} (h : Pr c f.dm) : f.ev (x ∩ sUnion c) = f.ev x := by
  rw [Fnc.ev, inter_inter_of h.1]; rfl

theorem Fnc.ev_eq (f : J.Fnc) {x : V} (h : x ∈ f.dm) : f.ev x = app f.1 x := by
  rw [Fnc.ev, inter_eq_left_of (subset_sUnion h)]

variable (J)

/-- The function of the family given by a definable operation. -/
noncomputable def fnOf (a : V) (ha : a ∈ J.J) (F : V → V)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : J.Fnc :=
  ⟨lam a F, a, ha, isFn_lam a hF⟩

theorem fnOf_dm {a : V} (ha : a ∈ J.J) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) :
    (J.fnOf a ha F hF).dm = a := (isFn_lam a hF).dom_eq

theorem fnOf_ev {a : V} (ha : a ∈ J.J) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) {c x : V}
    (hc : Pr c a) (hx : x ∈ c) : (J.fnOf a ha F hF).ev x = F (x ∩ sUnion a) := by
  rw [Fnc.ev, fnOf_dm]; exact app_lam (hc.2 x hx) hF

/-- The property `P` of the values of finitely many functions holds almost everywhere. -/
def AE {n : ℕ} (P : (Fin n → V) → Prop) (f : Fin n → J.Fnc) : Prop :=
  ∃ c, c ∈ J.J ∧ (∀ i, Pr c (f i).dm) ∧ ∀ x, x ∈ c → P fun i => (f i).ev x

variable {J}

/-- A member of the family below finitely many. -/
theorem exists_common {n : ℕ} (f : Fin n → J.Fnc) (a : V) (ha : a ∈ J.J) :
    ∃ c, c ∈ J.J ∧ Pr c a ∧ ∀ i, Pr c (f i).dm := by
  induction n with
  | zero => exact ⟨a, ha, .refl a, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨c, hc, h1, h2⟩ := ih fun i => f i.castSucc
    obtain ⟨d, hd, h3, h4⟩ := J.dir c _ hc (f (Fin.last n)).dm_mem
    exact ⟨d, hd, h3.trans h1, Fin.lastCases h4 fun i => h3.trans (h2 i)⟩

theorem AE.below {n : ℕ} {P : (Fin n → V) → Prop} {f : Fin n → J.Fnc} {c d : V}
    (hc : ∀ i, Pr c (f i).dm) (h : ∀ x, x ∈ c → P fun i => (f i).ev x) (hd : Pr d c) :
    ∀ x, x ∈ d → P fun i => (f i).ev x := fun x hx => by
  have := h _ (hd.2 x hx)
  have e : ∀ i, (f i).ev (x ∩ sUnion c) = (f i).ev x := fun i => (f i).ev_inter (hc i)
  simpa only [e] using this

theorem AE.and {n : ℕ} {P Q : (Fin n → V) → Prop} {f : Fin n → J.Fnc} (h : J.AE P f)
    (h' : J.AE Q f) : J.AE (fun v => P v ∧ Q v) f := by
  obtain ⟨c, hc, h1, h2⟩ := h
  obtain ⟨d, hd, h3, h4⟩ := h'
  obtain ⟨e, he, h5, h6⟩ := J.dir c d hc hd
  exact ⟨e, he, fun i => h5.trans (h1 i), fun x hx =>
    ⟨AE.below h1 h2 h5 x hx, AE.below h3 h4 h6 x hx⟩⟩

theorem AE.mono {n : ℕ} {P Q : (Fin n → V) → Prop} {f : Fin n → J.Fnc} (h : J.AE P f)
    (h' : ∀ v, P v → Q v) : J.AE Q f :=
  let ⟨c, hc, h1, h2⟩ := h; ⟨c, hc, h1, fun x hx => h' _ (h2 x hx)⟩

theorem not_aE_false {n : ℕ} {f : Fin n → J.Fnc} : ¬ J.AE (fun _ => False) f := by
  rintro ⟨c, hc, -, h⟩
  exact J.empty_notMem (eq_empty_iff.2 (fun x hx => h x hx) ▸ hc)

/-- A definable property holds almost everywhere or fails almost everywhere. -/
theorem aE_or_not {n : ℕ} {P : (Fin n → V) → Prop} (hP : DP P) (f : Fin n → J.Fnc) :
    J.AE P f ∨ J.AE (fun v => ¬ P v) f := by
  obtain ⟨a, ha⟩ := J.exists_mem
  obtain ⟨c, hc, -, h⟩ := exists_common f a ha
  have hd : DP fun d : Fin 1 → V => P fun i => (f i).ev (d 0) :=
    hP.subst (t := fun i d => (f i).ev (d 0)) fun i => (f i).ev_def (.var 0)
  obtain ⟨b, hb, h1, h2⟩ := J.ultra c hc (sep c fun x => P fun i => (f i).ev x)
  have key : ∀ x, x ∈ b → (x ∩ sUnion c ∈ sep c (fun x => P fun i => (f i).ev x) ↔
      P fun i => (f i).ev x) := fun x hx => by
    have e : ∀ i, (f i).ev (x ∩ sUnion c) = (f i).ev x := fun i => (f i).ev_inter (h i)
    rw [mem_sep hd, and_iff_right (h1.2 x hx)]
    simp only [e]
  rcases h2 with h2 | h2
  · exact .inl ⟨b, hb, fun i => h1.trans (h i), fun x hx => (key x hx).1 (h2 x hx)⟩
  · exact .inr ⟨b, hb, fun i => h1.trans (h i), fun x hx h' => h2 x hx ((key x hx).2 h')⟩

theorem aE_not_iff {n : ℕ} {P : (Fin n → V) → Prop} (hP : DP P) (f : Fin n → J.Fnc) :
    J.AE (fun v => ¬ P v) f ↔ ¬ J.AE P f :=
  ⟨fun h h' => not_aE_false ((h.and h').mono fun _ h => h.1 h.2), (aE_or_not hP f).resolve_left⟩

theorem aE_two {P : V → V → Prop} (f g : J.Fnc) : J.AE (fun v : Fin 2 → V => P (v 0) (v 1)) ![f, g] ↔
    ∃ c, c ∈ J.J ∧ Pr c f.dm ∧ Pr c g.dm ∧ ∀ x, x ∈ c → P (f.ev x) (g.ev x) := by
  constructor
  · rintro ⟨c, hc, h1, h2⟩; exact ⟨c, hc, h1 0, h1 1, h2⟩
  · rintro ⟨c, hc, h1, h2, h3⟩
    exact ⟨c, hc, fun i => by fin_cases i <;> assumption, h3⟩

variable (J)

/-- Equality of functions almost everywhere. -/
def setoid : Setoid J.Fnc where
  r f g := ∃ c, c ∈ J.J ∧ Pr c f.dm ∧ Pr c g.dm ∧ ∀ x, x ∈ c → f.ev x = g.ev x
  iseqv := by
    refine ⟨fun f => ⟨_, f.dm_mem, .refl _, .refl _, fun _ _ => rfl⟩, ?_, ?_⟩
    · rintro f g ⟨c, hc, h1, h2, h3⟩; exact ⟨c, hc, h2, h1, fun x hx => (h3 x hx).symm⟩
    · rintro f g h ⟨c, hc, h1, h2, h3⟩ ⟨d, hd, h4, h5, h6⟩
      obtain ⟨e, he, h7, h8⟩ := J.dir c d hc hd
      refine ⟨e, he, h7.trans h1, h8.trans h5, fun x hx => ?_⟩
      have h9 := h3 _ (h7.2 x hx)
      have h10 := h6 _ (h8.2 x hx)
      rw [f.ev_inter h1, g.ev_inter h2] at h9
      rw [g.ev_inter h4, h.ev_inter h5] at h10
      exact h9.trans h10

/-- The ultrapower. -/
def Ult : Type u := Quotient J.setoid

/-- The class of a function. -/
def cls (f : J.Fnc) : J.Ult := Quotient.mk J.setoid f

theorem cls_surjective : Function.Surjective J.cls := Quotient.mk_surjective

variable {J} in
theorem cls_eq {f g : J.Fnc} : J.cls f = J.cls g ↔
    ∃ c, c ∈ J.J ∧ Pr c f.dm ∧ Pr c g.dm ∧ ∀ x, x ∈ c → f.ev x = g.ev x :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Membership in the ultrapower. -/
def memUlt : J.Ult → J.Ult → Prop :=
  Quotient.lift₂ (fun f g => ∃ c, c ∈ J.J ∧ Pr c f.dm ∧ Pr c g.dm ∧ ∀ x, x ∈ c → f.ev x ∈ g.ev x) <| by
    have key : ∀ f g f' g' : J.Fnc, J.setoid.r f f' → J.setoid.r g g' →
        (∃ c, c ∈ J.J ∧ Pr c f.dm ∧ Pr c g.dm ∧ ∀ x, x ∈ c → f.ev x ∈ g.ev x) →
        ∃ c, c ∈ J.J ∧ Pr c f'.dm ∧ Pr c g'.dm ∧ ∀ x, x ∈ c → f'.ev x ∈ g'.ev x := by
      rintro f g f' g' ⟨c, hc, h1, h2, h3⟩ ⟨d, hd, h4, h5, h6⟩ ⟨e, he, h7, h8, h9⟩
      obtain ⟨k, hk, hkc, hkd⟩ := J.dir c d hc hd
      obtain ⟨l, hl, hlk, hle⟩ := J.dir k e hk he
      refine ⟨l, hl, (hlk.trans hkc).trans h2, (hlk.trans hkd).trans h5, fun x hx => ?_⟩
      have h10 := h3 _ ((hlk.trans hkc).2 x hx)
      have h11 := h6 _ ((hlk.trans hkd).2 x hx)
      have h12 := h9 _ (hle.2 x hx)
      rw [f.ev_inter h1, f'.ev_inter h2] at h10
      rw [g.ev_inter h4, g'.ev_inter h5] at h11
      rw [f.ev_inter h7, g.ev_inter h8] at h12
      rwa [← h10, ← h11]
    exact fun f g f' g' h h' => propext
      ⟨key f g f' g' h h', key f' g' f g (J.setoid.symm h) (J.setoid.symm h')⟩

instance : L.Structure J.Ult where
  funMap f := f.elim
  RelMap | .mem => fun w => J.memUlt (w 0) (w 1)

variable {J} in
theorem cls_mem {f g : J.Fnc} : J.cls f ∈ J.cls g ↔
    ∃ c, c ∈ J.J ∧ Pr c f.dm ∧ Pr c g.dm ∧ ∀ x, x ∈ c → f.ev x ∈ g.ev x := Iff.rfl

/-- The function with domain `a` and constant value `x`. -/
noncomputable def cst (x : V) : J.Fnc := J.fnOf J.exists_mem.choose J.exists_mem.choose_spec fun _ => x

theorem cst_ev (x : V) {c z : V} (hc : Pr c (J.cst x).dm) (hz : z ∈ c) : (J.cst x).ev z = x :=
  J.fnOf_ev J.exists_mem.choose_spec _ (by rwa [cst, fnOf_dm] at hc) hz

/-- The embedding of `V` in its ultrapower. -/
noncomputable def j (x : V) : J.Ult := J.cls (J.cst x)

end TowerUF

namespace TowerUF

variable [IsZFC V] (J : TowerUF V)

variable {J}

variable (J)

variable {J}

variable (J)

/-- **Łoś's theorem.** -/
theorem los {n : ℕ} (φ : L.BoundedFormula Empty n) (f : Fin n → J.Fnc) :
    φ.Realize Empty.elim (fun i => J.cls (f i)) ↔ J.AE (fun v => φ.Realize Empty.elim v) f := by
  have hsub : ∀ {n : ℕ} (P : V → V → Prop) (f : Fin n → J.Fnc) (i j : Fin n),
      (∃ c, c ∈ J.J ∧ Pr c (f i).dm ∧ Pr c (f j).dm ∧ ∀ x, x ∈ c → P ((f i).ev x) ((f j).ev x)) ↔
        J.AE (fun v => P (v i) (v j)) f := by
    intro n P f i j
    constructor
    · rintro ⟨c, hc, h1, h2, h3⟩
      obtain ⟨d, hd, h4, h5⟩ := exists_common f c hc
      refine ⟨d, hd, h5, fun x hx => ?_⟩
      have := h3 _ (h4.2 x hx)
      rwa [(f i).ev_inter h1, (f j).ev_inter h2] at this
    · rintro ⟨c, hc, h1, h2⟩; exact ⟨c, hc, h1 i, h1 j, h2⟩
  have hterm : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)), ∃ i, t = Term.var (Sum.inr i) := by
    intro n t
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact ⟨i, rfl⟩
    | func f _ => exact f.elim
  induction φ with
  | falsum => exact ⟨fun h => h.elim, fun h => not_aE_false h⟩
  | equal t₁ t₂ =>
    obtain ⟨i, rfl⟩ := hterm t₁
    obtain ⟨j, rfl⟩ := hterm t₂
    exact cls_eq.trans (hsub (· = ·) f i j)
  | rel r ts =>
    cases r
    obtain ⟨i, hi⟩ := hterm (ts 0)
    obtain ⟨j, hj⟩ := hterm (ts 1)
    have h1 : ∀ {W : Type u} [L.Structure W] (w : Fin _ → W),
        (BoundedFormula.rel Rel.mem ts : L.BoundedFormula Empty _).Realize Empty.elim w ↔
          w i ∈ w j := by
      intro W _ w
      change Structure.RelMap (L := L) (M := W) Rel.mem _ ↔ Structure.RelMap (L := L) (M := W) Rel.mem _
      refine iff_of_eq (congrArg _ (funext fun k => ?_))
      fin_cases k
      · change (ts 0).realize _ = _; rw [hi]; rfl
      · change (ts 1).realize _ = _; rw [hj]; rfl
    rw [h1]
    simp only [h1]
    exact cls_mem.trans (hsub (· ∈ ·) f i j)
  | imp φ ψ ih₁ ih₂ =>
    refine (BoundedFormula.realize_imp.trans (imp_congr (ih₁ f) (ih₂ f))).trans ?_
    constructor
    · intro h
      rcases aE_or_not (DP.of_formula φ) f with h1 | h1
      · exact (h h1).mono fun v h _ => h
      · exact h1.mono fun v h h' => (h h').elim
    · intro h h'
      exact (h.and h').mono fun v h => h.1 h.2
  | @all k φ ih =>
    have hsnoc : ∀ g : J.Fnc, (Fin.snoc (fun i => J.cls (f i)) (J.cls g) : Fin (k + 1) → J.Ult) =
        fun i => J.cls ((Fin.snoc f g : Fin (k + 1) → J.Fnc) i) := fun g => by
      ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have hsnoc' : ∀ (g : J.Fnc) (x : V), (fun i => ((Fin.snoc f g : Fin (k + 1) → J.Fnc) i).ev x) =
        Fin.snoc (fun i => (f i).ev x) (g.ev x) := fun g x => by
      ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    rw [BoundedFormula.realize_all, J.cls_surjective.forall]
    simp only [hsnoc, ih]
    constructor
    · intro h
      refine (aE_or_not (DP.of_formula φ.all) f).resolve_right ?_
      rintro ⟨c, hc, h1, h2⟩
      -- choose counterexamples
      have hd : DP fun d : Fin 2 → V =>
          ¬ φ.Realize Empty.elim (Fin.snoc (fun i => (f i).ev (d 0)) (d 1) : Fin (k + 1) → V) := by
        refine DP.not (((DP.of_formula φ).subst (t := Fin.snoc (α := fun _ => (Fin 2 → V) → V)
          (fun i d => (f i).ev (d 0)) fun d => d 1) ?_).congr fun d => iff_of_eq (congrArg _ ?_))
        · refine Fin.lastCases ?_ fun i => ?_
          · simpa using DT.var (V := V) (1 : Fin 2)
          · simpa using (f i).ev_def (DT.var (V := V) (0 : Fin 2))
        · ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun x y => ¬ φ.Realize Empty.elim
        (Fin.snoc (fun i => (f i).ev x) y : Fin (k + 1) → V)) c (fun x hx => by
          have := h2 x hx
          beta_reduce at this
          rw [BoundedFormula.realize_all] at this
          push Not at this; exact this) hd
      let g' : J.Fnc := ⟨g, c, hc, hg⟩
      have hg'd : g'.dm = c := hg.dom_eq
      obtain ⟨d, hdJ, h3, h4⟩ := h g'
      obtain ⟨e, he, h5, h6⟩ := J.dir c d hc hdJ
      have hne : ∃ x, x ∈ e := nonempty_iff.1 fun h => J.empty_notMem (h ▸ he)
      obtain ⟨x, hx⟩ := hne
      have h7 := AE.below h3 h4 h6 x hx
      have h8 := hg' _ (h5.2 x hx)
      simp only [hsnoc'] at h7
      have h9 : g'.ev x = app g (x ∩ sUnion c) := by rw [Fnc.ev, hg'd]
      rw [h9] at h7
      have e : ∀ i, (f i).ev (x ∩ sUnion c) = (f i).ev x := fun i => (f i).ev_inter (h1 i)
      simp only [e] at h8
      exact h8 h7
    · rintro ⟨c, hc, h1, h2⟩ g
      obtain ⟨d, hd, h3, h4⟩ := J.dir c _ hc g.dm_mem
      refine ⟨d, hd, Fin.lastCases (by simpa using h4) fun i => by simpa using h3.trans (h1 i),
        fun x hx => ?_⟩
      simp only [hsnoc']
      exact BoundedFormula.realize_all.1 (AE.below h1 h2 h3 x hx) _

/-- The embedding of a model in its ultrapower is elementary. -/
theorem realize_j {n : ℕ} (φ : L.BoundedFormula Empty n) (v : Fin n → V) :
    φ.Realize Empty.elim (fun i => J.j (v i)) ↔ φ.Realize Empty.elim v := by
  refine (J.los φ fun i => J.cst (v i)).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨c, hc, h1, h2⟩
    obtain ⟨x, hx⟩ := nonempty_iff.1 fun h => J.empty_notMem (h ▸ hc)
    have := h2 x hx
    have e : ∀ i, (J.cst (v i)).ev x = v i := fun i => J.cst_ev (v i) (h1 i) hx
    simpa only [e] using this
  · obtain ⟨c, hc, -, h1⟩ := exists_common (fun i => J.cst (v i)) _ J.exists_mem.choose_spec
    refine ⟨c, hc, h1, fun x hx => ?_⟩
    have e : ∀ i, (J.cst (v i)).ev x = v i := fun i => J.cst_ev (v i) (h1 i) hx
    simpa only [e] using h

instance : IsZFC J.Ult := by
  have h : J.Ult ⊨ ZFC := (Theory.model_iff _).2 fun φ hφ => by
    have h1 := (J.realize_j (φ : L.BoundedFormula Empty 0) default).2 (by
      have := (Theory.model_iff _).1 (models_ZFC (V := V)) φ hφ
      rw [Sentence.Realize, Formula.Realize] at this
      convert this using 1)
    rw [Sentence.Realize, Formula.Realize]
    convert h1 using 1
  infer_instance

end TowerUF

end SetModel
