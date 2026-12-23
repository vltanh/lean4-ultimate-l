module

public import UltimateL.Basic.SetTheory.Stationary
public import UltimateL.Basic.SetTheory.Supercompact
public import UltimateL.Basic.SetTheory.Levy

/-!
# End embeddings

An end embedding of a model `W` in a model `U` is an isomorphism of `W` with a transitive class of `U`: it
preserves and reflects membership, and its range contains the elements of its members. Bounded
notions are absolute for it. The file proves this for the notions used in the library, each as an equation
`e (F x) = F (e x)` or an equivalence, for operations defined by recursion on membership
(`EndEmb.map_recV`), and for all bounded formulas (`EndEmb.realize_delta0`).

The embedding is `Full` when its range also contains the subsets of its members. Then the power set
and the notions that quantify over functions between given sets are absolute as well: injections,
stationarity, inaccessibility, normal measures.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

/-- An isomorphism of `W` with a transitive class of `U`. -/
structure EndEmb (W : Type u) (U : Type v) [L.Structure W] [L.Structure U] where
  /-- The underlying map. -/
  toFun : W → U
  mem_iff' : ∀ x y, toFun x ∈ toFun y ↔ x ∈ y
  inj : Function.Injective toFun
  exists_eq' : ∀ x u, u ∈ toFun x → ∃ w, u = toFun w

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U]

instance : CoeFun (EndEmb W U) fun _ => W → U := ⟨toFun⟩

variable (e : EndEmb W U)

@[simp] theorem mem_iff {x y : W} : e x ∈ e y ↔ x ∈ y := e.mem_iff' x y

@[simp] theorem eq_iff {x y : W} : e x = e y ↔ x = y := e.inj.eq_iff

theorem mem_map {x : W} {u : U} : u ∈ e x ↔ ∃ w, w ∈ x ∧ u = e w := by
  constructor
  · intro h
    obtain ⟨w, rfl⟩ := e.exists_eq' x u h
    exact ⟨w, e.mem_iff.1 h, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact e.mem_iff.2 hw

theorem forall_mem {x : W} {P : U → Prop} : (∀ u, u ∈ e x → P u) ↔ ∀ w, w ∈ x → P (e w) :=
  ⟨fun h w hw => h _ (e.mem_iff.2 hw), fun h u hu => by
    obtain ⟨w, hw, rfl⟩ := e.mem_map.1 hu; exact h w hw⟩

theorem exists_mem {x : W} {P : U → Prop} : (∃ u, u ∈ e x ∧ P u) ↔ ∃ w, w ∈ x ∧ P (e w) :=
  ⟨fun ⟨u, hu, h⟩ => by obtain ⟨w, hw, rfl⟩ := e.mem_map.1 hu; exact ⟨w, hw, h⟩,
    fun ⟨w, hw, h⟩ => ⟨_, e.mem_iff.2 hw, h⟩⟩

/-- The composition of end embeddings. -/
def comp {T : Type*} [L.Structure T] (e : EndEmb W U) (d : EndEmb T W) : EndEmb T U where
  toFun x := e (d x)
  mem_iff' x y := by simp
  inj := e.inj.comp d.inj
  exists_eq' x u hu := by
    obtain ⟨w, hw, rfl⟩ := e.mem_map.1 hu
    obtain ⟨t, -, rfl⟩ := d.mem_map.1 hw
    exact ⟨t, rfl⟩

@[simp] theorem comp_apply {T : Type*} [L.Structure T] (e : EndEmb W U) (d : EndEmb T W) (x : T) :
    e.comp d x = e (d x) := rfl

/-- The identity. -/
def id (W : Type u) [L.Structure W] : EndEmb W W := ⟨fun x => x, fun _ _ => Iff.rfl, fun _ _ h => h, fun _ u _ => ⟨u, rfl⟩⟩

@[simp] theorem id_apply (x : W) : EndEmb.id W x = x := rfl

/-- Bounded formulas are absolute. -/
theorem realize_delta0 {n : ℕ} {φ : L.BoundedFormula Empty n} (hφ : IsDelta0 φ) :
    ∀ c : Fin n → W, φ.Realize Empty.elim (fun i => e (c i)) ↔ φ.Realize Empty.elim c := by
  have ht : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)), ∃ i, t = Term.var (Sum.inr i) := by
    intro n t
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact ⟨i, rfl⟩
    | func f _ => exact f.elim
  induction hφ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t =>
    intro c
    obtain ⟨i, rfl⟩ := ht s
    obtain ⟨j, rfl⟩ := ht t
    exact e.eq_iff
  | mem s t =>
    intro c
    obtain ⟨i, rfl⟩ := ht s
    obtain ⟨j, rfl⟩ := ht t
    simp
  | imp _ _ ih₁ ih₂ =>
    exact fun c => BoundedFormula.realize_imp.trans
      ((imp_congr (ih₁ c) (ih₂ c)).trans BoundedFormula.realize_imp.symm)
  | @ball n i φ _ ih =>
    intro c
    have hs : ∀ w : W, (Fin.snoc (fun i => e (c i)) (e w) : Fin (n + 1) → U) =
        fun j => e ((Fin.snoc c w : Fin (n + 1) → W) j) := fun w => by
      ext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    simp only [BoundedFormula.realize_imp, realize_memF, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
      Fin.snoc_castSucc]
    rw [e.forall_mem (P := fun u => φ.Realize Empty.elim (Fin.snoc (fun i => e (c i)) u : Fin (n + 1) → U))]
    exact forall_congr' fun w => imp_congr_right fun _ => by rw [hs, ih]

section Z

variable [IsZ W] [IsZ U]

omit [IsZ W] in
theorem eq_of {x : W} {y : U} (h : ∀ u, u ∈ y ↔ ∃ w, w ∈ x ∧ u = e w) : e x = y :=
  ext fun u => by rw [e.mem_map, h]

omit [IsZ W] [IsZ U] in
@[simp] theorem subset_iff {x y : W} : e x ⊆ e y ↔ x ⊆ y := by
  rw [subset_def, e.forall_mem]; simp [subset_def]

@[simp] theorem map_empty : e ∅ = ∅ := e.eq_of fun u => by simp

@[simp] theorem map_upair (x y : W) : e (upair x y) = upair (e x) (e y) := e.eq_of fun u => by
  simp only [mem_upair]
  constructor
  · rintro (rfl | rfl) <;> exact ⟨_, by simp, rfl⟩
  · rintro ⟨w, rfl | rfl, rfl⟩ <;> simp

@[simp] theorem map_opair (x y : W) : e (opair x y) = opair (e x) (e y) := by simp [opair]

@[simp] theorem map_sUnion (x : W) : e (sUnion x) = sUnion (e x) := e.eq_of fun u => by
  simp only [mem_sUnion]
  rw [e.exists_mem (P := fun y => u ∈ y)]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨w, hw, rfl⟩ := e.mem_map.1 h
    exact ⟨w, ⟨y, hy, hw⟩, rfl⟩
  · rintro ⟨w, ⟨y, hy, hw⟩, rfl⟩; exact ⟨y, hy, e.mem_iff.2 hw⟩

@[simp] theorem map_union (x y : W) : e (x ∪ y) = e x ∪ e y := e.eq_of fun u => by
  simp only [mem_union, e.mem_map]
  constructor
  · rintro (⟨w, h, rfl⟩ | ⟨w, h, rfl⟩) <;> exact ⟨w, by simp [h], rfl⟩
  · rintro ⟨w, h | h, rfl⟩ <;> simp [h]

theorem map_sep {x : W} {P : W → Prop} {P' : U → Prop} (h : ∀ w, w ∈ x → (P' (e w) ↔ P w))
    (hP : DP fun c : Fin 1 → W => P (c 0) := by prove_def)
    (hP' : DP fun c : Fin 1 → U => P' (c 0) := by prove_def) : e (sep x P) = sep (e x) P' :=
  e.eq_of fun u => by
    rw [mem_sep hP']
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨w, hw, rfl⟩ := e.mem_map.1 h1
      exact ⟨w, (mem_sep hP).2 ⟨hw, (h w hw).1 h2⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_sep hP).1 hw
      exact ⟨e.mem_iff.2 h1, (h w h1).2 h2⟩

@[simp] theorem map_inter (x y : W) : e (x ∩ y) = e x ∩ e y := e.eq_of fun u => by
  simp only [mem_inter, e.mem_map]
  constructor
  · rintro ⟨⟨w, h, rfl⟩, w', h', h2⟩
    exact ⟨w, ⟨h, e.inj h2 ▸ h'⟩, rfl⟩
  · rintro ⟨w, ⟨h, h'⟩, rfl⟩; exact ⟨⟨w, h, rfl⟩, w, h', rfl⟩

@[simp] theorem map_sdiff (x y : W) : e (x \ y) = e x \ e y := e.eq_of fun u => by
  simp only [mem_sdiff, e.mem_map]
  constructor
  · rintro ⟨⟨w, h, rfl⟩, h'⟩
    exact ⟨w, ⟨h, fun h2 => h' ⟨w, h2, rfl⟩⟩, rfl⟩
  · rintro ⟨w, ⟨h, h'⟩, rfl⟩
    exact ⟨⟨w, h, rfl⟩, fun ⟨w', h2, h3⟩ => h' (e.inj h3 ▸ h2)⟩

@[simp] theorem map_succ (x : W) : e (succ x) = succ (e x) := by simp [succ]

@[simp] theorem map_prod (x y : W) : e (prod x y) = prod (e x) (e y) := e.eq_of fun u => by
  rw [mem_prod]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    obtain ⟨a, ha', rfl⟩ := e.mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := e.mem_map.1 hb
    exact ⟨opair a b, by simp [ha', hb'], by simp⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hw
    exact ⟨e a, e b, by simpa, by simpa, by simp⟩

theorem opair_mem {r : W} {a b : U} : opair a b ∈ e r ↔ ∃ x y, opair x y ∈ r ∧ a = e x ∧ b = e y := by
  constructor
  · intro h
    obtain ⟨w, hw, h1⟩ := e.mem_map.1 h
    have ha : a ∈ sUnion (sUnion (e r)) := mem_sUnion_sUnion_left h
    have hb : b ∈ sUnion (sUnion (e r)) := mem_sUnion_sUnion_right h
    rw [← map_sUnion, ← map_sUnion] at ha hb
    obtain ⟨x, -, rfl⟩ := e.mem_map.1 ha
    obtain ⟨y, -, rfl⟩ := e.mem_map.1 hb
    rw [← map_opair, e.eq_iff] at h1
    exact ⟨x, y, h1 ▸ hw, rfl, rfl⟩
  · rintro ⟨x, y, h, rfl, rfl⟩; rwa [← map_opair, e.mem_iff]

theorem opair_eq {x : W} {a b : U} (h : e x = opair a b) : ∃ y z, x = opair y z ∧ a = e y ∧ b = e z := by
  have h1 : opair a b ∈ e (upair x x) := by simp [h]
  obtain ⟨y, z, h2, rfl, rfl⟩ := e.opair_mem.1 h1
  exact ⟨y, z, (by simpa using h2 : opair y z = x).symm, rfl, rfl⟩

@[simp] theorem map_dom (r : W) : e (dom r) = dom (e r) := e.eq_of fun u => by
  simp only [mem_dom, e.opair_mem]
  constructor
  · rintro ⟨-, x, y, h, rfl, rfl⟩; exact ⟨x, ⟨y, h⟩, rfl⟩
  · rintro ⟨x, ⟨y, h⟩, rfl⟩; exact ⟨e y, x, y, h, rfl, rfl⟩

@[simp] theorem map_ran (r : W) : e (ran r) = ran (e r) := e.eq_of fun u => by
  simp only [mem_ran, e.opair_mem]
  constructor
  · rintro ⟨-, x, y, h, rfl, rfl⟩; exact ⟨y, ⟨x, h⟩, rfl⟩
  · rintro ⟨y, ⟨x, h⟩, rfl⟩; exact ⟨e x, x, y, h, rfl, rfl⟩

@[simp] theorem map_app (f x : W) : e (app f x) = app (e f) (e x) := by
  rw [app, map_sUnion, app, e.map_sep (P' := fun y => opair (e x) y ∈ e f) fun w _ => by
    rw [← map_opair, e.mem_iff], map_ran]

@[simp] theorem isFunc_iff {f x y : W} : IsFunc (e f) (e x) (e y) ↔ IsFunc f x y := by
  unfold IsFunc
  rw [← map_prod, e.subset_iff, e.forall_mem]
  refine and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨a', b, hb, h1, rfl⟩ := e.opair_mem.1 hb
    cases e.inj h1
    exact ⟨b, hb, fun b' hb' => e.inj (h _ (by rwa [← map_opair, e.mem_iff]))⟩
  · rintro ⟨b, hb, h⟩
    refine ⟨e b, by rwa [← map_opair, e.mem_iff], fun b' hb' => ?_⟩
    obtain ⟨a', b', hb', h1, rfl⟩ := e.opair_mem.1 hb'
    cases e.inj h1
    rw [h _ hb']

@[simp] theorem isFn_iff {f x : W} : IsFn (e f) (e x) ↔ IsFn f x := by
  unfold IsFn; rw [← map_ran, isFunc_iff]

omit [IsZ W] [IsZ U] in
@[simp] theorem isTrans_iff {x : W} : IsTrans (e x) ↔ IsTrans x := by
  unfold IsTrans; rw [e.forall_mem]; simp

@[simp] theorem isInj_iff {f x y : W} : IsInj (e f) (e x) (e y) ↔ IsInj f x y := by
  unfold IsInj
  rw [isFunc_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h a b ha hb hab
    exact e.inj (h _ _ (e.mem_iff.2 ha) (e.mem_iff.2 hb) (by rw [← map_app, ← map_app, hab]))
  · intro h a b ha hb hab
    obtain ⟨a, ha', rfl⟩ := e.mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := e.mem_map.1 hb
    rw [← map_app, ← map_app, e.eq_iff] at hab
    rw [h a b ha' hb' hab]

@[simp] theorem map_omega : e omega = omega := by
  have h1 : IsInductive (e omega) := ⟨by rw [← e.map_empty, e.mem_iff]; exact empty_mem_omega,
    fun x hx => by
      obtain ⟨w, hw, rfl⟩ := e.mem_map.1 hx
      rw [← map_succ, e.mem_iff]; exact succ_mem_omega hw⟩
  refine Subset.antisymm (fun u hu => ?_) fun u hu => mem_omega.1 hu _ h1
  by_contra hcon
  obtain ⟨u', hu', hmin⟩ := exists_disjoint (x := e omega \ omega) (nonempty_iff.2 ⟨u, by simp [hu, hcon]⟩)
  obtain ⟨h2, h3⟩ := mem_sdiff.1 hu'
  obtain ⟨k, hk, rfl⟩ := e.mem_map.1 h2
  have hc : k = ∅ ∨ ∃ j, j ∈ (omega : W) ∧ k = succ j :=
    omega_induction (P := fun k => k = ∅ ∨ ∃ j, j ∈ (omega : W) ∧ k = succ j) (by prove_def)
      (.inl rfl) (fun k h _ => .inr ⟨k, h, rfl⟩) hk
  rcases hc with rfl | ⟨j, hj, rfl⟩
  · exact h3 (by rw [e.map_empty]; exact empty_mem_omega)
  · have h4 := hmin (e j) (by simp)
    simp only [mem_sdiff, not_and, not_not] at h4
    exact h3 (by rw [map_succ]; exact succ_mem_omega (h4 (e.mem_iff.2 hj)))

end Z

section ZFC

variable [IsZFC W] [IsZFC U]

omit [IsZFC W] [IsZFC U] in
@[simp] theorem isOrd_iff {x : W} : IsOrd (e x) ↔ IsOrd x := by
  unfold IsOrd; rw [isTrans_iff, e.forall_mem]; simp

@[simp] theorem isLim_iff {x : W} : IsLim (e x) ↔ IsLim x := by
  unfold IsLim
  rw [isOrd_iff, e.forall_mem]
  refine and_congr_right fun _ => and_congr ?_ (by simp [← map_succ])
  constructor
  · rintro ⟨u, hu⟩; obtain ⟨w, hw, -⟩ := e.mem_map.1 hu; exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩; exact ⟨_, e.mem_iff.2 hw⟩

theorem map_repl {x : W} {F : W → W} {F' : U → U} (h : ∀ w, w ∈ x → e (F w) = F' (e w))
    (hF : DT fun c : Fin 1 → W => F (c 0) := by prove_def)
    (hF' : DT fun c : Fin 1 → U => F' (c 0) := by prove_def) : e (repl x F) = repl (e x) F' :=
  e.eq_of fun u => by
    rw [mem_repl hF', e.exists_mem (P := fun y => u = F' y)]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨F w, mem_repl_of_mem hw hF, (h w hw).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (mem_repl hF).1 hw
      exact ⟨y, hy, h y hy⟩

theorem map_lam {x : W} {F : W → W} {F' : U → U} (h : ∀ w, w ∈ x → e (F w) = F' (e w))
    (hF : DT fun c : Fin 1 → W => F (c 0) := by prove_def)
    (hF' : DT fun c : Fin 1 → U => F' (c 0) := by prove_def) : e (lam x F) = lam (e x) F' := by
  have h1 : ∀ {n : ℕ} {f : (Fin n → W) → W}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  have h2 : ∀ {n : ℕ} {f : (Fin n → U) → U}, DT f → DT fun c => F' (f c) := fun hf =>
    hF'.subst (t := fun _ => _) fun _ => hf
  exact e.map_repl (fun w hw => by simp [h w hw])

theorem map_bigU {x : W} {F : W → W} {F' : U → U} (h : ∀ w, w ∈ x → e (F w) = F' (e w))
    (hF : DT fun c : Fin 1 → W => F (c 0) := by prove_def)
    (hF' : DT fun c : Fin 1 → U => F' (c 0) := by prove_def) : e (bigU x F) = bigU (e x) F' := by
  rw [bigU, map_sUnion, e.map_repl h, bigU]

/-- Operations defined by recursion on membership from operations that correspond to each other. -/
theorem map_recV {H : W → W → W} {H' : U → U → U} (h : ∀ x g, IsFn g x → e (H x g) = H' (e x) (e g)) (x : W)
    (hH : DT fun c : Fin 2 → W => H (c 0) (c 1) := by prove_def)
    (hH' : DT fun c : Fin 2 → U => H' (c 0) (c 1) := by prove_def) :
    e (recV H x) = recV H' (e x) := by
  obtain ⟨f, hf, hx⟩ := (recRel_iff hH).2 (rfl : recV H x = _)
  refine (recRel_iff hH').1 ⟨e f, fun y v hy => ?_, by rwa [← map_opair, e.mem_iff]⟩
  obtain ⟨y, v, hy', rfl, rfl⟩ := e.opair_mem.1 hy
  obtain ⟨g, h1, h2, rfl⟩ := hf y v hy'
  exact ⟨e g, by simpa, by simpa, h y g h1⟩

@[simp] theorem map_rk (x : W) : e (rk x) = rk (e x) :=
  e.map_recV (fun x g _ => e.map_bigU fun w _ => by simp) x

theorem mem_Vs_iff {α x : W} (hα : IsOrd α) : e x ∈ Vs (e α) ↔ x ∈ Vs α := by
  rw [mem_Vs hα, mem_Vs (e.isOrd_iff.2 hα), ← e.map_rk, e.mem_iff]

/-- Every finite set is the range of a function on a natural number. -/
theorem _root_.SetModel.exists_fin_enum {V : Type*} [L.Structure V] [IsZFC V] {X s : V} (h : s ∈ fins X) :
    ∃ k, k ∈ (omega : V) ∧ ∃ f, IsFunc f k X ∧ ran f = s := by
  refine fins_induction (P := fun s => ∃ k, k ∈ (omega : V) ∧ ∃ f, IsFunc f k X ∧ ran f = s) ?_ ?_ h
  · refine ⟨∅, empty_mem_omega, ∅, ⟨fun z hz => (notMem_empty z hz).elim, fun z hz =>
      (notMem_empty z hz).elim⟩, ext fun z => ?_⟩
    simp
  · rintro s x - hx ⟨k, hk, f, hf, rfl⟩
    have hd : ∀ i, i ∈ k → i ≠ k := fun i hi h => mem_irrefl k (h ▸ hi)
    refine ⟨succ k, succ_mem_omega hk, f ∪ upair (opair k x) (opair k x), ⟨fun p hp => ?_, fun i hi => ?_⟩,
      ext fun z => ?_⟩
    · rcases mem_union.1 hp with hp | hp
      · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hf.1 p hp)
        exact opair_mem_prod.2 ⟨by simp [ha], hb⟩
      · rw [mem_upair, or_self] at hp
        rw [hp]; exact opair_mem_prod.2 ⟨by simp, hx⟩
    · rcases mem_succ.1 hi with hi | rfl
      · refine ⟨app f i, mem_union.2 (.inl (hf.opair_app_mem hi)), fun b hb => ?_⟩
        rcases mem_union.1 hb with hb | hb
        · exact (hf.opair_mem_iff hi).1 hb
        · rw [mem_upair, or_self, opair_inj] at hb
          exact (hd i hi hb.1).elim
      · refine ⟨x, by simp, fun b hb => ?_⟩
        rcases mem_union.1 hb with hb | hb
        · exact (mem_irrefl i (opair_mem_prod.1 (hf.1 _ hb)).1).elim
        · rw [mem_upair, or_self, opair_inj] at hb
          exact hb.2
    · simp only [mem_ran, mem_union, mem_upair, or_self, opair_inj]
      constructor
      · rintro ⟨i, hi | ⟨-, rfl⟩⟩
        · exact .inl ⟨i, hi⟩
        · exact .inr rfl
      · rintro (⟨i, hi⟩ | rfl)
        · exact ⟨i, .inl hi⟩
        · exact ⟨k, .inr ⟨rfl, rfl⟩⟩

/-- The range of a function on a natural number is finite. -/
theorem _root_.SetModel.ran_mem_fins {V : Type*} [L.Structure V] [IsZFC V] {X k f : V} (hk : k ∈ (omega : V))
    (hf : IsFunc f k X) : ran f ∈ fins X := by
  refine omega_induction (P := fun k => ∀ f, IsFunc f k X → ran f ∈ fins X) (by prove_def) (fun f hf => ?_)
    (fun k _ ih f hf => ?_) hk f hf
  · rw [show ran f = ∅ from eq_empty_iff.2 fun z hz => by
      obtain ⟨a, ha⟩ := mem_ran.1 hz
      exact notMem_empty a (opair_mem_prod.1 (hf.1 _ ha)).1]
    exact empty_mem_fins X
  · have hk : k ∈ succ k := by simp
    have h1 : ∀ p, p ∈ sep f (fun p => ∃ i, i ∈ k ∧ ∃ y, p = opair i y) ↔ p ∈ f ∧ ∃ i, i ∈ k ∧ ∃ y, p = opair i y :=
      fun p => mem_sep
    have h2 := ih (sep f fun p => ∃ i, i ∈ k ∧ ∃ y, p = opair i y) ⟨fun p hp => by
      obtain ⟨h2, i, hi, y, rfl⟩ := (h1 p).1 hp
      exact opair_mem_prod.2 ⟨hi, (opair_mem_prod.1 (hf.1 _ h2)).2⟩, fun i hi => by
        have hi' : i ∈ succ k := by simp [hi]
        exact ⟨app f i, (h1 _).2 ⟨hf.opair_app_mem hi', i, hi, _, rfl⟩, fun b hb =>
          (hf.opair_mem_iff hi').1 ((h1 _).1 hb).1⟩⟩
    have h3 := insert_mem_fins h2 (hf.app_mem hk)
    rwa [show ran (sep f fun p => ∃ i, i ∈ k ∧ ∃ y, p = opair i y) ∪ upair (app f k) (app f k) = ran f from
      ext fun z => by
        rw [mem_union, mem_ran, mem_upair, or_self, mem_ran]
        constructor
        · rintro (⟨i, hi⟩ | rfl)
          · exact ⟨i, ((h1 _).1 hi).1⟩
          · exact ⟨k, hf.opair_app_mem hk⟩
        · rintro ⟨i, hi⟩
          rcases mem_succ.1 (opair_mem_prod.1 (hf.1 _ hi)).1 with h | rfl
          · exact .inl ⟨i, (h1 _).2 ⟨hi, i, h, z, rfl⟩⟩
          · exact .inr ((hf.opair_mem_iff hk).1 hi)] at h3

@[simp] theorem map_fins (X : W) : e (fins X) = fins (e X) := e.eq_of fun u => by
  constructor
  · intro hu
    refine fins_induction (P := fun u => ∃ w, w ∈ fins X ∧ u = e w) ?_ ?_ hu ?_
    · exact ⟨∅, empty_mem_fins X, by simp⟩
    · rintro _ y - hy ⟨w, hw, rfl⟩
      obtain ⟨x, hx, rfl⟩ := e.mem_map.1 hy
      exact ⟨w ∪ upair x x, insert_mem_fins hw hx, by simp⟩
    · exact (by prove_def : DP fun c : Fin 1 → U => c 0 ∈ e (fins X)).congr fun c => e.mem_map.symm
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨k, hk, f, hf, rfl⟩ := exists_fin_enum hw
    rw [map_ran]
    exact ran_mem_fins (k := e k) (by rwa [← e.map_omega, e.mem_iff]) (by simpa)

@[simp] theorem closedUnder_iff {F x : W} : ClosedUnder (e F) (e x) ↔ ClosedUnder F x := by
  unfold ClosedUnder; rw [← map_fins, e.forall_mem]; simp [← map_app]

/-! ### Full embeddings -/

/-- The range contains the subsets of its members. -/
def Full : Prop := ∀ (w : W) (u : U), u ⊆ e w → ∃ w', u = e w'

variable {e} (he : e.Full)

include he

theorem Full.map_power (x : W) : e (power x) = power (e x) := e.eq_of fun u => by
  rw [mem_power]
  constructor
  · intro h
    obtain ⟨w, rfl⟩ := he x u h
    exact ⟨w, by simpa using h, rfl⟩
  · rintro ⟨w, hw, rfl⟩; simpa using hw

theorem Full.exists_func {f : U} {x y : W} (h : IsFunc f (e x) (e y)) : ∃ w, IsFunc w x y ∧ f = e w := by
  obtain ⟨w, rfl⟩ := he (prod x y) f (by simpa using h.1)
  exact ⟨w, by simpa using h, rfl⟩

theorem Full.leC_iff {x y : W} : e x ≼ᶜ e y ↔ x ≼ᶜ y := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨w, -, rfl⟩ := he.exists_func hf.1
    exact ⟨w, by simpa using hf⟩
  · rintro ⟨f, hf⟩; exact ⟨e f, by simpa⟩

theorem Full.sizeLt_iff {x y : W} : SizeLt (e x) (e y) ↔ SizeLt x y := by
  unfold SizeLt; rw [e.exists_mem]; simp only [he.leC_iff]

theorem Full.isStat_iff {a : W} : IsStat (e a) ↔ IsStat a := by
  unfold IsStat
  rw [← map_sUnion, ← map_fins]
  constructor
  · intro h F hF
    obtain ⟨x, hx, h1⟩ := h (e F) (by rwa [isFunc_iff])
    obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
    exact ⟨x, hx', by simpa using h1⟩
  · intro h F hF
    obtain ⟨F, hF', rfl⟩ := he.exists_func hF
    obtain ⟨x, hx, h1⟩ := h F hF'
    exact ⟨e x, by simpa, by simpa⟩

theorem Full.isReg_iff {κ : W} : IsReg (e κ) ↔ IsReg κ := by
  unfold IsReg
  rw [isLim_iff, e.forall_mem]
  refine and_congr_right fun _ => forall_congr' fun α => imp_congr_right fun _ => ?_
  constructor
  · intro h f hf
    obtain ⟨β, hβ, h1⟩ := h (e f) (by simpa)
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    exact ⟨β, hβ', fun ξ hξ => by simpa [← map_app] using h1 (e ξ) (by simpa)⟩
  · intro h f hf
    obtain ⟨f, hf', rfl⟩ := he.exists_func hf
    obtain ⟨β, hβ, h1⟩ := h f hf'
    exact ⟨e β, by simpa, e.forall_mem.2 fun ξ hξ => by simpa [← map_app] using h1 ξ hξ⟩

theorem Full.isInacc_iff {κ : W} : IsInacc (e κ) ↔ IsInacc κ := by
  unfold IsInacc
  rw [he.isReg_iff, ← e.map_omega, e.mem_iff, e.forall_mem]
  simp only [← he.map_power, he.sizeLt_iff]

theorem Full.map_Pk (δ X : W) : e (Pk δ X) = Pk (e δ) (e X) := by
  rw [Pk, e.map_sep (P := fun s => SizeLt s δ) (P' := fun s => SizeLt s (e δ)) fun w _ => he.sizeLt_iff,
    he.map_power, Pk]

theorem Full.isNormalMeasure_iff {N δ X : W} : IsNormalMeasure (e N) (e δ) (e X) ↔ IsNormalMeasure N δ X := by
  have hsep : ∀ {P : W → Prop} {P' : U → Prop}, (DP fun c : Fin 1 → W => P (c 0)) →
      (DP fun c : Fin 1 → U => P' (c 0)) → (∀ s, s ∈ Pk δ X → (P' (e s) ↔ P s)) →
      (sep (Pk (e δ) (e X)) P' ∈ e N ↔ sep (Pk δ X) P ∈ N) := fun hP hP' h => by
    rw [← he.map_Pk, ← e.map_sep h hP hP', e.mem_iff]
  rw [SetModel.isNormalMeasure_iff, SetModel.isNormalMeasure_iff, ← e.map_empty, e.mem_iff, e.forall_mem]
  refine and_congr ?_ (and_congr_right fun _ => and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · simp [← he.map_Pk]
  · constructor
    · intro h A B h1 h2 h3
      exact e.mem_iff.1 (h (e A) (e B) (by simpa) (by simpa) (by simpa [← he.map_Pk]))
    · intro h A B h1 h2 h3
      rw [← he.map_Pk] at h3
      obtain ⟨B, rfl⟩ := he _ _ h3
      obtain ⟨A, h1', rfl⟩ := e.mem_map.1 h1
      exact e.mem_iff.2 (h A B h1' (by simpa using h2) (by simpa using h3))
  · constructor
    · intro h A h1
      simpa [← he.map_Pk, ← map_sdiff] using h (e A) (by simpa [← he.map_Pk])
    · intro h A h1
      rw [← he.map_Pk] at h1
      obtain ⟨A, rfl⟩ := he _ _ h1
      simpa [← he.map_Pk, ← map_sdiff] using h A (by simpa using h1)
  · have key : ∀ {α f : W}, IsFunc f α N → (sep (Pk (e δ) (e X)) (fun s => ∀ ξ, ξ ∈ e α → s ∈ app (e f) ξ) ∈ e N ↔
        sep (Pk δ X) (fun s => ∀ ξ, ξ ∈ α → s ∈ app f ξ) ∈ N) := fun _ =>
      hsep (by prove_def) (by prove_def) fun s _ => by rw [e.forall_mem]; simp [← map_app]
    constructor
    · intro h α f h1 h2
      exact (key h2).1 (h (e α) (e f) (by simpa) (by simpa))
    · intro h α f h1 h2
      obtain ⟨α, h1', rfl⟩ := e.mem_map.1 h1
      obtain ⟨f, h2', rfl⟩ := he.exists_func h2
      exact (key h2').2 (h α f h1' h2')
  · rw [e.forall_mem]
    exact forall_congr' fun x => imp_congr_right fun _ => hsep (by prove_def) (by prove_def) fun s _ => by simp
  · have key : ∀ {f : W}, (sep (Pk (e δ) (e X)) (fun s => app (e f) s ∈ s) ∈ e N ↔
        sep (Pk δ X) (fun s => app f s ∈ s) ∈ N) := hsep (by prove_def) (by prove_def) fun s _ => by
      simp [← map_app]
    have key' : ∀ {f x : W}, (sep (Pk (e δ) (e X)) (fun s => app (e f) s = e x) ∈ e N ↔
        sep (Pk δ X) (fun s => app f s = x) ∈ N) := hsep (by prove_def) (by prove_def) fun s _ => by
      simp [← map_app]
    constructor
    · intro h f h1 h2
      obtain ⟨x, hx⟩ := h (e f) (by rw [← he.map_Pk]; simpa) (key.2 h2)
      -- the constant value is a value of the function, or the set is empty
      by_cases hs : ∃ s, s ∈ Pk δ X ∧ app (e f) (e s) = x
      · obtain ⟨s, -, rfl⟩ := hs
        exact ⟨app f s, key'.1 (by rwa [map_app])⟩
      · refine ⟨N, key'.1 ?_⟩
        have h3 : sep (Pk (e δ) (e X)) (fun s => app (e f) s = x) = ∅ := eq_empty_iff.2 fun s hs' => by
          obtain ⟨h4, h5⟩ := (mem_sep (P := fun s => app (e f) s = x)).1 hs'
          rw [← he.map_Pk] at h4
          obtain ⟨s, h4', rfl⟩ := e.mem_map.1 h4
          exact hs ⟨s, h4', h5⟩
        rw [h3, ← e.map_empty, e.mem_iff] at hx
        exact absurd hx ‹_›
    · intro h f h1 h2
      rw [← he.map_Pk] at h1
      obtain ⟨f, h1', rfl⟩ := he.exists_func h1
      obtain ⟨x, hx⟩ := h f h1' (key.1 h2)
      exact ⟨e x, key'.2 hx⟩

end ZFC

end EndEmb

end SetModel
