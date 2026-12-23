module

public import UltimateL.Basic.Forcing.GenericExtension
public import UltimateL.Basic.Forcing.Transfer
public import UltimateL.Basic.SetTheory.SetModels

/-!
# Generic extensions of sets

Let `M` be a transitive set of `V` that satisfies Zermelo set theory and contains the forcing notion `ℙ`, and let `G` be `V`-generic. Then `G` is generic over `M`
(`Generic.setGen`), and `M[G]` is a transitive set of `V[G]` (`Generic.sExt`), whose elements are the values of the names in `M`.

An elementary embedding `j : M → N` that is the identity on `ℙ` lifts to `M[G] → N[G]` (`SetEmb.lift`): the value of the name `a` is mapped to the value of
the name `j(a)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] (e : EndEmb W U)

@[simp] theorem le_iff [IsZ W] [IsZ U] {P R q p : W} : Le (e P) (e R) (e q) (e p) ↔ Le P R q p := by
  unfold Le; rw [← e.map_opair, e.mem_iff, e.mem_iff, e.mem_iff]

theorem isPoset_iff [IsZ W] [IsZ U] {P R : W} : IsPoset (e P) (e R) ↔ IsPoset P R := by
  have h : ∀ {a b : U}, Le (e P) (e R) a b → ∃ a' b', a = e a' ∧ b = e b' := fun h => by
    obtain ⟨a', -, rfl⟩ := e.mem_map.1 h.1
    obtain ⟨b', -, rfl⟩ := e.mem_map.1 h.2.1
    exact ⟨a', b', rfl, rfl⟩
  constructor
  · rintro ⟨⟨p, hp⟩, h1, h2⟩
    obtain ⟨p', hp', -⟩ := e.mem_map.1 hp
    exact ⟨⟨p', hp'⟩, fun q hq => e.le_iff.1 (h1 _ (e.mem_iff.2 hq)),
      fun p q r h3 h4 => e.le_iff.1 (h2 _ _ _ (e.le_iff.2 h3) (e.le_iff.2 h4))⟩
  · rintro ⟨⟨p, hp⟩, h1, h2⟩
    refine ⟨⟨e p, e.mem_iff.2 hp⟩, fun q hq => ?_, fun p q r h3 h4 => ?_⟩
    · obtain ⟨q', hq', rfl⟩ := e.mem_map.1 hq
      exact e.le_iff.2 (h1 q' hq')
    · obtain ⟨p', q', rfl, rfl⟩ := h h3
      obtain ⟨-, r', -, rfl⟩ := h h4
      exact e.le_iff.2 (h2 p' q' r' (e.le_iff.1 h3) (e.le_iff.1 h4))

/-- Truth in the set of the values of `e` is truth in the domain of `e`. -/
theorem rIn_range {X : U} (hX : ∀ x, x ∈ X ↔ ∃ w, x = e w) {n : ℕ} (φ : L.BoundedFormula Empty n) : ∀ c : Fin n → W,
    RIn X φ (fun i => e (c i)) ↔ φ.Realize Empty.elim c := by
  have ht : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (c : Fin n → W), tv t (fun i => e (c i)) = e (tv t c) := fun t c => by
    cases t with
    | var x =>
      cases x with
      | inl x => exact x.elim
      | inr i => rfl
    | func f _ => exact f.elim
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t =>
    intro c
    change tv s (fun i => e (c i)) = tv t (fun i => e (c i)) ↔ tv s c = tv t c
    rw [ht, ht, e.eq_iff]
  | rel r ts =>
    cases r
    intro c
    change tv (ts 0) (fun i => e (c i)) ∈ tv (ts 1) (fun i => e (c i)) ↔ _
    rw [ht, ht, e.mem_iff]
    refine iff_of_eq (congrArg (Structure.RelMap (L := L) (M := W) Rel.mem) (funext fun i => ?_))
    match i with
    | 0 => rfl
    | 1 => rfl
  | imp φ ψ ih₁ ih₂ => exact fun c => (imp_congr (ih₁ c) (ih₂ c)).trans BoundedFormula.realize_imp.symm
  | @all n φ ih =>
    intro c
    rw [BoundedFormula.realize_all]
    have hs : ∀ x : W, (Fin.snoc (fun i => e (c i)) (e x) : Fin (n + 1) → U) = fun i => e ((Fin.snoc c x : Fin (n + 1) → W) i) :=
      fun x => by funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    change (∀ x, x ∈ X → RIn X φ (Fin.snoc _ x)) ↔ _
    constructor
    · intro h x; rw [← ih, ← hs]; exact h _ ((hX _).2 ⟨x, rfl⟩)
    · intro h x hx
      obtain ⟨x, rfl⟩ := (hX x).1 hx
      rw [hs, ih]; exact h x

end EndEmb

namespace Generic

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V} (G : Generic ℙ) {M : V} (hM : IsTrans M) [IsZT (setSub M)]
  (hP : ℙ.P ∈ M) (hR : ℙ.R ∈ M)

/-- The forcing notion `ℙ` in the structure `M`. -/
def _root_.SetModel.ForcingNotion.inSet (ℙ : ForcingNotion V) (hM : IsTrans M) (hP : ℙ.P ∈ M) (hR : ℙ.R ∈ M) : ForcingNotion (setSub M) :=
  ⟨⟨ℙ.P, hP⟩, ⟨ℙ.R, hR⟩, (setEmb hM).isPoset_iff.1 ℙ.isPoset⟩

/-- The filter `G` as a generic filter over `M`. -/
def setGen : Generic (ℙ.inSet hM hP hR) where
  carrier := {p | (p : V) ∈ G}
  mem_P h := (setEmb hM).mem_iff.1 (G.mem_P h)
  up h h1 := G.up h ((setEmb hM).le_iff.2 h1)
  dir {p q} h h1 := by
    obtain ⟨r, hr, h2, h3⟩ := G.dir h h1
    exact ⟨⟨r, hM _ hP _ h2.1⟩, hr, (setEmb hM).le_iff.1 h2, (setEmb hM).le_iff.1 h3⟩
  meets D h := by
    obtain ⟨d, hd, hdG⟩ := G.meets D fun p hp => by
      obtain ⟨d, hd, h1⟩ := h ⟨p, hM _ hP p hp⟩ ((setEmb hM).mem_iff.1 hp)
      exact ⟨d, (setEmb hM).mem_iff.2 hd, (setEmb hM).le_iff.2 h1⟩
    exact ⟨⟨d, hM _ D.2 d hd⟩, (setEmb hM).mem_iff.1 hd, hdG⟩

theorem mem_setGen {p : setSub M} : p ∈ G.setGen hM hP hR ↔ (p : V) ∈ G := Iff.rfl

/-- The embedding of `M[G]` in `V[G]`. -/
noncomputable def setExt : EndEmb (G.setGen hM hP hR).Ext G.Ext :=
  Generic.evEmb (g := G.gen) (G.chkEmb.comp (setEmb hM)) fun _ => G.chk_mem_gen

@[simp] theorem setExt_val (a : setSub M) : G.setExt hM hP hR ((G.setGen hM hP hR).val a) = G.val a := G.ev_gen a

/-- The set `M[G]` of the values of the names in `M`. -/
noncomputable def sExt (M : V) : G.Ext := repl (G.chkEmb M) (ev G.gen)

omit [IsZT (setSub M)] in
theorem mem_sExt {x : G.Ext} : x ∈ G.sExt M ↔ ∃ a, a ∈ M ∧ x = G.val a := by
  rw [sExt, mem_repl, G.chkEmb.exists_mem]
  simp only [G.ev_gen]

theorem mem_sExt' {x : G.Ext} : x ∈ G.sExt M ↔ ∃ w, x = G.setExt hM hP hR w := by
  rw [G.mem_sExt]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨_, (G.setExt_val hM hP hR ⟨a, ha⟩).symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨a, rfl⟩ := val_surjective _ w
    exact ⟨a, a.2, G.setExt_val hM hP hR a⟩

include hM hP hR in
theorem isTrans_sExt : IsTrans (G.sExt M) := fun x hx y hy => by
  obtain ⟨w, rfl⟩ := (G.mem_sExt' hM hP hR).1 hx
  obtain ⟨w', -, rfl⟩ := (G.setExt hM hP hR).mem_map.1 hy
  exact (G.mem_sExt' hM hP hR).2 ⟨w', rfl⟩

end Generic

/-! ### The lift of an embedding -/

section Lift

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V} (G : Generic ℙ) {j M N : V} (h : SetEmb j M N)
  (hM : IsTrans M) (hN : IsTrans N) [IsZT (setSub M)] [IsZT (setSub N)] (hP : ℙ.P ∈ M) (hR : ℙ.R ∈ M)
  (hjP : app j ℙ.P = ℙ.P) (hjR : app j ℙ.R = ℙ.R) (hid : ∀ p, p ∈ ℙ.P → app j p = p)

omit [IsZT (setSub M)] [IsZT (setSub N)] in
include h hjP hjR in
theorem SetEmb.poset_mem (hP : ℙ.P ∈ M) (hR : ℙ.R ∈ M) : ℙ.P ∈ N ∧ ℙ.R ∈ N :=
  ⟨hjP ▸ h.func.app_mem hP, hjR ▸ h.func.app_mem hR⟩

variable (hPN : ℙ.P ∈ N) (hRN : ℙ.R ∈ N)

include hjP hjR hid in
theorem SetEmb.realize_lift {n : ℕ} (φ : L.BoundedFormula Empty n) (a : Fin n → setSub M) :
    φ.Realize Empty.elim (fun i => (G.setGen hN hPN hRN).val (h.emb (a i))) ↔ φ.Realize Empty.elim fun i => (G.setGen hM hP hR).val (a i) := by
  have h1 : h.emb (⟨ℙ.P, hP⟩ : setSub M) = (⟨ℙ.P, hPN⟩ : setSub N) := Subtype.ext hjP
  have h2 : h.emb (⟨ℙ.R, hR⟩ : setSub M) = (⟨ℙ.R, hRN⟩ : setSub N) := Subtype.ext hjR
  have key : ∀ (p : setSub M) (hp : (p : V) ∈ G), (Forces (ℙ.inSet hN hPN hRN).P (ℙ.inSet hN hPN hRN).R φ
      ⟨p, hN _ hPN _ (G.mem_P hp)⟩ (fun i => h.emb (a i)) ↔ Forces (ℙ.inSet hM hP hR).P (ℙ.inSet hM hP hR).R φ p a) := fun p hp => by
    have h3 : h.emb p = (⟨p, hN _ hPN _ (G.mem_P hp)⟩ : setSub N) := Subtype.ext (hid p (G.mem_P hp))
    have h4 := forces_map h.emb φ (⟨ℙ.P, hP⟩ : setSub M) ⟨ℙ.R, hR⟩ p a
    rwa [h1, h2, h3] at h4
  rw [Generic.realize_iff, Generic.realize_iff]
  constructor
  · rintro ⟨p, hp, h3⟩
    exact ⟨⟨p, hM _ hP _ (G.mem_P hp)⟩, hp, (key ⟨p, hM _ hP _ (G.mem_P hp)⟩ hp).1 h3⟩
  · rintro ⟨p, hp, h3⟩
    exact ⟨⟨p, hN _ hPN _ (G.mem_P hp)⟩, hp, (key p hp).2 h3⟩

/-- The lift of `j : M → N` to `M[G] → N[G]`, as a set of `V[G]`. -/
noncomputable def Generic.liftS (G : Generic ℙ) (j M : V) : G.Ext :=
  repl (G.chkEmb M) fun a => opair (ev G.gen a) (ev G.gen (app (G.chkEmb j) a))

omit [IsZT (setSub M)] in
theorem Generic.mem_liftS {z : G.Ext} : z ∈ G.liftS j M ↔ ∃ a, a ∈ M ∧ z = opair (G.val a) (G.val (app j a)) := by
  rw [Generic.liftS, mem_repl, G.chkEmb.exists_mem]
  simp only [G.ev_gen, ← G.chkEmb.map_app]

include h hM hN hP hR hjP hjR hid in
/-- **The lifting of an elementary embedding to a generic extension.** -/
theorem SetEmb.lift : SetEmb (G.liftS j M) (G.sExt M) (G.sExt N) ∧ ∀ a, a ∈ M → app (G.liftS j M) (G.val a) = G.val (app j a) := by
  obtain ⟨hPN, hRN⟩ := h.poset_mem hjP hjR hP hR
  have hr := fun {n : ℕ} (φ : L.BoundedFormula Empty n) => h.realize_lift G hM hN hP hR hjP hjR hid hPN hRN φ
  have hwd : ∀ a b, a ∈ M → b ∈ M → G.val a = G.val b → G.val (app j a) = G.val (app j b) := fun a b ha hb hab => by
    have h1 := (hr (.equal (Term.var (.inr 0)) (Term.var (.inr 1)) : L.BoundedFormula Empty 2) ![⟨a, ha⟩, ⟨b, hb⟩]).2 (by
      change (G.setGen hM hP hR).val ⟨a, ha⟩ = (G.setGen hM hP hR).val ⟨b, hb⟩
      exact (G.setExt hM hP hR).inj (by simpa using hab))
    have h2 := congrArg (G.setExt hN hPN hRN) (show (G.setGen hN hPN hRN).val (h.emb ⟨a, ha⟩) = (G.setGen hN hPN hRN).val (h.emb ⟨b, hb⟩) from h1)
    simpa using h2
  have hf : IsFunc (G.liftS j M) (G.sExt M) (G.sExt N) := by
    refine ⟨fun z hz => ?_, fun x hx => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := G.mem_liftS.1 hz
      exact opair_mem_prod.2 ⟨G.mem_sExt.2 ⟨a, ha, rfl⟩, G.mem_sExt.2 ⟨_, h.func.app_mem ha, rfl⟩⟩
    · obtain ⟨a, ha, rfl⟩ := G.mem_sExt.1 hx
      refine ⟨_, G.mem_liftS.2 ⟨a, ha, rfl⟩, fun b hb => ?_⟩
      obtain ⟨a', ha', h1⟩ := G.mem_liftS.1 hb
      obtain ⟨h2, rfl⟩ := opair_inj.1 h1
      exact (hwd a a' ha ha' h2).symm
  have happ : ∀ a, a ∈ M → app (G.liftS j M) (G.val a) = G.val (app j a) := fun a ha =>
    ((hf.opair_mem_iff (G.mem_sExt.2 ⟨a, ha, rfl⟩)).1 (G.mem_liftS.2 ⟨a, ha, rfl⟩)).symm
  refine ⟨⟨hf, fun {n} φ c hc => ?_⟩, happ⟩
  choose a ha hca using fun i => G.mem_sExt.1 (hc i)
  have h1 := (G.setExt hM hP hR).rIn_range (X := G.sExt M) (fun x => G.mem_sExt' hM hP hR) φ fun i => (G.setGen hM hP hR).val ⟨a i, ha i⟩
  have h2 := (G.setExt hN hPN hRN).rIn_range (X := G.sExt N) (fun x => G.mem_sExt' hN hPN hRN) φ fun i => (G.setGen hN hPN hRN).val (h.emb ⟨a i, ha i⟩)
  simp only [Generic.setExt_val, SetEmb.emb_coe] at h1 h2
  rw [show c = fun i => G.val (a i) from funext hca, h1, ← hr, ← h2]
  simp only [happ _ (ha _)]

end Lift

end SetModel
