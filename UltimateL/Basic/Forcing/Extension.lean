module

public import UltimateL.Basic.Forcing.Relation

/-!
# Generic extensions and the truth lemma

For a forcing notion `ℙ` of a model `V` of `IsZT` and a `V`-generic filter `G` on it, `G.Ext` is the
generic extension `V[G]`: the names of `V`, two of them identified when a condition in `G` forces
them to be equal.

* `Generic.realize_iff`: a formula is true in `V[G]` if and only if a condition in `G` forces it.
* `exists_generic`: if `V` is countable, every condition is in a generic filter.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZT V]

variable (V) in
/-- A forcing notion of the model `V`. -/
structure ForcingNotion where
  /-- The set of conditions. -/
  P : V
  /-- The set of pairs `⟨q, p⟩` with `q ≤ p`. -/
  R : V
  isPoset : IsPoset P R

/-- A `V`-generic filter on the forcing notion `ℙ`. -/
structure Generic (ℙ : ForcingNotion V) where
  /-- The conditions in the filter. -/
  carrier : Set V
  mem_P : ∀ {p}, p ∈ carrier → p ∈ ℙ.P
  up : ∀ {p q}, p ∈ carrier → Le ℙ.P ℙ.R p q → q ∈ carrier
  dir : ∀ {p q}, p ∈ carrier → q ∈ carrier →
    ∃ r, r ∈ carrier ∧ Le ℙ.P ℙ.R r p ∧ Le ℙ.P ℙ.R r q
  meets : ∀ D : V, (∀ p, p ∈ ℙ.P → ∃ d, d ∈ D ∧ Le ℙ.P ℙ.R d p) → ∃ d, d ∈ D ∧ d ∈ carrier

namespace Generic

variable {ℙ : ForcingNotion V} (G : Generic ℙ)

instance : Membership V (Generic ℙ) := ⟨fun G p => p ∈ G.carrier⟩

theorem exists_mem : ∃ p, p ∈ G :=
  let ⟨d, _, hd⟩ := G.meets ℙ.P fun p hp => ⟨p, hp, ℙ.isPoset.refl hp⟩
  ⟨d, hd⟩

/-- A generic filter meets every definable class that is dense below one of its conditions. -/
theorem meets_below {D : V → Prop} (hD : DP fun c : Fin 1 → V => D (c 0)) {p : V} (hp : p ∈ G)
    (h : ∀ q, Le ℙ.P ℙ.R q p → ∃ r, Le ℙ.P ℙ.R r q ∧ D r) :
    ∃ q, q ∈ G ∧ Le ℙ.P ℙ.R q p ∧ D q := by
  have hD' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => D (f c) :=
    fun hf => DP.comp₁ hD hf
  have hmem : ∀ z, z ∈ sep ℙ.P (fun q => (Le ℙ.P ℙ.R q p ∧ D q) ∨
      ∀ r, Le ℙ.P ℙ.R r q → ¬ Le ℙ.P ℙ.R r p) ↔ z ∈ ℙ.P ∧ ((Le ℙ.P ℙ.R z p ∧ D z) ∨
      ∀ r, Le ℙ.P ℙ.R r z → ¬ Le ℙ.P ℙ.R r p) := fun z => mem_sep
  obtain ⟨d, hd, hdG⟩ := G.meets (sep ℙ.P fun q => (Le ℙ.P ℙ.R q p ∧ D q) ∨
      ∀ r, Le ℙ.P ℙ.R r q → ¬ Le ℙ.P ℙ.R r p) fun q hq => by
    by_cases hr : ∃ r, Le ℙ.P ℙ.R r q ∧ Le ℙ.P ℙ.R r p
    · obtain ⟨r, hrq, hrp⟩ := hr
      obtain ⟨s, hs, hDs⟩ := h r hrp
      exact ⟨s, (hmem s).2 ⟨hs.1, .inl ⟨ℙ.isPoset.trans hs hrp, hDs⟩⟩, ℙ.isPoset.trans hs hrq⟩
    · exact ⟨q, (hmem q).2 ⟨hq, .inr fun r h1 h2 => hr ⟨r, h1, h2⟩⟩, ℙ.isPoset.refl hq⟩
  obtain ⟨-, ⟨h1, h2⟩ | h1⟩ := (hmem d).1 hd
  · exact ⟨d, hdG, h1, h2⟩
  · obtain ⟨r, -, hr, hr'⟩ := G.dir hdG hp
    exact (h1 r hr hr').elim

/-- A generic filter meets every definable dense class. -/
theorem meets' {D : V → Prop} (hD : DP fun c : Fin 1 → V => D (c 0))
    (h : ∀ q, q ∈ ℙ.P → ∃ r, Le ℙ.P ℙ.R r q ∧ D r) : ∃ q, q ∈ G ∧ D q := by
  obtain ⟨p, hp⟩ := G.exists_mem
  obtain ⟨q, hq, -, hq'⟩ := G.meets_below hD hp fun q hq => h q hq.1
  exact ⟨q, hq, hq'⟩

/-- Two names are identified when a condition of the filter forces them to be equal. -/
def setoid : Setoid V where
  r a b := ∃ p, p ∈ G ∧ FEq ℙ.P ℙ.R p a b
  iseqv := by
    refine ⟨fun a => ?_, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := G.exists_mem
      exact ⟨p, hp, .refl ℙ.isPoset (G.mem_P hp) a⟩
    · rintro a b ⟨p, hp, h⟩; exact ⟨p, hp, h.symm⟩
    · rintro a b c ⟨p, hp, h⟩ ⟨q, hq, h'⟩
      obtain ⟨r, hr, hrp, hrq⟩ := G.dir hp hq
      exact ⟨r, hr, (h.mono ℙ.isPoset hrp).trans ℙ.isPoset (h'.mono ℙ.isPoset hrq)⟩

/-- The generic extension `V[G]`. -/
def Ext : Type u := Quotient G.setoid

/-- The value of a name in the generic extension. -/
def val (a : V) : G.Ext := Quotient.mk G.setoid a

theorem val_surjective : Function.Surjective G.val := Quotient.mk_surjective

theorem val_eq {a b : V} : G.val a = G.val b ↔ ∃ p, p ∈ G ∧ FEq ℙ.P ℙ.R p a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Membership in the generic extension. -/
def memExt : G.Ext → G.Ext → Prop :=
  Quotient.lift₂ (fun a b => ∃ p, p ∈ G ∧ FMem ℙ.P ℙ.R p a b) <| by
    have key : ∀ a b a' b' : V, G.setoid.r a a' → G.setoid.r b b' →
        (∃ p, p ∈ G ∧ FMem ℙ.P ℙ.R p a b) → ∃ p, p ∈ G ∧ FMem ℙ.P ℙ.R p a' b' := by
      rintro a b a' b' ⟨p, hp, h⟩ ⟨q, hq, h'⟩ ⟨r, hr, h''⟩
      obtain ⟨s, hs, hsp, hsq⟩ := G.dir hp hq
      obtain ⟨t, ht, hts, htr⟩ := G.dir hs hr
      exact ⟨t, ht, ((h''.mono ℙ.isPoset htr).congr_left ℙ.isPoset
        (h.mono ℙ.isPoset (ℙ.isPoset.trans hts hsp))).congr_right ℙ.isPoset
          (h'.mono ℙ.isPoset (ℙ.isPoset.trans hts hsq))⟩
    exact fun a b a' b' h h' => propext
      ⟨key a b a' b' h h', key a' b' a b (G.setoid.symm h) (G.setoid.symm h')⟩

instance : L.Structure G.Ext where
  funMap f := f.elim
  RelMap | .mem => fun w => G.memExt (w 0) (w 1)

theorem val_mem_val {a b : V} : G.val a ∈ G.val b ↔ ∃ p, p ∈ G ∧ FMem ℙ.P ℙ.R p a b := Iff.rfl

theorem tv_val {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (v : Fin n → V) :
    t.realize (Sum.elim Empty.elim fun i => G.val (v i)) = G.val (tv t v) := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => rfl
  | func f _ => exact f.elim

/-- **Truth lemma.** A formula is true in the generic extension if and only if a condition in the
generic filter forces it. -/
theorem realize_iff {n : ℕ} (φ : L.BoundedFormula Empty n) (v : Fin n → V) :
    φ.Realize Empty.elim (fun i => G.val (v i)) ↔ ∃ p, p ∈ G ∧ Forces ℙ.P ℙ.R φ p v := by
  have hℙ := ℙ.isPoset
  induction φ with
  | falsum => exact ⟨fun h => h.elim, fun ⟨_, _, h⟩ => h⟩
  | equal t₁ t₂ =>
    change _ = _ ↔ _
    rw [G.tv_val, G.tv_val, G.val_eq]; rfl
  | rel r ts =>
    cases r
    change G.memExt _ _ ↔ _
    beta_reduce
    rw [G.tv_val, G.tv_val]; exact G.val_mem_val
  | imp φ ψ ih₁ ih₂ =>
    refine (BoundedFormula.realize_imp.trans (imp_congr (ih₁ v) (ih₂ v))).trans ?_
    constructor
    · intro h
      obtain ⟨q, hq, h1 | ⟨h1, h2⟩⟩ := G.meets' (D := fun p => Forces ℙ.P ℙ.R (φ.imp ψ) p v ∨
          (Forces ℙ.P ℙ.R φ p v ∧ Forces ℙ.P ℙ.R ∼ψ p v))
        ((DP.forces (φ.imp ψ) (.const _) (.const _) (.var 0) fun i => .const (v i)).or
          ((DP.forces φ (.const _) (.const _) (.var 0) fun i => .const (v i)).and
            (DP.forces ∼ψ (.const _) (.const _) (.var 0) fun i => .const (v i)))) fun p hp => by
          by_cases h' : Forces ℙ.P ℙ.R (φ.imp ψ) p v
          · exact ⟨p, hℙ.refl hp, .inl h'⟩
          · have : ∃ q, Le ℙ.P ℙ.R q p ∧ Forces ℙ.P ℙ.R φ q v ∧ ¬ Forces ℙ.P ℙ.R ψ q v := by
              by_contra hcon
              push Not at hcon
              exact h' ⟨hp, hcon⟩
            obtain ⟨q, hq, h1, h2⟩ := this
            have : ∃ r, Le ℙ.P ℙ.R r q ∧ ∀ s, Le ℙ.P ℙ.R s r → ¬ Forces ℙ.P ℙ.R ψ s v := by
              by_contra hcon
              push Not at hcon
              exact h2 (.of_dense hℙ hq.1 hcon)
            obtain ⟨r, hr, h3⟩ := this
            exact ⟨r, hℙ.trans hr hq, .inr ⟨h1.mono hℙ hr, hr.1, h3⟩⟩
      · exact ⟨q, hq, h1⟩
      · obtain ⟨r, hr, h3⟩ := h ⟨q, hq, h1⟩
        obtain ⟨s, -, hsq, hsr⟩ := G.dir hq hr
        exact (h2.2 s hsq (h3.mono hℙ hsr)).elim
    · rintro ⟨p, hp, h⟩ ⟨q, hq, h'⟩
      obtain ⟨r, hr, hrp, hrq⟩ := G.dir hp hq
      exact ⟨r, hr, h.2 r hrp (h'.mono hℙ hrq)⟩
  | @all k φ ih =>
    have hsnoc : ∀ a : V, (Fin.snoc (fun i => G.val (v i)) (G.val a) : Fin (k + 1) → G.Ext) =
        fun i => G.val ((Fin.snoc v a : Fin (k + 1) → V) i) := fun a => by
      ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    rw [BoundedFormula.realize_all, G.val_surjective.forall]
    simp only [hsnoc, ih]
    have hdef : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → ∀ χ : L.BoundedFormula Empty (k + 1),
        DP fun c => Forces ℙ.P ℙ.R χ (f c) (Fin.snoc v (g c)) := by
      intro m f g hf hg χ
      refine (DP.forces χ (.const _) (.const _) hf
        (v := Fin.snoc (α := fun _ => (Fin m → V) → V) (fun i _ => v i) g) ?_).congr fun c =>
          iff_of_eq (congrArg _ ?_)
      · refine Fin.lastCases ?_ fun i => ?_
        · simpa using hg
        · simpa using DT.const (v i)
      · ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    constructor
    · intro h
      obtain ⟨q, hq, h1 | ⟨a, h1⟩⟩ := G.meets' (D := fun p => Forces ℙ.P ℙ.R φ.all p v ∨
          ∃ a, Forces ℙ.P ℙ.R ∼φ p (Fin.snoc v a))
        ((DP.forces φ.all (.const _) (.const _) (.var 0) fun i => .const (v i)).or
          (DP.ex (hdef (.init_var 0) (.var _) ∼φ))) fun p hp => by
          by_cases h' : Forces ℙ.P ℙ.R φ.all p v
          · exact ⟨p, hℙ.refl hp, .inl h'⟩
          · have : ∃ a, ¬ Forces ℙ.P ℙ.R φ p (Fin.snoc v a) := by
              by_contra hcon
              push Not at hcon
              exact h' ⟨hp, hcon⟩
            obtain ⟨a, h1⟩ := this
            have : ∃ r, Le ℙ.P ℙ.R r p ∧ ∀ s, Le ℙ.P ℙ.R s r →
                ¬ Forces ℙ.P ℙ.R φ s (Fin.snoc v a) := by
              by_contra hcon
              push Not at hcon
              exact h1 (.of_dense hℙ hp hcon)
            obtain ⟨r, hr, h2⟩ := this
            exact ⟨r, hr, .inr ⟨a, hr.1, h2⟩⟩
      · exact ⟨q, hq, h1⟩
      · obtain ⟨r, hr, h2⟩ := h a
        obtain ⟨s, -, hsq, hsr⟩ := G.dir hq hr
        exact (h1.2 s hsq (h2.mono hℙ hsr)).elim
    · rintro ⟨p, hp, h⟩ a
      exact ⟨p, hp, h.2 a⟩

/-- The elements of the value of a name are the values of its possible elements under conditions in
the generic filter. -/
theorem mem_val {b : V} {y : G.Ext} :
    y ∈ G.val b ↔ ∃ c s, NE ℙ.P b c s ∧ s ∈ G ∧ y = G.val c := by
  have hℙ := ℙ.isPoset
  obtain ⟨a, rfl⟩ := G.val_surjective y
  constructor
  · intro h
    obtain ⟨p, hp, h⟩ := G.val_mem_val.1 h
    obtain ⟨q, hq, -, d, t, h1, h2, h3⟩ := G.meets_below
      (D := fun r => ∃ d, ∃ t, NE ℙ.P b d t ∧ Le ℙ.P ℙ.R r t ∧ FEq ℙ.P ℙ.R r a d)
      (by prove_def) hp fun q hq => by
        obtain ⟨r, d, t, h1, h2⟩ := h.2 q hq
        exact ⟨r, h1, d, t, h2⟩
    exact ⟨d, t, h1, G.up hq h2, G.val_eq.2 ⟨q, hq, h3⟩⟩
  · rintro ⟨c, s, h1, h2, h3⟩
    rw [h3]
    exact G.val_mem_val.2 ⟨s, h2, h1.fMem hℙ (hℙ.refl h1.mem)⟩

end Generic

/-- **Rasiowa–Sikorski.** Over a countable model every condition is in a generic filter. -/
theorem exists_generic [Countable V] (ℙ : ForcingNotion V) {p : V} (hp : p ∈ ℙ.P) :
    ∃ G : Generic ℙ, p ∈ G := by
  classical
  have hℙ := ℙ.isPoset
  have : Nonempty V := ⟨p⟩
  obtain ⟨e, he⟩ := exists_surjective_nat V
  let next : ℕ → {q // q ∈ ℙ.P} → {q // q ∈ ℙ.P} := fun n q =>
    if h : ∃ d, d ∈ e n ∧ Le ℙ.P ℙ.R d q then ⟨h.choose, h.choose_spec.2.1⟩ else q
  have hnext : ∀ n q, Le ℙ.P ℙ.R (next n q) q := fun n q => by
    by_cases h : ∃ d, d ∈ e n ∧ Le ℙ.P ℙ.R d q
    · simpa [next, h] using h.choose_spec.2
    · simpa [next, h] using hℙ.refl q.2
  let s : ℕ → {q // q ∈ ℙ.P} := fun n => Nat.rec ⟨p, hp⟩ next n
  have hs : ∀ n, s (n + 1) = next n (s n) := fun n => rfl
  have hanti : ∀ m n, m ≤ n → Le ℙ.P ℙ.R (s n).1 (s m).1 := fun m n h => by
    induction n, h using Nat.le_induction with
    | base => exact hℙ.refl (s m).2
    | succ n _ ih => exact hℙ.trans (hs n ▸ hnext n (s n)) ih
  refine ⟨⟨{q | ∃ n, Le ℙ.P ℙ.R (s n).1 q}, fun ⟨n, h⟩ => h.2.1,
    fun ⟨n, h⟩ h' => ⟨n, hℙ.trans h h'⟩, ?_, fun D hD => ?_⟩, 0, hℙ.refl hp⟩
  · rintro q r ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨(s (max m n)).1, ⟨max m n, hℙ.refl (s (max m n)).2⟩,
      hℙ.trans (hanti m (max m n) (le_max_left m n)) hm,
      hℙ.trans (hanti n (max m n) (le_max_right m n)) hn⟩
  · obtain ⟨n, rfl⟩ := he D
    have h : ∃ d, d ∈ e n ∧ Le ℙ.P ℙ.R d (s n).1 := hD _ (s n).2
    have h' : (s (n + 1)).1 = h.choose := by simp [hs, next, h]
    exact ⟨s (n + 1), h' ▸ h.choose_spec.1, n + 1, hℙ.refl (s (n + 1)).2⟩

end SetModel
