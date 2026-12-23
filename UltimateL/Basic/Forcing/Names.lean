module

public import UltimateL.Basic.SetTheory.Naturals

/-!
# Names and the forcing relation for atomic formulas

Every element of a model `V` of `IsZT` is a name for a forcing notion `(P, R)` of `V`:

* `chk x` names `x` itself: its elements are the `chk y` with `y ∈ x`, under every condition;
* `nm τ` has the element `c` under the condition `s` whenever `⟨c, s⟩ ∈ τ` and `s ∈ P`;
* any other set names the empty set.

`FEq P R p a b` says that `p` forces `a = b`. It holds when `⟨p, a, b⟩` belongs to a set that is a
bisimulation: whenever `⟨p, a, b⟩` is in it, every possible element of `a` is matched, densely below
`p`, by a possible element of `b`, and conversely. Because membership is well founded this is the
usual relation defined by recursion on names, and it can be handled without replacement.
-/

@[expose] public section

namespace SetModel

universe u

section Definitions

variable {V : Type u} [L.Structure V] [IsZ V]

/-- The name of the element `x` of the ground model. -/
noncomputable def chk (x : V) : V := opair ∅ x

/-- The name whose possible elements are listed, with their conditions, in `τ`. -/
noncomputable def nm (τ : V) : V := opair (succ ∅) τ

/-- `c` is an element of the name `a` under the condition `s`. -/
def NE (P a c s : V) : Prop :=
  s ∈ P ∧ ((∃ τ, a = nm τ ∧ opair c s ∈ τ) ∨ ∃ x y, a = chk x ∧ c = chk y ∧ y ∈ x)

/-- `q ≤ p` for the relation `R` on `P`. -/
def Le (P R q p : V) : Prop := q ∈ P ∧ p ∈ P ∧ opair q p ∈ R

/-- `(P, R)` is a forcing notion: `R` is reflexive and transitive on the nonempty set `P`. -/
def IsPoset (P R : V) : Prop :=
  (∃ p, p ∈ P) ∧ (∀ p, p ∈ P → Le P R p p) ∧ ∀ p q r, Le P R p q → Le P R q r → Le P R p r

end Definitions

variable {V : Type u} [L.Structure V] [IsZT V]

/-! ### Names -/

@[defn] protected theorem DT.chk {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => chk (f c) := (DT.const ∅).opair hf

@[defn] protected theorem DT.nm {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => nm (f c) := (DT.const (succ ∅)).opair hf

@[simp] theorem chk_inj {x y : V} : chk x = chk y ↔ x = y := by simp [chk]

@[simp] theorem nm_inj {x y : V} : nm x = nm y ↔ x = y := by simp [nm]

@[simp] theorem chk_ne_nm (x y : V) : chk x ≠ nm y := fun h =>
  succ_ne_empty (∅ : V) (opair_inj.1 h).1.symm

@[simp] theorem nm_ne_chk (x y : V) : nm x ≠ chk y := (chk_ne_nm y x).symm

@[defn] protected theorem DP.NE {n : ℕ} {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => NE (f c) (g c) (h c) (k c) :=
  DP.comp₄ (P := NE) ((by prove_def : DP fun c : Fin 4 → V => c 3 ∈ c 0 ∧
    ((∃ τ, c 1 = nm τ ∧ opair (c 2) (c 3) ∈ τ) ∨ ∃ x, ∃ y, c 1 = chk x ∧ c 2 = chk y ∧ y ∈ x)).congr
      fun _ => Iff.rfl) hf hg hh hk

@[simp] theorem NE_nm {P τ c s : V} : NE P (nm τ) c s ↔ s ∈ P ∧ opair c s ∈ τ := by
  simp [NE]

@[simp] theorem NE_chk {P x c s : V} : NE P (chk x) c s ↔ s ∈ P ∧ ∃ y, y ∈ x ∧ c = chk y := by
  simp only [NE, chk_ne_nm, false_and, exists_false, false_or, chk_inj]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨x', y, rfl, h1, h2⟩; exact ⟨y, h2, h1⟩
  · rintro ⟨y, h1, h2⟩; exact ⟨x, y, rfl, h2, h1⟩

theorem NE.mem {P a c s : V} (h : NE P a c s) : s ∈ P := h.1

/-- `T` contains the possible elements of its members. -/
def NClosed (P T : V) : Prop := ∀ b, b ∈ T → ∀ c s, NE P b c s → c ∈ T

/-- Every name belongs to a set of names closed under possible elements. -/
theorem exists_nclosed (P a : V) : ∃ T : V, a ∈ T ∧ NClosed P T := by
  obtain ⟨t, hat, ht⟩ := exists_trans a
  have h2 : ∀ {u v : V}, opair u v ∈ t → u ∈ t ∧ v ∈ t := fun {u v} h => by
    have h1 : upair u v ∈ t := ht _ h _ (mem_upair.2 (.inr rfl))
    exact ⟨ht _ h1 _ (mem_upair.2 (.inl rfl)), ht _ h1 _ (mem_upair.2 (.inr rfl))⟩
  refine ⟨t ∪ prod (upair ∅ ∅) t, mem_union.2 (.inl hat), fun b hb c s hc => ?_⟩
  obtain ⟨-, ⟨τ, rfl, hτ⟩ | ⟨x, y, rfl, rfl, hy⟩⟩ := hc
  · rcases mem_union.1 hb with hb | hb
    · exact mem_union.2 (.inl (h2 (ht _ (h2 hb).2 _ hτ)).1)
    · have := (opair_mem_prod.1 hb).1
      exact (succ_ne_empty (∅ : V) (by simpa using this)).elim
  · refine mem_union.2 (.inr (opair_mem_prod.2 ⟨by simp, ?_⟩))
    rcases mem_union.1 hb with hb | hb
    · exact ht _ (h2 hb).2 _ hy
    · exact ht _ (opair_mem_prod.1 hb).2 _ hy

/-- Induction on names. -/
theorem name_induction {P : V} {Q : V → Prop} (hQ : DP fun c : Fin 1 → V => Q (c 0))
    (h : ∀ a, (∀ c s, NE P a c s → Q c) → Q a) (a : V) : Q a := by
  have hQ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => Q (f c) :=
    fun hf => DP.comp₁ hQ hf
  have key : ∀ x : V, Q (chk x) := mem_induction (by prove_def) fun x ih => h _ fun c s hc => by
    obtain ⟨-, y, hy, rfl⟩ := NE_chk.1 hc
    exact ih y hy
  refine inTC_induction hQ (fun x ih => h _ fun c s hc => ?_) a
  obtain ⟨-, ⟨τ, rfl, hτ⟩ | ⟨x, y, rfl, rfl, hy⟩⟩ := hc
  · refine ih (upair (succ ∅) τ) (mem_upair.2 (.inr rfl)) c fun t ht h1 => ?_
    have h2 := ht _ (ht _ h1 _ (mem_upair.2 (.inr rfl))) _ hτ
    exact ht _ (ht _ h2 _ (mem_upair.2 (.inr rfl))) _ (mem_upair.2 (.inl rfl))
  · exact key y

/-! ### Forcing notions -/

@[defn] protected theorem DP.Le {n : ℕ} {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) : DP fun c => Le (f c) (g c) (h c) (k c) :=
  DP.comp₄ (P := Le) ((by prove_def : DP fun c : Fin 4 → V => c 2 ∈ c 0 ∧ c 3 ∈ c 0 ∧
    opair (c 2) (c 3) ∈ c 1).congr fun _ => Iff.rfl) hf hg hh hk

@[defn] protected theorem DP.isPoset {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsPoset (f c) (g c) :=
  DP.comp₂ (P := IsPoset) ((by prove_def : DP fun c : Fin 2 → V => (∃ p, p ∈ c 0) ∧
    (∀ p, p ∈ c 0 → Le (c 0) (c 1) p p) ∧
      ∀ p, ∀ q, ∀ r, Le (c 0) (c 1) p q → Le (c 0) (c 1) q r → Le (c 0) (c 1) p r).congr
        fun _ => Iff.rfl) hf hg

namespace IsPoset

variable {P R p q r : V}

theorem refl (h : IsPoset P R) (hp : p ∈ P) : Le P R p p := h.2.1 p hp

theorem trans (h : IsPoset P R) (hpq : Le P R p q) (hqr : Le P R q r) : Le P R p r :=
  h.2.2 p q r hpq hqr

end IsPoset

/-! ### The forcing relation for equality -/

/-- Every possible element of `a` is matched densely below `p` by a possible element of `b`. -/
def Match (P R : V) (E : V → V → V → Prop) (p a b : V) : Prop :=
  ∀ c s q, NE P a c s → Le P R q p → Le P R q s →
    ∃ r d t, Le P R r q ∧ NE P b d t ∧ Le P R r t ∧ E r c d

/-- `E` is a bisimulation of names. -/
def Bisim (P R : V) (E : V → V → V → Prop) : Prop :=
  ∀ p a b, E p a b → p ∈ P ∧ Match P R E p a b ∧ Match P R (fun r c d => E r d c) p b a

/-- `p` forces `a = b`. -/
def FEq (P R p a b : V) : Prop :=
  ∃ S : V, Bisim P R (fun p a b => opair p (opair a b) ∈ S) ∧ opair p (opair a b) ∈ S

/-- `p` forces `a ∈ b`. -/
def FMem (P R p a b : V) : Prop :=
  p ∈ P ∧ ∀ q, Le P R q p → ∃ r d t, Le P R r q ∧ NE P b d t ∧ Le P R r t ∧ FEq P R r a d

@[defn] protected theorem DP.FEq {n : ℕ} {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) : DP fun c => FEq (f c) (g c) (h c) (k c) (l c) :=
  DP.comp₅ (P := FEq) ((by unfold Bisim Match; prove_def : DP fun c : Fin 5 → V =>
    ∃ S : V, Bisim (c 0) (c 1) (fun p a b => opair p (opair a b) ∈ S) ∧
      opair (c 2) (opair (c 3) (c 4)) ∈ S).congr fun _ => Iff.rfl) hf hg hh hk hl

@[defn] protected theorem DP.FMem {n : ℕ} {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) (hk : DT k) (hl : DT l) : DP fun c => FMem (f c) (g c) (h c) (k c) (l c) :=
  DP.comp₅ (P := FMem) ((by prove_def : DP fun c : Fin 5 → V => c 2 ∈ c 0 ∧
    ∀ q, Le (c 0) (c 1) q (c 2) → ∃ r, ∃ d, ∃ t, Le (c 0) (c 1) r q ∧ NE (c 0) (c 4) d t ∧
      Le (c 0) (c 1) r t ∧ FEq (c 0) (c 1) r (c 3) d).congr fun _ => Iff.rfl) hf hg hh hk hl

section Atomic

variable {P R p q r a b c : V}

theorem Match.mono {E F : V → V → V → Prop} (h : ∀ r c d, E r c d → F r c d)
    (hE : Match P R E p a b) : Match P R F p a b := fun c s q hc hqp hqs =>
  let ⟨r, d, t, h1, h2, h3, h4⟩ := hE c s q hc hqp hqs
  ⟨r, d, t, h1, h2, h3, h _ _ _ h4⟩

/-- Equality is forced by any condition related by a definable bisimulation. -/
theorem Bisim.fEq {E : V → V → V → Prop} (hE : DP fun c : Fin 3 → V => E (c 0) (c 1) (c 2))
    (h : Bisim P R E) (hab : E p a b) : FEq P R p a b := by
  obtain ⟨T, haT, hT⟩ := exists_nclosed P a
  obtain ⟨U, hbU, hU⟩ := exists_nclosed P b
  have hE' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h →
      DP fun c => E (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hE hf hg hh
  have hmem : ∀ p a b, opair p (opair a b) ∈ sep (prod P (prod T U)) (fun z =>
      ∃ p, ∃ a, ∃ b, z = opair p (opair a b) ∧ E p a b) ↔ p ∈ P ∧ a ∈ T ∧ b ∈ U ∧ E p a b := by
    intro p a b
    rw [mem_sep]
    simp only [opair_mem_prod, opair_inj]
    grind
  refine ⟨_, fun p a b hp => ?_, (hmem p a b).2 ⟨(h p a b hab).1, haT, hbU, hab⟩⟩
  obtain ⟨hpP, haT, hbU, hab⟩ := (hmem p a b).1 hp
  obtain ⟨-, h1, h2⟩ := h p a b hab
  refine ⟨hpP, fun c s q hc hqp hqs => ?_, fun c s q hc hqp hqs => ?_⟩
  · obtain ⟨r, d, t, h3, h4, h5, h6⟩ := h1 c s q hc hqp hqs
    exact ⟨r, d, t, h3, h4, h5, (hmem _ _ _).2 ⟨h3.1, hT a haT c s hc, hU b hbU d t h4, h6⟩⟩
  · obtain ⟨r, d, t, h3, h4, h5, h6⟩ := h2 c s q hc hqp hqs
    exact ⟨r, d, t, h3, h4, h5, (hmem _ _ _).2 ⟨h3.1, hT a haT d t h4, hU b hbU c s hc, h6⟩⟩

theorem fEq_bisim (P R : V) : Bisim P R (FEq P R) := by
  rintro p a b ⟨S, hS, hab⟩
  obtain ⟨h0, h1, h2⟩ := hS p a b hab
  exact ⟨h0, h1.mono fun r c d h => ⟨S, hS, h⟩, h2.mono fun r c d h => ⟨S, hS, h⟩⟩

theorem FEq.mem (h : FEq P R p a b) : p ∈ P := (fEq_bisim P R p a b h).1

theorem FEq.refl (hP : IsPoset P R) (hp : p ∈ P) (a : V) : FEq P R p a a := by
  refine Bisim.fEq (E := fun p a b => p ∈ P ∧ a = b) (by prove_def) ?_ ⟨hp, rfl⟩
  rintro p a b ⟨hp, rfl⟩
  exact ⟨hp, fun c s q hc _ hqs => ⟨q, c, s, hP.refl hqs.1, hc, hqs, hqs.1, rfl⟩,
    fun c s q hc _ hqs => ⟨q, c, s, hP.refl hqs.1, hc, hqs, hqs.1, rfl⟩⟩

theorem FEq.symm (h : FEq P R p a b) : FEq P R p b a := by
  refine Bisim.fEq (E := fun p a b => FEq P R p b a) (by prove_def) (fun p a b h => ?_) h
  obtain ⟨h0, h1, h2⟩ := fEq_bisim P R p b a h
  exact ⟨h0, h2, h1⟩

theorem FEq.mono (hP : IsPoset P R) (h : FEq P R p a b) (hq : Le P R q p) : FEq P R q a b := by
  refine Bisim.fEq (E := fun q a b => ∃ p, Le P R q p ∧ FEq P R p a b) (by prove_def) ?_
    ⟨p, hq, h⟩
  rintro q a b ⟨p, hq, h⟩
  obtain ⟨-, h1, h2⟩ := fEq_bisim P R p a b h
  refine ⟨hq.1, fun c s r hc hr hrs => ?_, fun c s r hc hr hrs => ?_⟩
  · obtain ⟨r', d, t, h3, h4, h5, h6⟩ := h1 c s r hc (hP.trans hr hq) hrs
    exact ⟨r', d, t, h3, h4, h5, r', hP.refl h3.1, h6⟩
  · obtain ⟨r', d, t, h3, h4, h5, h6⟩ := h2 c s r hc (hP.trans hr hq) hrs
    exact ⟨r', d, t, h3, h4, h5, r', hP.refl h3.1, h6⟩

theorem FEq.trans (hP : IsPoset P R) (hab : FEq P R p a b) (hbc : FEq P R p b c) :
    FEq P R p a c := by
  have key : ∀ p a b c, FEq P R p a b → FEq P R p b c →
      Match P R (fun r x z => ∃ y, FEq P R r x y ∧ FEq P R r y z) p a c := by
    intro p a b c hab hbc x s q hx hqp hqs
    obtain ⟨-, h1, -⟩ := fEq_bisim P R p a b hab
    obtain ⟨-, h2, -⟩ := fEq_bisim P R p b c hbc
    obtain ⟨r, y, t, h3, h4, h5, h6⟩ := h1 x s q hx hqp hqs
    obtain ⟨r', z, t', h7, h8, h9, h10⟩ := h2 y t r h4 (hP.trans h3 hqp) h5
    exact ⟨r', z, t', hP.trans h7 h3, h8, h9, y, h6.mono hP h7, h10⟩
  refine Bisim.fEq (E := fun p a c => ∃ b, FEq P R p a b ∧ FEq P R p b c) (by prove_def) ?_
    ⟨b, hab, hbc⟩
  rintro p a c ⟨b, hab, hbc⟩
  exact ⟨hab.mem, key p a b c hab hbc, (key p c b a hbc.symm hab.symm).mono
    fun r x z ⟨y, h1, h2⟩ => ⟨y, h2.symm, h1.symm⟩⟩

/-- What is forced densely below `p` is forced by `p`: equality. -/
theorem FEq.of_dense (hP : IsPoset P R) (hp : p ∈ P)
    (h : ∀ q, Le P R q p → ∃ r, Le P R r q ∧ FEq P R r a b) : FEq P R p a b := by
  refine Bisim.fEq (E := fun p a b => p ∈ P ∧ ∀ q, Le P R q p → ∃ r, Le P R r q ∧ FEq P R r a b)
    (by prove_def) ?_ ⟨hp, h⟩
  have key : ∀ {r c d}, FEq P R r c d →
      r ∈ P ∧ ∀ q, Le P R q r → ∃ r, Le P R r q ∧ FEq P R r c d := fun h =>
    ⟨h.mem, fun q hq => ⟨q, hP.refl hq.1, h.mono hP hq⟩⟩
  rintro p a b ⟨hp, h⟩
  refine ⟨hp, fun c s q hc hqp hqs => ?_, fun c s q hc hqp hqs => ?_⟩
  · obtain ⟨r, hr, hab⟩ := h q hqp
    obtain ⟨-, h1, -⟩ := fEq_bisim P R r a b hab
    obtain ⟨r', d, t, h3, h4, h5, h6⟩ := h1 c s r hc (hP.refl hr.1) (hP.trans hr hqs)
    exact ⟨r', d, t, hP.trans h3 hr, h4, h5, key h6⟩
  · obtain ⟨r, hr, hab⟩ := h q hqp
    obtain ⟨-, -, h1⟩ := fEq_bisim P R r a b hab
    obtain ⟨r', d, t, h3, h4, h5, h6⟩ := h1 c s r hc (hP.refl hr.1) (hP.trans hr hqs)
    exact ⟨r', d, t, hP.trans h3 hr, h4, h5, key h6⟩

/-! ### The forcing relation for membership -/

theorem FMem.mono (hP : IsPoset P R) (h : FMem P R p a b) (hq : Le P R q p) : FMem P R q a b :=
  ⟨hq.1, fun r hr => h.2 r (hP.trans hr hq)⟩

theorem FMem.of_dense (hP : IsPoset P R) (hp : p ∈ P)
    (h : ∀ q, Le P R q p → ∃ r, Le P R r q ∧ FMem P R r a b) : FMem P R p a b := by
  refine ⟨hp, fun q hq => ?_⟩
  obtain ⟨r, hr, -, h1⟩ := h q hq
  obtain ⟨r', d, t, h2, h3⟩ := h1 r (hP.refl hr.1)
  exact ⟨r', d, t, hP.trans h2 hr, h3⟩

theorem NE.fMem (hP : IsPoset P R) {s : V} (h : NE P b a s) (hp : Le P R p s) : FMem P R p a b :=
  ⟨hp.1, fun q hq => ⟨q, a, s, hP.refl hq.1, h, hP.trans hq hp, .refl hP hq.1 a⟩⟩

theorem FMem.congr_left (hP : IsPoset P R) (h : FMem P R p a b) (hac : FEq P R p a c) :
    FMem P R p c b := by
  refine ⟨h.1, fun q hq => ?_⟩
  obtain ⟨r, d, t, h1, h2, h3, h4⟩ := h.2 q hq
  exact ⟨r, d, t, h1, h2, h3, (hac.symm.mono hP (hP.trans h1 hq)).trans hP h4⟩

theorem FMem.congr_right (hP : IsPoset P R) (h : FMem P R p a b) (hbc : FEq P R p b c) :
    FMem P R p a c := by
  refine ⟨h.1, fun q hq => ?_⟩
  obtain ⟨r, d, t, h1, h2, h3, h4⟩ := h.2 q hq
  obtain ⟨-, h5, -⟩ := fEq_bisim P R p b c hbc
  obtain ⟨r', e, t', h6, h7, h8, h9⟩ := h5 d t r h2 (hP.trans h1 hq) h3
  exact ⟨r', e, t', hP.trans h6 h1, h7, h8, (h4.mono hP h6).trans hP h9⟩

/-- Equality is forced when each possible element of one name is forced to be in the other. -/
theorem FEq.of_mem (hP : IsPoset P R) (hp : p ∈ P)
    (h1 : ∀ c s q, NE P a c s → Le P R q p → Le P R q s → FMem P R q c b)
    (h2 : ∀ c s q, NE P b c s → Le P R q p → Le P R q s → FMem P R q c a) : FEq P R p a b := by
  refine Bisim.fEq (E := fun p a b => p ∈ P ∧
      (∀ c, ∀ s, ∀ q, NE P a c s → Le P R q p → Le P R q s → FMem P R q c b) ∧
      ∀ c, ∀ s, ∀ q, NE P b c s → Le P R q p → Le P R q s → FMem P R q c a)
    (by prove_def) ?_ ⟨hp, h1, h2⟩
  have key : ∀ {r c d}, FEq P R r c d → r ∈ P ∧
      (∀ x, ∀ s, ∀ q, NE P c x s → Le P R q r → Le P R q s → FMem P R q x d) ∧
      ∀ x, ∀ s, ∀ q, NE P d x s → Le P R q r → Le P R q s → FMem P R q x c := fun {r c d} h =>
    ⟨h.mem, fun x s q hx hq hs => (hx.fMem hP hs).congr_right hP (h.mono hP hq),
      fun x s q hx hq hs => (hx.fMem hP hs).congr_right hP (h.symm.mono hP hq)⟩
  rintro p a b ⟨hp, h1, h2⟩
  refine ⟨hp, fun c s q hc hqp hqs => ?_, fun c s q hc hqp hqs => ?_⟩
  · obtain ⟨r, d, t, h3, h4, h5, h6⟩ := (h1 c s q hc hqp hqs).2 q (hP.refl hqp.1)
    exact ⟨r, d, t, h3, h4, h5, key h6⟩
  · obtain ⟨r, d, t, h3, h4, h5, h6⟩ := (h2 c s q hc hqp hqs).2 q (hP.refl hqp.1)
    exact ⟨r, d, t, h3, h4, h5, key h6.symm⟩

end Atomic

end SetModel
