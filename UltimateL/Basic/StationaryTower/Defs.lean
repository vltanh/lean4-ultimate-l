module

public import UltimateL.Basic.SetTheory.Stationary
public import UltimateL.Basic.Forcing.ExtensionZFC

/-!
# The stationary towers

For a limit ordinal `δ`, the conditions of the full tower `towerP δ` are the stationary sets in
`V_δ`, and those of the countable tower `towerQ δ` the ones whose elements are countable. The order is
`c ≤ a` when `⋃ a ⊆ ⋃ c` and `x ∩ ⋃ a ∈ a` for all `x ∈ c`.

A generic filter on a tower is a tower ultrafilter (`Generic.uf`), and its ultrapower is the generic
ultrapower of `V`. `IsCollapse J π` says that `π` is the Mostowski collapse of the generic ultrapower
onto a transitive class `M` of `V[J]`, amenable to `V[J]`: its restriction to the functions in any set
of `V` belongs to `V[J]`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The conditions of the full stationary tower. -/
noncomputable def condP (δ : V) : V := sep (Vs δ) IsStat

/-- The conditions of the countable stationary tower. -/
noncomputable def condQ (δ : V) : V := sep (Vs δ) fun a => IsStat a ∧ ∀ x, x ∈ a → x ≼ᶜ omega

/-- The order of a tower with the conditions `P`. -/
noncomputable def towerRel (P : V) : V := sep (prod P P) fun z => ∃ c, ∃ a, z = opair c a ∧ Pr c a

@[defn] protected theorem DT.condP {f : (Fin n → V) → V} (hf : DT f) : DT fun c => condP (f c) := by
  unfold SetModel.condP; prove_def

@[defn] protected theorem DT.condQ {f : (Fin n → V) → V} (hf : DT f) : DT fun c => condQ (f c) := by
  unfold SetModel.condQ; prove_def

@[defn] protected theorem DT.towerRel {f : (Fin n → V) → V} (hf : DT f) :
    DT fun c => towerRel (f c) := by unfold SetModel.towerRel; prove_def

theorem mem_condP {δ a : V} : a ∈ condP δ ↔ a ∈ Vs δ ∧ IsStat a := by rw [condP, mem_sep]

theorem mem_condQ {δ a : V} :
    a ∈ condQ δ ↔ a ∈ Vs δ ∧ IsStat a ∧ ∀ x, x ∈ a → x ≼ᶜ omega := by rw [condQ, mem_sep]

/-- `A` is predense: every condition is compatible with an element of `A`. Maximal antichains and dense
sets are predense. -/
def Predense (P A : V) : Prop := A ⊆ P ∧ ∀ a, a ∈ P → ∃ b, b ∈ A ∧ ∃ d, d ∈ P ∧ Pr d a ∧ Pr d b

@[defn] protected theorem DP.predense {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => Predense (f c) (g c) := by unfold Predense; prove_def

theorem le_towerRel {P c a : V} : Le P (towerRel P) c a ↔ c ∈ P ∧ a ∈ P ∧ Pr c a := by
  rw [Le, towerRel, mem_sep]
  constructor
  · rintro ⟨h1, h2, -, c', a', h, h3⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, opair_mem_prod.2 ⟨h1, h2⟩, c, a, rfl, h3⟩

theorem isPoset_towerRel {P : V} (h : ∃ p, p ∈ P) : IsPoset P (towerRel P) :=
  ⟨h, fun p hp => le_towerRel.2 ⟨hp, hp, .refl p⟩, fun p q r h1 h2 => by
    obtain ⟨h3, -, h4⟩ := le_towerRel.1 h1
    obtain ⟨-, h5, h6⟩ := le_towerRel.1 h2
    exact le_towerRel.2 ⟨h3, h5, h4.trans h6⟩⟩

/-- The set `{∅}` is a condition: the weakest one. -/
theorem isStat_one : IsStat (upair ∅ ∅ : V) := fun F hF => by
  have h0 : sUnion (upair ∅ ∅ : V) = ∅ := ext fun z => by simp
  rw [h0] at hF
  refine ⟨∅, by simp, fun s hs => ?_⟩
  exact fins_subset (hF.app_mem hs)

theorem one_mem_Vs {δ : V} (hδ : IsLim δ) : (upair ∅ ∅ : V) ∈ Vs δ := by
  obtain ⟨β, hβ⟩ := hδ.2.1
  have h0 : ∅ ∈ δ := by
    rcases isOrd_empty.trichotomy (hδ.1.mem hβ) with h | h | h
    · exact hδ.1.trans h hβ
    · exact h ▸ hβ
    · exact (notMem_empty β h).elim
  refine (mem_Vs hδ.1).2 ?_
  have h1 : rk (upair ∅ ∅ : V) ⊆ succ ∅ := rk_subset isOrd_empty.succ fun y hy => by
    rw [mem_upair, or_self] at hy
    rw [hy, rk_ord isOrd_empty]; exact mem_succ.2 (.inr rfl)
  rcases ((isOrd_rk _).subset_iff isOrd_empty.succ).1 h1 with h | h
  · exact hδ.1.trans h (hδ.2.2 _ h0)
  · exact h ▸ hδ.2.2 _ h0

/-- The full stationary tower `ℙ_{<δ}`. -/
noncomputable def towerP (δ : V) (hδ : IsLim δ) : ForcingNotion V :=
  ⟨condP δ, towerRel (condP δ), isPoset_towerRel
    ⟨_, mem_condP.2 ⟨one_mem_Vs hδ, isStat_one⟩⟩⟩

/-- The countable stationary tower `ℚ_{<δ}`. -/
noncomputable def towerQ (δ : V) (hδ : IsLim δ) : ForcingNotion V :=
  ⟨condQ δ, towerRel (condQ δ), isPoset_towerRel
    ⟨_, mem_condQ.2 ⟨one_mem_Vs hδ, isStat_one, fun x hx => by
      rw [mem_upair, or_self] at hx
      exact hx ▸ leC_of_subset fun z hz => (notMem_empty z hz).elim⟩⟩⟩

/-- `ℙ` is one of the two stationary towers at `δ`. -/
inductive IsTower (δ : V) : ForcingNotion V → Prop
  | full (hδ : IsLim δ) : IsTower δ (towerP δ hδ)
  | countable (hδ : IsLim δ) : IsTower δ (towerQ δ hδ)

/-- Splitting a condition of a tower. -/
theorem IsTower.split {δ : V} {ℙ : ForcingNotion V} (h : IsTower δ ℙ) {a : V} (ha : a ∈ ℙ.P)
    {D : V → Prop} (hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def) :
    ∃ b, Le ℙ.P ℙ.R b a ∧ b ⊆ a ∧ sUnion b = sUnion a ∧
      ((∀ x, x ∈ b → D x) ∨ ∀ x, x ∈ b → ¬ D x) := by
  have key : ∀ {E : V → Prop}, (DP fun c : Fin 1 → V => E (c 0)) →
      IsStat (sep a E) → sUnion (sep a E) = sUnion a →
      Le ℙ.P ℙ.R (sep a E) a ∧ sep a E ⊆ a ∧ sUnion (sep a E) = sUnion a := by
    intro E hE h1 h2
    have hmem : ∀ x, x ∈ sep a E ↔ x ∈ a ∧ E x := fun x => mem_sep hE
    have hsub : sep a E ⊆ a := fun x hx => ((hmem x).1 hx).1
    have hpr : Pr (sep a E) a := ⟨h2 ▸ Subset.refl _, fun x hx => by
      rw [inter_eq_left_of (subset_sUnion (hsub x hx))]; exact hsub x hx⟩
    have hV : ∀ {δ : V}, IsLim δ → a ∈ Vs δ → sep a E ∈ Vs δ := fun hδ h =>
      (mem_Vs hδ.1).2 (by
        rcases ((isOrd_rk _).subset_iff (isOrd_rk a)).1 (rk_mono hsub) with h' | h'
        · exact hδ.1.trans h' ((mem_Vs hδ.1).1 h)
        · exact h' ▸ (mem_Vs hδ.1).1 h)
    refine ⟨?_, hsub, h2⟩
    cases h with
    | full hδ =>
      exact le_towerRel.2 ⟨mem_condP.2 ⟨hV hδ (mem_condP.1 ha).1, h1⟩, ha, hpr⟩
    | countable hδ =>
      obtain ⟨h3, h4, h5⟩ := mem_condQ.1 ha
      exact le_towerRel.2 ⟨mem_condQ.2 ⟨hV hδ h3, h1, fun x hx => h5 x (hsub x hx)⟩, ha, hpr⟩
  have hst : IsStat a := by
    cases h with
    | full hδ => exact (mem_condP.1 ha).2
    | countable hδ => exact (mem_condQ.1 ha).2.1
  rcases hst.split hD with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨h3, h4, h5⟩ := key hD h1 h2
    exact ⟨_, h3, h4, h5, .inl fun x hx => ((mem_sep hD).1 hx).2⟩
  · obtain ⟨h3, h4, h5⟩ := key hD.not h1 h2
    exact ⟨_, h3, h4, h5, .inr fun x hx => ((mem_sep hD.not).1 hx).2⟩

theorem IsTower.pr {δ : V} {ℙ : ForcingNotion V} (h : IsTower δ ℙ) {b a : V}
    (hab : Le ℙ.P ℙ.R b a) : Pr b a := by
  cases h with
  | full hδ => exact (le_towerRel.1 hab).2.2
  | countable hδ => exact (le_towerRel.1 hab).2.2

theorem IsTower.isStat {δ : V} {ℙ : ForcingNotion V} (h : IsTower δ ℙ) {a : V} (ha : a ∈ ℙ.P) :
    IsStat a := by
  cases h with
  | full hδ => exact (mem_condP.1 ha).2
  | countable hδ => exact (mem_condQ.1 ha).2.1

end ZF

section ZFC

variable [IsZFC V]

namespace Generic

variable {δ : V} {ℙ : ForcingNotion V}

/-- A generic filter on a stationary tower is a tower ultrafilter. -/
def uf (J : Generic ℙ) (h : IsTower δ ℙ) : TowerUF V where
  J := J.carrier
  exists_mem := J.exists_mem
  empty_notMem h0 := by
    obtain ⟨x, hx⟩ := (h.isStat (J.mem_P h0)).nonempty
    exact notMem_empty x hx
  dir a b ha hb := by
    obtain ⟨c, hc, h1, h2⟩ := J.dir ha hb
    exact ⟨c, hc, h.pr h1, h.pr h2⟩
  ultra a ha D := by
    obtain ⟨b, hb, hba, h1⟩ := J.meets_below (D := fun b => (∀ x, x ∈ b → x ∩ sUnion a ∈ D) ∨
      ∀ x, x ∈ b → x ∩ sUnion a ∉ D) (by prove_def) ha fun q _ => by
        obtain ⟨b, h1, -, -, h2⟩ := h.split (a := q) (by assumption : Le ℙ.P ℙ.R q a).1
          (D := fun x => x ∩ sUnion a ∈ D)
        exact ⟨b, h1, h2⟩
    exact ⟨b, hb, h.pr hba, h1⟩

/-- `π` is the Mostowski collapse of the generic ultrapower onto a transitive class of `V[J]`, and
its restriction to the functions in any set of `V` is in `V[J]`. -/
structure IsCollapse (J : Generic ℙ) (h : IsTower δ ℙ) (π : (J.uf h).Ult → J.Ext) : Prop where
  mem_iff : ∀ x y, π x ∈ π y ↔ x ∈ y
  trans : ∀ x z, z ∈ π x → ∃ y, z = π y
  amenable : ∀ S : V, ∃ g : J.Ext, ∀ f : (J.uf h).Fnc, f.1 ∈ S →
    ∀ y, opair (J.val (chk f.1)) y ∈ g ↔ y = π ((J.uf h).cls f)

end Generic

end ZFC

end SetModel
