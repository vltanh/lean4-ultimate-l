module

public import UltimateL.Basic.Forcing.ExtensionAxioms
public import UltimateL.Basic.SetTheory.Choice

/-!
# ZF and ZFC in a generic extension

A generic extension of a model of ZF is a model of ZF, and a generic extension of a model of ZFC is a model of ZFC.
Replacement follows from collection in the ground model, and choice from an enumeration, by an ordinal of the ground model,
of a set of names.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZT

variable [IsZT V]

/-- A name for the unordered pair of the values of `a` and `b`. -/
noncomputable def upN (P a b : V) : V := nm (prod (upair a b) P)

/-- A name for the ordered pair of the values of `a` and `b`. -/
noncomputable def opN (P a b : V) : V := upN P (upN P a a) (upN P a b)

@[defn] protected theorem DT.upN {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => upN (f c) (g c) (h c) := by unfold SetModel.upN; prove_def

@[defn] protected theorem DT.opN {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g)
    (hh : DT h) : DT fun c => opN (f c) (g c) (h c) := by unfold SetModel.opN; prove_def

theorem fEq_chk {P R : V} (hP : IsPoset P R) (x : V) :
    ∀ p y, FEq P R p (chk x) (chk y) → x = y := by
  refine mem_induction (P := fun x => ∀ p y, FEq P R p (chk x) (chk y) → x = y) (by prove_def)
    (fun x ih p y h => ?_) x
  obtain ⟨hp, h1, h2⟩ := fEq_bisim P R p _ _ h
  refine ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨r, d, t, -, h3, -, h4⟩ :=
      h1 (chk z) p p (NE_chk.2 ⟨hp, z, hz, rfl⟩) (hP.refl hp) (hP.refl hp)
    obtain ⟨-, w, hw, rfl⟩ := NE_chk.1 h3
    exact ih z hz r w h4 ▸ hw
  · obtain ⟨r, d, t, -, h3, -, h4⟩ :=
      h2 (chk z) p p (NE_chk.2 ⟨hp, z, hz, rfl⟩) (hP.refl hp) (hP.refl hp)
    obtain ⟨-, w, hw, rfl⟩ := NE_chk.1 h3
    exact ih w hw r z h4 ▸ hw

namespace Generic

variable {ℙ : ForcingNotion V} (G : Generic ℙ)

/-- The map from the ground model to the extension is injective. -/
@[simp] theorem val_chk_inj {x y : V} : G.val (chk x) = G.val (chk y) ↔ x = y :=
  ⟨fun h => let ⟨p, _, h⟩ := G.val_eq.1 h; fEq_chk ℙ.isPoset x p y h, fun h => h ▸ rfl⟩

theorem val_chk_mem {x y : V} : G.val (chk x) ∈ G.val (chk y) ↔ x ∈ y := by simp

/-- The value of the name with the possible elements `T`, each under every condition. -/
theorem mem_val_full {T : V} {y : G.Ext} :
    y ∈ G.val (nm (prod T ℙ.P)) ↔ ∃ c, c ∈ T ∧ y = G.val c := by
  rw [G.mem_val]
  constructor
  · rintro ⟨c, s, h, -, rfl⟩
    exact ⟨c, (opair_mem_prod.1 (NE_nm.1 h).2).1, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨p, hp⟩ := G.exists_mem
    exact ⟨c, p, NE_nm.2 ⟨G.mem_P hp, opair_mem_prod.2 ⟨hc, G.mem_P hp⟩⟩, hp, rfl⟩

@[simp] theorem val_upN (a b : V) : G.val (upN ℙ.P a b) = upair (G.val a) (G.val b) :=
  ext fun y => by
    rw [upN, G.mem_val_full, mem_upair]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rcases mem_upair.1 hc with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨a, by simp, rfl⟩
      · exact ⟨b, by simp, rfl⟩

@[simp] theorem val_opN (a b : V) : G.val (opN ℙ.P a b) = opair (G.val a) (G.val b) := by
  simp [opN, opair]

end Generic

end ZT

namespace Generic

section ZF

variable [IsZF V] {ℙ : ForcingNotion V} (G : Generic ℙ)

theorem replacement_axiom (F : G.Ext → G.Ext → Prop) (hF : DP fun c : Fin 2 → G.Ext => F (c 0) (c 1))
    (x : G.Ext) (hfun : ∀ w, w ∈ x → ∀ y z, F w y → F w z → y = z) :
    ∃ b : G.Ext, ∀ y, y ∈ b ↔ ∃ w, w ∈ x ∧ F w y := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → G.Ext) → G.Ext}, DT f → DT g → DP fun c => F (f c) (g c) :=
    fun hf hg => DP.comp₂ hF hf hg
  obtain ⟨a, rfl⟩ := G.val_surjective x
  obtain ⟨T, haT, hT⟩ := exists_nclosed ℙ.P a
  obtain ⟨n, ψ, e, hψ⟩ := hF.exists_formula
  choose e' he' using fun i => G.val_surjective (e i)
  let w : V → V → Fin (n + 2) → V := fun c b => Fin.append e' ![c, b]
  have hw : ∀ c b, F (G.val c) (G.val b) ↔ ∃ p, p ∈ G ∧ Forces ℙ.P ℙ.R ψ p (w c b) := fun c b => by
    refine (hψ ![G.val c, G.val b]).trans ?_
    rw [← G.realize_iff ψ (w c b)]
    refine iff_of_eq (congrArg _ ?_)
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [w, he']
    · fin_cases i <;> simp [w]
  have hdef : ∀ {m : ℕ} {f g h : (Fin m → V) → V}, DT f → DT g → DT h →
      DP fun c => Forces ℙ.P ℙ.R ψ (f c) (w (g c) (h c)) := by
    intro m f g h hf hg hh
    refine (DP.forces ψ (.const _) (.const _) hf
      (v := Fin.append (fun i _ => e' i) ![g, h]) ?_).congr fun c => iff_of_eq (congrArg _ ?_)
    · refine Fin.addCases (fun i => ?_) fun i => ?_
      · simpa using DT.const (e' i)
      · fin_cases i <;> simpa
    · ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [w]
      · fin_cases i <;> simp [w]
  -- a set of names with a witness for each name in `T` and each condition
  obtain ⟨B, hB⟩ := exists_collection (F := fun z b => ∀ c, ∀ p, z = opair c p →
      (∃ b', Forces ℙ.P ℙ.R ψ p (w c b')) → Forces ℙ.P ℙ.R ψ p (w c b)) (prod T ℙ.P) (fun z hz => by
    obtain ⟨c, p, -, -, rfl⟩ := mem_prod.1 hz
    by_cases h : ∃ b', Forces ℙ.P ℙ.R ψ p (w c b')
    · obtain ⟨b, hb⟩ := h
      refine ⟨b, fun c' p' h _ => ?_⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h; exact hb
    · refine ⟨∅, fun c' p' h' h'' => ?_⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h'; exact (h h'').elim)
  obtain ⟨u, -, hu⟩ := G.exists_name B (φ := fun y => ∃ w, w ∈ G.val a ∧ F w y) (by prove_def)
  refine ⟨_, fun y => (hu y).trans ⟨?_, fun hy => ?_⟩⟩
  · rintro ⟨b, -, rfl, h⟩; exact h
  · obtain ⟨v, hv, hvy⟩ := hy
    obtain ⟨c, s, hc, -, rfl⟩ := G.mem_val.1 hv
    obtain ⟨b, rfl⟩ := G.val_surjective y
    obtain ⟨p, hp, h⟩ := (hw c b).1 hvy
    obtain ⟨b', hb', h'⟩ := hB (opair c p) (opair_mem_prod.2 ⟨hT a haT c s hc, G.mem_P hp⟩)
    have h2 : F (G.val c) (G.val b') := (hw c b').2 ⟨p, hp, h' c p rfl ⟨b, h⟩⟩
    exact ⟨b', hb', hfun _ hv _ _ hvy h2, hfun _ hv _ _ hvy h2 ▸ ⟨_, hv, hvy⟩⟩

/-- A generic extension of a model of ZF is a model of ZF. -/
instance : IsZF G.Ext where
  replacement := G.replacement_axiom

end ZF

section ZFC

variable [IsZFC V] {ℙ : ForcingNotion V} (G : Generic ℙ)

theorem choice_axiom (x : G.Ext) (hne : ∀ w, w ∈ x → ∃ y, y ∈ w)
    (hdisj : ∀ w w', w ∈ x → w' ∈ x → (∃ z, z ∈ w ∧ z ∈ w') → w = w') :
    ∃ c : G.Ext, ∀ w, w ∈ x → ∃ y, ∀ z, z ∈ c ∧ z ∈ w ↔ z = y := by
  obtain ⟨a, rfl⟩ := G.val_surjective x
  obtain ⟨T, haT, hT⟩ := exists_nclosed ℙ.P a
  obtain ⟨α, f, hα, hf, hfT, -⟩ := exists_ordinal_enum T
  -- the enumeration of the values of the names in `T`, in the extension
  let E : G.Ext := G.val (nm (prod (repl α fun β => opN ℙ.P (chk β) (app f β)) ℙ.P))
  have hE : ∀ z, z ∈ E ↔ ∃ β, β ∈ α ∧ z = opair (G.val (chk β)) (G.val (app f β)) := fun z => by
    simp only [E, G.mem_val_full]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨β, hβ, rfl⟩ := (mem_repl).1 hc
      exact ⟨β, hβ, by simp⟩
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨_, mem_repl_of_mem hβ, by simp⟩
  have hTE : ∀ w y, w ∈ G.val a → y ∈ w → ∃ β, β ∈ α ∧ y = G.val (app f β) := fun w y hw hy => by
    obtain ⟨d, s, hd, -, rfl⟩ := G.mem_val.1 hw
    obtain ⟨c, t, hc, -, rfl⟩ := G.mem_val.1 hy
    have hcT := hT d (hT a haT d s hd) c t hc
    rw [← hfT, mem_ran] at hcT
    obtain ⟨β, hβ⟩ := hcT
    have hβα : β ∈ α := (opair_mem_prod.1 (hf.1 _ hβ)).1
    exact ⟨β, hβα, by rw [← (hf.opair_mem_iff hβα).1 hβ]⟩
  let C : G.Ext := sep (sUnion (G.val a)) fun y => ∃ w, w ∈ G.val a ∧ y ∈ w ∧ ∃ β, opair β y ∈ E ∧
    ∀ γ, γ ∈ β → ∀ y', opair γ y' ∈ E → y' ∉ w
  have hC : ∀ y, y ∈ C ↔ y ∈ sUnion (G.val a) ∧ ∃ w, w ∈ G.val a ∧ y ∈ w ∧ ∃ β, opair β y ∈ E ∧
    ∀ γ, γ ∈ β → ∀ y', opair γ y' ∈ E → y' ∉ w := fun y => mem_sep
  refine ⟨C, fun w hw => ?_⟩
  obtain ⟨y₀, hy₀⟩ := hne w hw
  obtain ⟨β₀, hβ₀, rfl⟩ := hTE w y₀ hw hy₀
  obtain ⟨β, hβ, ⟨y, hyE, hyw⟩, hmin⟩ := exists_minimal (x := dom E)
    (P := fun β => ∃ y, opair β y ∈ E ∧ y ∈ w)
    ⟨G.val (chk β₀), mem_dom.2 ⟨_, (hE _).2 ⟨β₀, hβ₀, rfl⟩⟩, _, (hE _).2 ⟨β₀, hβ₀, rfl⟩, hy₀⟩
  have hmin' : ∀ γ, γ ∈ β → ∀ y', opair γ y' ∈ E → y' ∉ w := fun γ hγ y' h1 h2 =>
    hmin γ hγ (mem_dom.2 ⟨y', h1⟩) ⟨y', h1, h2⟩
  refine ⟨y, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨hzC, hzw⟩
    obtain ⟨-, w', hw', hzw', γ, hγE, hγ⟩ := (hC z).1 hzC
    obtain rfl := hdisj w' w hw' hw ⟨z, hzw', hzw⟩
    obtain ⟨β₁, hβ₁, h1⟩ := (hE _).1 hyE
    obtain ⟨γ₁, hγ₁, h2⟩ := (hE _).1 hγE
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    rcases (hα.mem hβ₁).trichotomy (hα.mem hγ₁) with h | rfl | h
    · exact (hγ _ (G.val_chk_mem.2 h) _ hyE hyw).elim
    · rfl
    · exact (hmin' _ (G.val_chk_mem.2 h) _ hγE hzw).elim
  · rintro rfl
    exact ⟨(hC _).2 ⟨mem_sUnion.2 ⟨w, hw, hyw⟩, w, hw, hyw, β, hyE, hmin'⟩, hyw⟩

/-- A generic extension of a model of ZFC is a model of ZFC. -/
instance : IsZFC G.Ext where
  choice := G.choice_axiom

end ZFC

end Generic

end SetModel
