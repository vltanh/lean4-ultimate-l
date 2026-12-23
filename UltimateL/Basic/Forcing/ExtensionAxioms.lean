module

public import UltimateL.Basic.Forcing.Extension

/-!
# The axioms of `ZT` in a generic extension

A generic extension of a model of `IsZT` is a model of `IsZT`. The main tool is
`Generic.exists_name`: the values of the names in a set `T` of the ground model that satisfy a
definable property in the extension form a set of the extension, with a name that is a subset of
`T × P`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel.Generic

universe u

variable {V : Type u} [L.Structure V] [IsZT V] {ℙ : ForcingNotion V} (G : Generic ℙ)

/-- Comprehension in the generic extension, for the values of a set of names. -/
theorem exists_name (T : V) {φ : G.Ext → Prop} (hφ : DP fun c : Fin 1 → G.Ext => φ (c 0)) :
    ∃ u : V, u ⊆ prod T ℙ.P ∧
      ∀ y, y ∈ G.val (nm u) ↔ ∃ c, c ∈ T ∧ y = G.val c ∧ φ (G.val c) := by
  obtain ⟨n, ψ, a, hψ⟩ := hφ.exists_formula
  choose a' ha' using fun i => G.val_surjective (a i)
  let w : V → Fin (n + 1) → V := fun c => Fin.append a' fun _ : Fin 1 => c
  have hw : ∀ c, φ (G.val c) ↔ ∃ p, p ∈ G ∧ Forces ℙ.P ℙ.R ψ p (w c) := fun c => by
    refine (hψ fun _ => G.val c).trans ?_
    rw [← G.realize_iff ψ (w c)]
    refine iff_of_eq (congrArg _ ?_)
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [w, ha']
  have hdef : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g →
      DP fun c => Forces ℙ.P ℙ.R ψ (f c) (w (g c)) := by
    intro m f g hf hg
    refine (DP.forces ψ (.const _) (.const _) hf
      (v := Fin.append (fun i _ => a' i) fun _ : Fin 1 => g) ?_).congr fun c =>
        iff_of_eq (congrArg _ ?_)
    · refine Fin.addCases (fun i => ?_) fun i => ?_
      · simpa using DT.const (a' i)
      · simpa using hg
    · ext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [w]
  have hmem : ∀ z, z ∈ sep (prod T ℙ.P) (fun z => ∃ c, ∃ p, z = opair c p ∧
      Forces ℙ.P ℙ.R ψ p (w c)) ↔ z ∈ prod T ℙ.P ∧ ∃ c, ∃ p, z = opair c p ∧
      Forces ℙ.P ℙ.R ψ p (w c) := fun z => mem_sep
  refine ⟨_, fun z hz => ((hmem z).1 hz).1, fun y => ?_⟩
  rw [G.mem_val]
  constructor
  · rintro ⟨c, s, h, hs, rfl⟩
    obtain ⟨h1, c', p, h2, h3⟩ := (hmem _).1 (NE_nm.1 h).2
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    exact ⟨c, (opair_mem_prod.1 h1).1, rfl, (hw c).2 ⟨s, hs, h3⟩⟩
  · rintro ⟨c, hc, rfl, h⟩
    obtain ⟨p, hp, h⟩ := (hw c).1 h
    exact ⟨c, p, NE_nm.2 ⟨h.mem, (hmem _).2 ⟨opair_mem_prod.2 ⟨hc, h.mem⟩, c, p, rfl, h⟩⟩, hp, rfl⟩

@[simp] theorem mem_val_chk {x : V} {y : G.Ext} :
    y ∈ G.val (chk x) ↔ ∃ z, z ∈ x ∧ y = G.val (chk z) := by
  rw [G.mem_val]
  constructor
  · rintro ⟨c, s, h, -, rfl⟩
    obtain ⟨-, z, hz, rfl⟩ := NE_chk.1 h
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨p, hp⟩ := G.exists_mem
    exact ⟨_, p, NE_chk.2 ⟨G.mem_P hp, z, hz, rfl⟩, hp, rfl⟩

theorem ext_axiom (x y : G.Ext) (h : ∀ z, z ∈ x ↔ z ∈ y) : x = y := by
  have hℙ := ℙ.isPoset
  obtain ⟨a, rfl⟩ := G.val_surjective x
  obtain ⟨b, rfl⟩ := G.val_surjective y
  -- a condition that keeps an element of one name out of the other
  have key : ∀ a b : V, (∀ z, z ∈ G.val a ↔ z ∈ G.val b) → ∀ q, q ∈ G →
      ¬ ∃ c, FMem ℙ.P ℙ.R q c a ∧ ∀ r, Le ℙ.P ℙ.R r q → ¬ FMem ℙ.P ℙ.R r c b := by
    rintro a b h q hq ⟨c, h1, h2⟩
    obtain ⟨p, hp, h3⟩ := G.val_mem_val.1 ((h (G.val c)).1 (G.val_mem_val.2 ⟨q, hq, h1⟩))
    obtain ⟨r, -, hrq, hrp⟩ := G.dir hq hp
    exact h2 r hrq (h3.mono hℙ hrp)
  obtain ⟨q, hq, h1 | h1 | h1⟩ := G.meets' (D := fun q => FEq ℙ.P ℙ.R q a b ∨
      (∃ c, FMem ℙ.P ℙ.R q c a ∧ ∀ r, Le ℙ.P ℙ.R r q → ¬ FMem ℙ.P ℙ.R r c b) ∨
      ∃ c, FMem ℙ.P ℙ.R q c b ∧ ∀ r, Le ℙ.P ℙ.R r q → ¬ FMem ℙ.P ℙ.R r c a) (by prove_def)
      fun p hp => by
    by_contra hcon
    push Not at hcon
    have aux : ∀ c s q, Le ℙ.P ℙ.R q p → Le ℙ.P ℙ.R q s → (NE ℙ.P a c s → FMem ℙ.P ℙ.R q c b) ∧
        (NE ℙ.P b c s → FMem ℙ.P ℙ.R q c a) := fun c s q hqp hqs =>
      ⟨fun hc => .of_dense hℙ hqs.1 fun r hr =>
        (hcon r (hℙ.trans hr hqp)).2.1 c (hc.fMem hℙ (hℙ.trans hr hqs)),
      fun hc => .of_dense hℙ hqs.1 fun r hr =>
        (hcon r (hℙ.trans hr hqp)).2.2 c (hc.fMem hℙ (hℙ.trans hr hqs))⟩
    exact (hcon p (hℙ.refl hp)).1 (.of_mem hℙ hp (fun c s q hc h1 h2 => (aux c s q h1 h2).1 hc)
      fun c s q hc h1 h2 => (aux c s q h1 h2).2 hc)
  · exact G.val_eq.2 ⟨q, hq, h1⟩
  · exact (key a b h q hq h1).elim
  · exact (key b a (fun z => (h z).symm) q hq h1).elim

theorem foundation_axiom (x : G.Ext) (h : ∃ y, y ∈ x) : ∃ y, y ∈ x ∧ ∀ z, z ∈ y → z ∉ x := by
  have hℙ := ℙ.isPoset
  obtain ⟨a, rfl⟩ := G.val_surjective x
  obtain ⟨y, hy⟩ := h
  obtain ⟨b, rfl⟩ := G.val_surjective y
  obtain ⟨p, hp, hba⟩ := G.val_mem_val.1 hy
  obtain ⟨q, hq, hqp, h1 | ⟨c, h1, h2⟩⟩ := G.meets_below (D := fun p =>
      (∀ q, ∀ c, Le ℙ.P ℙ.R q p → FMem ℙ.P ℙ.R q c a →
        ∃ r, ∃ d, Le ℙ.P ℙ.R r q ∧ FMem ℙ.P ℙ.R r d c ∧ FMem ℙ.P ℙ.R r d a) ∨
      ∃ c, FMem ℙ.P ℙ.R p c a ∧ ∀ r, ∀ d, Le ℙ.P ℙ.R r p →
        ¬ (FMem ℙ.P ℙ.R r d c ∧ FMem ℙ.P ℙ.R r d a)) (by prove_def) hp fun p hp => by
    by_cases h : ∀ q c, Le ℙ.P ℙ.R q p → FMem ℙ.P ℙ.R q c a →
        ∃ r, ∃ d, Le ℙ.P ℙ.R r q ∧ FMem ℙ.P ℙ.R r d c ∧ FMem ℙ.P ℙ.R r d a
    · exact ⟨p, hℙ.refl hp.1, .inl h⟩
    · push Not at h
      obtain ⟨q, c, hq, h1, h2⟩ := h
      exact ⟨q, hq, .inr ⟨c, h1, fun r d hr h => h2 r d hr h.1 h.2⟩⟩
  · -- by induction on names, no condition below `q` puts a name in `a`
    refine (name_induction (P := ℙ.P) (Q := fun c => ∀ r, Le ℙ.P ℙ.R r q → ¬ FMem ℙ.P ℙ.R r c a)
      (by prove_def) (fun c ih r hr hc => ?_) b q (hℙ.refl hqp.1) (hba.mono hℙ hqp)).elim
    obtain ⟨r', d, hr', h2, h3⟩ := h1 r c hr hc
    obtain ⟨s, e, t, hs, he, -, hde⟩ := h2.2 r' (hℙ.refl hr'.1)
    exact ih e t he s (hℙ.trans hs (hℙ.trans hr' hr)) ((h3.mono hℙ hs).congr_left hℙ hde)
  · refine ⟨G.val c, G.val_mem_val.2 ⟨q, hq, h1⟩, fun z hz hz' => ?_⟩
    obtain ⟨d, rfl⟩ := G.val_surjective z
    obtain ⟨r, hr, h3⟩ := G.val_mem_val.1 hz
    obtain ⟨s, hs, h4⟩ := G.val_mem_val.1 hz'
    obtain ⟨t, ht, htr, hts⟩ := G.dir hr hs
    obtain ⟨w, -, hwt, hwq⟩ := G.dir ht hq
    exact h2 w d hwq ⟨h3.mono hℙ (hℙ.trans hwt htr), h4.mono hℙ (hℙ.trans hwt hts)⟩

/-- A generic extension of a model of `IsZT` is a model of `IsZT`. -/
instance : IsZT G.Ext where
  ext := G.ext_axiom
  pair x y := by
    obtain ⟨a, rfl⟩ := G.val_surjective x
    obtain ⟨b, rfl⟩ := G.val_surjective y
    obtain ⟨u, -, hu⟩ := G.exists_name (upair a b) (φ := fun _ => True) (DP.const True)
    refine ⟨_, fun z => (hu z).trans ⟨?_, ?_⟩⟩
    · rintro ⟨c, hc, rfl, -⟩
      rcases mem_upair.1 hc with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨a, by simp, rfl, trivial⟩
      · exact ⟨b, by simp, rfl, trivial⟩
  union x := by
    obtain ⟨a, rfl⟩ := G.val_surjective x
    obtain ⟨T, haT, hT⟩ := exists_nclosed ℙ.P a
    obtain ⟨u, -, hu⟩ := G.exists_name T (φ := fun z => ∃ y, y ∈ G.val a ∧ z ∈ y) (by prove_def)
    refine ⟨_, fun z => (hu z).trans ⟨?_, ?_⟩⟩
    · rintro ⟨c, -, rfl, h⟩; exact h
    · rintro ⟨y, hy, hz⟩
      obtain ⟨d, s, hd, -, rfl⟩ := G.mem_val.1 hy
      obtain ⟨c, t, hc, -, rfl⟩ := G.mem_val.1 hz
      exact ⟨c, hT d (hT a haT d s hd) c t hc, rfl, _, hy, hz⟩
  power x := by
    obtain ⟨a, rfl⟩ := G.val_surjective x
    obtain ⟨T, haT, hT⟩ := exists_nclosed ℙ.P a
    obtain ⟨u, -, hu⟩ := G.exists_name (prod (upair (succ ∅) (succ ∅)) (power (prod T ℙ.P)))
      (φ := fun z => ∀ w, w ∈ z → w ∈ G.val a) (by prove_def)
    refine ⟨_, fun y => (hu y).trans ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨c, -, rfl, h⟩; exact h
    · obtain ⟨v, hv, hv'⟩ := G.exists_name T (φ := fun z => z ∈ y) (by prove_def)
      have : y = G.val (nm v) := G.ext_axiom _ _ fun z => by
        rw [hv']
        constructor
        · intro hz
          obtain ⟨c, s, hc, -, rfl⟩ := G.mem_val.1 (hy z hz)
          exact ⟨c, hT a haT c s hc, rfl, hz⟩
        · rintro ⟨c, -, rfl, h⟩; exact h
      subst this
      exact ⟨nm v, opair_mem_prod.2 ⟨by simp, mem_power.2 hv⟩, rfl, hy⟩
  infinity := by
    refine ⟨G.val (chk omega), ⟨G.val (chk ∅), G.mem_val_chk.2 ⟨_, empty_mem_omega, rfl⟩,
      fun z hz => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨w, hw, -⟩ := G.mem_val_chk.1 hz
      exact notMem_empty w hw
    · obtain ⟨n, hn, rfl⟩ := G.mem_val_chk.1 hx
      refine ⟨G.val (chk (succ n)), G.mem_val_chk.2 ⟨_, succ_mem_omega hn, rfl⟩, fun z => ?_⟩
      simp only [mem_val_chk, mem_succ]
      constructor
      · rintro ⟨w, hw | rfl, rfl⟩
        · exact .inl ⟨w, hw, rfl⟩
        · exact .inr rfl
      · rintro (⟨w, hw, rfl⟩ | rfl)
        · exact ⟨w, .inl hw, rfl⟩
        · exact ⟨n, .inr rfl, rfl⟩
  foundation := G.foundation_axiom
  sep P hP x := by
    obtain ⟨a, rfl⟩ := G.val_surjective x
    obtain ⟨T, haT, hT⟩ := exists_nclosed ℙ.P a
    have hP' : ∀ {n : ℕ} {f : (Fin n → G.Ext) → G.Ext}, DT f → DP fun c => P (f c) :=
      fun hf => DP.comp₁ hP hf
    obtain ⟨u, -, hu⟩ := G.exists_name T (φ := fun z => z ∈ G.val a ∧ P z) (by prove_def)
    refine ⟨_, fun y => (hu y).trans ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨c, -, rfl, h⟩; exact h
    · obtain ⟨c, s, hc, -, rfl⟩ := G.mem_val.1 hy.1
      exact ⟨c, hT a haT c s hc, rfl, hy⟩
  trans x := by
    obtain ⟨a, rfl⟩ := G.val_surjective x
    obtain ⟨T, haT, hT⟩ := exists_nclosed ℙ.P a
    obtain ⟨u, -, hu⟩ := G.exists_name T (φ := fun _ => True) (DP.const True)
    refine ⟨_, (hu _).2 ⟨a, haT, rfl, trivial⟩, fun y hy z hz => (hu z).2 ?_⟩
    obtain ⟨b, hb, rfl, -⟩ := (hu y).1 hy
    obtain ⟨c, s, hc, -, rfl⟩ := G.mem_val.1 hz
    exact ⟨c, hT b hb c s hc, rfl, trivial⟩

end SetModel.Generic
