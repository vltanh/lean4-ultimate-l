module

public import UltimateL.Basic.Suslin.GoodClasses
public import UltimateL.Basic.Suslin.InfinitaryCodes

/-!
# The complexity of the evaluation of infinitary codes

Let `Γ` be a pointclass that is closed under complements, and let `π` be a map of a set `X` of reals onto an ordinal `l` such that its prewellorder is in `Γ` (`IsNmIn Γ X π l`). The elements of `X`
code the elements of `l`, and by the coding lemma the subsets of `l` and the functions from `l` to subsets of `l` have codes too. So for a code `S` on `l` the relations between nodes and reals that
define the evaluation of `S` are in `Γ`.

* `AD.inP_mem_app`: for `S : l → 𝒫(l)` the relation `π c ∈ S (π b)` between reals `b, c ∈ X` is in `Γ`.
* `IsNmIn.inP_eqN`: the relation `π b = k` between reals `b ∈ X` and natural numbers is in `Γ`.
* `IsCode.tru_iff_exists`: a node is true at `x` if and only if it belongs to some set of nodes that satisfies the clauses of the evaluation at `x`.
* `AD.inP_tru`: **the relation "the node `π b` of `S` is true at `x`" is in `Γ`**. So the set `cdA S i` of the reals at which a node is true is in `Γ` (`AD.cdA_mem`). For this it is enough that
  `S` is a code on an ordinal below the supremum of the lengths of the prewellorders in `Γ` (`AD.cdA_mem_of_supNm`).

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapters 8 and 11.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Γ X π l S x i k : V} {b c y : V → V}

/-! ### Relations between nodes -/

theorem IsNmIn.exists_code (hπ : IsNmIn Γ X π l) (hi : i ∈ l) : ∃ a, a ∈ X ∧ app π a = i := hπ.nm.2.2 i hi

/-- **A function from `l` to the subsets of `l`** is given by a relation in `Γ` between the codes. -/
theorem AD.inP_mem_app (h : AD V) (hΓ : IsPtCl Γ) (hπ : IsNmIn Γ X π l) (hS : ∀ i, i ∈ l → app S i ⊆ l) (hb : InR Γ b) (hc : InR Γ c) :
    InP Γ fun v => b v ∈ X ∧ c v ∈ X ∧ app π (c v) ∈ app S (app π (b v)) := by
  have hX := hπ.sub hΓ
  -- pairs of a code of `i` and a code of the subset `S i`
  obtain ⟨Z, hZ, h1, h2, h3⟩ := h.exists_subset_mem hΓ hπ (Z := sep (Rl V) fun q => evn q ∈ X ∧ cds l π (odd q) = app S (app π (evn q))) fun _ hq => ((mem_sep).1 hq).1
  have h4 : InP Γ fun v => ∃ q, q ∈ Rl V ∧ q ∈ Z ∧ (evn q ∈ X ∧ b v ∈ X ∧ app π (evn q) = app π (b v)) ∧ c v ∈ X ∧ app π (c v) ∈ cds l π (odd q) := by
    refine hΓ.ex' (P := fun v q => q ∈ Z ∧ (evn q ∈ X ∧ b v ∈ X ∧ app π (evn q) = app π (b v)) ∧ c v ∈ X ∧ app π (c v) ∈ cds l π (odd q)) ?_
    exact hΓ.and (by prove_inp) (hΓ.and (hπ.eq_rel hΓ (by prove_inp) (by prove_inp)) (hπ.mem_cds hΓ (by prove_inp) (by prove_inp)))
  refine h4.congr fun v hv => ?_
  constructor
  · rintro ⟨hbX, hcX, hbc⟩
    have hi := hπ.nm.2.1.app_mem hbX
    obtain ⟨e, he, h5⟩ := h.exists_cds hX hπ.nm.1 hπ.nm.2.1 hπ.nm.2.2 (hS _ hi)
    have h6 : jn (b v) e ∈ sep (Rl V) fun q => evn q ∈ X ∧ cds l π (odd q) = app S (app π (evn q)) :=
      (mem_sep).2 ⟨jn_mem (hX _ hbX) he, by rwa [evn_jn (hX _ hbX) he], by rw [evn_jn (hX _ hbX) he, odd_jn (hX _ hbX) he, h5]⟩
    obtain ⟨q, hq, h7⟩ := h3 _ h6 (by rwa [evn_jn (hX _ hbX) he])
    rw [evn_jn (hX _ hbX) he] at h7
    obtain ⟨h8, h9, h10⟩ := (mem_sep).1 (h1 q hq)
    exact ⟨q, h8, hq, ⟨h9, hbX, h7⟩, hcX, by rwa [h10, h7]⟩
  · rintro ⟨q, -, hq, ⟨-, hbX, h7⟩, hcX, h8⟩
    obtain ⟨-, -, h10⟩ := (mem_sep).1 (h1 q hq)
    exact ⟨hbX, hcX, by rwa [h10, h7] at h8⟩

/-- The relation `π b = k` between a code of a node and a natural number. -/
theorem IsNmIn.inP_eqN (hπ : IsNmIn Γ X π l) (hΓ : IsPtCl Γ) (hb : InR Γ b) (hk : InN Γ y) : InP Γ fun v => b v ∈ X ∧ app π (b v) = y v := by
  have h1 : InP Γ fun w => evn w ∈ X ∧ app π (evn w) = tg (odd w) := by
    refine hΓ.of_forall_num (P := fun a k => a ∈ X ∧ app π a = k) fun k _ => ?_
    by_cases h2 : k ∈ l
    · obtain ⟨a, ha, rfl⟩ := hπ.exists_code h2
      have ha' := hπ.sub hΓ a ha
      exact (hπ.eq_rel hΓ (x := fun v => v) (y := fun _ => a) (by prove_inp) (by prove_inp)).congr fun v _ => ⟨fun h3 => ⟨h3.1, ha, h3.2⟩, fun h3 => ⟨h3.1, h3.2.2⟩⟩
    · exact (hΓ.const False).congr fun v _ => iff_false_intro fun h3 => h2 (h3.2 ▸ hπ.nm.2.1.app_mem h3.1)
  exact hΓ.rel₂ (c₁ := fun b => b) (c₂ := tg) (R := fun a k => a ∈ X ∧ app π a = k) h1 hb hk

/-! ### The evaluation -/

/-- The set `D` satisfies the clauses of the evaluation of the code `S` at the real `x`: it contains an atom if and only if the atom is true, and it contains another node if and only if it contains no
successor of this node. -/
def IsEvS (S l x D : V) : Prop := ∀ i, i ∈ l → (i ∈ D ↔ (∃ n, n ∈ (omega : V) ∧ i = pr n (app x n)) ∨ (i ∉ (omega : V) ∧ ∀ j, j ∈ app S i → j ∉ D))

/-- The clauses of the evaluation have at most one solution. -/
theorem IsCode.mem_iff_tru {D : V} (hS : IsCode S l) (hx : x ∈ Rl V) (hD : IsEvS S l x D) (hi : i ∈ l) : i ∈ D ↔ Tru S x i := by
  have key : ∀ i, i ∈ l → (i ∈ D ↔ Tru S x i) := fun i => by
    refine mem_induction (P := fun i => i ∈ l → (i ∈ D ↔ Tru S x i)) (by prove_def) (fun i ih hi => ?_) i
    rw [hD i hi]
    by_cases h1 : i ∈ (omega : V)
    · rw [tru_omega h1]
      exact or_iff_left fun h2 => h2.1 h1
    · rw [hS.tru_iff hi h1]
      constructor
      · rintro (⟨n, hn, rfl⟩ | ⟨-, h2⟩)
        · exact (h1 (pr_mem hn ((mem_Rl.1 hx).app_mem hn))).elim
        · exact fun j hj h3 => h2 j hj ((ih j (hS.sub i hi j hj) (hS.mem_of_mem hi hj)).2 h3)
      · exact fun h2 => .inr ⟨h1, fun j hj h3 => h2 j hj ((ih j (hS.sub i hi j hj) (hS.mem_of_mem hi hj)).1 h3)⟩
  exact key i hi

/-- The set of the true nodes satisfies the clauses. -/
theorem IsCode.isEvS (hS : IsCode S l) (hx : x ∈ Rl V) : IsEvS S l x (sep l (Tru S x)) := fun i hi => by
  rw [mem_sep, and_iff_right hi]
  by_cases h1 : i ∈ (omega : V)
  · rw [tru_omega h1]
    exact (or_iff_left fun h2 => h2.1 h1).symm
  · rw [hS.tru_iff hi h1]
    constructor
    · exact fun h2 => .inr ⟨h1, fun j hj h3 => h2 j hj ((mem_sep).1 h3).2⟩
    · rintro (⟨n, hn, rfl⟩ | ⟨-, h2⟩)
      · exact (h1 (pr_mem hn ((mem_Rl.1 hx).app_mem hn))).elim
      · exact fun j hj h3 => h2 j hj ((mem_sep).2 ⟨hS.mem_of_mem hi hj, h3⟩)

/-- **A node is true if and only if it belongs to a set of nodes that satisfies the clauses of the evaluation.** -/
theorem IsCode.tru_iff_exists (hS : IsCode S l) (hx : x ∈ Rl V) (hi : i ∈ l) : Tru S x i ↔ ∃ D, D ⊆ l ∧ IsEvS S l x D ∧ i ∈ D :=
  ⟨fun h => ⟨_, fun _ hj => ((mem_sep).1 hj).1, hS.isEvS hx, (mem_sep).2 ⟨hi, h⟩⟩, fun ⟨_, _, h1, h2⟩ => (hS.mem_iff_tru hx h1 hi).1 h2⟩

/-- **The evaluation of a code on `l` is in every pointclass with a prewellorder of length `l`**, for a pointclass that is closed under complements: the relation "the node with the code `b` is true at
the real `y`". -/
theorem AD.inP_tru (h : AD V) (hΓ : IsSdPtCl Γ) (hπ : IsNmIn Γ X π l) (hS : IsCode S l) (hy : InR Γ y) (hb : InR Γ b) : InP Γ fun v => b v ∈ X ∧ Tru S (y v) (app π (b v)) := by
  have hΓ' := hΓ.toIsPtCl
  have hXR := hπ.sub hΓ'
  have hXΓ := hπ.dom
  -- the clauses for the node with the code `a` and the set with the code `e`, at the real `x`
  let C : V → V → V → Prop := fun x e a => (a ∈ X ∧ app π a ∈ cds l π e) ↔ (∃ n, n ∈ (omega : V) ∧ a ∈ X ∧ app π a = pr n (app x n)) ∨
    ((¬ ∃ n, n ∈ (omega : V) ∧ a ∈ X ∧ app π a = n) ∧ ∀ c, c ∈ Rl V → (a ∈ X ∧ c ∈ X ∧ app π c ∈ app S (app π a)) → ¬ (c ∈ X ∧ app π c ∈ cds l π e))
  have hC : ∀ {x e a : V → V}, InR Γ x → InR Γ e → InR Γ a → InP Γ fun v => C (x v) (e v) (a v) := fun {x e a} hx he ha => by
    have hx' : InR Γ fun w => x (evn w) := by prove_inp
    have he' : InR Γ fun w => e (evn w) := by prove_inp
    have ha' : InR Γ fun w => a (evn w) := by prove_inp
    refine hΓ.iff (hπ.mem_cds hΓ' ha he) (hΓ'.or ?_ (hΓ'.and (hΓ.not ?_) ?_))
    · exact hΓ'.exN (P := fun v n => a v ∈ X ∧ app π (a v) = pr n (app (x v) n)) (hπ.inP_eqN hΓ' ha' (by prove_inp))
    · exact hΓ'.exN (P := fun v n => a v ∈ X ∧ app π (a v) = n) (hπ.inP_eqN hΓ' ha' (by prove_inp))
    · exact hΓ.all' (P := fun v c => (a v ∈ X ∧ c ∈ X ∧ app π c ∈ app S (app π (a v))) → ¬ (c ∈ X ∧ app π c ∈ cds l π (e v)))
        (hΓ.imp (h.inP_mem_app hΓ' hπ (fun i hi j hj => hS.mem_of_mem hi hj) ha' (by prove_inp)) (hΓ.not (hπ.mem_cds hΓ' (by prove_inp) he')))
  have hCe : ∀ {x e}, IsEvS S l x (cds l π e) ↔ ∀ a, a ∈ Rl V → a ∈ X → C x e a := fun {x e} => by
    constructor
    · intro h1 a _ ha
      refine (and_iff_right ha).trans ((h1 _ (hπ.nm.2.1.app_mem ha)).trans (or_congr (exists_congr fun n => and_congr_right fun _ => (and_iff_right ha).symm) (and_congr ?_ ?_)))
      · exact ⟨fun h2 ⟨n, hn, _, h3⟩ => h2 (h3 ▸ hn), fun h2 h3 => h2 ⟨_, h3, ha, rfl⟩⟩
      · exact ⟨fun h2 c _ h3 h4 => h2 _ h3.2.2 h4.2, fun h2 j hj h3 => by
          obtain ⟨c, hc, rfl⟩ := hπ.exists_code (hS.mem_of_mem (hπ.nm.2.1.app_mem ha) hj)
          exact h2 c (hXR c hc) ⟨ha, hc, hj⟩ ⟨hc, h3⟩⟩
    · intro h1 i hi
      obtain ⟨a, ha, rfl⟩ := hπ.exists_code hi
      refine (and_iff_right ha).symm.trans ((h1 a (hXR a ha) ha).trans (or_congr (exists_congr fun n => and_congr_right fun _ => and_iff_right ha) (and_congr ?_ ?_)))
      · exact ⟨fun h2 h3 => h2 ⟨_, h3, ha, rfl⟩, fun h2 ⟨n, hn, _, h3⟩ => h2 (h3 ▸ hn)⟩
      · exact ⟨fun h2 j hj h3 => by
          obtain ⟨c, hc, rfl⟩ := hπ.exists_code (hS.mem_of_mem hi hj)
          exact h2 c (hXR c hc) ⟨ha, hc, hj⟩ ⟨hc, h3⟩, fun h2 c _ h3 h4 => h2 _ h3.2.2 h4.2⟩
  have h1 : InP Γ fun v => ∃ e, e ∈ Rl V ∧ (∀ a, a ∈ Rl V → a ∈ X → C (y v) e a) ∧ b v ∈ X ∧ app π (b v) ∈ cds l π e := by
    refine hΓ'.ex' (P := fun v e => (∀ a, a ∈ Rl V → a ∈ X → C (y v) e a) ∧ b v ∈ X ∧ app π (b v) ∈ cds l π e) (hΓ'.and ?_ (hπ.mem_cds hΓ' (by prove_inp) (by prove_inp)))
    refine hΓ.all' (P := fun w a => a ∈ X → C (y (evn w)) (odd w) a) (hΓ.imp (by prove_inp) (hC ?_ ?_ ?_)) <;> prove_inp
  refine h1.congr fun v hv => ?_
  constructor
  · rintro ⟨hbX, h2⟩
    obtain ⟨D, hD, h3, h4⟩ := (hS.tru_iff_exists (hy.mem hv) (hπ.nm.2.1.app_mem hbX)).1 h2
    obtain ⟨e, he, rfl⟩ := h.exists_cds hXR hπ.nm.1 hπ.nm.2.1 hπ.nm.2.2 hD
    exact ⟨e, he, hCe.1 h3, hbX, h4⟩
  · rintro ⟨e, he, h2, hbX, h3⟩
    exact ⟨hbX, (hS.tru_iff_exists (hy.mem hv) (hπ.nm.2.1.app_mem hbX)).2 ⟨_, cds_subset _ _ _, hCe.2 h2, h3⟩⟩

/-- **The set coded by a node of a code on `l`** is in every pointclass that is closed under complements and contains a prewellorder of length `l`. -/
theorem AD.cdA_mem (h : AD V) (hΓ : IsSdPtCl Γ) (hπ : IsNmIn Γ X π l) (hS : IsCode S l) (hi : i ∈ l) : cdA S i ∈ Γ := by
  obtain ⟨a, ha, rfl⟩ := hπ.exists_code hi
  have ha' := hπ.sub hΓ.toIsPtCl a ha
  exact InP.sep_mem hΓ.toIsPtCl ((h.inP_tru hΓ hπ hS (y := fun v => v) (b := fun _ => a) (by prove_inp) (by prove_inp)).congr fun v _ => (and_iff_right ha).symm)

/-- **The sets coded on ordinals below the supremum of the lengths of the prewellorders in `Γ` are in `Γ`.** -/
theorem AD.cdA_mem_of_supNm (h : AD V) (hΓ : IsSdPtCl Γ) (hS : IsCode S l) (hl : l ∈ supNm Γ) (hi : i ∈ l) : cdA S i ∈ Γ := by
  obtain ⟨g, hg⟩ := ((hasNm_iff hΓ (nonempty_iff.2 ⟨i, hi⟩)).2 hl).exists_isNmIn hΓ
  exact h.cdA_mem hΓ hg hS hi

end SetModel
