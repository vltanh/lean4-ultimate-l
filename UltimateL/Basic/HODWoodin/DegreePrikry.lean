module

public import UltimateL.Basic.HODWoodin.DegreeModels
public import UltimateL.Basic.Forcing.Prikry

/-!
# The Prikry forcing for the degrees

`V` is a model of ZF and AD. `prikP h Y` is the Prikry forcing for the set `𝔻 Y` of the `Y`-degrees and the cone ultrafilter `μD Y`. A condition is a pair `(p, Φ)` of a finite sequence of
degrees and a function `Φ` that gives for each finite sequence `s` a set `Φ(s)` of degrees that contains a cone. The generic filter gives a sequence `gs = prkSeq G.gen` of degrees of length `ω`.

* `cnF Y Q`: the function `s ↦ {d : Q s d}`. It is the second component of a condition if for each `s` the property `Q s` is true for a cone (`isFunc_cnF`).
* `DegPrikry.exists_segment`: the initial segments of the generic sequence are finite sequences of degrees in the ground model, and each is prolonged by the next value.
* `DegPrikry.of_empty`: if `(∅, cnF Y Q)` is in the filter, then `Q (gs ↾ i) (gs i)` for all `i ∈ ω`. `DegPrikry.eventually`: if for each `s` the property `Q s` is true for a cone, then
  `Q (gs ↾ i) (gs i)` for all large `i`.
* `DegPrikry.mem_of_empty`: if `(∅, Φ)` is in the filter and `p` is an initial segment of the generic sequence, then `(p, Φ')` is in the filter for each function `Φ'` that is above `Φ` at the
  finite sequences that extend `p`, and equal to `𝔻 Y` at the others.
* `DegPrikry.exists_ThD`: every countable ordinal of the ground model is below `Θ_d`, and every real of the ground model is in `H_d`, for all large entries `d` of the generic sequence.
* `prikP_decide`, `prikP_decide_family`: a fixed finite sequence decides a formula for given names, and for a countable family of names. The function that is used is ordinal definable from `Y`
  and the names (`isOD_prkD`).

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 6, Lemmas 6.17 and 6.18.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {Y p q s d k i Φ Φ' Ψ z β κ : V}

/-! ### The forcing -/

/-- The Prikry forcing for the `Y`-degrees and the cone ultrafilter. -/
noncomputable def prikP (h : AD V) (Y : V) : ForcingNotion V := prikry (h.isUltOn_μD Y)

/-- The function that gives for each finite sequence `s` of degrees the set of the degrees `d` with `Q s d`. -/
noncomputable def cnF (Y : V) (Q : V → V → Prop) : V := lam (FinSeq (𝔻 Y)) fun s => sep (𝔻 Y) (Q s)

@[defn] protected theorem DT.cnF {f : (Fin n → V) → V} {Q : (Fin n → V) → V → V → Prop} (hf : DT f)
    (hQ : DP fun c : Fin (n + 2) → V => Q (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) : DT fun c => cnF (f c) (Q c) := by
  have hQ' := @DP.closed₂ _ _ _ Q hQ
  unfold SetModel.cnF; prove_def

@[defnu] protected theorem UT.cnF {f : ∀ A : ZModel.{u}, (Fin n → A) → A} {Q : ∀ A : ZModel.{u}, (Fin n → A) → A → A → Prop} (hf : UT f)
    (hQ : UP fun A (c : Fin (n + 2) → A) => Q A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) : UT fun A c => cnF (f A c) (Q A c) :=
  UT.lam (UT.FinSeq (UT.𝔻 hf)) (UT.sep (UT.𝔻 hf).comp_init hQ)

section CnF

variable {Q : V → V → Prop} (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1))

include hQ

theorem app_cnF (hs : s ∈ FinSeq (𝔻 Y)) : app (cnF Y Q) s = sep (𝔻 Y) (Q s) := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  exact app_lam hs

theorem mem_app_cnF (hs : s ∈ FinSeq (𝔻 Y)) : d ∈ app (cnF Y Q) s ↔ d ∈ 𝔻 Y ∧ Q s d := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  rw [app_cnF hQ hs, mem_sep]

/-- A property that is true for a cone at each finite sequence gives a function with values in the cone ultrafilter. -/
theorem isFunc_cnF (h : ∀ s, s ∈ FinSeq (𝔻 Y) → Cn (DY Y) fun x => Q s (dgr Y x)) : IsFunc (cnF Y Q) (FinSeq (𝔻 Y)) (μD Y) := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  exact (isFn_lam _).isFunc fun s hs => by rw [app_lam hs]; exact (sep_mem_μD).2 (h s hs)

end CnF

/-! ### Decisions -/

/-- A fixed finite sequence of degrees decides `φ(v)`. -/
theorem prikP_decide (h : AD V) (φ : L.BoundedFormula Empty n) (v : Fin n → V) (hp : p ∈ FinSeq (𝔻 Y)) (hΦ : IsFunc Φ (FinSeq (𝔻 Y)) (μD Y))
    (h1 : ∀ s, s ∈ FinSeq (𝔻 Y) → p ⊆ s → app Φ s ⊆ app (prkD (𝔻 Y) (μD Y) φ v) s) :
    Forces (prikP h Y).P (prikP h Y).R φ (opair p Φ) v ∨ Forces (prikP h Y).P (prikP h Y).R ∼φ (opair p Φ) v := prk_decide (h.isUltOn_μD Y) φ v hp hΦ h1

/-- A fixed finite sequence of degrees decides `φ(v(i))` for all elements `i` of a countable set `I`. -/
theorem prikP_decide_family (h : AD V) (Y : V) {I : V} (hI : I ≼ᶜ omega) (φ : L.BoundedFormula Empty n) {v : Fin n → V → V} (hv : ∀ j, DT fun c : Fin 1 → V => v j (c 0)) :
    IsFunc (prkF (𝔻 Y) I fun i => prkD (𝔻 Y) (μD Y) φ fun j => v j i) (FinSeq (𝔻 Y)) (μD Y) ∧ ∀ p Φ, p ∈ FinSeq (𝔻 Y) → IsFunc Φ (FinSeq (𝔻 Y)) (μD Y) →
      (∀ s, s ∈ FinSeq (𝔻 Y) → p ⊆ s → app Φ s ⊆ app (prkF (𝔻 Y) I fun i => prkD (𝔻 Y) (μD Y) φ fun j => v j i) s) → ∀ i, i ∈ I →
        Forces (prikP h Y).P (prikP h Y).R φ (opair p Φ) (fun j => v j i) ∨ Forces (prikP h Y).P (prikP h Y).R ∼φ (opair p Φ) fun j => v j i :=
  prk_decide_family (h.isUltOn_μD Y) (h.ctblCompl (h.isUltOn_μD Y)) hI φ hv

/-- The function that decides `φ(v)` is ordinal definable from `Y` and the names. -/
theorem isOD_prkD {P : V} (hY : IsOD P Y) (φ : L.BoundedFormula Empty n) {v : Fin n → V} (hv : ∀ j, IsOD P (v j)) : IsOD P (prkD (𝔻 Y) (μD Y) φ v) := by
  have h : UT fun A (c : Fin (n + 1) → A) => prkD (𝔻 (c 0)) (μD (c 0)) φ fun j => c j.succ :=
    UT.prkD (by prove_up) (by prove_up) φ (v := fun j _ c => c j.succ) fun j => .var _
  exact IsOD.of_UT h (c := Fin.cons Y v) (Fin.cases hY hv)

/-! ### The generic sequence -/

namespace DegPrikry

variable {h : AD V} {G : Generic (prikP h Y)}

/-- **The generic sequence of degrees** is a function from `ω` to the set of the degrees. -/
theorem isFunc_seq (G : Generic (prikP h Y)) : IsFunc (prkSeq G.gen) omega (G.chkEmb (𝔻 Y)) := Prikry.isFunc_seq (hμ := h.isUltOn_μD Y) G

/-- Each initial segment of the generic sequence is a finite sequence `q` of degrees in the ground model, and the next value is a degree `d` of the ground model. -/
theorem exists_segment (G : Generic (prikP h Y)) (hi : i ∈ (omega : V)) : ∃ q d, q ∈ FinSeq (𝔻 Y) ∧ dom q = i ∧ d ∈ 𝔻 Y ∧ rst (prkSeq G.gen) (G.chkEmb i) = G.chkEmb q ∧
    app (prkSeq G.gen) (G.chkEmb i) = G.chkEmb d ∧ rst (prkSeq G.gen) (G.chkEmb (succ i)) = G.chkEmb (snoc q d) := by
  obtain ⟨r, Ψ, hr, hir⟩ := Prikry.exists_dom (hμ := h.isUltOn_μD Y) G hi
  obtain ⟨hrF, -⟩ := Prikry.mem_FinSeq_of_mem (hμ := h.isUltOn_μD Y) hr
  obtain ⟨hrd, hr'⟩ := mem_FinSeq_dom hrF
  have h1 : i ⊆ dom r := (isOrd_of_mem_omega hrd).1 i hir
  have h2 : succ i ⊆ dom r := fun z hz => (mem_succ.1 hz).elim (h1 z) (· ▸ hir)
  obtain ⟨h3, h4⟩ := rst_mem_FinSeq_of_subset hrF hi h1
  refine ⟨rst r i, app r i, h3, h4, hr'.app_mem hir, Prikry.rst_seq (hμ := h.isUltOn_μD Y) hr h1, Prikry.app_seq (hμ := h.isUltOn_μD Y) hr hir, ?_⟩
  rw [snoc_rst_of_mem hrF hir]
  exact Prikry.rst_seq (hμ := h.isUltOn_μD Y) hr h2

section Property

variable {Q : V → V → Prop}

/-- The values of the generic sequence after a condition `(p, Ψ)` in the filter have the property `Q`, if `Ψ` is below `cnF Y Q`. -/
theorem of_mem (hG : opair p Ψ ∈ G) (h1 : ∀ s d, s ∈ FinSeq (𝔻 Y) → d ∈ app Ψ s → Q s d) (hi : i ∈ (omega : V)) (hip : i ∉ dom p)
    (hq : rst (prkSeq G.gen) (G.chkEmb i) = G.chkEmb q) (hd : app (prkSeq G.gen) (G.chkEmb i) = G.chkEmb d) : Q q d := by
  obtain ⟨q', d', h2, -, -, h3, -, -⟩ := exists_segment G hi
  obtain rfl := G.chkEmb.inj (h3.symm.trans hq)
  have h4 : app (prkSeq G.gen) (G.chkEmb i) ∈ app (G.chkEmb Ψ) (rst (prkSeq G.gen) (G.chkEmb i)) := Prikry.app_seq_mem (hμ := h.isUltOn_μD Y) hG hi hip
  rw [hq, hd, ← G.chkEmb.map_app, G.chkEmb.mem_iff] at h4
  exact h1 _ _ h2 h4

/-- If the condition `(∅, cnF Y Q)` is in the filter, then `Q (gs ↾ i) (gs i)` for all `i ∈ ω`. -/
theorem of_empty (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1)) (hG : opair ∅ (cnF Y Q) ∈ G) (hi : i ∈ (omega : V))
    (hq : rst (prkSeq G.gen) (G.chkEmb i) = G.chkEmb q) (hd : app (prkSeq G.gen) (G.chkEmb i) = G.chkEmb d) : Q q d :=
  of_mem hG (fun s d hs hd => ((mem_app_cnF hQ hs).1 hd).2) hi (by rw [dom_empty]; exact notMem_empty i) hq hd

/-- **Properties that are true for a cone are true for the large entries of the generic sequence.** -/
theorem eventually (G : Generic (prikP h Y)) (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1)) (hQ' : ∀ s, s ∈ FinSeq (𝔻 Y) → Cn (DY Y) fun x => Q s (dgr Y x)) :
    ∃ k, k ∈ (omega : V) ∧ ∀ i q d, i ∈ (omega : V) → k ⊆ i → rst (prkSeq G.gen) (G.chkEmb i) = G.chkEmb q → app (prkSeq G.gen) (G.chkEmb i) = G.chkEmb d → Q q d := by
  have hμ := h.isUltOn_μD Y
  have hF := isFunc_cnF hQ hQ'
  obtain ⟨y, hy, h1⟩ := G.meets' (D := fun y => ∀ s, s ∈ FinSeq (𝔻 Y) → app (psnd y) s ⊆ app (cnF Y Q) s) (by
    have hQ'' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
    prove_def) fun x hx => by
    obtain ⟨p, Φ, hp, hΦ, rfl⟩ := mem_prod.1 hx
    refine ⟨_, (le_prkI hμ hp (mem_funcs.1 hΦ) hF).1, fun s hs z hz => ?_⟩
    rw [psnd_opair, app_prkI hs] at hz
    exact (mem_inter.1 hz).2
  obtain ⟨p, Ψ, hp, -, rfl⟩ := mem_prod.1 (G.mem_P hy)
  rw [psnd_opair] at h1
  refine ⟨dom p, (mem_FinSeq_dom hp).1, fun i q d hi hpi hq hd => of_mem hy (fun s d hs hd => ((mem_app_cnF hQ hs).1 (h1 s hs d hd)).2) hi (fun h2 => ?_) hq hd⟩
  exact mem_irrefl i (hpi i h2)

end Property

/-- **Conditions in the filter.** Let `(∅, Φ)` be in the filter, and let `p` be an initial segment of the generic sequence. If `Φ'` is above `Φ` at the finite sequences that extend `p`, and
equal to the set of all degrees at the others, then `(p, Φ')` is in the filter. -/
theorem mem_of_empty (hG : opair ∅ Φ ∈ G) (hi : i ∈ (omega : V)) (hp : rst (prkSeq G.gen) (G.chkEmb i) = G.chkEmb p) (hΦ' : IsFunc Φ' (FinSeq (𝔻 Y)) (μD Y))
    (h1 : ∀ s, s ∈ FinSeq (𝔻 Y) → p ⊆ s → app Φ s ⊆ app Φ' s) (h2 : ∀ s, s ∈ FinSeq (𝔻 Y) → ¬ p ⊆ s → app Φ' s = 𝔻 Y) : opair p Φ' ∈ G :=
  Prikry.mem_of_segment (hμ := h.isUltOn_μD Y) hG hi (by rw [dom_empty]; exact fun z hz => (notMem_empty z hz).elim) hp hΦ' fun s hs => by
    by_cases h3 : p ⊆ s
    · exact .inl (h1 s hs h3)
    · exact .inr (h2 s hs h3)

/-- **The entries of the generic sequence exhaust the countable ordinals and the reals.** For a countable ordinal `β` and a real `z` of the ground model, all large entries `d` of the generic
sequence have `β ∈ Θ_d` and `z ∈ H_d`. -/
theorem exists_ThD (G : Generic (prikP h Y)) (hβ : IsOrd β) (hβω : β ≼ᶜ omega) (hz : z ∈ Rl V) :
    ∃ k, k ∈ (omega : V) ∧ ∀ i d, i ∈ (omega : V) → k ⊆ i → app (prkSeq G.gen) (G.chkEmb i) = G.chkEmb d → β ∈ ThD Y d ∧ z ∈ Rd Y d := by
  obtain ⟨k, hk, h1⟩ := eventually (Q := fun _ d => β ∈ ThD Y d ∧ z ∈ Rd Y d) G (by prove_def) fun s _ =>
    ((cn_mem_ThD hβ hβω Y).and (isDegree_DY Y) (cn_cone hz)).mono fun x hx h2 => ⟨h2.1, (mem_Rd_dgr hx).2 ⟨hz, h2.2⟩⟩
  refine ⟨k, hk, fun i d hi hki hd => ?_⟩
  obtain ⟨q, -, -, -, -, h3, -, -⟩ := exists_segment G hi
  exact h1 i q d hi hki h3 hd

end DegPrikry

end SetModel
