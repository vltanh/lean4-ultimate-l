module

public import UltimateL.Basic.Determinacy.CodedModels
public import UltimateL.Basic.OrdinalDefinability.InL
public import UltimateL.Basic.UniversallyBaire.FlipOfChoice
public import UltimateL.External.Woodin.Defs

/-!
# A real that no universally Baire set codes

Let `V` be a countable model of ZFC with arbitrarily large Woodin cardinals in which every set of reals of `L(ℝ, Γ^∞)` is universally Baire. Then there is a real `x` such that the coding formula is false
for `x` and every universally Baire set (`exists_uncoded`).

If each real is coded by a universally Baire set, then each real is defined, from three ordinals and a natural number, in a level of the hierarchy over a closed family of `L(ℝ, Γ^∞)`. The closed families
of this model are comparable, and the inclusion is a well-order of them. So `L(ℝ, Γ^∞)` has a definable choice function for the nonempty sets of reals (`exists_flip_of_lvDat`), hence a flip set, and this
set is not universally Baire.

Reference: Goldberg and Hathaway, *On `(Σ²₁)^{uB}` absoluteness between V and HOD* (arXiv:2505.01393), Section 9.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

section Pick

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The common part of the closed families over which an element of `C` is defined. -/
noncomputable def pkF (C : V) : V := sep (power (Rl V)) fun B => ∀ P, (∃ x, x ∈ C ∧ ∃ β α ξ m, LvDat P β α ξ m x) → B ∈ P

/-- The least level over `pkF C` in which an element of `C` is defined. -/
noncomputable def pkβ (C : V) : V := lst fun β => ∃ x, x ∈ C ∧ ∃ α ξ m, LvDat (pkF C) β α ξ m x

/-- The least first parameter for the level `pkβ C`. -/
noncomputable def pkα (C : V) : V := lst fun α => ∃ x, x ∈ C ∧ ∃ ξ m, LvDat (pkF C) (pkβ C) α ξ m x

/-- The least second parameter for `pkβ C` and `pkα C`. -/
noncomputable def pkξ (C : V) : V := lst fun ξ => ∃ x, x ∈ C ∧ ∃ m, LvDat (pkF C) (pkβ C) (pkα C) ξ m x

/-- The least natural number for `pkβ C`, `pkα C` and `pkξ C`. -/
noncomputable def pkm (C : V) : V := lst fun m => ∃ x, x ∈ C ∧ LvDat (pkF C) (pkβ C) (pkα C) (pkξ C) m x

/-- The element of `C` with the least data. -/
noncomputable def pck (C : V) : V := sUnion (sep C fun x => LvDat (pkF C) (pkβ C) (pkα C) (pkξ C) (pkm C) x)

section Defn

variable {n : ℕ} {f : (Fin n → V) → V}

@[defn] protected theorem DT.pkF (hf : DT f) : DT fun c => pkF (f c) := by unfold SetModel.pkF; prove_def

@[defn] protected theorem DT.pkβ (hf : DT f) : DT fun c => pkβ (f c) := by unfold SetModel.pkβ; prove_def

@[defn] protected theorem DT.pkα (hf : DT f) : DT fun c => pkα (f c) := by unfold SetModel.pkα; prove_def

@[defn] protected theorem DT.pkξ (hf : DT f) : DT fun c => pkξ (f c) := by unfold SetModel.pkξ; prove_def

@[defn] protected theorem DT.pkm (hf : DT f) : DT fun c => pkm (f c) := by unfold SetModel.pkm; prove_def

@[defn] protected theorem DT.pck (hf : DT f) : DT fun c => pck (f c) := by unfold SetModel.pck; prove_def

end Defn

/-- **A definable choice function for sets of reals**, if each real is defined in a level over a closed family and nonempty sets of closed families have least elements. -/
theorem pck_mem (h1 : ∀ S : V, (∀ P, P ∈ S → IsClFam P) → (∃ P, P ∈ S) → ∃ P, P ∈ S ∧ ∀ P', P' ∈ S → P ⊆ P')
    (h2 : ∀ x, x ∈ Rl V → ∃ P β α ξ m, LvDat P β α ξ m x) {C : V} (hC : C ⊆ Rl V) (h0 : ∃ x, x ∈ C) : pck C ∈ C := by
  -- the least family
  have h3 : ∀ {P : V}, IsClFam P → P ∈ power (power (Rl V)) := fun hP => mem_power.2 fun B hB => mem_power.2 (hP.sub B hB)
  obtain ⟨P, hP, hP'⟩ := h1 (sep (power (power (Rl V))) fun P => ∃ x, x ∈ C ∧ ∃ β α ξ m, LvDat P β α ξ m x)
    (fun P hP => let ⟨_, _, _, _, _, _, h⟩ := ((mem_sep).1 hP).2; h.1)
    (let ⟨x, hx⟩ := h0; let ⟨P, β, α, ξ, m, h⟩ := h2 x (hC x hx); ⟨P, (mem_sep).2 ⟨h3 h.1, x, hx, β, α, ξ, m, h⟩⟩)
  replace hP := ((mem_sep).1 hP).2
  have h4 : pkF C = P := by
    refine SetModel.ext fun B => ?_
    rw [pkF, mem_sep]
    refine ⟨fun h => h.2 P hP, fun hB => ?_⟩
    obtain ⟨x, hx, β, α, ξ, m, h⟩ := id hP
    refine ⟨mem_power.2 (h.1.sub B hB), fun P' hP'' => hP' P' ((mem_sep).2 ⟨?_, hP''⟩) B hB⟩
    obtain ⟨_, _, _, _, _, _, h'⟩ := hP''
    exact h3 h'.1
  rw [← h4] at hP
  obtain ⟨x, hx, β, α, ξ, m, h⟩ := hP
  obtain ⟨-, ⟨x, hx, α, ξ, m, h⟩, -⟩ := lst_spec (P := fun β => ∃ x, x ∈ C ∧ ∃ α ξ m, LvDat (pkF C) β α ξ m x) h.2.1 ⟨x, hx, α, ξ, m, h⟩
  obtain ⟨-, ⟨x, hx, ξ, m, h⟩, -⟩ := lst_spec (P := fun α => ∃ x, x ∈ C ∧ ∃ ξ m, LvDat (pkF C) (pkβ C) α ξ m x) (h.2.1.mem h.2.2.1) ⟨x, hx, ξ, m, h⟩
  obtain ⟨-, ⟨x, hx, m, h⟩, -⟩ := lst_spec (P := fun ξ => ∃ x, x ∈ C ∧ ∃ m, LvDat (pkF C) (pkβ C) (pkα C) ξ m x) (h.2.1.mem h.2.2.2.1) ⟨x, hx, m, h⟩
  obtain ⟨-, ⟨x, hx, h⟩, -⟩ := lst_spec (P := fun m => ∃ x, x ∈ C ∧ LvDat (pkF C) (pkβ C) (pkα C) (pkξ C) m x) (isOrd_of_mem_omega h.2.2.2.2.1) ⟨x, hx, h⟩
  have h5 : pck C = x := by
    refine SetModel.ext fun z => ?_
    rw [pck, mem_sUnion]
    exact ⟨fun ⟨x', hx', hz⟩ => LvDat.unique ((mem_sep).1 hx').2 h ▸ hz, fun hz => ⟨x, (mem_sep).2 ⟨hx, h⟩, hz⟩⟩
  rwa [h5]

/-- If each real is defined in a level over a closed family and nonempty sets of closed families have least elements, then there is a flip set. -/
theorem exists_flip_of_lvDat (h1 : ∀ S : V, (∀ P, P ∈ S → IsClFam P) → (∃ P, P ∈ S) → ∃ P, P ∈ S ∧ ∀ P', P' ∈ S → P ⊆ P')
    (h2 : ∀ x, x ∈ Rl V → ∃ P β α ξ m, LvDat P β α ξ m x) :
    ∃ S, S ⊆ Rl V ∧ ∀ n, n ∈ (omega : V) → ∀ z, IsFunc z omega omega → app z n = ∅ → (z ∈ S ↔ flp n z ∉ S) :=
  exists_flip_of_pick fun _ hC h0 => pck_mem h1 h2 hC h0

end Pick

/-- The change of a digit is absolute. -/
theorem EndEmb.map_flp {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {n s : W} : e (flp n s) = flp (e n) (e s) := by
  classical
  rw [flp, flp, ← e.map_dom]
  refine e.map_lam fun i _ => ?_
  have h : ∀ {x : W}, e (swp x) = swp (e x) := fun {x} => by
    unfold swp
    have h0 : e x = ∅ ↔ x = ∅ := by rw [← e.map_empty, e.eq_iff]
    have h1 : e x = succ ∅ ↔ x = succ ∅ := by rw [← e.map_empty, ← e.map_succ, e.eq_iff]
    by_cases h2 : x = ∅
    · rw [ite_eq_left h2, ite_eq_left (h0.2 h2), e.map_succ, e.map_empty]
    by_cases h3 : x = succ ∅
    · rw [ite_eq_right h2, ite_eq_right (mt h0.1 h2), ite_eq_left h3, ite_eq_left (h1.2 h3), e.map_empty]
    · rw [ite_eq_right h2, ite_eq_right (mt h0.1 h2), ite_eq_right h3, ite_eq_right (mt h1.1 h3)]
  by_cases hi : i = n
  · rw [ite_eq_left hi, ite_eq_left (e.eq_iff.2 hi), h, e.map_app]
  · rw [ite_eq_right hi, ite_eq_right (mt e.eq_iff.1 hi), e.map_app]

end SetModel

namespace UltimateL.Woodin

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The reals of `L(ℝ, Γ^∞)` are the reals. -/
theorem coe_Rl_uBs : InL.emb (opair (Rl V) (uBs V)) (Rl _) = Rl V :=
  (InL.emb (opair (Rl V) (uBs V))).eq_of (x := Rl _) fun u =>
    ⟨fun hu => ⟨⟨u, (inL_left _ _).mem hu⟩, (EndEmb.mem_Rl_iff (InL.emb (opair (Rl V) (uBs V)))).1 hu, rfl⟩, fun ⟨_, hy, h⟩ => h ▸ (EndEmb.mem_Rl_iff _).2 hy⟩

/-- **A real that no universally Baire set codes.** If there are arbitrarily large Woodin cardinals and every set of reals of `L(ℝ, Γ^∞)` is universally Baire, then the coding formula is false for some
real and all universally Baire sets. -/
theorem exists_uncoded [Countable V] (hW : ManyWoodin V) (hS : Sealed V) : ∃ x, x ∈ Rl V ∧ ∀ E, IsUB E → ¬ codedFormula.{u}.Real E ![x] := by
  by_contra hcon
  push Not at hcon
  let e := InL.emb (opair (Rl V) (uBs V))
  have hR : e (Rl _) = Rl V := coe_Rl_uBs
  have hUB : ∀ B, B ⊆ Rl _ → IsUB (e B) := fun B hB => (hS _).2 ⟨B.2, fun z hz => (iff_of_eq (congrArg (z ∈ ·) hR)).1 (e.subset_iff.2 hB z hz)⟩
  obtain ⟨S, hS', h1⟩ := exists_flip_of_lvDat (V := classSub (InL (opair (Rl V) (uBs V)))) (fun S hS h0 => e.exists_least_isClFam hR hW hUB hS h0) fun x hx => by
    have hx' : e x ∈ Rl V := (EndEmb.mem_Rl_iff e).2 hx
    obtain ⟨E, hE, h1⟩ := hcon _ hx'
    obtain ⟨p, hp, β, α, ξ, m, h2⟩ := exists_dat_of_codedFormula hx' h1
    have hβ := h2.2.1
    obtain ⟨E, rfl⟩ : ∃ E', e E' = E := ⟨⟨E, ((hS E).1 hE).1⟩, rfl⟩
    obtain ⟨p, rfl⟩ : ∃ p', e p' = p := ⟨⟨p, (inL_left _ _).mem hp⟩, rfl⟩
    obtain ⟨α, rfl⟩ := InL.exists_ord (opair (Rl V) (uBs V)) (hβ.mem h2.2.2.1)
    obtain ⟨ξ, rfl⟩ := InL.exists_ord (opair (Rl V) (uBs V)) (hβ.mem h2.2.2.2.1)
    obtain ⟨m, rfl⟩ := InL.exists_ord (opair (Rl V) (uBs V)) (isOrd_of_mem_omega h2.2.2.2.2.1)
    obtain ⟨β, rfl⟩ := InL.exists_ord (opair (Rl V) (uBs V)) hβ
    refine ⟨codedFam E p, β, α, ξ, m, (e.lvDat_iff hR).1 ?_⟩
    rwa [e.map_codedFam hR ((EndEmb.mem_Rl_iff e).1 hp)]
  refine (hUB S hS').false_of_flip fun n hn z hz hzn => ?_
  obtain ⟨z, rfl⟩ : ∃ z', e z' = z := ⟨⟨z, (inL_left _ _).mem (mem_Rl.2 hz)⟩, rfl⟩
  rw [← e.map_omega] at hn hz
  obtain ⟨n, hn', rfl⟩ := e.mem_map.1 hn
  rw [← e.map_flp, e.mem_iff, e.mem_iff]
  exact h1 n hn' z (e.isFunc_iff.1 hz) (e.inj (by rw [e.map_app, hzn, e.map_empty]))

end UltimateL.Woodin
