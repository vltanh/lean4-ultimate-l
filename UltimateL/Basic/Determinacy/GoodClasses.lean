module

public import UltimateL.Basic.Determinacy.RealFormulas

/-!
# Good classes are closed under real formulas

Let `𝒟` be a good class of sets of reals (`IsGood 𝒟`). If `E` is in `𝒟`, then the set of the reals `y` at which a real formula `φ` holds for `E` is in `𝒟` (`IsGood.real`).

The proof is by induction on `φ`, for formulas in several variables. A real `v` codes the tuple `dcs v` of reals, by nested joins: the last member is `odd v`, and the other members are those with
the code `evn v`. So a quantifier over the reals becomes the quantifier of the clause `IsGood.ex` (`IsGood.real_dcs`).

`IsGood.sep_UR` is the form for relations that are given by one real formula in all models of ZF.
-/

@[expose] public section

namespace SetModel

universe u

section Codes

variable {V : Type u} [L.Structure V] [IsZF V] {m : ℕ}

/-- The tuple of reals with the code `v`. -/
noncomputable def dcs : ∀ {n : ℕ}, V → Fin n → V
  | 0, _ => Fin.elim0
  | _ + 1, v => Fin.snoc (dcs (evn v)) (odd v)

theorem dcs_mem : ∀ {n : ℕ} {v : V}, v ∈ Rl V → ∀ i : Fin n, dcs v i ∈ Rl V
  | 0, _, _ => fun i => i.elim0
  | _ + 1, _, hv => Fin.lastCases (by simpa [dcs] using odd_mem hv) fun i => by simpa [dcs] using dcs_mem (evn_mem hv) i

theorem dcs_jn {n : ℕ} {v y : V} (hv : v ∈ Rl V) (hy : y ∈ Rl V) : (dcs (jn v y) : Fin (n + 1) → V) = Fin.snoc (dcs v) y := by
  rw [dcs, evn_jn hv hy, odd_jn hv hy]

@[defn] protected theorem DT.dcs : ∀ {n : ℕ} {f : (Fin m → V) → V}, DT f → ∀ i : Fin n, DT fun c => dcs (f c) i
  | 0, _, _ => fun i => i.elim0
  | _ + 1, f, hf => Fin.lastCases (by simp only [dcs, Fin.snoc_last]; prove_def) fun i => by
      simp only [dcs, Fin.snoc_castSucc]; exact DT.dcs (f := fun c => evn (f c)) (by prove_def) i

end Codes

theorem URT.dcs {m : ℕ} : ∀ {n : ℕ} {f : ∀ A : ZModel.{u}, A → (Fin m → A) → A}, URT f → ∀ i : Fin n, URT fun A E c => dcs (f A E c) i
  | 0, _, _ => fun i => i.elim0
  | _ + 1, _, hf => Fin.lastCases (by simpa only [SetModel.dcs, Fin.snoc_last] using hf.odd) fun i => by
      simpa only [SetModel.dcs, Fin.snoc_castSucc] using URT.dcs hf.evn i

section Good

variable {W : Type u} [L.Structure W] [IsZF W] {𝒟 : W → Prop} {E : W}

namespace IsGood

/-- The reals with a code of a tuple at which a real formula without the predicate holds. -/
theorem real_dcs_of_eFree (h : IsGood 𝒟) (E : W) {n : ℕ} {φ : RF n} (hφ : φ.EFree) : 𝒟 (sep (Rl W) fun v => φ.Real E (dcs v)) := by
  have h1 : UR fun A E (c : Fin 1 → A) => φ.Real E (dcs (c 0)) :=
    UR.comp (P := fun A E c => φ.Real E c) ⟨φ, fun _ _ _ _ => Iff.rfl⟩ (θ := fun i A _ c => dcs (c 0) i) fun i => (URT.var 0).dcs i
  have h2 := h.of_UR (P := fun A v => φ.Real (∅ : A) (dcs v)) (h1.congr fun A E c _ => hφ.real_iff _)
  rwa [show sep (Rl W) (fun v => φ.Real E (dcs v)) = sep (Rl W) fun v => φ.Real ∅ (dcs v) from SetModel.ext fun v => by
    rw [mem_sep, mem_sep, hφ.real_iff (E := E) (E' := ∅)]]

/-- The reals with a code of a tuple whose member with the number `i` is in a set of the class. -/
theorem mem_dcs (h : IsGood 𝒟) (hE : 𝒟 E) : ∀ {n : ℕ} (i : Fin n), 𝒟 (sep (Rl W) fun v => dcs v i ∈ E)
  | 0 => fun i => i.elim0
  | _ + 1 => Fin.lastCases (by
      refine Eq.mp (congrArg 𝒟 (SetModel.ext fun v => ?_)) (h.pre _ _ hE isCts_odd)
      rw [mem_pre, mem_sep]
      exact and_congr_right fun hv => by rw [app_lam hv, dcs, Fin.snoc_last]) fun i => by
      refine Eq.mp (congrArg 𝒟 (SetModel.ext fun v => ?_)) (h.pre _ _ (h.mem_dcs hE i) isCts_evn)
      rw [mem_pre, mem_sep, mem_sep]
      exact and_congr_right fun hv => by rw [app_lam hv, and_iff_right (evn_mem hv), dcs, Fin.snoc_castSucc]

/-- The reals with a code of a tuple at which a real formula holds for a set of the class. -/
theorem real_dcs (h : IsGood 𝒟) (hE : 𝒟 E) : ∀ {n : ℕ} (φ : RF n), 𝒟 (sep (Rl W) fun v => φ.Real E (dcs v))
  | _, .falsum => h.real_dcs_of_eFree E trivial
  | _, .mem i => h.mem_dcs hE i
  | _, .jn _ _ _ => h.real_dcs_of_eFree E trivial
  | _, .sec _ _ _ => h.real_dcs_of_eFree E trivial
  | _, .val _ _ _ => h.real_dcs_of_eFree E trivial
  | _, .suc _ _ => h.real_dcs_of_eFree E trivial
  | _, .imp φ ψ => by
      refine Eq.mp (congrArg 𝒟 (SetModel.ext fun v => ?_)) (h.compl _ (h.inter _ _ (h.real_dcs hE φ) (h.compl _ (h.real_dcs hE ψ))))
      rw [mem_sdiff, mem_inter, mem_sdiff, mem_sep, mem_sep, mem_sep, RF.Real]; tauto
  | _, .all φ => by
      refine Eq.mp (congrArg 𝒟 (SetModel.ext fun v => ?_)) (h.compl _ (h.ex _ (h.compl _ (h.real_dcs hE φ))))
      rw [mem_sdiff, mem_sep, mem_sep]
      refine and_congr_right fun hv => ?_
      rw [and_iff_right hv, RF.Real]
      push Not
      refine forall₂_congr fun y hy => ?_
      rw [mem_sdiff, and_iff_right (jn_mem hv hy), not_not, mem_sep, and_iff_right (jn_mem hv hy), dcs_jn hv hy]

/-- **A good class is closed under real formulas.** -/
theorem real (h : IsGood 𝒟) (hE : 𝒟 E) (φ : RF 1) : 𝒟 (sep (Rl W) fun y => φ.Real E ![y]) := by
  have h0 : cstR (∅ : W) ∈ Rl W := cstR_mem empty_mem_omega
  refine Eq.mp (congrArg 𝒟 (SetModel.ext fun y => ?_)) (h.pre _ _ (h.real_dcs hE φ) (isCts_jn_right h0))
  rw [mem_pre, mem_sep, mem_sep]
  refine and_congr_right fun hy => ?_
  rw [app_lam hy, and_iff_right (jn_mem h0 hy), dcs_jn h0 hy, show (Fin.snoc (dcs (cstR (∅ : W))) y : Fin 1 → W) = ![y] from funext fun i => by
    fin_cases i; rfl]

/-- A set that one real formula defines from a set of a good class is in the class. -/
theorem sep_UR (h : IsGood 𝒟) (hE : 𝒟 E) {P : ∀ A : ZModel.{u}, A → A → Prop} (hP : UR fun A E (c : Fin 1 → A) => P A E (c 0))
    (hP' : DP fun c : Fin 1 → W => P ⟨W⟩ E (c 0) := by prove_def) : 𝒟 (sep (Rl W) (P ⟨W⟩ E)) := by
  obtain ⟨φ, h1⟩ := hP
  rw [show sep (Rl W) (P ⟨W⟩ E) = sep (Rl W) fun y => φ.Real E ![y] from SetModel.ext fun y => by
    rw [mem_sep hP', mem_sep]; exact and_congr_right fun hy => h1 ⟨W⟩ E ![y] fun i => by fin_cases i; exact hy]
  exact h.real hE φ

end IsGood

end Good

end SetModel
