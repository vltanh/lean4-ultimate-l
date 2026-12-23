module

public import UltimateL.Section2.MainTheorem

/-!
# A shorter final step for the main technical theorem

An alternative to the last step of the proof of Theorem 2.1, which is not part of that proof. The paper lifts the failure of the `Π₂` formula `φ` from
`𝒳[G]_λ̄ = V[H]_λ̄` to `V[H]`, for a beth fixed point `λ`. Here `φ(b)` holds in `V_Θ[H]`, by elementarity, and `V_Θ[H]` is contained in
`𝒳[G]` (`Frame.j`). So the `Σ₁` formula that `φ(b)` gives for the names of a counterexample goes up from `V_Θ[H]` to `𝒳[G]`, where it fails
(`Frame.false_of_counterexample_direct`). Of equality `eq:diamond`, this uses only that the names in `V_l` have their values in `V_Θ[H]`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel.EndEmb

universe u v w

variable {A : Type u} {B : Type v} {U : Type w} [L.Structure A] [L.Structure B] [L.Structure U]

/-- An end embedding whose range is contained in the range of another one factors through it. -/
noncomputable def factor (a : EndEmb A U) (b : EndEmb B U) (h : ∀ x, ∃ y, b y = a x) : EndEmb A B where
  toFun x := (h x).choose
  mem_iff' x y := by rw [← b.mem_iff, (h x).choose_spec, (h y).choose_spec, a.mem_iff]
  inj x y hxy := a.inj ((h x).choose_spec.symm.trans ((congrArg b hxy).trans (h y).choose_spec))
  exists_eq' x u hu := by
    have h1 : b u ∈ b (h x).choose := b.mem_iff.2 hu
    rw [(h x).choose_spec] at h1
    obtain ⟨w, -, h2⟩ := a.mem_map.1 h1
    exact ⟨w, b.inj (h2.trans (h w).choose_spec.symm)⟩

theorem factor_spec (a : EndEmb A U) (b : EndEmb B U) (h : ∀ x, ∃ y, b y = a x) (x : A) : b (a.factor b h x) = a x :=
  (h x).choose_spec

end SetModel.EndEmb

namespace UltimateL.Frame

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {F : Frame V} {K : Generic F.Xs}

variable (K) in
/-- The embedding of `V_Θ[H]` in `𝒳[G]`. -/
noncomputable def j : EndEmb (HΘ K).Ext (G K).Ext := (ηΘ K).factor (ε K) exists_ε_eq_ηΘ

theorem ε_j (y : (HΘ K).Ext) : ε K (j K y) = ηΘ K y := EndEmb.factor_spec _ _ _ y

/-- The elements of `𝒳[G]` with a name in `V_l` are in the range of `V_Θ[H]`. -/
theorem exists_j_eq {τ : 𝒳 K} (hτ : (τ : V) ∈ Vs F.l) : ∃ y, j K y = (G K).val τ := by
  obtain ⟨y, hy⟩ := exists_ηΘ_eq_ε hτ
  exact ⟨y, (ε K).inj (by rw [ε_j, hy])⟩

/-- The formula `φ` holds in `V_Θ[H]` of the elements `b` of `V_Θ` such that `□ φ(b)`, for the cardinal `k`. -/
theorem realize_of_boxΘ [Countable V] {φ : L.BoundedFormula Empty 1} {k : V} {b : F.VΘ} (hk : k ∈ F.VΘ)
    (hsize : ∀ D, SizeLt D k → SizeLt D F.κ) (hb : Box k φ ![(b : V)]) :
    φ.Realize Empty.elim fun i => (HΘ K).val (chk ((![b] : Fin 1 → F.VΘ) i)) := by
  let k' : F.VΘ := ⟨k, hk⟩
  have hcl : DirClosed k' F.PΘ.P F.PΘ.R := (Sub.iff₃ (M := F.VΘ) (P := DirClosed) (P' := DirClosed) (by
    unfold DirClosed SetModel.IsDirected Le SizeLt LeC IsInj IsFunc app ran prod opair; prove_same) _ _ _).2
      fun D hD hs => dirClosed_xR F.smallκ D hD (hsize D hs)
  refine box_iff.1 ((box_map (Sub.inc F.VΘ) φ k' ![b]).1 ?_) F.PΘ hcl (HΘ K)
  rw [show (fun i => Sub.inc F.VΘ ((![b] : Fin 1 → F.VΘ) i)) = ![(b : V)] from by funext i; fin_cases i; rfl]
  exact hb

/-- The final argument without equality `eq:diamond` and without beth fixed points: the values `τ i` of names in `V_l` cannot form a
counterexample in `𝒳[G]` to the `Π₂` formula `φ` at the value of `f`, because the `Σ₁` formulas true in `V_Θ[H]` are true in the larger model
`𝒳[G]`. It is not used in the proof of Theorem 2.1, which follows the paper. -/
theorem false_of_counterexample_direct [Countable V] {X : V} (hX : X ∈ K) {p f h N c : 𝒳 K} (hpG : p ∈ G K)
    (hcap : X ∩ sUnion (p : V) ∈ (p : V)) (hN : IsTrans (N : V)) (hfX : (f : V) ∈ X) (hhX : (h : V) ∈ X)
    (hf : (f : V) ∈ fnS F.P N) (hh : (h : V) ∈ fnS F.P N) (hpf : Pr (p : V) (dom (f : V))) (hph : Pr (p : V) (dom (h : V)))
    {m : ℕ} {τ : Fin m → 𝒳 K} (hτ : ∀ i, (τ i : V) ∈ Vs F.l) {i₀ : Fin m} {φ : L.BoundedFormula Empty 1}
    {ψ : L.BoundedFormula Empty m} (hψ : IsSigma1 ψ)
    (hφψ : ∀ (M : Type u) [L.Structure M] (v : Fin 1 → M), φ.Realize Empty.elim v →
      ∀ U : Fin m → M, U i₀ = v 0 → ψ.Realize Empty.elim U)
    (hbox : ∀ x, x ∈ (p : V) → Box (kk x (h : V)) φ ![kk x (f : V)])
    (k1 : IsColl (G K).gen ((G K).chkEmb (fnS (P𝒳 K).P N)) ((G K).val c))
    (k2 : app ((G K).val c) ((G K).chkEmb f) = (G K).val (τ i₀))
    (k3 : ¬ ψ.Realize Empty.elim fun i => (G K).val (τ i))
    (hcase : (∀ x, x ∈ (p : V) → IsOmega1 (kk x (h : V))) ∨
      F.κ = F.δ ∧ app ((G K).val c) ((G K).chkEmb h) = (G K).val (chk (δ' K))) : False := by
  obtain ⟨e1, e2, e3⟩ := ε_collapse_eq hpG hN hX hcap k1 hfX hf hpf
  obtain ⟨e4, e5, e6⟩ := ε_collapse_eq hpG hN hX hcap k1 hhX hh hph
  have hNΘ := isTrans_Vs F.limΘ.1 _ N.2.2
  have hb := hbox _ hcap
  rw [e2, e5] at hb
  -- the poset `𝕏_*` is directed closed for the cardinal of the box
  have hsize := sizeLt_of_case hcap e4 e5 hcase
  let b : F.VΘ := ⟨kk X (f : V), mem_VΘ.2 (hNΘ _ e3)⟩
  have hH := realize_of_boxΘ (K := K) (b := b) (mem_VΘ.2 (hNΘ _ e6)) hsize hb
  -- the `Π₂` formula in `V_Θ[H]`, for the names of the counterexample
  choose U hU using fun i => exists_j_eq (K := K) (hτ i)
  have hU₀ : U i₀ = (HΘ K).chkEmb b := (j K).inj ((ε K).inj (by rw [hU, ← k2, e1, ε_j, ηΘ_chk]))
  have h6 := (j K).realize_sigma1 hψ U (hφψ _ _ hH U hU₀)
  simp only [hU] at h6
  exact k3 h6

end UltimateL.Frame
