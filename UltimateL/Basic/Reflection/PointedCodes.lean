module

public import UltimateL.Basic.Reflection.ConeBranches
public import UltimateL.Basic.Suslin.Captured

/-!
# Codes of sets of reals at the generic real

Let `T` be a good tree on `ω × κ` in a model `Q`, let `f : ℝ → κ` be constant on degrees, and let `β` be the ordinal of `f` in the ultrapower by the cone measure (`IsCodeFn`). Let `H` be a filter for a
family of sets of reals, such as the family of the pointed trees, that is generic over a larger model `U`, and let `xgen g` be its real.

* `exists_zsq_gen`: the digits of the members `f(x)` of the lists `Ξ x` are decided by `H`, and they give a real `z` of `U`.
* `accepts_xgen`: **in each extension of `U` by `Col(ω, β + 1)` the ultrapower `ulT κ T` accepts `z` at the generic real and `β`.** The branch is built from the approximations `Ap` in the two
  filters.
* `EndEmb.map_ptB_eq`: two submodels of `U` with the same reals have the same family of pointed trees.
* `AD.exists_isCodeFn`: if the trace of the set `E` on `x` is a member of the list `Ξ x` for a cone of reals `x`, there is a function `f` for which this member is `f(x)` for all branches `x` of a pointed
  tree.
* `mem_iff_exists_code`: with this function, a real `y` belongs to `E` if and only if it is computed from the generic real with a number at which the accepted real has the digit `0`. The second statement
  is evaluated in the extension of any submodel `M` with a tree that contains the image of the ultrapower and does not clash with itself, because the digits of an accepted real are absolute.
* `exists_eq_of_captured`, `exists_eq_of_last`: **hence `E` belongs to `M`.** It is the set of the reals for which the second statement is forced by a condition below `b₀`.
* `EndEmb.exists_eq_of_last`: every set of reals belongs to each inner model with the same reals and ordinals that contains the ultrapower of the tree.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 9.
* J. R. Steel, *The derived model theorem*, Section 7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

/-- The code of the order of the values of a function is absolute. -/
theorem EndEmb.map_ucd {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) (k : W) : e (ucd k) = ucd (e k) := by
  rw [ucd, e.map_lam (F' := fun m => sep (succ ∅) fun _ => ¬ app (e k) (prl m) ⊆ app (e k) (prr m)) fun m _ => ?_, e.map_omega]
  · rfl
  · rw [e.map_sep (P' := fun _ => ¬ app (e k) (prl (e m)) ⊆ app (e k) (prr (e m))) fun _ _ => by
      rw [← e.map_prl, ← e.map_prr, ← e.map_app, ← e.map_app, e.subset_iff], e.map_succ, e.map_empty]

/-! ### The branch at the generic real -/

section Setup

variable {Q : Type u} [L.Structure Q] [IsZF Q] {n : ℕ}

/-- The data for a function `f` from the degrees to `κ`: a good tree `T`, a rank function `c` for the functions into `κ`, a family `𝔹`, and a member `b₀` of `𝔹` on which `f x` is below the length of
the list `Ξ x`. -/
structure IsCodeFn (e : Fin 5 → ℕ) (κ T Ξ c f 𝔹 b₀ : Q) : Prop where
  good : IsGT e κ T Ξ
  rk : IsUltRk κ c
  rkO : ∀ g, g ∈ Fnd κ → app c g ∈ ulO κ
  fam : IsPFam 𝔹
  fn : f ∈ Fnd κ
  mem : b₀ ∈ 𝔹
  lt : ∀ x, x ∈ b₀ → app f x ∈ dom (app Ξ x)

variable {e : Fin 5 → ℕ} {κ T Ξ c f 𝔹 b₀ a q q' t σ m : Q}

theorem Ap.mono (h : Ap c a T κ Ξ f q t σ) (hq : q' ⊆ q) : Ap c a T κ Ξ f q' t σ := by
  obtain ⟨F, H, h1, h2, h3⟩ := h
  exact ⟨F, H, h1, h2, fun x hx => h3 x (hq x hx)⟩

theorem Ap.dom_subset (h : Ap c a T κ Ξ f q t σ) (hq : ∃ x, x ∈ q) : dom σ ⊆ dom t := by
  obtain ⟨F, H, -, ⟨h1, h2⟩, h3⟩ := h
  obtain ⟨x, hx⟩ := hq
  have h4 := (opair_mem_nbT.1 (kerT_subset _ (h3 x hx))).2.1
  rwa [dom_evS, dom_evS, h1.1, h2.1] at h4

/-- The set of the triples `(q, t, σ)` for which `Ap` holds. -/
noncomputable def apT (c a T κ Ξ f 𝔹 : Q) : Q := sep (prod 𝔹 (prod (FinSeq (succ (app c f))) (FinSeq (ulO κ)))) fun p => Ap c a T κ Ξ f (pfst p) (pfst (psnd p)) (psnd (psnd p))

theorem mem_apT : opair q (opair t σ) ∈ apT c a T κ Ξ f 𝔹 ↔ (q ∈ 𝔹 ∧ t ∈ FinSeq (succ (app c f)) ∧ σ ∈ FinSeq (ulO κ)) ∧ Ap c a T κ Ξ f q t σ := by
  rw [apT, mem_sep, opair_mem_prod, opair_mem_prod, pfst_opair, psnd_opair, pfst_opair, psnd_opair]

end Setup

section Branch

variable {Q : Type u} [L.Structure Q] [IsZF Q] {e : Fin 5 → ℕ} {κ T Ξ c f 𝔹 b₀ : Q} (hC : IsCodeFn e κ T Ξ c f 𝔹 b₀) {H : Set Q} (hH : IsFamGen 𝔹 H) (hb₀ : b₀ ∈ H)
  {U : Type v} [L.Structure U] [IsZF U] (j : EndEmb Q U) {g : U} (hg : ∀ u, u ∈ g ↔ ∃ b, b ∈ H ∧ u = j b)

include hC hH hb₀ hg

/-- The digits of the members `zsq Ξ f x` of the lists are decided by the filter, and they give a real of the larger model. -/
theorem exists_zsq_gen : ∃ z, z ∈ Rl U ∧ ∀ m, m ∈ (omega : Q) → ∃ b, b ∈ H ∧ b ⊆ b₀ ∧ ∀ x, x ∈ b → j (app (zsq Ξ f x) m) = app z (j m) := by
  have hR := hC.fam.sub b₀ hC.mem
  let Z := lam b₀ fun x => zsq Ξ f x
  have hZ : ∀ x, x ∈ b₀ → app Z x = zsq Ξ f x := fun x hx => app_lam hx
  have hZm : ∀ x, x ∈ b₀ → zsq Ξ f x ∈ Rl Q := fun x hx => zsq_mem hC.good (hR x hx) (hC.lt x hx)
  have h1 : ∀ m, m ∈ (omega : Q) → ∃ b, b ∈ H ∧ b ⊆ b₀ ∧ ∃ r, r ∈ (omega : Q) ∧ ∀ x, x ∈ b → app (zsq Ξ f x) m = r := fun m hm => by
    obtain ⟨b, hb, hbb, r, h1⟩ := hH.exists_const hC.fam hb₀ (F := fun x => app (zsq Ξ f x) m) fun x hx => (mem_Rl.1 (hZm x hx)).app_mem hm
    obtain ⟨x, hx⟩ := hC.fam.ne b (hH.mem b hb)
    exact ⟨b, hb, hbb, r, h1 x hx ▸ (mem_Rl.1 (hZm x (hbb x hx))).app_mem hm, h1⟩
  have huniq : ∀ m, m ∈ (omega : U) → ∀ r r', (∃ b, b ∈ g ∧ b ⊆ j b₀ ∧ ∀ x, x ∈ b → app (app (j Z) x) m = r) → (∃ b, b ∈ g ∧ b ⊆ j b₀ ∧ ∀ x, x ∈ b → app (app (j Z) x) m = r') →
      r = r' := fun m _ r r' ⟨b, hb, _, h2⟩ ⟨b', hb', _, h3⟩ => by
    obtain ⟨b, hb1, rfl⟩ := (hg _).1 hb
    obtain ⟨b', hb1', rfl⟩ := (hg _).1 hb'
    obtain ⟨d, hd, h4, h5⟩ := hH.dir b b' hb1 hb1'
    obtain ⟨x, hx⟩ := hC.fam.ne d (hH.mem d hd)
    rw [← h2 (j x) (j.mem_iff.2 (h4 x hx)), ← h3 (j x) (j.mem_iff.2 (h5 x hx))]
  have hval : ∀ {m b r}, b ∈ H → b ⊆ b₀ → (∀ x, x ∈ b → app (zsq Ξ f x) m = r) → ∃ b, b ∈ g ∧ b ⊆ j b₀ ∧ ∀ x, x ∈ b → app (app (j Z) x) (j m) = j r := fun {m b r} hb hbb h2 => by
    refine ⟨j b, (hg _).2 ⟨b, hb, rfl⟩, j.subset_iff.2 hbb, fun x hx => ?_⟩
    obtain ⟨x, hx', rfl⟩ := j.mem_map.1 hx
    rw [← j.map_app, ← j.map_app, hZ x (hbb x hx'), h2 x hx']
  obtain ⟨z, hz, h2⟩ := exists_fn_of_unique (R := fun m r => ∃ b, b ∈ g ∧ b ⊆ j b₀ ∧ ∀ x, x ∈ b → app (app (j Z) x) m = r) (omega : U) (fun m hm => by
    obtain ⟨m, hm', rfl⟩ := j.exists_omega hm
    obtain ⟨b, hb, hbb, r, -, h2⟩ := h1 m hm'
    exact ⟨j r, hval hb hbb h2⟩) huniq
  have h3 : ∀ m, m ∈ (omega : Q) → ∃ b, b ∈ H ∧ b ⊆ b₀ ∧ ∃ r, r ∈ (omega : Q) ∧ app z (j m) = j r ∧ ∀ x, x ∈ b → app (zsq Ξ f x) m = r := fun m hm => by
    obtain ⟨b, hb, hbb, r, hr, h3⟩ := h1 m hm
    exact ⟨b, hb, hbb, r, hr, huniq _ (j.mem_omega_iff.2 hm) _ _ (h2 _ (j.mem_omega_iff.2 hm)) (hval hb hbb h3), h3⟩
  refine ⟨z, mem_Rl.2 (hz.isFunc fun m hm => ?_), fun m hm => ?_⟩
  · obtain ⟨m, hm', rfl⟩ := j.exists_omega hm
    obtain ⟨-, -, -, r, hr, h4, -⟩ := h3 m hm'
    rw [h4]; exact j.mem_omega_iff.2 hr
  · obtain ⟨b, hb, hbb, r, -, h4, h5⟩ := h3 m hm
    exact ⟨b, hb, hbb, fun x hx => by rw [h4, h5 x hx]⟩

variable (h : AD Q) (L : Generic (seqCol (succ (j (app c f)))))

include h

omit hb₀ in
/-- The step for sequences in the two generic filters. -/
theorem exists_apT_snoc {q t σ : Q} (hq : q ∈ H) (ht : j t ∈ L) (hap : opair q (opair t σ) ∈ apT c (num (e 4)) T κ Ξ f 𝔹) :
    ∃ q' t' v, q' ∈ H ∧ j t' ∈ L ∧ v ∈ ulO κ ∧ opair q' (opair t' (snoc σ v)) ∈ apT c (num (e 4)) T κ Ξ f 𝔹 := by
  obtain ⟨⟨-, ht1, hσ⟩, hap⟩ := mem_apT.1 hap
  have hP : FinSeq (succ (j (app c f))) = j (FinSeq (succ (app c f))) := by rw [j.map_FinSeq, j.map_succ]
  obtain ⟨t₂, ht₂, -, q₂, v, hq₂, hv, h1⟩ := L.meets_below (D := fun t₂ => ∃ q' v, q' ∈ g ∧ v ∈ j (ulO κ) ∧ opair q' (opair t₂ (snoc (j σ) v)) ∈ j (apT c (num (e 4)) T κ Ξ f 𝔹))
    (by prove_def) ht fun t' ht' => by
      obtain ⟨h1, -, h2⟩ := le_sqR.1 ht'
      rw [hP] at h1
      obtain ⟨t', h1', rfl⟩ := j.mem_map.1 h1
      have h2 := j.subset_iff.1 h2
      obtain ⟨q', hq', -, t'', v, ht'', h3, hv, h4⟩ := hH.meets (fun q' => ∃ t'' v, t'' ∈ FinSeq (succ (app c f)) ∧ t' ⊆ t'' ∧ v ∈ ulO κ ∧ Ap c (num (e 4)) T κ Ξ f q' t'' (snoc σ v))
        (by prove_def) q hq fun q₁ hq₁ hqq => by
          obtain ⟨q', t'', v, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := (hap.mono hqq).exists_snoc h hC.good hC.rk hC.rkO hC.fam hC.fn hq₁ ht1 hσ h1' h2
          exact ⟨q', h3, h4, t'', v, h5, h6, h7, h8⟩
      refine ⟨j t'', le_sqR.2 ⟨by rw [hP]; exact j.mem_iff.2 ht'', by rw [hP]; exact j.mem_iff.2 h1', j.subset_iff.2 h3⟩, j q', j v, (hg _).2 ⟨q', hq', rfl⟩, j.mem_iff.2 hv, ?_⟩
      rw [← j.map_snoc, ← j.map_opair, ← j.map_opair, j.mem_iff]
      exact mem_apT.2 ⟨⟨hH.mem q' hq', ht'', snoc_mem_FinSeq hσ hv⟩, h4⟩
  have h2 := L.mem_P ht₂
  change t₂ ∈ FinSeq (succ (j (app c f))) at h2
  rw [hP] at h2
  obtain ⟨t₂, -, rfl⟩ := j.mem_map.1 h2
  obtain ⟨q₂, hq₂', rfl⟩ := (hg _).1 hq₂
  obtain ⟨v, hv', rfl⟩ := j.mem_map.1 hv
  rw [← j.map_snoc, ← j.map_opair, ← j.map_opair, j.mem_iff] at h1
  exact ⟨q₂, t₂, v, hq₂', ht₂, hv', h1⟩

/-- **The ultrapower accepts a real at the generic real.** Let `z` be the real of the larger model whose digits are the values of the digits of `zsq Ξ f x` decided by the filter. In each extension by
`Col(ω, β + 1)`, where `β` is the ordinal of the function `f`, the ultrapower of the good tree accepts `z` at the generic real and `β`. -/
theorem accepts_xgen {z : U} (hz : z ∈ Rl U) (hzd : ∀ m, m ∈ (omega : Q) → ∃ b, b ∈ H ∧ b ⊆ b₀ ∧ ∀ x, x ∈ b → j (app (zsq Ξ f x) m) = app z (j m)) :
    Accepts (num (e 4)) (L.chkEmb (j (ulT κ T))) (L.chkEmb (j (ulO κ))) (L.chkEmb (xgen g)) (L.chkEmb (j (app c f))) (L.chkEmb z) := by
  let J := L.chkEmb
  let A := apT c (num (e 4)) T κ Ξ f 𝔹
  have hP : FinSeq (succ (j (app c f))) = j (FinSeq (succ (app c f))) := by rw [j.map_FinSeq, j.map_succ]
  have hRG := hH.isRGen hC.fam j hg
  have hgR := hRG.xgen_mem
  have hβ : IsOrd (app c f) := hC.rk.isOrd_app hC.good.ord hC.fn
  have hbR := hC.fam.sub b₀ hC.mem
  have ha : (num (e 4) : L.Ext) ∈ (omega : L.Ext) := num_mem_omega _
  obtain ⟨K, hK, hKs, hKt⟩ := L.exists_onto ⟨_, mem_succ.2 (.inr rfl)⟩
  rw [L.chkEmb.map_succ] at hK hKs
  -- the second coordinates of the approximations in the filters
  let S := sep (FinSeq (J (j (ulO κ)))) fun σ => ∃ q t, q ∈ J g ∧ t ∈ L.gen ∧ opair q (opair t σ) ∈ J (j A)
  have hS : ∀ σ', σ' ∈ S ↔ ∃ σ q t, q ∈ H ∧ j t ∈ L ∧ opair q (opair t σ) ∈ A ∧ σ' = J (j σ) := fun σ' => by
    constructor
    · intro h1
      obtain ⟨h1, q, t, hq, ht, h2⟩ := (mem_sep).1 h1
      rw [← J.map_FinSeq, ← j.map_FinSeq] at h1
      obtain ⟨σ, h1', rfl⟩ := J.mem_map.1 h1
      obtain ⟨σ, -, rfl⟩ := j.mem_map.1 h1'
      obtain ⟨q, hq', rfl⟩ := J.mem_map.1 hq
      obtain ⟨q, hqH, rfl⟩ := (hg _).1 hq'
      obtain ⟨t, htL, rfl⟩ := L.mem_gen.1 ht
      have h3 := L.mem_P htL
      change t ∈ FinSeq (succ (j (app c f))) at h3
      rw [hP] at h3
      obtain ⟨t, -, rfl⟩ := j.mem_map.1 h3
      change opair (J (j q)) (opair (J (j t)) (J (j σ))) ∈ J (j A) at h2
      rw [← J.map_opair, ← J.map_opair, J.mem_iff, ← j.map_opair, ← j.map_opair, j.mem_iff] at h2
      exact ⟨σ, q, t, hqH, htL, h2, rfl⟩
    · rintro ⟨σ, q, t, hq, ht, h2, rfl⟩
      refine (mem_sep).2 ⟨?_, J (j q), J (j t), J.mem_iff.2 ((hg _).2 ⟨q, hq, rfl⟩), L.chk_mem_gen.2 ht, ?_⟩
      · rw [← J.map_FinSeq, ← j.map_FinSeq, J.mem_iff, j.mem_iff]; exact (mem_apT.1 h2).1.2.2
      · rw [← J.map_opair, ← J.map_opair, J.mem_iff, ← j.map_opair, ← j.map_opair, j.mem_iff]; exact h2
  have hSF : ∀ σ, σ ∈ S → σ ∈ FinSeq (J (j (ulO κ))) := fun σ hσ => ((mem_sep).1 hσ).1
  have h0 : ∅ ∈ S := by
    obtain ⟨p, hp⟩ := L.exists_mem
    have h1 : j ∅ ∈ L := by rw [j.map_empty]; exact L.up hp (le_sqR.2 ⟨L.mem_P hp, empty_mem_FinSeq _, fun w hw => (notMem_empty w hw).elim⟩)
    exact (hS _).2 ⟨∅, b₀, ∅, hb₀, h1, mem_apT.2 ⟨⟨hC.mem, empty_mem_FinSeq _, empty_mem_FinSeq _⟩, ap_empty h hC.good hbR hC.lt⟩, by rw [j.map_empty, J.map_empty]⟩
  obtain ⟨α, hα, hSα⟩ := (WellOrderable.of_ord (J.isOrd_iff.2 (j.isOrd_iff.2 (isOrd_ulO κ)))).finSeq
  obtain ⟨φ, hφ, hφ0, hφs⟩ := exists_dc_of_leC_ord hα ((leC_of_subset hSF).trans hSα) (R := fun _ σ σ' => ∃ v, v ∈ J (j (ulO κ)) ∧ σ' = snoc σ v) (by prove_def) h0 fun n _ σ' hσ' => by
    obtain ⟨σ, q, t, hq, ht, h1, rfl⟩ := (hS _).1 hσ'
    obtain ⟨q', t', v, hq', ht', hv, h2⟩ := exists_apT_snoc hC hH j hg h L hq ht h1
    exact ⟨J (j (snoc σ v)), (hS _).2 ⟨_, q', t', hq', ht', h2, rfl⟩, J (j v), J.mem_iff.2 (j.mem_iff.2 hv), by rw [j.map_snoc, J.map_snoc]⟩
  have hφF : ∀ i, i ∈ (omega : L.Ext) → app φ i ∈ FinSeq (J (j (ulO κ))) := fun i hi => hSF _ (hφ.app_mem hi)
  have hφd : ∀ i, i ∈ (omega : L.Ext) → dom (app φ i) = i := fun i hi =>
    omega_induction (P := fun i => dom (app φ i) = i) (by prove_def) (by rw [hφ0, dom_empty]) (fun i hi ih => by
      obtain ⟨v, hv, h1⟩ := hφs i hi
      rw [h1, dom_snoc (hφF i hi) hv, ih]) hi
  obtain ⟨B, hB, hB'⟩ := exists_union (hφ.isFn.isFunc hφF) fun i hi => by
    obtain ⟨v, hv, h1⟩ := hφs i hi
    refine ⟨by rw [hφd i hi, hφd _ (succ_mem_omega hi)]; exact mem_succ.2 (.inr rfl), ?_⟩
    rw [h1, rst_snoc_of_subset (hφF i hi) hv (Subset.refl _), (mem_FinSeq_dom (hφF i hi)).2.rst_self]
  refine ⟨J.mem_Rl_iff.2 hz, ucd K, ucd_mem K, ordCode_ucd (J.isOrd_iff.2 (j.isOrd_iff.2 hβ)) hK hKs,
    mem_proj.2 ⟨mem_Rl.1 (tp4_mem ha (J.mem_Rl_iff.2 hgR) (ucd_mem K) (J.mem_Rl_iff.2 hz)), B, hB, fun i hi => ?_⟩⟩
  obtain ⟨i, hi', rfl⟩ := J.exists_omega hi
  obtain ⟨i, hi0, rfl⟩ := j.exists_omega hi'
  have h1 := hB' _ hi
  rw [hφd _ hi] at h1
  obtain ⟨σ, q, t, hq, ht, h2, h3⟩ := (hS _).1 (hφ.app_mem hi)
  obtain ⟨⟨-, htF, hσF⟩, hap⟩ := mem_apT.1 h2
  have hdσ : dom σ = i := by
    have h4 := hφd _ hi
    rw [h3, ← J.map_dom, J.eq_iff, ← j.map_dom, j.eq_iff] at h4
    exact h4
  have hit : i ⊆ dom t := hdσ ▸ hap.dom_subset (hC.fam.ne q (hH.mem q hq))
  -- a condition on which the first digits of `x` and of `zsq Ξ f x` are those of the generic real and of `z`
  have hio := j.mem_omega_iff.2 hi0
  obtain ⟨b₁, hb₁, h4⟩ := hRG.exists_all (P := fun l x => app x l = app (xgen g) l) hio fun l hl => hRG.exists_digit (isOrd_omega.trans hl hio)
  obtain ⟨b₂, hb₂, h5⟩ := hRG.exists_all (P := fun l x => app (app (j (lam b₀ fun x => zsq Ξ f x)) x) l = app z l) hio fun l hl => by
    obtain ⟨l, hl', rfl⟩ := j.mem_map.1 hl
    obtain ⟨b, hb, hbb, h5⟩ := hzd l (isOrd_omega.trans hl' hi0)
    refine ⟨j b, (hg _).2 ⟨b, hb, rfl⟩, fun x hx => ?_⟩
    obtain ⟨x, hx', rfl⟩ := j.mem_map.1 hx
    rw [← j.map_app, ← j.map_app, app_lam (hbb x hx'), h5 x hx']
  obtain ⟨b₁, hb₁', rfl⟩ := (hg _).1 hb₁
  obtain ⟨b₂, hb₂', rfl⟩ := (hg _).1 hb₂
  obtain ⟨d₁, hd₁, h6, h7⟩ := hH.dir b₁ b₂ hb₁' hb₂'
  obtain ⟨d₂, hd₂, h8, h9⟩ := hH.dir q b₀ hq hb₀
  obtain ⟨d, hd, h10, h11⟩ := hH.dir d₁ d₂ hd₁ hd₂
  have hd0 : ∀ x, x ∈ d → x ∈ b₀ := fun x hx => h9 x (h11 x hx)
  have key : ∀ x, x ∈ d → J (j (rst (tp4 (num (e 4)) x (ucd t) (zsq Ξ f x)) i)) = rst (tp4 (num (e 4)) (J (xgen g)) (ucd K) (J z)) (J (j i)) := fun x hx => by
    have hxR := hbR x (hd0 x hx)
    have hzx := zsq_mem hC.good hxR (hC.lt x (hd0 x hx))
    have ha0 : (num (e 4) : Q) ∈ (omega : Q) := num_mem_omega _
    rw [j.map_rst, J.map_rst, j.map_tp4 ha0 hxR (ucd_mem t) hzx, J.map_tp4 (j.mem_omega_iff.2 ha0) (j.mem_Rl_iff.2 hxR) (j.mem_Rl_iff.2 (ucd_mem t)) (j.mem_Rl_iff.2 hzx),
      j.map_num, J.map_num, j.map_ucd, J.map_ucd]
    refine rst_tp4_congr hi ha (J.mem_Rl_iff.2 (j.mem_Rl_iff.2 hxR)) (J.mem_Rl_iff.2 hgR) (ucd_mem _) (ucd_mem _) (J.mem_Rl_iff.2 (j.mem_Rl_iff.2 hzx)) (J.mem_Rl_iff.2 hz)
      (fun m hm => ?_) (app_ucd_congr hi fun i₁ i₂ hi₁ hi₂ => ?_) fun m hm => ?_
    · obtain ⟨m, hm', rfl⟩ := J.mem_map.1 hm
      rw [← J.map_app, ← J.map_app, h4 m (j x) hm' (j.mem_iff.2 (h6 x (h10 x hx)))]
    · have h12 : ∀ i₁, i₁ ∈ J (j i) → app (J (j t)) i₁ = app K i₁ := fun i₁ hi₁ => by
        obtain ⟨i₁, hi₁', rfl⟩ := J.mem_map.1 hi₁
        obtain ⟨i₁, hi₁'', rfl⟩ := j.mem_map.1 hi₁'
        rw [← J.map_app, hKt _ ht _ (by rw [← j.map_dom, j.mem_iff]; exact hit _ hi₁'')]
      rw [h12 i₁ hi₁, h12 i₂ hi₂]
    · obtain ⟨m, hm', rfl⟩ := J.mem_map.1 hm
      have h12 := h5 m (j x) hm' (j.mem_iff.2 (h7 x (h10 x hx)))
      rw [← j.map_app, app_lam (hd0 x hx)] at h12
      rw [← J.map_app, ← J.map_app, h12]
  obtain ⟨x₀, hx₀⟩ := hC.fam.ne d (hH.mem d hd)
  have h12 := (hap.mono fun x hx => h8 x (h11 x hx)).mem_ulT h hC.good hC.rk hC.fam (fun x hx => hC.lt x (hd0 x hx)) (hH.mem d hd) htF hσF
    (s := rst (tp4 (num (e 4)) x₀ (ucd t) (zsq Ξ f x₀)) i) fun x hx => by
      rw [hdσ]; exact j.eq_iff.1 (J.eq_iff.1 ((key x hx).trans (key x₀ hx₀).symm))
  rw [h1, h3, ← key x₀ hx₀, ← J.map_opair, ← j.map_opair, J.mem_iff, j.mem_iff]
  exact h12

end Branch

/-! ### The pointed trees in a set of reals -/

section Relative

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The branches in the set `R` of the perfect tree `p`. -/
noncomputable def brR (R p : V) : V := sep R fun x => ∀ k, k ∈ (omega : V) → app p (encn x k) = succ ∅

@[defn] protected theorem DT.brR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => brR (f c) (g c) := by unfold SetModel.brR; prove_def

/-- The branch of the tree `evn u` that is given by an element of `R` and is equal to `odd u`. -/
noncomputable def decFR (R u : V) : V := sUnion (sep R fun w => odd u = perfB (evn u) w)

@[defn] protected theorem DT.decFR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => decFR (f c) (g c) := by unfold SetModel.decFR; prove_def

/-- The real `cStar`, defined with the set `R` in place of the set of all reals. -/
noncomputable def cStarR (R : V) : V := jn (pcd (sep R fun u => IsPerf (evn u) ∧ ∃ w, w ∈ R ∧ odd u = perfB (evn u) w) (decFR R))
  (pcd (sep R fun u => IsPerf (evn u)) fun u => perfB (evn u) (odd u))

@[defn] protected theorem DT.cStarR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cStarR (f c) := by unfold SetModel.cStarR; prove_def

/-- The family of the pointed trees, defined with the set `R` in place of the set of all reals. -/
noncomputable def ptR (R : V) : V := repl (sep R fun p => IsPerf p ∧ ∀ x, x ∈ brR R p → Dg (jn (cStarR R) p) x) (brR R)

end Relative

section RelativeMap

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem EndEmb.map_br_rel (p : W) : e (br p) = brR (e (Rl W)) (e p) :=
  e.map_sep fun x _ => by
    rw [← e.map_omega, e.forall_mem]
    exact forall₂_congr fun k _ => by rw [← e.map_encn, ← e.map_app, ← e.map_empty, ← e.map_succ, e.eq_iff]

theorem EndEmb.map_cStar_rel : e (cStar : W) = cStarR (e (Rl W)) := by
  have h1 : e (encS : W) = sep (e (Rl W)) fun u => IsPerf (evn u) := by
    rw [encS]; exact e.map_sep fun u _ => by rw [← e.map_evn, e.isPerf_iff]
  have h2 : e (decS : W) = sep (e (Rl W)) fun u => IsPerf (evn u) ∧ ∃ w, w ∈ e (Rl W) ∧ odd u = perfB (evn u) w := by
    rw [decS]; exact e.map_sep fun u _ => by
      rw [← e.map_evn, e.isPerf_iff, e.exists_mem]
      exact and_congr_right fun _ => exists_congr fun w => by rw [← e.map_odd, ← e.map_perfB, e.eq_iff]
  have h3 : ∀ u : W, e (decF u) = decFR (e (Rl W)) (e u) := fun u => by
    have h4 : e (sep (Rl W) fun w => odd u = perfB (evn u) w) = sep (e (Rl W)) fun w => odd (e u) = perfB (evn (e u)) w :=
      e.map_sep fun w _ => by rw [← e.map_evn, ← e.map_odd, ← e.map_perfB, e.eq_iff]
    rw [decF, e.map_sUnion, h4]; rfl
  rw [cStar, e.map_jn_all, decC, encC, e.map_pcd (F' := decFR (e (Rl W))) fun x _ => h3 x,
    e.map_pcd (F' := fun u => perfB (evn u) (odd u)) fun x _ => by rw [e.map_perfB, e.map_evn, e.map_odd], h1, h2]; rfl

theorem EndEmb.map_ptB_rel : e (ptB W) = ptR (e (Rl W)) := e.eq_of fun b => by
  have h1 : ∀ p : W, IsPointed p ↔ IsPerf (e p) ∧ ∀ x, x ∈ brR (e (Rl W)) (e p) → Dg (jn (cStarR (e (Rl W))) (e p)) x := fun p => by
    unfold IsPointed
    rw [e.isPerf_iff, ← e.map_br_rel, e.forall_mem, ← e.map_cStar_rel, ← e.map_jn_all]
    exact and_congr_right fun _ => forall₂_congr fun x _ => e.dg_iff.symm
  rw [ptR, mem_repl]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hp, h2⟩ := (mem_sep).1 hp
    obtain ⟨p, -, rfl⟩ := e.mem_map.1 hp
    exact ⟨br p, mem_ptB.2 ⟨p, (h1 p).2 h2, rfl⟩, (e.map_br_rel p).symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨p, hp, rfl⟩ := mem_ptB.1 hb
    exact ⟨e p, (mem_sep).2 ⟨e.mem_iff.2 hp.1.mem, (h1 p).1 hp⟩, e.map_br_rel p⟩

/-- **The family of the pointed trees is the same in two submodels with the same reals.** -/
theorem EndEmb.map_ptB_eq {M : Type*} [L.Structure M] [IsZF M] (f : EndEmb M U) (hR : e (Rl W) = f (Rl M)) : e (ptB W) = f (ptB M) := by
  rw [e.map_ptB_rel, f.map_ptB_rel, hR]

end RelativeMap

/-! ### A captured set as a set of codes -/

section Captured

variable {V : Type u} [L.Structure V] [IsZF V] {e : Fin 5 → ℕ} {κ T Ξ E : V}

/-- For a captured set `E` there is a function `f` such that the member `f x` of the list `Ξ x` is the trace of `E` on `x`, for all branches `x` of a pointed tree. -/
theorem AD.exists_isCodeFn (h : AD V) (hDC : DC V) (hT : IsGT e κ T Ξ) (hE : Cn Dg fun x => ∃ β, β ∈ dom (app Ξ x) ∧ app (app Ξ x) β = trE E x) :
    ∃ c f b₀, IsCodeFn e κ T Ξ c f (ptB V) b₀ ∧ ∀ x, x ∈ b₀ → zsq Ξ f x = trE E x := by
  have hB := h.isPFam_ptB
  obtain ⟨c, hc, hcO⟩ := ulO_spec (exists_isUltRk h (hDC _)) hT.ord
  obtain ⟨b, hb⟩ := hB.nonempty
  obtain ⟨b₁, hb₁, -, h1⟩ := hB.exists_of_cn hb hE
  have hR := hB.sub b₁ hb₁
  -- the least ordinal of the trace in the list
  let F := fun x => lst fun β => β ∈ dom (app Ξ x) ∧ app (app Ξ x) β = trE E x
  have hF : ∀ x, x ∈ b₁ → F x ∈ dom (app Ξ x) ∧ app (app Ξ x) (F x) = trE E x := fun x hx => by
    obtain ⟨β, hβ, h2⟩ := h1 x hx
    exact (lst_spec (P := fun β => β ∈ dom (app Ξ x) ∧ app (app Ξ x) β = trE E x) ((hT.list.isOrd x (hR x hx)).mem hβ) ⟨hβ, h2⟩ (by prove_def)).2.1
  have hFκ : ∀ x, x ∈ b₁ → F x ∈ κ := fun x hx => by
    have hO := hT.list.isOrd x (hR x hx)
    rcases (hO.mem (hF x hx).1).mem_or_subset hT.ord with h2 | h2
    · exact h2
    · exact (hT.reg.isCard.2 _ hT.unc ((leC_of_subset (Subset.trans h2 (hO.1 _ (hF x hx).1))).trans (hT.list.ctbl x (hR x hx)))).elim
  have hw : ∀ x, x ∈ b₁ → app (lam b₁ fun x => lst fun β => β ∈ dom (app Ξ x) ∧ app (app Ξ x) β = trE E x) x = F x := fun x hx => app_lam hx
  obtain ⟨b₀, hb₀, hbb, h2⟩ := hB.inv b₁ (lam b₁ fun x => lst fun β => β ∈ dom (app Ξ x) ∧ app (app Ξ x) β = trE E x) hb₁ fun x hx => by
    rw [hw x hx]; exact hT.ord.mem (hFκ x hx)
  have hwκ : ∀ x, x ∈ b₀ → app (lam b₁ fun x => lst fun β => β ∈ dom (app Ξ x) ∧ app (app Ξ x) β = trE E x) x ∈ κ := fun x hx => by
    rw [hw x (hbb x hx)]; exact hFκ x (hbb x hx)
  have h3 : ∀ x, x ∈ b₀ → app (extD κ b₀ (lam b₁ fun x => lst fun β => β ∈ dom (app Ξ x) ∧ app (app Ξ x) β = trE E x)) x = F x := fun x hx => by
    rw [app_extD (hB.sub b₀ hb₀) hwκ h2 hx, hw x (hbb x hx)]
  refine ⟨c, _, b₀, ⟨hT, hc, hcO, hB, extD_mem_Fnd (hT.inf _ empty_mem_omega) hwκ h2, hb₀, fun x hx => ?_⟩, fun x hx => ?_⟩
  · rw [h3 x hx]; exact (hF x (hbb x hx)).1
  · rw [zsq, h3 x hx]; exact (hF x (hbb x hx)).2

end Captured

/-! ### Maps of trees -/

theorem proj_subset_of_map {V : Type u} [L.Structure V] [IsZF V] {T Y S Z F : V} (hF : IsFunc F Y Z) (h : ∀ s t, opair s t ∈ T → opair s (cmp F t) ∈ S) :
    proj T Y ⊆ proj S Z := fun x hx => by
  obtain ⟨hx, b, hb, h1⟩ := mem_proj.1 hx
  refine mem_proj.2 ⟨hx, cmp F b, isFunc_cmp_of hb hF, fun k hk => ?_⟩
  have hk' := mem_omega_subset hk
  have h2 : cmp F (rst b k) = rst (cmp F b) k := (isFunc_cmp_of (hb.rst hk') hF).ext ((isFunc_cmp_of hb hF).rst hk') fun i hi => by
    rw [(isFunc_cmp_of hb hF).app_rst hk' hi, app_cmp_of_isFunc (hb.rst hk') hi, app_cmp_of_isFunc hb (hk' i hi), hb.app_rst hk' hi]
  rw [← h2]; exact h _ _ (h1 k hk)

section MapTrees

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem EndEmb.map_tree {F T S : W} (h : ∀ s t, opair s t ∈ T → opair s (cmp F t) ∈ S) : ∀ s t, opair s t ∈ e T → opair s (cmp (e F) t) ∈ e S := fun s t hst => by
  obtain ⟨w, hw, h1⟩ := e.mem_map.1 hst
  obtain ⟨s, t, rfl, rfl, rfl⟩ := e.opair_eq h1.symm
  rw [← e.map_cmp, ← e.map_opair, e.mem_iff]; exact h s t hw

theorem EndEmb.map_famR (𝔹 : W) : e (famR 𝔹) = famR (e 𝔹) := by
  refine e.eq_of fun z => ?_
  rw [famR, mem_sep]
  constructor
  · rintro ⟨hz, h⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
    obtain ⟨a, ha', rfl⟩ := e.mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := e.mem_map.1 hb
    rw [pfst_opair, psnd_opair, e.subset_iff] at h
    exact ⟨opair a b, (le_famR.2 ⟨ha', hb', h⟩).2.2, (e.map_opair a b).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_sep).1 hw).1
    obtain ⟨-, -, h⟩ := le_famR.1 ⟨ha, hb, hw⟩
    rw [e.map_opair, pfst_opair, psnd_opair]
    exact ⟨opair_mem_prod.2 ⟨e.mem_iff.2 ha, e.mem_iff.2 hb⟩, e.subset_iff.2 h⟩

theorem EndEmb.map_xgen (g : W) : e (xgen g) = xgen (e g) := by
  rw [xgen, e.map_lam (F' := fun k => sUnion (sep omega fun m => ∃ b, b ∈ e g ∧ ∀ x, x ∈ b → app x k = m)) fun k _ => ?_, e.map_omega]
  · rfl
  · have h : e (sep omega fun m => ∃ b, b ∈ g ∧ ∀ x, x ∈ b → app x k = m) = sep (e omega) fun m => ∃ b, b ∈ e g ∧ ∀ x, x ∈ b → app x (e k) = m :=
      e.map_sep fun m _ => by
        rw [e.exists_mem]
        exact exists_congr fun b => and_congr_right fun _ => by
          rw [e.forall_mem]; exact forall₂_congr fun x _ => by rw [← e.map_app, e.eq_iff]
    rw [e.map_sUnion, h, e.map_omega]

end MapTrees

/-- A generic filter for a forcing notion that comes from two smaller models gives generic filters over both of them. -/
theorem Generic.exists_pull {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {ℙ : ForcingNotion W} {ℙ' : ForcingNotion U}
    (h : ℙ' = e.mapF ℙ) (K : Generic ℙ') : ∃ G : Generic ℙ, (∀ p, p ∈ G ↔ e p ∈ K) ∧ ∃ E : EndEmb G.Ext K.Ext, ∀ x, E (G.chkEmb x) = K.chkEmb (e x) := by
  subst h
  exact ⟨K.pull e, fun _ => Iff.rfl, K.exists_pullEmb e⟩

/-! ### The set of the reals with a code -/

section CodeSet

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {a S Y β y : V}

theorem UP.exists_code : UP.{u} fun A (c : Fin 6 → A) => ∃ m : A, m ∈ (omega : A) ∧ Acc (c 0) (c 1) (c 2) (xgen (c 3)) (c 4) m ∅ ∧ tvD (xgen (c 3)) m = c 5 := by prove_up

/-- A formula that says that `y` is computed from the generic real with a number at which the accepted real has the digit `0`. -/
noncomputable def codF : L.BoundedFormula Empty 6 := UP.exists_code.{u}.choose

/-- The condition `q` forces that `y` is computed from the generic real with a number at which the real accepted by `S` has the digit `0`. -/
def CodAt (a S Y β P R q y : V) : Prop := Forces P R codF.{u} q ![chk a, chk S, chk Y, genN P, chk β, chk y]

@[defn] protected theorem DP.codAt {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆)
    (h₇ : DT f₇) (h₈ : DT f₈) : DP fun c => CodAt (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by
  refine (DP.forces codF.{u} (v := ![fun c => chk (f₁ c), fun c => chk (f₂ c), fun c => chk (f₃ c), fun c => genN (f₅ c), fun c => chk (f₄ c), fun c => chk (f₈ c)])
    h₅ h₆ h₇ ?_).congr fun c => iff_of_eq (congrArg (Forces _ _ codF.{u} (f₇ c)) ?_)
  · intro i; fin_cases i
    · exact h₁.chk
    · exact h₂.chk
    · exact h₃.chk
    · exact h₅.genN
    · exact h₄.chk
    · exact h₈.chk
  · ext i; fin_cases i <;> rfl

theorem exists_code_iff {ℙ : ForcingNotion V} (G : Generic ℙ) :
    (∃ m, m ∈ (omega : G.Ext) ∧ Acc (G.chkEmb a) (G.chkEmb S) (G.chkEmb Y) (xgen G.gen) (G.chkEmb β) m ∅ ∧ tvD (xgen G.gen) m = G.chkEmb y) ↔
      ∃ p, p ∈ G ∧ CodAt a S Y β ℙ.P ℙ.R p y := by
  have h1 := G.realize_iff codF.{u} ![chk a, chk S, chk Y, genN ℙ.P, chk β, chk y]
  rw [show (fun j => G.val ((![chk a, chk S, chk Y, genN ℙ.P, chk β, chk y] : Fin 6 → V) j)) =
      ![G.chkEmb a, G.chkEmb S, G.chkEmb Y, G.gen, G.chkEmb β, G.chkEmb y] from by funext j; fin_cases j <;> rfl] at h1
  exact (UP.exists_code.{u}.choose_spec ⟨G.Ext⟩ ![G.chkEmb a, G.chkEmb S, G.chkEmb Y, G.gen, G.chkEmb β, G.chkEmb y]).trans h1

end CodeSet

/-! ### The transfer -/

section Transfer

variable {Q M U : Type u} [L.Structure Q] [L.Structure M] [L.Structure U] [IsZF Q] [IsZF M] [IsZF U] [Countable U] (i : EndEmb Q U) (f : EndEmb M U)
  {e : Fin 5 → ℕ} {κ T Ξ c φ b₀ E : Q} {S κ₁ β' : M} {F : U}

/-- **The code at the generic real decides membership.** Let `K` be a filter for the pointed trees that is generic over `U` and contains `b₀`. The real `y` of the smaller model `M` belongs to `E` if and
only if in the extension of `M` it is computed from the generic real with a number at which the real accepted by `S` has the digit `0`. -/
theorem mem_iff_exists_code (hC : IsCodeFn e κ T Ξ c φ (ptB Q) b₀) (hE : ∀ x, x ∈ b₀ → zsq Ξ φ x = trE E x) (h : AD Q) (hS : IsTreeOn S κ₁) (hκ₁ : IsOrd κ₁)
    (hc : ¬ Clash (num (e 4)) S κ₁ S κ₁) (hF : IsFunc F (i (ulO κ)) (f κ₁)) (hFT : ∀ s t, opair s t ∈ i (ulT κ T) → opair s (cmp F t) ∈ f S) (hβ' : f β' = i (app c φ))
    {ℙ : ForcingNotion U} {h₁ : ∃ b, b ∈ ptB Q} {h₂ : ∃ b, b ∈ ptB M} (hQ : ℙ = i.mapF (famF (ptB Q) h₁)) (hM : ℙ = f.mapF (famF (ptB M) h₂))
    (K : Generic ℙ) (hK : i b₀ ∈ K) : ∃ G : Generic (famF (ptB M) h₂), (∀ p, p ∈ G ↔ f p ∈ K) ∧ ∀ y₀ y, y₀ ∈ Rl Q → f y = i y₀ →
      ((∃ m, m ∈ (omega : G.Ext) ∧ Acc (G.chkEmb (num (e 4))) (G.chkEmb S) (G.chkEmb κ₁) (xgen G.gen) (G.chkEmb β') m ∅ ∧ tvD (xgen G.gen) m = G.chkEmb y) ↔ y₀ ∈ E) := by
  obtain ⟨G, hG, EE, hEE⟩ := Generic.exists_pull f hM K
  obtain ⟨H, hH, -⟩ := Generic.exists_pull i hQ K
  let j := K.chkEmb.comp i
  have hHF := H.isFamGen
  have hB := hC.fam
  have hg : ∀ u, u ∈ K.gen ↔ ∃ b, b ∈ H.carrier ∧ u = j b := fun u => by
    rw [K.mem_gen]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h3 := K.mem_P hp
      rw [hQ] at h3
      obtain ⟨p, -, rfl⟩ := i.mem_map.1 h3
      exact ⟨p, (hH p).2 hp, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨i b, (hH b).1 hb, rfl⟩
  obtain ⟨z, hz, hzd⟩ := exists_zsq_gen hC hHF ((hH b₀).2 hK) j hg
  obtain ⟨L, -⟩ := exists_generic (seqCol (succ (j (app c φ)))) (p := ∅) (empty_mem_FinSeq _)
  have h1 := accepts_xgen hC hHF ((hH b₀).2 hK) j hg h L hz hzd
  let k := L.chkEmb.comp EE
  have hkM : ∀ x, k (G.chkEmb x) = L.chkEmb (K.chkEmb (f x)) := fun x => congrArg L.chkEmb (hEE x)
  have hEg : EE G.gen = K.gen := EE.eq_of fun u => by
    rw [K.mem_gen]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h3 := K.mem_P hp
      rw [hM] at h3
      obtain ⟨p, -, rfl⟩ := f.mem_map.1 h3
      exact ⟨G.chkEmb p, G.chk_mem_gen.2 ((hG p).2 hp), (hEE p).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hw
      exact ⟨f p, (hG p).1 hp, hEE p⟩
  have hEx : EE (xgen G.gen) = xgen K.gen := by rw [EE.map_xgen, hEg]
  have hxR : xgen K.gen ∈ Rl K.Ext := (hHF.isRGen hB j hg).xgen_mem
  have hxG : xgen G.gen ∈ Rl G.Ext := EE.mem_Rl_iff.1 (hEx ▸ hxR)
  -- the tree `S` accepts the real as well
  have h2 : Accepts (k (G.chkEmb (num (e 4)))) (k (G.chkEmb S)) (k (G.chkEmb κ₁)) (k (xgen G.gen)) (k (G.chkEmb β')) (L.chkEmb z) := by
    obtain ⟨h3, u, hu, h4, h5⟩ := h1
    have hF' : IsFunc (L.chkEmb (K.chkEmb F)) (L.chkEmb (j (ulO κ))) (L.chkEmb (K.chkEmb (f κ₁))) := L.chkEmb.isFunc_iff.2 (K.chkEmb.isFunc_iff.2 hF)
    have h6 := proj_subset_of_map hF' (L.chkEmb.map_tree (K.chkEmb.map_tree hFT)) _ h5
    have h7 : k (xgen G.gen) = L.chkEmb (xgen K.gen) := congrArg L.chkEmb hEx
    refine ⟨h3, u, hu, ?_, ?_⟩
    · rw [hkM, hβ']; exact h4
    · rw [hkM, hkM, hkM, h7, f.map_num, K.chkEmb.map_num, L.chkEmb.map_num]; exact h6
  have hS' : ¬ Clash (G.chkEmb (num (e 4))) (G.chkEmb S) (G.chkEmb κ₁) (G.chkEmb S) (G.chkEmb κ₁) := by
    rwa [G.chkEmb.clash_iff (num_mem_omega _) (.of_ord hκ₁) (.of_ord hκ₁)]
  have hβ : IsOrd β' := f.isOrd_iff.1 (hβ' ▸ i.isOrd_iff.2 (hC.rk.isOrd_app hC.good.ord hC.fn))
  have hA : ∀ m, m ∈ (omega : G.Ext) → (app (L.chkEmb z) (k m) = k ∅ ↔ Acc (G.chkEmb (num (e 4))) (G.chkEmb S) (G.chkEmb κ₁) (xgen G.gen) (G.chkEmb β') m ∅) :=
    fun m hm => k.app_eq_iff_acc (G.chkEmb.mem_omega_iff.2 (num_mem_omega _)) hxG (G.chkEmb.isOrd_iff.2 hβ) (G.chkEmb.isTreeOn hS)
      (.of_ord (G.chkEmb.isOrd_iff.2 hκ₁)) hS' h2 hm
  -- the digit of the accepted real
  have hdig : ∀ y₀ m₀ m, y₀ ∈ Rl Q → m₀ ∈ (omega : Q) → m ∈ (omega : G.Ext) → EE m = j m₀ → tvD (xgen K.gen) (j m₀) = j y₀ →
      (Acc (G.chkEmb (num (e 4))) (G.chkEmb S) (G.chkEmb κ₁) (xgen G.gen) (G.chkEmb β') m ∅ ↔ y₀ ∈ E) := fun y₀ m₀ m hy₀ hm₀ hm hmm ht => by
    have h3 : k m = L.chkEmb (j m₀) := congrArg L.chkEmb hmm
    obtain ⟨b, hb, h4⟩ := hHF.exists_forall_tvD_eq hB j hg hm₀ hy₀ ht
    obtain ⟨b', hb', hbb, h5⟩ := hzd m₀ hm₀
    obtain ⟨d, hd, h6, h7⟩ := hHF.dir b b' hb hb'
    obtain ⟨x, hx⟩ := hB.ne d (hHF.mem d hd)
    rw [← hA m hm, h3, k.map_empty, ← L.chkEmb.map_empty, ← L.chkEmb.map_app, L.chkEmb.eq_iff, ← h5 x (h7 x hx), ← j.map_empty, j.eq_iff, hE x (hbb x (h7 x hx)),
      app_trE_eq_empty_iff hm₀, h4 x (h6 x hx)]
  refine ⟨G, hG, fun y₀ y hy₀ hy => ⟨?_, fun hyE => ?_⟩⟩
  · rintro ⟨m, hm, h3, h4⟩
    obtain ⟨m', hm', rfl⟩ := G.chkEmb.exists_omega hm
    obtain ⟨m₀, hm₀, h5⟩ := i.exists_omega (f.mem_omega_iff.2 hm')
    have h6 : EE (G.chkEmb m') = j m₀ := (hEE m').trans (congrArg K.chkEmb h5)
    refine (hdig y₀ m₀ _ hy₀ hm₀ hm h6 ?_).1 h3
    rw [← h6, ← hEx, ← EE.map_tvD, h4, hEE, hy]; rfl
  · obtain ⟨m₀, hm₀, h3⟩ := hHF.exists_tvD_xgen_eq hB j hg hy₀
    obtain ⟨m', hm', h5⟩ := f.exists_omega (i.mem_omega_iff.2 hm₀)
    have h6 : EE (G.chkEmb m') = j m₀ := (hEE m').trans (congrArg K.chkEmb h5.symm)
    refine ⟨G.chkEmb m', G.chkEmb.mem_omega_iff.2 hm', (hdig y₀ m₀ _ hy₀ hm₀ (G.chkEmb.mem_omega_iff.2 hm') h6 h3).2 hyE, EE.eq_iff.1 ?_⟩
    rw [EE.map_tvD, hEx, h6, h3, hEE, hy]; rfl

end Transfer

/-- **Transfer of a captured set.** Let `Q` and `M` be submodels of the countable model `U` with the same reals, such that `M` has all ordinals of `Q`. If `T` is a good tree of `Q`, and the
ultrapower `ulT κ T` is mapped into a tree `S` of `M` that does not clash with itself, then each set of reals of `Q` that is captured by the lists of `T` belongs to `M`. -/
theorem exists_eq_of_captured {Q M U : Type u} [L.Structure Q] [L.Structure M] [L.Structure U] [IsZF Q] [IsZF M] [IsZF U] [Countable U]
    (i : EndEmb Q U) (f : EndEmb M U) (hR : i (Rl Q) = f (Rl M)) (hO : ∀ β : Q, IsOrd β → ∃ β' : M, f β' = i β) (h : AD Q) (hDC : DC Q)
    {e : Fin 5 → ℕ} {κ T Ξ : Q} (hT : IsGT e κ T Ξ) {S κ₁ : M} (hS : IsTreeOn S κ₁) (hκ₁ : IsOrd κ₁) (hc : ¬ Clash (num (e 4)) S κ₁ S κ₁)
    {F : U} (hF : IsFunc F (i (ulO κ)) (f κ₁)) (hFT : ∀ s t, opair s t ∈ i (ulT κ T) → opair s (cmp F t) ∈ f S)
    {E : Q} (hE : E ⊆ Rl Q) (hcap : Cn Dg fun x => ∃ β, β ∈ dom (app Ξ x) ∧ app (app Ξ x) β = trE E x) : ∃ E' : M, f E' = i E := by
  obtain ⟨c, φ, b₀, hC, hE'⟩ := h.exists_isCodeFn hDC hT hcap
  obtain ⟨β', hβ'⟩ := hO _ (hC.rk.isOrd_app hT.ord hC.fn)
  have hB : i (ptB Q) = f (ptB M) := i.map_ptB_eq f hR
  have h₁ := hC.fam.nonempty
  obtain ⟨p₁, hp₁, hp₁'⟩ := f.mem_map.1 (hB ▸ i.mem_iff.2 hC.mem)
  have h₂ : ∃ b, b ∈ ptB M := ⟨p₁, hp₁⟩
  have hM : i.mapF (famF (ptB Q) h₁) = f.mapF (famF (ptB M) h₂) := by
    have h3 : i (famR (ptB Q)) = f (famR (ptB M)) := by rw [i.map_famR, f.map_famR, hB]
    simp only [EndEmb.mapF, famF, ForcingNotion.mk.injEq]
    exact ⟨hB, h3⟩
  have hmem : ∀ y, y ∈ sep (Rl M) (fun y => ∃ q, q ∈ ptB M ∧ q ⊆ p₁ ∧ CodAt (num (e 4)) S κ₁ β' (ptB M) (famR (ptB M)) q y) ↔
      y ∈ Rl M ∧ ∃ q, q ∈ ptB M ∧ q ⊆ p₁ ∧ CodAt (num (e 4)) S κ₁ β' (ptB M) (famR (ptB M)) q y := fun y => mem_sep
  refine ⟨_, f.eq_of (x := sep (Rl M) fun y => ∃ q, q ∈ ptB M ∧ q ⊆ p₁ ∧ CodAt (num (e 4)) S κ₁ β' (ptB M) (famR (ptB M)) q y) fun u => ⟨fun hu => ?_, ?_⟩⟩
  · obtain ⟨y₀, hy₀, rfl⟩ := i.mem_map.1 hu
    obtain ⟨y, hy, hyy⟩ := f.mem_map.1 (hR ▸ i.mem_iff.2 (hE y₀ hy₀))
    obtain ⟨K, hK⟩ := exists_generic (i.mapF (famF (ptB Q) h₁)) (p := i b₀) (i.mem_iff.2 hC.mem)
    obtain ⟨G, hG, h3⟩ := mem_iff_exists_code i f hC hE' h hS hκ₁ hc hF hFT hβ' rfl hM K hK
    obtain ⟨p, hp, h4⟩ := (exists_code_iff G).1 ((h3 y₀ y (hE y₀ hy₀) hyy.symm).2 hy₀)
    obtain ⟨q, hq, h5, h6⟩ := G.dir hp ((hG p₁).2 (hp₁' ▸ hK))
    exact ⟨y, (hmem y).2 ⟨hy, q, h5.1, (le_famR.1 h6).2.2, h4.mono (famF (ptB M) h₂).isPoset h5⟩, hyy⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy, q, hq, hqp, h3⟩ := (hmem y).1 hy
    obtain ⟨y₀, hy₀, hyy⟩ := i.mem_map.1 (hR ▸ f.mem_iff.2 hy)
    obtain ⟨K, hK⟩ := exists_generic (i.mapF (famF (ptB Q) h₁)) (p := f q) (by rw [hM]; exact f.mem_iff.2 hq)
    have h4 : i b₀ ∈ K := by
      refine K.up hK ?_
      rw [hM, hp₁']
      exact f.le_iff.2 (le_famR.2 ⟨hq, hp₁, hqp⟩)
    obtain ⟨G, hG, h5⟩ := mem_iff_exists_code i f hC hE' h hS hκ₁ hc hF hFT hβ' rfl hM K h4
    have h6 := (h5 y₀ y hy₀ hyy).1 ((exists_code_iff G).2 ⟨q, (hG q).2 hK, h3⟩)
    rw [hyy]; exact i.mem_iff.2 h6

/-- **Transfer of all sets of reals.** If the complement of the projection of the good tree `T` is not Suslin in `Q`, then each set of reals of `Q` belongs to `M`. -/
theorem exists_eq_of_last {Q M U : Type u} [L.Structure Q] [L.Structure M] [L.Structure U] [IsZF Q] [IsZF M] [IsZF U] [Countable U]
    (i : EndEmb Q U) (f : EndEmb M U) (hR : i (Rl Q) = f (Rl M)) (hO : ∀ β : Q, IsOrd β → ∃ β' : M, f β' = i β) (h : AD Q) (hDC : DC Q)
    {e : Fin 5 → ℕ} {κ T : Q} (hT : IsGT e κ T (trS T κ)) (hL : Last κ T) {S κ₁ : M} (hS : IsTreeOn S κ₁) (hκ₁ : IsOrd κ₁) (hc : ¬ Clash (num (e 4)) S κ₁ S κ₁)
    {F : U} (hF : IsFunc F (i (ulO κ)) (f κ₁)) (hFT : ∀ s t, opair s t ∈ i (ulT κ T) → opair s (cmp F t) ∈ f S)
    {E : Q} (hE : E ⊆ Rl Q) : ∃ E' : M, f E' = i E :=
  exists_eq_of_captured i f hR hO h hDC hT hS hκ₁ hc hF hFT hE ((captured_of_not_isSuslin h (hDC _) hT.reg hT.unc hT.tree hL.2 hE).mono fun x hx ⟨β, hβ, h1⟩ => by
    have h2 : app (trS T κ) x = trL T κ x := app_lam hx
    exact ⟨β, by rw [h2]; exact hβ, by rw [h2]; exact h1⟩)

/-- **The sets of reals in an inner model that contains the ultrapower of the tree.** Let `T` be a good tree of `W` such that the complement of its projection is not Suslin. Each inner model with the
same reals and the same ordinals that contains the ultrapower `ulT κ T` contains every set of reals of `W`. -/
theorem EndEmb.exists_eq_of_last {W M : Type u} [L.Structure W] [L.Structure M] [IsZF W] [IsZF M] [Countable W] (f : EndEmb M W) (hR : f (Rl M) = Rl W)
    (hO : ∀ β : W, IsOrd β → ∃ β' : M, f β' = β) (h : AD W) (hDC : DC W) {e : Fin 5 → ℕ} {κ T : W} (hT : IsGT e κ T (trS T κ)) (hL : Last κ T)
    {S κ₁ : M} (hS : f S = ulT κ T) (hκ₁ : f κ₁ = ulO κ) {E : W} (hE : E ⊆ Rl W) : ∃ E' : M, f E' = E := by
  have hO' := isOrd_ulO κ
  have hκ' : IsOrd κ₁ := f.isOrd_iff.1 (hκ₁ ▸ hO')
  have hF : ∀ x, x ∈ ulO κ → app (lam (ulO κ) fun x => x) x = x := fun x hx => app_lam hx
  have hF' : IsFunc (lam (ulO κ) fun x => x) (ulO κ) (ulO κ) := (isFn_lam _).isFunc fun x hx => by rw [hF x hx]; exact hx
  refine SetModel.exists_eq_of_last (EndEmb.id W) f hR.symm hO h hDC hT hL (S := S) (κ₁ := κ₁) (F := lam (ulO κ) fun x => x) ?_ hκ' ?_ (hκ₁ ▸ hF') (fun s t hst => ?_) hE
  · rw [← f.isTreeOn_iff, hS, hκ₁]; exact isTreeOn_ulT hT.tree
  · rw [← f.clash_iff (num_mem_omega _) (.of_ord hκ') (.of_ord hκ'), hS, hκ₁, f.map_num]; exact hT.not_clash_ulT h hDC
  · have h1 : opair s t ∈ ulT κ T := hst
    have h2 := (mem_FinSeq_dom (opair_mem_ulT.1 h1).1.2).2
    have h3 : cmp (lam (ulO κ) fun x => x) t = t := (isFunc_cmp_of h2 hF').ext h2 fun i hi => by rw [app_cmp_of_isFunc h2 hi, hF _ (h2.app_mem hi)]
    rw [h3, hS]; exact h1
end SetModel
