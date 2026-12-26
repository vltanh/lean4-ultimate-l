module

public import UltimateL.Basic.Reflection.ConeBranches

/-!
# Codes of sets of reals at the generic real

Let `T` be a good tree on `ω × κ` in a model `Q`, let `f : ℝ → κ` be constant on degrees, and let `β` be the ordinal of `f` in the ultrapower by the cone measure (`IsCodeFn`). Let `H` be a filter for a
family of sets of reals, such as the family of the pointed trees, that is generic over a larger model `U`, and let `xgen g` be its real.

* `exists_zsq_gen`: the digits of the members `f(x)` of the lists `Ξ x` are decided by `H`, and they give a real `z` of `U`.
* `accepts_xgen`: **in each extension of `U` by `Col(ω, β + 1)` the ultrapower `ulT κ T` accepts `z` at the generic real and `β`.** The branch is built from the approximations `Ap` in the two
  filters.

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
  refine ⟨J.mem_Rl_iff.2 hz, ucd K, ucd_mem K, ordCode_ucd (J.isOrd_iff.2 (j.isOrd_iff.2 hβ)) hK hKs, mem_proj.2 ⟨mem_Rl.1 (tp4_mem ha (J.mem_Rl_iff.2 hgR) (ucd_mem K) (J.mem_Rl_iff.2 hz)), B, hB, fun i hi => ?_⟩⟩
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

end SetModel
