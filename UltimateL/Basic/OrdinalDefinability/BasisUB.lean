module

public import UltimateL.Basic.Determinacy.PartitionMeasures
public import UltimateL.Basic.Determinacy.Systems
public import UltimateL.Basic.OrdinalDefinability.BasisDefs
public import UltimateL.Basic.OrdinalDefinability.HODL
public import UltimateL.Basic.UniversallyBaire.HomogeneousTrees
public import UltimateL.Basic.UniversallyBaire.SuslinSets

/-!
# Homogeneous trees in `HOD`

Let `W` be a model of ZF, and `H` a transitive inner model of ZFC.

* `IsPC.isInacc_of_endEmb`, `IsPC.isInacc_hod`: a partition cardinal of `W` is inaccessible in `H`.
* `EndEmb.isHomSys`: let `N` be a system on all finite sequences of numbers, whose measures are closed under intersections of fewer than `δ` sets, and let `S` be a tree with sections in these
  measures such that the reals in its projection are in the set of the system. If `S` and the traces of the measures of `N` on `H` are in `H`, then `H` satisfies that `S` is `δ`-homogeneous.
* `isHomSys_hod`: this holds for `HOD` if `S` and `N` are ordinal definable. `hasBP_hod`: then the preimages of the complement of the projection of `S` under continuous functions have the
  property of Baire in `HOD`, for the spaces in `V_δ`.

## References

* G. Goldberg, D. Hathaway, *On `(Σ²₁)^{uB}` absoluteness between V and HOD*, arXiv:2505.01393, Section 9.
* P. B. Larson, *Extensions of the axiom of determinacy*, 2023.
-/

@[expose] public section

namespace SetModel

universe u

/-! ### Partition cardinals in an inner model -/

section Inner

variable {H W : Type u} [L.Structure H] [L.Structure W] [IsZFC H] [IsZF W] (e : EndEmb H W)

/-- **A partition cardinal is inaccessible in every inner model of ZFC.** -/
theorem IsPC.isInacc_of_endEmb {δ : H} (hδ : IsPC (e δ)) : IsInacc δ := by
  refine ⟨⟨e.isLim_iff.1 hδ.1.1, fun α hα f hf => ?_⟩, e.mem_iff.1 (by rw [e.map_omega]; exact hδ.2.1), fun α hα => ?_⟩
  · obtain ⟨β, hβ, h1⟩ := hδ.1.2 (e α) (e.mem_iff.2 hα) (e f) (e.isFunc_iff.2 hf)
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    exact ⟨β, hβ', fun ξ hξ => e.mem_iff.1 (by rw [e.map_app]; exact h1 _ (e.mem_iff.2 hξ))⟩
  · obtain ⟨c, hc, h2, h3⟩ := exists_card (power α)
    rcases hc.1.mem_or_subset (e.isOrd_iff.1 hδ.1.1.1) with h5 | h5
    · exact ⟨c, h5, h2⟩
    · refine (hδ.not_leC_power (e.mem_iff.2 hα) ((e.leC ((leC_of_subset h5).trans h3)).trans (leC_of_subset fun x hx => ?_))).elim
      obtain ⟨y, hy, rfl⟩ := e.mem_map.1 hx
      exact mem_power.2 (e.subset_iff.2 (mem_power.1 hy))

/-! ### Homogeneous trees in an inner model -/

/-- A set of the inner model that is a tree in the larger model is a tree in the inner model. -/
theorem IsTreeOn.of_endEmb {T Y : H} (h : IsTreeOn (e T) (e Y)) : IsTreeOn T Y := by
  refine ⟨fun z hz => ?_, fun s t n h1 hn => ?_⟩
  · obtain ⟨n, hn, s, t, hs, ht, h1⟩ := h.1 _ (e.mem_iff.2 hz)
    obtain ⟨s, t, rfl, rfl, rfl⟩ := e.opair_eq h1
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    exact ⟨n, hn', s, t, e.isFunc_iff.1 (by rwa [e.map_omega]), e.isFunc_iff.1 ht, rfl⟩
  · have h2 := h.2 (e s) (e t) (e n) (by rw [← e.map_opair]; exact e.mem_iff.2 h1) (e.mem_omega_iff.2 hn)
    rwa [← e.map_rst, ← e.map_rst, ← e.map_opair, e.mem_iff] at h2

/-- **The restriction of a complete system with a tree to an inner model.** -/
theorem EndEmb.isHomSys {δ ρ S μ : H} {N : W} (hδ : IsPC (e δ)) (hN : IsSys (e ρ) N) (hd : dom N = FinSeq omega)
    (hc : ∀ s, s ∈ FinSeq (omega : W) → ∀ I F, SizeLt I (e δ) → (∀ i, i ∈ I → app F i ∈ app N s) → sep (FinSeq (e ρ)) (fun a => ∀ i, i ∈ I → a ∈ app F i) ∈ app N s)
    (hS : IsTreeOn S ρ) (hl : ∀ s, s ∈ FinSeq (omega : W) → sep (FinSeq (e ρ)) (fun a => opair s a ∈ e S) ∈ app N s) (hSS : proj (e S) (e ρ) ⊆ SS N)
    (hμ : ∀ s, s ∈ FinSeq (omega : H) → ∀ X, X ∈ app μ s ↔ e X ∈ app N (e s)) : IsHomSys δ (FinSeq ρ) omega ρ S μ := by
  have hi := hδ.isInacc_of_endEmb e
  have hs : ∀ {s}, s ∈ FinSeq (omega : H) → e s ∈ FinSeq (omega : W) := fun h => by rw [← e.map_omega, ← e.map_FinSeq]; exact e.mem_iff.2 h
  have hu : ∀ {s}, s ∈ FinSeq (omega : H) → IsUltOn (FinSeq (e ρ)) (app N (e s)) := fun h => (hN.ult _ (by rw [hd]; exact hs h)).1
  have hsub : ∀ {X}, e X ⊆ FinSeq (e ρ) ↔ X ⊆ FinSeq ρ := by intro X; rw [← e.map_FinSeq, e.subset_iff]
  have hsep : ∀ {P : H → Prop} {P' : W → Prop}, (DP fun c : Fin 1 → H => P (c 0)) → (DP fun c : Fin 1 → W => P' (c 0)) → (∀ w, w ∈ FinSeq ρ → (P' (e w) ↔ P w)) →
      e (sep (FinSeq ρ) P) = sep (FinSeq (e ρ)) P' := fun hP hP' h => e.eq_of fun u => by
    rw [mem_sep hP', ← e.map_FinSeq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨w, hw, rfl⟩ := e.mem_map.1 h1
      exact ⟨w, (mem_sep hP).2 ⟨hw, (h w hw).1 h2⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_sep hP).1 hw
      exact ⟨e.mem_iff.2 h1, (h w h1).2 h2⟩
  have hsize : ∀ {I}, I ∈ Vs δ → SizeLt (e I) (e δ) := fun hI => let ⟨α, hα, h⟩ := hi.sizeLt_of_mem hI; ⟨e α, e.mem_iff.2 hα, e.leC h⟩
  refine ⟨fun s u h => ?_, hS.2, fun s hsF => ⟨fun Z hZ => ?_, fun Z Z' hZ hZZ' hZ' => ?_, fun I F hI hF => ?_, fun I F hI hF hU => ?_⟩, fun s hsF => ?_, fun s hsF k hk X hX => ?_,
    fun x hx hb B hB => ?_⟩
  · obtain ⟨n, hn, h1, h2⟩ := hS.exists_of_mem h
    exact ⟨n, hn, h1, h2⟩
  · exact hsub.1 ((hu hsF).sub _ ((hμ s hsF Z).1 hZ))
  · exact (hμ s hsF Z').2 ((hu hsF).up _ _ ((hμ s hsF Z).1 hZ) (e.subset_iff.2 hZZ') (hsub.2 hZ'))
  · rw [hμ s hsF, hsep (P' := fun a => ∀ i, i ∈ e I → a ∈ app (e F) i) (by prove_def) (by prove_def) fun w _ => by
      rw [e.forall_mem]; simp only [← e.map_app, e.mem_iff]]
    refine hc _ (hs hsF) _ _ (hsize hI) (e.forall_mem.2 fun i hi => ?_)
    rw [← e.map_app]; exact (hμ s hsF _).1 (hF i hi)
  · by_contra hcon
    push Not at hcon
    have h1 := hc _ (hs hsF) (e I) (lam (e I) fun i => FinSeq (e ρ) \ app (e F) i) (hsize hI) (e.forall_mem.2 fun i hi => by
      rw [app_lam (e.mem_iff.2 hi), ← e.map_app]
      exact ((hu hsF).dich _ (hsub.2 (hF i hi))).resolve_left fun h2 => hcon i hi ((hμ s hsF _).2 h2))
    obtain ⟨a, ha⟩ := (hu hsF).nonempty ((hu hsF).inter _ _ h1 ((hμ s hsF _).1 hU))
    obtain ⟨h2, h3⟩ := mem_inter.1 ha
    obtain ⟨w, hw, rfl⟩ := e.mem_map.1 h3
    obtain ⟨-, i, hi, h4⟩ := (mem_sep).1 hw
    have h5 := ((mem_sep).1 h2).2 (e i) (e.mem_iff.2 hi)
    rw [app_lam (e.mem_iff.2 hi), mem_sdiff, ← e.map_app, e.mem_iff] at h5
    exact h5.2 h4
  · rw [hμ s hsF, hsep (P' := fun a => opair (e s) a ∈ e S) (by prove_def) (by prove_def) fun w _ => by rw [← e.map_opair, e.mem_iff]]
    exact hl _ (hs hsF)
  · have h1 := (rst_mem_FinSeq hsF (mem_succ.2 (.inl hk))).1
    rw [hμ s hsF, hsep (P' := fun a => rst a (e k) ∈ e X) (by prove_def) (by prove_def) fun w _ => by rw [← e.map_rst, e.mem_iff]]
    refine hN.coh _ (by rw [hd]; exact hs hsF) (e k) (by rw [← e.map_dom]; exact e.mem_iff.2 hk) _ ?_
    rw [← e.map_rst]; exact (hμ _ h1 X).1 hX
  · -- the thread in `W` is a branch of a tree in `H`
    have hx' : e x ∈ SS N := hSS _ ((e.mem_proj_iff hS).2 (mem_proj.2 ⟨hx, hb⟩))
    have hr : ∀ {k}, k ∈ (omega : H) → rst x k ∈ FinSeq (omega : H) := fun hk => mem_FinSeq.2 ⟨_, hk, hx.rst (mem_omega_subset hk)⟩
    obtain ⟨t, ht, h1⟩ := (hN.mem_SS_iff.1 hx').2.2 (e B) (fun m hm => by
      obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
      rw [← e.map_app, ← e.map_rst, ← hμ _ (hr hm')]
      have h2 := hB m hm'
      rwa [app_lam hm'] at h2)
    have hC : DP fun c : Fin 3 → H => (fun k _ u => u ∈ app B (succ k)) (c 0) (c 1) (c 2) := by prove_def
    have h2 : e x ∈ proj (e (iniTree ρ fun k _ u => u ∈ app B (succ k))) (e ρ) := (e.mem_proj_iniTree_iff hC).2 ⟨e.isReal_iff.2 hx, t, ht, fun k s u hk _ _ _ h3 => by
      have h4 := h1 (e (succ k)) (e.mem_omega_iff.2 (succ_mem_omega hk))
      rwa [← h3, ← e.map_app, e.mem_iff] at h4⟩
    obtain ⟨-, y, hy, h3⟩ := (SetModel.mem_proj_iniTree_iff hC).1 ((e.mem_proj_iff (isTreeOn_iniTree hC)).1 h2)
    refine ⟨y, hy.isFn, succ ∅, succ_mem_omega empty_mem_omega, fun k hk hk1 => ?_⟩
    rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
    · exact (notMem_empty _ (hk1 _ (mem_succ.2 (.inr rfl)))).elim
    · exact h3 j hj

end Inner

/-! ### Homogeneous trees in `HOD` -/

section HOD

variable {W : Type u} [L.Structure W] [IsZF W] {P δ ρ N S : W}

/-- A finite sequence of elements of the class is in the class. -/
theorem HD.of_mem_FinSeq {M s : W} (hM : ∀ x, x ∈ M → HD P x) (hs : s ∈ FinSeq M) : HD P s := .of_subset (.of_mem_FinSeq (fun x hx => (hM x hx).isOD) hs) fun u hu => by
  obtain ⟨n, hn, h1⟩ := mem_FinSeq.1 hs
  obtain ⟨k, x, hk, hx, rfl⟩ := mem_prod.1 (h1.1 u hu)
  exact (HD.ord (isOrd_of_mem_omega (mem_omega_subset hn k hk))).opair (hM x hx)

/-- **A partition cardinal is inaccessible in `HOD`.** -/
theorem IsPC.isInacc_hod {δ : HM P} (hδ : IsPC (δ : W)) : IsInacc δ := IsPC.isInacc_of_endEmb (HM.emb P) hδ

/-- An ordinal definable tree on an ordinal is in `HOD`. -/
theorem IsTreeOn.hD (hρ : IsOrd ρ) (hS : IsTreeOn S ρ) (h : IsOD P S) : HD P S := .of_subset h fun u hu => by
  obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := hS.1 u hu
  exact (HD.of_mem_FinSeq (fun x hx => .ord (isOrd_of_mem_omega hx)) (mem_FinSeq.2 ⟨n, hn, hs⟩)).opair
    (.of_mem_FinSeq (fun x hx => .ord (hρ.mem hx)) (mem_FinSeq.2 ⟨n, hn, ht⟩))

/-- The traces on `HOD` of the values of an ordinal definable function on finite sequences of numbers form an element of `HOD`. -/
theorem HD.traces (hN : IsOD P N) : HD P (lam (FinSeq omega) fun s => sep (app N s) (HD P)) := by
  refine .of_subset (IsOD.op₂ (F := fun _ P N => lam (FinSeq SetModel.omega) fun s => SetModel.sep (SetModel.app N s) (HD P)) (by prove_up) (.self P) hN) fun u hu => ?_
  obtain ⟨s, hs, rfl⟩ := (mem_lam).1 hu
  have h1 : HD P s := .of_mem_FinSeq (fun x hx => .ord (isOrd_of_mem_omega hx)) hs
  exact h1.opair (.sep (hN.app h1.isOD))

/-- **Homogeneous trees in `HOD`.** Let `δ` be a partition cardinal, `N` an ordinal definable system on all finite sequences of numbers whose measures are closed under intersections of fewer than
`δ` sets, and `S` an ordinal definable tree with sections in these measures such that the reals in its projection are in the set of the system. Then `S` is a `δ`-homogeneous tree in `HOD`. -/
theorem isHomSys_hod {δ ρ : HM P} (hδ : IsPC (δ : W)) (hρ : IsOrd (ρ : W)) (hN : IsSys (ρ : W) N) (hd : dom N = FinSeq omega)
    (hc : ∀ s, s ∈ FinSeq (omega : W) → ∀ I F, SizeLt I (δ : W) → (∀ i, i ∈ I → app F i ∈ app N s) → sep (FinSeq (ρ : W)) (fun a => ∀ i, i ∈ I → a ∈ app F i) ∈ app N s)
    (hS : IsTreeOn S (ρ : W)) (hl : ∀ s, s ∈ FinSeq (omega : W) → sep (FinSeq (ρ : W)) (fun a => opair s a ∈ S) ∈ app N s) (hSS : proj S (ρ : W) ⊆ SS N)
    (hNo : IsOD P N) (hSo : IsOD P S) : ∃ S' μ : HM P, (S' : W) = S ∧ IsTreeOn S' ρ ∧ IsHomSys δ (FinSeq ρ) omega ρ S' μ := by
  let e := HM.emb P
  have hS' : IsTreeOn (⟨S, hS.hD hρ hSo⟩ : HM P) ρ := .of_endEmb e hS
  refine ⟨⟨S, hS.hD hρ hSo⟩, ⟨_, HD.traces hNo⟩, rfl, hS', EndEmb.isHomSys e hδ hN hd hc hS' hl hSS fun s hs X => ?_⟩
  have h1 : e s ∈ FinSeq (omega : W) := by rw [← e.map_omega, ← e.map_FinSeq]; exact e.mem_iff.2 hs
  rw [← e.mem_iff, e.map_app]
  change (X : W) ∈ app (lam (FinSeq omega) fun s => sep (app N s) (HD P)) (e s) ↔ _
  rw [app_lam h1, mem_sep]
  exact and_iff_left X.2

open OpenForcing in
/-- **The property of Baire in `HOD`.** Let `δ`, `N`, `S` be as in `isHomSys_hod`, and let `E` be the complement of the projection of `S`. In `HOD`, the preimages of `E ∩ HOD` under continuous
functions from the spaces in `V_δ` have the property of Baire. -/
theorem hasBP_hod [Countable W] {E : W} {δ ρ : HM P} (hδ : IsPC (δ : W)) (hρ : IsOrd (ρ : W)) (hN : IsSys (ρ : W) N) (hd : dom N = FinSeq omega)
    (hc : ∀ s, s ∈ FinSeq (omega : W) → ∀ I F, SizeLt I (δ : W) → (∀ i, i ∈ I → app F i ∈ app N s) → sep (FinSeq (ρ : W)) (fun a => ∀ i, i ∈ I → a ∈ app F i) ∈ app N s)
    (hS : IsTreeOn S (ρ : W)) (hl : ∀ s, s ∈ FinSeq (omega : W) → sep (FinSeq (ρ : W)) (fun a => opair s a ∈ S) ∈ app N s) (hSS : proj S (ρ : W) ⊆ SS N)
    (hNo : IsOD P N) (hSo : IsOD P S) (hE : E ⊆ Rl W) (hES : proj S (ρ : W) = Rl W \ E) {a X τ f : HM P} (ha : ∀ y : HM P, y ∈ a ↔ (y : W) ∈ E) (hτ : τ ∈ Vs δ)
    (hX : IsTop X τ) (hf : IsContR X τ f) : HasBP X τ (pre X f a) := by
  by_cases h0 : ∃ x, x ∈ X
  swap
  · exact hasBP_of_empty hX h0
  let e := HM.emb P
  obtain ⟨S', μ, h1, hS', h2⟩ := isHomSys_hod hδ hρ hN hd hc hS hl hSS hNo hSo
  have hi := hδ.isInacc_hod
  obtain ⟨T₀, T₁, α, h3⟩ := h2.isCompl hi.1.1 hi.2.1 (ℙ := opF hX h0) (isTrans_mem_Vs hi.1.1 (fun U hU => (mem_opP.1 hU).1) hτ) (e.isOrd_iff.1 hρ)
  have h4 : Rl (HM P) \ proj S' ρ = a := SetModel.ext fun y => by
    rw [mem_sdiff, ha, ← e.mem_Rl_iff, ← e.mem_proj_iff hS', show e S' = S from h1, show e ρ = (ρ : W) from rfl, hES, mem_sdiff]
    exact ⟨fun h => by_contra fun h' => h.2 ⟨h.1, h'⟩, fun h => ⟨hE _ h, fun h' => h'.2 h⟩⟩
  exact h4 ▸ h3.symm.hasBP hf

end HOD

end SetModel
