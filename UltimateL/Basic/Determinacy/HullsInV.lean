module

public import UltimateL.Basic.Determinacy.RealizedCopies
public import UltimateL.Basic.SetTheory.BethFixed
public import UltimateL.Basic.SetTheory.Mostowski
public import UltimateL.Basic.SetTheory.ConstructibleCodes

/-!
# Elementary subsets and collapses in the levels of the universe

* `IsTall η`: `η` is a fixed point of the beth function, and `V_η` is closed under sequences of length `ω`. There are arbitrarily large ones
  (`exists_isTall`), `V_η` is a model (`IsTall.isMdl`), and it contains the collapses of its well-founded relations (`IsTall.collW`).
* `exists_hull`: if `D ⊆ T` are closed under sequences of length `ω`, then every sequence `y : ω → T` belongs to an elementary subset `H` of `T` that is
  closed under sequences of length `ω` and is an image of `D`. The map `D → H` is defined by recursion: an element of `D` codes an element of `D`, a
  value of `y`, a witness for a formula, or a sequence.
* `hullP_Vs`: hence the levels of `V` have the property `HullP`.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Lemma 2.8.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### Tall ordinals -/

/-- `η` is a fixed point of the beth function, and `V_η` is closed under sequences of length `ω`. -/
def IsTall (η : V) : Prop := IsBeth η ∧ OmCl (Vs η)

@[defn] protected theorem DP.isTall {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsTall (f c) := by unfold SetModel.IsTall; prove_def

namespace IsTall

variable {η : V} (h : IsTall η)

include h

theorem isLim : IsLim η := h.1.1

theorem omega_mem : omega ∈ η := h.1.2.1

/-- An ordinal that injects into an element of `V_η` is smaller than `η`. -/
theorem mem_of_leC {a α : V} (ha : a ∈ Vs η) (hα : IsOrd α) (h1 : α ≼ᶜ a) : α ∈ η := by
  rcases hα.trichotomy h.isLim.1 with h2 | rfl | h2
  · exact h2
  · exact (h.1.2.2 a ha h1).elim
  · exact (h.1.2.2 a ha ((leC_of_subset (hα.1 _ h2)).trans h1)).elim

end IsTall

/-! ### Elementary subsets -/

section Hull

variable (T g y : V)

open Classical in
/-- The element of `T` that is coded by `x`, when `u` is the function on the transitive closure of `x`. -/
noncomputable def hlVal (x u : V) : V :=
  if pfst x = num 0 then psnd x else if pfst x = num 1 then app y (psnd x) else
    if pfst x = num 2 then app g (sep T fun z => snoc (cmp u (psnd (psnd x))) z ∈ Sat T (pfst (psnd x))) else cmp u (psnd x)

@[defn] protected theorem DT.hlVal {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => hlVal (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  classical
  unfold SetModel.hlVal
  exact DT.ite (by prove_def) (by prove_def) (DT.ite (by prove_def) (by prove_def) (DT.ite (by prove_def) (by prove_def) (by prove_def)))

open Classical in
/-- The value `hlVal`, or `∅` if this is not in `T`. -/
noncomputable def hlStep (x u : V) : V := if hlVal T g y x u ∈ T then hlVal T g y x u else ∅

@[defn] protected theorem DT.hlStep {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => hlStep (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by
  classical
  unfold SetModel.hlStep
  exact DT.ite (by prove_def) (by prove_def) (by prove_def)

/-- The map from codes to the elements of `T`. -/
noncomputable def hl (x : V) : V := recT (hlStep T g y) x

@[defn] protected theorem DT.hl {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => hl (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.hl; prove_def

variable {T g y}

theorem hl_mem (h0 : ∅ ∈ T) (x : V) : hl T g y x ∈ T := by
  rw [hl, recT_eq, hlStep]; split_ifs with h
  · exact h
  · exact h0

theorem hl_of {x w : V} (h : hlVal T g y x (lam (tc x) (hl T g y)) = w) (hw : w ∈ T) : hl T g y x = w := by
  have h1 : hl T g y x = hlStep T g y x (lam (tc x) (hl T g y)) := recT_eq x
  rw [h1, hlStep, h, ite_eq_left hw]

theorem num_ne {i j : ℕ} (h : i ≠ j) : (num i : V) ≠ num j := fun h1 => h (num_inj h1)

theorem hl_zero {x : V} (hx : x ∈ T) : hl T g y (opair (num 0) x) = x := hl_of (by rw [hlVal, pfst_opair, ite_eq_left rfl, psnd_opair]) hx

theorem hl_one {i : V} (hx : app y i ∈ T) : hl T g y (opair (num 1) i) = app y i :=
  hl_of (by rw [hlVal, pfst_opair, ite_eq_right (num_ne (by decide)), ite_eq_left rfl, psnd_opair]) hx

/-- The composition of the map with a sequence of codes. -/
theorem cmp_hl {s k u : V} (hs : IsFn s k) (hu : ∀ i, i ∈ k → app s i ∈ tc u) : cmp (lam (tc u) (hl T g y)) s = lam k fun i => hl T g y (app s i) := by
  rw [cmp, hs.dom_eq]
  exact lam_congr fun i hi => app_lam (hu i hi)

theorem hl_two {c s k w : V} (hs : IsFn s k)
    (hw : app g (sep T fun z => snoc (lam k fun i => hl T g y (app s i)) z ∈ Sat T c) = w) (h1 : w ∈ T) : hl T g y (opair (num 2) (opair c s)) = w := by
  refine hl_of ?_ h1
  rw [hlVal, pfst_opair, ite_eq_right (num_ne (by decide)), ite_eq_right (num_ne (by decide)), ite_eq_left rfl, psnd_opair, psnd_opair, pfst_opair,
    cmp_hl hs fun i hi => tc_mono mem_tc_opair_right _ (mem_tc_of_mem_dom hs hi), hw]

theorem hl_three {s k w : V} (hs : IsFn s k) (hw : lam k (fun i => hl T g y (app s i)) = w) (h1 : w ∈ T) : hl T g y (opair (num 3) s) = w := by
  refine hl_of ?_ h1
  rw [hlVal, pfst_opair, ite_eq_right (num_ne (by decide)), ite_eq_right (num_ne (by decide)), ite_eq_right (num_ne (by decide)), psnd_opair,
    cmp_hl hs fun i hi => tc_mono mem_tc_opair _ (mem_tc_of_mem_dom hs hi), hw]

end Hull

/-- A level `V_ρ` is closed under finite sequences. -/
theorem seq_mem_Vs {ρ k s : V} (hρ : IsLim ρ) (hω : omega ∈ ρ) (hk : k ∈ (omega : V)) (hs : IsFunc s k (Vs ρ)) : s ∈ Vs ρ := by
  refine omega_induction (P := fun k => ∀ s, IsFunc s k (Vs ρ) → s ∈ Vs ρ) (by prove_def) (fun s hs => ?_) (fun k hk ih s hs => ?_) hk s hs
  · rw [show s = ∅ from eq_empty_iff.2 fun p hp => by obtain ⟨a, _, ha, -, -⟩ := mem_prod.1 (hs.1 p hp); exact notMem_empty a ha]
    exact ord_mem_Vs hρ (empty_mem_lim hρ)
  · have h3 := hs.rst fun i hi => mem_succ.2 (.inl hi)
    have h4 := hs.app_mem (mem_succ.2 (.inr rfl))
    have hkρ : k ∈ Vs ρ := ord_mem_Vs hρ (hρ.1.trans hk hω)
    rw [show s = snoc (rst s k) (app s k) from hs.isFn.ext (isFunc_snoc h3 h4).isFn fun i hi => ?_]
    · rw [snoc, h3.isFn.dom_eq]
      exact union_mem_Vs hρ (ih _ h3) (upair_mem_Vs hρ (opair_mem_Vs hρ hkρ h4) (opair_mem_Vs hρ hkρ h4))
    · rcases mem_succ.1 hi with hi | rfl
      · rw [app_snoc_of_mem h3 h4 hi, hs.app_rst (fun i hi => mem_succ.2 (.inl hi)) hi]
      · rw [app_snoc_last h3 h4]

end ZF

section ZFC

variable [IsZFC V]

theorem exists_isTall {α₀ : V} (hα₀ : IsOrd α₀) : ∃ η : V, IsTall η ∧ α₀ ∈ η := by
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  let H : V → V := fun a => lst fun κ : V => ¬ κ ≼ᶜ Vs a
  have hH : ∀ a, IsOrd (H a) ∧ ¬ H a ≼ᶜ Vs a := fun a => by
    obtain ⟨κ, hκ, h⟩ := exists_hartogs (Vs a)
    exact ⟨isOrd_lst _, (lst_spec (V := V) hκ.1 (P := fun κ => ¬ κ ≼ᶜ Vs a) (fun h1 => mem_irrefl κ ((h κ).2 ⟨hκ.1, h1⟩))
      (by prove_def)).2.1⟩
  obtain ⟨l, hl, h1, h2, h3⟩ := exists_closed_stage hω₁.smallCard.1 (hα₀.union isOrd_omega) (G := H) (by prove_def) fun α _ => (hH α).1
  have hα : α₀ ∈ l := hα₀.mem_of_subset_of_mem hl.1 (fun z hz => mem_union.2 (.inl hz)) h1
  have hω : omega ∈ l := isOrd_omega.mem_of_subset_of_mem hl.1 (fun z hz => mem_union.2 (.inr hz)) h1
  refine ⟨l, ⟨⟨hl, hω, fun a ha h => ?_⟩, fun s hs => h3 s (fun p hp => ?_) (hω₁.smallCard.of_countable ?_)⟩, hα⟩
  · obtain ⟨β, hβ, haβ⟩ := mem_Vs'.1 ha
    exact (hH β).2 ((leC_of_subset (hl.1.1 _ (h2 β hβ))).trans (h.trans (leC_of_subset haβ)))
  · obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 (hs.1 p hp)
    exact opair_mem_Vs hl (ord_mem_Vs hl (hl.1.trans hi hω)) hx
  · refine leC_of_surj (F := fun i => opair i (app s i)) (fun p hp => ?_) (by prove_def)
    obtain ⟨i, hi, e⟩ := hs.isFn.mem_iff.1 hp
    exact ⟨i, hi, e.symm⟩

namespace IsTall

variable {η : V} (h : IsTall η)

include h

theorem isMdl : IsMdl (Vs η) := by
  refine ⟨isTrans_Vs h.isLim.1, h.2, fun x hx => ?_⟩
  have hx' := (SetModel.mem_Vs h.isLim.1).1 hx
  -- the supremum of `α + n` is smaller than `η`
  have hO := h.isLim.1.union_mem hx' h.omega_mem
  obtain ⟨F, hF, hF0, hF1⟩ := exists_dc (S := η) (R := fun _ a b => b = succ a) (by prove_def) hO fun _ _ a ha => ⟨_, h.isLim.2.2 a ha, rfl⟩
  have hFV := h.2 F (hF.isFn.isFunc fun i hi => ord_mem_Vs h.isLim (hF.app_mem hi))
  let ζ : V := bigU omega (app F)
  have hζO : IsOrd ζ := isOrd_sUnion fun α hα => by
    obtain ⟨i, hi, rfl⟩ := (mem_repl).1 hα; exact h.isLim.1.mem (hF.app_mem hi)
  have hsub : ∀ {i}, i ∈ (omega : V) → app F i ∈ ζ := fun {i} hi => (mem_bigU).2 ⟨_, succ_mem_omega hi, by rw [hF1 i hi]; exact mem_succ.2 (.inr rfl)⟩
  have hζ : ζ ∈ η := by
    have h1 : rk F ∈ η := (SetModel.mem_Vs h.isLim.1).1 hFV
    refine hζO.mem_of_subset_of_mem h.isLim.1 (fun z hz => ?_) h1
    obtain ⟨i, hi, hz⟩ := (mem_bigU).1 hz
    have h2 : app F i ∈ rk F := by
      have h3 : opair i (app F i) ∈ F := (hF.opair_mem_iff hi).2 rfl
      have h4 := rk_mem h3
      have h5 : rk (upair i (app F i)) ∈ rk (opair i (app F i)) := rk_mem (by simp [opair])
      have h6 : rk (app F i) ∈ rk (upair i (app F i)) := rk_mem (by simp)
      rw [rk_ord (h.isLim.1.mem (hF.app_mem hi))] at h6
      exact (isOrd_rk F).trans ((isOrd_rk _).trans h6 h5) h4
    exact (isOrd_rk F).trans hz h2
  have hlim : IsLim ζ := by
    refine ⟨hζO, ⟨_, hsub empty_mem_omega⟩, fun β hβ => ?_⟩
    obtain ⟨i, hi, hβ⟩ := (mem_bigU).1 hβ
    refine (mem_bigU).2 ⟨_, succ_mem_omega hi, ?_⟩
    rw [hF1 i hi]
    have hα := h.isLim.1.mem (hF.app_mem hi)
    exact ((hα.mem hβ).succ.mem_succ_iff hα).2 fun z hz => (mem_succ.1 hz).elim (fun h1 => hα.trans h1 hβ) fun h1 => h1 ▸ hβ
  have h0 := hsub empty_mem_omega
  rw [hF0] at h0
  have h2 : rk x ∈ ζ := (isOrd_rk x).mem_of_subset_of_mem hζO (fun z hz => mem_union.2 (.inl hz)) h0
  have h3 : omega ∈ ζ := isOrd_omega.mem_of_subset_of_mem hζO (fun z hz => mem_union.2 (.inr hz)) h0
  exact ⟨Vs ζ, isLvl_Vs h.isLim hlim h3 hζ, (SetModel.mem_Vs hζO).2 h2⟩

theorem collW : CollW (Vs η) := fun d hd r hr hwf => by
  have hl := h.isLim
  obtain ⟨c, hc⟩ := exists_collapse (S := d) (R := fun y x => opair y x ∈ r) (by prove_def) fun B hB ⟨x, hx⟩ =>
    hwf B (isTrans_mem_Vs hl hB hd) hB ⟨x, hx, hx⟩
  -- the ranks of the values form an ordinal that injects into `d`
  let A : V := repl d fun x => rk (app c x)
  have h1 : ∀ w x, x ∈ d → app c x = w → rk w ⊆ A := fun w => by
    refine mem_induction (P := fun w => ∀ x, x ∈ d → app c x = w → rk w ⊆ A) (by prove_def) (fun w ih x hx e α hα => ?_) w
    obtain ⟨z, hz, hα⟩ := mem_rk.1 hα
    obtain ⟨y, hy, -, rfl⟩ := (hc x hx z).1 (e ▸ hz)
    rcases mem_succ.1 hα with hα | rfl
    · exact ih _ hz y hy rfl α hα
    · exact (mem_repl).2 ⟨y, hy, rfl⟩
  have hA : IsOrd A := by
    refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩ <;> obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hy
    · exact h1 _ x hx rfl z hz
    · exact (isOrd_rk _).1
  have hAη := h.mem_of_leC hd hA (repl_leC d)
  have h2 : ∀ x, x ∈ d → app c x ∈ Vs A := fun x hx => (SetModel.mem_Vs hA).2 ((mem_repl).2 ⟨x, hx, rfl⟩)
  refine ⟨lam d (app c), isTrans_mem_Vs hl ((isFn_lam d).isFunc fun x hx => by rw [app_lam hx]; exact h2 x hx).1 (prod_mem_Vs hl hd (Vs_mem_Vs hl hAη)),
    isFn_lam d, fun x hx => ⟨fun y hy hyx => ?_, fun z _ hz => ?_⟩⟩
  · rw [app_lam hx, app_lam hy]; exact (hc x hx _).2 ⟨y, hy, hyx, rfl⟩
  · rw [app_lam hx] at hz
    obtain ⟨y, hy, hyx, rfl⟩ := (hc x hx z).1 hz
    exact ⟨y, hy, hyx, by rw [app_lam hy]⟩

end IsTall

section Hull

variable (T g y : V)

variable {T g y}

/-- **Elementary subsets that are closed under sequences of length `ω`.** -/
theorem exists_hull {T D y : V} (hDT : D ⊆ T) (hT : OmCl T) (hD : OmCl D) (hW : Vs omega ⊆ D) (hp : ∀ a, a ∈ D → ∀ b, b ∈ D → opair a b ∈ D)
    (hf : ∀ k, k ∈ (omega : V) → ∀ s, IsFunc s k D → s ∈ D) (hy : IsFunc y omega T) :
    ∃ H e, H ⊆ T ∧ OmCl H ∧ ImgW omega T D H e y ∧ TvW omega (Vs omega) T (FinSeq T) (SatF T) H := by
  obtain ⟨g, hg⟩ := exists_choice T
  have hn : ∀ i : ℕ, (num i : V) ∈ D := fun i => hW _ (omega_subset_Vs (num_mem_omega i))
  have h0 : (∅ : V) ∈ T := hDT _ (hW _ (omega_subset_Vs empty_mem_omega))
  let e : V := lam D (hl T g y)
  let H : V := repl D (hl T g y)
  have hH : ∀ {x}, x ∈ D → hl T g y x ∈ H := fun hx => mem_repl_of_mem hx
  have hHT : H ⊆ T := fun x hx => by obtain ⟨a, -, rfl⟩ := (mem_repl).1 hx; exact hl_mem h0 a
  -- every sequence of elements of `H` is the image of a sequence of codes
  have hcod : ∀ {s k : V}, IsFunc s k H → ∃ t, IsFunc t k D ∧ s = lam k fun i => hl T g y (app t i) := fun {s k} hs => by
    obtain ⟨t, ht, ht'⟩ := exists_fn (R := fun i a => a ∈ D ∧ app s i = hl T g y a) k fun i hi => (mem_repl).1 (hs.app_mem hi)
    exact ⟨t, ht.isFunc fun i hi => (ht' i hi).1, hs.isFn.ext (isFn_lam _) fun i hi => by rw [app_lam hi]; exact (ht' i hi).2⟩
  refine ⟨H, e, hHT, fun s hs => ?_, ⟨(isFn_lam D).isFunc fun x hx => by rw [app_lam hx]; exact hH hx, fun h hh => ?_, fun x hx => ?_, fun i hi => ?_, hHT⟩,
    fun c hc s _ ⟨k, hk, hs⟩ ⟨x, hx, t, ht, h1, h2⟩ => ?_⟩
  · obtain ⟨t, ht, e⟩ := hcod hs
    exact hl_three ht.isFn e.symm (hT s (hs.isFn.isFunc fun i hi => hHT _ (hs.app_mem hi))) ▸ hH (hp _ (hn 3) _ (hD t ht))
  · obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hh
    exact ⟨a, ha, by rw [app_lam ha]⟩
  · exact hl_zero (g := g) (y := y) (hDT x hx) ▸ hH (hp _ (hn 0) _ hx)
  · exact ⟨_, hH (hp _ (hn 1) _ (hW _ (omega_subset_Vs hi))), hl_one (hy.app_mem hi)⟩
  · obtain ⟨a, ha, e⟩ := hcod hs
    have hsT : s ∈ FinSeq T := mem_FinSeq.2 ⟨k, hk, hs.isFn.isFunc fun i hi => hHT _ (hs.app_mem hi)⟩
    rw [app_SatF hc, (snocW_iff hsT).1 h1] at h2
    let S : V := sep T fun z => snoc s z ∈ Sat T c
    have h3 : app g S ∈ S := hg S (fun z hz => ((mem_sep).1 hz).1) (nonempty_iff.2 ⟨x, (mem_sep).2 ⟨hx, h2⟩⟩)
    obtain ⟨h4, h5⟩ := (mem_sep).1 h3
    have h6 : hl T g y (opair (num 2) (opair c a)) = app g S := hl_two ha.isFn (by rw [← e]) h4
    exact ⟨app g S, h6 ▸ hH (hp _ (hn 2) _ (hp _ (hW _ hc) _ (hf k hk a ha))), _, snoc_mem_FinSeq hsT h4, (snocW_iff hsT).2 rfl, by rwa [app_SatF hc]⟩

end Hull

/-- **The levels of `V` contain the elementary subsets of smaller levels that are generated by a level.** -/
theorem hullP_Vs {Θ θ η ρ : V} (hΘ : IsLim Θ) (hθ : IsLim θ) (hθΘ : θ ∈ Θ) (hη : IsLim η) (hηθ : η ∈ θ) (hη' : OmCl (Vs η)) (hρ : IsLim ρ) (hω : omega ∈ ρ)
    (hρη : ρ ⊆ η) (hρη' : ρ ∈ θ) (hρ' : OmCl (Vs ρ)) : HullP (Vs Θ) (Vs η) (Vs ρ) (Vs θ) := by
  have hωθ : omega ∈ θ := hθ.1.trans hω hρη'
  have hTθ := Vs_mem_Vs hθ hηθ
  have hDθ := Vs_mem_Vs hθ hρη'
  refine ⟨isLvl_Vs hΘ hθ hωθ hθΘ, hTθ, hDθ, fun y _ hy => ?_⟩
  obtain ⟨H, e, hHT, h1, h2, h3⟩ := exists_hull (Vs_mono hρ.1 hη.1 hρη) hη' hρ' (Vs_mono isOrd_omega hρ.1 (hρ.1.1 _ hω)) (fun a ha b hb => opair_mem_Vs hρ ha hb)
    (fun k hk s hs => seq_mem_Vs hρ hω hk hs) hy
  exact ⟨H, isTrans_mem_Vs hθ hHT hTθ, e, isTrans_mem_Vs hθ (fun p hp => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h2.1.1 p hp); exact opair_mem_prod.2 ⟨ha, hHT _ hb⟩) (prod_mem_Vs hθ hDθ hTθ), h2, fun s _ hs => h1 s hs, h3⟩

end ZFC

end SetModel
