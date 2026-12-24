module

public import UltimateL.Basic.Forcing.GenericExtension
public import UltimateL.Basic.Forcing.NameRank
public import UltimateL.Basic.SetTheory.BethFixed
public import UltimateL.Basic.SetTheory.Uniform

/-!
# Beth fixed points in generic extensions

A forcing notion `ℙ ∈ V_l` preserves the beth fixed point `l`, when `V_l` is closed under the sets of names `nmL ℙ α`
(`Generic.isBeth_chk`). There are arbitrarily large such `l` (`exists_isBeth_nmL`).

`segEquiv` is the isomorphism of two rank-initial segments that have the same image in a third model.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

/-- There are arbitrarily large beth fixed points `l` such that `V_l` has names for its sets of names. -/
theorem exists_isBeth_nmL (P T : V) : ∃ l : V, IsBeth l ∧ T ∈ Vs l ∧ ∀ α, α ∈ l → nmL P α ∈ Vs l := by
  obtain ⟨l, hl, h1, h2⟩ := exists_isBeth (isOrd_rk T) (G := fun α => rk (nmL P α)) (by prove_def) fun α _ => isOrd_rk _
  exact ⟨l, hl, (mem_Vs hl.1.1).2 h1, fun α hα => (mem_Vs hl.1.1).2 (h2 α hα)⟩

section Segments

variable {A B : Type u} {U : Type*} [L.Structure A] [L.Structure B] [L.Structure U] [IsZF A] [IsZF B]

/-- Two rank-initial segments with the same image in a third model are isomorphic. -/
theorem exists_segEquiv (a : EndEmb A U) (b : EndEmb B U) {α : A} {β : B} (h1 : ∀ x, x ∈ Vs α → ∃ y, y ∈ Vs β ∧ b y = a x)
    (h2 : ∀ y, y ∈ Vs β → ∃ x, x ∈ Vs α ∧ a x = b y) : ∃ t : seg α ≃[L] seg β, ∀ x, b (t x) = a x := by
  choose f hf hf' using h1
  let F : seg α → seg β := fun x => ⟨f x x.2, hf x x.2⟩
  have hF : ∀ x, b (F x) = a x := fun x => hf' x x.2
  have hbij : Function.Bijective F := ⟨fun x y h => Subtype.ext (a.inj (by rw [← hF x, ← hF y, h])), fun y => by
    obtain ⟨x, hx, h⟩ := h2 y y.2
    exact ⟨⟨x, hx⟩, Subtype.ext (b.inj (by rw [hF]; exact h))⟩⟩
  have h3 : ∀ x y, F x ∈ F y ↔ x ∈ y := fun x y => by
    have h4 : ((F x : B) ∈ (F y : B)) ↔ ((x : A) ∈ (y : A)) := by rw [← b.mem_iff, hF, hF, a.mem_iff]
    exact (coe_mem_coe (x := F x) (y := F y)).symm.trans (h4.trans coe_mem_coe)
  let t : seg α ≃[L] seg β := equivOfMem (Equiv.ofBijective F hbij) h3
  exact ⟨t, hF⟩

end Segments

end ZF

section ZFC

variable [IsZFC V]

namespace Generic

variable {ℙ : ForcingNotion V}

/-- Forcing with `ℙ ∈ V_l` preserves the beth fixed point `l`. An injection of `l` in an element of `V[G]_l` would give, in the
ground model, an injection of `l` in a set of pairs of a name and a condition. -/
theorem isBeth_chk [Countable V] (G : Generic ℙ) {l : V} (hl : IsBeth l) (hP : ℙ.P ∈ Vs l)
    (hN : ∀ α, α ∈ l → nmL ℙ.P α ∈ Vs l) : IsBeth (G.chkEmb l) := by
  let i := G.chkEmb
  refine ⟨i.isLim_iff.2 hl.1, by rw [← i.map_omega]; exact i.mem_iff.2 hl.2.1, fun a ha ⟨f, hf⟩ => ?_⟩
  obtain ⟨β', hβ', haβ⟩ := mem_Vs'.1 ha
  obtain ⟨β, hβ, rfl⟩ := i.mem_map.1 hβ'
  obtain ⟨fn, rfl⟩ := G.val_surjective f
  obtain ⟨an, rfl⟩ := G.val_surjective a
  obtain ⟨χ, hχ⟩ : UP.{u} fun A (c : Fin 3 → A) => app (c 0) (c 1) = c 2 := by prove_up
  obtain ⟨ψ, hψ⟩ : UP.{u} fun A (c : Fin 3 → A) => IsInj (c 0) (c 1) (c 2) := by
    unfold IsInj IsFunc app ran prod opair; prove_up
  have hv : ∀ (H : Generic ℙ) (a b c : V), (fun j => H.val ((![a, b, c] : Fin 3 → V) j)) = ![H.val a, H.val b, H.val c] :=
    fun H a b c => by funext j; fin_cases j <;> rfl
  -- a condition that forces the injection
  obtain ⟨p₀, hp₀, h0⟩ := (G.realize_iff ψ ![fn, chk l, an]).1 (by rw [hv]; exact (hψ ⟨G.Ext⟩ ![_, _, _]).1 hf)
  let Q : V → V → V → Prop := fun ξ c p => Le ℙ.P ℙ.R p p₀ ∧ Forces ℙ.P ℙ.R χ p ![fn, chk ξ, c]
  have hQ : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) := fun hf hg hh =>
    DP.and (by prove_def) (DP.forces χ (.const _) (.const _) hh fun j => by
      fin_cases j
      · exact .const _
      · exact DT.chk hf
      · exact hg)
  have huniq : ∀ ξ ξ' c p, ξ ∈ l → ξ' ∈ l → Q ξ c p → Q ξ' c p → ξ = ξ' := fun ξ ξ' c p hξ hξ' ⟨h1, h2⟩ ⟨_, h3⟩ => by
    obtain ⟨H, hH⟩ := exists_generic ℙ h1.1
    have h4 : ∀ {ξ}, Forces ℙ.P ℙ.R χ p ![fn, chk ξ, c] → app (H.val fn) (H.chkEmb ξ) = H.val c := fun {ξ} h =>
      (hχ ⟨H.Ext⟩ ![_, _, _]).2 (by
        have := (H.realize_iff χ ![fn, chk ξ, c]).2 ⟨p, hH, h⟩
        rwa [hv] at this)
    have h5 : IsInj (H.val fn) (H.chkEmb l) (H.val an) := (hψ ⟨H.Ext⟩ ![_, _, _]).2 (by
      have := (H.realize_iff ψ ![fn, chk l, an]).2 ⟨p₀, H.up hH h1, h0⟩
      rwa [hv] at this)
    exact H.chkEmb.inj (h5.2 _ _ (H.chkEmb.mem_iff.2 hξ) (H.chkEmb.mem_iff.2 hξ') ((h4 h2).trans (h4 h3).symm))
  refine hl.2.2 _ (prod_mem_Vs hl.1 (hN β hβ) hP)
    (leC_of_surj (F := fun z => sUnion (sep l fun ξ => Q ξ (pfst z) (psnd z))) fun ξ hξ => ?_)
  obtain ⟨c, hc, h1⟩ := G.exists_mem_nmL (hl.1.1.mem hβ) (haβ _ (hf.1.app_mem (i.mem_iff.2 hξ)))
  obtain ⟨p, hp, h2⟩ := (G.realize_iff χ ![fn, chk ξ, c]).1 (by rw [hv]; exact (hχ ⟨G.Ext⟩ ![_, _, _]).1 h1)
  obtain ⟨q, hq, hqp, hq0⟩ := G.dir hp hp₀
  have h3 : Q ξ c q := ⟨hq0, h2.mono ℙ.isPoset hqp⟩
  refine ⟨opair c q, opair_mem_prod.2 ⟨hc, G.mem_P hq⟩, ext fun z => ?_⟩
  simp only [mem_sUnion, pfst_opair, psnd_opair]
  constructor
  · rintro ⟨ξ', h4, hz⟩
    obtain ⟨h5, h6⟩ := (mem_sep (by prove_def)).1 h4
    rwa [huniq ξ ξ' c q hξ h5 h3 h6]
  · exact fun hz => ⟨ξ, (mem_sep (by prove_def)).2 ⟨hξ, h3⟩, hz⟩

end Generic

end ZFC

end SetModel
