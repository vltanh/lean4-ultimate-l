module

public import UltimateL.Basic.Forcing.GenericExtension
public import UltimateL.Basic.SetTheory.Skolem

/-!
# Names of bounded rank

`nmL P α` is a set of names for the sets of rank less than `α` of an extension by a forcing notion with the conditions `P`
(`Generic.exists_mem_nmL`). If `μ` is a regular cardinal and `P ∈ V_μ`, then `nmL P α ∈ V_μ` for all `α < μ` (`nmL_mem`). So `V[G]_μ = V_μ[G]`: the
sets of rank less than `μ` of the extension are the values of the names in `V_μ` (`Generic.exists_name_of_isReg`, `Generic.val_mem_Vs`).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- Names for the sets of rank less than `α`: the names whose possible elements are in `nmL P β` for some `β < α`. -/
noncomputable def nmL (P α : V) : V := recV (fun α g => repl (power (prod (bigU α (app g)) P)) nm) α

@[defn] protected theorem DT.nmL {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => nmL (f c) (g c) := by
  unfold SetModel.nmL; prove_def

theorem nmL_eq (P α : V) : nmL P α = repl (power (prod (bigU α (nmL P)) P)) nm := by
  rw [nmL, recV_eq]
  congr 3
  refine ext fun z => ?_
  rw [mem_bigU, mem_bigU]
  refine exists_congr fun y => and_congr_right fun hy => ?_
  rw [app_lam hy]; rfl

theorem mem_nmL {P α a : V} : a ∈ nmL P α ↔ ∃ τ, τ ⊆ prod (bigU α (nmL P)) P ∧ a = nm τ := by
  rw [nmL_eq, mem_repl]
  simp only [mem_power]

/-- The names for sets of rank less than `α < μ` are in `V_μ`, for a regular cardinal `μ` with `P ∈ V_μ`. -/
theorem nmL_mem {P μ α : V} (hμ : IsReg μ) (hP : P ∈ Vs μ) (hα : α ∈ μ) : nmL P α ∈ Vs μ := by
  have hl := hμ.1
  have hO := hl.1
  revert hα
  refine mem_induction (P := fun α => α ∈ μ → nmL P α ∈ Vs μ) (by prove_def) (fun α ih hα => ?_) α
  -- the union of the earlier sets has rank less than `μ`
  have h1 : IsFunc (lam α fun β => rk (nmL P β)) α μ := by
    refine ⟨fun p hp => ?_, (isFn_lam α).2⟩
    obtain ⟨β, hβ, rfl⟩ := (mem_lam).1 hp
    exact opair_mem_prod.2 ⟨hβ, (mem_Vs hO).1 (ih β hβ (hO.trans hβ hα))⟩
  obtain ⟨γ, hγ, h2⟩ := hμ.2 α hα _ h1
  have h3 : bigU α (nmL P) ∈ Vs μ := by
    refine isTrans_mem_Vs hl (y := Vs γ) (fun z hz => ?_) (Vs_mono (hO.mem hγ).succ hO (hO.1 _ (hl.2.2 _ hγ)) _ (by
      rw [Vs_succ (hO.mem hγ)]; exact mem_power.2 (Subset.refl _)))
    obtain ⟨β, hβ, hz⟩ := (mem_bigU).1 hz
    have h4 := h2 β hβ
    rw [app_lam hβ] at h4
    exact (mem_Vs (hO.mem hγ)).2 ((hO.mem hγ).trans (rk_mem hz) h4)
  have h4 : succ ∅ ∈ Vs μ := ord_mem_Vs hl (hl.2.2 _ (empty_mem_lim hl))
  rw [nmL_eq]
  refine isTrans_mem_Vs hl (y := power (power (upair (succ ∅) (succ ∅) ∪ power (prod (bigU α (nmL P)) P)))) (fun z hz => ?_)
    (power_mem_Vs hl (power_mem_Vs hl (union_mem_Vs hl (upair_mem_Vs hl h4 h4) (power_mem_Vs hl (prod_mem_Vs hl h3 hP)))))
  obtain ⟨τ, hτ, rfl⟩ := (mem_repl).1 hz
  refine mem_power.2 fun w hw => mem_power.2 fun v hv => ?_
  rcases mem_upair.1 hw with rfl | rfl
  · rw [mem_upair, or_self] at hv; exact mem_union.2 (.inl (by simp [hv]))
  · rcases mem_upair.1 hv with rfl | rfl
    · exact mem_union.2 (.inl (by simp))
    · exact mem_union.2 (.inr hτ)

namespace Generic

variable {ℙ : ForcingNotion V} (G : Generic ℙ)

/-- The elements of the value of the name `nm τ`. -/
theorem mem_val_nm {τ : V} {y : G.Ext} : y ∈ G.val (nm τ) ↔ ∃ c s, s ∈ G ∧ opair c s ∈ τ ∧ y = G.val c := by
  rw [G.mem_val]
  constructor
  · rintro ⟨c, s, h, hs, rfl⟩; exact ⟨c, s, hs, (NE_nm.1 h).2, rfl⟩
  · rintro ⟨c, s, hs, h, rfl⟩; exact ⟨c, s, NE_nm.2 ⟨G.mem_P hs, h⟩, hs, rfl⟩

/-- Every set of rank less than `α` of the extension has a name in `nmL P α`. -/
theorem exists_mem_nmL {α : V} (hα : IsOrd α) {x : G.Ext} (hx : x ∈ Vs (G.chkEmb α)) : ∃ c, c ∈ nmL ℙ.P α ∧ x = G.val c := by
  let i := G.chkEmb
  let N : V := lam (succ α) (nmL ℙ.P)
  -- the induction is on `x`, in the extension
  have key : ∀ x : G.Ext, ∀ β, β ∈ i (succ α) → x ∈ Vs β → ∃ c, c ∈ app (i N) β ∧ x = ev G.gen c := by
    refine mem_induction (by prove_def) fun x ih β' hβ' hx => ?_
    obtain ⟨β, hβ, rfl⟩ := i.mem_map.1 hβ'
    have happ : ∀ γ, γ ∈ succ α → app (i N) (i γ) = i (nmL ℙ.P γ) := fun γ hγ => by
      rw [← i.map_app, app_lam hγ]
    rw [happ β hβ]
    obtain ⟨γ', hγ', hxγ⟩ := mem_Vs'.1 hx
    obtain ⟨γ, hγ, rfl⟩ := i.mem_map.1 hγ'
    obtain ⟨a, rfl⟩ := G.val_surjective x
    let τ : V := sep (prod (bigU β (nmL ℙ.P)) ℙ.P) fun z => ∃ c p, z = opair c p ∧ FMem ℙ.P ℙ.R p c a
    have hγα : γ ∈ succ α := hα.succ.trans hγ hβ
    refine ⟨i (nm τ), i.mem_iff.2 (mem_nmL.2 ⟨τ, fun z hz => ((mem_sep).1 hz).1, rfl⟩), ?_⟩
    rw [show ev G.gen (i (nm τ)) = G.val (nm τ) from G.ev_gen _]
    refine ext fun y => ?_
    rw [G.mem_val_nm]
    constructor
    · intro hy
      obtain ⟨c', hc', hyc⟩ := ih y hy (i γ) (i.mem_iff.2 hγα) (hxγ y hy)
      rw [happ γ hγα] at hc'
      obtain ⟨c, hc, rfl⟩ := i.mem_map.1 hc'
      rw [show ev G.gen (i c) = G.val c from G.ev_gen _] at hyc
      subst hyc
      obtain ⟨p, hp, h⟩ := G.val_mem_val.1 hy
      exact ⟨c, p, hp, (mem_sep).2 ⟨opair_mem_prod.2 ⟨(mem_bigU).2 ⟨γ, hγ, hc⟩, G.mem_P hp⟩, c, p, rfl, h⟩, rfl⟩
    · rintro ⟨c, p, hp, h, rfl⟩
      obtain ⟨-, c', p', h1, h2⟩ := (mem_sep).1 h
      obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
      exact G.val_mem_val.2 ⟨_, hp, h2⟩
  obtain ⟨c', hc', h⟩ := key x (i α) (i.mem_iff.2 (mem_succ.2 (.inr rfl))) hx
  rw [← i.map_app, app_lam (mem_succ.2 (.inr rfl))] at hc'
  obtain ⟨c, hc, rfl⟩ := i.mem_map.1 hc'
  exact ⟨c, hc, h.trans (G.ev_gen c)⟩

/-- `V[G]_μ = V_μ[G]` for a regular cardinal `μ` with `P ∈ V_μ`: a set of rank less than `μ` has a name in `V_μ`. -/
theorem exists_name_of_isReg {μ : V} (hμ : IsReg μ) (hP : ℙ.P ∈ Vs μ) {x : G.Ext} (hx : x ∈ Vs (G.chkEmb μ)) :
    ∃ c, c ∈ Vs μ ∧ x = G.val c := by
  obtain ⟨β', hβ', hx⟩ := mem_Vs'.1 hx
  obtain ⟨β, hβ, rfl⟩ := G.chkEmb.mem_map.1 hβ'
  have h1 : x ∈ Vs (G.chkEmb (succ β)) := by
    rw [G.chkEmb.map_succ, Vs_succ (G.chkEmb.isOrd_iff.2 (hμ.1.1.mem hβ))]; exact mem_power.2 hx
  obtain ⟨c, hc, rfl⟩ := G.exists_mem_nmL (hμ.1.1.mem hβ).succ h1
  exact ⟨c, isTrans_Vs hμ.1.1 _ (nmL_mem hμ hP (hμ.1.2.2 _ hβ)) c hc, rfl⟩

/-- A name in `V_α` has a value of rank less than `α`. -/
theorem val_mem_Vs {α τ : V} (hα : IsOrd α) (h : τ ∈ Vs α) : G.val τ ∈ Vs (G.chkEmb α) := by
  rw [← G.ev_gen τ, mem_Vs (G.chkEmb.isOrd_iff.2 hα)]
  refine (isOrd_rk _).mem_of_subset_of_mem (G.chkEmb.isOrd_iff.2 hα) (rk_ev_subset _ _) ?_
  rw [← G.chkEmb.map_rk, G.chkEmb.mem_iff]
  exact (mem_Vs hα).1 h

end Generic

end SetModel
