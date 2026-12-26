module

public import UltimateL.Basic.HODWoodin.ConeDichotomy

/-!
# Strong normality for the reflection functions on a cone

`V` is a model of ZF and AD, and `H_d` is the model of the sets that are hereditarily ordinal definable from `Y` and an element of the `Y`-degree `d`. For the
reflection functions `F_d` of a family of data in the models `H_d`, a definable family of functions `g_d` with `g_d(δ) ∈ F_d(δ)` on a large set is given by a real of
`H_d`.

## The proof

The proof in one model is `strongNormality_core`. Its hypotheses are supplied for a cone as follows. If the conclusion fails for a cone, the dichotomy `AD.cone_dich`
for the relations of `g_d(δ)` with the ordinals of a real gives the codes of `exists_snE`. By `AD.cone_real` one real `s` gives such codes in the models `H_d`
(`AD.cone_exists_s`), and one real `r` gives the ordinals `η_d` (`AD.cone_exists_r`). With `r` and `s` the payoffs of the games of `strongNormality_core` are
families, so the games are determined by `AD.cone_cDet`.

## Main results

* `AD.cone_strongNormality`.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 5.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {Y : V} {S l g : V → V}

/-- In an inner model the real with a first digit and a rest is computed as in the larger model. -/
theorem EndEmb.map_mk_num {W : Type u} [L.Structure W] [IsZF W] (e : EndEmb W V) {n : ℕ} {r t : W} (hr : r ∈ Rl W) (h : e t = SetModel.mk (num n) (e r)) : t = SetModel.mk (num n) r :=
  e.eq_iff.1 (by rw [e.map_mk (num_mem_omega n) hr, e.map_num, h])

/-- The vector of the families `Θ_d`, `S_d`, `λ_d`, `g_d`. -/
noncomputable def snw (Y : V) (S l g : V → V) (d : V) : Fin 4 → V := ![ThD Y d, S d, l d, g d]

theorem DT.snw (hS : DT fun c : Fin 1 → V => S (c 0)) (hl : DT fun c : Fin 1 → V => l (c 0)) (hg : DT fun c : Fin 1 → V => g (c 0)) (i : Fin 4) :
    DT fun c : Fin 1 → V => snw Y S l g (c 0) i := by fin_cases i <;> [exact .ThD (.const Y) (.var 0); exact hS; exact hl; exact hg]

/-- The hypothesis that strong normality fails, for a cone. -/
def SnHyp (Y : V) (S l g : V → V) (x : V) : Prop := relP (HY Y (dgr Y x)) RDat ![ThD Y (dgr Y x), S (dgr Y x), l (dgr Y x), dgr Y x] ∧
  relP (HY Y (dgr Y x)) (fun _ (c : Fin 4 → _) => IsFunc (c 3) (kp (c 0) (c 1)) (kp (c 0) (c 1)) ∧
    Large (c 0) (c 1) (c 2) (sep (kp (c 0) (c 1)) fun d => app (c 3) d ∈ Ff (c 0) (c 1) d)) (snw Y S l g (dgr Y x)) ∧
  ¬ relP (HY Y (dgr Y x)) (fun A (c : Fin 4 → _) => ∃ y, y ∈ Rl A ∧ Large (c 0) (c 1) (c 2) (snEq (c 0) (c 1) (c 3) y)) (snw Y S l g (dgr Y x))

/-- One real `s` gives the codes of `exists_snE`. -/
theorem AD.cone_exists_s (h : AD V) (hS : DT fun c : Fin 1 → V => S (c 0)) (hl : DT fun c : Fin 1 → V => l (c 0)) (hg : DT fun c : Fin 1 → V => g (c 0))
    (h0 : Cn (DY Y) (SnHyp Y S l g)) : ∃ s, s ∈ Rl V ∧ Cn (DY Y) fun x => ∃ (hs : HY Y (dgr Y x) s) (h : ∀ i, HY Y (dgr Y x) (snw Y S l g (dgr Y x) i)),
      (⟨s, hs⟩ : classSub (HY Y (dgr Y x))) ∈ Rl (classSub (HY Y (dgr Y x))) ∧ ∀ b : classSub (HY Y (dgr Y x)), (b : V) ∈ dgr Y x →
      cf ⟨s, hs⟩ b ∈ snE (⟨_, h 0⟩ : classSub (HY Y (dgr Y x))) ⟨_, h 1⟩ ⟨_, h 2⟩ ⟨_, h 3⟩ := by
  have hD' := isDegree_DY Y
  have hD : CnDat Y S l := h0.mono fun x _ h1 => h1.1
  have hw := DT.snw (Y := Y) hS hl hg
  have hH : Cn (DY Y) fun x => ∀ i, HY Y (dgr Y x) (snw Y S l g (dgr Y x) i) := h0.mono fun x _ ⟨_, ⟨h1, _⟩, _⟩ => h1
  have hgH : Cn (DY Y) fun x => HY Y (dgr Y x) (g (dgr Y x)) := hH.mono fun x _ h1 => h1 3
  have h1 := h.cone_dich (Ψ := fun _ G δ β => app G δ = β) (by prove_up) hS hl hg hD hgH
  have h2 := h.cone_dich (Ψ := fun _ G δ β => app G δ ∈ β) (by prove_up) hS hl hg hD hgH
  have h3 := h.cone_dich (Ψ := fun _ G δ β => β ∈ app G δ) (by prove_up) hS hl hg hD hgH
  have h4 := h.cone_cDet (Y := Y) (F := fun _ (c : Fin 4 → _) => snPay (c 0) (c 1) (c 2) (c 3)) (by prove_up) hw hH
  refine h.cone_real (Y := Y) (Φ := fun _ (c : Fin 5 → _) => c 0 ∈ snE (c 1) (c 2) (c 3) (c 4)) (by prove_up) hw
    ((((h0.and hD' h1).and hD' (h2.and hD' h3)).and hD' h4).mono fun x _ h6 => ?_)
  obtain ⟨⟨⟨⟨⟨_, h7, h8, _⟩, ⟨h9, h10, _⟩, h11⟩, _, h12⟩, ⟨_, h13⟩, _, h14⟩, _, h15⟩ := h6
  obtain ⟨e, he⟩ := exists_snE h7 h8 h10 (fun y hy => ⟨h12 y hy, h13 y hy, h14 y hy⟩) (fun y hy hL => h11 ⟨h9, y, hy, hL⟩) h15
  exact ⟨h9, e, (mem_snE.1 he).1, he⟩

/-- One real `r` gives the ordinals `η_d`. -/
theorem AD.cone_exists_r (h : AD V) (hS : DT fun c : Fin 1 → V => S (c 0)) (hl : DT fun c : Fin 1 → V => l (c 0)) (hg : DT fun c : Fin 1 → V => g (c 0))
    (h0 : Cn (DY Y) (SnHyp Y S l g)) : ∃ r, r ∈ Rl V ∧ Cn (DY Y) fun x => ∃ (hr : HY Y (dgr Y x) r) (h : ∀ i, HY Y (dgr Y x) (snw Y S l g (dgr Y x) i)),
      (⟨r, hr⟩ : classSub (HY Y (dgr Y x))) ∈ Rl (classSub (HY Y (dgr Y x))) ∧
      snF (⟨_, h 1⟩ : classSub (HY Y (dgr Y x))) ⟨r, hr⟩ ⟨_, h 2⟩ = snEta ⟨_, h 0⟩ ⟨_, h 1⟩ ⟨_, h 2⟩ ⟨_, h 3⟩ := by
  have hD' := isDegree_DY Y
  have hw := DT.snw (Y := Y) hS hl hg
  rcases h.cone_dichP (Y := Y) (Φ := fun A (c : Fin 4 → A) => snEta (c 0) (c 1) (c 2) (c 3) = c 2) (by prove_up) hw with h7 | h7
  · have hr : mk ∅ (cstR ∅) ∈ Rl V := mk_mem empty_mem_omega (cstR_mem empty_mem_omega)
    refine ⟨_, hr, (h7.and hD' (cn_cone hr)).mono fun x hx ⟨⟨h8, h9⟩, h10⟩ => ?_⟩
    have hrH : HY Y (dgr Y x) (mk ∅ (cstR ∅)) := (mem_Rd.1 ((mem_Rd_dgr hx).2 ⟨hr, h10⟩)).2
    refine ⟨hrH, h8, (HY.emb Y (dgr Y x)).mem_Rl_iff (x := ⟨_, hrH⟩) |>.1 hr, (snF_eq_self ?_).trans h9.symm⟩
    refine (HY.emb Y (dgr Y x)).eq_iff.1 ?_
    rw [EndEmb.map_tg, EndEmb.map_empty]
    exact tg_mk empty_mem_omega (cstR_mem empty_mem_omega)
  · obtain ⟨r, hr, h8⟩ := h.cone_real (Y := Y) (Φ := fun _ (c : Fin 5 → _) => pv (c 2) (c 3) (c 0) = snEta (c 1) (c 2) (c 3) (c 4)) (by prove_up) hw
      ((h0.and hD' h7).mono fun x _ ⟨⟨⟨_, h7, h8, _⟩, ⟨h9, h10, _⟩, _⟩, h11⟩ => by
        obtain ⟨-, h12 | ⟨-, y, hy, h12, -⟩, -⟩ := snEta_spec h7 h8 (g := ⟨_, h9 3⟩)
        · exact (h11 ⟨h9, h12⟩).elim
        · exact ⟨h9, y, hy, h12⟩)
    have hr' : mk (num 1) r ∈ Rl V := mk_mem (num_mem_omega 1) hr
    refine ⟨_, hr', ((h0.and hD' h7).and hD' (h8.and hD' (cn_cone hr'))).mono fun x hx ⟨⟨⟨⟨_, h9, h10, h11⟩, _⟩, h12⟩, ⟨hrH, h13, hrR, h14⟩, h15⟩ => ?_⟩
    have hrH' : HY Y (dgr Y x) (mk (num 1) r) := (mem_Rd.1 ((mem_Rd_dgr hx).2 ⟨hr', h15⟩)).2
    refine ⟨hrH', h13, (HY.emb Y (dgr Y x)).mem_Rl_iff (x := ⟨_, hrH'⟩) |>.1 hr', ?_⟩
    rw [(HY.emb Y (dgr Y x)).map_mk_num (t := ⟨_, hrH'⟩) (r := ⟨r, hrH⟩) hrR rfl]
    refine snF_one h9 (h9.card.isOrd.mem h10) hrR (fun b hb => h14 b ?_) ?_
    · rw [h11] at hb; exact SetModel.coe_mem_coe.2 hb
    · obtain ⟨-, h17 | ⟨h17, -⟩, -⟩ := snEta_spec h9 h10 (g := ⟨_, h13 3⟩)
      · exact (h12 ⟨h13, h17⟩).elim
      · exact h17

/-- **Strong normality on a cone** (Koellner and Woodin). -/
theorem AD.cone_strongNormality (h : AD V) : CnStrongNormality Y := by
  intro S l g hS hl hg hD hg'
  have hD' := isDegree_DY Y
  have hw := DT.snw (Y := Y) hS hl hg
  rcases h.cone_dichP (Y := Y) (Φ := fun A (c : Fin 4 → _) => ∃ y, y ∈ Rl A ∧ Large (c 0) (c 1) (c 2) (snEq (c 0) (c 1) (c 3) y)) (by prove_up) hw with hc | hc
  · exact hc
  exfalso
  have h0 : Cn (DY Y) (SnHyp Y S l g) := hD.and hD' (hg'.and hD' hc)
  obtain ⟨s, hs, h5⟩ := h.cone_exists_s hS hl hg h0
  obtain ⟨r, hr, h6⟩ := h.cone_exists_r hS hl hg h0
  let w' : V → Fin 6 → V := fun d => ![ThD Y d, S d, l d, g d, r, s]
  have hw' : ∀ i, DT fun c : Fin 1 → V => w' (c 0) i := fun i => by
    fin_cases i <;> [exact .ThD (.const Y) (.var 0); exact hS; exact hl; exact hg; exact .const r; exact .const s]
  have hH' : Cn (DY Y) fun x => ∀ i, HY Y (dgr Y x) (w' (dgr Y x) i) := (h5.and hD' h6).mono fun x _ ⟨⟨h7, h8, _⟩, h9, _⟩ i => by
    fin_cases i <;> [exact h8 0; exact h8 1; exact h8 2; exact h8 3; exact h9; exact h7]
  have k1 := h.cone_cDet (Y := Y) (F := fun _ (c : Fin 6 → _) => gPay (c 0) (c 1) (c 2) (snG (c 0) (c 1) (c 2) (c 3) (c 4) (c 5))) (by prove_up) hw' hH'
  have k2 := h.cone_cDet (Y := Y) (F := fun _ (c : Fin 6 → _) => qPay (c 0) (c 1) (c 3)) (by prove_up) hw' hH'
  have k3 := h.cone_cDet (Y := Y) (F := fun _ (c : Fin 6 → _) => qPay (c 0) (c 1) (chi (kp (c 0) (c 1)) (snG (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)))) (by prove_up) hw' hH'
  have k4 := h.cone_cDet (Y := Y) (F := fun _ (c : Fin 6 → _) => qPay (c 0) (c 1) (chi (kp (c 0) (c 1)) (snT (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)))) (by prove_up) hw' hH'
  have k5 := h.cone_cDet (Y := Y) (F := fun _ (c : Fin 6 → _) => snTail (c 0) (c 1) (c 3) (c 4) (c 5) (snT (c 0) (c 1) (c 2) (c 3) (c 4) (c 5))) (by prove_up) hw' hH'
  obtain ⟨x, hx, ⟨⟨⟨_, h7, h8, h9⟩, ⟨h10, h11, h12⟩, h13⟩, ⟨hsH, _, hsR, h14⟩, _, h15, hrR, h16⟩, ⟨⟨_, j1⟩, _, j2⟩, ⟨_, j3⟩, ⟨_, j4⟩, _, j5⟩ :=
    Cn.exists hD' ((h0.and hD' (h5.and hD' h6)).and hD' ((k1.and hD' k2).and hD' (k3.and hD' (k4.and hD' k5))))
  refine h13 ⟨h10, strongNormality_core h7 h8 h11 hrR h16 hsR (fun b hb => h14 b ?_) h12 (dich_of_cDet h7 h8 j1) j2 j3 j4 j5⟩
  exact SetModel.coe_mem_coe.2 ((iff_of_eq (congrArg (b ∈ ·) h9)).1 hb)

end SetModel
