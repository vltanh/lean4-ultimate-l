module

public import UltimateL.Section2.Theorem2_1

/-!
# Closure of the generic ultrapower

Let `J` be generic on the full or the countable tower at the supercompact cardinal `δ`, and let `κ` be `δ` or `ω₁`, respectively. A
subset `x ∈ V[J]` of `j(y)`, for a set `y` of size less than `κ`, belongs to `M` (`exists_π_eq_of_subset`).

The argument is that of the main technical theorem. If `x` is a counterexample, then a condition forces this, and the same is true in
the extension `𝒳[G]` of a self-generic model `𝒳`. The embedding `ε : 𝒳[G] → V[K]` maps `j(y)` to `y`, and the forcing `𝕏^*` adds
no subset of `y`, so `ε(x)` is in `V_Θ` and hence the value of the collapse of the ultrapower at a function of `𝒳`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A directed-closed forcing notion adds no subsets of a small set. -/
theorem Generic.exists_eq_chk_of_subset {ℙ : ForcingNotion V} (G : Generic ℙ) {κ y : V} (hκ : SmallCard κ)
    (hc : DirClosed κ ℙ.P ℙ.R) (hy : SizeLt y κ) {u : G.Ext} (hu : u ⊆ G.chkEmb y) : ∃ y', y' ⊆ y ∧ u = G.chkEmb y' := by
  let i := G.chkEmb
  let t : V := power (upair ∅ ∅)
  let f : G.Ext := lam (i y) fun z => sep (upair ∅ ∅) fun _ => z ∈ u
  have hf : ∀ z, z ∈ i y → app f z = sep (upair ∅ ∅) fun _ => z ∈ u := fun z hz => app_lam hz
  have hf0 : ∀ z, z ∈ i y → (∅ ∈ app f z ↔ z ∈ u) := fun z hz => by
    rw [hf z hz, mem_sep]; simp
  have hf' : IsFunc f (i y) (i t) := (isFn_lam _).isFunc fun z hz => by
    rw [show app f z = _ from hf z hz]
    by_cases h : z ∈ u
    · rw [show (sep (upair ∅ ∅) fun _ => z ∈ u) = i (upair ∅ ∅) from by
        rw [i.map_upair, i.map_empty]; exact SetModel.ext fun w => by rw [mem_sep]; simp [h] ]
      exact i.mem_iff.2 (mem_power.2 (Subset.refl _))
    · rw [show (sep (upair ∅ ∅) fun _ => z ∈ u) = i ∅ from by
        rw [i.map_empty]; exact SetModel.ext fun w => by rw [mem_sep]; simp [h] ]
      exact i.mem_iff.2 (mem_power.2 fun w hw => (notMem_empty w hw).elim)
  obtain ⟨f₀, -, h1⟩ := G.exists_eq_chk hκ hc hy hf'
  refine ⟨sep y fun z => ∅ ∈ app f₀ z, fun z hz => ((mem_sep).1 hz).1, (i.eq_of fun z => ⟨fun hz => ?_, ?_⟩).symm⟩
  · obtain ⟨z, hz', rfl⟩ := i.mem_map.1 (hu z hz)
    refine ⟨z, (mem_sep).2 ⟨hz', ?_⟩, rfl⟩
    have h2 := (hf0 _ (i.mem_iff.2 hz')).2 hz
    rwa [h1, show G.val (chk f₀) = i f₀ from rfl, ← i.map_app, ← i.map_empty, i.mem_iff] at h2
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hz, h2⟩ := (mem_sep).1 hz
    refine (hf0 _ (i.mem_iff.2 hz)).1 ?_
    rwa [h1, show G.val (chk f₀) = i f₀ from rfl, ← i.map_app, ← i.map_empty, i.mem_iff]

end SetModel

namespace UltimateL

open SetModel

universe u

/-- The set `x` is a subset of the value at `b` of the collapse `c` of the functions in `S`, but not a value of `c`. -/
def Missed {V : Type u} [L.Structure V] [IsZF V] (g S c x b : V) : Prop := IsColl g S c ∧ x ⊆ app c b ∧ ∀ f, f ∈ S → dom f ∈ g → app c f ≠ x

variable {V : Type u} [L.Structure V] [IsZFC V]

namespace Frame

variable {F : Frame V} {K : Generic F.Xs}

theorem not_missed {N y : 𝒳 K} (hN : IsTrans N) (hy : SizeLt (y : V) F.κ) (hyN : ∀ z : V, z ⊆ y → z ∈ (N : V))
    {c x : (G K).Ext} : ¬ Missed (G K).gen ((G K).chkEmb (fnS (P𝒳 K).P N)) c x ((G K).chkEmb (cstF y)) := by
  rintro ⟨hc, hx, h⟩
  have hyN' : y ∈ N := Sub.coe_mem.1 (hyN y (Subset.refl _))
  have h1 : ε K (app c ((G K).chkEmb (cstF y))) = K.chkEmb y :=
    (isColl_value hN hc (cstF_mem_fnS ((G K).mem_P one_mem_G) hyN') (by rw [dom_cstF]; exact one_mem_G)).trans (kk_cstF y)
  have h2 : ε K x ⊆ K.chkEmb y := h1 ▸ (ε K).subset_iff.2 hx
  obtain ⟨z, hz, h3⟩ := K.exists_eq_chk_of_subset F.smallκ dirClosed_Xs hy h2
  obtain ⟨f, hf, hfG, h4⟩ := exists_fnS hN (hyN z hz)
  refine h _ ((G K).chkEmb.mem_iff.2 hf) (by rw [← (G K).chkEmb.map_dom]; exact (G K).chk_mem_gen.2 hfG) ((ε K).inj ?_)
  rw [isColl_value hN hc hf hfG, h4, h3]

end Frame

/-- The closure of `M`, for the functions into a transitive set. -/
theorem not_forces_missed [Countable V] {δ κ Θ T : V} (hδ : IsSupercompact δ) (hκ : κ = δ ∨ IsOmega1 κ) (hΘ : IsLim Θ)
    (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) (hc : ∀ s, s ⊆ Vs Θ → SizeLt s δ → s ∈ Vs Θ)
    (hT : T ∈ Vs Θ) (hδT : δ ∈ T) {p N y cn xn : V} (hT' : p ∈ T ∧ N ∈ T ∧ y ∈ T ∧ cn ∈ T ∧ xn ∈ T)
    (hp : p ∈ condK κ δ) (hN : IsTrans N) (hy : SizeLt y κ) (hyN : ∀ z, z ⊆ y → z ∈ N) {χ : L.BoundedFormula Empty 5}
    (hχ : ∀ (A : ZModel.{u}) (c : Fin 5 → A), Missed (c 0) (c 1) (c 2) (c 3) (c 4) ↔ χ.Realize Empty.elim c)
    (h : Forces (condK κ δ) (towerRel (condK κ δ)) χ p
      ![genN (condK κ δ), chk (fnS (condK κ δ) N), cn, xn, chk (cstF y)]) : False := by
  obtain ⟨F, rfl, rfl, rfl, ⟨htp, htN, hty, htc, htx⟩, -⟩ := exists_frame' hδ hκ hΘ hr hc hT hδT hT' (τ := ![]) fun i => i.elim0
  obtain ⟨K, X₀, hX₀, hcap⟩ := Frame.exists_generic_captures (F := F) hp
  have h𝒳 : ∀ {t : V}, F.IsPar t → t ∈ Frame.𝒳 K := fun h =>
    Frame.mem_𝒳_of hX₀ (Frame.const_mem hX₀ h.2) (F.Vsl_subset _ h.1)
  let p' : Frame.𝒳 K := ⟨p, h𝒳 htp⟩
  let N' : Frame.𝒳 K := ⟨N, h𝒳 htN⟩
  let y' : Frame.𝒳 K := ⟨y, h𝒳 hty⟩
  let cn' : Frame.𝒳 K := ⟨cn, h𝒳 htc⟩
  let xn' : Frame.𝒳 K := ⟨xn, h𝒳 htx⟩
  have hpG : p' ∈ Frame.G K := Frame.mem_G.2 ⟨hp, X₀, hX₀, Frame.const_mem hX₀ htp.2, hcap⟩
  have h1 := Frame.realize_of_forces hpG χ ![genN (Frame.P𝒳 K).P, chk (fnS (Frame.P𝒳 K).P N'), cn', xn', chk (cstF y')] (by
    rwa [show (fun i => ((![genN (Frame.P𝒳 K).P, chk (fnS (Frame.P𝒳 K).P N'), cn', xn', chk (cstF y')] :
      Fin 5 → Frame.𝒳 K) i : V)) = ![genN (condK F.κ F.δ), chk (fnS (condK F.κ F.δ) N), cn, xn, chk (cstF y)] from by
        funext i; fin_cases i
        · exact Frame.coe_genN
        · exact (Frame.coe_chk _).trans (congrArg chk (Frame.coe_fnS N'))
        · rfl
        · rfl
        · exact (Frame.coe_chk _).trans (congrArg chk (Sub.eq₁ (M := Frame.𝒳 K) (F := cstF) (F' := cstF)
            (by unfold cstF opair; prove_same) y'))])
  have h2 := (hχ ⟨(Frame.G K).Ext⟩ _).2 h1
  exact Frame.not_missed (N := N') (y := y') (Frame.isTrans_coe.2 hN) hy hyN h2

/-- **Closure of the generic ultrapower.** Let `κ` be `δ` for the full tower and `ω₁` for the countable tower. A subset in `V[J]` of
`j(y)` is in `M` when `y` has size less than `κ`. -/
theorem exists_π_eq_of_subset [Countable V] {δ κ : V} (hδ : IsSupercompact δ) (hκ : κ = δ ∨ IsOmega1 κ)
    {ℙ : ForcingNotion V} (hℙ : IsTower δ ℙ) (hP : ℙ.P = condK κ δ) (hR : ℙ.R = towerRel (condK κ δ)) (J : Generic ℙ)
    {π : (J.uf hℙ).Ult → J.Ext} (hπ : J.IsCollapse hℙ π) {y : V} (hy : SizeLt y κ) {x : J.Ext}
    (hx : x ⊆ π ((J.uf hℙ).j y)) : ∃ a, π a = x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨xn, rfl⟩ := J.val_surjective x
  obtain ⟨l, -, hl, hyl, -⟩ := exists_isAlg_mem (power y)
  have hltr := isTrans_Vs hl.1
  have hyN : ∀ z, z ⊆ y → z ∈ Vs l := fun z hz => hltr _ hyl z (mem_power.2 hz)
  obtain ⟨c, hc, hcv⟩ := hπ.exists_isColl hltr ⟨_, hyl⟩
  obtain ⟨cn, rfl⟩ := J.val_surjective c
  -- the constant function with the value `y`
  have h1P : (upair ∅ ∅ : V) ∈ ℙ.P := by
    rw [hP]
    have hsm : SmallCard κ := hκ.elim (fun h => h ▸ hδ.isInacc.smallCard) fun h => h.smallCard
    exact mem_condK.2 ⟨one_mem_Vs hδ.isLim, isStat_one, fun x hx => by
      rw [mem_upair, or_self] at hx; exact hsm.of_countable (hx ▸ leC_of_subset fun z hz => (notMem_empty z hz).elim)⟩
  have hpr1 : ∀ p : V, Pr p (upair ∅ ∅) := fun p =>
    ⟨fun z hz => by simp at hz, fun x _ => by
      rw [show x ∩ sUnion (upair ∅ ∅) = ∅ from SetModel.ext fun z => by simp]; simp⟩
  have h1J : (upair ∅ ∅ : V) ∈ J := by
    obtain ⟨p, hp⟩ := J.exists_mem
    refine J.up hp ?_
    rw [hR, ← hP]
    exact le_towerRel.2 ⟨J.mem_P hp, h1P, hpr1 p⟩
  have hyS : cstF y ∈ fnS ℙ.P (Vs l) := cstF_mem_fnS h1P (hyN y (Subset.refl _))
  let fy : (J.uf hℙ).Fnc := ⟨cstF y, upair ∅ ∅, h1J, by
    have := (mem_fnS.1 hyS).2.1; rwa [dom_cstF] at this⟩
  have hfy : (J.uf hℙ).cls fy = (J.uf hℙ).j y := by
    refine TowerUF.cls_eq.2 ⟨((J.uf hℙ).cst y).dm, ((J.uf hℙ).cst y).dm_mem, ?_, Pr.refl _, fun x hx => ?_⟩
    · rw [show fy.dm = upair ∅ ∅ from dom_cstF y]; exact hpr1 _
    · rw [(J.uf hℙ).cst_ev y (Pr.refl _) hx, TowerUF.Fnc.ev, show fy.dm = upair ∅ ∅ from dom_cstF y,
        show x ∩ sUnion (upair ∅ ∅) = ∅ from SetModel.ext fun z => by simp]
      exact app_cstF y
  -- the counterexample is forced
  have hU : UP.{u} fun _ (c : Fin 5 → _) => Missed (c 0) (c 1) (c 2) (c 3) (c 4) := by
    unfold Missed; prove_up
  obtain ⟨χ, hχ⟩ := hU
  have hmiss : Missed J.gen (J.chkEmb (fnS ℙ.P (Vs l))) (J.val cn) (J.val xn) (J.chkEmb (cstF y)) := by
    refine ⟨hc, ?_, fun f hf hfJ => ?_⟩
    · rw [show app (J.val cn) (J.chkEmb (cstF y)) = _ from hcv fy hyS, hfy]; exact hx
    · obtain ⟨f, hf, rfl⟩ := J.chkEmb.mem_map.1 hf
      rw [← J.chkEmb.map_dom] at hfJ
      let f' : (J.uf hℙ).Fnc := ⟨f, dom f, J.chk_mem_gen.1 hfJ, (mem_fnS.1 (by assumption)).2.1⟩
      rw [show app (J.val cn) (J.chkEmb f) = _ from hcv f' (by assumption)]
      exact hcon _
  let v : Fin 5 → V := ![genN ℙ.P, chk (fnS ℙ.P (Vs l)), cn, xn, chk (cstF y)]
  have hv : (fun i => J.val (v i)) = ![J.gen, J.chkEmb (fnS ℙ.P (Vs l)), J.val cn, J.val xn, J.chkEmb (cstF y)] := by
    funext i; fin_cases i <;> rfl
  obtain ⟨p, hp, h1⟩ := (J.realize_iff χ v).1 (by rw [hv]; exact (hχ ⟨J.Ext⟩ _).1 hmiss)
  have hpP := J.mem_P hp
  -- transfer to a model with a reflecting stage
  let T : V := upair δ p ∪ (upair (Vs l) y ∪ upair cn xn)
  obtain ⟨W, _, _, _, e, Θ, hΘ, hTΘ, hclosed, hrefl⟩ := exists_reflecting_extension hδ.isInacc.1 T
  have eM : ∀ {x y}, x ∈ y → e x ∈ e y := fun h => (Emb.iff₂ e (P := (· ∈ ·)) (P' := (· ∈ ·)) (by prove_same) _ _).2 h
  have eC : e (condK κ δ) = condK (e κ) (e δ) := Emb.eq₂ e (F := condK) (F' := condK) (by
    unfold condK IsStat SetModel.ClosedUnder SizeLt LeC IsInj IsFunc fins app ran prod opair; prove_same) κ δ
  have eR : e (towerRel (condK κ δ)) = towerRel (condK (e κ) (e δ)) := by
    rw [← eC]; exact Emb.eq₁ e (F := towerRel) (F' := towerRel) (by unfold towerRel Pr prod opair; prove_same) _
  have eS : e (fnS (condK κ δ) (Vs l)) = fnS (condK (e κ) (e δ)) (e (Vs l)) := by
    rw [← eC]; exact Emb.eq₂ e (F := fnS) (F' := fnS) (by unfold fnS IsFn IsFunc dom ran prod opair; prove_same) _ _
  have eG : e (genN (condK κ δ)) = genN (condK (e κ) (e δ)) := by
    rw [← eC]
    exact Emb.eq₁ e (F := genN) (F' := genN) (by unfold genN selN nm chk pfst psnd opair succ; prove_same) _
  have eK : ∀ x, e (chk x) = chk (e x) := Emb.eq₁ e (F := chk) (F' := chk) (by unfold chk opair; prove_same)
  have eF : ∀ x, e (cstF x) = cstF (e x) := Emb.eq₁ e (F := cstF) (F' := cstF) (by unfold cstF opair; prove_same)
  have h2 := (forces_map e χ _ _ p v).2 h1
  rw [hP, hR, eR, eC, show (fun i => e (v i)) = ![genN (condK (e κ) (e δ)), chk (fnS (condK (e κ) (e δ)) (e (Vs l))), e cn, e xn,
    chk (cstF (e y))] from by
      funext i; fin_cases i
      · change e (genN ℙ.P) = _; rw [hP, eG]; rfl
      · change e (chk (fnS ℙ.P (Vs l))) = _; rw [hP, eK, eS]; rfl
      · rfl
      · rfl
      · change e (chk (cstF y)) = _; rw [eK, eF]; rfl] at h2
  refine not_forces_missed (V := W) (δ := e δ) (κ := e κ) (T := e T) (p := e p) (N := e (Vs l)) (y := e y)
    ((Emb.iff₁ e (P := IsSupercompact) (P' := IsSupercompact) (by unfold IsSupercompact IsOrd; prove_same) δ).2 hδ)
    (hκ.imp (congrArg e) fun h => (Emb.iff₁ e (P := IsOmega1) (P' := IsOmega1) (by
      unfold IsOmega1 IsOrd LeC IsInj IsFunc app ran prod opair; prove_same) _).2 h) hΘ hrefl hclosed hTΘ
    (eM (by simp [T])) ⟨eM (by simp [T]), eM (by simp [T]), eM (by simp [T]), eM (by simp [T]), eM (by simp [T])⟩
    (eC ▸ eM (hP ▸ hpP)) ((Emb.iff₁ e (P := SetModel.IsTrans) (P' := SetModel.IsTrans) (by
      unfold SetModel.IsTrans; prove_same) (Vs l)).2 hltr) ?_ ?_ hχ h2
  · exact (Emb.iff₂ e (P := SizeLt) (P' := SizeLt) (by
      unfold SizeLt LeC IsInj IsFunc app ran prod opair; prove_same) y κ).2 hy
  · exact (Emb.iff₂ e (P := fun y N => ∀ z, z ⊆ y → z ∈ N) (P' := fun y N => ∀ z, z ⊆ y → z ∈ N) (by prove_same)
      y (Vs l)).2 hyN

end UltimateL
