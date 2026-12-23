module

public import UltimateL.Section2.Transfer

/-!
# The main technical theorem

Section 2 of the paper. `V` is a countable model of ZFC, `δ` a supercompact cardinal of `V`, `ℙ` one of
the two stationary towers at `δ`, and `J` a `V`-generic filter on `ℙ`. The generic ultrapower is
`(J.uf hℙ).Ult`, and `M` is its image under the Mostowski collapse `π`, so that a formula is true in
`M` at `π a` when it is true in the ultrapower at `a`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The two towers are the posets `condK κ δ`, for `κ = δ` and `κ = ω₁`. -/
theorem exists_condK {δ : V} (hδ : IsInacc δ) {ℙ : ForcingNotion V} (hℙ : IsTower δ ℙ) :
    ∃ κ, (κ = δ ∨ IsOmega1 κ) ∧ ℙ.P = condK κ δ ∧ ℙ.R = towerRel (condK κ δ) := by
  rcases hℙ with h | h
  · exact ⟨δ, .inl rfl, condP_eq hδ, congrArg towerRel (condP_eq hδ)⟩
  · obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
    exact ⟨κ, .inr hκ, condQ_eq hκ, congrArg towerRel (condQ_eq hκ)⟩

/-- **Theorem 2.1** (`thm:Magidorsconjectureisfalse`). Let `δ` be supercompact, `φ` a `Π₂` formula, `ℙ`
the full or the countable stationary tower at `δ`, `J ⊆ ℙ` generic, and `a ∈ M`. If
`M ⊨ □^{ω₁} φ(a)`, then `V[J] ⊨ φ(a)`. For the full tower, `M ⊨ □^δ φ(a)` is enough.

The cardinal `ω₁` is the one of `M`. The model `M` is the range of `π`, and truth in `M` is truth in the ultrapower, to which it is
isomorphic. The ordinal `δ` belongs to `M`, so the `d` of the second part exists (`Generic.IsCollapse.exists_ord`).

Departure from the paper: the proof takes place in an elementary extension of `V` with an ordinal `Θ` such that `V_Θ` reflects every formula, instead of a large
regular `Θ` of `V` (`Frame`), and the cardinal `λ` is a beth fixed point instead of a cardinal with `V_λ ≺_{Σ₂} V` (`Frame.false_of_counterexample`). The steps of the proof
that differ from the paper's are described at the lemmas concerned. -/
theorem theorem2_1 [Countable V] {δ : V} (hδ : IsSupercompact δ) {φ : L.BoundedFormula Empty 1}
    (hφ : IsPi2 φ) {ℙ : ForcingNotion V} (hℙ : IsTower δ ℙ) (J : Generic ℙ)
    {π : (J.uf hℙ).Ult → J.Ext} (hπ : J.IsCollapse hℙ π) (a : (J.uf hℙ).Ult) :
    (∀ κ, IsOmega1 κ → Box κ φ ![a] → φ.Realize Empty.elim ![π a]) ∧
      (ℙ.P = condP δ → ∀ d, π d = J.val (chk δ) → Box d φ ![a] → φ.Realize Empty.elim ![π a]) := by
  obtain ⟨κ, hκ, hP, hR⟩ := exists_condK hδ.isInacc hℙ
  obtain ⟨f, rfl⟩ := (J.uf hℙ).cls_surjective a
  refine ⟨fun k hk hbox => ?_, fun hP' d hd hbox => ?_⟩
  · obtain ⟨h, rfl⟩ := (J.uf hℙ).cls_surjective k
    exact realize_of_box_ult hδ hκ hφ hℙ hP hR J hπ f h hbox (.inl hk)
  · obtain ⟨h, rfl⟩ := (J.uf hℙ).cls_surjective d
    have e := condP_eq hδ.isInacc
    exact realize_of_box_ult hδ (.inl rfl) hφ hℙ (hP'.trans e) (by rw [hR, ← hP, hP', e]) J hπ f h hbox (.inr ⟨rfl, hd⟩)

/-- The box modality depends only on the class of the formula up to equivalence over ZFC. -/
theorem _root_.SetModel.box_congr [Countable V] {φ φ' : L.BoundedFormula Empty 1}
    (h : ∀ (M : Type u) [L.Structure M] [IsZFC M] (x : Fin 1 → M), φ.Realize Empty.elim x ↔ φ'.Realize Empty.elim x)
    {κ : V} {a : Fin 1 → V} : Box κ φ a ↔ Box κ φ' a := by
  rw [box_iff, box_iff]
  exact forall_congr' fun ℙ => imp_congr_right fun _ => forall_congr' fun G => h G.Ext _

/-- **Theorem 2.1** for a formula `φ` that is equivalent over ZFC to a `Π₂` formula `φ'`. Several parameters are coded by one tuple. -/
theorem theorem2_1_of_iff [Countable V] {δ : V} (hδ : IsSupercompact δ) {φ φ' : L.BoundedFormula Empty 1} (hφ : IsPi2 φ')
    (h : ∀ (M : Type u) [L.Structure M] [IsZFC M] (x : Fin 1 → M), φ.Realize Empty.elim x ↔ φ'.Realize Empty.elim x)
    {ℙ : ForcingNotion V} (hℙ : IsTower δ ℙ) (J : Generic ℙ) {π : (J.uf hℙ).Ult → J.Ext} (hπ : J.IsCollapse hℙ π) (a : (J.uf hℙ).Ult) :
    (∀ κ, IsOmega1 κ → Box κ φ ![a] → φ.Realize Empty.elim ![π a]) ∧
      (ℙ.P = condP δ → ∀ d, π d = J.val (chk δ) → Box d φ ![a] → φ.Realize Empty.elim ![π a]) := by
  have : Countable (J.uf hℙ).Fnc := Subtype.countable
  have : Countable (J.uf hℙ).Ult := (J.uf hℙ).cls_surjective.countable
  obtain ⟨h1, h2⟩ := theorem2_1 hδ hφ hℙ J hπ a
  exact ⟨fun κ hκ hb => (h _ _).2 (h1 κ hκ ((box_congr h).1 hb)), fun hP d hd hb => (h _ _).2 (h2 hP d hd ((box_congr h).1 hb))⟩

/-- The internal collapse of the ultrapower of a transitive set exists in every generic extension by a tower. -/
theorem exists_isColl_gen [Countable V] {δ : V} (hδ : IsSupercompact δ) {ℙ : ForcingNotion V} (hℙ : IsTower δ ℙ)
    (J : Generic ℙ) (N : V) : ∃ c, IsColl J.gen (J.chkEmb (fnS ℙ.P N)) c := by
  by_contra hcon
  obtain ⟨κ, hκ, hP, hR⟩ := exists_condK hδ.isInacc hℙ
  obtain ⟨χ, hχ⟩ : UP.{u} fun _ (c : Fin 2 → _) => ¬ ∃ x, IsColl (c 0) (c 1) x :=
    (UP.ex (P := fun _ c x => IsColl (c 0) (c 1) x) UP.isColl).not
  obtain ⟨p, hp, h1⟩ := (J.realize_iff χ ![genN ℙ.P, chk (fnS ℙ.P N)]).1 (by
    rw [show (fun i => J.val ((![genN ℙ.P, chk (fnS ℙ.P N)] : Fin 2 → V) i)) = ![J.gen, J.chkEmb (fnS ℙ.P N)] from by
      funext i; fin_cases i <;> rfl]
    exact (hχ ⟨J.Ext⟩ ![_, _]).1 hcon)
  have hpP := J.mem_P hp
  rw [hP] at hpP
  -- transfer to a model with a reflecting stage
  let T : V := upair δ p ∪ upair N N
  obtain ⟨W, _, _, _, e, Θ, hΘ, hTΘ, hclosed, hrefl⟩ := exists_reflecting_extension hδ.isInacc.1 T
  have eM : ∀ {x y}, x ∈ y → e x ∈ e y := fun h => (Emb.iff₂ e (P := (· ∈ ·)) (P' := (· ∈ ·)) (by prove_same) _ _).2 h
  have eC : e (condK κ δ) = condK (e κ) (e δ) := Emb.eq₂ e (F := condK) (F' := condK) (by
    unfold condK IsStat SetModel.ClosedUnder SizeLt LeC IsInj IsFunc fins app ran prod opair; prove_same) κ δ
  have eR : e (towerRel (condK κ δ)) = towerRel (condK (e κ) (e δ)) := by
    rw [← eC]; exact Emb.eq₁ e (F := towerRel) (F' := towerRel) (by unfold towerRel Pr prod opair; prove_same) _
  have eS : e (fnS (condK κ δ) N) = fnS (condK (e κ) (e δ)) (e N) := by
    rw [← eC]; exact Emb.eq₂ e (F := fnS) (F' := fnS) (by unfold fnS IsFn IsFunc dom ran prod opair; prove_same) _ _
  have eG : e (genN (condK κ δ)) = genN (condK (e κ) (e δ)) := by
    rw [← eC]
    exact Emb.eq₁ e (F := genN) (F' := genN) (by unfold genN selN nm chk pfst psnd opair succ; prove_same) _
  have eK : ∀ x, e (chk x) = chk (e x) := Emb.eq₁ e (F := chk) (F' := chk) (by unfold chk opair; prove_same)
  have h2 : Forces (condK (e κ) (e δ)) (towerRel (condK (e κ) (e δ))) χ (e p)
      ![genN (condK (e κ) (e δ)), chk (fnS (condK (e κ) (e δ)) (e N))] := by
    have := (forces_map e χ _ _ p _).2 h1
    rw [show (fun i => e ((![genN ℙ.P, chk (fnS ℙ.P N)] : Fin 2 → V) i)) = ![e (genN ℙ.P), e (chk (fnS ℙ.P N))] from by
      funext i; fin_cases i <;> rfl] at this
    rwa [hP, hR, eR, eC, eG, eK, eS] at this
  -- a self-generic model that captures the condition
  obtain ⟨F, h3, h4, -, ⟨htp, htN, -⟩, -⟩ := exists_frame' (a := e p) (b := e N) (c := e p) (d := e p) (e := e p)
    (τ := fun i : Fin 0 => i.elim0)
    ((Emb.iff₁ e (P := IsSupercompact) (P' := IsSupercompact) (by unfold IsSupercompact IsOrd; prove_same) δ).2 hδ)
    (hκ.imp (congrArg e) fun h => (Emb.iff₁ e (P := IsOmega1) (P' := IsOmega1) (by
      unfold IsOmega1 IsOrd LeC IsInj IsFunc app ran prod opair; prove_same) _).2 h)
    hΘ hrefl hclosed hTΘ (eM (by simp [T])) ⟨eM (by simp [T]), eM (by simp [T]), eM (by simp [T]), eM (by simp [T]),
      eM (by simp [T])⟩ fun i => i.elim0
  have hF : condK (e κ) (e δ) = F.P := by rw [← h3, ← h4]
  rw [hF] at h2
  have hpF : e p ∈ F.P := hF ▸ eC ▸ eM hpP
  obtain ⟨K, X₀, hX₀, hcap⟩ := Frame.exists_generic_captures hpF
  have h𝒳 : ∀ {t : W}, F.IsPar t → t ∈ Frame.𝒳 K := fun h =>
    Frame.mem_𝒳_of hX₀ (Frame.const_mem hX₀ h.2) (F.Vsl_subset _ h.1)
  let p' : Frame.𝒳 K := ⟨e p, h𝒳 htp⟩
  let N' : Frame.𝒳 K := ⟨e N, h𝒳 htN⟩
  have hpG : p' ∈ Frame.G K := Frame.mem_G.2 ⟨hpF, X₀, hX₀, Frame.const_mem hX₀ htp.2, hcap⟩
  have h5 := Frame.realize_of_forces hpG χ ![genN (Frame.P𝒳 K).P, chk (fnS (Frame.P𝒳 K).P N')] (by
    rw [show (fun i => ((![genN (Frame.P𝒳 K).P, chk (fnS (Frame.P𝒳 K).P N')] : Fin 2 → Frame.𝒳 K) i : W)) =
      ![((genN (Frame.P𝒳 K).P : Frame.𝒳 K) : W), ((chk (fnS (Frame.P𝒳 K).P N') : Frame.𝒳 K) : W)] from by
        funext i; fin_cases i <;> rfl, Frame.coe_genN, Frame.coe_chk, Frame.coe_fnS]
    exact h2)
  exact (hχ ⟨(Frame.G K).Ext⟩ _).2 h5 (Frame.exists_isColl N')

/-- The generic ultrapower by a stationary tower at a supercompact cardinal is well founded: it has a
Mostowski collapse, and only one. -/
theorem existsUnique_isCollapse [Countable V] {δ : V} (hδ : IsSupercompact δ) {ℙ : ForcingNotion V}
    (hℙ : IsTower δ ℙ) (J : Generic ℙ) :
    ∃! π : (J.uf hℙ).Ult → J.Ext, J.IsCollapse hℙ π :=
  Generic.existsUnique_isCollapse hℙ fun l _ => exists_isColl_gen hδ hℙ J (Vs l)

end UltimateL
