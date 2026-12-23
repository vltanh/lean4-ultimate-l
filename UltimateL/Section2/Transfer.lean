module

public import UltimateL.Section2.MainTheorem

/-!
# From the generic ultrapower to a reflecting model

`J` is a generic filter on one of the towers and `π` the collapse of its ultrapower. The restriction of `π` to the functions
with values in a transitive set is the internal collapse of `V[J]` (`IsCollapse.exists_isColl`). A counterexample to the main
theorem in `V[J]` is forced by a condition in `J`, and is transferred to an elementary extension of `V` with a reflecting
stage, where `false_of_forced` applies (`realize_of_box_ult`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- Finitely many elements belong to a common set. -/
theorem exists_mem_of_fin : ∀ {n : ℕ} (t : Fin n → V), ∃ T : V, ∀ i, t i ∈ T
  | 0, _ => ⟨∅, fun i => i.elim0⟩
  | n + 1, t => by
    obtain ⟨T, hT⟩ := exists_mem_of_fin fun i : Fin n => t i.castSucc
    exact ⟨T ∪ upair (t (Fin.last n)) (t (Fin.last n)), Fin.lastCases (mem_union.2 (.inr (by simp))) fun i =>
      mem_union.2 (.inl (hT i))⟩

namespace Generic

variable {δ : V} {ℙ : ForcingNotion V}

theorem exists_forces₃ (J : Generic ℙ) (χ : L.BoundedFormula Empty 3) {a b c : V}
    (h : χ.Realize Empty.elim ![J.val a, J.val b, J.val c]) : ∃ p, p ∈ J ∧ Forces ℙ.P ℙ.R χ p ![a, b, c] :=
  (J.realize_iff χ ![a, b, c]).1 (by
    rwa [show (fun i => J.val ((![a, b, c] : Fin 3 → V) i)) = ![J.val a, J.val b, J.val c] from by
      funext i; fin_cases i <;> rfl])

/-- The Mostowski collapse of the generic ultrapower, restricted to the functions with values in a transitive set, is the
internal collapse of the generic extension. -/
theorem IsCollapse.exists_isColl {J : Generic ℙ} {h : IsTower δ ℙ} {π : (J.uf h).Ult → J.Ext} (hπ : J.IsCollapse h π)
    {N : V} (hN : IsTrans N) (h0 : ∃ x, x ∈ N) : ∃ c : J.Ext, IsColl J.gen (J.chkEmb (fnS ℙ.P N)) c ∧
      ∀ f : (J.uf h).Fnc, f.1 ∈ fnS ℙ.P N → app c (J.chkEmb f.1) = π ((J.uf h).cls f) := by
  obtain ⟨g, hg⟩ := hπ.amenable (fnS ℙ.P N)
  have key : ∀ f : (J.uf h).Fnc, f.1 ∈ fnS ℙ.P N → app g (J.chkEmb f.1) = π ((J.uf h).cls f) := fun f hf =>
    ext fun z => by
      rw [mem_app]
      exact ⟨fun ⟨y, h1, h2⟩ => (hg f hf y).1 h1 ▸ h2, fun h1 => ⟨_, (hg f hf _).2 rfl, h1⟩⟩
  refine ⟨g, J.isColl_iff.2 fun f hf hfJ z => ?_, key⟩
  let f₀ : (J.uf h).Fnc := ⟨f, dom f, hfJ, (mem_fnS.1 hf).2.1⟩
  rw [show app g (J.chkEmb f) = _ from key f₀ hf]
  constructor
  · intro hz
    obtain ⟨y, rfl⟩ := hπ.trans _ z hz
    obtain ⟨f₁, rfl⟩ := (J.uf h).cls_surjective y
    obtain ⟨c, hc, h1, h2, h3⟩ := TowerUF.cls_mem.1 ((hπ.mem_iff _ _).1 hz)
    -- a function with values in `N` that represents the same element
    let k : V := lam (dom f₁.1) fun x => sUnion (upair (app f₁.1 x) (app f₁.1 x) ∩ N)
    have hk : IsFn k (dom f₁.1) := isFn_lam _
    let f₂ : (J.uf h).Fnc := ⟨k, _, f₁.dm_mem, hk⟩
    have hdm : f₂.dm = f₁.dm := hk.dom_eq
    have h4 : ∀ x, x ∈ c → f₂.ev x = f₁.ev x := fun x hx => by
      have h5 : f₁.ev x ∈ N := hN _ ((mem_fnS.1 hf).2.2 _ (h2.2 x hx)) _ (h3 x hx)
      rw [TowerUF.Fnc.ev, hdm]
      exact (app_lam (h1.2 x hx)).trans (sUnion_upair_inter h5)
    have h5 : (J.uf h).cls f₂ = (J.uf h).cls f₁ := TowerUF.cls_eq.2 ⟨c, hc, hdm ▸ h1, h1, h4⟩
    have h6 : k ∈ fnS ℙ.P N := mem_fnS.2 ⟨hk.dom_eq ▸ J.mem_P f₁.dm_mem, hk.dom_eq ▸ hk, fun x hx => by
      rw [hk.dom_eq] at hx
      rw [show app k x = _ from app_lam hx]
      by_cases h7 : app f₁.1 x ∈ N
      · rwa [sUnion_upair_inter h7]
      · rw [sUnion_upair_inter_of_notMem h7]; exact hN.empty_mem h0⟩
    refine ⟨k, h6, hk.dom_eq ▸ f₁.dm_mem, J.er_gen.2 ⟨c, hc, by
      rw [show dom k = _ from hk.dom_eq]; exact h1, h2, fun x hx => ?_⟩, ?_⟩
    · change f₂.ev x ∈ f₀.ev x
      rw [h4 x hx]; exact h3 x hx
    · rw [← h5]; exact (key f₂ h6).symm
  · rintro ⟨f', h1, h2, h3, rfl⟩
    let f₁ : (J.uf h).Fnc := ⟨f', dom f', h2, (mem_fnS.1 h1).2.1⟩
    rw [show app g (J.chkEmb f') = _ from key f₁ h1]
    exact (hπ.mem_iff _ _).2 (TowerUF.cls_mem.2 (J.er_gen.1 h3))

end Generic

end SetModel

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem _root_.SetModel.box_const {M : Type u} [L.Structure M] [IsZFC M] {φ : L.BoundedFormula Empty 1} {κ b : M} :
    Box κ φ (fun _ => b) ↔ Box κ φ ![b] := by
  rw [show ![b] = fun _ => b from by funext i; fin_cases i; rfl]

/-- The main technical theorem, for a function `h` that represents the cardinal of the box modality. -/
theorem realize_of_box_ult [Countable V] {δ κ : V} (hδ : IsSupercompact δ) (hκ : κ = δ ∨ IsOmega1 κ)
    {φ : L.BoundedFormula Empty 1} (hφ : IsPi2 φ) {ℙ : ForcingNotion V} (hℙ : IsTower δ ℙ) (hP : ℙ.P = condK κ δ)
    (hR : ℙ.R = towerRel (condK κ δ)) (J : Generic ℙ) {π : (J.uf hℙ).Ult → J.Ext} (hπ : J.IsCollapse hℙ π)
    (f h : (J.uf hℙ).Fnc) (hbox : Box ((J.uf hℙ).cls h) φ ![(J.uf hℙ).cls f])
    (hcase : IsOmega1 ((J.uf hℙ).cls h) ∨ κ = δ ∧ π ((J.uf hℙ).cls h) = J.val (chk δ)) :
    φ.Realize Empty.elim ![π ((J.uf hℙ).cls f)] := by
  by_contra hcon
  -- the counterexample, as a tuple of values of names
  obtain ⟨m, ι, ψ, hψ, hφψ⟩ := hφ.exists_sigma1
  rw [hφψ] at hcon
  push Not at hcon
  obtain ⟨U, hU, hnψ⟩ := hcon
  choose τ hτ using fun i => J.val_surjective (U i)
  obtain rfl : (fun i => J.val (τ i)) = U := funext hτ
  -- the internal collapse
  obtain ⟨l, -, hl, hfh, -⟩ := exists_isAlg_mem (opair f.1 h.1)
  have hltr := isTrans_Vs hl.1
  have hfl : f.1 ∈ Vs l := hltr _ (hltr _ hfh (upair f.1 h.1) (by simp [opair])) _ (by simp)
  have hhl : h.1 ∈ Vs l := hltr _ (hltr _ hfh (upair f.1 h.1) (by simp [opair])) _ (by simp)
  have hS : ∀ q : (J.uf hℙ).Fnc, q.1 ∈ Vs l → q.1 ∈ fnS ℙ.P (Vs l) := fun q hq =>
    mem_fnS.2 ⟨J.mem_P q.dm_mem, q.isFn, fun x _ => app_mem_Vs hl hq⟩
  obtain ⟨c, hc, hcv⟩ := hπ.exists_isColl hltr ⟨_, hfl⟩
  obtain ⟨cn, rfl⟩ := J.val_surjective c
  obtain ⟨χ₁, hχ₁⟩ := UP.isColl.{u}
  obtain ⟨χ₂, hχ₂⟩ := UP.app_eq.{u}
  obtain ⟨q₁, hq₁, k₁⟩ := J.exists_forces₃ χ₁ ((hχ₁ ⟨J.Ext⟩ ![J.gen, J.chkEmb (fnS ℙ.P (Vs l)), J.val cn]).1 hc)
  obtain ⟨q₂, hq₂, k₂⟩ := J.exists_forces₃ χ₂ ((hχ₂ ⟨J.Ext⟩ ![J.val cn, J.chkEmb f.1, J.val (τ (ι 0))]).1
    ((hcv f (hS f hfl)).trans (hU 0).symm))
  obtain ⟨q₃, hq₃, k₃⟩ := (J.realize_iff (∼ψ) τ).1 hnψ
  -- the hypothesis on the box modality, by Łoś's theorem
  obtain ⟨q₄, hq₄, k₄, k₄'⟩ : ∃ q, q ∈ J ∧ (Pr q h.dm ∧ Pr q f.dm) ∧ ∀ x, x ∈ q → Box (h.ev x) φ ![f.ev x] := by
    obtain ⟨χ, h1, h2⟩ := DP2.box (V := V) (W := (J.uf hℙ).Ult) φ (m := 2) (f := fun c => c 0) (f' := fun c => c 0)
      (a := fun _ c => c 1) (a' := fun _ c => c 1) (.var _) fun _ => .var _
    obtain ⟨q, hq, h4, h5⟩ := ((J.uf hℙ).los χ ![h, f]).1 ((h2 _).1 (by
      change Box ((J.uf hℙ).cls h) φ fun _ => (J.uf hℙ).cls f
      exact box_const.2 hbox))
    refine ⟨q, hq, ⟨h4 0, h4 1⟩, fun x hx => ?_⟩
    exact box_const.1 ((h1 _).2 (h5 x hx))
  obtain ⟨q₅, hq₅, k₅⟩ : ∃ q, q ∈ J ∧ ((Pr q h.dm ∧ ∀ x, x ∈ q → IsOmega1 (h.ev x)) ∨
      κ = δ ∧ Forces ℙ.P ℙ.R χ₂ q ![cn, chk h.1, chk δ]) := by
    rcases hcase with h1 | ⟨h1, h2⟩
    · obtain ⟨χ, h3, h4⟩ : DP2 (fun c : Fin 1 → V => IsOmega1 (c 0)) fun c : Fin 1 → (J.uf hℙ).Ult => IsOmega1 (c 0) := by
        unfold IsOmega1 IsOrd LeC IsInj IsFunc app ran prod opair; prove_same
      obtain ⟨q, hq, h5, h6⟩ := ((J.uf hℙ).los χ ![h]).1 ((h4 _).1 h1)
      exact ⟨q, hq, .inl ⟨h5 0, fun x hx => (h3 _).2 (h6 x hx)⟩⟩
    · obtain ⟨q, hq, h3⟩ := J.exists_forces₃ χ₂ ((hχ₂ ⟨J.Ext⟩ ![J.val cn, J.chkEmb h.1, J.val (chk δ)]).1
        ((hcv h (hS h hhl)).trans h2))
      exact ⟨q, hq, .inr ⟨h1, h3⟩⟩
  -- a common extension
  obtain ⟨p, hp, hp1, hp2, hp3, hp4, hp5⟩ : ∃ p, p ∈ J ∧ Le ℙ.P ℙ.R p q₁ ∧ Le ℙ.P ℙ.R p q₂ ∧ Le ℙ.P ℙ.R p q₃ ∧
      Le ℙ.P ℙ.R p q₄ ∧ Le ℙ.P ℙ.R p q₅ := by
    obtain ⟨a, ha, a1, a2⟩ := J.dir hq₁ hq₂
    obtain ⟨b, hb, b1, b2⟩ := J.dir ha hq₃
    obtain ⟨c, hc, c1, c2⟩ := J.dir hb hq₄
    obtain ⟨d, hd, d1, d2⟩ := J.dir hc hq₅
    have e1 := ℙ.isPoset.trans d1 c1
    exact ⟨d, hd, ℙ.isPoset.trans e1 (ℙ.isPoset.trans b1 a1), ℙ.isPoset.trans e1 (ℙ.isPoset.trans b1 a2),
      ℙ.isPoset.trans e1 b2, ℙ.isPoset.trans d1 c2, d2⟩
  have hpr : ∀ {q}, Le ℙ.P ℙ.R p q → Pr p q := fun h => hℙ.pr h
  have hev : ∀ {q} (r : (J.uf hℙ).Fnc), Pr q r.dm → ∀ x, r.ev (x ∩ sUnion q) = kk x r.1 := fun r h x => r.ev_inter h
  have hbox' : ∀ x, x ∈ p → Box (kk x h.1) φ ![kk x f.1] := fun x hx => by
    have := k₄' _ ((hpr hp4).2 x hx)
    rwa [hev h k₄.1, hev f k₄.2] at this
  have hcase' : (∀ x, x ∈ p → IsOmega1 (kk x h.1)) ∨ κ = δ ∧ Forces ℙ.P ℙ.R χ₂ p ![cn, chk h.1, chk δ] :=
    k₅.imp (fun h1 x hx => by
      have := h1.2 _ ((hpr hp5).2 x hx)
      rwa [hev h h1.1] at this) fun h1 => ⟨h1.1, h1.2.mono ℙ.isPoset hp5⟩
  have hpP := J.mem_P hp
  have r₁ := k₁.mono ℙ.isPoset hp1
  have r₂ := k₂.mono ℙ.isPoset hp2
  have r₃ := k₃.mono ℙ.isPoset hp3
  have hpf := (hpr hp4).trans k₄.2
  have hph := (hpr hp4).trans k₄.1
  have hfS := hS f hfl
  have hhS := hS h hhl
  -- transfer to a model with a reflecting stage
  obtain ⟨T₀, hT₀⟩ := exists_mem_of_fin τ
  let T : V := T₀ ∪ (upair δ p ∪ (upair f.1 h.1 ∪ upair (Vs l) cn))
  obtain ⟨W, _, _, _, e, Θ, hΘ, hTΘ, hclosed, hrefl⟩ := exists_reflecting_extension hδ.isInacc.1 T
  have hmemT : ∀ {x}, x ∈ T → e x ∈ e T := fun h => (Emb.iff₂ e (P := (· ∈ ·)) (P' := (· ∈ ·)) (by prove_same) _ _).2 h
  have ePr : ∀ {a b}, Pr a b → Pr (e a) (e b) := fun h => (Emb.iff₂ e (P := Pr) (P' := Pr) (by unfold Pr; prove_same) _ _).2 h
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
  have eD : ∀ x, e (dom x) = dom (e x) := Emb.eq₁ e (F := dom) (F' := dom) (by unfold dom opair; prove_same)
  have eM : ∀ {x y}, x ∈ y → e x ∈ e y := fun h => (Emb.iff₂ e (P := (· ∈ ·)) (P' := (· ∈ ·)) (by prove_same) _ _).2 h
  have eF : ∀ {k : ℕ} (χ : L.BoundedFormula Empty k) (v : Fin k → V), Forces ℙ.P ℙ.R χ p v →
      Forces (condK (e κ) (e δ)) (towerRel (condK (e κ) (e δ))) χ (e p) fun i => e (v i) := fun χ v h => by
    have := (forces_map e χ _ _ p v).2 h
    rwa [hP, hR, eR, eC] at this
  have eF₃ : ∀ (χ : L.BoundedFormula Empty 3) {a b c : V}, Forces ℙ.P ℙ.R χ p ![a, b, c] →
      Forces (condK (e κ) (e δ)) (towerRel (condK (e κ) (e δ))) χ (e p) ![e a, e b, e c] := fun χ {a b c} h => by
    have := eF χ _ h
    rwa [show (fun i => e ((![a, b, c] : Fin 3 → V) i)) = ![e a, e b, e c] from by funext i; fin_cases i <;> rfl] at this
  have eO : ∀ {x}, IsOmega1 x → IsOmega1 (e x) := fun h =>
    (Emb.iff₁ e (P := IsOmega1) (P' := IsOmega1) (by
      unfold IsOmega1 IsOrd LeC IsInj IsFunc app ran prod opair; prove_same) _).2 h
  rw [hP] at hpP hfS hhS
  have hbox'' : ∀ x, x ∈ e p → Box (kk x (e h.1)) φ ![kk x (e f.1)] := by
    have h1 := DP2.all (P := fun (c : Fin 3 → V) x => x ∈ c 0 → Box (kk x (c 1)) φ fun _ => kk x (c 2))
      (P' := fun (c : Fin 3 → W) x => x ∈ c 0 → Box (kk x (c 1)) φ fun _ => kk x (c 2))
      ((DP2.mem (.var _) (.var _)).imp (DP2.box φ (by unfold kk app dom ran opair; prove_same) fun _ => by
        unfold kk app dom ran opair; prove_same))
    have h2 := (h1.map e ![p, h.1, f.1]).2 fun x hx => box_const.2 (hbox' x hx)
    exact fun x hx => box_const.1 (h2 x hx)
  refine false_of_forced (V := W) (δ := e δ) (κ := e κ) (T := e T) (p := e p) (f := e f.1) (h := e h.1) (N := e (Vs l))
    (cn := e cn) (τ := fun i => e (τ i)) (i₀ := ι 0) (φ := φ) (ψ := ψ) (χ₁ := χ₁) (χ₂ := χ₂)
    ((Emb.iff₁ e (P := IsSupercompact) (P' := IsSupercompact) (by unfold IsSupercompact IsOrd; prove_same) δ).2 hδ)
    (hκ.imp (congrArg e) eO) hΘ hrefl hclosed hTΘ (hmemT (by simp [T])) ⟨hmemT (by simp [T]), hmemT (by simp [T]),
      hmemT (by simp [T]), hmemT (by simp [T]), hmemT (by simp [T])⟩ (fun i => hmemT (mem_union.2 (.inl (hT₀ i))))
    (eC ▸ eM hpP) ((Emb.iff₁ e (P := SetModel.IsTrans) (P' := SetModel.IsTrans) (by
      unfold SetModel.IsTrans; prove_same) (Vs l)).2 hltr) (eS ▸ eM hfS) (eS ▸ eM hhS) (eD f.1 ▸ ePr hpf)
    (eD h.1 ▸ ePr hph) hψ (fun M _ v hv U hU => (hφψ M v).1 hv U fun i => by rw [Subsingleton.elim i 0]; exact hU) hbox''
    hχ₁ hχ₂ ?_ ?_ (eF (∼ψ) τ r₃) ?_
  · have := eF₃ (a := genN (condK κ δ)) (b := chk (fnS (condK κ δ) (Vs l))) (c := cn) χ₁ (by rw [← hP]; exact r₁)
    rwa [eG, eK, eS] at this
  · have := eF₃ χ₂ r₂
    rwa [eK] at this
  · refine hcase'.imp (fun h1 => ?_) fun ⟨h1, h2⟩ => ⟨congrArg e h1, ?_⟩
    · exact (Emb.iff₂ e (P := fun p h => ∀ x, x ∈ p → IsOmega1 (kk x h)) (P' := fun p h => ∀ x, x ∈ p → IsOmega1 (kk x h)) (by
        unfold IsOmega1 IsOrd kk LeC IsInj IsFunc app dom ran prod opair; prove_same) p h.1).2 h1
    · have := eF₃ χ₂ h2
      rwa [eK, eK] at this

end UltimateL
