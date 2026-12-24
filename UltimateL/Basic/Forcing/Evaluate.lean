module

public import UltimateL.Basic.SetTheory.Collapse
public import UltimateL.Basic.SetTheory.Skolem
public import UltimateL.Basic.Forcing.ExtensionZFC

/-!
# Evaluation of names

`ev g t` is the value of the name `t` for the set of conditions `g`, computed inside a model that
contains both. If `e` is an end embedding of `W` in `U` and the image of a generic filter `G` over `W` is given by a
set `g` of `U`, then the map that sends the value of a name `t` in `W[G]` to `ev g (e t)` is an end
embedding of `W[G]` in `U` that extends `e` (`Generic.evEmb`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

open Classical in
/-- One step of the evaluation of a name, from the values of the names in its transitive closure. -/
noncomputable def evStep (g t h : V) : V :=
  if t = chk (psnd t) then psnd t else if t = nm (psnd t) then
    repl (sep (dom (psnd t)) fun c => ∃ s, s ∈ g ∧ opair c s ∈ psnd t) (app h) else ∅

@[defn] protected theorem DT.evStep {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DT fun c => evStep (f c) (g c) (h c) := by
  classical
  unfold SetModel.evStep
  exact DT.ite (by prove_def) (by prove_def) (DT.ite (by prove_def) (by prove_def) (by prove_def))

/-- The value of the name `t` for the set of conditions `g`. -/
noncomputable def ev (g t : V) : V := recT (evStep g) t

@[defn] protected theorem DT.ev {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => ev (f c) (g c) := by unfold SetModel.ev; prove_def

theorem ev_eq (g t : V) : ev g t = evStep g t (lam (tc t) (ev g)) := recT_eq t

@[simp] theorem ev_chk (g x : V) : ev g (chk x) = x := by
  rw [ev_eq, evStep, ite_eq_left] <;> simp [chk]

theorem mem_ev_nm {g τ u : V} : u ∈ ev g (nm τ) ↔ ∃ c s, s ∈ g ∧ opair c s ∈ τ ∧ u = ev g c := by
  have h1 : psnd (nm τ) = τ := by simp [nm]
  rw [ev_eq, evStep, h1, ite_eq_right (nm_ne_chk τ τ), ite_eq_left rfl, mem_repl]
  have h2 : ∀ c, c ∈ sep (dom τ) (fun c => ∃ s, s ∈ g ∧ opair c s ∈ τ) ↔ c ∈ dom τ ∧ ∃ s, s ∈ g ∧ opair c s ∈ τ :=
    fun c => mem_sep
  have h3 : ∀ c s, opair c s ∈ τ → c ∈ tc (nm τ) := fun c s h => by
    have h4 : τ ∈ tc (nm τ) := isTrans_tc _ (upair (succ ∅) τ) (subset_tc _ _ (by simp [nm, opair])) _ (by simp)
    exact isTrans_tc _ _ (isTrans_tc _ _ (isTrans_tc _ _ h4 _ h) (upair c c) (by simp [opair])) _ (by simp)
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨-, s, hs, h⟩ := (h2 c).1 hc
    exact ⟨c, s, hs, h, app_lam (h3 c s h)⟩
  · rintro ⟨c, s, hs, h, rfl⟩
    exact ⟨c, (h2 c).2 ⟨mem_dom.2 ⟨s, h⟩, s, hs, h⟩, (app_lam (h3 c s h)).symm⟩

theorem ev_of_ne {g t : V} (h1 : ∀ x, t ≠ chk x) (h2 : ∀ x, t ≠ nm x) : ev g t = ∅ := by
  rw [ev_eq, evStep, ite_eq_right (h1 _), ite_eq_right (h2 _)]

end Defs

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] (e : EndEmb W U)

section Z

variable [IsZT W] [IsZT U]

@[simp] theorem map_chk (x : W) : e (chk x) = chk (e x) := by simp [chk]

@[simp] theorem map_nm (x : W) : e (nm x) = nm (e x) := by simp [nm]

theorem nE_iff {P a : W} {c s : U} : NE (e P) (e a) c s ↔ ∃ c' s', c = e c' ∧ s = e s' ∧ NE P a c' s' := by
  constructor
  · rintro ⟨hs, ⟨τ, h, h1⟩ | ⟨x, y, h, rfl, hy⟩⟩
    · obtain ⟨y, z, h2, h3, rfl⟩ := e.opair_eq h
      obtain ⟨c, s, h4, rfl, rfl⟩ := e.opair_mem.1 h1
      rw [← e.map_empty, ← e.map_succ, e.eq_iff] at h3
      exact ⟨c, s, rfl, rfl, e.mem_iff.1 hs, .inl ⟨z, by rw [h2, ← h3]; rfl, h4⟩⟩
    · obtain ⟨u, z, h2, h3, rfl⟩ := e.opair_eq h
      obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
      obtain ⟨s, hs', rfl⟩ := e.mem_map.1 hs
      rw [← e.map_empty, e.eq_iff] at h3
      exact ⟨chk y, s, by simp, rfl, hs', .inr ⟨z, y, by rw [h2, ← h3]; rfl, rfl, hy'⟩⟩
  · rintro ⟨c, s, rfl, rfl, hs, ⟨τ, rfl, h⟩ | ⟨x, y, rfl, rfl, hy⟩⟩
    · exact ⟨e.mem_iff.2 hs, .inl ⟨e τ, by simp, by rw [← e.map_opair, e.mem_iff]; exact h⟩⟩
    · exact ⟨e.mem_iff.2 hs, .inr ⟨e x, e y, by simp, by simp, e.mem_iff.2 hy⟩⟩

@[simp] theorem le_iff {P R q p : W} : Le (e P) (e R) (e q) (e p) ↔ Le P R q p := by
  unfold Le; rw [← e.map_opair, e.mem_iff, e.mem_iff, e.mem_iff]

/-- Forced equality is upward absolute. -/
theorem fEq {P R p a b : W} (h : FEq P R p a b) : FEq (e P) (e R) (e p) (e a) (e b) := by
  obtain ⟨S, hS, h⟩ := h
  have hm : ∀ {p a b : W}, opair (e p) (opair (e a) (e b)) ∈ e S ↔ opair p (opair a b) ∈ S := fun {p a b} => by
    rw [← e.map_opair, ← e.map_opair, e.mem_iff]
  refine ⟨e S, fun p' a' b' h' => ?_, hm.2 h⟩
  obtain ⟨p, z, h1, rfl, h2⟩ := e.opair_mem.1 h'
  obtain ⟨a, b, rfl, rfl, rfl⟩ := e.opair_eq h2.symm
  obtain ⟨hp, m1, m2⟩ := hS p a b h1
  refine ⟨e.mem_iff.2 hp, fun c' s' q' hc hqp hqs => ?_, fun c' s' q' hc hqp hqs => ?_⟩
  · obtain ⟨c, s, rfl, rfl, hc'⟩ := e.nE_iff.1 hc
    obtain ⟨q, -, rfl⟩ := e.mem_map.1 hqp.1
    obtain ⟨r, d, t, h3, h4, h5, h6⟩ := m1 c s q hc' (e.le_iff.1 hqp) (e.le_iff.1 hqs)
    exact ⟨e r, e d, e t, e.le_iff.2 h3, e.nE_iff.2 ⟨d, t, rfl, rfl, h4⟩, e.le_iff.2 h5, hm.2 h6⟩
  · obtain ⟨c, s, rfl, rfl, hc'⟩ := e.nE_iff.1 hc
    obtain ⟨q, -, rfl⟩ := e.mem_map.1 hqp.1
    obtain ⟨r, d, t, h3, h4, h5, h6⟩ := m2 c s q hc' (e.le_iff.1 hqp) (e.le_iff.1 hqs)
    exact ⟨e r, e d, e t, e.le_iff.2 h3, e.nE_iff.2 ⟨d, t, rfl, rfl, h4⟩, e.le_iff.2 h5, hm.2 h6⟩

end Z

variable [IsZFC W] [IsZFC U]

@[simp] theorem map_pfst (x : W) : e (pfst x) = pfst (e x) := by
  by_cases h : ∃ a b, x = opair a b
  · obtain ⟨a, b, rfl⟩ := h; simp
  · rw [pfst_of_ne h, pfst_of_ne fun ⟨a, b, h'⟩ => let ⟨y, z, h2, _⟩ := e.opair_eq h'; h ⟨y, z, h2⟩, e.map_empty]

@[simp] theorem map_psnd (x : W) : e (psnd x) = psnd (e x) := by
  by_cases h : ∃ a b, x = opair a b
  · obtain ⟨a, b, rfl⟩ := h; simp
  · rw [psnd_of_ne h, psnd_of_ne fun ⟨a, b, h'⟩ => let ⟨y, z, h2, _⟩ := e.opair_eq h'; h ⟨y, z, h2⟩, map_empty]

@[simp] theorem map_ev (g t : W) : e (ev g t) = ev (e g) (e t) :=
  e.map_recT (H := evStep g) (H' := evStep (e g)) (fun x h => by
    have h1 : (e x = chk (psnd (e x))) ↔ x = chk (psnd x) := by rw [← map_psnd, ← map_chk, e.eq_iff]
    have h2 : (e x = nm (psnd (e x))) ↔ x = nm (psnd x) := by rw [← map_psnd, ← map_nm, e.eq_iff]
    by_cases h3 : x = chk (psnd x)
    · rw [evStep, evStep, ite_eq_left h3, ite_eq_left (h1.2 h3), map_psnd]
    by_cases h4 : x = nm (psnd x)
    · rw [evStep, evStep, ite_eq_right h3, ite_eq_right (fun h => h3 (h1.1 h)), ite_eq_left h4, ite_eq_left (h2.2 h4),
        e.map_repl (F' := app (e h)) fun w _ => by simp,
        e.map_sep (P := fun c => ∃ s, s ∈ g ∧ opair c s ∈ psnd x)
          (P' := fun c => ∃ s, s ∈ e g ∧ opair c s ∈ psnd (e x)) fun w _ => by
            rw [e.exists_mem]; simp [← map_psnd, ← map_opair],
        map_dom, map_psnd]
    · rw [evStep, evStep, ite_eq_right h3, ite_eq_right (fun h => h3 (h1.1 h)), ite_eq_right h4,
        ite_eq_right (fun h => h4 (h2.1 h)), map_empty]) t

end EndEmb

namespace Generic

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZT W] [IsZFC U]
  {ℙ : ForcingNotion W} (G : Generic ℙ)

/-- The embedding of a model in its generic extension. -/
noncomputable def chkEmb : EndEmb W G.Ext where
  toFun x := G.val (chk x)
  mem_iff' x y := by simp
  inj x y h := by simpa using h
  exists_eq' x u hu := by
    obtain ⟨y, -, h⟩ := G.mem_val_chk.1 hu
    exact ⟨y, h⟩

@[simp] theorem chkEmb_apply (x : W) : G.chkEmb x = G.val (chk x) := rfl

variable {G} (e : EndEmb W U) {g : U} (hg : ∀ q, e q ∈ g ↔ q ∈ G)

include hg

theorem mem_ev {b : W} {u : U} :
    u ∈ ev g (e b) ↔ ∃ c s, NE ℙ.P b c s ∧ s ∈ G ∧ u = ev g (e c) := by
  by_cases h1 : ∃ x, b = chk x
  · obtain ⟨x, rfl⟩ := h1
    rw [e.map_chk, ev_chk, e.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨s, hs⟩ := G.exists_mem
      exact ⟨chk y, s, NE_chk.2 ⟨G.mem_P hs, y, hy, rfl⟩, hs, by simp⟩
    · rintro ⟨c, s, h, -, rfl⟩
      obtain ⟨-, y, hy, rfl⟩ := NE_chk.1 h
      exact ⟨y, hy, by simp⟩
  by_cases h2 : ∃ x, b = nm x
  · obtain ⟨τ, rfl⟩ := h2
    rw [e.map_nm, mem_ev_nm]
    constructor
    · rintro ⟨c, s, hs, h, rfl⟩
      obtain ⟨c, s, h', rfl, rfl⟩ := e.opair_mem.1 h
      exact ⟨c, s, NE_nm.2 ⟨G.mem_P ((hg s).1 hs), h'⟩, (hg s).1 hs, rfl⟩
    · rintro ⟨c, s, h, hs, rfl⟩
      exact ⟨e c, e s, (hg s).2 hs, by rw [← e.map_opair, e.mem_iff]; exact (NE_nm.1 h).2, rfl⟩
  · rw [ev_of_ne (fun x h => ?_) fun x h => ?_]
    · refine iff_of_false (notMem_empty u) ?_
      rintro ⟨c, s, ⟨-, ⟨τ, h, -⟩ | ⟨x, -, h, -⟩⟩, -⟩
      · exact h2 ⟨τ, h⟩
      · exact h1 ⟨x, h⟩
    · obtain ⟨y, z, h3, h4, rfl⟩ := e.opair_eq h
      rw [← e.map_empty, e.eq_iff] at h4
      exact h1 ⟨z, by rw [h3, ← h4]; rfl⟩
    · obtain ⟨y, z, h3, h4, rfl⟩ := e.opair_eq h
      rw [← e.map_empty, ← e.map_succ, e.eq_iff] at h4
      exact h2 ⟨z, by rw [h3, ← h4]; rfl⟩

theorem ev_eq_iff {a b : W} : ev g (e a) = ev g (e b) ↔ G.val a = G.val b := by
  obtain ⟨T₁, ha, hT₁⟩ := exists_nclosed ℙ.P a
  obtain ⟨T₂, hb, hT₂⟩ := exists_nclosed ℙ.P b
  have hT : ∀ b, b ∈ T₁ ∪ T₂ → ∀ c s, NE ℙ.P b c s → c ∈ T₁ ∪ T₂ := fun b hb c s h =>
    mem_union.2 ((mem_union.1 hb).imp (fun hb => hT₁ b hb c s h) fun hb => hT₂ b hb c s h)
  replace ha : a ∈ T₁ ∪ T₂ := mem_union.2 (.inl ha)
  replace hb : b ∈ T₁ ∪ T₂ := mem_union.2 (.inr hb)
  generalize T₁ ∪ T₂ = T at ha hb hT
  -- equality of the values of the names in `T` is given by a set of `U`
  let S : W := sep (prod ℙ.P (prod T T)) fun z => ∃ p, ∃ c, ∃ d, z = opair p (opair c d) ∧ FEq ℙ.P ℙ.R p c d
  have hS : ∀ p c d, opair p (opair c d) ∈ S ↔ p ∈ ℙ.P ∧ (c ∈ T ∧ d ∈ T) ∧ FEq ℙ.P ℙ.R p c d := fun p c d => by
    rw [show S = sep (prod ℙ.P (prod T T)) fun z => ∃ p, ∃ c, ∃ d, z = opair p (opair c d) ∧ FEq ℙ.P ℙ.R p c d
      from rfl, mem_sep, opair_mem_prod, opair_mem_prod, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h => ⟨p, c, d, rfl, h⟩⟩
    rintro ⟨p', c', d', h, h'⟩
    simp only [opair_inj] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact h'
  have hE : ∀ c d, c ∈ T → d ∈ T → ((∃ p, p ∈ g ∧ opair p (opair (e c) (e d)) ∈ e S) ↔ G.val c = G.val d) :=
    fun c d hc hd => by
      rw [G.val_eq]
      constructor
      · rintro ⟨p, hp, h⟩
        obtain ⟨p, z, h', rfl, h2⟩ := e.opair_mem.1 h
        rw [← e.map_opair, e.eq_iff] at h2
        exact ⟨p, (hg p).1 hp, ((hS p c d).1 (h2 ▸ h')).2.2⟩
      · rintro ⟨p, hp, h⟩
        exact ⟨e p, (hg p).2 hp, by
          rw [← e.map_opair, ← e.map_opair, e.mem_iff]; exact (hS p c d).2 ⟨G.mem_P hp, ⟨hc, hd⟩, h⟩⟩
  have key : ∀ u : U, ∀ c, c ∈ e T → ev g c = u → ∀ d, d ∈ e T →
      (ev g d = u ↔ ∃ p, p ∈ g ∧ opair p (opair c d) ∈ e S) := by
    refine mem_induction (by prove_def) fun u ih c' hc' hu d' hd' => ?_
    obtain ⟨c, hc, rfl⟩ := e.mem_map.1 hc'
    obtain ⟨d, hd, rfl⟩ := e.mem_map.1 hd'
    rw [hE c d hc hd]
    subst hu
    -- the induction hypothesis for the possible elements of `c`
    have ih' : ∀ c₁ s d₁, NE ℙ.P c c₁ s → s ∈ G → d₁ ∈ T →
        (ev g (e d₁) = ev g (e c₁) ↔ G.val c₁ = G.val d₁) := fun c₁ s d₁ h1 h2 h3 => by
      have h4 := hT c hc c₁ s h1
      rw [← hE c₁ d₁ h4 h3]
      exact ih _ ((mem_ev e hg).2 ⟨c₁, s, h1, h2, rfl⟩) _ (e.mem_iff.2 h4) rfl _ (e.mem_iff.2 h3)
    constructor
    · intro h
      refine SetModel.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
      · obtain ⟨c₁, s, h1, h2, rfl⟩ := G.mem_val.1 hy
        have h3 : ev g (e c₁) ∈ ev g (e d) := h ▸ (mem_ev e hg).2 ⟨c₁, s, h1, h2, rfl⟩
        obtain ⟨d₁, s', h4, h5, h6⟩ := (mem_ev e hg).1 h3
        exact G.mem_val.2 ⟨d₁, s', h4, h5, (ih' c₁ s d₁ h1 h2 (hT d hd d₁ s' h4)).1 h6.symm⟩
      · obtain ⟨d₁, s, h1, h2, rfl⟩ := G.mem_val.1 hy
        have h3 : ev g (e d₁) ∈ ev g (e c) := h ▸ (mem_ev e hg).2 ⟨d₁, s, h1, h2, rfl⟩
        obtain ⟨c₁, s', h4, h5, h6⟩ := (mem_ev e hg).1 h3
        exact G.mem_val.2 ⟨c₁, s', h4, h5, ((ih' c₁ s' d₁ h4 h5 (hT d hd d₁ s h1)).1 h6).symm⟩
    · intro h
      refine SetModel.ext fun u => ⟨fun hu => ?_, fun hu => ?_⟩
      · obtain ⟨d₁, s, h1, h2, rfl⟩ := (mem_ev e hg).1 hu
        have h3 : G.val d₁ ∈ G.val c := h ▸ G.mem_val.2 ⟨d₁, s, h1, h2, rfl⟩
        obtain ⟨c₁, s', h4, h5, h6⟩ := G.mem_val.1 h3
        exact (mem_ev e hg).2 ⟨c₁, s', h4, h5, (ih' c₁ s' d₁ h4 h5 (hT d hd d₁ s h1)).2 h6.symm⟩
      · obtain ⟨c₁, s, h1, h2, rfl⟩ := (mem_ev e hg).1 hu
        have h3 : G.val c₁ ∈ G.val d := h ▸ G.mem_val.2 ⟨c₁, s, h1, h2, rfl⟩
        obtain ⟨d₁, s', h4, h5, h6⟩ := G.mem_val.1 h3
        exact (mem_ev e hg).2 ⟨d₁, s', h4, h5, ((ih' c₁ s d₁ h1 h2 (hT d hd d₁ s' h4)).2 h6).symm⟩
  rw [← hE a b ha hb, ← key _ (e a) (e.mem_iff.2 ha) rfl _ (e.mem_iff.2 hb)]
  exact eq_comm

/-- The embedding of a generic extension of `W` in `U` given by the evaluation of names. -/
noncomputable def evEmb : EndEmb G.Ext U where
  toFun := Quotient.lift (fun a => ev g (e a)) fun a b h => (ev_eq_iff e hg).2 (Quotient.sound h)
  mem_iff' x y := by
    obtain ⟨a, rfl⟩ := G.val_surjective x
    obtain ⟨b, rfl⟩ := G.val_surjective y
    change ev g (e a) ∈ ev g (e b) ↔ _
    rw [mem_ev e hg, G.mem_val]
    exact exists_congr fun c => exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => ev_eq_iff e hg
  inj x y h := by
    obtain ⟨a, rfl⟩ := G.val_surjective x
    obtain ⟨b, rfl⟩ := G.val_surjective y
    exact (ev_eq_iff e hg).1 h
  exists_eq' x u hu := by
    obtain ⟨a, rfl⟩ := G.val_surjective x
    obtain ⟨c, -, -, -, rfl⟩ := (mem_ev e hg).1 hu
    exact ⟨G.val c, rfl⟩

@[simp] theorem evEmb_val (a : W) : evEmb e hg (G.val a) = ev g (e a) := rfl

theorem evEmb_chk (x : W) : evEmb e hg (G.val (chk x)) = e x := by simp

end Generic

end SetModel
