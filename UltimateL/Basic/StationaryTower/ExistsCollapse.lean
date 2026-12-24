module

public import UltimateL.Basic.StationaryTower.InternalCollapse

/-!
# The collapse of a generic ultrapower and its internal approximations

`J` is a generic filter on a stationary tower. If the ultrapower has a Mostowski collapse `π`, then the restriction of `π` to
the functions with values in a transitive set is an internal collapse of `V[J]` (`Generic.IsCollapse.exists_isColl`).
Conversely, internal collapses for the sets `V_l` fit together into a collapse of the ultrapower, and it is unique
(`Generic.existsUnique_isCollapse`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The relation `f = f'` modulo `g`. -/
def Eqr (g f f' : V) : Prop := ∃ c, c ∈ g ∧ Pr c (dom f) ∧ Pr c (dom f') ∧ ∀ x, x ∈ c → kk x f = kk x f'

@[defn] protected theorem DP.eqr {g f h : (Fin n → V) → V} (hg : DT g) (hf : DT f) (hh : DT h) :
    DP fun c => Eqr (g c) (f c) (h c) := by unfold Eqr; prove_def

namespace Generic

variable {δ : V} {ℙ : ForcingNotion V}

theorem eqr_gen (G : Generic ℙ) {f f' : V} : Eqr G.gen (G.chkEmb f) (G.chkEmb f') ↔
    ∃ c, c ∈ G ∧ Pr c (dom f) ∧ Pr c (dom f') ∧ ∀ x, x ∈ c → kk x f = kk x f' := by
  let i := G.chkEmb
  have h : ∀ c, (Pr (i c) (dom (i f)) ∧ Pr (i c) (dom (i f')) ∧ ∀ x, x ∈ i c → kk x (i f) = kk x (i f')) ↔
      Pr c (dom f) ∧ Pr c (dom f') ∧ ∀ x, x ∈ c → kk x f = kk x f' := fun c => by
    rw [← i.map_dom, ← i.map_dom, i.pr_iff, i.pr_iff, i.forall_mem]
    simp only [← i.map_kk, i.eq_iff]
  constructor
  · rintro ⟨u, hu, h1⟩
    obtain ⟨c, hc, rfl⟩ := G.mem_gen.1 hu
    exact ⟨c, hc, (h c).1 h1⟩
  · rintro ⟨c, hc, h1⟩
    exact ⟨i c, G.chk_mem_gen.2 hc, (h c).2 h1⟩

variable {J : Generic ℙ} {h : IsTower δ ℙ}

theorem dom_mem_gen {f : V} : dom (J.chkEmb f) ∈ J.gen ↔ dom f ∈ J := by
  rw [← J.chkEmb.map_dom]; exact J.chk_mem_gen

end Generic

end ZF

section ZFC

variable [IsZFC V]

namespace Generic

variable {δ : V} {ℙ : ForcingNotion V}

variable {J : Generic ℙ} {h : IsTower δ ℙ}

/-- The function of the ultrapower given by a function in `fnS ℙ.P N`. -/
def toFnc (J : Generic ℙ) (h : IsTower δ ℙ) {N f : V} (hf : f ∈ fnS ℙ.P N) (hfJ : dom f ∈ J) : (J.uf h).Fnc :=
  ⟨f, dom f, hfJ, (mem_fnS.1 hf).2.1⟩

theorem mem_fnS_of (f : (J.uf h).Fnc) {l : V} (hl : IsLim l) (hf : f.1 ∈ Vs l) : f.1 ∈ fnS ℙ.P (Vs l) :=
  mem_fnS.2 ⟨J.mem_P f.dm_mem, f.isFn, fun _ _ => app_mem_Vs hl hf⟩

/-- An element of the class of a function with values in the transitive set `N` is the class of a function with values
in `N`. -/
theorem exists_fnS_of_mem {N : V} (hN : IsTrans N) (h0 : ∃ x, x ∈ N) {f f₁ : (J.uf h).Fnc} (hf : f.1 ∈ fnS ℙ.P N)
    (hff : (J.uf h).cls f₁ ∈ (J.uf h).cls f) : ∃ f₂ : (J.uf h).Fnc, f₂.1 ∈ fnS ℙ.P N ∧ (J.uf h).cls f₂ = (J.uf h).cls f₁ := by
  obtain ⟨c, hc, h1, h2, h3⟩ := TowerUF.cls_mem.1 hff
  let k : V := lam (dom f₁.1) fun x => sUnion (upair (app f₁.1 x) (app f₁.1 x) ∩ N)
  have hk : IsFn k (dom f₁.1) := isFn_lam _
  have hkd : dom k = dom f₁.1 := hk.dom_eq
  refine ⟨⟨k, _, f₁.dm_mem, hk⟩, mem_fnS.2 ⟨hkd ▸ J.mem_P f₁.dm_mem, hkd ▸ hk, fun x hx => ?_⟩,
    TowerUF.cls_eq.2 ⟨c, hc, ?_, h1, fun x hx => ?_⟩⟩
  · change x ∈ dom k at hx
    rw [hkd] at hx
    rw [show app k x = _ from app_lam hx]
    by_cases h7 : app f₁.1 x ∈ N
    · rwa [sUnion_upair_inter h7]
    · rw [sUnion_upair_inter_of_notMem h7]; exact hN.empty_mem h0
  · change Pr c (dom k); rw [hkd]; exact h1
  · have h5 : f₁.ev x ∈ N := hN _ ((mem_fnS.1 hf).2.2 _ (h2.2 x hx)) _ (h3 x hx)
    change app k (x ∩ sUnion (dom k)) = _
    rw [hkd]
    exact (app_lam (h1.2 x hx)).trans (sUnion_upair_inter h5)

/-- The internal collapse in terms of the ultrapower. -/
theorem mem_app_isColl {N : V} {c : J.Ext} (hc : IsColl J.gen (J.chkEmb (fnS ℙ.P N)) c)
    {f : (J.uf h).Fnc} (hf : f.1 ∈ fnS ℙ.P N) {z : J.Ext} : z ∈ app c (J.chkEmb f.1) ↔
      ∃ f' : (J.uf h).Fnc, f'.1 ∈ fnS ℙ.P N ∧ (J.uf h).cls f' ∈ (J.uf h).cls f ∧ z = app c (J.chkEmb f'.1) := by
  rw [J.isColl_iff.1 hc f.1 hf f.dm_mem z]
  constructor
  · rintro ⟨f', h1, h2, h3, rfl⟩
    exact ⟨J.toFnc h h1 h2, h1, TowerUF.cls_mem.2 (J.er_gen.1 h3), rfl⟩
  · rintro ⟨f', h1, h2, rfl⟩
    exact ⟨f'.1, h1, f'.dm_mem, J.er_gen.2 (TowerUF.cls_mem.1 h2), rfl⟩

/-- An internal collapse depends only on the class of a function. -/
theorem app_isColl_congr {N : V} {c : J.Ext} (hc : IsColl J.gen (J.chkEmb (fnS ℙ.P N)) c) {f f' : (J.uf h).Fnc}
    (hf : f.1 ∈ fnS ℙ.P N) (hf' : f'.1 ∈ fnS ℙ.P N)
    (e : (J.uf h).cls f = (J.uf h).cls f') : app c (J.chkEmb f.1) = app c (J.chkEmb f'.1) := ext fun z => by
  rw [mem_app_isColl hc hf, mem_app_isColl hc hf', e]

/-- An internal collapse is injective on the classes. -/
theorem app_isColl_inj {N : V} (hN : IsTrans N) (h0 : ∃ x, x ∈ N) {c : J.Ext}
    (hc : IsColl J.gen (J.chkEmb (fnS ℙ.P N)) c) {f f' : (J.uf h).Fnc} (hf : f.1 ∈ fnS ℙ.P N) (hf' : f'.1 ∈ fnS ℙ.P N)
    (e : app c (J.chkEmb f.1) = app c (J.chkEmb f'.1)) : (J.uf h).cls f = (J.uf h).cls f' := by
  let i := J.chkEmb
  let Q : J.Ext → Prop := fun v => ∀ a b, a ∈ i (fnS ℙ.P N) → b ∈ i (fnS ℙ.P N) → dom a ∈ J.gen → dom b ∈ J.gen →
    app c a = v → app c b = v → Eqr J.gen a b
  have hQ : ∀ {a b : (J.uf h).Fnc}, Eqr J.gen (i a.1) (i b.1) ↔ (J.uf h).cls a = (J.uf h).cls b := fun {a b} =>
    J.eqr_gen.trans (TowerUF.cls_eq (f := a) (g := b)).symm
  have key : ∀ v, Q v := fun v => by
    refine mem_induction (P := Q) (by prove_def) (fun v ih a b ha hb had hbd hav hbv => ?_) v
    obtain ⟨a, ha, rfl⟩ := i.mem_map.1 ha
    obtain ⟨b, hb, rfl⟩ := i.mem_map.1 hb
    have ha := i.mem_iff.1 ha
    have hb := i.mem_iff.1 hb
    let a' := J.toFnc h ha (dom_mem_gen.1 had)
    let b' := J.toFnc h hb (dom_mem_gen.1 hbd)
    refine (hQ (a := a') (b := b')).2 ?_
    -- one inclusion, for both orders
    have hsub : ∀ {a b : (J.uf h).Fnc}, a.1 ∈ fnS ℙ.P N → b.1 ∈ fnS ℙ.P N → app c (i a.1) = v → app c (i b.1) = v →
        ∀ y, y ∈ (J.uf h).cls a → y ∈ (J.uf h).cls b := fun {a b} ha hb hav hbv y hy => by
      obtain ⟨f₁, rfl⟩ := (J.uf h).cls_surjective y
      obtain ⟨g, hg, hg1⟩ := exists_fnS_of_mem hN h0 ha hy
      rw [← hg1] at hy ⊢
      have h1 : app c (i g.1) ∈ v := hav ▸ (mem_app_isColl hc ha).2 ⟨g, hg, hy, rfl⟩
      obtain ⟨g', hg', h2, h3⟩ := (mem_app_isColl hc hb).1 (hbv ▸ h1)
      have h4 := hQ.1 (ih _ h1 (i g.1) (i g'.1) (i.mem_iff.2 hg) (i.mem_iff.2 hg') (dom_mem_gen.2 g.dm_mem)
        (dom_mem_gen.2 g'.dm_mem) rfl h3.symm)
      rwa [h4]
    exact SetModel.ext fun y => ⟨hsub (a := a') (b := b') ha hb hav hbv y, hsub (a := b') (b := a') hb ha hbv hav y⟩
  exact hQ.1 (key _ _ _ (i.mem_iff.2 hf) (i.mem_iff.2 hf') (dom_mem_gen.2 f.dm_mem) (dom_mem_gen.2 f'.dm_mem) rfl e.symm)

/-- Internal collapses for two transitive sets agree. -/
theorem app_isColl_eq {N N' : V} (hN : IsTrans N) (h0 : ∃ x, x ∈ N) (hNN : N ⊆ N') {c c' : J.Ext}
    (hc : IsColl J.gen (J.chkEmb (fnS ℙ.P N)) c) (hc' : IsColl J.gen (J.chkEmb (fnS ℙ.P N')) c') {f : (J.uf h).Fnc}
    (hf : f.1 ∈ fnS ℙ.P N) : app c (J.chkEmb f.1) = app c' (J.chkEmb f.1) := by
  let i := J.chkEmb
  have hS : ∀ {f}, f ∈ fnS ℙ.P N → f ∈ fnS ℙ.P N' := fun hf =>
    let ⟨h1, h2, h3⟩ := mem_fnS.1 hf; mem_fnS.2 ⟨h1, h2, fun x hx => hNN _ (h3 x hx)⟩
  let Q : J.Ext → Prop := fun v => ∀ a, a ∈ i (fnS ℙ.P N) → dom a ∈ J.gen → app c a = v → app c' a = v
  have key : ∀ v, Q v := fun v => by
    refine mem_induction (P := Q) (by prove_def) (fun v ih a ha had hav => ?_) v
    obtain ⟨a, ha, rfl⟩ := i.mem_map.1 ha
    have ha := i.mem_iff.1 ha
    let a' := J.toFnc h ha (dom_mem_gen.1 had)
    have ih' : ∀ g : (J.uf h).Fnc, g.1 ∈ fnS ℙ.P N → (J.uf h).cls g ∈ (J.uf h).cls a' →
        app c' (i g.1) = app c (i g.1) ∧ app c (i g.1) ∈ v := fun g hg hga => by
      have h1 : app c (i g.1) ∈ v := hav ▸ (mem_app_isColl hc (f := a') ha).2 ⟨g, hg, hga, rfl⟩
      exact ⟨ih _ h1 _ (i.mem_iff.2 hg) (dom_mem_gen.2 g.dm_mem) rfl, h1⟩
    refine SetModel.ext fun z => (mem_app_isColl hc' (f := a') (hS ha)).trans ⟨?_, fun hz => ?_⟩
    · rintro ⟨g, hg, hga, rfl⟩
      obtain ⟨g', hg', hgg⟩ := exists_fnS_of_mem hN h0 (f := a') ha hga
      obtain ⟨h1, h2⟩ := ih' g' hg' (hgg ▸ hga)
      rw [app_isColl_congr hc' hg (hS hg') hgg.symm]
      exact h1 ▸ h2
    · obtain ⟨g, hg, hga, rfl⟩ := (mem_app_isColl hc (f := a') ha).1 (hav ▸ hz)
      exact ⟨g, hS hg, hga, (ih' g hg hga).1.symm⟩
  exact (key _ _ (i.mem_iff.2 hf) (dom_mem_gen.2 f.dm_mem) rfl).symm

/-- The Mostowski collapse of the generic ultrapower, restricted to the functions with values in a transitive set, is the
internal collapse of the generic extension. -/
theorem IsCollapse.exists_isColl {π : (J.uf h).Ult → J.Ext} (hπ : J.IsCollapse h π)
    {N : V} (hN : IsTrans N) (h0 : ∃ x, x ∈ N) : ∃ c : J.Ext, IsColl J.gen (J.chkEmb (fnS ℙ.P N)) c ∧
      ∀ f : (J.uf h).Fnc, f.1 ∈ fnS ℙ.P N → app c (J.chkEmb f.1) = π ((J.uf h).cls f) := by
  obtain ⟨g, hg⟩ := hπ.amenable (fnS ℙ.P N)
  have key : ∀ f : (J.uf h).Fnc, f.1 ∈ fnS ℙ.P N → app g (J.chkEmb f.1) = π ((J.uf h).cls f) := fun f hf =>
    ext fun z => by
      rw [mem_app]
      exact ⟨fun ⟨y, h1, h2⟩ => (hg f hf y).1 h1 ▸ h2, fun h1 => ⟨_, (hg f hf _).2 rfl, h1⟩⟩
  refine ⟨g, J.isColl_iff.2 fun f hf hfJ z => ?_, key⟩
  rw [show app g (J.chkEmb f) = _ from key (J.toFnc h hf hfJ) hf]
  constructor
  · intro hz
    obtain ⟨y, rfl⟩ := hπ.trans _ z hz
    obtain ⟨f₁, rfl⟩ := (J.uf h).cls_surjective y
    have h1 := (hπ.mem_iff _ _).1 hz
    obtain ⟨f₂, h2, h3⟩ := exists_fnS_of_mem hN h0 hf h1
    rw [← h3] at h1 ⊢
    exact ⟨f₂.1, h2, f₂.dm_mem, J.er_gen.2 (TowerUF.cls_mem.1 h1), (key f₂ h2).symm⟩
  · rintro ⟨f', h1, h2, h3, rfl⟩
    rw [show app g (J.chkEmb f') = _ from key (J.toFnc h h1 h2) h1]
    exact (hπ.mem_iff _ _).2 (TowerUF.cls_mem.2 (J.er_gen.1 h3))

/-- If the internal collapses for the sets `V_l` exist, then the generic ultrapower has a Mostowski collapse, and only
one. -/
theorem existsUnique_isCollapse (h : IsTower δ ℙ)
    (hC : ∀ l, IsLim l → ∃ c, IsColl J.gen (J.chkEmb (fnS ℙ.P (Vs l))) c) :
    ∃! π : (J.uf h).Ult → J.Ext, J.IsCollapse h π := by
  have hne : ∀ {l : V}, IsLim l → ∃ x, x ∈ Vs l := fun hl => ⟨_, one_mem_Vs hl⟩
  have hex : ∀ a : V, ∃ l, IsLim l ∧ a ∈ Vs l := fun a => let ⟨l, _, h1, h2, _⟩ := exists_isAlg_mem a; ⟨l, h1, h2⟩
  have hex₂ : ∀ {l l' : V}, IsLim l → IsLim l' → ∃ l₂, IsLim l₂ ∧ Vs l ⊆ Vs l₂ ∧ Vs l' ⊆ Vs l₂ := fun {l l'} hl hl' => by
    rcases hl.1.trichotomy hl'.1 with h1 | h1 | h1
    · exact ⟨l', hl', Vs_mono hl.1 hl'.1 (hl'.1.1 _ h1), Subset.refl _⟩
    · exact ⟨l', hl', h1 ▸ Subset.refl _, Subset.refl _⟩
    · exact ⟨l, hl, Subset.refl _, Vs_mono hl'.1 hl.1 (hl.1.1 _ h1)⟩
  choose C hC using hC
  choose lv hlv hlv' using hex
  let rep : (J.uf h).Ult → (J.uf h).Fnc := fun y => ((J.uf h).cls_surjective y).choose
  have hrep : ∀ y, (J.uf h).cls (rep y) = y := fun y => ((J.uf h).cls_surjective y).choose_spec
  let π : (J.uf h).Ult → J.Ext := fun y => app (C _ (hlv (rep y).1)) (J.chkEmb (rep y).1)
  have key : ∀ (f : (J.uf h).Fnc) {l : V} (hl : IsLim l), f.1 ∈ Vs l → π ((J.uf h).cls f) = app (C l hl) (J.chkEmb f.1) := by
    intro f l hl hf
    obtain ⟨l₂, hl₂, h1, h2⟩ := hex₂ hl (hlv (rep ((J.uf h).cls f)).1)
    have ht := fun {l : V} (hl : IsLim l) => isTrans_Vs hl.1
    change app (C _ (hlv (rep ((J.uf h).cls f)).1)) _ = _
    rw [app_isColl_eq (ht (hlv _)) (hne (hlv _)) h2 (hC _ (hlv _)) (hC _ hl₂) (mem_fnS_of _ (hlv _) (hlv' _)),
      app_isColl_eq (ht hl) (hne hl) h1 (hC _ hl) (hC _ hl₂) (mem_fnS_of _ hl hf)]
    exact app_isColl_congr (hC _ hl₂) (mem_fnS_of _ hl₂ (h2 _ (hlv' _))) (mem_fnS_of _ hl₂ (h1 _ hf))
      (hrep _)
  have hπ : J.IsCollapse h π := by
    refine ⟨fun x y => ?_, fun x z hz => ?_, fun S => ?_⟩
    · obtain ⟨f, rfl⟩ := (J.uf h).cls_surjective x
      obtain ⟨f', rfl⟩ := (J.uf h).cls_surjective y
      obtain ⟨l, hl, h1, h2⟩ := hex₂ (hlv f.1) (hlv f'.1)
      have hfl := h1 _ (hlv' f.1)
      have hfl' := h2 _ (hlv' f'.1)
      have ht := isTrans_Vs hl.1
      rw [key f hl hfl, key f' hl hfl', mem_app_isColl (hC l hl) (mem_fnS_of _ hl hfl')]
      constructor
      · rintro ⟨g, hg, hgf, h3⟩
        rwa [app_isColl_inj ht (hne hl) (hC l hl) (mem_fnS_of _ hl hfl) hg h3]
      · exact fun h3 => ⟨f, mem_fnS_of _ hl hfl, h3, rfl⟩
    · obtain ⟨f, rfl⟩ := (J.uf h).cls_surjective x
      rw [key f (hlv f.1) (hlv' f.1), mem_app_isColl (hC _ (hlv _))
        (mem_fnS_of _ (hlv _) (hlv' _))] at hz
      obtain ⟨g, hg, -, rfl⟩ := hz
      obtain ⟨l, hl, h1, h2⟩ := hex₂ (hlv f.1) (hlv g.1)
      refine ⟨(J.uf h).cls g, ?_⟩
      rw [key g hl (h2 _ (hlv' _))]
      exact app_isColl_eq (isTrans_Vs (hlv _).1) (hne (hlv _)) h1 (hC _ (hlv _)) (hC _ hl) hg
    · refine ⟨lam (J.chkEmb S) (app (C _ (hlv S))), fun f hf y => ?_⟩
      have hfl : f.1 ∈ Vs (lv S) := isTrans_Vs (hlv S).1 _ (hlv' S) _ hf
      rw [key f (hlv S) hfl, mem_lam]
      constructor
      · rintro ⟨x, -, h1⟩
        obtain ⟨h1, h2⟩ := opair_inj.1 h1
        exact h2.trans (h1 ▸ rfl)
      · rintro rfl
        exact ⟨_, J.chkEmb.mem_iff.2 hf, rfl⟩
  refine ⟨π, hπ, fun π' hπ' => funext fun y => ?_⟩
  obtain ⟨f, rfl⟩ := (J.uf h).cls_surjective y
  have hl := hlv f.1
  have ht := isTrans_Vs hl.1
  have hf := mem_fnS_of f hl (hlv' f.1)
  obtain ⟨c, hc, h1⟩ := hπ.exists_isColl ht (hne hl)
  obtain ⟨c', hc', h2⟩ := hπ'.exists_isColl ht (hne hl)
  rw [← h1 f hf, ← h2 f hf]
  exact (app_isColl_eq ht (hne hl) (Subset.refl _) hc hc' hf).symm

end Generic

end ZFC

end SetModel
