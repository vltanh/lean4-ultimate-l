module

public import UltimateL.Basic.StationaryTower.Defs
public import UltimateL.Basic.SetTheory.Mostowski
public import UltimateL.Basic.SetTheory.Uniform
public import UltimateL.Basic.Forcing.Filter

/-!
# The collapse of a generic ultrapower, inside the generic extension

Let `P` be the set of conditions of a stationary tower and `N` a set. `fnS P N` is the set of the functions with domain in
`P` and values in `N`. For a generic filter `g`, `Er g f f'` says that `f ∈ f'` on a member of `g`, and `IsColl g S c` that
`c` is the Mostowski collapse of the relation `Er g` on the functions in `S` with domain in `g`. These notions are
expressed by formulas over the generic extension, the same in all models (`UP.isColl`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

theorem IsTrans.empty_mem {N : V} (hN : IsTrans N) (h0 : ∃ x, x ∈ N) : ∅ ∈ N := by
  obtain ⟨y, hy, h⟩ := exists_disjoint (nonempty_iff.2 h0)
  rwa [show y = ∅ from eq_empty_iff.2 fun z hz => h z hz (hN y hy z hz)] at hy

omit [IsZFC V] in
theorem sUnion_upair_inter [IsZ V] {v N : V} (h : v ∈ N) : sUnion (upair v v ∩ N) = v := ext fun w => by
  rw [mem_sUnion]
  constructor
  · rintro ⟨y, hy, hw⟩
    rw [mem_inter, mem_upair, or_self] at hy
    exact hy.1 ▸ hw
  · exact fun hw => ⟨v, mem_inter.2 ⟨by simp, h⟩, hw⟩

omit [IsZFC V] in
theorem sUnion_upair_inter_of_notMem [IsZ V] {v N : V} (h : v ∉ N) : sUnion (upair v v ∩ N) = ∅ :=
  eq_empty_iff.2 fun w hw => by
    obtain ⟨y, hy, -⟩ := mem_sUnion.1 hw
    rw [mem_inter, mem_upair, or_self] at hy
    exact h (hy.1 ▸ hy.2)

/-- The value of the function `f` at the trace of `m`. -/
noncomputable def kk (m f : V) : V := app f (m ∩ sUnion (dom f))

@[defn] protected theorem DT.kk {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => kk (f c) (g c) := by
  unfold SetModel.kk; prove_def

/-- The relation `f ∈ f'` modulo `g`. -/
def Er (g f f' : V) : Prop := ∃ c, c ∈ g ∧ Pr c (dom f) ∧ Pr c (dom f') ∧ ∀ x, x ∈ c → kk x f ∈ kk x f'

@[defn] protected theorem DP.er {g f h : (Fin n → V) → V} (hg : DT g) (hf : DT f) (hh : DT h) :
    DP fun c => Er (g c) (f c) (h c) := by unfold Er; prove_def

/-- The functions with domain in `P` and values in `N`. -/
noncomputable def fnS (P N : V) : V := sep (power (prod (sUnion P) N)) fun f => dom f ∈ P ∧ IsFn f (dom f)

@[defn] protected theorem DT.fnS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => fnS (f c) (g c) := by
  unfold SetModel.fnS; prove_def

theorem mem_fnS {P N f : V} : f ∈ fnS P N ↔ dom f ∈ P ∧ IsFn f (dom f) ∧ ∀ x, x ∈ dom f → app f x ∈ N := by
  rw [fnS, mem_sep, mem_power]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, h3, fun x hx => ?_⟩
    exact (opair_mem_prod.1 (h1 _ ((IsFunc.opair_mem_iff h3 hx).2 rfl))).2
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun p hp => ?_, h1, h2⟩
    obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 ((h2.isFunc h3).1 p hp)
    exact opair_mem_prod.2 ⟨mem_sUnion.2 ⟨_, h1, hx⟩, hy⟩

/-- `c` is the Mostowski collapse of the relation `Er g` on the functions in `S` with domain in `g`. -/
def IsColl (g S c : V) : Prop :=
  ∀ f, f ∈ S → dom f ∈ g → ∀ z, z ∈ app c f ↔ ∃ f', f' ∈ S ∧ dom f' ∈ g ∧ Er g f' f ∧ z = app c f'

@[defn] protected theorem DP.isColl {g s f : (Fin n → V) → V} (hg : DT g) (hs : DT s) (hf : DT f) :
    DP fun c => IsColl (g c) (s c) (f c) := by unfold IsColl; prove_def

/-- The function with domain `{∅}` and value `x`. -/
noncomputable def cstF (x : V) : V := upair (opair ∅ x) (opair ∅ x)

@[defn] protected theorem DT.cstF {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cstF (f c) := by
  unfold SetModel.cstF; prove_def

@[simp] theorem dom_cstF (x : V) : dom (cstF x) = upair ∅ ∅ := ext fun z => by
  simp [cstF]

theorem isFunc_cstF {x N : V} (hx : x ∈ N) : IsFunc (cstF x) (upair ∅ ∅) N := by
  refine ⟨fun p hp => ?_, fun z hz => ?_⟩
  · obtain rfl : p = opair ∅ x := by simpa [cstF] using hp
    exact opair_mem_prod.2 ⟨by simp, hx⟩
  · obtain rfl : z = ∅ := by simpa using hz
    exact ⟨x, by simp [cstF], fun y hy => by simpa [cstF] using hy⟩

theorem app_cstF (x : V) : app (cstF x) ∅ = x :=
  (((isFunc_cstF (x := x) (N := upair x x) (by simp)).opair_mem_iff (a := ∅) (b := x) (by simp)).1 (by simp [cstF])).symm

theorem cstF_mem_fnS {P N x : V} (hP : upair ∅ ∅ ∈ P) (hx : x ∈ N) : cstF x ∈ fnS P N := by
  refine mem_fnS.2 ⟨by simpa, by rw [dom_cstF]; exact (isFunc_cstF hx).isFn, fun z hz => ?_⟩
  obtain rfl : z = ∅ := by simpa using hz
  rwa [app_cstF]

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] (e : EndEmb W U)

@[simp] theorem pr_iff {a b : W} : Pr (e a) (e b) ↔ Pr a b := by
  unfold Pr
  rw [← e.map_sUnion, ← e.map_sUnion, e.subset_iff, e.forall_mem]
  exact and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => by rw [← e.map_inter, e.mem_iff]

@[simp] theorem map_kk (m f : W) : e (kk m f) = kk (e m) (e f) := by simp [kk]

theorem er_iff {g f f' : W} : Er (e g) (e f) (e f') ↔ Er g f f' := by
  unfold Er
  rw [e.exists_mem]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [← e.map_dom, ← e.map_dom, e.pr_iff, e.pr_iff, e.forall_mem]
  simp only [← e.map_kk, e.mem_iff]

@[simp] theorem map_cstF (x : W) : e (cstF x) = cstF (e x) := by simp [cstF]

end EndEmb

namespace Generic

variable {ℙ : ForcingNotion V} (G : Generic ℙ)

theorem er_gen {f f' : V} : Er G.gen (G.chkEmb f) (G.chkEmb f') ↔
    ∃ c, c ∈ G ∧ Pr c (dom f) ∧ Pr c (dom f') ∧ ∀ x, x ∈ c → kk x f ∈ kk x f' := by
  let i := G.chkEmb
  have h : ∀ c, (Pr (i c) (dom (i f)) ∧ Pr (i c) (dom (i f')) ∧ ∀ x, x ∈ i c → kk x (i f) ∈ kk x (i f')) ↔
      Pr c (dom f) ∧ Pr c (dom f') ∧ ∀ x, x ∈ c → kk x f ∈ kk x f' := fun c => by
    rw [← i.map_dom, ← i.map_dom, i.pr_iff, i.pr_iff, i.forall_mem]
    simp only [← i.map_kk, i.mem_iff]
  constructor
  · rintro ⟨u, hu, h1⟩
    obtain ⟨c, hc, rfl⟩ := G.mem_gen.1 hu
    exact ⟨c, hc, (h c).1 h1⟩
  · rintro ⟨c, hc, h1⟩
    exact ⟨i c, G.chk_mem_gen.2 hc, (h c).2 h1⟩

/-- The collapse inside the extension, for the functions in a set of the ground model. -/
theorem isColl_iff {S : V} {c : G.Ext} : IsColl G.gen (G.chkEmb S) c ↔
    ∀ f, f ∈ S → dom f ∈ G → ∀ z, z ∈ app c (G.chkEmb f) ↔
      ∃ f', f' ∈ S ∧ dom f' ∈ G ∧ Er G.gen (G.chkEmb f') (G.chkEmb f) ∧ z = app c (G.chkEmb f') := by
  let i := G.chkEmb
  have hd : ∀ f, dom (i f) ∈ G.gen ↔ dom f ∈ G := fun f => by rw [← i.map_dom]; exact G.chk_mem_gen
  unfold IsColl
  rw [i.forall_mem]
  refine forall_congr' fun f => imp_congr_right fun _ => imp_congr (hd f) (forall_congr' fun z => iff_congr .rfl ?_)
  rw [i.exists_mem]
  exact exists_congr fun f' => and_congr_right fun _ => and_congr_left' (hd f')

end Generic

/-! ### The collapse is defined by one formula in all models -/

namespace UT

variable {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem kk (hf : UT f) (hg : UT g) : UT fun A c => SetModel.kk (f A c) (g A c) :=
  hg.app (hf.inter hg.dom.sUnion)

end UT

namespace UP

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

theorem pr (hf : UT f) (hg : UT g) : UP fun A c => Pr (f A c) (g A c) :=
  (UP.ball hg.sUnion (P := fun A c z => z ∈ SetModel.sUnion (f A c)) (UP.mem (.var _) hf.comp_init.sUnion)).and
    (UP.ball hf (P := fun A c x => x ∩ SetModel.sUnion (g A c) ∈ g A c)
      (UP.mem (.inter (.var _) hg.comp_init.sUnion) hg.comp_init))

theorem er (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => Er (f A c) (g A c) (h A c) :=
  UP.ex (P := fun A c d => d ∈ f A c ∧ Pr d (SetModel.dom (g A c)) ∧ Pr d (SetModel.dom (h A c)) ∧
    ∀ x, x ∈ d → SetModel.kk x (g A c) ∈ SetModel.kk x (h A c))
    ((UP.mem (.var _) hf.comp_init).and ((UP.pr (.var _) hg.comp_init.dom).and ((UP.pr (.var _) hh.comp_init.dom).and
      (UP.ball (f := fun _ c => c (Fin.last n)) (.var _)
        (P := fun A c x => SetModel.kk x (g A (Fin.init c)) ∈ SetModel.kk x (h A (Fin.init c)))
        (UP.mem (.kk (.var _) hg.comp_init.comp_init) (.kk (.var _) hh.comp_init.comp_init))))))

/-- One formula defines the internal collapse in all models. -/
theorem isColl : UP fun A (c : Fin 3 → A) => IsColl (c 0) (c 1) (c 2) :=
  UP.ball (f := fun _ c => c 1) (.var _) (P := fun _ c f => SetModel.dom f ∈ c 0 → ∀ z, z ∈ SetModel.app (c 2) f ↔
    ∃ f', f' ∈ c 1 ∧ SetModel.dom f' ∈ c 0 ∧ Er (c 0) f' f ∧ z = SetModel.app (c 2) f')
    ((UP.mem (.dom (.var 3)) (.var 0)).imp (UP.all (P := fun _ c z => z ∈ SetModel.app (c 2) (c 3) ↔
      ∃ f', f' ∈ c 1 ∧ SetModel.dom f' ∈ c 0 ∧ Er (c 0) f' (c 3) ∧ z = SetModel.app (c 2) f')
      ((UP.mem (.var 4) (.app (.var 2) (.var 3))).iff
        (UP.ex (P := fun _ c f' => f' ∈ c 1 ∧ SetModel.dom f' ∈ c 0 ∧ Er (c 0) f' (c 3) ∧
          c 4 = SetModel.app (c 2) f')
          ((UP.mem (.var 5) (.var 1)).and ((UP.mem (.dom (.var 5)) (.var 0)).and
            ((UP.er (.var 0) (.var 5) (.var 3)).and (UP.eq (.var 4) (.app (.var 2) (.var 5))))))))))

/-- One formula defines the value of a function in all models. -/
theorem app_eq : UP fun A (c : Fin 3 → A) => SetModel.app (c 0) (c 1) = c 2 :=
  UP.eq (.app (.var 0) (.var 1)) (.var 2)

end UP

end SetModel
