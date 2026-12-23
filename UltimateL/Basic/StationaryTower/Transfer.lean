module

public import UltimateL.Basic.StationaryTower.Ordinals
public import UltimateL.Basic.UniversallyBaire.Absoluteness

/-!
# Transfer between the ground model and the generic ultrapower

Łoś's theorem for uniformly definable predicates (`up_cls_iff`, `up_j_iff`), and the restriction of the embedding `π ∘ j` to a set of the ground model,
which belongs to the generic extension (`Generic.IsCollapse.exists_jmap`). The embedding is the identity on the natural numbers
(`Generic.IsCollapse.j_omega`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- A uniformly definable predicate is preserved by the embedding in an ultrapower. -/
theorem up_j_iff {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : UP.{u} P) (J : TowerUF V) (v : Fin n → V) :
    P ⟨J.Ult⟩ (fun i => J.j (v i)) ↔ P ⟨V⟩ v := by
  obtain ⟨φ, h⟩ := h
  exact (h ⟨J.Ult⟩ _).trans ((J.realize_j φ v).trans (h ⟨V⟩ v).symm)

/-- A uniformly definable predicate holds of the classes of functions if and only if it holds of their values almost everywhere. -/
theorem up_cls_iff {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : UP.{u} P) (J : TowerUF V) (f : Fin n → J.Fnc) :
    P ⟨J.Ult⟩ (fun i => J.cls (f i)) ↔ J.AE (P ⟨V⟩) f := by
  obtain ⟨φ, h⟩ := h
  exact (h ⟨J.Ult⟩ _).trans ((J.los φ f).trans ⟨fun h' => h'.mono fun v => (h ⟨V⟩ v).2, fun h' => h'.mono fun v => (h ⟨V⟩ v).1⟩)

namespace Generic

variable {δ : V} {ℙ : ForcingNotion V} {hℙ : IsTower δ ℙ} {J : Generic ℙ} {π : (J.uf hℙ).Ult → J.Ext}

/-- The function with value `x` at the point of the weakest condition. -/
noncomputable def cstFnc (J : Generic ℙ) (hℙ : IsTower δ ℙ) (x : V) : (J.uf hℙ).Fnc :=
  ⟨cstF x, upair ∅ ∅, one_mem_of_isTower hℙ J, (isFunc_cstF (N := upair x x) (by simp)).isFn⟩

theorem cls_cstFnc (x : V) : (J.uf hℙ).cls (J.cstFnc hℙ x) = (J.uf hℙ).j x := by
  have hd : (J.cstFnc hℙ x).dm = upair ∅ ∅ := dom_cstF x
  obtain ⟨c, hc, h1, h2⟩ := (J.uf hℙ).dir _ _ (J.cstFnc hℙ x).dm_mem ((J.uf hℙ).cst x).dm_mem
  refine TowerUF.cls_eq.2 ⟨c, hc, h1, h2, fun z hz => ?_⟩
  rw [(J.uf hℙ).cst_ev x h2 hz]
  have h3 : z ∩ sUnion (J.cstFnc hℙ x).dm = ∅ := by have := h1.2 z hz; rw [hd] at this ⊢; simpa using this
  rw [TowerUF.Fnc.ev, h3]; exact app_cstF x

/-- The restriction of the embedding to a set of the ground model. -/
theorem IsCollapse.exists_jmap (hπ : J.IsCollapse hℙ π) (S : V) :
    ∃ c : J.Ext, IsFn c (J.chkEmb S) ∧ ∀ x, x ∈ S → app c (J.chkEmb x) = π ((J.uf hℙ).j x) := by
  obtain ⟨g, hg⟩ := hπ.amenable (repl S cstF)
  have h1 : ∀ x, x ∈ S → ∀ y, opair (cstF (J.chkEmb x)) y ∈ g ↔ y = π ((J.uf hℙ).j x) := fun x hx y => by
    rw [← J.chkEmb.map_cstF, ← cls_cstFnc]; exact hg (J.cstFnc hℙ x) (mem_repl_of_mem hx) y
  obtain ⟨c, hc, hc'⟩ := exists_fn (R := fun x y => opair (cstF x) y ∈ g) (J.chkEmb S) fun x' hx' => by
    obtain ⟨x, hx, rfl⟩ := J.chkEmb.mem_map.1 hx'
    exact ⟨_, (h1 x hx _).2 rfl⟩
  exact ⟨c, hc, fun x hx => (h1 x hx _).1 (hc' _ (J.chkEmb.mem_iff.2 hx))⟩

theorem IsCollapse.j_omega (hπ : J.IsCollapse hℙ π) {k : V} (hk : k ∈ (omega : V)) : π ((J.uf hℙ).j k) = J.chkEmb k := by
  obtain ⟨c, -, hc⟩ := hπ.exists_jmap omega
  have h0 : (J.uf hℙ).j ∅ = ∅ := (up_j_iff (P := fun _ c => c 0 = ∅) (by prove_up) (J.uf hℙ) ![∅]).2 rfl
  have hs : ∀ k, (J.uf hℙ).j (succ k) = succ ((J.uf hℙ).j k) := fun k =>
    (up_j_iff (P := fun _ c => c 0 = succ (c 1)) (by prove_up) (J.uf hℙ) ![succ k, k]).2 rfl
  have key : ∀ n, n ∈ (omega : J.Ext) → app c n = n := fun n hn => by
    refine omega_induction (P := fun n => app c n = n) (by prove_def) ?_ (fun n hn ih => ?_) hn
    · rw [← J.chkEmb.map_empty, hc _ empty_mem_omega, h0, ← hπ.emb_apply, hπ.emb.map_empty, J.chkEmb.map_empty]
    · obtain ⟨k, hk, rfl⟩ := J.chkEmb.exists_omega hn
      rw [hc k hk] at ih
      rw [← J.chkEmb.map_succ, hc _ (succ_mem_omega hk), hs, ← hπ.emb_apply, hπ.emb.map_succ, hπ.emb_apply, ih, J.chkEmb.map_succ]
  rw [← hc k hk]; exact key _ (J.chkEmb.mem_omega_iff.2 hk)

end Generic

end SetModel
