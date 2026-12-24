module

public import UltimateL.Basic.Determinacy.UltrapowerModel
public import UltimateL.Basic.SetTheory.Closure

/-!
# Copying ultrapowers

Let `σ` and `τ` be elementary maps from the parts of the models `M` and `M'` in a set `X`, let `N` be the ultrapower of `M` by an extender `E` of `M'`,
and `N'` the ultrapower of the target of `σ` by `τ(E)`. If `σ` and `τ` agree on the sets that `E` measures, then `v(f, a) ↦ v'(σ(f), τ(a))` is
elementary.

* `IsCl X`: the closure properties of `X` that are used.
* `CopyCtx`: the data. `CopyCtx.exists_copy`: the copied map.
* `CopyCtx.copy_seed`: it agrees with `τ` on the support of `E`.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The elements `u` of `B` such that the values of the functions `s(0), …, s(k - 1)` at `u` form a sequence in `Y`. -/
noncomputable def sepS (B s Y : V) : V := sep B fun u => lam (dom s) (fun i => app (app s i) u) ∈ Y

@[defn] protected theorem DT.sepS {f g k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) : DT fun c => sepS (f c) (g c) (k c) := by
  unfold SetModel.sepS; prove_def

/-- The closure properties of the sets `X` whose parts are the domains of the copied maps. -/
structure IsCl (X : V) : Prop where
  fin : Vs omega ⊆ X
  nat : omega ∈ X
  codes : Vs omega ∈ X
  seq : FinSeq X ⊆ X
  app_mem : ∀ x, x ∈ X → ∀ y, y ∈ X → app x y ∈ X
  satF : ∀ Q, Q ∈ X → SatF Q ∈ X
  ext : ∀ s, s ∈ X → lam omega (app s) ∈ X
  cmpA : ∀ B, B ∈ X → ∀ f, f ∈ X → ∀ i, i ∈ X → cmpA B f i ∈ X
  sepS : ∀ B, B ∈ X → ∀ s, s ∈ X → ∀ Y, Y ∈ X → sepS B s Y ∈ X
  idB : ∀ B, B ∈ X → lam B (fun u => u) ∈ X
  cst : ∀ B, B ∈ X → ∀ x, x ∈ X → cst B x ∈ X

theorem isCl_iff {X : V} : IsCl X ↔ Vs omega ⊆ X ∧ omega ∈ X ∧ Vs omega ∈ X ∧ FinSeq X ⊆ X ∧ (∀ x, x ∈ X → ∀ y, y ∈ X → app x y ∈ X) ∧
    (∀ Q, Q ∈ X → SatF Q ∈ X) ∧ (∀ s, s ∈ X → lam omega (app s) ∈ X) ∧ (∀ B, B ∈ X → ∀ f, f ∈ X → ∀ i, i ∈ X → SetModel.cmpA B f i ∈ X) ∧
    (∀ B, B ∈ X → ∀ s, s ∈ X → ∀ Y, Y ∈ X → SetModel.sepS B s Y ∈ X) ∧ (∀ B, B ∈ X → lam B (fun u => u) ∈ X) ∧
    ∀ B, B ∈ X → ∀ x, x ∈ X → SetModel.cst B x ∈ X :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

namespace IsCl

variable {X : V} (hX : IsCl X)

include hX

theorem nat_mem {i : V} (hi : i ∈ (omega : V)) : i ∈ X :=
  hX.fin _ ((SetModel.mem_Vs isOrd_omega).2 (by rwa [rk_ord (isOrd_omega.mem hi)]))

theorem num_mem (k : ℕ) : (num k : V) ∈ X := hX.nat_mem (num_mem_omega k)

theorem sq_mem {k : ℕ} {c : Fin k → V} (hc : ∀ i, c i ∈ X) : sq c ∈ X := hX.seq _ (sq_mem_FinSeq hc)

theorem vc_mem {k : ℕ} {c : Fin k → V} (hc : ∀ i, c i ∈ X) : vc c ∈ X := hX.ext _ (hX.sq_mem hc)

/-- The part of a set model in `X` is a domain, if `X` contains a level around each of its elements. -/
theorem isDom {M : V} (hM : IsMdl M) (h0 : ∃ x, x ∈ M) (hl : ∀ x, x ∈ X → x ∈ M → ∃ Q, Q ∈ X ∧ IsLvl M Q ∧ x ∈ Q) : IsDom (X ∩ M) M := by
  have h := hM.isDom h0
  refine ⟨fun x hx => (mem_inter.1 hx).2, fun x hx => mem_inter.2 ⟨hX.fin x hx, h.fin x hx⟩, mem_inter.2 ⟨hX.nat, h.nat⟩, mem_inter.2 ⟨hX.codes, h.codes⟩,
    fun s hs => ?_, fun Q hQ hQ' => mem_inter.2 ⟨hX.satF Q (mem_inter.1 hQ).1, h.sat Q hQ'.mem hQ'⟩, fun x hx => ?_⟩
  · obtain ⟨k, hk, h1⟩ := mem_FinSeq.1 hs
    exact mem_inter.2 ⟨hX.seq _ (mem_FinSeq.2 ⟨k, hk, h1.isFn.isFunc fun i hi => (mem_inter.1 (h1.app_mem hi)).1⟩),
      h.seq _ (mem_FinSeq.2 ⟨k, hk, h1.isFn.isFunc fun i hi => (mem_inter.1 (h1.app_mem hi)).2⟩)⟩
  · obtain ⟨Q, h1, h2, h3⟩ := hl x (mem_inter.1 hx).1 (mem_inter.1 hx).2
    exact ⟨Q, mem_inter.2 ⟨h1, h2.mem⟩, h2, h3⟩

end IsCl

/-- The representations of the elements of the ultrapower are chosen in `X`. -/
def RepIn (X M B C N v : V) : Prop := ∀ x, x ∈ X → x ∈ N → ∃ f, f ∈ X ∧ f ∈ Fun M B ∧ ∃ a, a ∈ X ∧ a ∈ C ∧ x = app v (opair f a)

@[defn] protected theorem DP.repIn {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) : DP fun c => RepIn (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.RepIn; prove_def

namespace PEmb

variable {σ X M R : V} (h : PEmb σ (X ∩ M) M R)

include h

theorem isFn_map {f B : V} (hf : f ∈ X ∩ M) (hB : B ∈ X ∩ M) : IsFn (app σ f) (app σ B) ↔ IsFn f B :=
  h.d0 (p := fun _ c => IsFn (c 0) (c 1)) (.isFn ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![f, B]) (forall_vecCons hf (forall_vecCons hB forall_vecEmpty))

theorem mem_map {x y : V} (hx : x ∈ X ∩ M) (hy : y ∈ X ∩ M) : app σ x ∈ app σ y ↔ x ∈ y :=
  h.d0 (p := fun _ c => c 0 ∈ c 1) (by prove_d0) (c := ![x, y]) (forall_vecCons hx (forall_vecCons hy forall_vecEmpty))

theorem eq_map {x y : V} (hx : x ∈ X ∩ M) (hy : y ∈ X ∩ M) : app σ x = app σ y ↔ x = y :=
  h.d0 (p := fun _ c => c 0 = c 1) (by prove_d0) (c := ![x, y]) (forall_vecCons hx (forall_vecCons hy forall_vecEmpty))

theorem subset_map {x y : V} (hx : x ∈ X ∩ M) (hy : y ∈ X ∩ M) : app σ x ⊆ app σ y ↔ x ⊆ y :=
  h.d0 (p := fun _ c => ∀ z, z ∈ c 0 → z ∈ c 1) (by prove_d0) (c := ![x, y]) (forall_vecCons hx (forall_vecCons hy forall_vecEmpty))

theorem map_app {f x : V} (hf : f ∈ X ∩ M) (hx : x ∈ X ∩ M) (hfx : app f x ∈ X ∩ M) : app σ (app f x) = app (app σ f) (app σ x) :=
  (h.d0 (p := fun _ c => c 2 = app (c 0) (c 1)) (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![f, x, app f x])
    (forall_vecCons hf (forall_vecCons hx (forall_vecCons hfx forall_vecEmpty)))).2 rfl

theorem map_nat {i : V} (hi : i ∈ (omega : V)) : app σ i = i :=
  h.fix _ ((SetModel.mem_Vs isOrd_omega).2 (by rwa [rk_ord (isOrd_omega.mem hi)]))

end PEmb

theorem mem_num_iff {k : ℕ} {i : V} : i ∈ (num k : V) ↔ ∃ j : Fin k, i = num j := by
  induction k with
  | zero => exact ⟨fun h => (notMem_empty _ h).elim, fun ⟨j, _⟩ => j.elim0⟩
  | succ k ih =>
    refine ⟨fun h => ?_, fun ⟨j, hj⟩ => hj ▸ num_mem_num j.2⟩
    rcases mem_succ.1 h with h | h
    · obtain ⟨j, rfl⟩ := ih.1 h; exact ⟨j.castSucc, rfl⟩
    · exact ⟨Fin.last k, h⟩

/-- The values of a definable set of functions, computed in a level. -/
theorem mem_sepS_sq {k : ℕ} (φ : L.BoundedFormula Empty k) {B Q : V} {f : Fin k → V} (hf : ∀ i u, u ∈ B → app (f i) u ∈ Q) {u : V} :
    u ∈ sepS B (sq f) (app (SatF Q) (code φ)) ↔ u ∈ B ∧ RIn Q φ fun i => app (f i) u := by
  obtain ⟨Z, hZ⟩ := exists_bound f
  rw [sepS, mem_sep]
  refine and_congr_right fun hu => ?_
  have h1 : lam (dom (sq f)) (fun i => app (app (sq f) i) u) = sq fun i => app (f i) u := by
    rw [(isFunc_sq hZ).dom_eq]
    refine (isFn_lam _).ext (isFunc_sq (M := Q) fun i => hf i u hu).isFn fun i hi => ?_
    obtain ⟨j, rfl⟩ := mem_num_iff.1 hi
    rw [app_lam hi, app_sq hZ, app_sq (M := Q) fun i => hf i u hu]
  rw [h1, app_SatF (code_mem_Vs φ)]
  exact sq_mem_Sat φ fun i => hf i u hu

/-- The data of a copied ultrapower. -/
structure CopyCtx (X M W E P B C N v σ R W' E' P' B' C' N' v' τ : V) : Prop where
  cl : IsCl X
  ult : UltCtx M W E P B C
  isUlt : IsUlt E P B C M N v
  rep : RepIn X M B C N v
  B_mem : B ∈ X
  emb : PEmb σ (X ∩ M) M R
  ult' : UltCtx R W' E' P' B' C'
  isUlt' : IsUlt E' P' B' C' R N' v'
  map_B : app σ B = B'
  map_P : ∀ Y, Y ∈ X → Y ∈ P → app σ Y ∈ P'
  tau_mem : ∀ a, a ∈ X → a ∈ C → app τ a ∈ C'
  tau_app : ∀ a, a ∈ X → a ∈ C → ∀ i, i ∈ (omega : V) → app τ (app a i) = app (app τ a) i
  tau_fix : ∀ c, c ∈ Vs (omega : V) → app τ c = c
  tau_omega : app τ omega = omega
  tau_codes : app τ (Vs omega) = Vs omega
  tau_ext : ∀ Y, Y ∈ X → Y ∈ P → ∀ a, a ∈ X → a ∈ C → (app τ a ∈ app E' (app σ Y) ↔ a ∈ app E Y)

namespace CopyCtx

variable {X M W E P B C N v σ R W' E' P' B' C' N' v' τ : V} (h : CopyCtx X M W E P B C N v σ R W' E' P' B' C' N' v' τ)

include h

omit h in
theorem mem_dom {x : V} (hx : x ∈ X) (hM : x ∈ M) : x ∈ X ∩ M := mem_inter.2 ⟨hx, hM⟩

theorem B_dom : B ∈ X ∩ M := mem_dom h.B_mem h.ult.B_mem

theorem map_fun {f : V} (hf : f ∈ X) (hf' : f ∈ Fun M B) : app σ f ∈ Fun R B' := by
  have h1 := mem_dom hf (mem_Fun.1 hf').1
  refine mem_Fun.2 ⟨h.emb.func.app_mem h1, ?_⟩
  rw [← h.map_B]; exact (h.emb.isFn_map h1 h.B_dom).2 (mem_Fun.1 hf').2

theorem map_cmpA {f i : V} (hf : f ∈ X) (hf' : f ∈ Fun M B) (hi : i ∈ (omega : V)) : app σ (cmpA B f i) = cmpA B' (app σ f) i := by
  have h1 := h.ult.cmpA_mem hf' hi
  have h2 := h.cl.cmpA B h.B_mem f hf i (h.cl.nat_mem hi)
  have hfM := mem_dom hf (mem_Fun.1 hf').1
  have hiM := mem_dom (h.cl.nat_mem hi) (h.ult.nat_mem hi)
  obtain ⟨Q, hQ, hQM, h3⟩ := h.emb.exists_lvl (c := ![B, f]) (forall_vecCons h.B_dom (forall_vecCons hfM forall_vecEmpty))
  have h4 := (h.emb.d0 (p := fun _ c => ∀ u, u ∈ c 0 → ∃ w, w ∈ c 0 ∧ w = app u (c 3) ∧ ∃ z, z ∈ c 4 ∧ z = app (c 1) w ∧ z = app (c 2) u)
    (.ball ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.and (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.bex ⟨_, fun _ _ => rfl⟩
      (.and (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))
    (c := ![B, f, cmpA B f i, i, Q]) (forall_vecCons h.B_dom (forall_vecCons hfM (forall_vecCons (mem_dom h2 (mem_Fun.1 h1).1) (forall_vecCons hiM
      (forall_vecCons hQ forall_vecEmpty)))))).2 fun u hu =>
        ⟨_, h.ult.appB u hu i, rfl, _, hQM.app_mem (h3 1) (hQM.trans _ (h3 0) _ (h.ult.appB u hu i)), rfl, (SetModel.app_cmpA hu).symm⟩
  change ∀ u, u ∈ app σ B → ∃ w, w ∈ app σ B ∧ w = app u (app σ i) ∧ ∃ z, z ∈ app σ Q ∧ z = app (app σ f) w ∧ z = app (app σ (cmpA B f i)) u at h4
  rw [h.map_B, h.emb.map_nat hi] at h4
  refine (mem_Fun.1 (h.map_fun h2 h1)).2.ext (isFn_lam _) fun u hu => ?_
  obtain ⟨w, -, rfl, z, -, rfl, h5⟩ := h4 u hu
  rw [SetModel.app_cmpA hu, h5]

theorem map_id : app σ (lam B fun u => u) = lam B' fun u => u := by
  have h1 := h.ult.id_mem
  have h2 := h.cl.idB B h.B_mem
  have h4 := (h.emb.d0 (p := fun _ c => ∀ u, u ∈ c 0 → u = app (c 1) u) (.ball ⟨_, fun _ _ => rfl⟩ (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))
    (c := ![B, lam B fun u => u]) (forall_vecCons h.B_dom (forall_vecCons (mem_dom h2 (mem_Fun.1 h1).1) forall_vecEmpty))).2 fun u hu => (app_lam (F := fun u => u) hu).symm
  change ∀ u, u ∈ app σ B → u = app (app σ (lam B fun u => u)) u at h4
  rw [h.map_B] at h4
  exact (mem_Fun.1 (h.map_fun h2 h1)).2.ext (isFn_lam _) fun u hu => by rw [app_lam hu, ← h4 u hu]

theorem map_cst {x : V} (hx : x ∈ X ∩ M) : app σ (cst B x) = cst B' (app σ x) := by
  have h1 := h.ult.cst_mem (mem_inter.1 hx).2
  have h2 := h.cl.cst B h.B_mem x (mem_inter.1 hx).1
  have h4 := (h.emb.d0 (p := fun _ c => ∀ u, u ∈ c 0 → c 2 = app (c 1) u) (.ball ⟨_, fun _ _ => rfl⟩ (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))
    (c := ![B, cst B x, x]) (forall_vecCons h.B_dom (forall_vecCons (mem_dom h2 (mem_Fun.1 h1).1) (forall_vecCons hx forall_vecEmpty)))).2 fun u hu => (app_cst hu).symm
  change ∀ u, u ∈ app σ B → app σ x = app (app σ (cst B x)) u at h4
  rw [h.map_B] at h4
  exact (mem_Fun.1 (h.map_fun h2 h1)).2.ext (isFn_lam _) fun u hu => by rw [app_cst hu, ← h4 u hu]

end CopyCtx

/-! ### The image of an extender -/

namespace PEmb

variable {τ X M' R' : V} (h : PEmb τ (X ∩ M') M' R')

include h

/-- The image of an `ω`-closed set is `ω`-closed. -/
theorem map_omCl (hR : IsMdl R') {B : V} (hB : B ∈ X ∩ M') (h1 : OmCl B) : OmCl (app τ B) := by
  obtain ⟨L, hL, hLM, h2⟩ := h.exists_lvl (c := ![B]) (forall_vecCons hB forall_vecEmpty)
  have h3 := (h.d0 (p := fun _ c => ∀ s, s ∈ c 2 → IsFunc s (c 0) (c 1) → s ∈ c 1)
    (.ball ⟨_, fun _ _ => rfl⟩ (.imp (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
    (c := ![omega, B, L]) (forall_vecCons h.dom.nat (forall_vecCons hB (forall_vecCons hL forall_vecEmpty)))).2 fun s _ hs => h1 s hs
  change ∀ s, s ∈ app τ L → IsFunc s (app τ omega) (app τ B) → s ∈ app τ B at h3
  rw [h.nat] at h3
  have hL' := h.lvl L hL hLM
  have hB' := (h.mem_map hB hL).2 (h2 0)
  intro s hs
  refine h3 s (hL'.full _ (hL'.prod_mem hL'.nat hB') s (hR.omCl s ⟨fun p hp => ?_, hs.2⟩) hs.1) hs
  obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 (hs.1 p hp)
  exact opair_mem_prod.2 ⟨hi, hR.trans _ hL'.mem _ (hL'.trans _ hB' _ hx)⟩

end PEmb

/-- **The image of an extender is an extender** for the target of a map that agrees with `τ` on the sets that it measures. -/
theorem UltCtx.map {X M M' R R' σ τ W E P B C : V} (h : UltCtx M W E P B C) (hσ : PEmb σ (X ∩ M) M R) (hR : IsMdl R) (hτ : PEmb τ (X ∩ M') M' R')
    (hR' : IsMdl R') (hW : W ∈ X ∩ M') (hE : E ∈ X ∩ M') (hP : P ∈ X ∩ M') (hB : B ∈ X ∩ M') (hC : C ∈ X ∩ M') (hP' : P ∈ X ∩ M) (hB' : B ∈ X ∩ M)
    (hPe : app σ P = app τ P) (hBe : app σ B = app τ B) (hBB : prod B B ⊆ B) :
    UltCtx R (app τ W) (app τ E) (app τ P) (app τ B) (app τ C) := by
  have h0 : ∅ ∈ X ∩ M' := hτ.dom.fin _ ((SetModel.mem_Vs isOrd_omega).2 (by rw [rk_ord (isOrd_omega.mem empty_mem_omega)]; exact empty_mem_omega))
  have h1 : succ ∅ ∈ X ∩ M' := hτ.dom.fin _ ((SetModel.mem_Vs isOrd_omega).2 (by rw [rk_ord (isOrd_omega.mem one_mem_omega)]; exact one_mem_omega))
  -- a level of `M` around `B`
  obtain ⟨L, hL, hLM, h2⟩ := hσ.exists_lvl (c := ![B, P]) (forall_vecCons hB' (forall_vecCons hP' forall_vecEmpty))
  have hL' := hσ.lvl L hL hLM
  have memP : ∀ Y, Y ∈ app τ P ↔ Y ∈ R ∧ Y ⊆ app τ B := by
    have h3 := (hσ.d0 (p := fun _ c => ∀ Y, Y ∈ c 2 → (Y ∈ c 1 ↔ ∀ z, z ∈ Y → z ∈ c 0)) (by prove_d0) (c := ![B, P, L])
      (forall_vecCons hB' (forall_vecCons hP' (forall_vecCons hL forall_vecEmpty)))).2 fun Y hY =>
        (h.mem_P Y).trans ⟨fun h4 => h4.2, fun h4 => ⟨h.mdl.trans _ hLM.mem _ hY, h4⟩⟩
    change ∀ Y, Y ∈ app σ L → (Y ∈ app σ P ↔ Y ⊆ app σ B) at h3
    rw [hPe, hBe] at h3
    have h4 := (hσ.mem_map hB' hL).2 (h2 0)
    have h5 := (hσ.mem_map hP' hL).2 (h2 1)
    rw [hBe] at h4
    rw [hPe] at h5
    refine fun Y => ⟨fun h6 => ?_, fun ⟨h6, h7⟩ => (h3 Y (hL'.full _ h4 _ h6 h7)).2 h7⟩
    have h7 := hL'.trans _ h5 _ h6
    exact ⟨hR.trans _ hL'.mem _ h7, (h3 Y h7).1 h6⟩
  -- a level of `M'` around the data
  obtain ⟨K, hK, hKM, h3⟩ := hτ.exists_lvl (c := ![W, P, B, C]) (forall_vecCons hW (forall_vecCons hP (forall_vecCons hB (forall_vecCons hC forall_vecEmpty))))
  have hK' := hτ.lvl K hK hKM
  have key := (hτ.d0 (p := fun _ c => (c 5 ∈ c 2 ∧ (∀ x, x ∈ c 2 → ∀ y, y ∈ x → y ∈ c 2) ∧ (∀ x, x ∈ c 3 → ∀ y, y ∈ x → y ∈ c 3) ∧ (∀ x, x ∈ c 2 → x ∈ c 3) ∧ c 6 ∈ c 2) ∧
      (∀ Y, Y ∈ c 1 → ∀ u, u ∈ c 2 → (∀ z, z ∈ Y → z ∈ u) → Y ∈ c 2) ∧ ∀ a, a ∈ c 3 → ∃ t, t ∈ c 3 ∧ a ∈ t ∧ ∀ x, x ∈ t → ∀ y, y ∈ x → y ∈ t) (by prove_d0)
    (c := ![W, P, B, C, K, ∅, Vs omega]) (forall_vecCons hW (forall_vecCons hP (forall_vecCons hB (forall_vecCons hC (forall_vecCons hK (forall_vecCons h0
      (forall_vecCons hτ.dom.codes forall_vecEmpty)))))))).2 ⟨⟨h.empty_mem, h.transB, h.transC, h.sub, h.codes⟩,
        fun Y hY u hu h4 => h.fullB u hu Y ((h.mem_P Y).1 hY).1 h4, h.tcC⟩
  change (app τ ∅ ∈ app τ B ∧ IsTrans (app τ B) ∧ IsTrans (app τ C) ∧ app τ B ⊆ app τ C ∧ app τ (Vs omega) ∈ app τ B) ∧
    (∀ Y, Y ∈ app τ P → ∀ u, u ∈ app τ B → Y ⊆ u → Y ∈ app τ B) ∧ ∀ a, a ∈ app τ C → ∃ t, t ∈ app τ C ∧ a ∈ t ∧ IsTrans t at key
  rw [hτ.map_nat empty_mem_omega, hτ.codes] at key
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, k6, k7⟩ := key
  have happ : ∀ {D}, D ∈ X ∩ M' → ∅ ∈ D → IsTrans D → (∀ u, u ∈ D → ∀ i, app u i ∈ D) → IsTrans (app τ D) → ∅ ∈ app τ D → ∀ u, u ∈ app τ D → ∀ i, app u i ∈ app τ D := by
    intro D hD hD0 hDt h4 h5 h6 u hu i
    have h7 := (hτ.d0 (p := fun _ c => ∀ u, u ∈ c 0 → ∀ i, i ∈ c 0 → ∃ w, w ∈ c 0 ∧ w = app u i) (by
      refine .ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))
      (c := ![D]) (forall_vecCons hD forall_vecEmpty)).2 fun u hu i _ => ⟨_, h4 u hu i, rfl⟩
    by_cases hi : i ∈ app τ D
    · obtain ⟨w, hw, e⟩ := h7 u hu i hi
      exact e ▸ hw
    · rw [show app u i = ∅ from eq_empty_iff.2 fun z hz => ?_]
      · exact h6
      · obtain ⟨y, h8, -⟩ := mem_app.1 hz
        exact hi (h5 _ (h5 _ (h5 _ hu _ h8) (upair i i) (by simp [opair])) _ (by simp))
  refine ⟨hR, ?_, memP, ?_, fun F hF => ?_, fun f hf hfB => ?_, k1, k2, k3, k4, hτ.map_omCl hR' hB h.omB, hτ.map_omCl hR' hC h.omC,
    happ hB h.empty_mem h.transB h.appB k2 k1, happ hC h.empty_memC h.transC h.appC k3 (k4 _ k1), k5, fun u hu y hy hyu => k6 y ((memP y).2 ⟨hy, fun z hz => k2 _ hu _ (hyu z hz)⟩) u hu hyu, k7⟩
  · rw [← hBe]; exact hσ.func.app_mem hB'
  · have h4 := (hτ.d0 (p := fun _ c => ExtD (c 0) (c 5) (c 6) (c 7) (c 1) (c 2) (c 3) (c 4)) (.extD ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
      ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![W, E, P, B, C, omega, ∅, succ ∅]) (forall_vecCons hW (forall_vecCons hE (forall_vecCons hP
        (forall_vecCons hB (forall_vecCons hC (forall_vecCons hτ.dom.nat (forall_vecCons h0 (forall_vecCons h1 forall_vecEmpty))))))))).2 h.ext
    change ExtD (app τ W) (app τ omega) (app τ ∅) (app τ (succ ∅)) (app τ E) (app τ P) (app τ B) (app τ C) at h4
    rwa [hτ.nat, hτ.map_nat empty_mem_omega, hτ.map_nat one_mem_omega] at h4
  · have h4 := (hτ.d0 (p := fun _ c => ∀ F, F ∈ c 3 → IsFunc F (c 2) (c 1) → F ∈ c 0)
      (.ball ⟨_, fun _ _ => rfl⟩ (.imp (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
      (c := ![W, P, omega, K]) (forall_vecCons hW (forall_vecCons hP (forall_vecCons hτ.dom.nat (forall_vecCons hK forall_vecEmpty))))).2 fun F _ hF => h.seqW F hF
    change ∀ F, F ∈ app τ K → IsFunc F (app τ omega) (app τ P) → F ∈ app τ W at h4
    rw [hτ.nat] at h4
    have h5 := (hτ.mem_map hP hK).2 (h3 1)
    refine h4 F (hK'.full _ (hK'.prod_mem hK'.nat h5) F (hR'.omCl F ⟨fun p hp => ?_, hF.2⟩) hF.1) hF
    obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 (hF.1 p hp)
    exact opair_mem_prod.2 ⟨hi, hR'.trans _ hK'.mem _ (hK'.trans _ h5 _ hx)⟩
  · have h4 := (hτ.d0 (p := fun _ c => (∀ f, f ∈ c 1 → IsFunc f (c 2) (c 2) → f ∈ c 0) ∧ ∀ x, x ∈ c 2 → ∀ y, y ∈ c 2 → ∃ p, p ∈ c 2 ∧ p = opair x y)
      (.and (.ball ⟨_, fun _ _ => rfl⟩ (.imp (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))) (by prove_d0))
      (c := ![W, P, B]) (forall_vecCons hW (forall_vecCons hP (forall_vecCons hB forall_vecEmpty)))).2
        ⟨fun f hf hf' => h.funW f ((h.mem_P f).1 hf).1 hf', fun x hx y hy => ⟨_, hBB _ (opair_mem_prod.2 ⟨hx, hy⟩), rfl⟩⟩
    refine h4.1 f ((memP f).2 ⟨hf, fun p hp => ?_⟩) hfB
    obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 (hfB.1 p hp)
    obtain ⟨p, hp, rfl⟩ := h4.2 x hx y hy
    exact hp

end ZF

section ZFC

variable [IsZFC V]

namespace CopyCtx

variable {X M W E P B C N v σ R W' E' P' B' C' N' v' τ : V} (h : CopyCtx X M W E P B C N v σ R W' E' P' B' C' N' v' τ)

include h

/-- The copied map preserves bounded formulas. -/
theorem d0 {k : ℕ} {p : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hp : D0 p) {f : Fin k → V} (hf : ∀ i, f i ∈ X) (hf' : ∀ i, f i ∈ Fun M B) {a : V}
    (ha : a ∈ X) (ha' : a ∈ C) :
    p ⟨V⟩ (fun i => app v' (opair (app σ (f i)) (app τ a))) ↔ p ⟨V⟩ fun i => app v (opair (f i) a) := by
  have hfM : ∀ i, f i ∈ X ∩ M := fun i => mem_dom (hf i) (mem_Fun.1 (hf' i)).1
  obtain ⟨Q, hQ, hQM, h1⟩ := h.emb.exists_lvl (c := Matrix.vecCons B f) (forall_vecCons h.B_dom hfM)
  have hBQ : B ∈ Q := h1 0
  have hfQ : ∀ i, f i ∈ Q := fun i => h1 i.succ
  have hv : ∀ i u, u ∈ B → app (f i) u ∈ Q := fun i u hu => hQM.app_mem (hfQ i) (hQM.trans _ hBQ _ hu)
  have hp' := hp
  obtain ⟨φ, hφ, h2⟩ := hp'
  -- the set of the points where the values have the property
  let Y : V := sepS B (sq f) (app (SatF Q) (code φ))
  have hY : ∀ u, u ∈ B → (u ∈ Y ↔ p ⟨V⟩ fun i => app (f i) u) := fun u hu => by
    have h3 := (setEmb hQM.trans).realize_delta0 hφ fun i => ⟨app (f i) u, hv i u hu⟩
    rw [h2]
    refine ((mem_sepS_sq φ hv).trans (and_iff_right hu)).trans (Iff.trans ?_ h3.symm)
    exact rIn_iff φ fun i => ⟨app (f i) u, hv i u hu⟩
  have hYB : Y ⊆ B := fun u hu => ((mem_sepS_sq φ hv).1 hu).1
  have hYX : Y ∈ X := h.cl.sepS B h.B_mem _ (h.cl.sq_mem hf) _ (h.cl.app_mem _ (h.cl.satF Q (mem_inter.1 hQ).1) _ (h.cl.fin _ (code_mem_Vs φ)))
  -- its graph, as a bounded formula
  let g : Fin k → ∀ A : ZModel.{u}, (Fin (k + 1 + 1 + 1 + 1) → A) → A := fun i A c => c i.castSucc.castSucc.castSucc.castSucc
  have hval : ∀ {q : ∀ A : ZModel.{u}, (Fin k → A) → Prop}, D0 q → D0 fun A (c : Fin (k + 1 + 1 + 1 + 1) → A) => ∃ w : Fin k → A,
      (∀ i, w i ∈ c (Fin.last k).castSucc.castSucc.castSucc ∧ w i = app (c i.castSucc.castSucc.castSucc.castSucc) (c (Fin.last _))) ∧ q A w := fun {q} hq =>
    D0.values (P := fun A _ w => q A w) (f := g) (Q := fun A c => c (Fin.last k).castSucc.castSucc.castSucc) (x := fun A c => c (Fin.last _))
      (hq.subst fun i => ⟨_, fun _ _ => rfl⟩) (fun i => ⟨_, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
  have hYP : Y ∈ P := by
    refine (h.ult.mem_P Y).2 ⟨?_, hYB⟩
    have h3 := h.ult.mdl.sep_mem (hval hp) (c := Fin.snoc (Fin.snoc (Fin.snoc f Q : Fin (k + 1) → V) B : Fin (k + 1 + 1) → V) B)
      (Fin.lastCases (by simpa using h.ult.B_mem) (Fin.lastCases (by simpa using h.ult.B_mem) (Fin.lastCases (by simpa using hQM.mem) fun i => by
        simpa using (mem_Fun.1 (hf' i)).1))) h.ult.B_mem
    convert h3 using 1
    refine SetModel.ext fun u => ?_
    rw [mem_sep ((hval hp).dp_snoc _)]
    refine ⟨fun hu => ⟨hYB u hu, fun i => app (f i) u, fun i => ⟨by simpa using hv i u (hYB u hu), by simp⟩, (hY u (hYB u hu)).1 hu⟩, fun ⟨hu, w, hw, hpw⟩ => (hY u hu).2 ?_⟩
    rwa [show w = fun i => app (f i) u from funext fun i => by simpa using (hw i).2] at hpw
  have hYM := mem_dom hYX ((h.ult.mem_P Y).1 hYP).1
  -- the image of the set
  have hY' : ∀ u, u ∈ B' → (u ∈ app σ Y ↔ p ⟨V⟩ fun i => app (app σ (f i)) u) := by
    have h3 := (h.emb.d0 (p := fun A (c : Fin (k + 1 + 1 + 1) → A) => ∀ u, u ∈ c (Fin.last (k + 1)).castSucc → (∃ w : Fin k → A,
          (∀ i, w i ∈ c (Fin.last k).castSucc.castSucc ∧ w i = app (c i.castSucc.castSucc.castSucc) u) ∧ True) ∧
        (u ∈ c (Fin.last _) ↔ ∃ w : Fin k → A, (∀ i, w i ∈ c (Fin.last k).castSucc.castSucc ∧ w i = app (c i.castSucc.castSucc.castSucc) u) ∧ p A w))
      (.ball ⟨_, fun _ _ => rfl⟩ (.and (hval (q := fun _ _ => True) (D0.imp ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩ ⟨⊥, .falsum, fun _ _ => Iff.rfl⟩ |>.congr fun _ _ => by simp))
        (.iff (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (hval hp))))
      (c := Fin.snoc (Fin.snoc (Fin.snoc f Q : Fin (k + 1) → V) B : Fin (k + 1 + 1) → V) Y)
      (Fin.lastCases (by simpa using hYM) (Fin.lastCases (by simpa using h.B_dom) (Fin.lastCases (by simpa using hQ) fun i => by simpa using hfM i)))).2 (by
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        intro u hu
        refine ⟨⟨fun i => app (f i) u, fun i => ⟨hv i u hu, rfl⟩, trivial⟩, (hY u hu).trans ⟨fun h4 => ⟨_, fun i => ⟨hv i u hu, rfl⟩, h4⟩, fun ⟨w, hw, hpw⟩ => ?_⟩⟩
        rwa [show w = fun i => app (f i) u from funext fun i => (hw i).2] at hpw)
    simp only [Fin.snoc_castSucc, Fin.snoc_last, h.map_B] at h3
    intro u hu
    obtain ⟨⟨w, hw, -⟩, h4⟩ := h3 u hu
    obtain rfl : w = fun i => app (app σ (f i)) u := funext fun i => (hw i).2
    refine h4.trans ⟨fun ⟨w', hw', hpw⟩ => ?_, fun h5 => ⟨_, hw, h5⟩⟩
    rwa [show w' = fun i => app (app σ (f i)) u from funext fun i => (hw' i).2] at hpw
  have hta := h.tau_mem a ha ha'
  rw [h.ult.los h.isUlt hp hf' ha', h.ult'.los h.isUlt' hp (fun i => h.map_fun (hf i) (hf' i)) hta]
  have h4 : Al E P a (fun u => p ⟨V⟩ fun i => app (f i) u) ↔ a ∈ app E Y := by
    rw [← h.ult.al_iff ha' hYP]
    exact ⟨fun h5 => (h.ult.al_and ha' (h.ult.al_mem ha') h5).mono fun u ⟨hu, h6⟩ => (hY u hu).2 h6, fun h5 => h5.mono fun u hu => (hY u (hYB u hu)).1 hu⟩
  have h5 : Al E' P' (app τ a) (fun u => p ⟨V⟩ fun i => app (app σ (f i)) u) ↔ app τ a ∈ app E' (app σ Y) := by
    have hYP' := h.map_P Y hYX hYP
    rw [← h.ult'.al_iff hta hYP']
    exact ⟨fun h5 => (h.ult'.al_and hta (h.ult'.al_mem hta) h5).mono fun u ⟨hu, h6⟩ => (hY' u hu).2 h6,
      fun h5 => h5.mono fun u hu => (hY' u (((h.ult'.mem_P _).1 hYP').2 u hu)).1 hu⟩
  rw [h4, h5]
  exact h.tau_ext Y hYX hYP a ha ha'

/-- Finitely many represented elements have representations with a common element of the support, also after the maps are applied. -/
theorem exists_common {k : ℕ} {f a : Fin k → V} (hf : ∀ i, f i ∈ X) (hf' : ∀ i, f i ∈ Fun M B) (ha : ∀ i, a i ∈ X) (ha' : ∀ i, a i ∈ C) :
    ∃ e, e ∈ X ∧ e ∈ C ∧ ∃ g : Fin k → V, (∀ i, g i ∈ X) ∧ (∀ i, g i ∈ Fun M B) ∧ (∀ i, app v (opair (g i) e) = app v (opair (f i) (a i))) ∧
      ∀ i, app v' (opair (app σ (g i)) (app τ e)) = app v' (opair (app σ (f i)) (app τ (a i))) := by
  have he := h.cl.vc_mem ha
  have he' := h.ult.vcC ha'
  refine ⟨vc a, he, he', fun i => cmpA B (f i) (num i), fun i => h.cl.cmpA B h.B_mem _ (hf i) _ (h.cl.num_mem i),
    fun i => h.ult.cmpA_mem (hf' i) (num_mem_omega _), fun i => ?_, fun i => ?_⟩
  · rw [h.ult.app_cmpA h.isUlt (hf' i) he' (num_mem_omega _), app_vc]
  · rw [h.map_cmpA (hf i) (hf' i) (num_mem_omega _), h.ult'.app_cmpA h.isUlt' (h.map_fun (hf i) (hf' i)) (h.tau_mem _ he he') (num_mem_omega _),
      ← h.tau_app _ he he' _ (num_mem_omega _), app_vc]

theorem d0' {k : ℕ} {p : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hp : D0 p) {f a : Fin k → V} (hf : ∀ i, f i ∈ X) (hf' : ∀ i, f i ∈ Fun M B)
    (ha : ∀ i, a i ∈ X) (ha' : ∀ i, a i ∈ C) :
    p ⟨V⟩ (fun i => app v' (opair (app σ (f i)) (app τ (a i)))) ↔ p ⟨V⟩ fun i => app v (opair (f i) (a i)) := by
  obtain ⟨e, he, he', g, hg, hg', h1, h2⟩ := h.exists_common hf hf' ha ha'
  simpa only [h1, h2] using h.d0 hp hg hg' he he'

/-- **The copied map** from the ultrapower to the ultrapower of the target. -/
theorem exists_copy (hN : IsDom (X ∩ N) N) : ∃ ρ, PEmb ρ (X ∩ N) N N' ∧
    ∀ f, f ∈ X → f ∈ Fun M B → ∀ a, a ∈ X → a ∈ C → app v (opair f a) ∈ X → app ρ (app v (opair f a)) = app v' (opair (app σ f) (app τ a)) := by
  obtain ⟨ρ, hρ, h1⟩ := exists_fn (R := fun x y => ∃ f, f ∈ X ∧ f ∈ Fun M B ∧ ∃ a, a ∈ X ∧ a ∈ C ∧ x = app v (opair f a) ∧
    y = app v' (opair (app σ f) (app τ a))) (X ∩ N) fun x hx => by
      obtain ⟨f, hf, hf', a, ha, ha', e⟩ := h.rep x (mem_inter.1 hx).1 (mem_inter.1 hx).2
      exact ⟨_, f, hf, hf', a, ha, ha', e, rfl⟩
  have h2 : ∀ f, f ∈ X → f ∈ Fun M B → ∀ a, a ∈ X → a ∈ C → app v (opair f a) ∈ X → app ρ (app v (opair f a)) = app v' (opair (app σ f) (app τ a)) := by
    intro f hf hf' a ha ha' hx
    obtain ⟨g, hg, hg', b, hb, hb', h3, h4⟩ := h1 _ (mem_inter.2 ⟨hx, UltCtx.v_mem h.isUlt hf' ha'⟩)
    rw [h4]
    exact ((h.d0' (p := fun _ c => c 0 = c 1) (by prove_d0) (f := ![f, g]) (a := ![a, b]) (forall_vecCons hf (forall_vecCons hg forall_vecEmpty))
      (forall_vecCons hf' (forall_vecCons hg' forall_vecEmpty)) (forall_vecCons ha (forall_vecCons hb forall_vecEmpty))
      (forall_vecCons ha' (forall_vecCons hb' forall_vecEmpty))).2 h3).symm
  have hsd : ∀ {a}, a ∈ X → a ∈ C → app ρ a = app τ a := fun {a} ha ha' => by
    have h3 := h.ult.seed h.isUlt ha'
    have h4 := h2 _ (h.cl.idB B h.B_mem) h.ult.id_mem a ha ha' (h3.symm ▸ ha)
    rw [h3] at h4
    rw [h4, h.map_id, h.ult'.seed h.isUlt' (h.tau_mem a ha ha')]
  have hωB : (omega : V) ∈ B := h.ult.fullB _ h.ult.codes _ h.ult.omega_mem fun i hi => (SetModel.mem_Vs isOrd_omega).2 (by rwa [rk_ord (isOrd_omega.mem hi)])
  have hfn : IsFunc ρ (X ∩ N) N' := hρ.isFunc fun x hx => by
    obtain ⟨f, hf, hf', a, ha, ha', -, e⟩ := h1 x hx
    rw [e]; exact UltCtx.v_mem h.isUlt' (h.map_fun hf hf') (h.tau_mem a ha ha')
  refine ⟨ρ, .of_d0 hN h.isUlt.trans hfn (fun c hc => ?_) ?_ ?_ (fun Q hQ hQN => ?_) fun {k p} hp c hc => ?_, h2⟩
  · rw [hsd (h.cl.fin c hc) (h.ult.sub _ (h.ult.transB _ h.ult.codes _ hc)), h.tau_fix c hc]
  · rw [hsd h.cl.nat (h.ult.sub _ hωB), h.tau_omega]
  · rw [hsd h.cl.codes (h.ult.sub _ h.ult.codes), h.tau_codes]
  · obtain ⟨f, hf, hf', a, ha, ha', h3, h4⟩ := h1 Q hQ
    have hfM := mem_dom hf (mem_Fun.1 hf').1
    obtain ⟨L, hL, hLM, h5⟩ := h.emb.exists_lvl (c := ![B, f]) (forall_vecCons h.B_dom (forall_vecCons hfM forall_vecEmpty))
    have hLX := (mem_inter.1 hL).1
    have h6 : Q ∈ iu B v L := h3 ▸ (h.ult.mem_iu h.isUlt hf' ha' hLM.mem).2 ((h.ult.al_mem ha').mono fun u hu => hLM.app_mem (h5 1) (hLM.trans _ (h5 0) u hu))
    have h7 := (IsLvl.iff_of_mem h.isUlt.trans (h.ult.isLvl_iu h.isUlt hLM) h6).1 hQN
    have h8 := h.ult'.isLvl_iu h.isUlt' (h.emb.lvl L hL hLM)
    have h0 := h.ult.empty_memC
    have h0' := h.cl.nat_mem empty_mem_omega
    have hc := fun {x} (hx : x ∈ X ∩ M) => h.cl.cst B h.B_mem x (mem_inter.1 hx).1
    have hc' := fun {x} (hx : x ∈ X ∩ M) => h.ult.cst_mem (mem_inter.1 hx).2
    have hωM := mem_dom h.cl.nat h.ult.omega_mem
    have hWM := mem_dom h.cl.codes (h.ult.mem_M h.ult.codes)
    have h9 := (h.d0' (p := fun _ c => c 3 ∈ c 2 ∧ LvD (c 0) (c 1) (c 2) (c 3)) (.and (by prove_d0) (.lvD ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
      ⟨_, fun _ _ => rfl⟩)) (f := ![cst B omega, cst B (Vs omega), cst B L, f]) (a := ![∅, ∅, ∅, a])
      (forall_vecCons (hc hωM) (forall_vecCons (hc hWM) (forall_vecCons (hc hL) (forall_vecCons hf forall_vecEmpty))))
      (forall_vecCons (hc' hωM) (forall_vecCons (hc' hWM) (forall_vecCons (hc' hL) (forall_vecCons hf' forall_vecEmpty))))
      (forall_vecCons h0' (forall_vecCons h0' (forall_vecCons h0' (forall_vecCons ha forall_vecEmpty))))
      (forall_vecCons h0 (forall_vecCons h0 (forall_vecCons h0 (forall_vecCons ha' forall_vecEmpty))))).2 (by
        change app v (opair f a) ∈ iu B v L ∧ LvD (iu B v omega) (iu B v (Vs omega)) (iu B v L) (app v (opair f a))
        rw [h.ult.iu_omega h.isUlt, h.ult.iu_codes h.isUlt, ← h3]; exact ⟨h6, h7⟩)
    change app v' (opair (app σ f) (app τ a)) ∈ app v' (opair (app σ (cst B L)) (app τ ∅)) ∧ LvD (app v' (opair (app σ (cst B omega)) (app τ ∅)))
      (app v' (opair (app σ (cst B (Vs omega))) (app τ ∅))) (app v' (opair (app σ (cst B L)) (app τ ∅))) (app v' (opair (app σ f) (app τ a))) at h9
    rw [h.map_cst hωM, h.map_cst hWM, h.map_cst hL, h.emb.nat, h.emb.codes, h.tau_fix ∅ ((SetModel.mem_Vs isOrd_omega).2 (by
      rw [rk_ord (isOrd_omega.mem empty_mem_omega)]; exact empty_mem_omega)), ← h4] at h9
    change app ρ Q ∈ iu B' v' (app σ L) ∧ LvD (iu B' v' omega) (iu B' v' (Vs omega)) (iu B' v' (app σ L)) (app ρ Q) at h9
    rw [h.ult'.iu_omega h.isUlt', h.ult'.iu_codes h.isUlt'] at h9
    exact (IsLvl.iff_of_mem h.isUlt'.trans h8 h9.1).2 h9.2
  · choose f hf hf' a ha ha' h3 h4 using fun i => h1 _ (hc i)
    have h5 := h.d0' hp hf hf' ha ha'
    simp only [← h3, ← h4] at h5
    exact h5

/-- The copied map agrees with `τ` on the support. -/
theorem copy_seed {ρ : V} (hρ : ∀ f, f ∈ X → f ∈ Fun M B → ∀ a, a ∈ X → a ∈ C → app v (opair f a) ∈ X → app ρ (app v (opair f a)) =
    app v' (opair (app σ f) (app τ a))) {a : V} (ha : a ∈ X) (ha' : a ∈ C) : app ρ a = app τ a := by
  have h3 := h.ult.seed h.isUlt ha'
  have h4 := hρ _ (h.cl.idB B h.B_mem) h.ult.id_mem a ha ha' (h3.symm ▸ ha)
  rw [h3] at h4
  rw [h4, h.map_id, h.ult'.seed h.isUlt' (h.tau_mem a ha ha')]

end CopyCtx

end ZFC

end SetModel
