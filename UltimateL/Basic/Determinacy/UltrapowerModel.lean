module

public import UltimateL.Basic.Determinacy.ModelEmbeddings

/-!
# The ultrapower is a model

Let `N` be the ultrapower of the model `M` by an extender `E` on `B` with the support `C`, and `i : M → N` the map given by the constant functions.

* `UltCtx.isMdl`: `N` is a model; in particular it is closed under sequences of length `ω`.
* `UltCtx.pEmb`: `i` is elementary.
* `UltCtx.seed`: the identity and `a ∈ C` represent `a`; hence `C ⊆ N`, `i` is the identity on `B`, and `i(X) ∩ C = E(X)` (`UltCtx.mem_iu_iff`).
* `UltCtx.mem_of_subset`: `C` contains the elements of `N` that are subsets of elements of `C`.

## References

* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The constant function. -/
noncomputable def cst (B x : V) : V := lam B fun _ => x

@[defn] protected theorem DT.cst {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => cst (f c) (g c) := by
  unfold SetModel.cst; prove_def

theorem app_cst {B x u : V} (hu : u ∈ B) : app (cst B x) u = x := by rw [cst, app_lam hu]

/-- The image of `x` in the ultrapower. -/
noncomputable def iu (B v x : V) : V := app v (opair (cst B x) ∅)

@[defn] protected theorem DT.iu {f g k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) : DT fun c => iu (f c) (g c) (k c) := by
  unfold SetModel.iu; prove_def

/-- The embedding of `M` in the ultrapower. -/
noncomputable def ultEmb (M B v : V) : V := lam M (iu B v)

@[defn] protected theorem DT.ultEmb {f g k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) : DT fun c => ultEmb (f c) (g c) (k c) := by
  unfold SetModel.ultEmb; prove_def

theorem app_ultEmb {M B v x : V} (hx : x ∈ M) : app (ultEmb M B v) x = iu B v x := by rw [ultEmb, app_lam hx]

namespace UltCtx

variable {M W E P B C N v : V} (h : UltCtx M W E P B C)

include h

theorem cst_mem {x : V} (hx : x ∈ M) : cst B x ∈ Fun M B := by
  obtain ⟨Q, hQ, h1⟩ := h.mdl.lvl x hx
  exact h.lam_mem (R := fun _ c => c 2 = c 0) (by prove_d0) (c := ![x]) (forall_vecCons hx forall_vecEmpty) hQ.mem (by prove_def) (fun _ _ => h1)
    fun _ _ _ _ => Iff.rfl

theorem id_mem : lam B (fun u => u) ∈ Fun M B :=
  h.lam_mem (R := fun _ c => c 1 = c 0) (by prove_d0) (c := ![]) forall_vecEmpty h.B_mem (by prove_def) (fun _ hu => hu) fun _ _ _ _ => Iff.rfl

/-- The values of a function in the model outside of `X` can be replaced by an element of `X`. -/
theorem exists_funTo {f X x : V} (hf : f ∈ Fun M B) (hX : X ∈ M) (hx : x ∈ X) :
    ∃ g, g ∈ Fun M B ∧ IsFunc g B X ∧ ∀ u, u ∈ B → app f u ∈ X → app g u = app f u := by
  obtain ⟨g, hg, h1, h2⟩ := h.mdl.exists_fun (R := fun _ c => ∀ w, w ∈ c 1 → w = app (c 0) (c 2) → c 3 = w)
    (.ball ⟨_, fun _ _ => rfl⟩ (.imp (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
    (c := ![f, X]) (forall_vecCons (mem_Fun.1 hf).1 (forall_vecCons hX forall_vecEmpty)) h.B_mem hX fun u hu => by
      by_cases h3 : app f u ∈ X
      · exact ⟨_, h3, fun w _ hw => hw.symm⟩
      · exact ⟨x, hx, fun w hw hw' => (h3 (hw' ▸ hw)).elim⟩
  exact ⟨g, mem_Fun.2 ⟨hg, h1.isFn⟩, h1, fun u hu h3 => h2 u hu _ h3 rfl⟩

section

variable (hU : IsUlt E P B C M N v)

include hU

omit h in
theorem v_mem {f a : V} (hf : f ∈ Fun M B) (ha : a ∈ C) : app v (opair f a) ∈ N := hU.func.app_mem (opair_mem_prod.2 ⟨hf, ha⟩)

theorem iu_mem {x : V} (hx : x ∈ M) : iu B v x ∈ N := v_mem hU (h.cst_mem hx) h.empty_memC

theorem v_cst {x a : V} (hx : x ∈ M) (ha : a ∈ C) : app v (opair (cst B x) a) = iu B v x := by
  rw [iu, hU.eq_iff _ (h.cst_mem hx) a ha _ (h.cst_mem hx) _ h.empty_memC]
  exact (h.al_mem (h.twC ha h.empty_memC)).mono fun u hu => by rw [app_cst (h.appB u hu _), app_cst (h.appB u hu _)]

end

end UltCtx

end ZF

section ZFC

variable [IsZFC V]

namespace UltCtx

variable {M W E P B C N v : V} (h : UltCtx M W E P B C)

include h

section

variable (hU : IsUlt E P B C M N v)

include hU

/-- The embedding preserves bounded formulas. -/
theorem iu_d0 {k : ℕ} {p : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hp : D0 p) (c : Fin k → V) (hc : ∀ i, c i ∈ M) :
    p ⟨V⟩ (fun i => iu B v (c i)) ↔ p ⟨V⟩ c := by
  have h1 := h.los hU hp (fun i => h.cst_mem (hc i)) h.empty_memC
  refine h1.trans ⟨fun h2 => ?_, fun h2 => ?_⟩
  · obtain ⟨u, hu, h3⟩ := h.al_exists h.empty_memC h2
    simpa only [app_cst hu] using h3
  · exact (h.al_mem h.empty_memC).mono fun u hu => by simpa only [app_cst hu] using h2

theorem mem_iu {f a X : V} (hf : f ∈ Fun M B) (ha : a ∈ C) (hX : X ∈ M) : app v (opair f a) ∈ iu B v X ↔ Al E P a fun u => app f u ∈ X := by
  rw [← h.v_cst hU hX ha, h.mem_iff_al hU hf (h.cst_mem hX) ha]
  exact ⟨fun h1 => (h.al_and ha (h.al_mem ha) h1).mono fun u ⟨hu, h2⟩ => by rwa [app_cst hu] at h2,
    fun h1 => (h.al_and ha (h.al_mem ha) h1).mono fun u ⟨hu, h2⟩ => by rwa [app_cst hu]⟩

/-- The elements of `i(X)` are represented by functions with values in `X`. -/
theorem exists_of_mem_iu {x X : V} (hX : X ∈ M) (hx : x ∈ iu B v X) : ∃ f, f ∈ Fun M B ∧ IsFunc f B X ∧ ∃ a, a ∈ C ∧ x = app v (opair f a) := by
  obtain ⟨f, hf, a, ha, rfl⟩ := hU.surj x (hU.trans _ (h.iu_mem hU hX) x hx)
  have h1 := (h.mem_iu hU hf ha hX).1 hx
  obtain ⟨u₀, -, h2⟩ := h.al_exists ha h1
  obtain ⟨g, hg, hg1, hg2⟩ := h.exists_funTo hf hX h2
  exact ⟨g, hg, hg1, a, ha, (h.eq_iff_al hU hf hg ha).2 ((h.al_and ha (h.al_mem ha) h1).mono fun u ⟨hu, h3⟩ => (hg2 u hu h3).symm)⟩

/-- Every element of the ultrapower belongs to the image of a level that contains a given element. -/
theorem exists_lvl_iu {x y : V} (hx : x ∈ N) (hy : y ∈ M) : ∃ Q, IsLvl M Q ∧ y ∈ Q ∧ x ∈ iu B v Q := by
  obtain ⟨f, hf, a, ha, rfl⟩ := hU.surj x hx
  obtain ⟨Q, hQ, h1, h2⟩ := h.mdl.exists_lvl ![f, B] (forall_vecCons (mem_Fun.1 hf).1 (forall_vecCons h.B_mem forall_vecEmpty)) y hy
  exact ⟨Q, hQ, h1, (h.mem_iu hU hf ha hQ.mem).2 ((h.al_mem ha).mono fun u hu => hQ.app_mem (h2 0) (hQ.trans _ (h2 1) u hu))⟩

/-! ### Seeds -/

theorem seed_mem_iff {a b : V} (ha : a ∈ C) (hb : b ∈ C) :
    app v (opair (lam B fun u => u) a) ∈ app v (opair (lam B fun u => u) b) ↔ a ∈ b := by
  have hz := h.twC ha hb
  have h1 := h.al_mem_iff hz empty_mem_omega one_mem_omega
  rw [app_tw_zero, app_tw_one] at h1
  rw [hU.mem_iff _ h.id_mem a ha _ h.id_mem b hb, UMem, ← h1]
  exact ⟨fun h2 => (h.al_and hz (h.al_mem hz) h2).mono fun u ⟨hu, h3⟩ => by rwa [app_lam (h.appB u hu _), app_lam (h.appB u hu _)] at h3,
    fun h2 => (h.al_and hz (h.al_mem hz) h2).mono fun u ⟨hu, h3⟩ => by rwa [app_lam (h.appB u hu _), app_lam (h.appB u hu _)]⟩

/-- An element of the ultrapower that is bounded by an element of `C` is represented by the identity. -/
theorem exists_seed {f b c : V} (hf : f ∈ Fun M B) (hb : b ∈ C) (hc : c ∈ C)
    (h1 : Al E P (tw b c) fun u => app f (app u ∅) ∈ B ∧ app f (app u ∅) ⊆ app u (succ ∅)) :
    ∃ d, d ∈ C ∧ app v (opair f b) = app v (opair (lam B fun u => u) d) := by
  have hz := h.twC hb hc
  obtain ⟨g, hg, hgB, hg'⟩ := h.exists_funTo hf h.B_mem h.empty_mem
  have h0 := h.nat_mem empty_mem_omega
  have h1' := h.nat_mem one_mem_omega
  obtain ⟨hY, hY'⟩ := h.sep_mem (p := fun _ c => ValSub (c 0) (c 1) (c 4) (c 2) (c 3))
    (.valSub ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![B, g, ∅, succ ∅])
    (forall_vecCons h.B_mem (forall_vecCons (mem_Fun.1 hg).1 (forall_vecCons h0 (forall_vecCons h1' forall_vecEmpty))))
  obtain ⟨hZ, hZ'⟩ := h.sep_mem (p := fun _ c => ValApp (c 0) (c 1) (c 4) (c 2) (c 3))
    (.valApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![B, g, ∅, succ ∅])
    (forall_vecCons h.B_mem (forall_vecCons (mem_Fun.1 hg).1 (forall_vecCons h0 (forall_vecCons h1' forall_vecEmpty))))
  have h2 : tw b c ∈ app E (sep B fun x => ValSub B g x ∅ (succ ∅)) := (h.al_iff hz hY).1 ((h.al_and hz (h.al_mem hz) h1).mono fun u ⟨hu, h3, h4⟩ =>
    (hY' u).2 ⟨hu, _, h.appB u hu ∅, rfl, fun t _ (ht : t ∈ app g (app u ∅)) => h4 t (by rwa [hg' _ (h.appB u hu ∅) h3] at ht)⟩)
  obtain ⟨p, hp, ⟨_, -, h3, h4⟩, h5⟩ := h.ext.2.2.2.2.2.2.2.2.2.2.1 g (h.funW g (mem_Fun.1 hg).1 hgB) hgB _ hY (fun u hu => (hY' u).trans (and_iff_right hu)) _ hz h2
  have h6 := h5 _ hZ fun u hu => (hZ' u).trans (and_iff_right hu)
  rw [app_tw_zero] at h4
  have hp0 : app p ∅ = b := h3.symm.trans h4
  have hd := h.appC p hp (succ ∅)
  refine ⟨_, hd, (hU.eq_iff f hf b hb _ h.id_mem _ hd).2 ((h.uEq_iff hb hd hp empty_mem_omega one_mem_omega hp0 rfl).2 ?_)⟩
  have h7 : Al E P p fun u => app f (app u ∅) ∈ B := by
    have h8 := h.al_app hz empty_mem_omega (p := fun u => app f u ∈ B)
    rw [app_tw_zero] at h8
    have h9 := h.al_app hp empty_mem_omega (p := fun u => app f u ∈ B)
    rw [hp0] at h9
    exact h9.1 (h8.2 (h1.mono fun u hu => hu.1))
  refine (h.al_and hp (h.al_and hp (h.al_mem hp) h7) ((h.al_iff hp hZ).2 h6)).mono fun u ⟨⟨hu, h8⟩, h9⟩ => ?_
  obtain ⟨-, v₁, -, h10, w, -, h11, h12⟩ := (hZ' u).1 h9
  change v₁ = app u ∅ at h10
  change w = app g v₁ at h11
  change w = app u (succ ∅) at h12
  rw [app_lam (h.appB u hu _), ← h12, h11, h10, hg' _ (h.appB u hu ∅) h8]

/-- The identity and `a` represent `a`. -/
theorem seed {a : V} (ha : a ∈ C) : app v (opair (lam B fun u => u) a) = a := by
  refine mem_induction (P := fun a => a ∈ C → app v (opair (lam B fun u => u) a) = a) (by prove_def) (fun a ih ha => ?_) a ha
  refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨f, hf, b, hb, rfl⟩ := hU.surj x (hU.trans _ (v_mem hU h.id_mem ha) x hx)
    obtain ⟨t, ht, hat, htr⟩ := h.tcC a ha
    have hz := h.vcC (c := ![tw b a, tw b t, b, a, t]) (forall_vecCons (h.twC hb ha) (forall_vecCons (h.twC hb ht) (forall_vecCons hb (forall_vecCons ha
      (forall_vecCons ht forall_vecEmpty)))))
    have hn : ∀ j : ℕ, (num j : V) ∈ (omega : V) := num_mem_omega
    have z1 := app_vc ![tw b a, tw b t, b, a, t] 1
    have z2 := app_vc ![tw b a, tw b t, b, a, t] 2
    have z3 := app_vc ![tw b a, tw b t, b, a, t] 3
    have z4 := app_vc ![tw b a, tw b t, b, a, t] 4
    generalize vc ![tw b a, tw b t, b, a, t] = z at hz z1 z2 z3 z4
    change app z (num 1) = tw b t at z1
    change app z (num 2) = b at z2
    change app z (num 3) = a at z3
    change app z (num 4) = t at z4
    have h1 := (hU.mem_iff f hf b hb _ h.id_mem a ha).1 hx
    rw [h.uMem_iff hb ha hz (hn 2) (hn 3) z2 z3] at h1
    have h2 := (h.al_mem_iff hz (hn 3) (hn 4)).2 (by rwa [z3, z4])
    have h3 : Al E P z fun u => IsTrans (app u (num 4)) := by
      obtain ⟨hY, hY'⟩ := h.sep_mem (p := fun _ c => ∀ x, x ∈ c 0 → ∀ y, y ∈ x → y ∈ c 0) (by prove_d0) (c := ![]) forall_vecEmpty
      rw [← h.al_app hz (hn 4) (p := IsTrans), z4]
      exact ⟨_, hY, (h.ext.2.2.2.2.2.2.2.2.2.2.2 _ hY (fun u hu => (hY' u).trans (and_iff_right hu)) t ht).2 htr, fun u hu => ((hY' u).1 hu).2⟩
    have h4 : Al E P z fun u => app f (app u (num 2)) ∈ B ∧ app f (app u (num 2)) ⊆ app u (num 4) := by
      refine (h.al_and hz (h.al_and hz (h.al_mem hz) h1) (h.al_and hz h2 h3)).mono fun u ⟨⟨hu, h4⟩, h5, h6⟩ => ?_
      have h7 := h.appB u hu (num 4)
      rw [app_lam (h.appB u hu _)] at h4
      have h8 := h6 _ h5 _ h4
      exact ⟨h.transB _ h7 _ h8, h6 _ h8⟩
    obtain ⟨d, hd, h5⟩ := h.exists_seed hU hf hb ht (h.al_pair hz (h.twC hb ht) (hn 2) (hn 4) empty_mem_omega one_mem_omega
      (by rw [z2, app_tw_zero]) (by rw [z4, app_tw_one]) (q := fun u w => app f u ∈ B ∧ app f u ⊆ w) h4)
    rw [h5] at hx ⊢
    have h6 := (h.seed_mem_iff hU hd ha).1 hx
    rwa [ih d h6 hd]
  · have h1 := (h.seed_mem_iff hU (h.transC a ha x hx) ha).2 hx
    rwa [ih x hx (h.transC a ha x hx)] at h1

/-- The support is included in the ultrapower. -/
theorem C_sub : C ⊆ N := fun a ha => by rw [← h.seed hU ha]; exact v_mem hU h.id_mem ha

/-- `C` contains the elements of the ultrapower that are subsets of elements of `C`. -/
theorem mem_of_subset {x c : V} (hx : x ∈ N) (hc : c ∈ C) (hxc : x ⊆ c) : x ∈ C := by
  obtain ⟨f, hf, b, hb, rfl⟩ := hU.surj x hx
  have hz := h.twC hb hc
  have h1 := (h.los hU (p := fun _ c => ∀ t, t ∈ c 0 → t ∈ c 1) (by prove_d0) (c := ![cmpA B f ∅, cmpA B (lam B fun u => u) (succ ∅)])
    (forall_vecCons (h.cmpA_mem hf empty_mem_omega) (forall_vecCons (h.cmpA_mem h.id_mem one_mem_omega) forall_vecEmpty)) hz).1 (by
      change app v (opair (cmpA B f ∅) (tw b c)) ⊆ app v (opair (cmpA B (lam B fun u => u) (succ ∅)) (tw b c))
      rwa [h.app_cmpA hU hf hz empty_mem_omega, h.app_cmpA hU h.id_mem hz one_mem_omega, app_tw_zero, app_tw_one, h.seed hU hc])
  obtain ⟨Q, hQ, -, -, hv⟩ := h.exists_lvl_values (c := ![f]) (forall_vecCons hf forall_vecEmpty)
  obtain ⟨d, hd, h2⟩ := h.exists_seed hU hf hb hc ((h.al_and hz (h.al_mem hz) h1).mono fun u ⟨hu, h3⟩ => by
    change app (cmpA B f ∅) u ⊆ app (cmpA B (lam B fun u => u) (succ ∅)) u at h3
    rw [SetModel.app_cmpA hu, SetModel.app_cmpA hu, app_lam (h.appB u hu _)] at h3
    exact ⟨h.fullB _ (h.appB u hu (succ ∅)) _ (h.mdl.trans _ hQ.mem _ (hv 0 _ (h.appB u hu ∅))) h3, h3⟩)
  rw [h2, h.seed hU hd]; exact hd

/-- For a subset `X` of `B`, the extender gives the elements of `C` in the image of `X`. -/
theorem mem_iu_iff {a X : V} (ha : a ∈ C) (hX : X ∈ P) : a ∈ iu B v X ↔ a ∈ app E X := by
  have h1 := h.mem_iu hU h.id_mem ha ((h.mem_P X).1 hX).1
  rw [h.seed hU ha] at h1
  rw [h1, ← h.al_iff ha hX]
  exact ⟨fun h2 => (h.al_and ha (h.al_mem ha) h2).mono fun u ⟨hu, h3⟩ => by rwa [app_lam hu] at h3,
    fun h2 => (h.al_and ha (h.al_mem ha) h2).mono fun u ⟨hu, h3⟩ => by rwa [app_lam hu]⟩

/-- The embedding is the identity on `B`. -/
theorem iu_eq {b : V} (hb : b ∈ B) : iu B v b = b := by
  have hbC := h.sub b hb
  rw [← h.v_cst hU (h.mem_M hb) hbC]
  refine Eq.trans ((h.eq_iff_al hU (h.cst_mem (h.mem_M hb)) h.id_mem hbC).2 ?_) (h.seed hU hbC)
  obtain ⟨hY, hY'⟩ := h.sep_mem (p := fun _ c => c 1 = c 0) (by prove_d0) (c := ![b]) (forall_vecCons (h.mem_M hb) forall_vecEmpty)
  refine ⟨_, hY, (h.ext.2.2.2.2.2.2.2.2.2.1 b hb _ hY (fun u hu => (hY' u).trans (and_iff_right hu)) b hbC).2 rfl, fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := (hY' u).1 hu
  rw [app_cst h1, app_lam h1]; exact h2.symm

theorem C_sub_iu : C ⊆ iu B v B := fun a ha => (h.mem_iu_iff hU ha h.B_mem_P).2 (h.ext.2.2.1 a ha)

/-! ### Levels -/

theorem iu_omega : iu B v omega = omega :=
  (h.iu_d0 hU (p := fun _ c => c 0 = omega) (by prove_d0) ![omega] (forall_vecCons h.omega_mem forall_vecEmpty)).2 rfl

theorem iu_codes : iu B v (Vs omega) = Vs omega := h.iu_eq hU h.codes

/-- The embedding maps levels of levels to levels of levels. -/
theorem isLvl_iu_of_mem {L Q : V} (hL : L ∈ M) (hQ : Q ∈ M) (h1 : IsLvl L Q) : IsLvl (iu B v L) (iu B v Q) := by
  have h2 := (h.iu_d0 hU (p := fun _ c => LvD (c 0) (c 1) (c 2) (c 3)) (.lvD ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    ![omega, Vs omega, L, Q] (forall_vecCons h.omega_mem (forall_vecCons (h.mem_M h.codes) (forall_vecCons hL (forall_vecCons hQ forall_vecEmpty))))).2 h1
  change LvD (iu B v omega) (iu B v (Vs omega)) (iu B v L) (iu B v Q) at h2
  rwa [h.iu_omega hU, h.iu_codes hU] at h2

theorem isLvl_iu {Q : V} (hQ : IsLvl M Q) : IsLvl N (iu B v Q) := by
  have key : ∀ {x}, x ∈ N → ∃ L, L ∈ M ∧ IsLvl (iu B v L) (iu B v Q) ∧ x ∈ iu B v L ∧ iu B v L ⊆ N := fun hx => by
    obtain ⟨L, hL, h1, h2⟩ := h.exists_lvl_iu hU hx hQ.mem
    exact ⟨L, hL.mem, h.isLvl_iu_of_mem hU hL.mem hQ.mem ((IsLvl.iff_of_mem h.mdl.trans hL h1).1 hQ), h2, hU.trans _ (h.iu_mem hU hL.mem)⟩
  obtain ⟨L, hL, h1, h2, h3⟩ := key (h.iu_mem hU hQ.mem)
  obtain ⟨h4, h5, h6, h7, h8, h9, h10, ⟨g, hg, h11⟩, -⟩ := isLvl_iff.1 h1
  refine isLvl_iff.2 ⟨h3 _ h4, h3 _ h5, h3 _ h6, h3 _ h7, h8, h9, h10, ⟨g, h3 _ hg, h11⟩, fun y hy h12 h13 => ?_⟩
  obtain ⟨L', -, h14, h15, -⟩ := key hy
  exact (isLvl_iff.1 h14).2.2.2.2.2.2.2.2 y h15 h12 h13

/-- The ultrapower is a model. -/
theorem isMdl : IsMdl N := by
  refine ⟨hU.trans, fun s hs => ?_, fun x hx => ?_⟩
  · obtain ⟨f, hf, hf'⟩ := exists_fn (R := fun i f => f ∈ Fun M B ∧ ∃ a, a ∈ C ∧ app s i = app v (opair f a)) omega fun i hi => hU.surj _ (hs.app_mem hi)
    obtain ⟨a, ha, ha'⟩ := exists_fn (R := fun i a => a ∈ C ∧ app s i = app v (opair (app f i) a)) omega fun i hi => (hf' i hi).2
    have hfM : f ∈ M := h.mdl.omCl _ (hf.isFunc fun i hi => (mem_Fun.1 (hf' i hi).1).1)
    have haC : a ∈ C := h.omC _ (ha.isFunc fun i hi => (ha' i hi).1)
    obtain ⟨L, hL, hBL, hfL⟩ := h.mdl.exists_lvl ![f] (forall_vecCons hfM forall_vecEmpty) B h.B_mem
    obtain ⟨L', hL', hLL', -⟩ := h.mdl.exists_lvl ![] forall_vecEmpty _ hL.mem
    let F : V → V := fun u => lam omega fun i => app (app f i) (app u i)
    have hFa : ∀ u i, i ∈ (omega : V) → app (F u) i = app (app f i) (app u i) := fun u i hi => app_lam hi
    have hFL : ∀ u, u ∈ B → IsFunc (F u) omega L := fun u hu => (isFn_lam _).isFunc fun i hi => by
      rw [app_lam hi]; exact hL.app_mem (hL.app_mem (hfL 0) (hL.nat_mem hi)) (hL.trans _ hBL _ (h.appB u hu i))
    have hFb : ∀ u, u ∈ B → F u ∈ power (prod omega L) ∩ L' := fun u hu => by
      have h1 := hL'.prod_mem hL'.nat hLL'
      refine mem_inter.2 ⟨mem_power.2 (hFL u hu).1, hL'.full _ h1 _ (h.mdl.omCl _ ⟨fun p hp => ?_, (hFL u hu).2⟩) (hFL u hu).1⟩
      obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 ((hFL u hu).1 p hp)
      exact opair_mem_prod.2 ⟨hi, h.mdl.trans _ hL.mem _ hx⟩
    have hG : lam B F ∈ Fun M B := by
      refine h.lam_mem (R := fun _ c => IsFunc (c 5) (c 0) (c 1) ∧ ∀ i, i ∈ c 0 → ∃ x, x ∈ c 1 ∧ x = app (c 2) i ∧ ∃ w, w ∈ c 3 ∧ w = app (c 4) i ∧
          ∃ z, z ∈ c 1 ∧ z = app x w ∧ z = app (c 5) i)
        (.and (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.ball ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.and
          (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.bex ⟨_, fun _ _ => rfl⟩ (.and (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
            (.bex ⟨_, fun _ _ => rfl⟩ (.and (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))))))
        (c := ![omega, L, f, B]) (forall_vecCons h.omega_mem (forall_vecCons hL.mem (forall_vecCons hfM (forall_vecCons h.B_mem forall_vecEmpty))))
        (h.mdl.trans _ hL'.mem _ (hL'.pow _ (hL'.prod_mem hL'.nat hLL'))) (by prove_def) hFb fun u hu y _ => ?_
      constructor
      · rintro ⟨h1, h2⟩
        change IsFunc y omega L at h1
        refine h1.isFn.ext (hFL u hu).isFn fun i hi => ?_
        obtain ⟨x, -, h3, w, -, h4, z, -, h5, h6⟩ := h2 i hi
        change x = app f i at h3
        change w = app u i at h4
        change z = app y i at h6
        rw [← h6, h5, h3, h4, hFa u i hi]
      · intro h1
        change y = F u at h1
        subst h1
        exact ⟨hFL u hu, fun i hi => ⟨_, hL.app_mem (hfL 0) (hL.nat_mem hi), rfl, _, h.appB u hu i, rfl, app (F u) i, (hFL u hu).app_mem hi, hFa u i hi, rfl⟩⟩
    have hO : ∀ {k}, k ∈ (omega : V) → iu B v k = k := fun hk => h.iu_eq hU (h.transB _ h.codes _ ((SetModel.mem_Vs isOrd_omega).2 (by rwa [rk_ord (isOrd_omega.mem hk)])))
    have h1 : IsFn (app v (opair (lam B F) a)) omega := by
      have h2 := (h.los hU (p := fun _ c => IsFn (c 0) (c 1)) (.isFn ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![lam B F, cst B omega])
        (forall_vecCons hG (forall_vecCons (h.cst_mem h.omega_mem) forall_vecEmpty)) haC).2 ((h.al_mem haC).mono fun u hu => by
          change IsFn (app (lam B F) u) (app (cst B omega) u)
          rw [app_lam hu, app_cst hu]; exact (hFL u hu).isFn)
      change IsFn (app v (opair (lam B F) a)) (app v (opair (cst B omega) a)) at h2
      rwa [h.v_cst hU h.omega_mem haC, h.iu_omega hU] at h2
    rw [hs.isFn.ext h1 fun i hi => ?_]
    · exact v_mem hU hG haC
    · have hfi := (hf' i hi).1
      have h2 := (h.los hU (p := fun _ c => c 2 = app (c 0) (c 1)) (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
        (c := ![lam B F, cst B i, cmpA B (app f i) i]) (forall_vecCons hG (forall_vecCons (h.cst_mem (h.nat_mem hi)) (forall_vecCons (h.cmpA_mem hfi hi) forall_vecEmpty))) haC).2
          ((h.al_mem haC).mono fun u hu => by
            change app (cmpA B (app f i) i) u = app (app (lam B F) u) (app (cst B i) u)
            rw [app_lam hu, app_cst hu, SetModel.app_cmpA hu, hFa u i hi])
      change app v (opair (cmpA B (app f i) i) a) = app (app v (opair (lam B F) a)) (app v (opair (cst B i) a)) at h2
      rw [h.v_cst hU (h.nat_mem hi) haC, hO hi, h.app_cmpA hU hfi haC hi] at h2
      rw [← h2, (ha' i hi).2]
  · obtain ⟨Q, hQ, -, h1⟩ := h.exists_lvl_iu hU hx h.B_mem
    exact ⟨_, h.isLvl_iu hU hQ, h1⟩

/-- The embedding of a model in the ultrapower is elementary. -/
theorem pEmb : PEmb (ultEmb M B v) M M N := by
  have h1 : ∀ {x}, x ∈ M → app (ultEmb M B v) x = iu B v x := fun hx => app_ultEmb hx
  have hD := h.mdl.isDom ⟨_, h.B_mem⟩
  refine .of_d0 hD h.mdl.trans ((isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact h.iu_mem hU hx) (fun c hc => ?_) ?_ ?_ (fun Q hQ hQ' => ?_) fun {k p} hp c hc => ?_
  · have hcB := h.transB _ h.codes c hc
    rw [h1 (h.mem_M hcB), h.iu_eq hU hcB]
  · rw [h1 h.omega_mem, h.iu_omega hU]
  · rw [h1 (h.mem_M h.codes), h.iu_codes hU]
  · rw [h1 hQ]; exact h.isLvl_iu hU hQ'
  · rw [show (fun i => app (ultEmb M B v) (c i)) = fun i => iu B v (c i) from funext fun i => h1 (hc i)]
    exact h.iu_d0 hU hp c hc

end

end UltCtx

end ZFC

end SetModel
