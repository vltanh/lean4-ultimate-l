module

public import UltimateL.Basic.Determinacy.RepresentedOrdinals
public import UltimateL.Basic.Suslin.GoodTreeDefs
public import UltimateL.Basic.Determinacy.DependentChoice
public import UltimateL.Basic.Suslin.PointedFunctions
public import UltimateL.Basic.Suslin.PointedTrees

/-!
# Sections of trees, and trees in two models with the same reals

Let `T` be a tree on `ω × κ` with the projection `U`.

* `sctT a x T κ` is a tree on `ω × κ`. In every outer model its projection is the section of `U` at `⟨a, x⟩`: the set of the reals `z` with `⟨a, x, z⟩ ∈ U` (`EndEmb.mem_proj_sctT`).
* `gsc a U x` is the section of `U` at `⟨a, x⟩`, as a set of reals.
* `EndEmb.exists_isNm`: a function onto an ordinal whose prewellorder belongs to a smaller model belongs to this model.
* `EndEmb.exists_eq_of_tree`: let `Q` and `R` be transitive models of ZF with the reals of `M`, and AD in `Q`. If `Q` contains a tree `T` on `ω × κ` and a norm of a set of reals onto `κ`, and `R`
  contains this norm, then `R` contains `T`. This is the coding lemma (`EndEmb.exists_eq_of_subset₂`) for the norm `sqN` onto the order type of the finite sequences of elements of `κ`.
* `EndEmb.exists_eq_of_isGT`: if `T` is a good tree in `Q` and `R` contains `U`, then `R` contains `κ` and `T`, because the first norm of `U` is given by a section of `U`.

## References

* Y. N. Moschovakis, *Descriptive set theory*, Section 7D.
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 3.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v w

/-! ### Sections of a tree -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {a x z T κ U : V}

/-- The section of the set `U` of reals at `⟨a, x⟩`. -/
noncomputable def gsc (a U x : V) : V := sep (Rl V) fun v => mk a (jn x v) ∈ U

@[defn] protected theorem DT.gsc {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => gsc (f c) (g c) (h c) := by
  unfold SetModel.gsc; prove_def

theorem mem_gsc : z ∈ gsc a U x ↔ z ∈ Rl V ∧ mk a (jn x z) ∈ U := mem_sep

theorem gsc_subset : gsc a U x ⊆ Rl V := fun _ h => (mem_gsc.1 h).1

/-- The tree whose projection is the section of the projection of `T` at `⟨a, x⟩`. The node `(s, t)` belongs to it if `(s', t) ∈ T` for the initial segment `s'` of `⟨a, x, s⟩` of the length of `s`. -/
noncomputable def sctT (a x T κ : V) : V := sep (prod (FinSeq omega) (FinSeq κ)) fun p => dom (pfst p) = dom (psnd p) ∧
  opair (rst (mk a (jn x (pad (pfst p)))) (dom (pfst p))) (psnd p) ∈ T

@[defn] protected theorem DT.sctT {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DT fun c => sctT (f c) (g c) (h c) (k c) := by
  unfold SetModel.sctT; prove_def

theorem opair_mem_sctT {s t : V} : opair s t ∈ sctT a x T κ ↔ (s ∈ FinSeq (omega : V) ∧ t ∈ FinSeq κ) ∧ dom s = dom t ∧ opair (rst (mk a (jn x (pad s))) (dom s)) t ∈ T := by
  rw [sctT, (mem_sep), opair_mem_prod, pfst_opair, psnd_opair]

/-- The digits of `⟨a, x, z⟩` below `m` depend on the digits of `z` below `m` only. -/
theorem rst_mk_jn {z' m : V} (ha : a ∈ (omega : V)) (hx : x ∈ Rl V) (hz : z ∈ Rl V) (hz' : z' ∈ Rl V) (hm : m ∈ (omega : V)) (h : rst z m = rst z' m) :
    rst (mk a (jn x z)) m = rst (mk a (jn x z')) m := by
  exact rst_jn_eq (cstR_mem ha) (jn_mem hx hz') (cstR_mem ha) (jn_mem hx hz) hm rfl (rst_jn_eq hx hz' hx hz hm rfl h)

theorem isTreeOn_sctT (ha : a ∈ (omega : V)) (hx : x ∈ Rl V) (hT : IsTreeOn T κ) : IsTreeOn (sctT a x T κ) κ := by
  refine ⟨fun p hp => ?_, fun s t m h hm => ?_⟩
  · obtain ⟨s, t, hs, ht, rfl⟩ := mem_prod.1 ((mem_sep).1 hp).1
    obtain ⟨-, h1, -⟩ := opair_mem_sctT.1 hp
    exact ⟨dom s, (mem_FinSeq_dom hs).1, s, t, (mem_FinSeq_dom hs).2, h1 ▸ (mem_FinSeq_dom ht).2, rfl⟩
  · obtain ⟨⟨hs, ht⟩, h1, h2⟩ := opair_mem_sctT.1 h
    obtain ⟨hk, hsf⟩ := mem_FinSeq_dom hs
    have htf := (mem_FinSeq_dom ht).2
    rw [← h1] at htf
    obtain ⟨h3, h4⟩ := pad_mem hs
    rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hk) with h5 | h5
    · have h6 := (isOrd_of_mem_omega hk).1 m h5
      have h7 : rst s m ∈ FinSeq (omega : V) := mem_FinSeq.2 ⟨m, hm, hsf.rst h6⟩
      have h8 : dom (rst s m) = m := (hsf.rst h6).dom_eq
      obtain ⟨h9, h10⟩ := pad_mem h7
      refine opair_mem_sctT.2 ⟨⟨h7, mem_FinSeq.2 ⟨m, hm, htf.rst h6⟩⟩, by rw [h8, (htf.rst h6).dom_eq], ?_⟩
      have h11 := hT.2 _ _ m h2 hm
      rw [rst_rst h6] at h11
      rw [h8] at h10 ⊢
      rwa [rst_mk_jn ha hx h9 h3 hm (by rw [h10, ← rst_rst (f := pad s) h6, h4])]
    · rwa [rst_eq_self_of_subset hs h5, rst_eq_self_of_subset ht (h1 ▸ h5)]

end Defs

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {a x T κ : W}

theorem map_pad (s : W) : e (pad s) = pad (e s) := by
  classical
  unfold pad
  rw [e.map_lam (F' := fun k => if k ∈ dom (e s) then app (e s) k else ∅) fun k _ => ?_, e.map_omega]
  rw [← e.map_dom, ← e.map_app, ← e.map_empty]
  by_cases h : k ∈ dom s
  · rw [ite_eq_left h, ite_eq_left (e.mem_iff.2 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (e.mem_iff.1 h')]

theorem map_gsc (ha : a ∈ (omega : W)) (hx : x ∈ Rl W) (hR : e (Rl W) = Rl U) (X : W) : e (gsc a X x) = gsc (e a) (e X) (e x) := by
  unfold gsc
  rw [e.map_sep (P' := fun v => SetModel.mk (e a) (jn (e x) v) ∈ e X) fun v hv => by rw [← e.map_jn hx hv, ← e.map_mk ha (jn_mem hx hv), e.mem_iff], hR]

/-- **The projection of the tree `sctT a x T κ`, in every outer model**: the section of the projection of `T` at `⟨a, x⟩`. -/
theorem mem_proj_sctT (ha : a ∈ (omega : W)) (hx : x ∈ Rl W) {z : U} (hz : z ∈ Rl U) :
    z ∈ proj (e (sctT a x T κ)) (e κ) ↔ SetModel.mk (e a) (jn (e x) z) ∈ proj (e T) (e κ) := by
  have ha' := e.mem_omega_iff.2 ha
  have hx' := e.mem_Rl_iff.2 hx
  have hv := mk_mem ha' (jn_mem hx' hz)
  have hzf := mem_Rl.1 hz
  rw [mem_proj, mem_proj, and_iff_right hzf, and_iff_right (mem_Rl.1 hv)]
  refine exists_congr fun b => and_congr_right fun hb => forall_congr' fun m => imp_congr_right fun hm => ?_
  obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
  have h1 := mem_omega_subset hm
  have h2 : rst z (e m) ∈ FinSeq (omega : U) := hzf.rst_mem_FinSeq hm
  have h3 : dom (rst z (e m)) = e m := (hzf.rst h1).dom_eq
  have h4 : rst b (e m) ∈ FinSeq (e κ) := hb.rst_mem_FinSeq hm
  have h5 : dom (rst b (e m)) = e m := (hb.rst h1).dom_eq
  rw [← e.map_omega, ← e.map_FinSeq] at h2
  rw [← e.map_FinSeq] at h4
  obtain ⟨s, hs, hs'⟩ := e.mem_map.1 h2
  obtain ⟨t, ht, ht'⟩ := e.mem_map.1 h4
  have h6 : dom s = m := by rw [← e.eq_iff, e.map_dom, ← hs', h3]
  have h7 : dom t = m := by rw [← e.eq_iff, e.map_dom, ← ht', h5]
  obtain ⟨h8, h9⟩ := pad_mem hs
  rw [hs', ht', ← e.map_opair, e.mem_iff, opair_mem_sctT, and_iff_right ⟨hs, ht⟩, and_iff_right (h6.trans h7.symm), h6, ← e.mem_iff, e.map_opair, e.map_rst,
    e.map_mk ha (jn_mem hx h8), e.map_jn hx h8, e.map_pad, rst_mk_jn ha' hx' (e.map_pad s ▸ e.mem_Rl_iff.2 h8) hz hm]
  rw [← e.map_pad, ← e.map_rst, ← h6, h9, ← hs', e.map_dom, ← hs', h3]

end EndEmb

theorem mem_proj_sctT {V : Type u} [L.Structure V] [IsZF V] {a x z T κ : V} (ha : a ∈ (omega : V)) (hx : x ∈ Rl V) :
    z ∈ proj (sctT a x T κ) κ ↔ z ∈ gsc a (proj T κ) x := by
  rw [mem_gsc]
  exact ⟨fun h => have hz := ((mem_sep).1 h).1; ⟨hz, ((EndEmb.id V).mem_proj_sctT ha hx hz).1 h⟩, fun h => ((EndEmb.id V).mem_proj_sctT ha hx h.1).2 h.2⟩

/-- The projection of `sctT a x T κ` is the section of the projection of `T`. -/
theorem proj_sctT {V : Type u} [L.Structure V] [IsZF V] {a x T κ : V} (ha : a ∈ (omega : V)) (hx : x ∈ Rl V) :
    proj (sctT a x T κ) κ = gsc a (proj T κ) x := SetModel.ext fun _ => mem_proj_sctT ha hx

/-! ### The norm of the finite sequences of elements of an ordinal -/

section SeqNorm

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {X φ κ r : V}

/-- The finite sequence of the ordinals `φ(y_i)`, `i < r(0)`, where `y_i` is the row `i` of `odd r`. -/
noncomputable def sqO (φ r : V) : V := lam (app r ∅) fun i => app φ (row i (odd r))

@[defn] protected theorem DT.sqO {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => sqO (f c) (g c) := by unfold SetModel.sqO; prove_def

/-- The reals that code a finite sequence of elements of `X`. -/
noncomputable def sqD (X : V) : V := sep (Rl V) fun r => ∀ i, i ∈ app r ∅ → row i (odd r) ∈ X

@[defn] protected theorem DT.sqD {f : (Fin n → V) → V} (hf : DT f) : DT fun c => sqD (f c) := by unfold SetModel.sqD; prove_def

/-- The sequence `s ⌢ ⟨a⟩` determines `s` and `a`. -/
theorem snoc_inj {S s t a b : V} (hs : s ∈ FinSeq S) (ht : t ∈ FinSeq S) (ha : a ∈ S) (hb : b ∈ S) (h : snoc s a = snoc t b) : s = t ∧ a = b := by
  have h1 : dom s = dom t := succ_inj (by rw [← dom_snoc hs ha, h, dom_snoc ht hb])
  have h2 := rst_snoc_of_subset hs ha fun _ h => h
  have h3 := rst_snoc_of_subset ht hb fun _ h => h
  rw [rst_dom_self hs] at h2
  rw [rst_dom_self ht] at h3
  have h4 := app_snoc_last (mem_FinSeq_dom hs).2 ha
  rw [h, h1, app_snoc_last (mem_FinSeq_dom ht).2 hb] at h4
  exact ⟨by rw [← h2, h, h1, h3], h4.symm⟩

/-- The norm on the reals that is given by the well-order of the finite sequences of elements of `κ`. -/
noncomputable def sqN (X φ κ : V) : V := lam (sqD X) fun r => app (seqIso κ) (sqO φ r)

theorem mem_sqD : r ∈ sqD X ↔ r ∈ Rl V ∧ ∀ i, i ∈ app r ∅ → row i (odd r) ∈ X := mem_sep

theorem sqO_mem (h : IsNm X φ κ) (hr : r ∈ sqD X) : sqO φ r ∈ FinSeq κ := by
  obtain ⟨hr, h1⟩ := mem_sqD.1 hr
  exact mem_FinSeq.2 ⟨_, (mem_Rl.1 hr).app_mem empty_mem_omega, (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact h.2.1.app_mem (h1 i hi)⟩

/-- Every finite sequence of elements of `κ` is coded by a real. -/
theorem exists_sqO_eq (hX : X ⊆ Rl V) (h : IsNm X φ κ) {s : V} (hs : s ∈ FinSeq κ) : ∃ r, r ∈ sqD X ∧ sqO φ r = s := by
  obtain ⟨hm, hsf⟩ := mem_FinSeq_dom hs
  obtain ⟨y, hy, h1⟩ := exists_row_fin hm (R := fun i x => x ∈ X ∧ app φ x = app s i) fun i hi => by
    obtain ⟨x, hx, h2⟩ := h.2.2 _ (hsf.app_mem hi)
    exact ⟨x, hX x hx, hx, h2⟩
  have hc := cstR_mem hm
  have h2 : app (mk (dom s) y) ∅ = dom s := by
    have h3 := app_jn_dbl hc hy empty_mem_omega
    rw [show dbl (∅ : V) = ∅ from natRec_empty (by prove_def)] at h3
    rw [mk, h3, cstR, app_lam empty_mem_omega]
  refine ⟨mk (dom s) y, mem_sqD.2 ⟨mk_mem hm hy, fun i hi => ?_⟩, ?_⟩
  · rw [odd_mk hm hy]; exact (h1 i (h2 ▸ hi)).1
  · have h3 : IsFn (sqO φ (mk (dom s) y)) (app (mk (dom s) y) ∅) := isFn_lam _
    rw [h2] at h3
    refine h3.ext hsf.isFn fun i hi => ?_
    have h4 : app (sqO φ (mk (dom s) y)) i = _ := app_lam (h2.symm ▸ hi)
    rw [h4, odd_mk hm hy]; exact (h1 i hi).2

theorem isNm_seqIso (hκ : IsOrd κ) : IsNm (FinSeq κ) (seqIso κ) (seqOrd κ) :=
  ⟨isOrd_seqOrd hκ, isFunc_seqIso hκ, fun _ hβ => exists_seqIso_eq hκ hβ⟩

theorem seqIso_subset_iff (hκ : IsOrd κ) {s t : V} (hs : s ∈ FinSeq κ) (ht : t ∈ FinSeq κ) : app (seqIso κ) s ⊆ app (seqIso κ) t ↔ ¬ SeqLt t s := by
  rw [← seqIso_mem_iff hκ ht hs, ((isNm_seqIso hκ).isOrd_app ht).not_mem_iff ((isNm_seqIso hκ).isOrd_app hs)]

theorem isNm_sqN (hX : X ⊆ Rl V) (h : IsNm X φ κ) : IsNm (sqD X) (sqN X φ κ) (seqOrd κ) := by
  have hN := isNm_seqIso h.1
  refine ⟨hN.1, (isFn_lam _).isFunc fun r hr => by rw [app_lam hr]; exact hN.2.1.app_mem (sqO_mem h hr), fun β hβ => ?_⟩
  obtain ⟨s, hs, rfl⟩ := hN.2.2 β hβ
  obtain ⟨r, hr, rfl⟩ := exists_sqO_eq hX h hs
  exact ⟨r, hr, app_lam hr⟩

/-- The relation on finite sequences that is coded by the set `S` of ordinals: the pair `(s, t)` has the code of `t ⌢ ⟨cs s⟩`. -/
noncomputable def sqT (κ S : V) : V := sep (prod (FinSeq omega) (FinSeq κ)) fun z => app (seqIso κ) (snoc (psnd z) (cs (pfst z))) ∈ S

@[defn] protected theorem DT.sqT {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => sqT (f c) (g c) := by unfold SetModel.sqT; prove_def

section Uniform

variable {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.gsc (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UT fun A c => gsc (f₁ A c) (f₂ A c) (f₃ A c) := by unfold SetModel.gsc; prove_up

open Classical in
@[defnu] protected theorem UT.pad (h₁ : UT f₁) : UT fun A c => pad (f₁ A c) := by unfold SetModel.pad; exact .lam (by prove_up) (.ite (by prove_up) (by prove_up) (by prove_up))

@[defnu] protected theorem UT.sctT (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => sctT (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.sctT; prove_up

end Uniform

end SeqNorm

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem isNm_iff {X g α : W} : IsNm (e X) (e g) (e α) ↔ IsNm X g α := by
  unfold IsNm
  rw [e.isOrd_iff, e.isFunc_iff, e.forall_mem]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun β => imp_congr_right fun _ => ?_
  rw [e.exists_mem]
  simp only [← e.map_app, e.eq_iff]

theorem seqLt_iff {s t : W} : SeqLt (e s) (e t) ↔ SeqLt s t := by
  unfold SeqLt
  rw [← e.map_dom, ← e.map_dom, e.mem_iff, e.eq_iff, e.exists_mem]
  simp only [← e.map_rst, ← e.map_app, e.eq_iff, e.mem_iff]

/-- The well-order of the finite sequences of elements of an ordinal is absolute. -/
theorem map_seqIso {κ : W} (hκ : IsOrd κ) : e (seqIso κ) = seqIso (e κ) ∧ e (seqOrd κ) = seqOrd (e κ) := by
  have h1 := e.isNm_iff.2 (isNm_seqIso hκ)
  rw [e.map_FinSeq] at h1
  refine h1.unique (isNm_seqIso (e.isOrd_iff.2 hκ)) fun s t hs ht => ?_
  rw [seqIso_subset_iff (e.isOrd_iff.2 hκ) hs ht]
  rw [← e.map_FinSeq] at hs ht
  obtain ⟨s, hs', rfl⟩ := e.mem_map.1 hs
  obtain ⟨t, ht', rfl⟩ := e.mem_map.1 ht
  rw [← e.map_app, ← e.map_app, e.subset_iff, seqIso_subset_iff hκ hs' ht', e.seqLt_iff]

theorem map_sqT {κ : W} (hκ : IsOrd κ) (S : W) : e (sqT κ S) = sqT (e κ) (e S) := by
  unfold sqT
  rw [e.map_sep (P' := fun z => app (seqIso (e κ)) (snoc (psnd z) (cs (pfst z))) ∈ e S) fun z _ => ?_, e.map_prod, e.map_FinSeq, e.map_FinSeq, e.map_omega]
  rw [← e.map_psnd, ← e.map_pfst, ← e.map_cs, ← e.map_snoc, ← (e.map_seqIso hκ).1, ← e.map_app, e.mem_iff]

theorem map_sqO (φ r : W) : e (sqO φ r) = sqO (e φ) (e r) := by
  unfold sqO
  rw [e.map_lam (F' := fun i => app (e φ) (row i (odd (e r)))) fun i _ => by rw [e.map_app, e.map_row, e.map_odd], e.map_app, e.map_empty]

theorem map_sqD (hR : e (Rl W) = Rl U) (X : W) : e (sqD X) = sqD (e X) := by
  unfold sqD
  rw [e.map_sep (P' := fun r => ∀ i, i ∈ app r ∅ → row i (odd r) ∈ e X) fun r _ => ?_, hR]
  rw [← e.map_empty, ← e.map_app, e.forall_mem]
  simp only [← e.map_odd, ← e.map_row, e.mem_iff]

theorem map_sqN (hR : e (Rl W) = Rl U) (X φ : W) {κ : W} (hκ : IsOrd κ) : e (sqN X φ κ) = sqN (e X) (e φ) (e κ) := by
  unfold sqN
  rw [e.map_lam (F' := fun r => app (seqIso (e κ)) (sqO (e φ) r)) fun r _ => by rw [e.map_app, e.map_sqO, (e.map_seqIso hκ).1], e.map_sqD hR]

/-- **A norm whose prewellorder belongs to a smaller model belongs to this model.** -/
theorem exists_isNm {X : W} {g α : U} (h : IsNm (e X) g α) {R : W → W → Prop} (hR : ∀ x y, x ∈ X → y ∈ X → (R x y ↔ app g (e x) ⊆ app g (e y)))
    (hd : DP fun c : Fin 2 → W => R (c 0) (c 1) := by prove_def) : ∃ g' α', IsNm X g' α' ∧ e g' = g ∧ e α' = α := by
  have hO : ∀ {x}, x ∈ X → IsOrd (app g (e x)) := fun hx => h.isOrd_app (e.mem_iff.2 hx)
  obtain ⟨g', α', h', h1⟩ := exists_norm (X := X) (R := R)
    (fun x y hx hy => by rw [hR x y hx hy, hR y x hy hx]; exact ((hO hx).mem_or_subset (hO hy)).imp_left fun h => (hO hy).1 _ h)
    (fun x y z hx hy hz h1 h2 => (hR x z hx hz).2 fun η h3 => (hR y z hy hz).1 h2 η ((hR x y hx hy).1 h1 η h3))
    (fun B hB ⟨x₀, hx₀⟩ => by
      obtain ⟨ξ, hξ, ⟨x, hx, rfl⟩, h2⟩ := (hO (hB _ hx₀)).exists_least (P := fun ξ => ∃ x, x ∈ e B ∧ app g x = ξ) ⟨_, e.mem_iff.2 hx₀, rfl⟩
      obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
      exact ⟨x, hx', fun y hy => (hR x y (hB x hx') (hB y hy)).2 (((hO (hB y hy)).not_mem_iff hξ).1 fun h3 => h2 _ h3 ⟨_, e.mem_iff.2 hy, rfl⟩)⟩) hd
  obtain ⟨h2, h3⟩ := (e.isNm_iff.2 h').unique h fun x y hx hy => by
    obtain ⟨x, hx', rfl⟩ := e.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
    rw [← e.map_app, ← e.map_app, e.subset_iff, ← h1 x y hx' hy', hR x y hx' hy']
  exact ⟨g', α', h', h2, h3⟩

end EndEmb

/-! ### Two models with the same reals -/

section TwoModels

variable {Q : Type u} {R : Type v} {M : Type w} [L.Structure Q] [L.Structure R] [L.Structure M] [IsZF Q] [IsZF R] [IsZF M] (e : EndEmb Q M) (f : EndEmb R M)
  (hQ : e (Rl Q) = Rl M) (hR : f (Rl R) = Rl M) (hAD : AD Q)

include hQ hR hAD

/-- **The coding lemma for two models.** If a norm of a set of reals onto `κ` belongs to `Q` and to `R`, and AD holds in `Q`, then every subset of `κ` in `Q` belongs to `R`. -/
theorem EndEmb.exists_eq_of_subset₂ {X π κ S : Q} {π' κ' : R} (hX : X ⊆ Rl Q) (hπ : IsNm X π κ) (hπ' : f π' = e π) (hκ' : f κ' = e κ) (hS : S ⊆ κ) :
    ∃ S', S' ⊆ κ' ∧ f S' = e S := by
  obtain ⟨d, hd, rfl⟩ := hAD.exists_cds hX hπ.1 hπ.2.1 hπ.2.2 hS
  have hd' := e.mem_Rl_iff.2 hd
  rw [← hR] at hd'
  obtain ⟨d', hd', h1⟩ := f.mem_map.1 hd'
  refine ⟨cds κ' π' d', cds_subset _ _ _, ?_⟩
  rw [f.map_cds hR ?_ hd', e.map_cds hQ (hπ.2.1.dom_eq ▸ hX) hd, hπ', hκ', h1]
  rw [← f.subset_iff, f.map_dom, hπ', ← e.map_dom, hπ.2.1.dom_eq, hR, ← hQ, e.subset_iff]; exact hX

/-- A tree on `ω × κ` of `Q` belongs to `R` if a norm of a set of reals onto `κ` belongs to both models. -/
theorem EndEmb.exists_eq_of_tree {X φ κ T : Q} {X' φ' κ' : R} (hX : X ⊆ Rl Q) (hφ : IsNm X φ κ) (hX' : f X' = e X) (hφ' : f φ' = e φ) (hκ' : f κ' = e κ) (hω : omega ⊆ κ)
    (hT : IsTreeOn T κ) : ∃ T', f T' = e T := by
  have hκ := hφ.1
  have hκo : IsOrd κ' := by rw [← f.isOrd_iff, hκ']; exact e.isOrd_iff.2 hκ
  have h1 := isNm_sqN hX hφ
  have h2 : f (sqN X' φ' κ') = e (sqN X φ κ) := by rw [f.map_sqN hR _ _ hκo, e.map_sqN hQ _ _ hκ, hX', hφ', hκ']
  have h3 : f (seqOrd κ') = e (seqOrd κ) := by rw [(f.map_seqIso hκo).2, (e.map_seqIso hκ).2, hκ']
  let F : Q → Q := fun z => app (seqIso κ) (snoc (psnd z) (cs (pfst z)))
  have hF : DT fun c : Fin 1 → Q => F (c 0) := by prove_def
  have h4 : ∀ {s t}, s ∈ FinSeq (omega : Q) → t ∈ FinSeq κ → snoc t (cs s) ∈ FinSeq κ := fun hs ht => snoc_mem_FinSeq ht (hω _ (cs_mem hs))
  have h5 : ∀ {z}, z ∈ T → ∃ s t, s ∈ FinSeq (omega : Q) ∧ t ∈ FinSeq κ ∧ z = opair s t := fun hz => by
    obtain ⟨m, hm, s, t, hs, ht, rfl⟩ := hT.1 _ hz
    exact ⟨s, t, mem_FinSeq.2 ⟨m, hm, hs⟩, mem_FinSeq.2 ⟨m, hm, ht⟩, rfl⟩
  obtain ⟨S, -, hS⟩ := EndEmb.exists_eq_of_subset₂ e f hQ hR hAD (S := repl T F) (fun _ h => ((mem_sep).1 h).1) h1 h2 h3 fun η hη => by
    obtain ⟨z, hz, rfl⟩ := (mem_repl).1 hη
    obtain ⟨s, t, hs, ht, rfl⟩ := h5 hz
    show app (seqIso κ) _ ∈ _
    rw [pfst_opair, psnd_opair]
    exact (isFunc_seqIso hκ).app_mem (h4 hs ht)
  have h6 : ∀ {s t}, s ∈ FinSeq (omega : Q) → t ∈ FinSeq κ → (app (seqIso κ) (snoc t (cs s)) ∈ repl T F ↔ opair s t ∈ T) := fun {s t} hs ht => by
    refine (mem_repl).trans ⟨fun ⟨z, hz, h⟩ => ?_, fun h => ⟨_, h, by show _ = app (seqIso κ) _; rw [pfst_opair, psnd_opair]⟩⟩
    obtain ⟨s', t', hs', ht', rfl⟩ := h5 hz
    have h7 : app (seqIso κ) (snoc t (cs s)) = app (seqIso κ) (snoc t' (cs s')) := by rw [h]; show app (seqIso κ) _ = _; rw [pfst_opair, psnd_opair]
    have h8 := seqIso_inj hκ (h4 hs ht) (h4 hs' ht') h7
    obtain ⟨h9, h10⟩ := snoc_inj ht ht' (hω _ (cs_mem hs)) (hω _ (cs_mem hs')) h8
    rwa [h9, cs_inj hs hs' h10]
  have h7 : T = sqT κ (repl T F) := SetModel.ext fun z => by
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨s, t, hs, ht, rfl⟩ := h5 hz
      exact (mem_sep).2 ⟨opair_mem_prod.2 ⟨hs, ht⟩, by rw [pfst_opair, psnd_opair]; exact (h6 ‹_› ‹_›).2 hz⟩
    · obtain ⟨hz, h7⟩ := (mem_sep).1 hz
      obtain ⟨s, hs, t, ht, rfl⟩ := mem_prod.1 hz
      rw [pfst_opair, psnd_opair] at h7
      exact (h6 ‹_› ‹_›).1 h7
  exact ⟨sqT κ' S, by rw [f.map_sqT hκo, hS, hκ', ← e.map_sqT hκ, ← h7]⟩

/-- **A good tree of `Q` belongs to every model with the same reals that contains its projection.** -/
theorem EndEmb.exists_eq_of_isGT {d : Fin 5 → ℕ} {κ T Ξ : Q} (h : IsGT d κ T Ξ) {U' : R} (hU : f U' = e (proj T κ)) : ∃ κ' T', f κ' = e κ ∧ f T' = e T := by
  obtain ⟨φ, hφ⟩ := h.norms
  have h0 := empty_mem_omega (V := Q)
  have h0' := empty_mem_omega (V := R)
  have hs : proj T κ ⊆ Rl Q := fun _ h => mem_Rl.2 (mem_proj.1 h).1
  have h1 := hφ.isNm h.ord
  have h2 : ∀ x, x ∈ U' → ∃ y, y ∈ proj T κ ∧ f x = e y := fun x hx => e.mem_map.1 (hU ▸ f.mem_iff.2 hx)
  have h3 : ∀ x, x ∈ U' → x ∈ Rl R := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := h2 x hx
    rw [← f.mem_Rl_iff, hxy]; exact e.mem_Rl_iff.2 (hs y hy)
  obtain ⟨g, α, hg, hg1, hα⟩ := f.exists_isNm (X := U') (g := e (app φ ∅)) (α := e κ) (R := fun x y => LeN (num (d 0)) U' ∅ x y) (by rw [hU]; exact e.isNm_iff.2 h1) fun x y hx hy => by
    obtain ⟨x', hx', hxx⟩ := h2 x hx
    obtain ⟨y', hy', hyy⟩ := h2 y hy
    rw [← f.leN_iff (num_mem_omega _) h0' (h3 x hx) (h3 y hy), hU, hxx, hyy, f.map_num, f.map_empty, ← e.map_num, ← e.map_empty,
      e.leN_iff (num_mem_omega _) h0 (hs x' hx') (hs y' hy'), hφ.le ∅ x' y' h0 (hs x' hx') (hs y' hy'), ← e.map_app, ← e.map_app, e.subset_iff]
    exact ⟨fun h => h.2.resolve_left fun h => h hy', fun h => ⟨hx', .inr h⟩⟩
  obtain ⟨T', hT'⟩ := EndEmb.exists_eq_of_tree e f hQ hR hAD hs h1 hU hg1 hα h.inf h.tree
  exact ⟨α, T', hα, hT'⟩

end TwoModels

end SetModel
