module

public import UltimateL.Basic.Suslin.SmallTrees
public import UltimateL.Basic.Suslin.SuslinTrees
public import UltimateL.Basic.Suslin.TreeSections

/-!
# The relations on the list of the traces of types are Suslin

Let `S : SuslinTop V` be a largest class of Suslin sets, `δ = S.δ`, and let `R` be a tree on `ω × δ`. The sections `seT R δ e` of `R` are trees on `ω × δ`, and each of them gives for a real `x`
the list `trL (seT R δ e) δ x` of the traces of the types over the initial parts of the section.

* `IsPtCl.inR_tvD`: the function that lists the reals below a real has a graph in every pointclass.
* `SuslinTop.inP_typ`, `SuslinTop.inP_bT`: the type of a fixed finite sequence over the part of the section below a fixed `γ < δ` is a Suslin and co-Suslin set, uniformly in the section.
* An index `(ξ, k) ∈ δ × ω` of the list is coded by a real `p` with `odd p ∈ S.X`, `ξ = S.φ (odd p)` and `k = tg p`. The order of the indices (`SuslinTop.IxLe`, `SuslinTop.IxLt`) and the
  value at an index (`SuslinTop.IxV`) are given by Suslin sets (`SuslinTop.inP_ixLe`, `SuslinTop.inP_ixLt`, `SuslinTop.inP_ixV`).
* `SuslinTop.inP_trL`: the relation "`z` is the member of the list `trL (seT R δ e) δ x` at the ordinal with the code `u`" is Suslin in `e`, `x`, `u`, `z`.

The proof uses countable choice for reals, and it does not use the coding lemma: the description of the members of a list by sequences of indices and values (`faL_iff`) is positive in the
relations above, and the class of the Suslin sets is closed under both quantifiers over the reals.

## References

* Y. N. Moschovakis, *Descriptive set theory*, Sections 2F, 4C.
* A. S. Kechris, *AD and projective ordinals*, Cabal Seminar.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The reals below a real -/

section Below

variable {Γ : V} (hΓ : IsPtCl Γ) {x m : V → V}
include hΓ

theorem IsPtCl.inR_tvD_num {k : V} (hk : k ∈ (omega : V)) : InR Γ fun v => tvD v k := by
  refine tvD_induction (P := fun k => InR Γ fun v => tvD v k) (fun k _ h => ?_) (fun j m i hj hm hi h1 h2 => ?_) hk (by unfold InR InT InP; prove_def)
  · exact hΓ.inR_id.congr fun v _ => tvD_of_not v h
  · have h3 : InR Γ fun v => opnD j (tvD v m) (tvD v i) := by
      unfold opnD
      split
      · exact hΓ.inR_evn h1
      split
      · exact hΓ.inR_odd h1
      split
      · exact hΓ.inR_jn h1 h2
      · exact hΓ.inR_cf h1 h2
    exact h3.congr fun v _ => tvD_pr v hj hm hi

/-- The graph of the function that lists the reals below a real is in every pointclass. -/
theorem IsPtCl.inR_tvD (hx : InR Γ x) (hm : InN Γ m) : InR Γ fun v => tvD (x v) (m v) := by
  refine hΓ.inT_map₂ (F := tvD) (c₁ := fun b => b) (c₂ := tg) ⟨fun v hv => ⟨_, tvD_mem (evn_mem hv) (tg_mem (odd_mem hv)), rfl⟩, ?_⟩ hx hm
  have h := hΓ.of_forall_num (P := fun v k => odd v = tvD (evn v) k) fun k hk => (hΓ.inR_tvD_num hk).2
  refine (hΓ.comp h (x := fun u => jn (jn (evn (evn u)) (odd u)) (odd (evn u))) (by prove_inp)).congr fun u hu => ?_
  have h1 := evn_mem hu
  rw [evn_jn (jn_mem (evn_mem h1) (odd_mem hu)) (odd_mem h1), odd_jn (jn_mem (evn_mem h1) (odd_mem hu)) (odd_mem h1), evn_jn (evn_mem h1) (odd_mem hu), odd_jn (evn_mem h1) (odd_mem hu)]

end Below

macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inR_tvD (by ptcl) ?_ ?_)

namespace SuslinTop

variable (S : SuslinTop V) {R γ s ξ : V}

/-! ### Types over the initial parts of a section -/

section TypesOfSections

variable (hR : IsTreeOn R S.δ)
include hR

/-- **The type of a finite sequence over an initial part of a section** is Suslin and co-Suslin, uniformly in the section. -/
theorem inP_typ (hγ : γ ∈ S.δ) (hs : s ∈ FinSeq γ) : InP (scsC V) fun w => odd w ∈ typ (trT (seT R S.δ (evn w)) γ) γ s := by
  have hΛ := S.isSdPtCl
  have hT : IsTreeOn (trT R γ) γ := isTreeOn_trT hR
  have hd := (mem_FinSeq_dom hs).1
  have h1 := hΛ.of_forall_num (P := fun v k => opair (rst v k) (rst s k) ∈ trT R γ) fun k hk => hΛ.inP_rst hk (Q := fun r => opair r (rst s k) ∈ trT R γ)
  have h2 := hΛ.of_forall_num (P := fun v k => ((evn (evn v) ∉ proj (trT R γ) γ ∧ odd (evn v) ∉ proj (trT R γ) γ) ∧
      app (trk (trT R γ) γ (evn (evn v))) (rst s k) ⊆ app (trk (trT R γ) γ (odd (evn v))) (rst s (tg (odd v))))) fun k hk =>
    hΛ.of_forall_num (P := fun v k' => (evn v ∉ proj (trT R γ) γ ∧ odd v ∉ proj (trT R γ) γ) ∧ app (trk (trT R γ) γ (evn v)) (rst s k) ⊆ app (trk (trT R γ) γ (odd v)) (rst s k'))
      fun k' hk' => S.inP_trk hγ hT (rst_mem_FinSeq_num hs hk) (rst_mem_FinSeq_num hs hk')
  have h3 := hΛ.comp h1 (x := fun w => jn (jn (evn w) (odd (evn (odd (odd w))))) (evn (odd (odd w)))) (by prove_inp)
  have h4 := hΛ.comp h2 (x := fun w => jn (jn (jn (jn (evn w) (odd (evn (odd (odd w))))) (jn (evn w) (odd (odd (odd (odd w)))))) (odd (odd (odd w)))) (evn (odd (odd w)))) (by prove_inp)
  have h5 : InP (scsC V) fun w => cnL (odd w) ⊆ dom s ∧ cnR (odd w) ⊆ dom s := by unfold cnL cnR; prove_inp
  have h6 : ∀ m : ℕ, InP (scsC V) fun w => tg (odd w) = num m := fun m => by prove_inp
  refine (hΛ.and h5 (hΛ.or (h6 0) (hΛ.or (hΛ.and (h6 1) h3) (hΛ.and (h6 2) h4)))).congr fun w hw => ?_
  have he := evn_mem hw
  have hc := odd_mem hw
  have hL := evn_mem (odd_mem hc)
  have hR' := odd_mem (odd_mem hc)
  have hx := odd_mem hL
  have hy := odd_mem hR'
  have hex := jn_mem he hx
  have hey := jn_mem he hy
  have hp := jn_mem hex hey
  have hq := jn_mem hp hR'
  rw [mem_typ, and_iff_right hc, TyC]
  simp only [evn_jn hex hL, odd_jn hex hL, evn_jn hex hey, odd_jn hex hey, evn_jn hp hR', odd_jn hp hR', evn_jn hq hL, odd_jn hq hL]
  rw [opair_mem_trT_seT hR he (crL_mem hc) (cnL_mem hc), mem_proj_trT_seT hR he (crL_mem hc), mem_proj_trT_seT hR he (crR_mem hc), trk_trT_seT hR he (crL_mem hc), trk_trT_seT hR he (crR_mem hc)]
  rfl

/-- The type of the pair of rank `ξ` over the section is Suslin and co-Suslin, uniformly in the section. -/
theorem inP_bT (ξ : V) : InP (scsC V) fun w => odd w ∈ bT (seT R S.δ (evn w)) S.δ ξ := by
  have hΛ := S.isSdPtCl
  by_cases h : ∃ γ, γ ∈ S.δ ∧ ∃ s, s ∈ FinSeq γ ∧ pcK S.δ (opair γ s) = ξ
  · obtain ⟨γ, hγ, s, hs, rfl⟩ := h
    exact (S.inP_typ hR hγ hs).congr fun w _ => by rw [bT_pcK S.isOrd_δ hγ hs]
  · exact (hΛ.const False).congr fun w _ => iff_of_false (fun h1 => by obtain ⟨-, γ, hγ, s, hs, h2, -⟩ := mem_bT.1 h1; exact h ⟨γ, hγ, s, hs, h2⟩) id

omit hR in
/-- The set of the members of the complete set with norm `ξ` is Suslin and co-Suslin. -/
theorem inP_fiber (hξ : ξ ∈ S.δ) : InP (scsC V) fun v => v ∈ S.X ∧ app S.φ v = ξ := by
  have hΛ := S.isSdPtCl
  refine (hΛ.and (S.inP_mem (S.reg.1.2.2 ξ hξ)) (hΛ.not (S.inP_mem hξ))).congr fun v _ => ?_
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨⟨h, mem_succ.2 (.inr rfl)⟩, fun h1 => mem_irrefl _ h1.2⟩
  · rintro ⟨⟨h, h1⟩, h2⟩; exact ⟨h, (mem_succ.1 h1).resolve_left fun h3 => h2 ⟨h, h3⟩⟩

theorem inP_mem_bT : InP (susC V) fun v => evn v ∈ S.X ∧ odd (odd v) ∈ bT (seT R S.δ (evn (odd v))) S.δ (app S.φ (evn v)) := by
  have hΛ := S.isSdPtCl
  refine (S.ex_sus (P := fun ξ v => (evn v ∈ S.X ∧ app S.φ (evn v) = ξ) ∧ odd (odd v) ∈ bT (seT R S.δ (evn (odd v))) S.δ ξ) (.refl _) fun ξ hξ =>
    (hΛ.and (hΛ.comp (S.inP_fiber hξ) (by prove_inp)) (hΛ.comp (S.inP_bT hR ξ) (by prove_inp))).sus).congr fun v _ => ?_
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, S.norm.2.1.app_mem h1, ⟨h1, rfl⟩, h2⟩
  · rintro ⟨_, _, ⟨h1, rfl⟩, h2⟩; exact ⟨h1, h2⟩

theorem inP_notMem_bT : InP (susC V) fun v => evn v ∈ S.X ∧ odd (odd v) ∉ bT (seT R S.δ (evn (odd v))) S.δ (app S.φ (evn v)) := by
  have hΛ := S.isSdPtCl
  refine (S.ex_sus (P := fun ξ v => (evn v ∈ S.X ∧ app S.φ (evn v) = ξ) ∧ odd (odd v) ∉ bT (seT R S.δ (evn (odd v))) S.δ ξ) (.refl _) fun ξ hξ =>
    (hΛ.and (hΛ.comp (S.inP_fiber hξ) (by prove_inp)) (hΛ.not (hΛ.comp (S.inP_bT hR ξ) (by prove_inp)))).sus).congr fun v _ => ?_
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, S.norm.2.1.app_mem h1, ⟨h1, rfl⟩, h2⟩
  · rintro ⟨_, _, ⟨h1, rfl⟩, h2⟩; exact ⟨h1, h2⟩

end TypesOfSections

/-! ### Codes for the indices of the list -/

section Indices

/-- The index with the code `p`: the pair of the norm of the real `odd p` and the first digit of `p`. -/
noncomputable def ixP (p : V) : V := opair (app S.φ (odd p)) (tg p)

/-- The index with the code `p` is at most the index with the code `q`, or `q` is not a code. -/
def IxLe (p q : V) : Prop := (odd p ∈ S.X ∧ (odd q ∉ S.X ∨ app S.φ (odd p) ∈ app S.φ (odd q))) ∨
  ((odd p ∈ S.X ∧ (odd q ∉ S.X ∨ app S.φ (odd p) ⊆ app S.φ (odd q))) ∧ tg p ⊆ tg q)

/-- The index with the code `p` is less than the index with the code `q`, or `q` is not a code. -/
def IxLt (p q : V) : Prop := (odd p ∈ S.X ∧ (odd q ∉ S.X ∨ app S.φ (odd p) ∈ app S.φ (odd q))) ∨
  ((odd p ∈ S.X ∧ (odd q ∉ S.X ∨ app S.φ (odd p) ⊆ app S.φ (odd q))) ∧ tg p ∈ tg q)

/-- The real `z` is the value of the list for the section of `R` at `e` and the real `x`, at the index with the code `p`. -/
def IxV (R p e x z : V) : Prop := odd p ∈ S.X ∧ z = vT (seT R S.δ e) S.δ x (app S.φ (odd p)) (tg p)

@[defn] protected theorem _root_.SetModel.DT.ixP {f : (Fin n → V) → V} (hf : DT f) : DT fun c => S.ixP (f c) := by unfold SetModel.SuslinTop.ixP; prove_def
@[defn] protected theorem _root_.SetModel.DP.ixLe {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => S.IxLe (f c) (g c) := by
  unfold SetModel.SuslinTop.IxLe; prove_def
@[defn] protected theorem _root_.SetModel.DP.ixLt {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => S.IxLt (f c) (g c) := by
  unfold SetModel.SuslinTop.IxLt; prove_def
@[defn] protected theorem _root_.SetModel.DP.ixV {f g h k l : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hl : DT l) :
    DP fun c => S.IxV (f c) (g c) (h c) (k c) (l c) := by unfold SetModel.SuslinTop.IxV; prove_def

variable {p q e x z : V → V}

theorem inP_ixLe (hp : InR (susC V) p) (hq : InR (susC V) q) : InP (susC V) fun v => S.IxLe (p v) (q v) := by
  have hΓ := S.ptCl
  exact hΓ.or (hΓ.rel₂ (c₁ := fun b => b) (c₂ := fun b => b) (R := fun a b => a ∈ S.X ∧ (b ∉ S.X ∨ app S.φ a ∈ app S.φ b)) S.inP_lt (hΓ.inR_odd hp) (hΓ.inR_odd hq))
    (hΓ.and (hΓ.rel₂ (c₁ := fun b => b) (c₂ := fun b => b) (R := fun a b => a ∈ S.X ∧ (b ∉ S.X ∨ app S.φ a ⊆ app S.φ b)) S.inP_le (hΓ.inR_odd hp) (hΓ.inR_odd hq)) (by prove_inp))

theorem inP_ixLt (hp : InR (susC V) p) (hq : InR (susC V) q) : InP (susC V) fun v => S.IxLt (p v) (q v) := by
  have hΓ := S.ptCl
  exact hΓ.or (hΓ.rel₂ (c₁ := fun b => b) (c₂ := fun b => b) (R := fun a b => a ∈ S.X ∧ (b ∉ S.X ∨ app S.φ a ∈ app S.φ b)) S.inP_lt (hΓ.inR_odd hp) (hΓ.inR_odd hq))
    (hΓ.and (hΓ.rel₂ (c₁ := fun b => b) (c₂ := fun b => b) (R := fun a b => a ∈ S.X ∧ (b ∉ S.X ∨ app S.φ a ⊆ app S.φ b)) S.inP_le (hΓ.inR_odd hp) (hΓ.inR_odd hq)) (by prove_inp))

/-- **The graph of the function that gives the values of the list is Suslin**, for the codes of the indices. -/
theorem inP_ixV (hR : IsTreeOn R S.δ) (hp : InR (susC V) p) (he : InR (susC V) e) (hx : InR (susC V) x) (hz : InR (susC V) z) :
    InP (susC V) fun v => S.IxV R (p v) (e v) (x v) (z v) := by
  have hΓ := S.ptCl
  have h1 : ∀ {a b c : V → V}, InR (susC V) a → InR (susC V) b → InR (susC V) c → InP (susC V) fun v => a v ∈ S.X ∧ c v ∈ bT (seT R S.δ (b v)) S.δ (app S.φ (a v)) := fun {a b c} ha hb hc =>
    (hΓ.comp (S.inP_mem_bT hR) (x := fun v => jn (a v) (jn (b v) (c v))) (by prove_inp)).congr fun v hv => by
      have h := jn_mem (hb.mem hv) (hc.mem hv)
      rw [evn_jn (ha.mem hv) h, odd_jn (ha.mem hv) h, evn_jn (hb.mem hv) (hc.mem hv), odd_jn (hb.mem hv) (hc.mem hv)]
  have h2 : ∀ {a b c : V → V}, InR (susC V) a → InR (susC V) b → InR (susC V) c → InP (susC V) fun v => a v ∈ S.X ∧ c v ∉ bT (seT R S.δ (b v)) S.δ (app S.φ (a v)) := fun {a b c} ha hb hc =>
    (hΓ.comp (S.inP_notMem_bT hR) (x := fun v => jn (a v) (jn (b v) (c v))) (by prove_inp)).congr fun v hv => by
      have h := jn_mem (hb.mem hv) (hc.mem hv)
      rw [evn_jn (ha.mem hv) h, odd_jn (ha.mem hv) h, evn_jn (hb.mem hv) (hc.mem hv), odd_jn (hb.mem hv) (hc.mem hv)]
  have h3 : InP (susC V) fun v => ∀ m, m ∈ (omega : V) →
      (app (z v) m = ∅ ∧
        ((tg (tvD (x v) (tg (p v))) = ∅ ∧ odd (p v) ∈ S.X ∧ cf (odd (tvD (x v) (tg (p v)))) (tvD (x v) m) ∈ bT (seT R S.δ (e v)) S.δ (app S.φ (odd (p v)))) ∨
          (tg (tvD (x v) (tg (p v))) ≠ ∅ ∧ odd (p v) ∈ S.X ∧ cf (odd (tvD (x v) (tg (p v)))) (tvD (x v) m) ∉ bT (seT R S.δ (e v)) S.δ (app S.φ (odd (p v)))))) ∨
      (app (z v) m = succ ∅ ∧
        ((tg (tvD (x v) (tg (p v))) = ∅ ∧ odd (p v) ∈ S.X ∧ cf (odd (tvD (x v) (tg (p v)))) (tvD (x v) m) ∉ bT (seT R S.δ (e v)) S.δ (app S.φ (odd (p v)))) ∨
          (tg (tvD (x v) (tg (p v))) ≠ ∅ ∧ odd (p v) ∈ S.X ∧ cf (odd (tvD (x v) (tg (p v)))) (tvD (x v) m) ∈ bT (seT R S.δ (e v)) S.δ (app S.φ (odd (p v)))))) := by
    refine hΓ.allN (hΓ.or (hΓ.and (by prove_inp) (hΓ.or (hΓ.and (by prove_inp) (h1 ?_ ?_ ?_)) (hΓ.and (by prove_inp) (h2 ?_ ?_ ?_))))
      (hΓ.and (by prove_inp) (hΓ.or (hΓ.and (by prove_inp) (h2 ?_ ?_ ?_)) (hΓ.and (by prove_inp) (h1 ?_ ?_ ?_))))) <;> prove_inp
  refine h3.congr fun v hv => ?_
  have hxv := hx.mem hv
  rw [IxV, vT, eq_trE_iff (hz.mem hv)]
  constructor
  · rintro ⟨h, h4⟩ m hm
    have h5 := h4 m hm
    rw [mem_rd, and_iff_right (tvD_mem hxv hm)] at h5
    tauto
  · intro h4
    have h : odd (p v) ∈ S.X := by have h5 := h4 ∅ empty_mem_omega; tauto
    refine ⟨h, fun m hm => ?_⟩
    have h5 := h4 m hm
    rw [mem_rd, and_iff_right (tvD_mem hxv hm)]
    tauto

variable {a b : V}

theorem ixP_mem (h : odd a ∈ S.X) (ha : a ∈ Rl V) : S.ixP a ∈ prod S.δ omega := opair_mem_prod.2 ⟨S.norm.2.1.app_mem h, tg_mem ha⟩

theorem exists_ixP {i : V} (hi : i ∈ prod S.δ omega) : ∃ a, a ∈ Rl V ∧ odd a ∈ S.X ∧ S.ixP a = i := by
  obtain ⟨ξ, k, hξ, hk, rfl⟩ := mem_prod.1 hi
  obtain ⟨y, hy, rfl⟩ := S.norm.2.2 ξ hξ
  have hy' := S.sub y hy
  exact ⟨SetModel.mk k y, mk_mem hk hy', by rwa [odd_mk hk hy'], by rw [ixP, odd_mk hk hy', tg_mk hk hy']⟩

theorem ixLt_iff (ha : a ∈ Rl V) (hb : b ∈ Rl V) (hb' : odd b ∈ S.X) :
    S.IxLt a b ↔ odd a ∈ S.X ∧ opair (S.ixP a) (S.ixP b) ∈ lexR (memR S.δ) S.δ (memR omega) omega := by
  by_cases ha' : odd a ∈ S.X
  · have h1 := S.norm.2.1.app_mem ha'
    have h2 := S.norm.2.1.app_mem hb'
    have h3 := tg_mem ha
    have h4 := tg_mem hb
    rw [IxLt, ixP, ixP, opair_mem_lexR, opair_mem_memR, opair_mem_memR, (S.isOrd_δ.mem h1).subset_iff (S.isOrd_δ.mem h2)]
    tauto
  · exact iff_of_false (fun h => by rcases h with h | h; exacts [ha' h.1, ha' h.1.1]) fun h => ha' h.1

theorem ixLe_iff (ha : a ∈ Rl V) (hb : b ∈ Rl V) (hb' : odd b ∈ S.X) :
    S.IxLe a b ↔ odd a ∈ S.X ∧ (S.ixP a = S.ixP b ∨ opair (S.ixP a) (S.ixP b) ∈ lexR (memR S.δ) S.δ (memR omega) omega) := by
  by_cases ha' : odd a ∈ S.X
  · have h1 := S.norm.2.1.app_mem ha'
    have h2 := S.norm.2.1.app_mem hb'
    have h3 := tg_mem ha
    have h4 := tg_mem hb
    rw [IxLe, ixP, ixP, opair_mem_lexR, opair_mem_memR, opair_mem_memR, (S.isOrd_δ.mem h1).subset_iff (S.isOrd_δ.mem h2), (isOrd_of_mem_omega h3).subset_iff (isOrd_of_mem_omega h4), opair_inj]
    tauto
  · exact iff_of_false (fun h => by rcases h with h | h; exacts [ha' h.1, ha' h.1.1]) fun h => ha' h.1

theorem ixLe_of_notMem (ha : odd a ∈ S.X) (hb : odd b ∉ S.X) : S.IxLe a b := .inl ⟨ha, .inl hb⟩

theorem ixV_iff {e x z : V} (ha : a ∈ Rl V) : S.IxV R a e x z ↔ odd a ∈ S.X ∧ app (vF (seT R S.δ e) S.δ x) (S.ixP a) = z :=
  and_congr_right fun h => by rw [ixP, app_vF (S.norm.2.1.app_mem h) (tg_mem ha), eq_comm]

end Indices

/-! ### The members of the list -/

section List

/-- The real `r` lists codes of indices and the real `q` lists values that describe the member `z` of the list for the section of `R` at `e` and the real `x`, at the ordinal with the code `u`. -/
structure IsLsCode (R e x u z r q : V) : Prop where
  val : ∀ j, j ∈ (omega : V) → S.IxV R (row j r) e x (row j q)
  ord : ∀ i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → (app u (pr i j) = ∅ ∧ S.IxLe (row i r) (row j r)) ∨
    (app u (pr i j) ≠ ∅ ∧ S.IxLt (row j r) (row i r) ∧ ∃ k, k ∈ (omega : V) ∧ app (row i q) k ≠ app (row j q) k)
  first : ∀ j, j ∈ (omega : V) → ∀ p, p ∈ Rl V → S.IxLe (row j r) p ∨ ∃ i, i ∈ (omega : V) ∧ app u (pr j i) ≠ ∅ ∧ S.IxV R p e x (row i q)
  last : ∃ j, j ∈ (omega : V) ∧ (∀ i, i ∈ (omega : V) → app u (pr i j) = ∅) ∧ z = row j q

/-- **The members of the list of the traces of types**, described by reals. -/
theorem trL_iff (hc : CCRl V) {e x u z : V} : (∃ β, β ∈ dom (trL (seT R S.δ e) S.δ x) ∧ OrdCode u β ∧ z = app (trL (seT R S.δ e) S.δ x) β) ↔
    ∃ r, r ∈ Rl V ∧ ∃ q, q ∈ Rl V ∧ S.IsLsCode R e x u z r q := by
  rw [trL, faL_iff (isWellOn_idx S.isOrd_δ) isFn_vF]
  constructor
  · rintro ⟨c, d, h⟩
    obtain ⟨f, hf, h1⟩ := hc.exists_seq (P := fun j a => odd a ∈ S.X ∧ S.ixP a = app c j) fun j hj => S.exists_ixP (h.val j hj).1
    obtain ⟨r, hr, h2⟩ := exists_row hf
    have h3 : ∀ j, j ∈ (omega : V) → app d j ∈ Rl V := fun j hj => by
      obtain ⟨h4, h5⟩ := h.val j hj
      obtain ⟨ξ, k, hξ, hk, h6⟩ := mem_prod.1 h4
      rw [← h5, h6, app_vF hξ hk]; exact vT_mem
    obtain ⟨q, hq, h4⟩ := exists_row (f := lam omega fun j => app d j) ((isFn_lam _).isFunc fun j hj => by rw [app_lam hj]; exact h3 j hj)
    have h5 : ∀ j, j ∈ (omega : V) → row j q = app d j := fun j hj => by rw [h4 j hj, app_lam hj]
    have h6 : ∀ j, j ∈ (omega : V) → odd (row j r) ∈ S.X ∧ S.ixP (row j r) = app c j := fun j hj => by rw [h2 j hj]; exact h1 j hj
    have h7 : ∀ j, j ∈ (omega : V) → row j r ∈ Rl V := fun j hj => row_mem hr hj
    refine ⟨r, hr, q, hq, fun j hj => ?_, fun i hi j hj => ?_, fun j hj p hp => ?_, ?_⟩
    · rw [S.ixV_iff (h7 j hj), (h6 j hj).2, h5 j hj]; exact ⟨(h6 j hj).1, (h.val j hj).2⟩
    · rcases h.ord i j hi hj with ⟨h8, h9⟩ | ⟨h8, h9, h10⟩
      · exact .inl ⟨h8, (S.ixLe_iff (h7 i hi) (h7 j hj) (h6 j hj).1).2 ⟨(h6 i hi).1, by rwa [(h6 i hi).2, (h6 j hj).2]⟩⟩
      · refine .inr ⟨h8, (S.ixLt_iff (h7 j hj) (h7 i hi) (h6 i hi).1).2 ⟨(h6 j hj).1, by rwa [(h6 i hi).2, (h6 j hj).2]⟩, ?_⟩
        by_contra h11
        push Not at h11
        refine h10 ?_
        rw [← h5 i hi, ← h5 j hj]
        exact (mem_Rl.1 (row_mem hq hi)).ext (mem_Rl.1 (row_mem hq hj)) h11
    · by_cases hp' : odd p ∈ S.X
      · rcases h.first j _ hj (S.ixP_mem hp' hp) with h8 | ⟨i, hi, h8, h9⟩
        · exact .inl ((S.ixLe_iff (h7 j hj) hp hp').2 ⟨(h6 j hj).1, by rwa [(h6 j hj).2]⟩)
        · exact .inr ⟨i, hi, h8, (S.ixV_iff hp).2 ⟨hp', by rw [h9, h5 i hi]⟩⟩
      · exact .inl (S.ixLe_of_notMem (h6 j hj).1 hp')
    · obtain ⟨j, hj, h8, h9⟩ := h.last
      exact ⟨j, hj, h8, by rw [h9, h5 j hj]⟩
  · rintro ⟨r, hr, q, hq, h⟩
    have h7 : ∀ j, j ∈ (omega : V) → row j r ∈ Rl V := fun j hj => row_mem hr hj
    have h1 : ∀ j, j ∈ (omega : V) → app (lam omega fun j => S.ixP (row j r)) j = S.ixP (row j r) := fun j hj => app_lam hj
    have h2 : ∀ j, j ∈ (omega : V) → app (lam omega fun j => row j q) j = row j q := fun j hj => app_lam hj
    have h3 := fun j hj => (S.ixV_iff (h7 j hj)).1 (h.val j hj)
    refine ⟨lam omega fun j => S.ixP (row j r), lam omega fun j => row j q, fun j hj => ?_, fun i j hi hj => ?_, fun j i hj hi => ?_, ?_⟩
    · rw [h1 j hj, h2 j hj]; exact ⟨S.ixP_mem (h3 j hj).1 (h7 j hj), (h3 j hj).2⟩
    · rw [h1 j hj, h2 j hj, h1 i hi, h2 i hi]
      rcases h.ord i hi j hj with ⟨h8, h9⟩ | ⟨h8, h9, k, -, h10⟩
      · exact .inl ⟨h8, ((S.ixLe_iff (h7 i hi) (h7 j hj) (h3 j hj).1).1 h9).2⟩
      · exact .inr ⟨h8, ((S.ixLt_iff (h7 j hj) (h7 i hi) (h3 i hi).1).1 h9).2, fun h11 => h10 (by rw [h11])⟩
    · obtain ⟨p, hp, hp', rfl⟩ := S.exists_ixP hi
      rw [h1 j hj]
      rcases h.first j hj p hp with h8 | ⟨i, hi, h8, h9⟩
      · exact .inl ((S.ixLe_iff (h7 j hj) hp hp').1 h8).2
      · exact .inr ⟨i, hi, h8, by rw [h2 i hi]; exact ((S.ixV_iff hp).1 h9).2⟩
    · obtain ⟨j, hj, h8, h9⟩ := h.last
      exact ⟨j, hj, h8, by rw [h9, h2 j hj]⟩

/-- **The relations on the list of the traces of types are Suslin**: the relation "`z` is the member of the list `trL (seT R δ e) δ x` at the ordinal with the code `u`", for reals `e`, `x`, `u`,
`z`. -/
theorem inP_trL (hc : CCRl V) {R : V} (hR : IsTreeOn R S.δ) :
    InP (susC V) fun w => ∃ β, β ∈ dom (trL (seT R S.δ (evn w)) S.δ (evn (odd w))) ∧ OrdCode (evn (odd (odd w))) β ∧
      odd (odd (odd w)) = app (trL (seT R S.δ (evn w)) S.δ (evn (odd w))) β := by
  have hΓ := S.ptCl
  have ha : ∀ A, A ∈ susC V → sep (Rl V) (fun x => ∀ y, y ∈ Rl V → jn x y ∈ A) ∈ susC V := fun A hA => mem_susC.2 (S.all A (mem_susC.1 hA))
  have h1 : ∀ {p q : V → V}, InR (susC V) p → InR (susC V) q → InP (susC V) fun v => S.IxLe (p v) (q v) := fun hp hq => S.inP_ixLe hp hq
  have h2 : ∀ {p q : V → V}, InR (susC V) p → InR (susC V) q → InP (susC V) fun v => S.IxLt (p v) (q v) := fun hp hq => S.inP_ixLt hp hq
  have h3 : ∀ {p e x z : V → V}, InR (susC V) p → InR (susC V) e → InR (susC V) x → InR (susC V) z → InP (susC V) fun v => S.IxV R (p v) (e v) (x v) (z v) :=
    fun hp he hx hz => S.inP_ixV hR hp he hx hz
  have h4 : InP (susC V) fun w => ∃ r, r ∈ Rl V ∧ ∃ q, q ∈ Rl V ∧
      (∀ j, j ∈ (omega : V) → S.IxV R (row j r) (evn w) (evn (odd w)) (row j q)) ∧
      (∀ i, i ∈ (omega : V) → ∀ j, j ∈ (omega : V) → (app (evn (odd (odd w))) (pr i j) = ∅ ∧ S.IxLe (row i r) (row j r)) ∨
        (app (evn (odd (odd w))) (pr i j) ≠ ∅ ∧ S.IxLt (row j r) (row i r) ∧ ∃ k, k ∈ (omega : V) ∧ app (row i q) k ≠ app (row j q) k)) ∧
      (∀ j, j ∈ (omega : V) → ∀ p, p ∈ Rl V → S.IxLe (row j r) p ∨
        ∃ i, i ∈ (omega : V) ∧ app (evn (odd (odd w))) (pr j i) ≠ ∅ ∧ S.IxV R p (evn w) (evn (odd w)) (row i q)) ∧
      ∃ j, j ∈ (omega : V) ∧ (∀ i, i ∈ (omega : V) → app (evn (odd (odd w))) (pr i j) = ∅) ∧ odd (odd (odd w)) = row j q := by prove_inp
  refine h4.congr fun w _ => ?_
  rw [S.trL_iff hc]
  exact exists_congr fun r => and_congr_right fun _ => exists_congr fun q => and_congr_right fun _ =>
    ⟨fun h => ⟨h.val, h.ord, h.first, h.last⟩, fun ⟨h5, h6, h7, h8⟩ => ⟨h5, h6, h7, h8⟩⟩

end List

end SuslinTop

end SetModel
