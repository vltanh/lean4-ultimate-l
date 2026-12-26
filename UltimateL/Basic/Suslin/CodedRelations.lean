module

public import UltimateL.Basic.Determinacy.CodingComplexity
public import UltimateL.Basic.SetTheory.FinSeqOrder
public import UltimateL.Basic.Suslin.TreeTypes

/-!
# Relations between elements and subsets of well-ordered sets in a pointclass

Let AD hold, let `Γ` be a pointclass that is closed under complements, and let `g` be a norm of the reals onto an infinite ordinal `l` whose prewellorder is in `Γ` (`IsCdn Γ g l`). By the coding
lemma every relation between elements of `l` is in `Γ` (`IsCdn.fixed₂`, `IsCdn.rel`), in terms of the codes `b` of the ordinals `app g b`.

* `InW Γ g x`: the objects `x v`, for reals `v`, are in a set that is the image of `l` under some map, and the relation between `v` and the codes of `x v` is in `Γ`. All definable properties of such
  terms are in `Γ`, and definable functions of them are again such terms: `IsCdn.pred`, `IsCdn.rel₂`, `IsCdn.rel₃`, `IsCdn.map`, `IsCdn.map₂`, `IsCdn.map₃`, `IsCdn.pair`. Constants, terms with
  values in `ω`, and initial parts of reals are examples (`IsCdn.const`, `IsCdn.ofN`, `IsCdn.rstR`). `IsCdn.ofGraph` gives such a term from its graph.
* Quantifiers over a set `D ≼ᶜ l`, over its subsets, and over the sequences of length `ω` of its elements: `IsCdn.exW`, `IsCdn.exZ`, `IsCdn.exF`, `IsCdn.allW`, `IsCdn.allZ`, `IsCdn.allF`. The
  quantified variables have the forms `app k (app g (r v))`, `sbW g l k (r v)` and `sqW g k (r v)`, where the real `r v` is the code. `IsCdn.memZ`, `IsCdn.appF` and `IsCdn.rstF` are the rules for
  membership in a quantified subset and for the values and initial parts of a quantified sequence.
* The tactic `prove_inp` has rules for all of this. It proves that a relation is in `Γ` if the relation is written with these quantifiers, with quantifiers over reals and numbers, and with terms that
  are built by the operations for which there are rules.
* For a tree `T` on `ω × κ`, `κ ≼ᶜ l`: the projection (`IsCdn.mem_proj`), the comparison of the norms of its semiscale (`IsCdn.tsc_subset`) and the uniformizing set (`IsCdn.mem_unfT`) are in `Γ`.
  `AD.tree_mem` states this for sets.
* `SimT T κ z r x t`: the tree over `z` above `r` is simulated in the tree over `x` above `t`. This is the comparison of ranks for reals outside the projection (`simT_iff`), and it is in `Γ`
  (`IsCdn.simT`). So the comparison of ranks (`IsCdn.trk_subset`) and membership in the type of a finite sequence (`IsCdn.mem_typ`) are in `Γ`.

## References

* Y. N. Moschovakis, *Descriptive set theory*, 7D.
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Section 3.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Relations between values of a norm -/

/-- The setting: AD holds, the pointclass `Γ` is closed under complements, and `g` is a norm of the reals onto the infinite ordinal `l` whose prewellorder is in `Γ`. A real `b` is a code of the
ordinal `app g b`. -/
structure IsCdn (Γ g l : V) : Prop where
  ad : AD V
  sd : IsSdPtCl Γ
  nm : IsNm (Rl V) g l
  le : nmR g ∈ Γ
  inf : omega ⊆ l

section Fixed

variable {Γ g l G μ : V}

/-- **Every set of values of a norm in the pointclass is in the pointclass.** -/
theorem AD.fixed (h : AD V) (hΓ : IsSdPtCl Γ) (hG : IsNm (Rl V) G μ) (h1 : nmR G ∈ Γ) (S : V) : InP Γ fun v => app G v ∈ S := by
  obtain ⟨e, he, h2⟩ := h.exists_cds (S := sep μ fun β => β ∈ S) (Subset.refl _) hG.1 hG.2.1 hG.2.2 fun β hβ => ((mem_sep).1 hβ).1
  refine ((hΓ.isNmIn hG h1).mem_cds hΓ.toIsPtCl (p := fun v => v) (e := fun _ => e) (by prove_inp) (by prove_inp)).congr fun v hv => ?_
  rw [h2, mem_sep, and_iff_right hv, and_iff_right (hG.2.1.app_mem hv)]

namespace IsCdn

variable (h : IsCdn Γ g l)
include h

theorem isPtCl : IsPtCl Γ := h.sd.toIsPtCl

theorem app_mem {b : V} (hb : b ∈ Rl V) : app g b ∈ l := h.nm.2.1.app_mem hb

theorem subset {x y : V → V} (hx : InR Γ x) (hy : InR Γ y) : InP Γ fun v => app g (x v) ⊆ app g (y v) :=
  (h.isPtCl.mem h.le (h.isPtCl.inR_jn hx hy)).congr fun _ hv => (jn_mem_nmR (hx.mem hv) (hy.mem hv)).symm

theorem mem {x y : V → V} (hx : InR Γ x) (hy : InR Γ y) : InP Γ fun v => app g (x v) ∈ app g (y v) :=
  (h.sd.not (h.subset hy hx)).congr fun _ hv => h.nm.mem_iff (hx.mem hv) (hy.mem hv)

theorem eq {x y : V → V} (hx : InR Γ x) (hy : InR Γ y) : InP Γ fun v => app g (x v) = app g (y v) :=
  (h.isPtCl.and (h.subset hx hy) (h.subset hy hx)).congr fun _ _ => ⟨fun h => ⟨h ▸ Subset.refl _, h ▸ Subset.refl _⟩, fun ⟨h1, h2⟩ => Subset.antisymm h1 h2⟩

/-- **Every relation between elements of `l` is in the pointclass.** The proof applies the coding lemma to the lexicographic order of `l × l`. -/
theorem fixed₂ (S : V) : InP Γ fun w => opair (app g (evn w)) (app g (odd w)) ∈ S := by
  let R : V := lexR (memR l) l (memR l) l
  have hw : IsWellOn R (prod l l) := isWellOn_lexR (isWellOn_memR h.nm.1) (isWellOn_memR h.nm.1)
  have hp : ∀ {w}, w ∈ Rl V → opair (app g (evn w)) (app g (odd w)) ∈ prod l l := fun hw => opair_mem_prod.2 ⟨h.app_mem (evn_mem hw), h.app_mem (odd_mem hw)⟩
  let G : V := lam (Rl V) fun w => app (wrk R (prod l l)) (opair (app g (evn w)) (app g (odd w)))
  have hGa : ∀ {w}, w ∈ Rl V → app G w = app (wrk R (prod l l)) (opair (app g (evn w)) (app g (odd w))) := fun hw => app_lam hw
  have hG : IsNm (Rl V) G (ran (wrk R (prod l l))) := by
    refine ⟨hw.isOrd_ran_wrk, (isFn_lam _).isFunc fun w hv => by rw [hGa hv]; exact hw.isFunc_wrk.app_mem (hp hv), fun β hβ => ?_⟩
    obtain ⟨p, hp, rfl⟩ := hw.mem_ran_wrk.1 hβ
    obtain ⟨α, γ, hα, hγ, rfl⟩ := mem_prod.1 hp
    obtain ⟨a, ha, rfl⟩ := h.nm.2.2 α hα
    obtain ⟨b, hb, rfl⟩ := h.nm.2.2 γ hγ
    exact ⟨jn a b, jn_mem ha hb, by rw [hGa (jn_mem ha hb), evn_jn ha hb, odd_jn ha hb]⟩
  have hΓ := h.isPtCl
  have hE := h.eq (x := fun w => evn (odd w)) (y := fun w => evn (evn w)) (by prove_inp) (by prove_inp)
  have h1 : nmR G ∈ Γ := by
    refine InP.sep_mem hΓ (InP.congr (P := fun w => ¬ (app g (evn (odd w)) ∈ app g (evn (evn w)) ∨ (app g (evn (odd w)) = app g (evn (evn w)) ∧ app g (odd (odd w)) ∈ app g (odd (evn w))))) ?_ fun w hw' => ?_)
    · exact h.sd.not (hΓ.or (h.mem (by prove_inp) (by prove_inp)) (hΓ.and (h.eq (by prove_inp) (by prove_inp)) (h.mem (by prove_inp) (by prove_inp))))
    · have he := evn_mem hw'
      have ho := odd_mem hw'
      rw [← not_iff_not, not_not, ← hG.mem_iff ho he, hGa ho, hGa he, hw.wrk_mem_iff (hp ho) (hp he), opair_mem_lexR, and_iff_right ⟨opair_mem_prod.1 (hp ho), opair_mem_prod.1 (hp he)⟩,
        opair_mem_memR, opair_mem_memR, and_iff_right (h.app_mem (evn_mem ho)), and_iff_right (h.app_mem (evn_mem he)), and_iff_right (h.app_mem (odd_mem ho)), and_iff_right (h.app_mem (odd_mem he))]
  refine (h.ad.fixed h.sd hG h1 (sep (ran (wrk R (prod l l))) fun β => ∃ p, p ∈ prod l l ∧ p ∈ S ∧ app (wrk R (prod l l)) p = β)).congr fun w hw' => ?_
  rw [mem_sep, and_iff_right (hG.2.1.app_mem hw'), hGa hw']
  exact ⟨fun h1 => ⟨_, hp hw', h1, rfl⟩, fun ⟨p, h1, h2, h3⟩ => hw.wrk_inj h1 (hp hw') h3 ▸ h2⟩

/-- **Every definable relation between elements of `l` is in the pointclass**, with parameters. -/
theorem rel {R : V → V → Prop} {x y : V → V} (hx : InR Γ x) (hy : InR Γ y) (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) : InP Γ fun v => R (app g (x v)) (app g (y v)) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) := fun hf hg => DP.comp₂ hR hf hg
  refine h.isPtCl.rel₂ (R := fun a b => R (app g a) (app g b)) (c₁ := fun b => b) (c₂ := fun b => b)
    ((h.fixed₂ (sep (prod l l) fun p => R (pfst p) (psnd p))).congr fun w hw => ?_) hx hy
  rw [mem_sep, opair_mem_prod, and_iff_right ⟨h.app_mem (evn_mem hw), h.app_mem (odd_mem hw)⟩, pfst_opair, psnd_opair]

end IsCdn

end Fixed

/-! ### Terms with values in well-ordered sets -/

/-- The object `x v` is in a set of the form `{k(β) : β < l}` for each real `v`, and the relation between `v` and the codes of `x v` is in `Γ`. A real `b` is a code of `k(β)` for `β = app g b`. -/
def InW (Γ g : V) (x : V → V) : Prop := ∃ k, InT Γ (fun b => app k (app g b)) x

section Terms

variable {Γ g l : V} {x y z r : V → V} (h : IsCdn Γ g l)

theorem InW.congr (hx : InW Γ g x) (h1 : ∀ v, v ∈ Rl V → y v = x v) : InW Γ g y := let ⟨k, hk⟩ := hx; ⟨k, InT.congr hk h1⟩

namespace IsCdn

include h

/-- Substitution of a real term. -/
theorem compW (hx : InW Γ g x) (hr : InR Γ r) : InW Γ g fun v => x (r v) := let ⟨k, hk⟩ := hx; ⟨k, h.isPtCl.inT_comp hk hr⟩

/-- **Every definable property of terms with values in well-ordered sets is in the pointclass.** -/
theorem pred {P : V → Prop} (hx : InW Γ g x) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : InP Γ fun v => P (x v) := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  obtain ⟨k, hk⟩ := hx
  exact h.isPtCl.inst (P := fun _ y => P y) hk (h.isPtCl.comp_ct (P := fun b => P (app k (app g b))) (InP.congr (h.ad.fixed h.sd h.nm h.le (sep l fun β => P (app k β))) fun v hv => by
    rw [mem_sep, and_iff_right (h.app_mem hv)]) (.odd .id))

/-- **Definable functions of terms with values in well-ordered sets.** -/
theorem map {F : V → V} (hx : InW Γ g x) (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : InW Γ g fun v => F (x v) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨k, hk⟩ := hx
  have h1 : ∀ {b}, b ∈ Rl V → app (lam l fun β => F (app k β)) (app g b) = F (app k (app g b)) := fun hb => app_lam (h.app_mem hb)
  refine ⟨lam l fun β => F (app k β), h.isPtCl.inT_map (F := F) ⟨fun b hb => ⟨b, hb, h1 hb⟩, ?_⟩ hk⟩
  exact (h.rel (R := fun β γ => app (lam l fun β => F (app k β)) β = F (app k γ)) (h.isPtCl.inR_ct (.odd .id)) (h.isPtCl.inR_ct (.evn .id))).congr fun _ _ => Iff.rfl

/-- The value of the norm at a real term. -/
theorem norm (hr : InR Γ r) : InW Γ g fun v => app g (r v) := by
  have h1 : ∀ {b}, b ∈ Rl V → app (lam l fun β => β) (app g b) = app g b := fun hb => app_lam (h.app_mem hb)
  exact ⟨lam l fun β => β, fun v hv => ⟨r v, hr.mem hv, h1 (hr.mem hv)⟩,
    h.rel (R := fun β γ => app (lam l fun β => β) β = γ) (h.isPtCl.inR_ct (.odd .id)) (h.isPtCl.inT_comp hr (h.isPtCl.inR_ct (.evn .id)))⟩

theorem const (a : V) : InW Γ g fun _ => a := by
  obtain ⟨b, hb, h1⟩ := h.nm.2.2 _ (h.inf _ empty_mem_omega)
  have h2 : ∀ {b}, b ∈ Rl V → app (lam l fun _ => a) (app g b) = a := fun hb => app_lam (F := fun _ => a) (h.app_mem hb)
  exact ⟨lam l fun _ => a, fun v _ => ⟨b, hb, h2 hb⟩, (h.isPtCl.const True).congr fun w hw => iff_of_true (h2 (odd_mem hw)) trivial⟩

/-- **Pairs of terms.** -/
theorem pair (hx : InW Γ g x) (hy : InW Γ g y) : InW Γ g fun v => opair (x v) (y v) := by
  have hΓ := h.isPtCl
  obtain ⟨k₁, h₁⟩ := hx
  obtain ⟨k₂, h₂⟩ := hy
  obtain ⟨j, hj, hji⟩ := square_leC_ord h.nm.1 h.inf
  -- the pair with the code `β`
  let q : V := lam l fun β => sUnion (sep (prod l l) fun p => app j p = β)
  have hq : ∀ {α β}, α ∈ l → β ∈ l → app q (app j (opair α β)) = opair α β := fun {α β} hα hβ => by
    have hp := opair_mem_prod.2 ⟨hα, hβ⟩
    have h1 : app q (app j (opair α β)) = sUnion (sep (prod l l) fun p => app j p = app j (opair α β)) := app_lam (hj.app_mem hp)
    rw [h1]
    exact SetModel.ext fun z => mem_sUnion.trans ⟨fun ⟨p, hp', hz⟩ => by
      obtain ⟨hp1, hp2⟩ := (mem_sep).1 hp'
      rwa [hji _ _ hp1 hp hp2] at hz, fun hz => ⟨_, (mem_sep).2 ⟨hp, rfl⟩, hz⟩⟩
  let k : V := lam l fun β => opair (app k₁ (pfst (app q β))) (app k₂ (psnd (app q β)))
  have hk : ∀ {b}, b ∈ Rl V → app k (app g b) = opair (app k₁ (pfst (app q (app g b)))) (app k₂ (psnd (app q (app g b)))) := fun hb => app_lam (h.app_mem hb)
  refine ⟨k, hΓ.inT_map₂ (F := opair) ⟨fun w hw => ?_, ?_⟩ h₁ h₂⟩
  · have ha := h.app_mem (evn_mem hw)
    have hb := h.app_mem (odd_mem hw)
    obtain ⟨b, hb', h1⟩ := h.nm.2.2 _ (hj.app_mem (opair_mem_prod.2 ⟨ha, hb⟩))
    exact ⟨b, hb', by beta_reduce; rw [hk hb', h1, hq ha hb, pfst_opair, psnd_opair]⟩
  · refine (hΓ.and (h.rel (R := fun β γ => app k₁ (pfst (app q β)) = app k₁ γ) (x := odd) (y := fun w => evn (evn w)) (by prove_inp) (by prove_inp))
      (h.rel (R := fun β γ => app k₂ (psnd (app q β)) = app k₂ γ) (x := odd) (y := fun w => odd (evn w)) (by prove_inp) (by prove_inp))).congr fun w hw => ?_
    beta_reduce
    rw [hk (odd_mem hw), opair_inj]

theorem rel₂ {R : V → V → Prop} (hx : InW Γ g x) (hy : InW Γ g y) (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) : InP Γ fun v => R (x v) (y v) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) := fun hf hg => DP.comp₂ hR hf hg
  exact (h.pred (P := fun p => R (pfst p) (psnd p)) (h.pair hx hy)).congr fun v _ => by rw [pfst_opair, psnd_opair]

theorem rel₃ {R : V → V → V → Prop} (hx : InW Γ g x) (hy : InW Γ g y) (hz : InW Γ g z) (hR : DP fun c : Fin 3 → V => R (c 0) (c 1) (c 2) := by prove_def) :
    InP Γ fun v => R (x v) (y v) (z v) := by
  have hR' : ∀ {n : ℕ} {f g k : (Fin n → V) → V}, DT f → DT g → DT k → DP fun c => R (f c) (g c) (k c) := fun hf hg hk =>
    hR.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption
  exact (h.rel₂ (R := fun p z => R (pfst p) (psnd p) z) (h.pair hx hy) hz).congr fun v _ => by rw [pfst_opair, psnd_opair]

theorem map₂ {F : V → V → V} (hx : InW Γ g x) (hy : InW Γ g y) (hF : DT fun c : Fin 2 → V => F (c 0) (c 1) := by prove_def) : InW Γ g fun v => F (x v) (y v) := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) := fun hf hg => hF.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  exact (h.map (F := fun p => F (pfst p) (psnd p)) (h.pair hx hy)).congr fun v _ => by rw [pfst_opair, psnd_opair]

theorem map₃ {F : V → V → V → V} (hx : InW Γ g x) (hy : InW Γ g y) (hz : InW Γ g z) (hF : DT fun c : Fin 3 → V => F (c 0) (c 1) (c 2) := by prove_def) :
    InW Γ g fun v => F (x v) (y v) (z v) := by
  have hF' : ∀ {n : ℕ} {f g k : (Fin n → V) → V}, DT f → DT g → DT k → DT fun c => F (f c) (g c) (k c) := fun hf hg hk =>
    hF.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption
  exact (h.map₂ (F := fun p z => F (pfst p) (psnd p) z) (h.pair hx hy) hz).congr fun v _ => by rw [pfst_opair, psnd_opair]

/-! ### Numbers and initial parts of reals -/

/-- Terms with values in `ω`. -/
theorem ofN (hx : InN Γ x) : InW Γ g x := by
  have hΓ := h.isPtCl
  have h1 : ∀ {β}, β ∈ l → app (lam l fun β => β) β = β := fun hβ => app_lam hβ
  have h2 : InP Γ fun w => app g (evn w) = tg (odd w) := hΓ.of_forall_num (P := fun v k => app g v = k) fun k hk =>
    h.pred (P := fun β => β = k) (h.norm hΓ.inR_id)
  refine ⟨lam l fun β => β, fun v hv => ?_, ?_⟩
  · obtain ⟨b, hb, h3⟩ := h.nm.2.2 _ (h.inf _ (hx.mem hv))
    exact ⟨b, hb, by beta_reduce; rw [h3, h1 (h.inf _ (hx.mem hv))]⟩
  · refine (hΓ.rel₂ (c₁ := fun b => b) (c₂ := tg) (R := fun b k => app g b = k) h2 (hΓ.inR_ct (.odd .id)) (hΓ.inT_comp hx (hΓ.inR_ct (.evn .id)))).congr fun w hw => ?_
    beta_reduce
    rw [h1 (h.app_mem (odd_mem hw))]

/-- A term whose values are numbers is a number term. -/
theorem toN (hx : InW Γ g x) (h1 : ∀ v, v ∈ Rl V → x v ∈ (omega : V)) : InN Γ x := by
  have hΓ := h.isPtCl
  exact ⟨fun v hv => (IsPtCl.mem_omega_iff_tg _).1 (h1 v hv), h.rel₂ (R := fun a b => a = b) (h.ofN (hΓ.inN_tg (hΓ.inR_ct (.odd .id)))) (h.compW hx (hΓ.inR_ct (.evn .id)))⟩

/-- The initial part of a real term. -/
theorem rstR (hx : InR Γ x) (hy : InN Γ y) : InW Γ g fun v => rst (x v) (y v) := by
  -- the sequence with the code `p`
  let F : V → V → V := fun p m => sUnion (sep (FinSeq omega) fun s => ∃ x, x ∈ Rl V ∧ encn x m = p ∧ rst x m = s)
  refine (h.map₂ (F := F) (h.ofN (h.isPtCl.inN_encn hx hy)) (h.ofN hy)).congr fun v hv => ?_
  have hx' := hx.mem hv
  have hy' := hy.mem hv
  refine SetModel.ext fun z => Iff.symm (mem_sUnion.trans ⟨fun ⟨s, hs, hz⟩ => ?_, fun hz => ⟨_, (mem_sep).2 ⟨mem_FinSeq.2 ⟨_, hy', (mem_Rl.1 hx').rst (mem_omega_subset hy')⟩, _, hx', rfl, rfl⟩, hz⟩⟩)
  obtain ⟨-, x', h1, h2, rfl⟩ := (mem_sep).1 hs
  rwa [(encn_inj h1 hx' hy' hy' h2).2] at hz

end IsCdn

end Terms

/-! ### Quantifiers over well-ordered sets, their subsets, and sequences of their elements -/

/-- The subset of the values of `k` with the code `e`. -/
noncomputable def sbW (g l k e : V) : V := repl (cds l g e) (app k)

@[defn] protected theorem DT.sbW {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => sbW (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.sbW; prove_def

/-- The sequence of length `ω` of values of `k` with the code `e`. -/
noncomputable def sqW (g k e : V) : V := lam omega fun n => app k (app g (row n e))

@[defn] protected theorem DT.sqW {f₁ f₂ f₃ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) :
    DT fun c => sqW (f₁ c) (f₂ c) (f₃ c) := by unfold SetModel.sqW; prove_def

/-- `k` maps `l` onto `D`. -/
def MapsOnto (k l D : V) : Prop := (∀ β, β ∈ l → app k β ∈ D) ∧ ∀ d, d ∈ D → ∃ β, β ∈ l ∧ app k β = d

section Quantifiers

variable {Γ g l k D : V} {x y r : V → V}

theorem exists_mapsOnto (hD : D ≼ᶜ l) (h0 : ∃ d, d ∈ D) : ∃ k, MapsOnto k l D := by
  classical
  obtain ⟨f, hf, hfi⟩ := hD
  obtain ⟨d₀, h0⟩ := h0
  have h1 : ∀ β, ∃ d, d ∈ D ∧ ((∃ d', d' ∈ D ∧ app f d' = β) → app f d = β) := fun β => by
    by_cases h : ∃ d', d' ∈ D ∧ app f d' = β
    · obtain ⟨d, hd, h1⟩ := h; exact ⟨d, hd, fun _ => h1⟩
    · exact ⟨d₀, h0, fun h' => (h h').elim⟩
  let F : V → V := fun β => if (∃ d', d' ∈ D ∧ app f d' = β) then sUnion (sep D fun d => app f d = β) else d₀
  have hFd : DT fun c : Fin 1 → V => F (c 0) := .ite (by prove_def) (by prove_def) (by prove_def)
  have hF : ∀ {d}, d ∈ D → F (app f d) = d := fun {d} hd => by
    have h2 : (∃ d', d' ∈ D ∧ app f d' = app f d) := ⟨d, hd, rfl⟩
    simp only [F, ite_eq_left h2]
    refine SetModel.ext fun z => mem_sUnion.trans ⟨fun ⟨p, hp, hz⟩ => ?_, fun hz => ⟨d, (mem_sep).2 ⟨hd, rfl⟩, hz⟩⟩
    obtain ⟨hp1, hp2⟩ := (mem_sep).1 hp
    rwa [hfi _ _ hp1 hd hp2] at hz
  refine ⟨lam l F, fun β hβ => ?_, fun d hd => ⟨app f d, hf.app_mem hd, by rw [app_lam (hf.app_mem hd) hFd, hF hd]⟩⟩
  rw [app_lam hβ hFd]
  by_cases h2 : ∃ d', d' ∈ D ∧ app f d' = β
  · obtain ⟨d, hd, rfl⟩ := h2; rwa [hF hd]
  · simp only [F, ite_eq_right h2]; exact h0

variable (h : IsCdn Γ g l)

namespace IsCdn

include h

/-- **Quantifiers over a well-ordered set.** The variable has the form `app k (app g (odd w))`, for a map `k` of `l` onto `D`. -/
theorem exW (hD : D ≼ᶜ l) {P : V → V → Prop} (H : ∀ k, MapsOnto k l D → InP Γ fun w => P (evn w) (app k (app g (odd w)))) : InP Γ fun v => ∃ d, d ∈ D ∧ P v d := by
  by_cases h0 : ∃ d, d ∈ D
  · obtain ⟨k, hk⟩ := exists_mapsOnto hD h0
    refine h.isPtCl.exT (c := fun b => app k (app g b)) (fun s => ⟨fun hs => ?_, ?_⟩) (H k hk)
    · obtain ⟨β, hβ, rfl⟩ := hk.2 s hs
      obtain ⟨b, hb, rfl⟩ := h.nm.2.2 β hβ
      exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩; exact hk.1 _ (h.app_mem hb)
  · exact (h.isPtCl.const False).congr fun v _ => iff_of_false (fun ⟨d, hd, _⟩ => h0 ⟨d, hd⟩) id

theorem allW (hD : D ≼ᶜ l) {P : V → V → Prop} (H : ∀ k, MapsOnto k l D → InP Γ fun w => P (evn w) (app k (app g (odd w)))) : InP Γ fun v => ∀ d, d ∈ D → P v d :=
  (h.sd.not (h.exW hD (P := fun v d => ¬ P v d) fun k hk => h.sd.not (H k hk))).congr fun _ _ => by simp

theorem mem_sbW {e d : V} : d ∈ sbW g l k e ↔ ∃ b, b ∈ Rl V ∧ app g b ∈ cds l g e ∧ app k (app g b) = d := by
  rw [sbW, mem_repl]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    obtain ⟨b, hb, rfl⟩ := h.nm.2.2 β (cds_subset _ _ _ _ hβ)
    exact ⟨b, hb, hβ, rfl⟩
  · rintro ⟨b, -, hb, rfl⟩; exact ⟨_, hb, rfl⟩

/-- **Membership in a coded subset.** -/
theorem memZ (hx : InW Γ g x) (hr : InR Γ r) : InP Γ fun v => x v ∈ sbW g l k (r v) := by
  have hΓ := h.isPtCl
  have h1 := ((h.sd.isNmIn h.nm h.le).mem_cds hΓ (p := odd) (e := fun w => r (evn w)) (by prove_inp) (hΓ.inT_comp hr (by prove_inp))).congr
    (Q := fun w => app g (odd w) ∈ cds l g (r (evn w))) fun w hw => (and_iff_right (odd_mem hw)).symm
  have h2 : InP Γ fun w => app k (app g (odd w)) = x (evn w) := h.rel₂ (R := fun a b => app k a = b) (h.norm (hΓ.inR_ct (.odd .id))) (h.compW hx (hΓ.inR_ct (.evn .id)))
  exact (hΓ.ex' (P := fun v b => app g b ∈ cds l g (r v) ∧ app k (app g b) = x v) (hΓ.and h1 h2)).congr fun v _ => h.mem_sbW

theorem sbW_subset (hk : MapsOnto k l D) (e : V) : sbW g l k e ⊆ D := fun d hd => by
  obtain ⟨b, hb, -, rfl⟩ := h.mem_sbW.1 hd; exact hk.1 _ (h.app_mem hb)

theorem exists_sbW (hk : MapsOnto k l D) {Z : V} (hZ : Z ⊆ D) : ∃ e, e ∈ Rl V ∧ sbW g l k e = Z := by
  obtain ⟨e, he, h1⟩ := h.ad.exists_cds (S := sep l fun β => app k β ∈ Z) (Subset.refl _) h.nm.1 h.nm.2.1 h.nm.2.2 fun β hβ => ((mem_sep).1 hβ).1
  refine ⟨e, he, SetModel.ext fun d => h.mem_sbW.trans ?_⟩
  rw [h1]
  constructor
  · rintro ⟨b, hb, h2, rfl⟩; exact ((mem_sep).1 h2).2
  · intro hd
    obtain ⟨β, hβ, rfl⟩ := hk.2 d (hZ d hd)
    obtain ⟨b, hb, rfl⟩ := h.nm.2.2 β hβ
    exact ⟨b, hb, (mem_sep).2 ⟨hβ, hd⟩, rfl⟩

/-- **Quantifiers over the subsets of a well-ordered set.** The variable has the form `sbW g l k (odd w)`. -/
theorem exZ (hD : D ≼ᶜ l) {P : V → V → Prop} (H : ∀ k, InP Γ fun w => P (evn w) (sbW g l k (odd w))) : InP Γ fun v => ∃ Z, Z ⊆ D ∧ P v Z := by
  by_cases h0 : ∃ d, d ∈ D
  · obtain ⟨k, hk⟩ := exists_mapsOnto hD h0
    refine (h.isPtCl.ex' (P := fun v e => P v (sbW g l k e)) (H k)).congr fun v _ => ⟨?_, ?_⟩
    · rintro ⟨Z, hZ, h1⟩
      obtain ⟨e, he, rfl⟩ := h.exists_sbW hk hZ
      exact ⟨e, he, h1⟩
    · rintro ⟨e, -, h1⟩; exact ⟨_, h.sbW_subset hk e, h1⟩
  · obtain ⟨k, hk⟩ := exists_mapsOnto (.refl l) ⟨_, h.inf _ empty_mem_omega⟩
    obtain ⟨e, he, h1⟩ := h.exists_sbW hk (Z := ∅) fun z hz => (notMem_empty z hz).elim
    have hΓ := h.isPtCl
    refine (hΓ.comp (P := fun w => P (evn w) (sbW g l k (odd w))) (x := fun v => jn v e) (H k) (by prove_inp)).congr fun v hv => ?_
    rw [evn_jn hv he, odd_jn hv he, h1]
    exact ⟨fun ⟨Z, hZ, h2⟩ => by rwa [show Z = ∅ from SetModel.ext fun z => iff_of_false (fun hz => h0 ⟨z, hZ z hz⟩) (notMem_empty z)] at h2, fun h2 => ⟨∅, fun z hz => (notMem_empty z hz).elim, h2⟩⟩

theorem allZ (hD : D ≼ᶜ l) {P : V → V → Prop} (H : ∀ k, InP Γ fun w => P (evn w) (sbW g l k (odd w))) : InP Γ fun v => ∀ Z, Z ⊆ D → P v Z :=
  (h.sd.not (h.exZ hD (P := fun v d => ¬ P v d) fun k => h.sd.not (H k))).congr fun _ _ => by simp

end IsCdn

end Quantifiers

section Sequences

variable {Γ g l k D : V} {x y r : V → V} (h : IsCdn Γ g l)

namespace IsCdn

include h

theorem app_sqW {e m : V} (hm : m ∈ (omega : V)) : app (sqW g k e) m = app k (app g (row m e)) := by
  have := h.inf
  exact app_lam hm

theorem isFunc_sqW (hk : MapsOnto k l D) {e : V} (he : e ∈ Rl V) : IsFunc (sqW g k e) omega D :=
  (isFn_lam _).isFunc fun m hm => by change app (sqW g k e) m ∈ D; rw [h.app_sqW hm]; exact hk.1 _ (h.app_mem (row_mem he hm))

theorem exists_sqW (hk : MapsOnto k l D) {f : V} (hf : IsFunc f omega D) : ∃ e, e ∈ Rl V ∧ sqW g k e = f := by
  obtain ⟨s, hs, h1⟩ := h.ad.exists_seq (P := fun m b => app k (app g b) = app f m) fun m hm => by
    obtain ⟨β, hβ, h1⟩ := hk.2 _ (hf.app_mem hm)
    obtain ⟨b, hb, rfl⟩ := h.nm.2.2 β hβ
    exact ⟨b, hb, h1⟩
  obtain ⟨e, he, h2⟩ := exists_row hs
  exact ⟨e, he, (h.isFunc_sqW hk he).ext hf fun m hm => by rw [h.app_sqW hm, h2 m hm, h1 m hm]⟩

/-- **Quantifiers over the sequences of length `ω` of elements of a well-ordered set.** The variable has the form `sqW g k (odd w)`. -/
theorem exF (hD : D ≼ᶜ l) {P : V → V → Prop} (H : ∀ k, MapsOnto k l D → InP Γ fun w => P (evn w) (sqW g k (odd w))) : InP Γ fun v => ∃ f, IsFunc f omega D ∧ P v f := by
  by_cases h0 : ∃ d, d ∈ D
  · obtain ⟨k, hk⟩ := exists_mapsOnto hD h0
    refine (h.isPtCl.ex' (P := fun v e => P v (sqW g k e)) (H k hk)).congr fun v _ => ⟨?_, ?_⟩
    · rintro ⟨f, hf, h1⟩
      obtain ⟨e, he, rfl⟩ := h.exists_sqW hk hf
      exact ⟨e, he, h1⟩
    · rintro ⟨e, he, h1⟩; exact ⟨_, h.isFunc_sqW hk he, h1⟩
  · exact (h.isPtCl.const False).congr fun v _ => iff_of_false (fun ⟨f, hf, _⟩ => h0 ⟨_, hf.app_mem empty_mem_omega⟩) id

theorem allF (hD : D ≼ᶜ l) {P : V → V → Prop} (H : ∀ k, MapsOnto k l D → InP Γ fun w => P (evn w) (sqW g k (odd w))) : InP Γ fun v => ∀ f, IsFunc f omega D → P v f :=
  (h.sd.not (h.exF hD (P := fun v d => ¬ P v d) fun k hk => h.sd.not (H k hk))).congr fun _ _ => by simp

/-- The values of a coded sequence. -/
theorem appF (hr : InR Γ r) (hy : InN Γ y) : InW Γ g fun v => app (sqW g k (r v)) (y v) :=
  (h.map₂ (F := app) (h.const k) (h.norm (h.isPtCl.inR_row hy hr))).congr fun _ hv => h.app_sqW (hy.mem hv)

theorem leC_finSeq (hD : D ≼ᶜ l) : FinSeq D ≼ᶜ l := by
  refine LeC.trans ?_ (FinSeq_leC_ord h.nm.1 h.inf)
  obtain ⟨f, hf, hfi⟩ := hD
  have hs : ∀ {s}, s ∈ FinSeq D → IsFunc (lam (dom s) fun i => app f (app s i)) (dom s) l := fun {s} hs =>
    (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hf.app_mem ((mem_FinSeq_dom hs).2.app_mem hi)
  refine leC_of (F := fun s => lam (dom s) fun i => app f (app s i)) (fun s h1 => mem_FinSeq.2 ⟨_, (mem_FinSeq_dom h1).1, hs h1⟩) fun s t h1 h2 h3 => ?_
  have h4 : dom s = dom t := by rw [← (hs h1).dom_eq, ← (hs h2).dom_eq, h3]
  refine (mem_FinSeq_dom h1).2.ext (h4 ▸ (mem_FinSeq_dom h2).2) fun i hi => ?_
  refine hfi _ _ ((mem_FinSeq_dom h1).2.app_mem hi) ((mem_FinSeq_dom h2).2.app_mem (h4 ▸ hi)) ?_
  have h5 := congrArg (fun z => app z i) h3
  beta_reduce at h5
  rwa [app_lam hi, app_lam (h4 ▸ hi)] at h5

theorem leC_prod (hD : D ≼ᶜ l) {E : V} (hE : E ≼ᶜ l) : prod D E ≼ᶜ l := (prod_leC hD hE).trans (square_leC_ord h.nm.1 h.inf)

theorem leC_omega : (omega : V) ≼ᶜ l := leC_of_subset h.inf

end IsCdn

end Sequences

section Graphs

variable {Γ g l k D : V} {x y r : V → V} (h : IsCdn Γ g l)

namespace IsCdn

include h

/-- A term with values in a well-ordered set is given by its graph. -/
theorem ofGraph (hD : D ≼ᶜ l) (hx : ∀ v, v ∈ Rl V → x v ∈ D) (H : ∀ k, MapsOnto k l D → InP Γ fun w => app k (app g (odd w)) = x (evn w)) : InW Γ g x := by
  obtain ⟨b, hb, -⟩ := h.nm.2.2 _ (h.inf _ empty_mem_omega)
  obtain ⟨k, hk⟩ := exists_mapsOnto hD ⟨_, hx b hb⟩
  refine ⟨k, fun v hv => ?_, H k hk⟩
  obtain ⟨β, hβ, h1⟩ := hk.2 _ (hx v hv)
  obtain ⟨b, hb, rfl⟩ := h.nm.2.2 β hβ
  exact ⟨b, hb, h1⟩

/-- The initial parts of a coded sequence. -/
theorem rstF (hr : InR Γ r) (hy : InN Γ y) : InW Γ g fun v => rst (sqW g k (r v)) (y v) := by
  have hΓ := h.isPtCl
  have hD : repl l (app k) ≼ᶜ l := repl_leC_of_leC_ord h.nm.1 (.refl l)
  have hk : MapsOnto k l (repl l (app k)) := ⟨fun β hβ => (mem_repl).2 ⟨β, hβ, rfl⟩, fun d hd => by obtain ⟨β, hβ, rfl⟩ := (mem_repl).1 hd; exact ⟨β, hβ, rfl⟩⟩
  have hf : ∀ {v}, v ∈ Rl V → IsFunc (rst (sqW g k (r v)) (y v)) (y v) (repl l (app k)) := fun hv => (h.isFunc_sqW hk (hr.mem hv)).rst (mem_omega_subset (hy.mem hv))
  refine h.ofGraph (h.leC_finSeq hD) (fun v hv => mem_FinSeq.2 ⟨_, hy.mem hv, hf hv⟩) fun k' hk' => ?_
  have hs : InW Γ g fun w => app k' (app g (odd w)) := h.map₂ (F := app) (h.const k') (h.norm (hΓ.inR_ct (.odd .id)))
  have h1 : InP Γ fun w => dom (app k' (app g (odd w))) = y (evn w) ∧ ∀ i, i ∈ (omega : V) → i ∈ y (evn w) → app (app k' (app g (odd w))) i = app (sqW g k (r (evn w))) i := by
    refine hΓ.and (h.rel₂ (R := fun s m => dom s = m) hs (h.compW (h.ofN hy) (hΓ.inR_ct (.evn .id)))) (hΓ.allN (P := fun w i => i ∈ y (evn w) → app (app k' (app g (odd w))) i = app (sqW g k (r (evn w))) i) ?_)
    have h2 : InN Γ fun w => tg (odd w) := hΓ.inN_tg (hΓ.inR_ct (.odd .id))
    have h3 : InR Γ evn := hΓ.inR_ct (.evn .id)
    have h4 : InR Γ fun w => evn (evn w) := hΓ.inR_ct (.evn (.evn .id))
    exact h.sd.imp (h.rel₂ (R := fun i m => i ∈ m) (h.ofN h2) (h.compW (x := y) (h.ofN hy) h4))
      (h.rel₂ (R := fun a b => a = b) (h.map₂ (F := app) (h.compW (x := fun w => app k' (app g (odd w))) hs h3) (h.ofN h2)) (h.appF (hΓ.inT_comp (x := r) hr h4) h2))
  refine h1.congr fun w hw => ?_
  have hv := evn_mem hw
  have hs := mem_FinSeq_dom (hk'.1 _ (h.app_mem (odd_mem hw)))
  constructor
  · intro h2
    rw [h2]
    exact ⟨(hf hv).dom_eq, fun i _ hi => (h.isFunc_sqW hk (hr.mem hv)).app_rst (mem_omega_subset (hy.mem hv)) hi⟩
  · rintro ⟨h2, h3⟩
    refine hs.2.ext (z := repl l (app k)) (by rw [h2]; exact hf hv) fun i hi => ?_
    rw [h3 i (mem_omega_subset hs.1 _ hi) (h2 ▸ hi)]
    exact ((h.isFunc_sqW hk (hr.mem hv)).app_rst (mem_omega_subset (hy.mem hv)) (h2 ▸ hi)).symm

/-- The length of a coded finite sequence is a number term. -/
theorem domN (hk : MapsOnto k l (FinSeq D)) (hr : InR Γ r) : InN Γ fun v => dom (app k (app g (r v))) :=
  h.toN (h.map (F := dom) (h.map₂ (F := app) (h.const k) (h.norm hr))) fun _ hv => (mem_FinSeq_dom (hk.1 _ (h.app_mem (hr.mem hv)))).1

theorem memW (hx : InW Γ g x) (hy : InW Γ g y) : InP Γ fun v => x v ∈ y v := h.rel₂ (R := fun a b => a ∈ b) hx hy
theorem eqW (hx : InW Γ g x) (hy : InW Γ g y) : InP Γ fun v => x v = y v := h.rel₂ (R := fun a b => a = b) hx hy
theorem subsetW (hx : InW Γ g x) (hy : InW Γ g y) : InP Γ fun v => x v ⊆ y v := h.rel₂ (R := fun a b => a ⊆ b) hx hy
theorem appW (hx : InW Γ g x) (hy : InW Γ g y) : InW Γ g fun v => app (x v) (y v) := h.map₂ (F := app) hx hy
theorem snocW (hx : InW Γ g x) (hy : InW Γ g y) : InW Γ g fun v => snoc (x v) (y v) := h.map₂ (F := snoc) hx hy
theorem rstW (hx : InW Γ g x) (hy : InW Γ g y) : InW Γ g fun v => rst (x v) (y v) := h.map₂ (F := rst) hx hy
theorem domW (hx : InW Γ g x) : InW Γ g fun v => dom (x v) := h.map (F := dom) hx
theorem succW (hx : InW Γ g x) : InW Γ g fun v => succ (x v) := h.map (F := succ) hx
theorem pfstW (hx : InW Γ g x) : InW Γ g fun v => pfst (x v) := h.map (F := pfst) hx
theorem psndW (hx : InW Γ g x) : InW Γ g fun v => psnd (x v) := h.map (F := psnd) hx

end IsCdn

end Graphs

/-! ### Rules for the tactic `prove_inp` -/

/-- Proves that a set is well-ordered with at most the length `l` of the norm: products and sets of finite sequences of such sets. -/
syntax "cdn_leC" : tactic

macro_rules | `(tactic| cdn_leC) => `(tactic| with_reducible first
  | assumption
  | exact LeC.refl _
  | exact IsCdn.leC_omega (by assumption)
  | (refine IsCdn.leC_finSeq (by assumption) ?_; cdn_leC)
  | (refine IsCdn.leC_prod (by assumption) ?_ ?_ <;> cdn_leC))

macro_rules | `(tactic| sdptcl) => `(tactic| exact IsCdn.sd (by assumption))

macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsCdn.eqW (by assumption) ?_ ?_) <;> prove_inp)
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsCdn.memW (by assumption) ?_ ?_) <;> prove_inp)
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsCdn.subsetW (by assumption) ?_ ?_) <;> prove_inp)
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsCdn.memZ (by assumption) ?_ ?_) <;> prove_inp)
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsCdn.exW (by assumption) (by cdn_leC) ?_; intro _ _))
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsCdn.allW (by assumption) (by cdn_leC) ?_; intro _ _))
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsCdn.exZ (by assumption) (by cdn_leC) ?_; intro _))
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsCdn.allZ (by assumption) (by cdn_leC) ?_; intro _))
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsCdn.exF (by assumption) (by cdn_leC) ?_; intro _ _))
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsCdn.allF (by assumption) (by cdn_leC) ?_; intro _ _))
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.exN (by ptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.allN (by ptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsCdn.domN (by assumption) (by assumption) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsCdn.ofN (by assumption) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsCdn.appW (by assumption) ?_ ?_) <;> prove_inp)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsCdn.snocW (by assumption) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsCdn.domW (by assumption) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsCdn.succW (by assumption) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsCdn.pfstW (by assumption) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsCdn.psndW (by assumption) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsCdn.pair (by assumption) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsCdn.rstW (by assumption) ?_ ?_) <;> prove_inp)
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsCdn.rstR (by assumption) ?_ ?_) <;> prove_inp)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsCdn.rstF (by assumption) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsCdn.appF (by assumption) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsCdn.norm (by assumption) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsCdn.compW (by assumption) (by assumption) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible exact IsCdn.const (by assumption) _)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible assumption)

/-! ### Trees on the length of a prewellorder -/

section Trees

variable {Γ g l κ T S : V} {x y m : V → V} (h : IsCdn Γ g l)

namespace IsCdn

include h

/-- **The projection of a tree on `κ ≼ᶜ l` is in the pointclass.** -/
theorem mem_proj (hκl : κ ≼ᶜ l) (T : V) (hx : InR Γ x) : InP Γ fun v => x v ∈ proj T κ := by
  refine InP.congr (P := fun v => ∃ f, IsFunc f omega κ ∧ ∀ n, n ∈ (omega : V) → opair (rst (x v) n) (rst f n) ∈ T) (by prove_inp) fun v hv => ?_
  rw [SetModel.mem_proj, and_iff_right (mem_Rl.1 (hx.mem hv))]; rfl

/-- A coded sequence is the leftmost branch of a tree at a real. -/
theorem isLeftmost {k : V} (hκl : κ ≼ᶜ l) (hk : MapsOnto k l κ) (T : V) (hx : InR Γ x) (hy : InR Γ y) : InP Γ fun v => IsLeftmost T κ (x v) (sqW g k (y v)) := by
  refine InP.congr (P := fun v => (∀ n, n ∈ (omega : V) → opair (rst (x v) n) (rst (sqW g k (y v)) n) ∈ T) ∧ ∀ f, IsFunc f omega κ →
    (∀ n, n ∈ (omega : V) → opair (rst (x v) n) (rst f n) ∈ T) → ∀ n, n ∈ (omega : V) → rst (sqW g k (y v)) n = rst f n → app (sqW g k (y v)) n ⊆ app f n) (by prove_inp) fun v hv => ?_
  have hf := h.isFunc_sqW hk (hy.mem hv)
  exact ⟨fun h => ⟨h.1.2, fun f h1 h2 => h.2 f ⟨h1, h2⟩⟩, fun ⟨h1, h2⟩ => ⟨⟨hf, h1⟩, fun f hf => h2 f hf.1 hf.2⟩⟩

/-- **The comparison of the norms of the semiscale of a tree is in the pointclass**, uniformly in the number of the norm. -/
theorem tsc_subset (hκ : IsOrd κ) (hκl : κ ≼ᶜ l) (T : V) (hx : InR Γ x) (hy : InR Γ y) (hm : InN Γ m) :
    InP Γ fun v => x v ∈ proj T κ ∧ y v ∈ proj T κ ∧ app (app (tsc T κ) (m v)) (x v) ⊆ app (app (tsc T κ) (m v)) (y v) := by
  have hX := h.mem_proj hκl T hx
  have hY := h.mem_proj hκl T hy
  have hL : ∀ {k : V}, MapsOnto k l κ → ∀ {x y : V → V}, InR Γ x → InR Γ y → InP Γ fun v => IsLeftmost T κ (x v) (sqW g k (y v)) := fun hk => h.isLeftmost hκl hk T
  refine InP.congr (P := fun v => x v ∈ proj T κ ∧ y v ∈ proj T κ ∧ ¬ ∃ f, IsFunc f omega κ ∧ ∃ f₂, IsFunc f₂ omega κ ∧ IsLeftmost T κ (x v) f ∧ IsLeftmost T κ (y v) f₂ ∧
    ∃ n, n ∈ (omega : V) ∧ n ∈ succ (m v) ∧ rst f₂ n = rst f n ∧ app f₂ n ∈ app f n) (by prove_inp) fun v hv => ?_
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  have hm' := hm.mem hv
  rw [← (isOrd_tsc hκ hm' h2).not_mem_iff (isOrd_tsc hκ hm' h1), tsc_mem_iff hκ hm' h2 h1]
  refine not_congr ⟨fun ⟨k, hk, h3, h4⟩ => ?_, ?_⟩
  · have hf := isLeftmost_lmb hκ h1
    have hf₂ := isLeftmost_lmb hκ h2
    exact ⟨_, hf.1.1, _, hf₂.1.1, hf, hf₂, k, mem_omega_subset (succ_mem_omega hm') _ hk, hk, h3, h4⟩
  · rintro ⟨f, -, f₂, -, h3, h4, k, -, hk, h5, h6⟩
    rw [h3.eq_lmb, h4.eq_lmb] at h5 h6
    exact ⟨k, hk, h5, h6⟩

/-- A coded sequence is the leftmost branch at a real of a tree on a set with a well-order. -/
theorem isLeftBr {A k : V} (hA : A ≼ᶜ l) (hk : MapsOnto k l A) (R E : V) (hx : InR Γ x) (hy : InR Γ y) : InP Γ fun v => IsLeftBr R A (secT E (x v)) (sqW g k (y v)) := by
  refine InP.congr (P := fun v => (∀ n, n ∈ (omega : V) → opair (rst (x v) n) (rst (sqW g k (y v)) n) ∈ E) ∧ ∀ f, IsFunc f omega A →
    (∀ n, n ∈ (omega : V) → opair (rst (x v) n) (rst f n) ∈ E) → ∀ n, n ∈ (omega : V) → rst (sqW g k (y v)) n = rst f n →
      app (sqW g k (y v)) n = app f n ∨ opair (app (sqW g k (y v)) n) (app f n) ∈ R) (by prove_inp) fun v hv => ?_
  have hf := h.isFunc_sqW hk (hy.mem hv)
  have h1 : ∀ {f}, IsFunc f omega A → ((∀ n, n ∈ (omega : V) → rst f n ∈ secT E (x v)) ↔ ∀ n, n ∈ (omega : V) → opair (rst (x v) n) (rst f n) ∈ E) := fun hf =>
    forall₂_congr fun n hn => rst_mem_secT hf hn
  rw [IsLeftBr, and_iff_right hf, h1 hf]
  exact and_congr_right fun _ => forall₂_congr fun f hf => imp_congr (h1 hf) .rfl

/-- **The uniformizing set of the projection of a tree is in the pointclass.** -/
theorem mem_unfT (hκ : IsOrd κ) (hκl : κ ≼ᶜ l) (hT : IsTreeOn T κ) (hx : InR Γ x) : InP Γ fun v => x v ∈ unfT T κ := by
  have hX := h.mem_proj hκl T hx
  have hA := h.leC_prod h.leC_omega hκl
  have hR : IsWellOn (lexR (memR omega) omega (memR κ) κ) (prod omega κ) := isWellOn_lexR (isWellOn_memR isOrd_omega) (isWellOn_memR hκ)
  have hL : ∀ {k : V}, MapsOnto k l (prod omega κ) → ∀ {x y : V → V}, InR Γ x → InR Γ y →
      InP Γ fun v => IsLeftBr (lexR (memR omega) omega (memR κ) κ) (prod omega κ) (secT (exTree T κ) (x v)) (sqW g k (y v)) := fun hk => h.isLeftBr hA hk _ _
  refine InP.congr (P := fun v => x v ∈ proj T κ ∧ ∃ f, IsFunc f omega (prod omega κ) ∧
    IsLeftBr (lexR (memR omega) omega (memR κ) κ) (prod omega κ) (secT (exTree T κ) (evn (x v))) f ∧ ∀ n, n ∈ (omega : V) → pfst (app f n) = app (x v) n) (by prove_inp) fun v hv => ?_
  rw [unfT, mem_sep]
  refine and_congr_right fun h1 => ?_
  have hx' := hx.mem hv
  have h2 : evn (x v) ∈ proj (exTree T κ) (prod omega κ) := ((EndEmb.id V).mem_proj_exTree hT).2 ⟨evn_mem hx', odd (x v), odd_mem hx', by rw [jn_evn_odd hx']; exact h1⟩
  obtain ⟨-, b, hb, h3⟩ := SetModel.mem_proj.1 h2
  have h4 := exists_leftmost hR (T := secT (exTree T κ) (evn (x v))) ⟨b, hb, fun n hn => (rst_mem_secT hb hn).2 (h3 n hn)⟩
  have h5 : ∀ {f}, IsFunc f omega (prod omega κ) → (fsq f = x v ↔ ∀ n, n ∈ (omega : V) → pfst (app f n) = app (x v) n) := fun {f} hf => by
    have h7 : ∀ n, n ∈ (omega : V) → app (fsq f) n = pfst (app f n) := fun n hn => app_lam (by rwa [hf.dom_eq])
    exact ⟨fun h n hn => by rw [← h7 n hn, h], fun h => Rl_ext (mem_Rl.2 (isFunc_fsq hf)) hx' fun n hn => by rw [h7 n hn, h n hn]⟩
  constructor
  · intro h6; exact ⟨_, h4.1.1, h4, (h5 h4.1.1).1 h6⟩
  · rintro ⟨f, hf, h6, h7⟩
    change fsq (leftmost _ _ _) = _
    rw [h4.unique hR h6]; exact (h5 hf).2 h7

end IsCdn

/-- **The sets given by a tree on the length of a prewellorder in the pointclass, and by a relation on this length, are in the pointclass**: the projection, the relations of the semiscale, the
uniformizing set, and the relation between reals that comes from a subset of `l × l`. -/
theorem AD.tree_mem (hAD : AD V) (hΓ : IsSdPtCl Γ) (hg : IsNm (Rl V) g l) (hgΓ : nmR g ∈ Γ) (hω : omega ⊆ l) :
    (∀ T, IsTreeOn T l → proj T l ∈ Γ ∧
      (∀ m, m ∈ (omega : V) → sep (Rl V) (fun w => evn w ∈ proj T l ∧ odd w ∈ proj T l ∧ app (app (tsc T l) m) (evn w) ⊆ app (app (tsc T l) m) (odd w)) ∈ Γ) ∧ unfT T l ∈ Γ) ∧
    ∀ S, S ⊆ prod l l → sep (Rl V) (fun w => opair (app g (evn w)) (app g (odd w)) ∈ S) ∈ Γ := by
  have h : IsCdn Γ g l := ⟨hAD, hΓ, hg, hgΓ, hω⟩
  have hΓ' := h.isPtCl
  refine ⟨fun T hT => ⟨(h.mem_proj (.refl l) T hΓ'.inR_id).mem hΓ' fun x hx => ((mem_sep).1 hx).1, fun m hm => ?_, ?_⟩, fun S _ => (h.fixed₂ S).sep_mem hΓ'⟩
  · exact (h.tsc_subset hg.1 (.refl l) T (hΓ'.inR_evn hΓ'.inR_id) (hΓ'.inR_odd hΓ'.inR_id) (hΓ'.inN_const hm)).sep_mem hΓ'
  · exact (h.mem_unfT hg.1 (.refl l) hT hΓ'.inR_id).mem hΓ' fun x hx => ((mem_sep).1 ((mem_sep).1 hx).1).1

end Trees

/-! ### Comparison of ranks in the trees over two reals -/

section Simulation

/-- The tree over `z` above `r` is simulated in the tree over `x` above `t`: some relation `Z` between finite sequences contains `(r, t)`, and for all `(r₁, t₁)` in `Z` each one-point extension of
`r₁` in the tree over `z` has a related one-point extension of `t₁` in the tree over `x`. -/
def SimT (T κ z r x t : V) : Prop := ∃ Z, Z ⊆ prod (FinSeq κ) (FinSeq κ) ∧ opair r t ∈ Z ∧ ∀ r₁, r₁ ∈ FinSeq κ → ∀ t₁, t₁ ∈ FinSeq κ → opair r₁ t₁ ∈ Z → ∀ ξ, ξ ∈ κ →
  opair (rst z (succ (dom r₁))) (snoc r₁ ξ) ∈ T → ∃ η, η ∈ κ ∧ opair (rst x (succ (dom t₁))) (snoc t₁ η) ∈ T ∧ opair (snoc r₁ ξ) (snoc t₁ η) ∈ Z

@[defn] protected theorem DP.simT {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => SimT (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.SimT; prove_def

variable {T κ z r x t t' ξ : V}

/-- A one-point extension in the tree over `x` has a smaller rank. -/
theorem trk_snoc_mem (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hx : x ∈ Rl V) (h : x ∉ proj T κ) (ht : t ∈ FinSeq κ) (hξ : ξ ∈ κ)
    (h1 : opair (rst x (succ (dom t))) (snoc t ξ) ∈ T) : app (trk T κ x) (snoc t ξ) ∈ app (trk T κ x) t := by
  have h2 := isFunc_snoc (mem_FinSeq_dom ht).2 hξ
  have h3 := trk_rst_mem hκ hT hx h (snoc_mem_FinSeq ht hξ) (m := dom t) (by rw [h2.dom_eq]; simp) (by rwa [h2.dom_eq])
  rwa [(mem_FinSeq_dom ht).2.rst_snoc hξ] at h3

/-- The rank of a sequence is reached by the ranks of its one-point extensions. -/
theorem exists_snoc_of_mem_trk (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hx : x ∈ Rl V) (h : x ∉ proj T κ) (ht : t ∈ FinSeq κ) {α : V} (hα : α ∈ app (trk T κ x) t) :
    ∃ ξ, ξ ∈ κ ∧ opair (rst x (succ (dom t))) (snoc t ξ) ∈ T ∧ α ⊆ app (trk T κ x) (snoc t ξ) := by
  obtain ⟨t', ht', h1, rfl⟩ := (mem_trk hκ hT hx h ht).1 hα
  obtain ⟨-, h2, h3, h4⟩ := opair_mem_trR.1 h1
  obtain ⟨h5, h6⟩ := mem_FinSeq_dom ht'
  have hd := (mem_FinSeq_dom ht).1
  have h7 : succ (dom t) ⊆ dom t' := succ_subset_of_mem h5 h2
  have hξ := h6.app_mem h2
  have h8 : snoc t (app t' (dom t)) = rst t' (succ (dom t)) := (isFunc_snoc (mem_FinSeq_dom ht).2 hξ).ext (h6.rst h7) fun i hi => by
    rw [h6.app_rst h7 hi]
    rcases mem_succ.1 hi with hi | rfl
    · rw [app_snoc_of_mem (mem_FinSeq_dom ht).2 hξ hi]
      conv_lhs => rw [h3]
      exact h6.app_rst ((isOrd_of_mem_omega h5).1 _ h2) hi
    · exact app_snoc_last (mem_FinSeq_dom ht).2 hξ
  have h9 := hT.2 _ _ (succ (dom t)) h4 (succ_mem_omega hd)
  rw [rst_rst h7] at h9
  refine ⟨_, hξ, h8 ▸ h9, ?_⟩
  rw [h8]
  rcases mem_succ.1 (((isOrd_of_mem_omega (succ_mem_omega hd)).mem_succ_iff (isOrd_of_mem_omega h5)).2 h7) with h10 | h10
  · exact (isOrd_trk hκ hT hx h (mem_FinSeq.2 ⟨_, succ_mem_omega hd, h6.rst h7⟩)).1 _ (trk_rst_mem hκ hT hx h ht' h10 h4)
  · rw [h10, h6.rst_self]; exact Subset.refl _

/-- **The comparison of ranks is a simulation**, for reals outside the projection. -/
theorem simT_iff (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hz : z ∈ Rl V) (hz' : z ∉ proj T κ) (hx : x ∈ Rl V) (hx' : x ∉ proj T κ) (hr : r ∈ FinSeq κ) (ht : t ∈ FinSeq κ) :
    SimT T κ z r x t ↔ app (trk T κ z) r ⊆ app (trk T κ x) t := by
  constructor
  · rintro ⟨Z, hZ, hrt, h1⟩
    have key : ∀ r, r ∈ FinSeq κ → ∀ t, t ∈ FinSeq κ → opair r t ∈ Z → app (trk T κ z) r ⊆ app (trk T κ x) t := fun r hr =>
      (isWfT_trR hκ hT hz hz').induction (P := fun r => ∀ t, t ∈ FinSeq κ → opair r t ∈ Z → app (trk T κ z) r ⊆ app (trk T κ x) t) (fun r hr ih t ht hrt α hα => by
        obtain ⟨ξ, hξ, h2, h3⟩ := exists_snoc_of_mem_trk hκ hT hz hz' hr hα
        obtain ⟨η, hη, h4, h5⟩ := h1 r hr t ht hrt ξ hξ h2
        have hd := isFunc_snoc (mem_FinSeq_dom hr).2 hξ
        have h6 := ih (snoc r ξ) (snoc_mem_FinSeq hr hξ) (opair_mem_trR.2 ⟨⟨snoc_mem_FinSeq hr hξ, hr⟩, by rw [hd.dom_eq]; simp, ((mem_FinSeq_dom hr).2.rst_snoc hξ).symm,
          by rwa [hd.dom_eq]⟩) _ (snoc_mem_FinSeq ht hη) h5
        have h7 := isOrd_trk hκ hT hx hx' ht
        exact ((isOrd_trk hκ hT hz hz' hr).mem hα).mem_of_subset_of_mem h7 (fun z hz => h6 z (h3 z hz)) (trk_snoc_mem hκ hT hx hx' ht hη h4)) hr
    exact key r hr t ht hrt
  · intro h1
    have hm : ∀ p, p ∈ sep (prod (FinSeq κ) (FinSeq κ)) (fun p => app (trk T κ z) (pfst p) ⊆ app (trk T κ x) (psnd p)) ↔ p ∈ prod (FinSeq κ) (FinSeq κ) ∧ app (trk T κ z) (pfst p) ⊆ app (trk T κ x) (psnd p) :=
      fun p => mem_sep
    have hm' : ∀ r t, opair r t ∈ sep (prod (FinSeq κ) (FinSeq κ)) (fun p => app (trk T κ z) (pfst p) ⊆ app (trk T κ x) (psnd p)) ↔ (r ∈ FinSeq κ ∧ t ∈ FinSeq κ) ∧ app (trk T κ z) r ⊆ app (trk T κ x) t :=
      fun r t => by rw [hm, opair_mem_prod, pfst_opair, psnd_opair]
    refine ⟨_, fun p hp => ((hm p).1 hp).1, (hm' _ _).2 ⟨⟨hr, ht⟩, h1⟩, fun r₁ hr₁ t₁ ht₁ h2 ξ hξ h3 => ?_⟩
    obtain ⟨η, hη, h4, h5⟩ := exists_snoc_of_mem_trk hκ hT hx hx' ht₁ (((hm' _ _).1 h2).2 _ (trk_snoc_mem hκ hT hz hz' hr₁ hξ h3))
    exact ⟨η, hη, h4, (hm' _ _).2 ⟨⟨snoc_mem_FinSeq hr₁ hξ, snoc_mem_FinSeq ht₁ hη⟩, h5⟩⟩

variable {Γ g l T κ : V} {x y z r t c s : V → V} (h : IsCdn Γ g l)

namespace IsCdn

include h

/-- **Simulations between the trees over two reals are in the pointclass**, uniformly in the reals and the finite sequences. -/
theorem simT (hκl : κ ≼ᶜ l) (T : V) (hz : InR Γ z) (hr : InW Γ g r) (hx : InR Γ x) (ht : InW Γ g t) : InP Γ fun v => SimT T κ (z v) (r v) (x v) (t v) := by
  unfold SimT; prove_inp

/-- **The comparison of ranks in the trees over two reals outside the projection is in the pointclass**, uniformly in the reals and the finite sequences. -/
theorem trk_subset (hκ : IsOrd κ) (hκl : κ ≼ᶜ l) (hT : IsTreeOn T κ) (hx : InR Γ x) (hy : InR Γ y) (hr : InW Γ g r) (ht : InW Γ g t) :
    InP Γ fun v => (x v ∉ proj T κ ∧ y v ∉ proj T κ ∧ r v ∈ FinSeq κ ∧ t v ∈ FinSeq κ) ∧ app (trk T κ (x v)) (r v) ⊆ app (trk T κ (y v)) (t v) := by
  have h1 := h.mem_proj hκl T hx
  have h2 := h.mem_proj hκl T hy
  have h3 := h.simT hκl T hx hr hy ht
  refine InP.congr (P := fun v => (x v ∉ proj T κ ∧ y v ∉ proj T κ ∧ r v ∈ FinSeq κ ∧ t v ∈ FinSeq κ) ∧ SimT T κ (x v) (r v) (y v) (t v)) (by prove_inp) fun v hv => ?_
  exact and_congr_right fun ⟨h4, h5, h6, h7⟩ => (simT_iff hκ hT (hx.mem hv) h4 (hy.mem hv) h5 h6 h7).symm

/-- **Membership in the type of a finite sequence is in the pointclass**, uniformly in the sequence. -/
theorem mem_typ (hκ : IsOrd κ) (hκl : κ ≼ᶜ l) (hT : IsTreeOn T κ) (hc : InR Γ c) (hs : InW Γ g s) (hs' : ∀ v, v ∈ Rl V → s v ∈ FinSeq κ) : InP Γ fun v => c v ∈ typ T κ (s v) := by
  have h1 : InN Γ fun v => cnL (c v) := by unfold cnL; prove_inp
  have h2 : InN Γ fun v => cnR (c v) := by unfold cnR; prove_inp
  have h3 : InR Γ fun v => crL (c v) := by unfold crL; prove_inp
  have h4 : InR Γ fun v => crR (c v) := by unfold crR; prove_inp
  have h6 := h.trk_subset hκ hκl hT h3 h4 (h.rstW hs (h.ofN h1)) (h.rstW hs (h.ofN h2))
  refine InP.congr (P := fun v => (cnL (c v) ⊆ dom (s v) ∧ cnR (c v) ⊆ dom (s v)) ∧ (tg (c v) = num 0 ∨ (tg (c v) = num 1 ∧ opair (rst (crL (c v)) (cnL (c v))) (rst (s v) (cnL (c v))) ∈ T) ∨
    (tg (c v) = num 2 ∧ (crL (c v) ∉ proj T κ ∧ crR (c v) ∉ proj T κ ∧ rst (s v) (cnL (c v)) ∈ FinSeq κ ∧ rst (s v) (cnR (c v)) ∈ FinSeq κ) ∧
      app (trk T κ (crL (c v))) (rst (s v) (cnL (c v))) ⊆ app (trk T κ (crR (c v))) (rst (s v) (cnR (c v)))))) (by prove_inp) fun v hv => ?_
  have h7 := rst_mem_FinSeq_num (hs' v hv) (h1.mem hv)
  have h8 := rst_mem_FinSeq_num (hs' v hv) (h2.mem hv)
  rw [SetModel.mem_typ, and_iff_right (hc.mem hv), TyC, and_iff_left h8, and_iff_left h7]

end IsCdn

end Simulation

end SetModel
