module

public import UltimateL.Basic.HODWoodin.ReflectionCodes
public import UltimateL.Basic.Reflection.WoodinModelTrees

/-!
# The sets of a model of AD in the generic extensions of a model with Woodin cardinals

Let `N` and `W` be submodels of `U`, with end embeddings `e : N → U` and `i : W → U`, and let `l` be a limit ordinal of `N`. The property `RealLevels e i l` says that the levels `V_ξ` of `N`,
`ξ < l`, are countable sets of `W` (`CtblLevels`) and smaller than `l` in `N`, and that each real of `W` belongs to the extension of `N` by a filter in `W` that is generic for a forcing notion in
`V_l`. The model `N` of a `WoodinModel` over a model `V` of AD has this property, with `W = V` and `U` the extension of `V` (`WoodinModel.realLevels`).

* The subsets of the sets in `V_l` of `N` in the extension of `N` by a filter in `W` are sets of `W` (`CtblLevels.exists_eq_of_inExt`).
* Each set of `W` that is a subset of a set in `V_l` of `N` belongs to the extension of `N` by a filter in `W` that is generic for a forcing notion in `V_l` (`RealLevels.exists_inExt`). There is a
  real of `W` that gives this set in each extension of `N` by a generic filter (`Yields`, `CtblLevels.exists_yields`): it codes an ordinal below `l` as in `OrdCode`, and a subset of `ω`.
* A filter in `W` that is generic over `N` for `Col(ω, <α)`, `α < l`, extends to a filter in `W` that is generic for some `Col(ω, <α')`, contains a given condition of `Col(ω, <l)`, and has a given
  real of `W` in its extension (`RealLevels.exists_step`, `RealLevels.exists_step_real`). The proof absorbs an extension that contains the filter and the real, as in `IsChain.exists_step`.

So the reals of `W` are the reals of a symmetric collapse of `N` over `Col(ω, <l)`, in an outer model.

## References

* J. R. Steel, *The derived model theorem*, Section 6.
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Sets given by a real -/

section Yields

variable {N W U : Type u} [L.Structure N] [L.Structure W] [L.Structure U] [IsZF N] [IsZF W] [IsZF U]

/-- The set `y` belongs to each extension of `N` by a generic filter that contains `r`. -/
def Yields (e : EndEmb N U) (r y : U) : Prop := ∀ (ℚ : ForcingNotion N) (k : Generic ℚ) (x : U), IsImg e k x → InExt e x r → InExt e x y

theorem Yields.trans {e : EndEmb N U} {r y z : U} (h : Yields e r y) (h' : Yields e y z) : Yields e r z := fun ℚ k x hx h1 => h' ℚ k x hx (h ℚ k x hx h1)

theorem yields_evn (e : EndEmb N U) (r : U) : Yields e r (evn r) := fun ℚ k x hx h1 => by
  obtain ⟨a, rfl⟩ := (IsImg.inExt_iff hx).1 h1
  exact (IsImg.inExt_iff hx).2 ⟨evn a, by rw [EndEmb.map_evn]⟩

theorem yields_odd (e : EndEmb N U) (r : U) : Yields e r (odd r) := fun ℚ k x hx h1 => by
  obtain ⟨a, rfl⟩ := (IsImg.inExt_iff hx).1 h1
  exact (IsImg.inExt_iff hx).2 ⟨odd a, by rw [EndEmb.map_odd]⟩

theorem yields_jn {e : EndEmb N U} {i : EndEmb W U} {r r' : W} (hr : r ∈ Rl W) (hr' : r' ∈ Rl W) :
    Yields e (i (jn r r')) (i r) ∧ Yields e (i (jn r r')) (i r') := by
  have h1 := yields_evn e (i (jn r r'))
  have h2 := yields_odd e (i (jn r r'))
  rw [← i.map_evn, evn_jn hr hr'] at h1
  rw [← i.map_odd, odd_jn hr hr'] at h2
  exact ⟨h1, h2⟩

/-- A countable ordinal of `W` that belongs to `N` is enumerated by a function that is given by a real. -/
theorem exists_yields_ord {e : EndEmb N U} {i : EndEmb W U} {γ : N} {β : W} (hβ : IsOrd β) (hc : β ≼ᶜ omega) (hγ : i β = e γ) :
    ∃ r κ : W, r ∈ Rl W ∧ (∀ ξ, ξ ∈ β → ∃ n, n ∈ (omega : W) ∧ app κ n = ξ) ∧ Yields e (i r) (i κ) := by
  obtain ⟨r, hr, h1⟩ := (leC_omega_iff_exists_ordCode hβ).1 hc
  obtain ⟨-, κ, hκ, hs, h2⟩ := id h1
  refine ⟨r, κ, hr, fun ξ hξ => hs ξ (mem_succ.2 (.inl hξ)), fun ℚ k x hx h3 => ?_⟩
  obtain ⟨a, ha⟩ := (IsImg.inExt_iff hx).1 h3
  let j := IsImg.emb hx
  have h4 : OrdCode (j a) (j (k.chkEmb γ)) := by
    rw [IsImg.emb_chk hx, ← hγ, ← ha]; exact i.ordCode h1
  obtain ⟨-, κ', hκ', hs', h5⟩ := j.ordCode_iff.1 h4
  have h6 : succ (i β) = j (succ (k.chkEmb γ)) := by rw [j.map_succ, IsImg.emb_chk hx, hγ]
  have hO : IsOrd (i β) := i.isOrd_iff.2 hβ
  refine (IsImg.inExt_iff hx).2 ⟨κ', ?_⟩
  refine (IsNm.unique (X := (omega : U)) (α := succ (i β)) (α' := succ (i β)) ⟨hO.succ, by rw [← i.map_succ, ← i.map_omega]; exact i.isFunc_iff.2 hκ, fun ξ hξ => ?_⟩
    ⟨hO.succ, by rw [h6, ← j.map_omega]; exact j.isFunc_iff.2 hκ', fun ξ hξ => ?_⟩ fun m n hm hn => ?_).1
  · rw [← i.map_succ] at hξ
    obtain ⟨ξ, hξ', rfl⟩ := i.mem_map.1 hξ
    obtain ⟨n, hn, rfl⟩ := hs ξ hξ'
    exact ⟨i n, i.mem_omega_iff.2 hn, (i.map_app κ n).symm⟩
  · rw [h6] at hξ
    obtain ⟨ξ, hξ', rfl⟩ := j.mem_map.1 hξ
    obtain ⟨n, hn, rfl⟩ := hs' ξ hξ'
    exact ⟨j n, j.mem_omega_iff.2 hn, (j.map_app κ' n).symm⟩
  · have h7 : app (i κ) m ⊆ app (i κ) n ↔ app (i r) (pr m n) = ∅ := by
      obtain ⟨m, hm', rfl⟩ := i.exists_omega hm
      obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
      rw [← i.map_app, ← i.map_app, i.subset_iff, ← h2 m n hm' hn', ← i.map_pr, ← i.map_app, ← i.map_empty, i.eq_iff]
    have h8 : app (j κ') m ⊆ app (j κ') n ↔ app (j a) (pr m n) = ∅ := by
      obtain ⟨m, hm', rfl⟩ := j.exists_omega hm
      obtain ⟨n, hn', rfl⟩ := j.exists_omega hn
      rw [← j.map_app, ← j.map_app, j.subset_iff, ← h5 m n hm' hn', ← j.map_pr, ← j.map_app, ← j.map_empty, j.eq_iff]
    rw [h7, h8, ha]

end Yields

/-! ### Steps -/

/-- `N` and `W` are submodels of `U` such that the levels of `N` below `l` are countable in `W` and smaller than `l` in `N`, and each real of `W` belongs to the extension of `N` by a filter in `W`
that is generic for a forcing notion in `V_l`. -/
structure RealLevels {N W U : Type u} [L.Structure N] [L.Structure W] [L.Structure U] [IsZF N] [IsZF W] [IsZF U] (e : EndEmb N U) (i : EndEmb W U) (l : N) : Prop extends CtblLevels e i l where
  sizeLt : ∀ α, α ∈ l → SizeLt (Vs α) l
  real : ∀ z, z ∈ Rl W → ∃ ℚ : ForcingNotion N, ℚ.P ∈ Vs l ∧ ∃ (k : Generic ℚ) (s : W), IsImg e k (i s) ∧ InExt e (i s) (i z)

section Step

variable {N W U : Type u} [L.Structure N] [L.Structure W] [L.Structure U] [IsZFC N] [IsZF W] [IsZF U]

namespace CtblLevels

variable {e : EndEmb N U} {i : EndEmb W U} {l : N} (h : CtblLevels e i l) (hs : ∀ α, α ∈ l → SizeLt (Vs α) l)

include h hs

/-- A set in `V_l` of `N` is enumerated by a function that is given by a real. -/
theorem exists_yields_enum {A : N} (hA : A ∈ Vs l) :
    ∃ r c : W, r ∈ Rl W ∧ (∀ a, a ∈ A → ∃ n, n ∈ (omega : W) ∧ i (app c n) = e a) ∧ Yields e (i r) (i c) := by
  obtain ⟨γ, f, hγ, hf⟩ := exists_enum_ord h.isLim hs hA
  have hm : ∀ v, v ∈ sep γ (fun v => app f v ∈ A) ↔ v ∈ γ ∧ app f v ∈ A := fun v => mem_sep
  -- the part of the enumeration with values in `A` belongs to `V_l`
  obtain ⟨g, hg, hg'⟩ : ∃ g, g ∈ Vs l ∧ ∀ a, a ∈ A → ∃ v, v ∈ γ ∧ a = app g v := by
    refine ⟨lam (sep γ fun v => app f v ∈ A) (app f), isTrans_mem_Vs h.isLim (fun p hp => ?_) (prod_mem_Vs h.isLim (ord_mem_Vs h.isLim hγ) hA), fun a ha => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := (mem_lam (by prove_def)).1 hp
      exact opair_mem_prod.2 ((hm v).1 hv)
    · obtain ⟨v, hv, rfl⟩ := hf a ha
      exact ⟨v, hv, (app_lam ((hm v).2 ⟨hv, ha⟩)).symm⟩
  obtain ⟨g', -, hge⟩ := h.exists_eq hg
  obtain ⟨β, hβ, hβe⟩ := h.exists_eq (ord_mem_Vs h.isLim hγ)
  obtain ⟨r, κ, hr, hκ, h1⟩ := exists_yields_ord (i.isOrd_iff.1 (hβe ▸ e.isOrd_iff.2 (h.isLim.1.mem hγ))) hβ hβe
  refine ⟨r, lam omega fun n => app g' (app κ n), hr, fun a ha => ?_, h1.trans fun ℚ k x hx h2 => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hg' a ha
    obtain ⟨v', hv', h2⟩ := i.mem_map.1 (hβe ▸ e.mem_iff.2 hv : e v ∈ i β)
    obtain ⟨n, hn, rfl⟩ := hκ v' hv'
    exact ⟨n, hn, by rw [app_lam hn, i.map_app, hge, ← h2, e.map_app]⟩
  · obtain ⟨b, hb⟩ := (IsImg.inExt_iff hx).1 h2
    let j := IsImg.emb hx
    refine (IsImg.inExt_iff hx).2 ⟨lam omega fun n => app (k.chkEmb g) (app b n), ?_⟩
    rw [i.map_lam (F' := fun n => app (e g) (app (i κ) n)) fun n _ => by rw [i.map_app, i.map_app, hge],
      show IsImg.emb hx _ = _ from j.map_lam (F' := fun n => app (e g) (app (i κ) n)) fun n _ => by rw [j.map_app, j.map_app, hb, IsImg.emb_chk hx], i.map_omega, j.map_omega]

/-- A subset of a set in `V_l` of `N` that belongs to `W` is given by a real. -/
theorem exists_yields {A : N} (hA : A ∈ Vs l) {y : W} (hy : i y ⊆ e A) : ∃ r, r ∈ Rl W ∧ Yields e (i r) (i y) := by
  obtain ⟨r, c, hr, hc, h1⟩ := h.exists_yields_enum hs hA
  obtain ⟨r', hr', h2⟩ : ∃ r', r' ∈ Rl W ∧ ∀ n, n ∈ (omega : W) → (app r' n = ∅ ↔ app c n ∈ y) := by
    obtain ⟨g, hg⟩ : ∃ g, g = chi omega (sep omega fun n => app c n ∈ y) := ⟨_, rfl⟩
    have h2 : ∀ n, n ∈ (omega : W) → (app g n = ∅ ↔ app c n ∈ y) := fun n hn => by rw [hg, app_chi hn, mem_sep, and_iff_right hn]
    refine ⟨g, mem_Rl.2 (IsFn.isFunc (hg ▸ isFn_lam _) fun n hn => ?_), h2⟩
    by_cases h3 : app g n = ∅
    · rw [h3]; exact empty_mem_omega
    · have h4 : app g n = succ ∅ := ext fun z => by
        rw [hg, mem_app_chi hn, mem_sep, and_iff_right hn, ← h2 n hn, and_iff_left h3, mem_succ, or_iff_right (notMem_empty z)]
      rw [h4]; exact succ_mem_omega empty_mem_omega
  obtain ⟨h3, h4⟩ := yields_jn (e := e) (i := i) hr hr'
  refine ⟨_, jn_mem hr hr', fun ℚ k x hx h5 => ?_⟩
  obtain ⟨a, ha⟩ := (IsImg.inExt_iff hx).1 ((h3.trans h1) ℚ k x hx h5)
  obtain ⟨b, hb⟩ := (IsImg.inExt_iff hx).1 (h4 ℚ k x hx h5)
  let j := IsImg.emb hx
  refine (IsImg.inExt_iff hx).2 ⟨repl (sep omega fun n => app b n = ∅) (app a), ?_⟩
  have h6 : y = repl (sep omega fun n => app r' n = ∅) (app c) := ext fun z => by
    rw [mem_repl]
    constructor
    · intro hz
      obtain ⟨w, hw, h7⟩ := e.mem_map.1 (hy _ (i.mem_iff.2 hz))
      obtain ⟨n, hn, h8⟩ := hc w hw
      obtain rfl := i.eq_iff.1 (h8.trans h7.symm)
      exact ⟨n, (mem_sep).2 ⟨hn, (h2 n hn).2 hz⟩, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨hn, h7⟩ := (mem_sep).1 hn
      exact (h2 n hn).1 h7
  rw [h6, i.map_repl (F' := app (i c)) fun n _ => i.map_app c n, i.map_sep (P' := fun n => app (i r') n = ∅) fun n _ => by rw [← i.map_app, ← i.map_empty, i.eq_iff],
    show IsImg.emb hx _ = _ from j.map_repl (F' := app (i c)) fun n _ => by rw [j.map_app, ← ha],
    j.map_sep (P' := fun n => app (i r') n = ∅) fun n _ => by rw [hb, ← j.map_app, ← j.map_empty, j.eq_iff], i.map_omega, j.map_omega]

end CtblLevels

/-- **Absorption in an extension by a given filter.** Let `k` be a generic filter for `Col(ω, <α)` that belongs to the extension by the filter `G`, and let `K` be a generic filter whose extension
contains `G` and an enumeration of the sets of `N` that matter for the construction. The extension by `K` contains a generic filter for `Col(ω, <γ+1)` that extends `k`, contains a given
condition, and has `G` in its extension. -/
theorem exists_absorb_ext [Countable N] {e : EndEmb N U} {α γ q f : N} (hα : IsOrd α) (hγ : IsOrd γ) (hαγ : α ⊆ γ) {k : Generic (levyCol α)} {s x y c : U} (hk : IsImg e k s)
    {ℙ ℚ : ForcingNotion N} {G : Generic ℙ} (hG : IsImg e G x) (hxs : InExt e x s) (hf : ∀ p, p ∈ ℙ.P → ∃ v, v ∈ γ ∧ p = app f v) (hq : q ∈ colP γ) (hqα : q ∩ colS α ∈ k)
    {K : Generic ℚ} (hK : IsImg e K y) (hyx : InExt e y x) (hc : InExt e y c)
    (hc' : ∀ a, a ∈ power (colP (succ γ)) ∪ ℙ.P → ∃ n, n ∈ (omega : U) ∧ app c n = e a) :
    ∃ (k' : Generic (levyCol (succ γ))) (s' : U), IsImg e k' s' ∧ InExt e y s' ∧ s ⊆ s' ∧ q ∈ k' ∧ InExt e s' x := by
  -- the extension by `G` is an extension of `N[k]`
  obtain ⟨a, ha⟩ := (IsImg.inExt_iff hG).1 hxs
  obtain ⟨𝕋, h𝕋, G', hG'⟩ := G.exists_quotient k (IsImg.pull hG (ha ▸ hk))
  obtain ⟨c, rfl⟩ := (IsImg.inExt_iff hK).1 hc
  obtain ⟨sW, hsW⟩ := (IsImg.inExt_iff hK).1 (IsImg.trans hK hyx hxs)
  obtain ⟨gW, hgW⟩ := (IsImg.inExt_iff hK).1 hyx
  let E₀ := IsImg.emb hK
  have hct : ∀ y, y ⊆ power (colP (succ γ)) ∪ ℙ.P → K.chkEmb y ≼ᶜ omega := fun y hy => leC_of_surj_ord isOrd_omega (F := app c) fun b hb => by
    obtain ⟨x, hx, rfl⟩ := K.chkEmb.mem_map.1 hb
    obtain ⟨n, hn, h2⟩ := hc' x (hy x hx)
    obtain ⟨n, hn', rfl⟩ := E₀.exists_omega hn
    exact ⟨n, hn', E₀.eq_iff.1 (by rw [E₀.map_app, h2]; exact (IsImg.emb_chk hK x).symm)⟩
  have hkW : IsImg K.chkEmb k sW := IsImg.pull hK (hsW ▸ hk)
  have hGW : IsImg K.chkEmb G gW := IsImg.pull hK (hgW ▸ hG)
  let E := IsImg.emb hkW
  obtain ⟨k', s', h2, h3, h4, h5⟩ := k.exists_absorb hα hαγ hγ.succ (mem_succ.2 (.inr rfl)) G' (f := f) (fun t ht => by
      obtain ⟨x, hx, rfl⟩ := k.chkEmb.mem_map.1 (h𝕋 t ht)
      obtain ⟨v, hv, rfl⟩ := hf x hx
      exact ⟨v, hv, rfl⟩) K.chkEmb hkW E (fun a => IsImg.emb_val hkW a) (ks := gW) (fun x => by
        rw [hGW x]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact ⟨_, (hG' _).2 ⟨p, hp, rfl⟩, (IsImg.emb_chk hkW p).symm⟩
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨p, hp, rfl⟩ := (hG' t).1 ht
          exact ⟨p, hp, IsImg.emb_chk hkW p⟩) (hct _ fun z hz => mem_union.2 (.inl hz))
      ((leC_of_subset (by rw [← IsImg.emb_chk hkW]; exact E.subset_iff.2 h𝕋)).trans (hct _ fun z hz => mem_union.2 (.inr hz)))
      (colP_mono (fun z hz => mem_succ.2 (.inl hz)) _ hq) hqα fun n v h1 => mem_irrefl γ (opair_mem_prod.1 (opair_mem_prod.1 (colP_subset hq h1)).1).1
  obtain ⟨b, hb⟩ := h5 (k.chkEmb (genN ℙ.P))
  refine ⟨k', E₀ s', IsImg.push hK h2, (IsImg.inExt_iff hK).2 ⟨_, rfl⟩, by rw [hsW]; exact E₀.subset_iff.2 h3, h4, b, ?_⟩
  rw [show E (k.chkEmb (genN ℙ.P)) = K.chkEmb (genN ℙ.P) from IsImg.emb_chk hkW _, IsImg.ev_genN hGW] at hb
  rw [hgW, ← IsImg.emb_chk hK, ← E₀.map_ev, ← hb]

namespace RealLevels

variable {e : EndEmb N U} {i : EndEmb W U} {l : N} (h : RealLevels e i l)

include h

/-- **The sets of `W` in the extensions of `N`.** A subset of a set in `V_l` of `N` that belongs to `W` is in the extension of `N` by a filter in `W` that is generic for a forcing notion in
`V_l`. -/
theorem exists_inExt {A : N} (hA : A ∈ Vs l) {y : W} (hy : i y ⊆ e A) :
    ∃ ℚ : ForcingNotion N, ℚ.P ∈ Vs l ∧ ∃ (k : Generic ℚ) (s : W), IsImg e k (i s) ∧ InExt e (i s) (i y) := by
  obtain ⟨r, hr, h1⟩ := h.toCtblLevels.exists_yields h.sizeLt hA hy
  obtain ⟨ℚ, hQ, k, s, hk, h2⟩ := h.real r hr
  exact ⟨ℚ, hQ, k, s, hk, h1 _ k _ hk h2⟩

/-- **One step.** A filter in `W` that is generic over `N` for `Col(ω, <α)`, `α < l`, extends to a filter in `W` that is generic for some `Col(ω, <α')`, contains a given condition, and has in its
extension a given set `y` of `W`. -/
theorem exists_step [Countable N] {α β q A : N} (hα : α ∈ l) {k : Generic (levyCol α)} {s : W} (hk : IsImg e k (i s)) (hq : q ∈ colP l) (hqα : q ∩ colS α ∈ k) (hβ : β ∈ l)
    (hA : A ∈ Vs l) {y : W} (hy : i y ⊆ e A) :
    ∃ α', α' ∈ l ∧ α ⊆ α' ∧ β ∈ α' ∧ ∃ (k' : Generic (levyCol α')) (s' : W), IsImg e k' (i s') ∧ s ⊆ s' ∧ q ∈ k' ∧ InExt e (i s') (i y) := by
  have hl := h.isLim
  have hω := h.omega_mem
  have hsub : ∀ {α : N} {k : Generic (levyCol α)} {s : U}, IsImg e k s → s ⊆ e (colP α) := fun hk u hu => by
    obtain ⟨p, hp, rfl⟩ := (hk u).1 hu
    exact e.mem_iff.2 (Generic.mem_P _ hp)
  -- an extension that contains `k` and `y`
  obtain ⟨r₁, hr₁, h1⟩ := h.toCtblLevels.exists_yields h.sizeLt (colP_mem_Vs hl hω hα) (hsub hk)
  obtain ⟨r₂, hr₂, h2⟩ := h.toCtblLevels.exists_yields h.sizeLt hA hy
  obtain ⟨h3, h4⟩ := yields_jn (e := e) (i := i) hr₁ hr₂
  obtain ⟨ℙ, hℙ, G, x, hG, h5⟩ := h.real _ (jn_mem hr₁ hr₂)
  obtain ⟨γ₀, f, hγ₀, hf⟩ := exists_enum_ord hl h.sizeLt hℙ
  obtain ⟨ξ, hξ, hqξ⟩ := exists_mem_colP hl hq
  have hγ : α ∪ (γ₀ ∪ (ξ ∪ β)) ∈ l := hl.1.union_mem hα (hl.1.union_mem hγ₀ (hl.1.union_mem hξ hβ))
  have hγs := hl.2.2 _ hγ
  have hγO := hl.1.mem hγ
  have hβγ : β ∈ succ (α ∪ (γ₀ ∪ (ξ ∪ β))) := ((hl.1.mem hβ).mem_succ_iff hγO).2 fun z hz => mem_union.2 (.inr (mem_union.2 (.inr (mem_union.2 (.inr hz)))))
  -- an extension that contains this filter and an enumeration of the dense sets
  have hC := union_mem_Vs hl (power_mem_Vs hl (colP_mem_Vs hl hω hγs)) hℙ
  obtain ⟨r₃, hr₃, h6⟩ := h.toCtblLevels.exists_yields h.sizeLt hℙ (y := x) fun u hu => by
    obtain ⟨p, hp, rfl⟩ := (hG u).1 hu
    exact e.mem_iff.2 (G.mem_P hp)
  obtain ⟨r₄, c, hr₄, hc, h7⟩ := h.toCtblLevels.exists_yields_enum h.sizeLt hC
  obtain ⟨h8, h9⟩ := yields_jn (e := e) (i := i) hr₃ hr₄
  obtain ⟨ℚ, hℚ, K, t, hK, h10⟩ := h.real _ (jn_mem hr₃ hr₄)
  obtain ⟨k', s', hk', h11, h12, h13, h14⟩ := exists_absorb_ext (hl.1.mem hα) hγO (fun z hz => mem_union.2 (.inl hz)) hk hG ((h3.trans h1) _ G _ hG h5) (f := f) (fun p hp => by
      obtain ⟨v, hv, h11⟩ := hf p hp
      exact ⟨v, mem_union.2 (.inr (mem_union.2 (.inl hv))), h11⟩) (colP_mono (fun z hz => mem_union.2 (.inr (mem_union.2 (.inr (mem_union.2 (.inl hz)))))) _ hqξ) hqα hK
      ((h8.trans h6) _ K _ hK h10) ((h9.trans h7) _ K _ hK h10) fun a ha => by
        obtain ⟨n, hn, h11⟩ := hc a ha
        exact ⟨i n, i.mem_omega_iff.2 hn, by rw [← i.map_app, h11]⟩
  obtain ⟨s', rfl⟩ := h.toCtblLevels.exists_eq_of_inExt hℚ hK (colP_mem_Vs hl hω hγs) (hsub hk') h11
  exact ⟨_, hγs, fun z hz => mem_succ.2 (.inl (mem_union.2 (.inl hz))), hβγ, k', s', hk', i.subset_iff.1 h12, h13, IsImg.trans hk' h14 ((h4.trans h2) _ G _ hG h5)⟩

/-- One step for a real of `W`. -/
theorem exists_step_real [Countable N] {α β q : N} (hα : α ∈ l) {k : Generic (levyCol α)} {s : W} (hk : IsImg e k (i s)) (hq : q ∈ colP l) (hqα : q ∩ colS α ∈ k) (hβ : β ∈ l)
    {z : W} (hz : z ∈ Rl W) :
    ∃ α', α' ∈ l ∧ α ⊆ α' ∧ β ∈ α' ∧ ∃ (k' : Generic (levyCol α')) (s' : W), IsImg e k' (i s') ∧ s ⊆ s' ∧ q ∈ k' ∧ InExt e (i s') (i z) := by
  have h1 := ord_mem_Vs h.isLim h.omega_mem
  exact h.exists_step hα hk hq hqα hβ (prod_mem_Vs h.isLim h1 h1) (by rw [e.map_prod, e.map_omega, ← i.map_omega, ← i.map_prod, i.subset_iff]; exact (mem_Rl.1 hz).1)

end RealLevels

end Step

/-! ### The model with Woodin cardinals -/

namespace WoodinModel

variable {V : Type u} [L.Structure V] [IsZF V] {h : AD V} {Y l : V} (M : WoodinModel h Y l) {l' : classSub (InL M.X)}

/-- The levels of the model below `l` are smaller than `l` in the model, because `l` is a limit of Woodin cardinals. -/
theorem sizeLt_Vs (hl : IsLim l) (hl' : (l' : M.G.Ext) = M.G.chkEmb l) {α : classSub (InL M.X)} (hα : α ∈ l') : SizeLt (Vs α) l' := by
  have := M.zfc
  obtain ⟨e, he⟩ : ∃ e : EndEmb (classSub (InL M.X)) M.G.Ext, e = InL.emb M.X := ⟨_, rfl⟩
  have he' : ∀ z, e z = (z : M.G.Ext) := fun z => by rw [he]; rfl
  rw [← he'] at hl'
  obtain ⟨α₀, hα₀, h1⟩ := M.G.chkEmb.mem_map.1 (hl' ▸ e.mem_iff.2 hα : e α ∈ M.G.chkEmb l)
  obtain ⟨n, hn, h2⟩ := M.cofinal α₀ hα₀
  obtain ⟨n, hn', rfl⟩ := M.G.chkEmb.exists_omega hn
  obtain ⟨η, hη, h3, h4, h5⟩ := M.woodin n hn'
  rw [h3, ← h1, show M.G.chkEmb η = e ⟨_, h4⟩ from (he' ⟨_, h4⟩).symm, e.mem_iff] at h2
  obtain ⟨β, hβ, h6⟩ := h5.1.sizeLt_Vs h2
  have h7 : IsOrd l' := e.isOrd_iff.1 (by rw [hl']; exact M.G.chkEmb.isOrd_iff.2 hl.1)
  exact ⟨β, h7.trans hβ (e.mem_iff.1 (by rw [hl', he']; exact M.G.chkEmb.mem_iff.2 hη)), h6⟩

/-- Each real of `V` belongs to the extension of the model by a filter in `V` that is generic for a forcing notion in `V_l`. -/
theorem exists_generic_real (hl : IsLim l) (hl' : (l' : M.G.Ext) = M.G.chkEmb l) {z : V} (hz : z ∈ Rl V) :
    ∃ ℚ : ForcingNotion (classSub (InL M.X)), ℚ.P ∈ Vs l' ∧ ∃ (k : Generic ℚ) (s : V), IsImg (InL.emb M.X) k (M.G.chkEmb s) ∧ InExt (InL.emb M.X) (M.G.chkEmb s) (M.G.chkEmb z) := by
  obtain ⟨ν, ro, en, s, hν, hP, h1, h2, hs, h3, h4⟩ := M.generic z hz
  have h0 : InL M.X (M.G.chkEmb ν) := InL.ord _ (M.G.chkEmb.isOrd_iff.2 (hl.1.mem hν))
  have h5 : ∀ {a : M.G.Ext} (ha : InL M.X a), InL.emb M.X ⟨a, ha⟩ = a := fun _ => rfl
  have h7 : InL.emb M.X l' = M.G.chkEmb l := hl'
  generalize InL.emb M.X = e at h5 h7 ⊢
  have hP' : IsPoset (⟨_, h0⟩ : classSub (InL M.X)) ⟨_, h1⟩ := e.isPoset_iff.1 (by rw [h5, h5]; exact M.G.chkEmb.isPoset_iff.2 hP)
  let ℚ : ForcingNotion (classSub (InL M.X)) := ⟨⟨_, h0⟩, ⟨_, h1⟩, hP'⟩
  have h6 : e (power ℚ.P) = sep (power (M.G.chkEmb ν)) (InL M.X) := e.eq_of fun u => by
    rw [mem_sep, mem_power, ← h5 h0]
    constructor
    · rintro ⟨h6, h7⟩
      exact ⟨⟨u, h7⟩, mem_power.2 (e.subset_iff.1 (by rw [h5 h7]; exact h6)), (h5 h7).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e.subset_iff.2 (mem_power.1 hw), by rw [h5 w.2]; exact w.2⟩
  obtain ⟨k, hk⟩ := e.genIn_iff.1 (show GenIn (e ℚ.P) (e ℚ.R) (e (power ℚ.P)) (M.G.chkEmb s) by rw [h6, show e ℚ.P = _ from h5 h0, show e ℚ.R = _ from h5 h1]; exact h3)
  refine ⟨ℚ, ?_, k, s, hk, ?_⟩
  · refine ord_mem_Vs (e.isLim_iff.1 (by rw [h7]; exact M.G.chkEmb.isLim_iff.2 hl)) (e.mem_iff.1 ?_)
    rw [h7, show e ℚ.P = _ from h5 h0]; exact M.G.chkEmb.mem_iff.2 hν
  · have h8 : z = sep (prod omega omega) fun p => ∃ ξ, ξ ∈ s ∧ opair p ξ ∈ en := ext fun p => by
      have hz' := mem_Rl.1 hz
      rw [mem_sep]
      constructor
      · intro hp
        obtain ⟨n, m, hn, hm, rfl⟩ := mem_prod.1 (hz'.1 _ hp)
        exact ⟨hz'.1 _ hp, (h4 n m hn hm).1 ((hz'.opair_mem_iff hn).1 hp).symm⟩
      · rintro ⟨hp, h8⟩
        obtain ⟨n, m, hn, hm, rfl⟩ := mem_prod.1 hp
        exact (hz'.opair_mem_iff hn).2 ((h4 n m hn hm).2 h8).symm
    let j := IsImg.emb hk
    obtain ⟨en', h9⟩ : ∃ en', j (k.chkEmb en') = M.G.chkEmb en := ⟨⟨_, h2⟩, (IsImg.emb_chk hk _).trans (h5 h2)⟩
    refine (IsImg.inExt_iff hk).2 ⟨sep (prod omega omega) fun p => ∃ ξ, ξ ∈ k.gen ∧ opair p ξ ∈ k.chkEmb en', ?_⟩
    rw [h8, M.G.chkEmb.map_sep (P' := fun p => ∃ ξ, ξ ∈ M.G.chkEmb s ∧ opair p ξ ∈ M.G.chkEmb en) fun p _ => by
        rw [M.G.chkEmb.exists_mem]; simp only [← M.G.chkEmb.map_opair, M.G.chkEmb.mem_iff],
      show IsImg.emb hk _ = _ from j.map_sep (P' := fun p => ∃ ξ, ξ ∈ M.G.chkEmb s ∧ opair p ξ ∈ M.G.chkEmb en) fun p _ => by
        rw [← h9, ← IsImg.emb_gen hk, j.exists_mem]; simp only [← j.map_opair, j.mem_iff] ]
    simp only [EndEmb.map_prod, EndEmb.map_omega]

/-- The model has the properties for the construction of the symmetric collapse. -/
theorem realLevels (hl : IsLim l) (hω : omega ∈ l) (hl' : (l' : M.G.Ext) = M.G.chkEmb l) : RealLevels (InL.emb M.X) M.G.chkEmb l' :=
  ⟨M.ctblLevels hl hω hl', fun _ hα => M.sizeLt_Vs hl hl' hα, fun _ hz => M.exists_generic_real hl hl' hz⟩

end WoodinModel

end SetModel
