module

public import UltimateL.Basic.Forcing.SymmetricCollapse

/-!
# Chains of generic filters

Let `e` be an end embedding of a model `V` of ZF in a model `U`, and `l` a limit ordinal of `V`. A chain is a sequence `g ∈ U` of type `ω` of `V`-generic filters for posets in `V_l`,
such that each filter belongs to the extension by the next one, and each `V_η`, `η < l`, is countable in one of the extensions (`IsChain`).

If `l > ω` is a strong limit and the dense sets of `V` for `Col(ω, <l)` are countably many in `U`, then there is in `U` a `V`-generic filter `H` for `Col(ω, <l)` such that the sets that belong
to one of the extensions by the filters of the chain are the sets that belong to `V[H ↾ α]` for some `α < l` (`IsChain.exists_collapse`). The filter `H` can be chosen to contain a given
condition. So the reals of the chain are the reals of a symmetric collapse. The filter `H` is the union of filters `h_k` for `Col(ω, <α_k)`, and `h_{k+1}` absorbs an extension by a filter of
the chain to which `h_k` belongs (`exists_absorb_ext`).

## References

* J. R. Steel, *The derived model theorem*, Section 6.
-/

@[expose] public section

namespace SetModel

universe u

/-! ### Names for selected sets -/

section Names

variable {V : Type u} [L.Structure V] [IsZF V]

theorem mem_ev_selN {g τ u : V} : u ∈ ev g (selN τ) ↔ ∃ p, p ∈ g ∧ opair u p ∈ τ := by
  rw [selN, mem_ev_nm]
  constructor
  · rintro ⟨c, s, hs, h, rfl⟩
    obtain ⟨z, hz, h⟩ := (mem_repl).1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    obtain ⟨hz, a, b, rfl⟩ := (mem_sep).1 hz
    rw [psnd_opair] at hs
    exact ⟨b, hs, by simpa using hz⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨chk u, p, hp, (mem_repl).2 ⟨_, (mem_sep).2 ⟨h, u, p, rfl⟩, by simp⟩, by simp⟩

@[simp] theorem EndEmb.map_selN {W U : Type*} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) (τ : W) : e (selN τ) = selN (e τ) := by
  have h1 : ∀ w, w ∈ τ → ((∃ a, ∃ b, e w = opair a b) ↔ ∃ a, ∃ b, w = opair a b) := fun w _ => by
    constructor
    · rintro ⟨a, b, h⟩
      obtain ⟨y, z, h, -⟩ := e.opair_eq h
      exact ⟨y, z, h⟩
    · rintro ⟨a, b, rfl⟩; exact ⟨e a, e b, by simp⟩
  rw [selN, e.map_nm, e.map_repl (F' := fun z => opair (chk (pfst z)) (psnd z)) fun w _ => by simp,
    e.map_sep (P' := fun z => ∃ a, ∃ b, z = opair a b) h1, selN]

end Names

variable {V U : Type u} [L.Structure V] [L.Structure U]

section Ext

variable [IsZF V] [IsZF U] {e : EndEmb V U} {ℚ ℙ : ForcingNotion V}

/-! ### Sets in an extension -/

/-- The set `y` of `U` is the value of a name of `V` at `x`. -/
def InExt (e : EndEmb V U) (x y : U) : Prop := ∃ a, y = ev x (e a)

/-- The set `x` of `U` consists of the images of the conditions in the filter `k`. -/
def IsImg (e : EndEmb V U) (k : Generic ℚ) (x : U) : Prop := ∀ u, u ∈ x ↔ ∃ q, q ∈ k ∧ u = e q

namespace IsImg

variable {k : Generic ℚ} {x y z : U} (h : IsImg e k x)

include h

omit [IsZF U] in
theorem mem_iff {q : V} : e q ∈ x ↔ q ∈ k := (h _).trans ⟨fun ⟨_, h1, h2⟩ => e.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩

/-- The embedding of the generic extension in `U`. -/
noncomputable def emb : EndEmb k.Ext U := Generic.evEmb e (g := x) fun _ => h.mem_iff

theorem emb_val (a : V) : h.emb (k.val a) = ev x (e a) := Generic.evEmb_val e _ a

theorem emb_chk (a : V) : h.emb (k.chkEmb a) = e a := Generic.evEmb_chk e _ a

theorem inExt_iff : InExt e x y ↔ ∃ a, y = h.emb a := by
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨k.val a, (h.emb_val a).symm⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := k.val_surjective b
    exact ⟨a, h.emb_val a⟩

/-- An extension is closed under values of names. -/
theorem trans (h1 : InExt e x y) (h2 : InExt e y z) : InExt e x z := by
  obtain ⟨a, rfl⟩ := h.inExt_iff.1 h1
  obtain ⟨b, rfl⟩ := h2
  exact h.inExt_iff.2 ⟨ev a (k.chkEmb b), by rw [h.emb.map_ev, h.emb_chk]⟩

theorem emb_gen : h.emb k.gen = x := h.emb.eq_of fun u => by
  rw [h u]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨k.chkEmb q, k.chk_mem_gen.2 hq, (h.emb_chk q).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨q, hq, rfl⟩ := k.mem_gen.1 hw
    exact ⟨q, hq, h.emb_chk q⟩

theorem ev_genN : ev x (e (genN ℚ.P)) = x := (h.emb_val _).symm.trans h.emb_gen

/-- The restriction of the filter to a set of `V` is in the extension. -/
theorem inExt_inter (a : V) : InExt e x (x ∩ e a) := h.inExt_iff.2 ⟨k.gen ∩ k.chkEmb a, by rw [h.emb.map_inter, h.emb_gen, h.emb_chk]⟩

/-- A subset of a set `A` of `V` in the extension has a name which is a subset of `A × ℚ`. -/
theorem exists_selN {A : V} (h1 : InExt e x y) (hy : y ⊆ e A) : ∃ t, t ∈ power (prod A ℚ.P) ∧ y = ev x (selN (e t)) := by
  obtain ⟨a, rfl⟩ := h.inExt_iff.1 h1
  obtain ⟨Q, hQ, hQ'⟩ := k.exists_decides_mem a
  have hQd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  have ht : ∀ w q, opair w q ∈ sep (prod A ℚ.P) (fun w => Q (psnd w) (pfst w)) ↔ (w ∈ A ∧ q ∈ ℚ.P) ∧ Q q w := fun w q => by
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  refine ⟨sep (prod A ℚ.P) fun w => Q (psnd w) (pfst w), mem_power.2 fun w hw => ((mem_sep).1 hw).1, ext fun u => ?_⟩
  rw [mem_ev_selN]
  constructor
  · intro hu
    obtain ⟨w, hw, rfl⟩ := e.mem_map.1 (hy u hu)
    obtain ⟨q, hq, h2⟩ := (hQ' w).2 (h.emb.mem_iff.1 (by rwa [h.emb_chk]))
    exact ⟨e q, h.mem_iff.2 hq, by rw [← e.map_opair, e.mem_iff]; exact (ht w q).2 ⟨⟨hw, k.mem_P hq⟩, h2⟩⟩
  · rintro ⟨p, hp, h2⟩
    obtain ⟨w, q, h3, rfl, rfl⟩ := e.opair_mem.1 h2
    rw [← h.emb_chk, h.emb.mem_iff]
    exact (hQ' w).1 ⟨q, h.mem_iff.1 hp, ((ht w q).1 h3).2⟩

/-- A filter whose image belongs to the extension by `k`, as a set of this extension. -/
theorem pull {k' : Generic ℙ} {a : k.Ext} (h' : IsImg e k' (h.emb a)) : IsImg k.chkEmb k' a := fun u => by
  rw [← h.emb.mem_iff, h' _]
  exact exists_congr fun q => and_congr_right fun _ => by rw [← h.emb_chk, h.emb.eq_iff]

theorem push {k' : Generic ℙ} {a : k.Ext} (h' : IsImg k.chkEmb k' a) : IsImg e k' (h.emb a) := fun u => by
  rw [h.emb.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨q, hq, rfl⟩ := (h' w).1 hw
    exact ⟨q, hq, h.emb_chk q⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, (h' _).2 ⟨q, hq, rfl⟩, (h.emb_chk q).symm⟩

end IsImg

theorem inExt_selN (x : U) (t : V) : InExt e x (ev x (selN (e t))) := ⟨selN t, by rw [e.map_selN]⟩

/-! ### Chains -/

/-- The sequence `g` consists of the images of `V`-generic filters for posets in `V_l`. Each filter is given by a name and the next filter, and every `V_η`, `η ∈ l`, is the range of a
sequence of type `ω` given by a name and one of the filters. -/
structure IsChain (e : EndEmb V U) (l : V) (g : U) : Prop where
  small : ∀ n, n ∈ (omega : U) → ∃ ℚ : ForcingNotion V, ℚ.P ∈ Vs l ∧ ℚ.R ∈ Vs l ∧ ∃ k : Generic ℚ, ∀ x, x ∈ app g n ↔ ∃ q, q ∈ k ∧ x = e q
  mono : ∀ n, n ∈ (omega : U) → ∃ a, app g n = ev (app g (succ n)) (e a)
  ctbl : ∀ η, η ∈ l → ∃ n, n ∈ (omega : U) ∧ ∃ a, ∀ x, x ∈ e (Vs η) → ∃ i, i ∈ (omega : U) ∧ app (ev (app g n) (e a)) i = x

variable {l : V} {g : U}

namespace IsChain

variable (h : IsChain e l g) (hl : IsOrd l)

include h hl

/-- The names of the subsets of a set of `V` in the extensions by the filters of a chain can be taken in one set. -/
theorem exists_selN {n : U} (hn : n ∈ (omega : U)) {A : V} {y : U} (hy : InExt e (app g n) y) (hyA : y ⊆ e A) :
    ∃ t, t ∈ e (power (prod A (Vs l))) ∧ y = ev (app g n) (selN t) := by
  obtain ⟨ℚ, hℚ, -, k, hk⟩ := h.small n hn
  obtain ⟨t, ht, h1⟩ := IsImg.exists_selN hk hy hyA
  refine ⟨e t, e.mem_iff.2 (mem_power.2 fun z hz => ?_), h1⟩
  obtain ⟨a, q, ha, hq, rfl⟩ := mem_prod.1 (mem_power.1 ht z hz)
  exact opair_mem_prod.2 ⟨ha, isTrans_Vs hl _ hℚ _ hq⟩

theorem subset_Vs {n : U} (hn : n ∈ (omega : U)) : app g n ⊆ e (Vs l) := fun u hu => by
  obtain ⟨ℚ, hℚ, -, k, hk⟩ := h.small n hn
  obtain ⟨q, hq, rfl⟩ := (hk u).1 hu
  exact e.mem_iff.2 (isTrans_Vs hl _ hℚ _ (k.mem_P hq))

/-- The extensions by the filters of a chain are increasing. -/
theorem inExt {n m : U} (hn : n ∈ (omega : U)) (hm : m ∈ (omega : U)) (hnm : n ⊆ m) : InExt e (app g m) (app g n) := by
  have hr : ∀ m, m ∈ (omega : U) → InExt e (app g m) (app g m) := fun m hm => by
    obtain ⟨ℚ, -, -, k, hk⟩ := h.small m hm
    exact ⟨_, (IsImg.ev_genN hk).symm⟩
  have key : n ⊆ m → ∃ t, t ∈ e (power (prod (Vs l) (Vs l))) ∧ app g n = ev (app g m) (selN t) := by
    refine omega_induction (P := fun m => n ⊆ m → ∃ t, t ∈ e (power (prod (Vs l) (Vs l))) ∧ app g n = ev (app g m) (selN t)) (by prove_def) (fun h1 => ?_) (fun m hm ih h1 => ?_) hm
    · obtain rfl : n = ∅ := eq_empty_iff.2 fun z hz => notMem_empty z (h1 z hz)
      exact h.exists_selN hl hn (hr _ hn) (h.subset_Vs hl hn)
    · have hm' := succ_mem_omega hm
      refine h.exists_selN hl hm' ?_ (h.subset_Vs hl hn)
      rcases ((isOrd_of_mem_omega hn).subset_iff (isOrd_of_mem_omega hm')).1 h1 with h2 | rfl
      · obtain ⟨t, ht, h3⟩ := ih (((isOrd_of_mem_omega hn).mem_succ_iff (isOrd_of_mem_omega hm)).1 h2)
        obtain ⟨t, -, rfl⟩ := e.mem_map.1 ht
        obtain ⟨ℚ, -, -, k, hk⟩ := h.small _ hm'
        exact IsImg.trans hk (h.mono m hm) (h3 ▸ inExt_selN _ t)
      · exact hr _ hm'
  obtain ⟨t, ht, h1⟩ := key hnm
  obtain ⟨t, -, rfl⟩ := e.mem_map.1 ht
  exact h1 ▸ inExt_selN _ t

end IsChain

end Ext

/-! ### Density in the Levy collapse -/

section Density

variable [IsZF V] {l α q : V}

/-- A condition whose restriction to `α` is in a generic filter `k` for `Col(ω, <α)` has an extension with this property in a given dense set. -/
theorem Generic.exists_colP_ext (hl : IsOrd l) (hα : α ∈ l) (k : Generic (levyCol α)) (hq : q ∈ colP l) (hqα : q ∩ colS α ∈ k) {Q : V}
    (hQ : ∀ a, a ∈ colP l → ∃ b, b ∈ Q ∧ b ∈ colP l ∧ a ⊆ b) : ∃ b, b ∈ Q ∧ b ∈ colP l ∧ q ⊆ b ∧ b ∩ colS α ∈ k := by
  obtain ⟨a, ha, -, b, hb, hbl, hqb, rfl⟩ := k.meets_below (D := fun a => ∃ b, b ∈ Q ∧ b ∈ colP l ∧ q ⊆ b ∧ b ∩ colS α = a) (by prove_def) hqα fun a ha => by
    obtain ⟨h1, -, h2⟩ := le_colR.1 ha
    obtain ⟨b, hb, hbl, h3⟩ := hQ _ (union_mem_colP (hl.mem hα) (hl.1 α hα) h1 (Subset.refl _) hq h2)
    exact ⟨_, le_colR.2 ⟨inter_colS_mem hbl α, h1, fun z hz => mem_inter.2 ⟨h3 z (mem_union.2 (.inl hz)), colP_subset h1 hz⟩⟩, b, hb, hbl, fun z hz => h3 z (mem_union.2 (.inr hz)), rfl⟩
  exact ⟨b, hb, hbl, hqb, ha⟩

/-- Every condition of `Col(ω, <l)` has an extension that is not in `Col(ω, <α)`, `α < l`. -/
theorem exists_notMem_colP (hl : IsLim l) (hα : α ∈ l) (hq : q ∈ colP l) : ∃ b, b ∈ colP l ∧ q ⊆ b ∧ b ∉ colP α := by
  by_cases h : q ∈ colP α
  · let z : V := opair (opair (succ α) ∅) ∅
    have hz : z ∉ colS α := fun h1 => mem_irrefl α ((hl.1.mem hα).trans (mem_succ.2 (.inr rfl)) (opair_mem_prod.1 (opair_mem_prod.1 h1).1).1)
    have hm : ∀ {w}, w ∈ upair z z ↔ w = z := by simp
    have h1 : upair z z ∈ colP l := mem_colP.2 ⟨singleton_mem_fins (opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨hl.2.2 _ hα, empty_mem_omega⟩, empty_mem_lim hl⟩),
      fun x β β' h2 h3 => by rw [(opair_inj.1 (hm.1 h2)).2, (opair_inj.1 (hm.1 h3)).2], fun β n v h2 => by
        obtain ⟨h3, rfl⟩ := opair_inj.1 (hm.1 h2)
        obtain ⟨rfl, -⟩ := opair_inj.1 h3
        exact (isOrd_empty.mem_succ_iff (hl.1.mem hα)).2 fun z hz => (notMem_empty z hz).elim⟩
    refine ⟨q ∪ upair z z, union_mem_colP (hl.1.mem hα) (hl.1.1 α hα) h (Subset.refl _) h1 fun w hw => ?_, fun w hw => mem_union.2 (.inl hw), fun h2 => hz (colP_subset h2 (mem_union.2 (.inr (by simp))))⟩
    obtain ⟨h2, h3⟩ := mem_inter.1 hw
    exact (hz (hm.1 h2 ▸ h3)).elim
  · exact ⟨q, hq, Subset.refl _, h⟩

theorem colP_mem_Vs (hl : IsLim l) (hω : omega ∈ l) (hα : α ∈ l) : colP α ∈ Vs l := by
  have h1 := ord_mem_Vs hl hα
  exact isTrans_mem_Vs hl (fun p hp => mem_power.2 fun x hx => colP_subset hp hx) (power_mem_Vs hl (prod_mem_Vs hl (prod_mem_Vs hl h1 (ord_mem_Vs hl hω)) h1))

end Density

section Absorption

variable [IsZFC V] [IsZF U]

/-! ### Absorption -/

/-- **Absorption in an extension by a given filter.** Let `k` be a generic filter for `Col(ω, <α)` that belongs to the extension by the filter `G`, and let `K` be a generic filter whose extension
contains `G` and an enumeration of the sets of `V` that matter for the construction. The extension by `K` contains a generic filter for `Col(ω, <γ+1)` that extends `k`, contains a given
condition, and has `G` in its extension. -/
theorem exists_absorb_ext [Countable V] {e : EndEmb V U} {α γ q f : V} (hα : IsOrd α) (hγ : IsOrd γ) (hαγ : α ⊆ γ) {k : Generic (levyCol α)} {s x y c : U} (hk : IsImg e k s)
    {ℙ ℚ : ForcingNotion V} {G : Generic ℙ} (hG : IsImg e G x) (hxs : InExt e x s) (hf : ∀ p, p ∈ ℙ.P → ∃ v, v ∈ γ ∧ p = app f v) (hq : q ∈ colP γ) (hqα : q ∩ colS α ∈ k)
    {K : Generic ℚ} (hK : IsImg e K y) (hyx : InExt e y x) (hc : InExt e y c)
    (hc' : ∀ a, a ∈ power (colP (succ γ)) ∪ ℙ.P → ∃ n, n ∈ (omega : U) ∧ app c n = e a) :
    ∃ (k' : Generic (levyCol (succ γ))) (s' : U), IsImg e k' s' ∧ InExt e y s' ∧ s ⊆ s' ∧ q ∈ k' ∧ InExt e s' x := by
  -- the extension by `G` is an extension of `V[k]`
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

end Absorption

section ZFC

variable [IsZFC V] [IsZFC U] [Countable V] {e : EndEmb V U} {l α q : V} {g : U}

/-! ### One step -/

omit [Countable V] in
/-- A set in `V_l`, with `l` a strong limit, is enumerated along an ordinal below `l`. -/
theorem exists_enum_ord {P : V} (hl : IsLim l) (hs : ∀ α, α ∈ l → SizeLt (Vs α) l) (hP : P ∈ Vs l) : ∃ γ f : V, γ ∈ l ∧ ∀ x, x ∈ P → ∃ v, v ∈ γ ∧ x = app f v := by
  obtain ⟨γ, hγ, h1⟩ := hs _ (hl.2.2 _ ((mem_Vs hl.1).1 hP))
  obtain ⟨i, hi, hi'⟩ := (leC_of_subset (isTrans_Vs (isOrd_rk P).succ P (mem_Vs_succ_rk P))).trans h1
  obtain ⟨f, -, hf⟩ := exists_fn (R := fun v x => (∃ x, x ∈ P ∧ app i x = v) → x ∈ P ∧ app i x = v) γ fun v _ => by
    by_cases h1 : ∃ x, x ∈ P ∧ app i x = v
    · obtain ⟨x, hx⟩ := h1; exact ⟨x, fun _ => hx⟩
    · exact ⟨∅, fun h2 => (h1 h2).elim⟩
  refine ⟨γ, f, hγ, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hf _ (hi.app_mem hx) ⟨x, hx, rfl⟩
  exact ⟨_, hi.app_mem hx, (hi' _ _ h1 hx h2).symm⟩

/-- **One step.** A generic filter `k` for `Col(ω, <α)` in the extension by `g_n` extends to a generic filter for some `Col(ω, <α')` that contains a given condition, belongs to the extension by some
`g_m`, `m > n`, and has `g_n` in its extension. -/
theorem IsChain.exists_step (h : IsChain e l g) (hl : IsLim l) (hω : omega ∈ l) (hs : ∀ α, α ∈ l → SizeLt (Vs α) l) {n : U} (hn : n ∈ (omega : U)) (hα : α ∈ l)
    {k : Generic (levyCol α)} {s : U} (hk : IsImg e k s) (hsn : InExt e (app g n) s) (hq : q ∈ colP l) (hqα : q ∩ colS α ∈ k) :
    ∃ m, m ∈ (omega : U) ∧ n ∈ m ∧ ∃ α', α' ∈ l ∧ α ⊆ α' ∧ ∃ (k' : Generic (levyCol α')) (s' : U), IsImg e k' s' ∧ InExt e (app g m) s' ∧ s ⊆ s' ∧ q ∈ k' ∧
      InExt e s' (app g n) := by
  obtain ⟨ℙ, hℙ, -, G, hG⟩ := h.small n hn
  obtain ⟨γ₀, f, hγ₀, hf⟩ := exists_enum_ord hl hs hℙ
  obtain ⟨ξ, hξ, hqξ⟩ := exists_mem_colP hl hq
  have hγ := hl.1.union_mem hα (hl.1.union_mem hγ₀ hξ)
  have hγs := hl.2.2 _ hγ
  have hαγ : α ⊆ α ∪ (γ₀ ∪ ξ) := fun z hz => mem_union.2 (.inl hz)
  -- a filter of the chain whose extension enumerates the dense sets and the conditions
  obtain ⟨n₁, hn₁, a₁, ha₁⟩ := h.ctbl _ ((mem_Vs hl.1).1 (union_mem_Vs hl (power_mem_Vs hl (colP_mem_Vs hl hω hγs)) hℙ))
  have hm := isOrd_omega.union_mem hn hn₁
  have hm' := succ_mem_omega hm
  have hmO := isOrd_of_mem_omega hm
  have hnm := ((isOrd_of_mem_omega hn).mem_succ_iff hmO).2 fun z hz => mem_union.2 (.inl hz)
  have hnm₁ := ((isOrd_of_mem_omega hn₁).mem_succ_iff hmO).2 fun z hz => mem_union.2 (.inr hz)
  obtain ⟨ℚ, -, -, K, hK⟩ := h.small _ hm'
  obtain ⟨k', s', h1⟩ := exists_absorb_ext (hl.1.mem hα) (hl.1.mem hγ) hαγ hk hG hsn (f := f)
    (fun p hp => let ⟨v, hv, h1⟩ := hf p hp; ⟨v, mem_union.2 (.inr (mem_union.2 (.inl hv))), h1⟩)
    (colP_mono (fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))) _ hqξ) hqα hK (h.inExt hl.1 hn hm' (hmO.succ.1 n hnm))
    (IsImg.trans hK (h.inExt hl.1 hn₁ hm' (hmO.succ.1 _ hnm₁)) ⟨a₁, rfl⟩) fun a ha => ha₁ (e a) (e.mem_iff.2 ((mem_Vs (isOrd_rk _)).2 (rk_mem ha)))
  exact ⟨_, hm', hnm, _, hγs, fun z hz => mem_succ.2 (.inl (hαγ z hz)), k', s', h1⟩

/-! ### The collapse -/

/-- **The symmetric collapse of a chain.** Let `l > ω` be a strong limit in `V`, `g` a chain, and let the set of the subsets of `Col(ω, <l)` in `V` be countable in `U`. There is in `U` a
`V`-generic filter `H` for `Col(ω, <l)` that contains a given condition, such that the sets in the extensions of `V` by the filters of the chain are the sets in the extensions `V[H ↾ α]`,
`α < l`. -/
theorem IsChain.exists_collapse (h : IsChain e l g) (hl : IsLim l) (hω : omega ∈ l) (hs : ∀ α, α ∈ l → SizeLt (Vs α) l) (hD : e (power (colP l)) ≼ᶜ omega)
    (hq : q ∈ colP l) : ∃ (H : Generic (levyCol l)) (S : U), (∀ x, x ∈ S ↔ ∃ q, q ∈ H ∧ x = e q) ∧ q ∈ H ∧
      ∀ y, (∃ n, n ∈ (omega : U) ∧ ∃ a, y = ev (app g n) (e a)) ↔ ∃ α, α ∈ l ∧ ∃ a, y = ev (S ∩ e (colP α)) (e a) := by
  have hlO := hl.1
  have h0l : ∅ ∈ l := empty_mem_lim hl
  -- the states of the construction
  let T : U := sep (prod omega (prod (e l) (prod (power (e (colP l))) (e (colP l))))) fun z =>
    GenIn (app (e (lam l colP)) (pfst (psnd z))) (app (e (lam l colR)) (pfst (psnd z))) (app (e (lam l fun α => power (colP α))) (pfst (psnd z))) (pfst (psnd (psnd z))) ∧
      psnd (psnd (psnd z)) ∩ colS (pfst (psnd z)) ∈ pfst (psnd (psnd z)) ∧
      ∃ t, t ∈ e (power (prod (colP l) (Vs l))) ∧ pfst (psnd (psnd z)) = ev (app g (pfst z)) (selN t)
  have key : ∀ {α s}, α ∈ l → (GenIn (app (e (lam l colP)) (e α)) (app (e (lam l colR)) (e α)) (app (e (lam l fun α => power (colP α))) (e α)) s ↔
      ∃ k : Generic (levyCol α), IsImg e k s) := fun {α s} hα => by
    rw [← e.map_app, ← e.map_app, ← e.map_app, app_lam hα, app_lam hα, app_lam hα]
    exact e.genIn_iff (ℚ := levyCol α)
  have hT : ∀ {z}, z ∈ T ↔ ∃ n α s q, z = opair n (opair (e α) (opair s (e q))) ∧ n ∈ (omega : U) ∧ α ∈ l ∧ q ∈ colP l ∧ InExt e (app g n) s ∧
      ∃ k : Generic (levyCol α), IsImg e k s ∧ q ∩ colS α ∈ k := fun {z} => by
    rw [show z ∈ T ↔ _ from mem_sep]
    constructor
    · rintro ⟨h1, h2, h3, t, ht, h4⟩
      obtain ⟨n, w, hn, hw, rfl⟩ := mem_prod.1 h1
      obtain ⟨α', w, hα, hw', rfl⟩ := mem_prod.1 hw
      obtain ⟨s, q', -, hq, rfl⟩ := mem_prod.1 hw'
      obtain ⟨α, hα', rfl⟩ := e.mem_map.1 hα
      obtain ⟨q, hq', rfl⟩ := e.mem_map.1 hq
      obtain ⟨t, -, rfl⟩ := e.mem_map.1 ht
      simp only [pfst_opair, psnd_opair] at h2 h3 h4
      obtain ⟨k, hk⟩ := (key hα').1 h2
      refine ⟨n, α, s, q, rfl, hn, hα', hq', h4 ▸ inExt_selN _ t, k, hk, ?_⟩
      rwa [← e.map_colS, ← e.map_inter, IsImg.mem_iff hk] at h3
    · rintro ⟨n, α, s, q, rfl, hn, hα, hq, h1, k, hk, h2⟩
      have hsC : s ⊆ e (colP l) := fun x hx => by
        obtain ⟨p, hp, rfl⟩ := (hk x).1 hx
        exact e.mem_iff.2 (colP_mono (hlO.1 α hα) _ (k.mem_P hp))
      simp only [pfst_opair, psnd_opair]
      refine ⟨opair_mem_prod.2 ⟨hn, opair_mem_prod.2 ⟨e.mem_iff.2 hα, opair_mem_prod.2 ⟨mem_power.2 hsC, e.mem_iff.2 hq⟩⟩⟩, (key hα).2 ⟨k, hk⟩, ?_, h.exists_selN hlO hn h1 hsC⟩
      rw [← e.map_colS, ← e.map_inter, IsImg.mem_iff hk]; exact h2
  obtain ⟨d, -, hd', hd⟩ := exists_enum_omega (e ∅) hD
  -- the first state
  have h0 : ∅ ∈ (omega : U) := empty_mem_omega
  obtain ⟨k₀, hk₀⟩ := exists_generic (levyCol (∅ : V)) (empty_mem_colP ∅)
  have hc0 : ∀ q, q ∈ colP (∅ : V) → q = ∅ := fun _ hq => eq_empty_of_mem_colP hq
  have hk₀' : IsImg e k₀ (e (colP ∅)) := fun x => by
    rw [e.mem_map]
    exact ⟨fun ⟨q, hq, h2⟩ => ⟨q, hc0 q hq ▸ hk₀, h2⟩, fun ⟨q, hq, h2⟩ => ⟨q, k₀.mem_P hq, h2⟩⟩
  obtain ⟨F, hF, hF0, hFs⟩ := exists_dc (S := T) (s₀ := opair ∅ (opair (e ∅) (opair (e (colP ∅)) (e q)))) (R := fun i x y =>
      pfst x ∈ pfst y ∧ pfst (psnd x) ⊆ pfst (psnd y) ∧ pfst (psnd (psnd x)) ⊆ pfst (psnd (psnd y)) ∧ psnd (psnd (psnd x)) ⊆ psnd (psnd (psnd y)) ∧
      psnd (psnd (psnd y)) ∈ pfst (psnd (psnd y)) ∧ (∃ t, t ∈ e (power (prod (Vs l) (colP l))) ∧ app g (pfst x) = ev (pfst (psnd (psnd y))) (selN t)) ∧
      ((∀ a, a ∈ e (colP l) → ∃ b, b ∈ app d i ∧ b ∈ e (colP l) ∧ a ⊆ b) → psnd (psnd (psnd y)) ∈ app d i)) (by prove_def)
    (hT.2 ⟨∅, ∅, _, q, rfl, h0, h0l, hq, ⟨chk (colP ∅), by simp⟩, k₀, hk₀', by rw [hc0 _ (inter_colS_mem hq ∅)]; exact hk₀⟩) fun i hi x hx => by
      obtain ⟨n, α, s, q, rfl, hn, hα, hq, h1, k, hk, h2⟩ := hT.1 hx
      obtain ⟨b, hbl, hqb, hbk, hbd⟩ : ∃ b, b ∈ colP l ∧ q ⊆ b ∧ b ∩ colS α ∈ k ∧ ((∀ a, a ∈ e (colP l) → ∃ b, b ∈ app d i ∧ b ∈ e (colP l) ∧ a ⊆ b) → e b ∈ app d i) := by
        obtain ⟨Q, hQ⟩ : ∃ Q, app d i = e Q := by
          rcases hd' i hi with h4 | h4
          · obtain ⟨Q, -, h5⟩ := e.mem_map.1 h4; exact ⟨Q, h5⟩
          · exact ⟨_, h4⟩
        by_cases h3 : ∀ a, a ∈ e (colP l) → ∃ b, b ∈ app d i ∧ b ∈ e (colP l) ∧ a ⊆ b
        · obtain ⟨b, hb, h4, h5, h6⟩ := k.exists_colP_ext hlO hα hq h2 (Q := Q) fun a ha => by
            obtain ⟨b, hb, hb', hab⟩ := h3 (e a) (e.mem_iff.2 ha)
            obtain ⟨b, hbl, rfl⟩ := e.mem_map.1 hb'
            exact ⟨b, e.mem_iff.1 (hQ ▸ hb), hbl, e.subset_iff.1 hab⟩
          exact ⟨b, h4, h5, h6, fun _ => by rw [hQ]; exact e.mem_iff.2 hb⟩
        · exact ⟨q, hq, Subset.refl _, h2, fun h4 => (h3 h4).elim⟩
      obtain ⟨m, hm, hnm, β, hβ, hαβ, k', s', h3, h4, h5, h6, h7⟩ := h.exists_step hl hω hs hn hα hk h1 hbl hbk
      refine ⟨_, hT.2 ⟨m, β, s', b, rfl, hm, hβ, hbl, h4, k', h3, k'.up h6 (le_colR.2 ⟨k'.mem_P h6, inter_colS_mem hbl β, fun z hz => (mem_inter.1 hz).1⟩)⟩, ?_⟩
      simp only [pfst_opair, psnd_opair]
      refine ⟨hnm, e.subset_iff.2 hαβ, h5, e.subset_iff.2 hqb, (IsImg.mem_iff h3).2 h6, ?_, hbd⟩
      obtain ⟨t, ht, h8⟩ := IsImg.exists_selN h3 h7 (h.subset_Vs hlO hn)
      refine ⟨e t, e.mem_iff.2 (mem_power.2 fun z hz => ?_), h8⟩
      obtain ⟨u, p, hu, hp, rfl⟩ := mem_prod.1 (mem_power.1 ht z hz)
      exact opair_mem_prod.2 ⟨hu, colP_mono (hlO.1 β hβ) _ hp⟩
  let nF : U → U := fun i => pfst (app F i)
  let aF : U → U := fun i => pfst (psnd (app F i))
  let sF : U → U := fun i => pfst (psnd (psnd (app F i)))
  let qF : U → U := fun i => psnd (psnd (psnd (app F i)))
  have hFi : ∀ i, i ∈ (omega : U) → nF i ∈ (omega : U) ∧ InExt e (app g (nF i)) (sF i) ∧ (∃ q, q ∈ colP l ∧ qF i = e q) ∧
      ∃ α, α ∈ l ∧ aF i = e α ∧ ∃ k : Generic (levyCol α), IsImg e k (sF i) := fun i hi => by
    obtain ⟨n, α, s, q, h1, hn, hα, hq, h2, k, hk, -⟩ := hT.1 (hF.app_mem hi)
    simp only [nF, aF, sF, qF, h1, pfst_opair, psnd_opair]
    exact ⟨hn, h2, ⟨q, hq, rfl⟩, α, hα, rfl, k, hk⟩
  have hmono : ∀ j, j ∈ (omega : U) → ∀ i, i ∈ succ j → aF i ⊆ aF j ∧ sF i ⊆ sF j := fun j hj => by
    refine omega_induction (P := fun j => ∀ i, i ∈ succ j → aF i ⊆ aF j ∧ sF i ⊆ sF j) (by prove_def) (fun i hi => ?_) (fun j hj ih i hi => ?_) hj
    · rcases mem_succ.1 hi with hi | rfl
      · exact (notMem_empty _ hi).elim
      · exact ⟨Subset.refl _, Subset.refl _⟩
    · rcases mem_succ.1 hi with hi | rfl
      · obtain ⟨-, h1, h2, -⟩ := hFs j hj
        obtain ⟨h3, h4⟩ := ih i hi
        exact ⟨fun z hz => h1 z (h3 z hz), fun z hz => h2 z (h4 z hz)⟩
      · exact ⟨Subset.refl _, Subset.refl _⟩
  have hnF : ∀ i, i ∈ (omega : U) → i ⊆ nF i := fun i hi => by
    refine omega_induction (P := fun i => i ⊆ nF i) (by prove_def) (fun z hz => (notMem_empty z hz).elim) (fun j hj ih z hz => ?_) hi
    have hO := isOrd_of_mem_omega (hFi _ (succ_mem_omega hj)).1
    rcases mem_succ.1 hz with hz | rfl
    · exact hO.trans (ih z hz) (hFs j hj).1
    · exact (isOrd_of_mem_omega hj).mem_of_subset_of_mem hO ih (hFs _ hj).1
  -- the union of the filters
  let H : Generic (levyCol l) := {
    carrier := {p | ∃ i, i ∈ (omega : U) ∧ e p ∈ sF i}
    mem_P := by
      rintro p ⟨i, hi, hp⟩
      obtain ⟨-, -, -, α, hα, -, k, hk⟩ := hFi i hi
      exact colP_mono (hlO.1 α hα) _ (k.mem_P ((IsImg.mem_iff hk).1 hp))
    up := by
      rintro p r ⟨i, hi, hp⟩ hpr
      obtain ⟨-, -, -, α, hα, -, k, hk⟩ := hFi i hi
      have hp' := (IsImg.mem_iff hk).1 hp
      obtain ⟨-, hr, h2⟩ := le_colR.1 hpr
      have hr' : r ∈ colP α := by
        have := inter_colS_mem hr α
        rwa [show r ∩ colS α = r from ext fun z => ⟨fun hz => (mem_inter.1 hz).1, fun hz => mem_inter.2 ⟨hz, colP_subset (k.mem_P hp') (h2 z hz)⟩⟩] at this
      exact ⟨i, hi, (IsImg.mem_iff hk).2 (k.up hp' (le_colR.2 ⟨k.mem_P hp', hr', h2⟩))⟩
    dir := by
      rintro p r ⟨i, hi, hp⟩ ⟨j, hj, hr⟩
      have hm := isOrd_omega.union_mem hi hj
      have hmO := isOrd_of_mem_omega hm
      have h1 := (hmono _ hm i (((isOrd_of_mem_omega hi).mem_succ_iff hmO).2 fun z hz => mem_union.2 (.inl hz))).2 _ hp
      have h2 := (hmono _ hm j (((isOrd_of_mem_omega hj).mem_succ_iff hmO).2 fun z hz => mem_union.2 (.inr hz))).2 _ hr
      obtain ⟨-, -, -, α, hα, -, k, hk⟩ := hFi _ hm
      have hp' := (IsImg.mem_iff hk).1 h1
      have hr' := (IsImg.mem_iff hk).1 h2
      obtain ⟨t, ht, h7, h8⟩ := k.dir hp' hr'
      have hm' := colP_mono (hlO.1 α hα)
      exact ⟨t, ⟨_, hm, (IsImg.mem_iff hk).2 ht⟩, le_colR.2 ⟨hm' _ (k.mem_P ht), hm' _ (k.mem_P hp'), (le_colR.1 h7).2.2⟩,
        le_colR.2 ⟨hm' _ (k.mem_P ht), hm' _ (k.mem_P hr'), (le_colR.1 h8).2.2⟩⟩
    meets := fun D hD => by
      have hDm : ∀ x, x ∈ sep (colP l) (fun x => x ∈ D) ↔ x ∈ colP l ∧ x ∈ D := fun x => mem_sep
      obtain ⟨i, hi, h1⟩ := hd (e (sep (colP l) fun x => x ∈ D)) (e.mem_iff.2 (mem_power.2 fun z hz => ((hDm z).1 hz).1))
      obtain ⟨-, -, -, -, h2, -, h3⟩ := hFs i hi
      have h4 := h3 fun a ha => by
        obtain ⟨a, ha', rfl⟩ := e.mem_map.1 ha
        obtain ⟨b, hb, h5⟩ := hD a ha'
        obtain ⟨hb', -, h6⟩ := le_colR.1 h5
        exact ⟨e b, by rw [h1]; exact e.mem_iff.2 ((hDm b).2 ⟨hb', hb⟩), e.mem_iff.2 hb', e.subset_iff.2 h6⟩
      obtain ⟨-, -, ⟨b, -, hb⟩, -⟩ := hFi _ (succ_mem_omega hi)
      change qF (succ i) ∈ _ at h4
      change qF (succ i) ∈ sF (succ i) at h2
      rw [h1, hb, e.mem_iff] at h4
      rw [hb] at h2
      exact ⟨b, ((hDm b).1 h4).2, _, succ_mem_omega hi, h2⟩ }
  have hHm : ∀ p, p ∈ H ↔ ∃ i, i ∈ (omega : U) ∧ e p ∈ sF i := fun p => Iff.rfl
  have hS : ∀ x, x ∈ bigU omega sF ↔ ∃ q, q ∈ H ∧ x = e q := fun x => by
    rw [mem_bigU (by prove_def)]
    constructor
    · rintro ⟨i, hi, hx⟩
      obtain ⟨-, -, -, α, hα, -, k, hk⟩ := hFi i hi
      obtain ⟨p, hp, rfl⟩ := (hk x).1 hx
      exact ⟨p, ⟨i, hi, hx⟩, rfl⟩
    · rintro ⟨p, ⟨i, hi, hp⟩, rfl⟩; exact ⟨i, hi, hp⟩
  -- the restrictions of the union
  have hres : ∀ {i α β}, i ∈ (omega : U) → aF i = e α → β ⊆ α → bigU omega sF ∩ e (colP β) = sF i ∩ e (colP β) := fun {i α β} hi ha hβ => ext fun x => by
    rw [mem_inter, mem_inter]
    refine and_congr_left fun hx => ⟨fun h1 => ?_, fun h1 => (mem_bigU (by prove_def)).2 ⟨i, hi, h1⟩⟩
    obtain ⟨p, hp, rfl⟩ := (hS x).1 h1
    obtain ⟨-, -, -, α', hα, h2, k, hk⟩ := hFi i hi
    obtain rfl := e.eq_iff.1 (ha.symm.trans h2)
    exact (IsImg.mem_iff hk).2 (k.mem_of_subset H (fun a ha => ⟨i, hi, (IsImg.mem_iff hk).2 ha⟩) (colP_mono hβ _ (e.mem_iff.1 hx)) hp)
  -- the lengths are cofinal in `l`
  have hcof : ∀ α, α ∈ l → ∃ i, i ∈ (omega : U) ∧ e α ⊆ aF i := fun α hα => by
    have hDm : ∀ x, x ∈ sep (colP l) (fun x => x ∉ colP α) ↔ x ∈ colP l ∧ x ∉ colP α := fun x => mem_sep
    obtain ⟨i, hi, h1⟩ := hd (e (sep (colP l) fun x => x ∉ colP α)) (e.mem_iff.2 (mem_power.2 fun z hz => ((hDm z).1 hz).1))
    obtain ⟨-, -, -, -, h2, -, h3⟩ := hFs i hi
    have h4 := h3 fun a ha => by
      obtain ⟨a, ha', rfl⟩ := e.mem_map.1 ha
      obtain ⟨b, hb, h5, h6⟩ := exists_notMem_colP hl hα ha'
      exact ⟨e b, by rw [h1]; exact e.mem_iff.2 ((hDm b).2 ⟨hb, h6⟩), e.mem_iff.2 hb, e.subset_iff.2 h5⟩
    obtain ⟨-, -, ⟨b, -, hb⟩, β, hβ, h5, k, hk⟩ := hFi _ (succ_mem_omega hi)
    change qF (succ i) ∈ _ at h4
    change qF (succ i) ∈ sF (succ i) at h2
    rw [h1, hb, e.mem_iff] at h4
    rw [hb, IsImg.mem_iff hk] at h2
    refine ⟨_, succ_mem_omega hi, h5 ▸ e.subset_iff.2 ?_⟩
    rcases (hlO.mem hα).mem_or_subset (hlO.mem hβ) with h6 | h6
    · exact (hlO.mem hβ).1 α h6
    · exact (((hDm b).1 h4).2 (colP_mono h6 _ (k.mem_P h2))).elim
  refine ⟨H, bigU omega sF, hS, ?_, fun y => ⟨?_, ?_⟩⟩
  · -- the given condition
    obtain ⟨-, -, -, h1, h2, -⟩ := hFs ∅ h0
    obtain ⟨-, -, ⟨b, hb', hb⟩, -⟩ := hFi _ (succ_mem_omega h0)
    change qF (succ ∅) ∈ sF (succ ∅) at h2
    change _ ⊆ qF (succ ∅) at h1
    rw [hF0] at h1
    simp only [psnd_opair] at h1
    rw [hb, e.subset_iff] at h1
    exact H.up (p := b) ⟨_, succ_mem_omega h0, hb ▸ h2⟩ (le_colR.2 ⟨hb', hq, h1⟩)
  · -- a set in the extension by `g_n`
    rintro ⟨n, hn, hy⟩
    have hn' := succ_mem_omega hn
    obtain ⟨hm, -⟩ := hFi n hn
    obtain ⟨-, -, -, α, hα, h1, k, hk⟩ := hFi _ hn'
    obtain ⟨-, -, -, -, -, ⟨t, ht, h2⟩, -⟩ := hFs n hn
    obtain ⟨t, -, rfl⟩ := e.mem_map.1 ht
    have h3 : InExt e (sF (succ n)) (app g (nF n)) := h2 ▸ inExt_selN _ t
    obtain ⟨ℚ, -, -, K, hK⟩ := h.small _ hm
    have h4 : bigU omega sF ∩ e (colP α) = sF (succ n) := (hres hn' h1 (Subset.refl _)).trans (ext fun x => by
      rw [mem_inter]
      refine and_iff_left_of_imp fun hx => ?_
      obtain ⟨p, hp, rfl⟩ := (hk x).1 hx
      exact e.mem_iff.2 (k.mem_P hp))
    exact ⟨α, hα, by rw [h4]; exact IsImg.trans hk h3 (IsImg.trans hK (h.inExt hlO hn hm (hnF n hn)) hy)⟩
  · -- a set in the extension by a restriction
    rintro ⟨α, hα, hy⟩
    obtain ⟨i, hi, h1⟩ := hcof α hα
    obtain ⟨hm, h2, -, β, hβ, h3, k, hk⟩ := hFi i hi
    rw [h3, e.subset_iff] at h1
    rw [hres hi h3 h1] at hy
    obtain ⟨ℚ, -, -, K, hK⟩ := h.small _ hm
    exact ⟨_, hm, IsImg.trans hK (IsImg.trans hK h2 (IsImg.inExt_inter hk _)) hy⟩

end ZFC

end SetModel
