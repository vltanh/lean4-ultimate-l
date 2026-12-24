module

public import UltimateL.Basic.Forcing.SymmetricCollapse
public import UltimateL.Basic.SetTheory.WoodinLimit
public import UltimateL.Basic.StationaryTower.WellFounded
public import UltimateL.Basic.UniversallyBaire.OfTrees

/-!
# Universally Baire sets and the Levy collapse

A forcing notion `ℙ` with fewer than `κ` conditions is absorbed by `Col(ω, <κ)`: each generic extension by `ℙ` is contained in one by `Col(ω, <κ)`
(`Generic.exists_absorbing`). So trees that complement each other in the extensions by `Col(ω, <κ)` do so in the extensions by `ℙ` (`IsCompl.of_levyCol`). Both statements assume a proper class
of Woodin cardinals, because the proof takes the larger extension from a stationary tower.

Let `δ` be supercompact, and let there be a proper class of Woodin cardinals. If a set of reals is not universally Baire, then for some inaccessible `κ < δ` its preimage in one of the spaces
of filters on `Col(ω, <κ)` does not have the property of Baire (`IsSupercompact.exists_failBP`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

open NameSpace

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {ℙ : ForcingNotion V} {κ : V}

/-! ### Reflection below a supercompact cardinal -/

section Reflect

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {e : EndEmb W U}

@[simp] theorem EndEmb.map_colR (e : EndEmb W U) (δ : W) : e (colR δ) = colR (e δ) := by
  rw [colR, e.map_sep (P' := fun z => ∃ q p, z = opair q p ∧ p ⊆ q) fun w _ => ?_, colR]
  · simp
  · constructor
    · rintro ⟨q, p, h1, h2⟩
      obtain ⟨q, p, rfl, rfl, rfl⟩ := e.opair_eq h1
      exact ⟨q, p, rfl, e.subset_iff.1 h2⟩
    · rintro ⟨q, p, rfl, h⟩
      exact ⟨e q, e p, e.map_opair _ _, e.subset_iff.2 h⟩

@[simp] theorem EndEmb.map_rdn (e : EndEmb W U) (τ g : W) : e (rdn τ g) = rdn (e τ) (e g) := by
  rw [rdn, e.map_sep (P' := fun z => ∃ q, q ∈ e g ∧ opair q z ∈ e τ) fun w _ => ?_, rdn]
  · simp
  · rw [e.exists_mem]; exact exists_congr fun q => and_congr_right fun _ => by rw [← e.map_opair, e.mem_iff]

theorem EndEmb.isFilt_iff (e : EndEmb W U) {P R g : W} : IsFilt (e P) (e R) (e g) ↔ IsFilt P R g := by
  constructor
  · rintro ⟨h1, ⟨p, hp⟩, h3, h4⟩
    obtain ⟨p, hp₀, rfl⟩ := e.mem_map.1 hp
    refine ⟨e.subset_iff.1 h1, ⟨p, hp₀⟩, fun a b ha hab => e.mem_iff.1 (h3 _ _ (e.mem_iff.2 ha) (e.le_iff.2 hab)), fun a b ha hb => ?_⟩
    obtain ⟨r, hr, h5, h6⟩ := h4 _ _ (e.mem_iff.2 ha) (e.mem_iff.2 hb)
    obtain ⟨r, hr₀, rfl⟩ := e.mem_map.1 hr
    exact ⟨r, hr₀, e.le_iff.1 h5, e.le_iff.1 h6⟩
  · rintro ⟨h1, ⟨p, hp⟩, h3, h4⟩
    refine ⟨e.subset_iff.2 h1, ⟨e p, e.mem_iff.2 hp⟩, fun a b ha hab => ?_, fun a b ha hb => ?_⟩
    · obtain ⟨a, ha₀, rfl⟩ := e.mem_map.1 ha
      obtain ⟨b, -, rfl⟩ := e.mem_map.1 hab.2.1
      exact e.mem_iff.2 (h3 _ _ ha₀ (e.le_iff.1 hab))
    · obtain ⟨a, ha₀, rfl⟩ := e.mem_map.1 ha
      obtain ⟨b, hb₀, rfl⟩ := e.mem_map.1 hb
      obtain ⟨r, hr, h5, h6⟩ := h4 _ _ ha₀ hb₀
      exact ⟨e r, e.mem_iff.2 hr, e.le_iff.2 h5, e.le_iff.2 h6⟩

theorem EndEmb.coh (e : EndEmb W U) {P R τ : W} (h : Coh P R τ) : Coh (e P) (e R) (e τ) := by
  refine ⟨by rw [← e.map_omega, ← e.map_prod, ← e.map_prod, e.subset_iff]; exact h.1, fun r q q' k m m' h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, z, h5, rfl, hz⟩ := e.opair_mem.1 h3
  obtain ⟨k, m, rfl, rfl, rfl⟩ := e.opair_eq hz.symm
  obtain ⟨q', z', h6, rfl, hz'⟩ := e.opair_mem.1 h4
  obtain ⟨k', m', rfl, h7, rfl⟩ := e.opair_eq hz'.symm
  obtain ⟨r, -, rfl⟩ := e.mem_map.1 h1.1
  exact congrArg e (h.2 r q q' k m m' (e.le_iff.1 h1) (e.le_iff.1 h2) h5 (e.eq_iff.1 h7 ▸ h6))

theorem EndEmb.Full.map_spc (he : e.Full) (P R τ : W) : e (spc P R τ) = spc (e P) (e R) (e τ) := by
  rw [spc, e.map_sep (P' := fun g => IsFilt (e P) (e R) g ∧ IsFunc (rdn (e τ) g) omega omega) (fun w _ => by
    rw [e.isFilt_iff, ← e.map_rdn, e.isReal_iff]) (by unfold IsFilt; prove_def) (by unfold IsFilt; prove_def), he.map_power, spc]

/-- Witnesses for the property of Baire in the larger model give witnesses in the smaller one. -/
theorem EndEmb.Full.witBP (he : e.Full) {P R τ A : W} {S N : U} (h : WitBP (e P) (e R) (e τ) (e A) S N) : ∃ S N, WitBP P R τ A S N := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := mem_opn.1 h1
  have hs := he.map_spc P R τ
  have hm : ∀ {g}, e g ∈ spc (e P) (e R) (e τ) ↔ g ∈ spc P R τ := fun {g} => by rw [← hs, e.mem_iff]
  obtain ⟨S, rfl⟩ := he (spc P R τ) S (hs ▸ h4)
  let Z : U := sep (prod omega (spc (e P) (e R) (e τ))) fun z => psnd z ∈ app N (pfst z)
  obtain ⟨Z₀, hZ₀⟩ := he (prod omega (spc P R τ)) Z (by rw [e.map_prod, e.map_omega, hs]; exact fun z hz => ((mem_sep).1 hz).1)
  let N₀ : W := lam omega fun k => sep (spc P R τ) fun g => opair k g ∈ Z₀
  have hN₀ : ∀ {k g}, k ∈ (omega : W) → g ∈ spc P R τ → (g ∈ app N₀ k ↔ e g ∈ app N (e k)) := fun {k g} hk hg => by
    rw [show app N₀ k = _ from app_lam hk, mem_sep, and_iff_right hg, ← e.mem_iff, ← hZ₀, e.map_opair, show opair (e k) (e g) ∈ Z ↔ _ from mem_sep, opair_mem_prod,
      pfst_opair, psnd_opair]
    exact and_iff_right ⟨e.mem_omega_iff.2 hk, hm.2 hg⟩
  refine ⟨S, N₀, mem_opn.2 ⟨e.subset_iff.1 (hs ▸ h4), fun g hg => ?_⟩, fun k hk q hq => ?_, fun g hg h6 => ?_⟩
  · obtain ⟨q, hq, h6⟩ := h5 _ (e.mem_iff.2 hg)
    obtain ⟨q, hq₀, rfl⟩ := e.mem_map.1 hq
    exact ⟨q, hq₀, fun h hh hqh => e.mem_iff.1 (h6 _ (hm.2 hh) (e.mem_iff.2 hqh))⟩
  · obtain ⟨r, hr, h6⟩ := h2 _ (e.mem_omega_iff.2 hk) _ (e.mem_iff.2 hq)
    obtain ⟨r, -, rfl⟩ := e.mem_map.1 hr.1
    exact ⟨r, e.le_iff.1 hr, fun h hh hrh hhN => h6 _ (hm.2 hh) (e.mem_iff.2 hrh) ((hN₀ hk hh).1 hhN)⟩
  · have h7 := h3 _ (hm.2 hg) fun k' hk' => by
      obtain ⟨k, hk, rfl⟩ := e.exists_omega hk'
      exact fun h => h6 k hk ((hN₀ hk hg).2 h)
    rwa [← e.map_rdn, e.mem_iff, e.mem_iff] at h7

end Reflect

/-- The cardinal `κ` is inaccessible, and the name `τ` witnesses that the preimage of `B` in the filters on `Col(ω, <κ)` does not have the property of Baire. -/
def FailBP (κ τ B : V) : Prop := IsInacc κ ∧ Coh (colP κ) (colR κ) τ ∧ ¬ ∃ S N, WitBP (colP κ) (colR κ) τ B S N

section Uniform

variable {n : ℕ} {f g h k l m : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.colP (hf : UT f) : UT fun A c => colP (f A c) := by unfold SetModel.colP; prove_up

@[defnu] protected theorem UT.colR (hf : UT f) : UT fun A c => colR (f A c) := by unfold SetModel.colR; prove_up

@[defnu] protected theorem UT.rdn (hf : UT f) (hg : UT g) : UT fun A c => rdn (f A c) (g A c) := by unfold SetModel.NameSpace.rdn; prove_up

@[defnu] protected theorem UT.spc (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => spc (f A c) (g A c) (h A c) := by
  unfold SetModel.NameSpace.spc IsFilt; prove_up

@[defnu] protected theorem UT.opn (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => opn (f A c) (g A c) (h A c) := by
  unfold SetModel.NameSpace.opn; prove_up

@[defnu] protected theorem UP.witBP (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) (hl : UT l) (hm : UT m) :
    UP fun A c => WitBP (f A c) (g A c) (h A c) (k A c) (l A c) (m A c) := by unfold SetModel.NameSpace.WitBP Avoid; prove_up

@[defnu] protected theorem UP.failBP (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => FailBP (f A c) (g A c) (h A c) := by
  unfold SetModel.FailBP Coh; prove_up

end Uniform

theorem UP.exists_failBP : UP.{u} fun _ (c : Fin 2 → _) => ∃ κ τ, κ ∈ c 0 ∧ FailBP κ τ (c 1) := by prove_up

theorem UP.exists_failBP' : UP.{u} fun _ (c : Fin 1 → _) => ∃ κ τ, FailBP κ τ (c 0) := by prove_up

end ZF

section ZFC

variable [IsZFC V] {ℙ : ForcingNotion V} {κ : V}

/-- **Absorption.** Let there be a proper class of Woodin cardinals. An extension by a forcing notion with fewer than `κ` conditions is contained in an extension by `Col(ω, <κ)`. -/
theorem Generic.exists_absorbing [Countable V] (hW : ManyWoodin V) (G : Generic ℙ) (hκ : IsOrd κ) (hP : SizeLt ℙ.P κ) :
    ∃ (U : Type u) (_ : L.Structure U) (_ : IsZFC U) (e : EndEmb G.Ext U) (H : Generic (levyCol κ)) (E : EndEmb H.Ext U),
      (∀ x, E (H.chkEmb x) = e (G.chkEmb x)) ∧ ∀ y, ∃ y', E y' = e y := by
  -- a Woodin cardinal above everything
  let D : V := ℙ.P ∪ (ℙ.R ∪ power (colP κ))
  obtain ⟨δ, hδ, hδW⟩ := hW (rk D) (isOrd_rk _)
  have hl : IsLim δ := hδW.1.1.1
  have hD : D ∈ Vs δ := (mem_Vs hl.1).2 hδ
  have hPδ : ℙ.P ∈ Vs δ := isTrans_mem_Vs hl (fun z hz => mem_union.2 (.inl hz)) hD
  have hRδ : ℙ.R ∈ Vs δ := isTrans_mem_Vs hl (fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))) hD
  have hCδ : power (colP κ) ∈ Vs δ := isTrans_mem_Vs hl (fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))) hD
  have hδG := G.hasStrongEmb_chk hδW.hasStrongEmb hPδ hRδ
  have hlG : IsLim (G.chkEmb δ) := hδG.1.1.1
  obtain ⟨J, -⟩ := exists_generic (towerQ (G.chkEmb δ) hlG) (towerQ (G.chkEmb δ) hlG).isPoset.1.choose_spec
  have hc : ∀ {S : V}, S ∈ Vs δ → J.chkEmb (G.chkEmb S) ≼ᶜ omega := fun hS => J.chk_leC_omega hδG ((G.chkEmb.mem_Vs_iff hl.1).2 hS)
  let e : EndEmb V J.Ext := J.chkEmb.comp G.chkEmb
  -- the trivial filter
  obtain ⟨h, hh⟩ := exists_generic (levyCol (∅ : V)) (empty_mem_colP ∅)
  have h1 : ∀ q, q ∈ h ↔ q ∈ colP (∅ : V) := fun q => ⟨h.mem_P, fun hq => eq_empty_of_mem_colP hq ▸ hh⟩
  obtain ⟨𝕋, h𝕋, G', hG'⟩ := G.exists_quotient h (s := G.chkEmb (colP ∅)) fun x => by
    rw [G.chkEmb.mem_map]; exact exists_congr fun q => by rw [h1]
  let hs : J.Ext := e (colP ∅)
  have hhs : ∀ x, x ∈ hs ↔ ∃ q, q ∈ h ∧ x = e q := fun x => by rw [show x ∈ hs ↔ _ from e.mem_map]; exact exists_congr fun q => by rw [h1]
  have hhs1 : ∀ q, e q ∈ hs ↔ q ∈ h := fun q => (hhs _).trans ⟨fun ⟨q', h1, h2⟩ => e.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
  let E₀ : EndEmb h.Ext J.Ext := Generic.evEmb e hhs1
  have hE₀ : ∀ x, E₀ (h.chkEmb x) = e x := fun x => Generic.evEmb_chk e hhs1 x
  -- an enumeration of the conditions
  obtain ⟨γ, hγ, i, hi, hi'⟩ := hP
  obtain ⟨f, -, hf⟩ := exists_fn (R := fun v x => (∃ x, x ∈ ℙ.P ∧ app i x = v) → x ∈ ℙ.P ∧ app i x = v) γ fun v _ => by
    by_cases h1 : ∃ x, x ∈ ℙ.P ∧ app i x = v
    · obtain ⟨x, hx⟩ := h1; exact ⟨x, fun _ => hx⟩
    · exact ⟨∅, fun h2 => (h1 h2).elim⟩
  have hf' : ∀ x, x ∈ ℙ.P → ∃ v, v ∈ γ ∧ x = app f v := fun x hx => by
    obtain ⟨h1, h2⟩ := hf _ (hi.app_mem hx) ⟨x, hx, rfl⟩
    exact ⟨_, hi.app_mem hx, (hi' _ _ h1 hx h2).symm⟩
  obtain ⟨H, s, h2, -, -, h3⟩ := h.exists_absorb isOrd_empty (fun z hz => (notMem_empty z hz).elim) hκ hγ G' (f := f) (fun t ht => by
      obtain ⟨x, hx, rfl⟩ := h.chkEmb.mem_map.1 (h𝕋 t ht)
      obtain ⟨v, hv, rfl⟩ := hf' x hx
      exact ⟨v, hv, rfl⟩) e hhs E₀ (fun a => Generic.evEmb_val e hhs1 a) (ks := J.chkEmb G.gen) (fun x => by
        rw [J.chkEmb.mem_map]
        constructor
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hw
          exact ⟨_, (hG' _).2 ⟨p, hp, rfl⟩, (hE₀ p).symm⟩
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨p, hp, rfl⟩ := (hG' t).1 ht
          exact ⟨_, G.chk_mem_gen.2 hp, hE₀ p⟩) (hc hCδ)
      ((leC_of_subset (by rw [show e ℙ.P = E₀ (h.chkEmb ℙ.P) from (hE₀ _).symm]; exact E₀.subset_iff.2 h𝕋)).trans (show e ℙ.P ≼ᶜ omega from hc hPδ))
      (empty_mem_colP κ) (by rw [eq_empty_of_mem_colP (inter_colS_mem (empty_mem_colP κ) ∅)]; exact hh) fun n v h1 => notMem_empty _ h1
  have h4 : ∀ q, e q ∈ s ↔ q ∈ H := fun q => (h2 _).trans ⟨fun ⟨q', h1, h2⟩ => e.eq_iff.1 h2 ▸ h1, fun h1 => ⟨q, h1, rfl⟩⟩
  refine ⟨J.Ext, _, inferInstance, J.chkEmb, H, Generic.evEmb e h4, fun x => Generic.evEmb_chk e h4 x, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := G.val_surjective y
  obtain ⟨b, hb⟩ := h3 (h.chkEmb a)
  refine ⟨H.val b, (Generic.evEmb_val e h4 b).trans (hb.symm.trans ?_)⟩
  rw [hE₀, show e a = J.chkEmb (G.chkEmb a) from rfl, ← J.chkEmb.map_ev, G.ev_gen]

/-- Trees that complement each other in the extensions by `Col(ω, <κ)` do so in the extensions by smaller forcing notions, if there is a proper class of Woodin cardinals. -/
theorem IsCompl.of_levyCol [Countable V] (hW : ManyWoodin V) (hκ : IsOrd κ) (hP : SizeLt ℙ.P κ) {A T₀ T₁ α : V} (h : IsCompl (levyCol κ) A T₀ T₁ α) :
    IsCompl ℙ A T₀ T₁ α where
  isOrd := h.isOrd
  tree₀ := h.tree₀
  tree₁ := h.tree₁
  proj₀ := h.proj₀
  proj₁ := h.proj₁
  generic G := by
    obtain ⟨U, _, _, e, H, E, hE, h1⟩ := G.exists_absorbing hW hκ hP
    refine SetModel.ext fun x => ⟨fun hx => mem_sdiff.2 ⟨mem_Rl.2 (mem_proj.1 hx).1, fun hx' => ?_⟩, fun hx => ?_⟩
    · obtain ⟨y, hy, hy'⟩ := (G.chkEmb.disjoint_proj h.tree₀ h.tree₁).1 ⟨x, hx, hx'⟩
      rw [h.proj₀] at hy
      rw [h.proj₁] at hy'
      exact (mem_sdiff.1 hy').2 hy
    · obtain ⟨hxR, hx1⟩ := mem_sdiff.1 hx
      obtain ⟨x', hx'⟩ := h1 x
      have key : ∀ {T}, IsTreeOn T α → (x' ∈ proj (H.chkEmb T) (H.chkEmb α) ↔ x ∈ proj (G.chkEmb T) (G.chkEmb α)) := fun hT => by
        rw [← E.mem_proj_iff (H.chkEmb.isTreeOn hT), ← e.mem_proj_iff (G.chkEmb.isTreeOn hT), hE, hE, hx']
      rw [← key h.tree₀, h.generic H, mem_sdiff, key h.tree₁, mem_Rl]
      exact ⟨E.isReal_iff.1 (by rw [hx']; exact e.isReal_iff.2 (mem_Rl.1 hxR)), hx1⟩

theorem exists_failBP [Countable V] (hW : ManyWoodin V) {B : V} (hB : B ⊆ Rl V) (h : ¬ IsUB B) : ∃ κ τ : V, FailBP κ τ B := by
  by_contra hcon
  refine h (isUB_of_isCompl hB fun ℙ => ?_)
  obtain ⟨κ, hκ, hκW⟩ := hW (rk ℙ.P) (isOrd_rk _)
  have hκO := hκW.1.1.1.1
  obtain ⟨T₀, T₁, α, h1⟩ := exists_isCompl_of_witBP (ℙ := levyCol κ) hB fun τ hτ => by
    by_contra h2
    exact hcon ⟨κ, τ, hκW.1, mem_nms.1 hτ, h2⟩
  exact ⟨T₀, T₁, α, h1.of_levyCol hW hκO (hκW.1.sizeLt_of_mem ((mem_Vs hκO).2 hκ))⟩

/-- **Reflection of a failure below a supercompact cardinal.** If a set of reals is not universally Baire, then for some inaccessible `κ < δ` its preimage in a space of filters on `Col(ω, <κ)`
does not have the property of Baire. -/
theorem IsSupercompact.exists_failBP [Countable V] {δ B : V} (hδ : IsSupercompact δ) (hW : ManyWoodin V) (hB : B ⊆ Rl V) (h : ¬ IsUB B) :
    ∃ κ τ, κ ∈ δ ∧ FailBP κ τ B := by
  obtain ⟨W, _, _, _, e, Θ, hΘ, hTΘ, -, hr⟩ := exists_reflecting_extension hδ.isInacc.1 (opair δ B)
  have hδ' : IsSupercompact (e δ) := (UP.isSupercompact.map_iff e ![δ]).2 hδ
  have hδO := hδ'.1
  have h1 : ∃ κ τ, FailBP κ τ (e B) := (UP.exists_failBP'.map_iff e ![B]).2 (SetModel.exists_failBP hW hB h)
  have hB' : e B ⊆ Rl W := (UP.map_iff (P := fun _ c => c 0 ⊆ Rl _) (by prove_up) e ![B]).2 hB
  refine (UP.exists_failBP.map_iff e ![δ, B]).1 ?_
  obtain ⟨l, g, -, -, hA⟩ := exists_isAlg_mem (Vs Θ)
  have hTe : e (opair δ B) = opair (e δ) (e B) := (UP.map_iff (P := fun _ c => c 0 = opair (c 1) (c 2)) (by prove_up) e ![opair δ B, δ, B]).2 rfl
  have hδΘ : e δ ∈ Θ := by
    have h2 : e δ ∈ Vs Θ := by
      rw [hTe] at hTΘ
      exact isTrans_Vs hΘ.1 _ (isTrans_Vs hΘ.1 _ hTΘ (upair (e δ) (e δ)) (by simp [opair])) _ (by simp)
    have := (mem_Vs hΘ.1).1 h2; rwa [rk_ord hδO] at this
  have hBΘ : e B ∈ Vs Θ := by
    rw [hTe] at hTΘ
    exact isTrans_Vs hΘ.1 _ (isTrans_Vs hΘ.1 _ hTΘ (upair (e δ) (e B)) (by simp [opair])) _ (by simp)
  obtain ⟨r, hr'⟩ := hδ'.exists_reflection hA hΘ .const hr hδΘ hBΘ
  obtain ⟨κ, τ, h2, h3, h4⟩ := (UP.exists_failBP'.map_iff (Sub.inc r.M) ![⟨e B, hr'⟩]).1 h1
  have h5 : r.ι ⟨e δ, r.δ_mem⟩ = r.m ∩ e δ := r.col_δ hδO
  have h6 : IsInacc (⟨e δ, r.δ_mem⟩ : r.M) := ((UP.map_iff (P := fun _ c => IsInacc (c 0)) (by prove_up) (Sub.inc r.M) ![⟨e δ, r.δ_mem⟩]).1 hδ'.isInacc)
  have h7 : IsInacc (r.m ∩ e δ) := h5 ▸ r.ι_full.isInacc_iff.2 h6
  have hBr : r.ι ⟨e B, hr'⟩ = e B := r.col_self (fun x hx => isTrans_mem_Vs h7.1.1 (mem_Rl.1 (hB' x hx)).1
    (prod_mem_Vs h7.1.1 (ord_mem_Vs h7.1.1 h7.2.1) (ord_mem_Vs h7.1.1 h7.2.1))) hδO
  have hκO : IsOrd (r.ι κ) := r.ι.isOrd_iff.2 h2.1.1.1
  refine ⟨r.ι κ, r.ι τ, ?_, r.ι_full.isInacc_iff.2 h2, ?_, fun ⟨S, N, h8⟩ => h4 ?_⟩
  · have h8 : r.ι κ ∈ Vs (e δ) := r.mem_Vs κ
    rwa [mem_Vs hδO, rk_ord hκO] at h8
  · rw [← r.ι.map_colP, ← r.ι.map_colR]; exact r.ι.coh h3
  · change WitBP _ _ _ (e B) S N at h8
    rw [← r.ι.map_colP, ← r.ι.map_colR, ← hBr] at h8
    exact r.ι_full.witBP h8

end ZFC

end SetModel
