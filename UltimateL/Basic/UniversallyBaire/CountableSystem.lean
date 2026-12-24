module

public import UltimateL.Basic.StationaryTower.Normality
public import UltimateL.Basic.UniversallyBaire.ExistsTrees

/-!
# Countable systems for a universally Baire set

Let `δ` be a Woodin cardinal and `A` a universally Baire set of reals. There is a tree `T` on `ω × δ` with `p[T] ⊆ A` that has the following property
(`exists_countable_system`). Suppose that for `l < δ` a function `E_l` assigns to the finite sequences of ordinals below `l` elements of a fixed set `S ∈ V_δ`, in such a way that
a real `x` is in a relation `Good` to the sequence `⟨E_l(g ↾ n)⟩` whenever `(x, g)` is a branch of `T` below `l`. Then a countable subset `s` of `S` is enough: for every
`x ∈ A` there is `h : ω → s` such that `Good x h`.

For measures on finite sequences this is the step from a tree with strong embeddings to a countable family of measures, as in the theorem that universally Baire sets are weakly
homogeneously Suslin. The tree `T` searches for a real `x`, a function `h` on a condition of the countable tower `ℚ_{<δ}` whose values are reals, and a descending sequence of
conditions that decides `h` to be `x` and avoids the nowhere dense sets given by the property of Baire. If no countable set `s` were enough, then a counterexample `x_s` for
`s = X ∩ S` would give such a function `h(X)`. By the capturing theorem a condition `q₀` consists of sets `X` that find in themselves a branch of `T` for the real `h(X)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {δ : V}

section ZF

variable [IsZF V]

open NameSpace

section Name

variable {h q k m : V}

/-- The name for the value of the function `h` at the generic point: `q` gives the value `m` at `k` if `h(x)(k) = m` for all `x ∈ q`. -/
noncomputable def fnName (P h : V) : V := sep (prod P (prod omega omega)) fun z => Pr (pfst z) (dom h) ∧
  ∀ x, x ∈ pfst z → app (app h (x ∩ sUnion (dom h))) (pfst (psnd z)) = psnd (psnd z)

@[defn] protected theorem DT.fnName {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => fnName (f c) (g c) := by
  unfold SetModel.fnName; prove_def

theorem opair_mem_fnName {P : V} : opair q (opair k m) ∈ fnName P h ↔ (q ∈ P ∧ k ∈ (omega : V) ∧ m ∈ (omega : V)) ∧ Pr q (dom h) ∧
    ∀ x, x ∈ q → app (app h (x ∩ sUnion (dom h))) k = m := by
  rw [fnName, mem_sep, opair_mem_prod, opair_mem_prod]; simp only [pfst_opair, psnd_opair]

theorem coh_fnName (h : V) : Coh (condQ δ) (towerRel (condQ δ)) (fnName (condQ δ) h) := by
  refine ⟨fun z hz => ((mem_sep).1 hz).1, fun r q q' k m m' hq hq' h1 h2 => ?_⟩
  obtain ⟨-, h3, h4⟩ := opair_mem_fnName.1 h1
  obtain ⟨-, h5, h6⟩ := opair_mem_fnName.1 h2
  obtain ⟨x, hx⟩ := (mem_condQ.1 hq.1).2.1.nonempty
  have h7 := h4 _ ((le_towerRel.1 hq).2.2.2 x hx)
  have h8 := h6 _ ((le_towerRel.1 hq').2.2.2 x hx)
  rw [inter_inter_of h3.1] at h7
  rw [inter_inter_of h5.1] at h8
  exact h7.symm.trans h8

end Name

/-- A sequence that satisfies the local conditions is a branch. -/
theorem isBranch_mkTree {Y : V} {P : V → V → V → Prop} {Q : V → V → Prop} (hP : DP fun c : Fin 3 → V => P (c 0) (c 1) (c 2))
    (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1)) {x y : V} (hx : IsFunc x omega omega) (hy : IsFunc y omega Y)
    (h1 : ∀ k, k ∈ (omega : V) → P k (app x k) (app y k)) (h2 : ∀ k, k ∈ (omega : V) → Q (app y k) (app y (succ k))) :
    IsBranch (mkTree Y P Q) Y x y := by
  refine ⟨hy, fun n hn => (mem_mkTree hP hQ).2 ⟨n, hn, _, _, hx.rst (mem_omega_subset hn), hy.rst (mem_omega_subset hn), rfl, fun k hk => ?_, fun k hk => ?_⟩⟩
  · rw [hx.app_rst (mem_omega_subset hn) hk, hy.app_rst (mem_omega_subset hn) hk]; exact h1 k (mem_omega_subset hn k hk)
  · have hk' : k ∈ n := (isOrd_of_mem_omega hn).trans (by simp) hk
    rw [hy.app_rst (mem_omega_subset hn) hk', hy.app_rst (mem_omega_subset hn) hk]; exact h2 k (mem_omega_subset hn k hk')

/-- The elements of `q` that contain the elements of `v` and capture them. -/
noncomputable def capZ (q v : V) : V := sep q fun x => ∀ b, b ∈ v → b ∈ x ∧ x ∩ sUnion b ∈ b

@[defn] protected theorem DT.capZ {n : ℕ} {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => capZ (f c) (g c) := by
  unfold SetModel.capZ; prove_def

theorem mem_capZ {q v x : V} : x ∈ capZ q v ↔ x ∈ q ∧ ∀ b, b ∈ v → b ∈ x ∧ x ∩ sUnion b ∈ b := mem_sep

theorem sUnion_mono {a b : V} (h : a ⊆ b) : sUnion a ⊆ sUnion b := fun _ hz =>
  let ⟨y, hy, hz⟩ := mem_sUnion.1 hz; mem_sUnion.2 ⟨y, h y hy, hz⟩

theorem capZ_subset (q v : V) : capZ q v ⊆ q := fun _ hx => (mem_capZ.1 hx).1

theorem IsStat.superset {a b : V} (ha : IsStat a) (hab : a ⊆ b) (h : sUnion a = sUnion b) : IsStat b := fun F hF => by
  rw [← h] at hF
  obtain ⟨x, hx, h1⟩ := ha F hF
  exact ⟨x, hab x hx, h1⟩

theorem rst_succ {f y n : V} (hf : IsFunc f omega y) (hn : n ∈ (omega : V)) : rst f (succ n) = rst f n ∪ upair (opair n (app f n)) (opair n (app f n)) :=
  ext fun p => by
    rw [mem_rst_iff, mem_union, mem_rst_iff, mem_upair, or_self]
    constructor
    · rintro ⟨hp, k, hk, z, rfl⟩
      rcases mem_succ.1 hk with hk | rfl
      · exact .inl ⟨hp, k, hk, z, rfl⟩
      · exact .inr (by rw [(hf.opair_mem_iff hn).1 hp])
    · rintro (⟨hp, k, hk, z, rfl⟩ | rfl)
      · exact ⟨hp, k, mem_succ.2 (.inl hk), z, rfl⟩
      · exact ⟨hf.opair_app_mem hn, n, mem_succ.2 (.inr rfl), _, rfl⟩

theorem repl_succ {n : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) : repl (succ n) F = repl n F ∪ upair (F n) (F n) := ext fun p => by
  rw [mem_union, mem_repl hF, mem_repl hF, mem_upair, or_self]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases mem_succ.1 hk with hk | rfl
    · exact .inl ⟨k, hk, rfl⟩
    · exact .inr rfl
  · rintro (⟨k, hk, rfl⟩ | rfl)
    · exact ⟨k, mem_succ.2 (.inl hk), rfl⟩
    · exact ⟨n, mem_succ.2 (.inr rfl), rfl⟩

end ZF

section ZFC

variable [IsZFC V]

theorem IsInacc.Vs_leC (hδ : IsInacc δ) : Vs δ ≼ᶜ δ := by
  have h1 : Vs δ ⊆ bigU δ Vs := fun x hx => by
    obtain ⟨β, hβ, h⟩ := mem_Vs'.1 hx
    exact (mem_bigU).2 ⟨succ β, hδ.1.1.2.2 _ hβ, by rw [Vs_succ (hδ.1.1.1.mem hβ)]; exact mem_power.2 h⟩
  refine (leC_of_subset h1).trans ((bigU_leC (by prove_def) fun β hβ => ?_).trans (square_leC (leC_of_subset (hδ.1.1.1.1 _ hδ.2.1))))
  obtain ⟨γ, hγ, h⟩ := hδ.sizeLt_Vs hβ
  exact h.trans (leC_of_subset (hδ.1.1.1.1 _ hγ))

/-- The set of the countable subsets of a set of `V_δ` is a condition of the countable tower. -/
theorem countable_subsets_mem_condQ (hl : IsLim δ) {S : V} (hS : S ∈ Vs δ) :
    sep (power S) (fun x => x ≼ᶜ omega) ∈ condQ δ ∧ sUnion (sep (power S) fun x => x ≼ᶜ omega) = S := by
  have hm : ∀ x, x ∈ sep (power S) (fun x => x ≼ᶜ omega) ↔ x ⊆ S ∧ x ≼ᶜ omega := fun x => by rw [mem_sep, mem_power]
  have hU : sUnion (sep (power S) fun x => x ≼ᶜ omega) = S := ext fun z => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨x, hx, hz⟩; exact ((hm x).1 hx).1 z hz
    · exact fun hz => ⟨upair z z, (hm _).2 ⟨fun w hw => by rw [mem_upair, or_self] at hw; exact hw ▸ hz, fins_leC_omega (singleton_mem_fins hz)⟩, by simp⟩
  refine ⟨mem_condQ.2 ⟨isTrans_mem_Vs hl (fun x hx => mem_power.2 ((hm x).1 hx).1) (power_mem_Vs hl hS), fun F hF => ?_, fun x hx => ((hm x).1 hx).2⟩, hU⟩
  rw [hU] at hF
  obtain ⟨h, hh⟩ := exists_fins_enum hF
  obtain ⟨Y, hYω, -, hωY, hhY, happ, -, -, hfin⟩ := (isStat_one (V := V)).exists_closed (fun x hx => by
    rw [mem_upair, or_self] at hx; exact hx ▸ leC_of_subset fun z hz => (notMem_empty z hz).elim) (rk S) h
  have hYS : Y ∩ S ⊆ S := fun z hz => (mem_inter.1 hz).2
  refine ⟨Y ∩ S, (hm _).2 ⟨hYS, (leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hYω⟩, fun s hs y hy => ?_⟩
  have hs' := fins_mono hYS s hs
  obtain ⟨k, hk, rfl⟩ := (hh s hs').2 y hy
  refine mem_inter.2 ⟨happ _ _ (happ _ _ hhY (hfin s (fins_mono (fun z hz => (mem_inter.1 hz).1) s hs) fun z hz => ?_)) (hωY k hk), fins_subset (hF.app_mem hs') _ hy⟩
  exact (mem_Vs (isOrd_rk _).succ).2 (mem_succ.2 (.inl (rk_mem (fins_subset hs' z hz))))

section

open NameSpace

/-- For stationarily many `x ∈ q`, every finite set `v ⊆ x` of conditions captured by `x` is captured by stationarily many elements of `q`. -/
theorem exists_sep_capZ {q : V} (hq : IsStat q) (hω : ∀ x, x ∈ q → x ≼ᶜ omega) : ∃ q₂, IsStat q₂ ∧ sUnion q₂ = sUnion q ∧ q₂ ⊆ q ∧
    ∀ x, x ∈ q₂ → ∀ v, v ∈ fins x → (∀ b, b ∈ v → x ∩ sUnion b ∈ b) → IsStat (capZ q v) ∧ sUnion (capZ q v) = sUnion q := by
  let D : V → Prop := fun x => ∀ v, v ∈ fins x → (∀ b, b ∈ v → x ∩ sUnion b ∈ b) → IsStat (capZ q v) ∧ sUnion (capZ q v) = sUnion q
  have hD : DP fun c : Fin 1 → V => D (c 0) := by prove_def
  rcases hq.split hD with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨_, h1, h2, fun x hx => ((mem_sep hD).1 hx).1, fun x hx => ((mem_sep hD).1 hx).2⟩
  · exfalso
    have hm : ∀ x, x ∈ sep q (fun x => ¬ D x) ↔ x ∈ q ∧ ¬ D x := fun x => mem_sep hD.not
    let R : V → V → Prop := fun v x => v ∈ fins x ∧ (∀ b, b ∈ v → x ∩ sUnion b ∈ b) ∧ ¬ (IsStat (capZ q v) ∧ sUnion (capZ q v) = sUnion q)
    have hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def
    obtain ⟨v, h3, h4⟩ := h1.fodor (fun x hx => hω x ((hm x).1 hx).1) hR fun x hx => by
      by_contra hcon
      refine ((hm x).1 hx).2 fun v hv h => ?_
      by_contra h5
      exact hcon ⟨v, .inr (.inr hv), hv, h, h5⟩
    have hm' : ∀ x, x ∈ sep (sep q fun x => ¬ D x) (R v) ↔ x ∈ sep q (fun x => ¬ D x) ∧ R v x := fun x => mem_sep (DP.comp₂ hR (.const _) (.var 0))
    have hsub : sep (sep q fun x => ¬ D x) (R v) ⊆ capZ q v := fun x hx => by
      obtain ⟨h5, h6, h7, -⟩ := (hm' x).1 hx
      exact mem_capZ.2 ⟨((hm x).1 h5).1, fun b hb => ⟨fins_subset h6 b hb, h7 b hb⟩⟩
    have hU : sUnion (capZ q v) = sUnion q := Subset.antisymm (sUnion_mono (capZ_subset q v)) (by rw [← h2, ← h4]; exact sUnion_mono hsub)
    obtain ⟨x, hx⟩ := h3.nonempty
    exact ((hm' x).1 hx).2.2.2 ⟨h3.superset hsub (by rw [h4, h2, hU]), hU⟩

/-- **A countable system for a universally Baire set.** -/
theorem exists_countable_system {A : V} (hδ : HasStrongEmb δ) (hA : IsUB A) :
    ∃ T, IsTreeOn T δ ∧ proj T δ ⊆ A ∧ ∀ (S : V) (Good : V → V → Prop), (DP fun c : Fin 2 → V => Good (c 0) (c 1)) → S ∈ Vs δ →
      (∀ l, l ∈ δ → ∃ E, ∀ x g, IsFunc x omega omega → IsFunc g omega l → (∀ n, n ∈ (omega : V) → opair (rst x n) (rst g n) ∈ T) →
        (∀ n, n ∈ (omega : V) → app E (rst g n) ∈ S) ∧ Good x (lam omega fun n => app E (rst g n))) →
      ∃ s, s ⊆ S ∧ s ≼ᶜ omega ∧ ∀ x, x ∈ A → ∃ h, IsFunc h omega s ∧ Good x h := by
  have hl : IsLim δ := hδ.1.1.1
  have hδO := hl.1
  let P : V := condQ δ
  let R : V := towerRel (condQ δ)
  have hP : IsPoset P R := (towerQ δ hl).isPoset
  obtain ⟨Φ, hΦ⟩ := exists_isWit fun τ _ => hA.exists_witBP hP τ
  obtain ⟨ι, hι, hιi⟩ := hδ.1.Vs_leC
  let dc : V → V := fun ξ => sUnion (sep (Vs δ) fun z => app ι z = ξ)
  have hdc : ∀ z, z ∈ Vs δ → dc (app ι z) = z := fun z hz => ext fun w => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨z', hz', hw⟩
      obtain ⟨h1, h2⟩ := (mem_sep).1 hz'
      rwa [← hιi z' z h1 hz h2]
    · exact fun hw => ⟨z, (mem_sep).2 ⟨hz, rfl⟩, hw⟩
  let pr : V → V := fun ξ => opair (fnName P (pfst (dc ξ))) (psnd (dc ξ))
  have hprn : ∀ ξ, pfst (pr ξ) ∈ nms P R := fun ξ => by rw [pfst_opair]; exact mem_nms.2 (coh_fnName _)
  let T : V := mkTree δ (fun k m ξ => Loc P R Φ True k m (pr ξ)) fun ξ ξ' => Stp P R (pr ξ) (pr ξ')
  have hT1 : DP fun c : Fin 3 → V => Loc P R Φ True (c 0) (c 1) (pr (c 2)) := by prove_def
  have hT2 : DP fun c : Fin 2 → V => Stp P R (pr (c 0)) (pr (c 1)) := by prove_def
  refine ⟨T, isTreeOn_mkTree hT1 hT2, fun x hx => ?_, fun S Good hG hS hE => ?_⟩
  · obtain ⟨y, -, h1, h2⟩ := exists_of_mem_proj_mkTree hT1 hT2 hx
    have hy : ∀ k, k ∈ (omega : V) → app (lam omega fun k => pr (app y k)) k = pr (app y k) := fun k hk => app_lam hk
    exact (mem_iff_of_loc hP hΦ (b := True) (y := lam omega fun k => pr (app y k)) (mem_proj.1 hx).1 (fun k hk => by rw [hy k hk]; exact hprn _)
      (fun k hk => by rw [hy k hk]; exact h1 k hk) fun k hk => by rw [hy k hk, hy _ (succ_mem_omega hk)]; exact h2 k hk).2 trivial
  have hG' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Good (f c) (g c) := fun hf hg => DP.comp₂ hG hf hg
  by_contra hcon
  -- a counterexample for each countable subset of `S`
  obtain ⟨hpP, hpU⟩ := countable_subsets_mem_condQ hl hS
  let p : V := sep (power S) fun x => x ≼ᶜ omega
  have hp : ∀ x, x ∈ p ↔ x ⊆ S ∧ x ≼ᶜ omega := fun x => by rw [mem_sep, mem_power]
  obtain ⟨h, hh, hhK⟩ := exists_fn (R := fun s x => x ∈ A ∧ ∀ h, IsFunc h omega s → ¬ Good x h) p fun s hs => by
    by_contra h1
    refine hcon ⟨s, ((hp s).1 hs).1, ((hp s).1 hs).2, fun x hx => ?_⟩
    by_contra h2
    exact h1 ⟨x, hx, fun h h3 h4 => h2 ⟨h, h3, h4⟩⟩
  have hhd : dom h = p := hh.dom_eq
  have hRl : ∀ {x}, x ∈ A → IsFunc x omega omega := fun hx => mem_Rl.1 (hA.1 _ hx)
  -- the property of Baire for the name given by the counterexamples
  let τ : V := fnName P h
  have hτ : τ ∈ nms P R := mem_nms.2 (coh_fnName h)
  obtain ⟨hU, hN, -⟩ := hΦ τ hτ
  obtain ⟨q₁, hq₁p, hdec⟩ := exists_decide hP hU (hpP : p ∈ P)
  obtain ⟨b, hb⟩ : ∃ b : Prop, ∀ g, g ∈ spc P R τ → q₁ ∈ g → (g ∈ pfst (app Φ τ) ↔ b) := by
    rcases hdec with h1 | h1
    · exact ⟨True, fun g hg hq => iff_true_intro (h1 g hg hq)⟩
    · exact ⟨False, fun g hg hq => iff_false_intro (h1 g hg hq)⟩
  have hup : ∀ {g q q'}, g ∈ spc P R τ → q ∈ g → Le P R q q' → q' ∈ g := fun hg hq h => (mem_spc.1 hg).1.2.2.1 _ _ hq h
  let D : V → V → Prop := fun k q => (∃ m, Dec P R τ k m q) ∧ Avoid P R τ (app (psnd (app Φ τ)) k) q
  have hD : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => D (f c) (g c) := fun hf hg => by prove_def
  have hdense : ∀ k, k ∈ (omega : V) → ∀ a, Le P R a q₁ → ∃ d, Le P R d a ∧ D k d := fun k hk a ha => by
    have hap := (le_towerRel.1 (hP.trans ha hq₁p)).2.2
    have hval : ∀ x, x ∈ a → app (app h (x ∩ sUnion p)) k ∈ (omega : V) := fun x hx => (hRl (hhK _ (hap.2 x hx)).1).app_mem hk
    obtain ⟨m, d, hd, hda, hdU, hdm⟩ := exists_condQ_const hl ha.1 (R := fun m x => app (app h (x ∩ sUnion p)) k = m) (by prove_def)
      fun x hx => ⟨_, .inr (.inl (hval x hx)), rfl⟩
    have hda' : Le P R d a := le_towerRel.2 ⟨hd, ha.1, .of_subset hda hdU⟩
    have hm : m ∈ (omega : V) := by
      obtain ⟨x, hx⟩ := (mem_condQ.1 hd).2.1.nonempty
      rw [← hdm x hx]; exact hval x (hda x hx)
    obtain ⟨r, hr, hr'⟩ := hN k hk _ hd
    refine ⟨r, hP.trans hr hda', ⟨m, d, hr, opair_mem_fnName.2 ⟨⟨hd, hk, hm⟩, ?_, ?_⟩⟩, hr'⟩
    · rw [hhd]; exact (Pr.of_subset hda hdU).trans hap
    · rw [hhd]; exact hdm
  let W : V := lam omega fun k => sep P fun q => (Le P R q q₁ ∧ D k q) ∨ ¬ ∃ d, Le P R d q ∧ Le P R d q₁
  have hW : ∀ {k}, k ∈ (omega : V) → ∀ q, q ∈ app W k ↔ q ∈ P ∧ ((Le P R q q₁ ∧ D k q) ∨ ¬ ∃ d, Le P R d q ∧ Le P R d q₁) := fun {k} hk q => by
    rw [show app W k = sep P fun q => (Le P R q q₁ ∧ D k q) ∨ ¬ ∃ d, Le P R d q ∧ Le P R d q₁ from app_lam hk, mem_sep]
  obtain ⟨q₀, κ, hq₀, hq₀₁, hκδ, hκ, -, hq₀U, hcap⟩ := hδ.exists_capturing (A := W) (p := q₁) (fun k hk => by
    refine ⟨fun q hq => ((hW hk q).1 hq).1, fun a ha => ?_⟩
    by_cases h1 : ∃ d, Le P R d a ∧ Le P R d q₁
    · obtain ⟨d, hd, hd₁⟩ := h1
      obtain ⟨d', hd', h2⟩ := hdense k hk d hd₁
      exact ⟨d', (hW hk d').2 ⟨hd'.1, .inl ⟨hP.trans hd' hd₁, h2⟩⟩, d', hd'.1, (le_towerRel.1 (hP.trans hd' hd)).2.2, .refl _⟩
    · exact ⟨a, (hW hk a).2 ⟨ha, .inr h1⟩, a, ha, .refl a, .refl a⟩) hq₁p.1
  have hq₀₁' : Le P R q₀ q₁ := le_towerRel.2 ⟨hq₀, hq₁p.1, hq₀₁⟩
  have hq₀p := (le_towerRel.1 (hP.trans hq₀₁' hq₁p)).2.2
  obtain ⟨hq₀V, hq₀s, hq₀ω⟩ := mem_condQ.1 hq₀
  obtain ⟨q₂, hq₂s, hq₂U, hq₂, hq₂c⟩ := exists_sep_capZ hq₀s hq₀ω
  -- the codes of the conditions below `q₀` are bounded
  have hRlV : (Rl V : V) ∈ Vs δ := by
    have hω : (omega : V) ∈ Vs δ := ord_mem_Vs hl hδ.1.2.1
    exact isTrans_mem_Vs hl (fun f hf => mem_power.2 (mem_Rl.1 hf).1) (power_mem_Vs hl (prod_mem_Vs hl hω hω))
  have hhV : h ∈ Vs δ := isTrans_mem_Vs hl (hh.isFunc fun s hs => hA.1 _ (hhK s hs).1).1 (prod_mem_Vs hl (mem_condQ.1 hpP).1 hRlV)
  have hcd : ∀ q, q ⊆ q₀ → opair h q ∈ Vs δ := fun q hq => opair_mem_Vs hl hhV (isTrans_mem_Vs hl hq hq₀V)
  obtain ⟨l, hlδ, hl'⟩ := hδ.1.smallCard.bounded (hδ.1.sizeLt_of_mem (power_mem_Vs hl hq₀V)) (F := fun q => app ι (opair h q)) (by prove_def)
    fun q hq => hι.app_mem (hcd q (mem_power.1 hq))
  obtain ⟨E, hE⟩ := hE l hlδ
  -- a closed set
  let Z : V := lam (fins (sUnion q₀)) fun v => app ι (opair h (capZ q₀ v))
  obtain ⟨Y, -, hYX, hωY, hPY, happ, hpair, hcomp, hfin⟩ := hq₂s.exists_closed (fun x hx => hq₀ω x (hq₂ x hx)) δ (opair Z E)
  have hZY : Z ∈ Y := by simpa using (hcomp _ hPY).1
  have hEY : E ∈ Y := by simpa using (hcomp _ hPY).2
  rw [hq₂U] at hYX
  generalize hXe : Y ∩ sUnion q₀ = X at hYX
  have hXY : X ⊆ Y := fun z hz => (mem_inter.1 (hXe ▸ hz)).1
  have hXU : X ⊆ sUnion q₀ := fun z hz => (mem_inter.1 (hXe ▸ hz)).2
  have hXq := hq₂ X hYX
  obtain ⟨β, -, hβ⟩ := exists_fn (R := fun k b => b ∈ app W k ∧ b ∈ X ∧ X ∩ sUnion b ∈ b) omega (hcap X hXq)
  let v : V → V := fun k => repl (succ k) (app β)
  have hv : ∀ k b, b ∈ v k ↔ ∃ i, i ∈ succ k ∧ b = app β i := fun k b => mem_repl
  have hsω : ∀ {k i : V}, k ∈ (omega : V) → i ∈ succ k → i ∈ (omega : V) := fun hk hi => mem_omega_subset (succ_mem_omega hk) _ hi
  have hvX : ∀ k, k ∈ (omega : V) → v k ∈ fins X := fun k hk => by
    have h1 : ∀ n, n ∈ (omega : V) → repl n (app β) ∈ fins X := fun n hn => by
      refine omega_induction (P := fun n => repl n (app β) ∈ fins X) (by prove_def) ?_ (fun n hn ih => ?_) hn
      · rw [show repl ∅ (app β) = ∅ from eq_empty_iff.2 fun z hz => by obtain ⟨i, hi, -⟩ := (mem_repl).1 hz; exact notMem_empty i hi]
        exact empty_mem_fins X
      · rw [repl_succ (by prove_def)]; exact insert_mem_fins ih (hβ n hn).2.1
    exact h1 _ (succ_mem_omega hk)
  have hvc : ∀ k, k ∈ (omega : V) → ∀ b, b ∈ v k → b ∈ X ∧ X ∩ sUnion b ∈ b := fun k hk b hb => by
    obtain ⟨i, hi, rfl⟩ := (hv k b).1 hb
    exact (hβ i (hsω hk hi)).2
  let Q : V → V := fun k => capZ q₀ (v k)
  have hQs : ∀ k, k ∈ (omega : V) → IsStat (Q k) ∧ sUnion (Q k) = sUnion q₀ := fun k hk => hq₂c X hYX _ (hvX k hk) fun b hb => (hvc k hk b hb).2
  have hQP : ∀ k, k ∈ (omega : V) → Q k ∈ P := fun k hk => mem_condQ_of_subset hl hq₀ (capZ_subset _ _) (hQs k hk).1
  have hQ₀ : ∀ k, k ∈ (omega : V) → Le P R (Q k) q₀ := fun k hk => le_towerRel.2 ⟨hQP k hk, hq₀, .of_subset (capZ_subset _ _) (hQs k hk).2⟩
  have hQQ : ∀ k, k ∈ (omega : V) → Le P R (Q (succ k)) (Q k) := fun k hk => by
    have hk' := succ_mem_omega hk
    refine le_towerRel.2 ⟨hQP _ hk', hQP k hk, .of_subset (fun x hx => ?_) ((hQs _ hk').2.trans (hQs k hk).2.symm)⟩
    obtain ⟨h1, h2⟩ := mem_capZ.1 hx
    refine mem_capZ.2 ⟨h1, fun b hb => h2 b ?_⟩
    obtain ⟨i, hi, rfl⟩ := (hv k b).1 hb
    exact (hv _ _).2 ⟨i, mem_succ.2 (.inl hi), rfl⟩
  have hQβ : ∀ k, k ∈ (omega : V) → Le P R (Q k) (app β k) := fun k hk => by
    obtain ⟨h1, h2, -⟩ := hβ k hk
    refine le_towerRel.2 ⟨hQP k hk, ((hW hk _).1 h1).1, ?_, fun x hx => ((mem_capZ.1 hx).2 _ ((hv _ _).2 ⟨k, by simp, rfl⟩)).2⟩
    rw [(hQs k hk).2]
    have h3 := hXU _ h2
    rw [hq₀U] at h3 ⊢
    intro z hz
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    exact isTrans_Vs hκ.1 y (isTrans_Vs hκ.1 _ h3 y hy) z hz
  have hDβ : ∀ k, k ∈ (omega : V) → D k (app β k) := fun k hk =>
    (((hW hk _).1 (hβ k hk).1).2.resolve_right fun h1 => h1 ⟨Q k, hQβ k hk, hP.trans (hQ₀ k hk) hq₀₁'⟩).2
  -- the real of the counterexample
  have hXS : X ∩ S ∈ p := by have := hq₀p.2 X hXq; rwa [hpU] at this
  obtain ⟨hxA, hxG⟩ := hhK _ hXS
  let x : V := app h (X ∩ S)
  have hx : IsFunc x omega omega := hRl hxA
  have hdx : ∀ k, k ∈ (omega : V) → Dec P R τ k (app x k) (Q k) := fun k hk => by
    obtain ⟨⟨m, q', h1, h2⟩, -⟩ := hDβ k hk
    obtain ⟨-, h3, h4⟩ := opair_mem_fnName.1 h2
    have h5 := (le_towerRel.1 h1).2.2
    have h6 := h5.2 _ (hβ k hk).2.2
    rw [inter_inter_of h5.1] at h6
    have h7 := h4 _ h6
    rw [inter_inter_of h3.1, hhd, hpU] at h7
    exact ⟨q', hP.trans (hQβ k hk) h1, h7 ▸ h2⟩
  -- the branch
  let g : V := lam omega fun k => app ι (opair h (Q k))
  have hgv : ∀ k, k ∈ (omega : V) → app g k = app ι (opair h (Q k)) := fun k hk => app_lam hk
  have hg : IsFunc g omega l := (isFn_lam _).isFunc fun k hk => by
    rw [hgv k hk]; exact hl' _ (mem_power.2 (capZ_subset _ _))
  have hpg : ∀ k, k ∈ (omega : V) → pr (app g k) = opair τ (Q k) := fun k hk => by
    simp only [pr]
    rw [hgv k hk, hdc _ (hcd _ (capZ_subset _ _)), pfst_opair, psnd_opair]
  have hloc : ∀ k, k ∈ (omega : V) → Loc P R Φ b k (app x k) (pr (app g k)) := fun k hk => by
    rw [hpg k hk, Loc]; simp only [pfst_opair, psnd_opair]
    exact ⟨hdx k hk, fun f hf hq => (hDβ k hk).2 f hf (hup hf hq (hQβ k hk)), fun f hf hq => hb f hf (hup hf hq (hP.trans (hQ₀ k hk) hq₀₁'))⟩
  have hstp : ∀ k, k ∈ (omega : V) → Stp P R (pr (app g k)) (pr (app g (succ k))) := fun k hk => by
    rw [hpg k hk, hpg _ (succ_mem_omega hk), Stp]; simp only [pfst_opair, psnd_opair]
    exact ⟨trivial, hQQ k hk⟩
  have hbt : b := by
    have hy : ∀ k, k ∈ (omega : V) → app (lam omega fun k => pr (app g k)) k = pr (app g k) := fun k hk => app_lam hk
    exact (mem_iff_of_loc hP hΦ (y := lam omega fun k => pr (app g k)) hx (fun k hk => by rw [hy k hk]; exact hprn _)
      (fun k hk => by rw [hy k hk]; exact hloc k hk) fun k hk => by rw [hy k hk, hy _ (succ_mem_omega hk)]; exact hstp k hk).1 hxA
  have hbr : IsBranch T δ x g := isBranch_mkTree hT1 hT2 hx ((isFn_lam _).isFunc fun k hk => by rw [hgv k hk]; exact hδO.trans (hl' _ (mem_power.2 (capZ_subset _ _))) hlδ) (fun k hk => by have := hloc k hk; rwa [eq_true hbt] at this) hstp
  obtain ⟨hES, hgood⟩ := hE x g hx hg hbr.2
  -- the values of `E` belong to `X`
  have hκV : Vs κ ⊆ Vs (succ δ) := Vs_mono hκ.1 hδO.succ (hδO.succ.1 _ (mem_succ.2 (.inl hκδ)))
  have hgY : ∀ k, k ∈ (omega : V) → app g k ∈ Y := fun k hk => by
    have h1 : v k ∈ Y := hfin _ (fins_mono hXY _ (hvX k hk)) fun z hz => hκV z (hq₀U ▸ hXU z (fins_subset (hvX k hk) z hz))
    have h2 : app Z (v k) = app ι (opair h (Q k)) := app_lam (F := fun v => app ι (opair h (capZ q₀ v))) (fins_mono hXU _ (hvX k hk))
    rw [hgv k hk, ← h2]
    exact happ _ _ hZY h1
  have hrg : ∀ n, n ∈ (omega : V) → rst g n ∈ fins Y := fun n hn => by
    refine omega_induction (P := fun n => rst g n ∈ fins Y) (by prove_def) ?_ (fun n hn ih => ?_) hn
    · rw [show rst g ∅ = ∅ from eq_empty_iff.2 fun z hz => by obtain ⟨-, i, hi, -⟩ := mem_rst_iff.1 hz; exact notMem_empty i hi]
      exact empty_mem_fins Y
    · rw [rst_succ hg hn]; exact insert_mem_fins ih (hpair _ _ (hωY n hn) (hgY n hn))
  have hrY : ∀ n, n ∈ (omega : V) → rst g n ∈ Y := fun n hn => hfin _ (hrg n hn) fun z hz => by
    obtain ⟨k, ξ, hk, hξ, rfl⟩ := mem_prod.1 (hg.1 z (rst_subset z hz))
    exact Vs_mono hδO hδO.succ (hδO.succ.1 _ (by simp)) _
      (opair_mem_Vs hl (ord_mem_Vs hl (hδO.trans hk hδ.1.2.1)) (ord_mem_Vs hl (hδO.trans hξ hlδ)))
  have hSU : S ⊆ sUnion q₀ := hpU ▸ hq₀p.1
  refine hxG _ ((isFn_lam _).isFunc fun n hn => ?_) hgood
  rw [app_lam hn]
  exact mem_inter.2 ⟨hXe ▸ mem_inter.2 ⟨happ _ _ hEY (hrY n hn), hSU _ (hES n hn)⟩, hES n hn⟩

end

end ZFC

end SetModel
