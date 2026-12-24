module

public import UltimateL.Basic.StationaryTower.Normality
public import UltimateL.Basic.StationaryTower.Transfer
public import UltimateL.Basic.StationaryTower.ExistsCollapse

/-!
# The generic ultrapower by the countable tower at a Woodin cardinal is closed under countable sequences

Let `δ` be a Woodin cardinal, `J` a generic filter on the countable tower `ℚ_{<δ}`, and `M ⊆ V[J]` the associated ultrapower. Then `M` contains every sequence
`ω → M` of `V[J]` (`Generic.IsCollapse.exists_eq_of_isFn`). The sequence is given by representatives `f_n ∈ V`. The conditions that decide `f_n` are predense, so there
is `q ∈ J` whose elements `x` capture a condition `b_n(x)` that decides `f_n` (`Generic.exists_captured`), and `x ↦ ⟨f_n(x)⟩` represents the sequence.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {δ : V}

section ZF

variable [IsZF V]

namespace Generic

/-- The relation "`p` forces that the value of `F` at `n` is `f`", for a set `F` of the extension. -/
theorem exists_decides {ℙ : ForcingNotion V} (G : Generic ℙ) (F : G.Ext) : ∃ Q : V → V → V → Prop,
    (DP fun c : Fin 3 → V => Q (c 0) (c 1) (c 2)) ∧ (∀ n f, (∃ p, p ∈ G ∧ Q p n f) ↔ app F (G.chkEmb n) = G.chkEmb f) ∧
      ∀ p q n f, Q p n f → Le ℙ.P ℙ.R q p → Q q n f := by
  obtain ⟨Fn, rfl⟩ := G.val_surjective F
  obtain ⟨χ, hχ⟩ : UP.{u} fun A (c : Fin 3 → A) => app (c 0) (c 1) = c 2 := by prove_up
  refine ⟨fun p n f => Forces ℙ.P ℙ.R χ p ![Fn, chk n, chk f], DP.forces χ (.const _) (.const _) (.var 0) fun j => ?_, fun n f => ?_,
    fun p q n f h hq => h.mono ℙ.isPoset hq⟩
  · fin_cases j
    · exact .const _
    · exact DT.chk (.var 1)
    · exact DT.chk (.var 2)
  · have h1 := G.realize_iff χ ![Fn, chk n, chk f]
    rw [show (fun j => G.val ((![Fn, chk n, chk f] : Fin 3 → V) j)) = ![G.val Fn, G.chkEmb n, G.chkEmb f] from by
      funext j; fin_cases j <;> rfl] at h1
    exact h1.symm.trans (hχ ⟨G.Ext⟩ ![G.val Fn, G.chkEmb n, G.chkEmb f]).symm

end Generic

end ZF

section ZFC

variable [IsZFC V]

namespace Generic

/-- A sequence of `V[J]` whose values are functions of `V` with domains in `J` is captured by a condition `q ∈ J`: a function `B ∈ V` gives for `x ∈ q` and `n` a condition,
which is constant on some `r ∈ J`, belongs to `J`, and decides the `n`-th value to be `E(n, b)`. -/
theorem exists_captured (hl : IsLim δ) (hδ : HasStrongEmb δ) (J : Generic (towerQ δ hl)) {S : V} {F : J.Ext} (hF : IsFunc F omega (J.chkEmb S))
    (hFd : ∀ n, n ∈ (omega : V) → ∀ f, app F (J.chkEmb n) = J.chkEmb f → dom f ∈ J) :
    ∃ q B E, q ∈ J ∧ ∀ n, n ∈ (omega : V) → ∃ r b, r ∈ J ∧ Pr r q ∧ (∀ x, x ∈ r → app B (opair n (x ∩ sUnion q)) = b) ∧
      app F (J.chkEmb n) = J.chkEmb (app E (opair n b)) ∧ sUnion (dom (app E (opair n b))) ⊆ sUnion q := by
  let i := J.chkEmb
  let P : V := condQ δ
  let R : V := towerRel (condQ δ)
  have hP : IsPoset P R := (towerQ δ hl).isPoset
  obtain ⟨Q, hQ', hG, hQm⟩ := J.exists_decides F
  have hQ : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) := fun hf hg hh => DP.comp₃ hQ' hf hg hh
  let D : V → V → Prop := fun n b => ∃ f, f ∈ S ∧ Q b n f ∧ Pr b (dom f)
  have hD : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => D (f c) (g c) := fun hf hg => by prove_def
  let A : V := lam omega fun n => sep P fun b => D n b ∨ ¬ ∃ d, Le P R d b ∧ D n d
  have hA : ∀ {n}, n ∈ (omega : V) → ∀ b, b ∈ app A n ↔ b ∈ P ∧ (D n b ∨ ¬ ∃ d, Le P R d b ∧ D n d) := fun {n} hn b => by
    rw [show app A n = sep P fun b => D n b ∨ ¬ ∃ d, Le P R d b ∧ D n d from app_lam hn, mem_sep]
  have hpre : ∀ n, n ∈ (omega : V) → Predense P (app A n) := fun n hn => by
    refine ⟨fun b hb => ((hA hn b).1 hb).1, fun a ha => ?_⟩
    by_cases h : ∃ d, Le P R d a ∧ D n d
    · obtain ⟨d, hd, h1⟩ := h
      exact ⟨d, (hA hn d).2 ⟨hd.1, .inl h1⟩, d, hd.1, (le_towerRel.1 hd).2.2, .refl d⟩
    · exact ⟨a, (hA hn a).2 ⟨ha, .inr h⟩, a, ha, .refl a, .refl a⟩
  -- a condition of `J` whose elements capture
  let Cap : V → V → V → Prop := fun x n b => b ∈ app A n ∧ b ∈ x ∧ x ∩ sUnion b ∈ b
  obtain ⟨q, hq, hqT, hqc⟩ := J.meets' (D := fun q => (∀ b, b ∈ sUnion q → sUnion b ⊆ sUnion q) ∧ ∀ x, x ∈ q → ∀ n, n ∈ (omega : V) → ∃ b, Cap x n b)
    (by prove_def) fun p hp => by
      obtain ⟨q, κ, h1, h2, -, hκ, -, h3, h4⟩ := hδ.exists_capturing hpre hp
      refine ⟨q, le_towerRel.2 ⟨h1, hp, h2⟩, fun b hb => ?_, h4⟩
      rw [h3] at hb ⊢
      intro z hz
      obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
      exact isTrans_Vs hκ.1 y (isTrans_Vs hκ.1 b hb y hy) z hz
  obtain ⟨B, -, hB⟩ := exists_fn (R := fun z b => Cap (psnd z) (pfst z) b) (prod omega q) fun z hz => by
    obtain ⟨n, x, hn, hx, rfl⟩ := mem_prod.1 hz
    simpa using hqc x hx n hn
  obtain ⟨E, -, hE⟩ := exists_fn (R := fun z f => (D (pfst z) (psnd z) → f ∈ S ∧ Q (psnd z) (pfst z) f ∧ Pr (psnd z) (dom f))) (prod omega P) fun z hz => by
    by_cases h : D (pfst z) (psnd z)
    · obtain ⟨f, hf⟩ := h; exact ⟨f, fun _ => hf⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  refine ⟨q, B, E, hq, fun n hn => ?_⟩
  have hB' : ∀ x, x ∈ q → Cap x n (app B (opair n x)) := fun x hx => by simpa using hB _ (opair_mem_prod.2 ⟨hn, hx⟩)
  obtain ⟨r, hr, hrq, b, hb⟩ := J.meets_below (D := fun r => ∃ b, ∀ x, x ∈ r → app B (opair n (x ∩ sUnion q)) = b) (by prove_def) hq fun q' hq' => by
    obtain ⟨h1, -, h2⟩ := le_towerRel.1 hq'
    obtain ⟨b, d, h3, h4, h5, h6⟩ := exists_condQ_const hl h1 (R := fun b x => app B (opair n (x ∩ sUnion q)) = b) (by prove_def) fun x hx =>
      ⟨_, .inl (mem_inter.1 (hB' _ (h2.2 x hx)).2.1).1, rfl⟩
    exact ⟨d, le_towerRel.2 ⟨h3, h1, .of_subset h4 h5⟩, b, h6⟩
  have hrq' := (le_towerRel.1 hrq).2.2
  have hrc : ∀ x, x ∈ r → Cap (x ∩ sUnion q) n b := fun x hx => by have := hB' _ (hrq'.2 x hx); rwa [hb x hx] at this
  have hrP : r ∈ condQ δ := J.mem_P hr
  obtain ⟨x₀, hx₀⟩ := (mem_condQ.1 hrP).2.1.nonempty
  have hbq : b ∈ sUnion q := (mem_inter.1 (hrc x₀ hx₀).2.1).2
  have hbA := (hA hn b).1 (hrc x₀ hx₀).1
  have hbJ : b ∈ J := J.up hr (le_towerRel.2 ⟨hrP, hbA.1, Subset.trans (hqT b hbq) hrq'.1, fun x hx => by
    have := (hrc x hx).2.2
    rwa [inter_inter_of (hqT b hbq)] at this⟩)
  -- `b` decides the value
  have hbD : D n b := by
    refine hbA.2.resolve_right fun h => ?_
    obtain ⟨f, hf, h1⟩ := i.mem_map.1 (hF.app_mem (i.mem_omega_iff.2 hn))
    obtain ⟨p, hp, h2⟩ := (hG n f).2 h1
    obtain ⟨d, hd, h3, h4⟩ := J.dir hbJ hp
    obtain ⟨d', -, h5, h6⟩ := J.dir hd (hFd n hn f h1)
    exact h ⟨d', hP.trans h5 h3, f, hf, hQm _ _ _ _ h2 (hP.trans h5 h4), (le_towerRel.1 h6).2.2⟩
  have h1 := hE _ (opair_mem_prod.2 ⟨hn, hbA.1⟩)
  simp only [pfst_opair, psnd_opair] at h1
  obtain ⟨-, h2, h3⟩ := h1 hbD
  exact ⟨r, b, hr, hrq', hb, (hG n _).1 ⟨b, hbJ, h2⟩, Subset.trans h3.1 (hqT b hbq)⟩

/-- **The generic ultrapower is closed under countable sequences.** -/
theorem IsCollapse.exists_eq_of_isFn (hl : IsLim δ) (hδ : HasStrongEmb δ) {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext}
    (hπ : J.IsCollapse (.countable hl) π) {g : J.Ext} (hg : IsFn g omega) (h : ∀ n, n ∈ (omega : J.Ext) → ∃ a, π a = app g n) : ∃ a, π a = g := by
  let i := J.chkEmb
  let e := hπ.emb
  let K := J.uf (.countable hl)
  -- the values have representatives in one set
  obtain ⟨β, hβ, hgβ⟩ : ∃ β, IsOrd β ∧ ∀ n, n ∈ (omega : J.Ext) → app g n ∈ Vs β :=
    ⟨succ (rk (repl omega (app g))), (isOrd_rk _).succ, fun n hn => (mem_Vs (isOrd_rk _).succ).2 (mem_succ.2 (.inl (rk_mem (mem_repl_of_mem hn))))⟩
  obtain ⟨d, rfl⟩ := hπ.exists_eq_of_isOrd β hβ
  obtain ⟨f₀, hf₀⟩ := K.cls_surjective (Vs d)
  obtain ⟨l, -, hlim, hf₀l, -⟩ : ∃ l g : V, IsLim l ∧ f₀.1 ∈ Vs l ∧ IsAlg (Vs l) g f₀.1 := exists_isAlg_mem f₀.1
  let S : V := fnS (towerQ δ hl).P (Vs l)
  obtain ⟨c, hc⟩ := hπ.amenable S
  obtain ⟨F, hF, hF'⟩ := exists_fn (R := fun n φ => φ ∈ i S ∧ dom φ ∈ J.gen ∧ opair φ (app g n) ∈ c) omega fun n hn => by
    obtain ⟨a, ha⟩ := h n hn
    obtain ⟨f₁, rfl⟩ := K.cls_surjective a
    have h1 : K.cls f₁ ∈ K.cls f₀ := by
      have h2 := (mem_Vs hβ).1 (hgβ n hn)
      rw [← ha, ← hπ.emb_apply, ← e.map_rk, e.mem_iff] at h2
      rw [hf₀]; exact (mem_Vs (e.isOrd_iff.1 hβ)).2 h2
    obtain ⟨f₂, h2, h3⟩ := exists_fnS_of_mem (isTrans_Vs hlim.1) ⟨∅, ord_mem_Vs hlim (empty_mem_lim hlim)⟩ (mem_fnS_of f₀ hlim hf₀l) h1
    exact ⟨i f₂.1, i.mem_iff.2 h2, dom_mem_gen.2 f₂.dm_mem, (hc f₂ h2 _).2 (by rw [← ha, h3])⟩
  have hFk : ∀ {n φ}, n ∈ (omega : V) → app F (i n) = i φ → φ ∈ S ∧ dom φ ∈ J ∧ ∀ f : K.Fnc, f.1 = φ → app g (i n) = π (K.cls f) := fun {n φ} hn hφ => by
    obtain ⟨h1, h2, h3⟩ := hF' (i n) (i.mem_omega_iff.2 hn)
    rw [hφ] at h1 h2 h3
    exact ⟨i.mem_iff.1 h1, dom_mem_gen.1 h2, fun f hf => (hc f (hf ▸ i.mem_iff.1 h1) _).1 (hf ▸ h3)⟩
  obtain ⟨q, B, E, hq, hcap⟩ := exists_captured hl hδ J (hF.isFunc fun n hn => (hF' n hn).1) fun n hn f hf => (hFk hn hf).2.1
  -- the function that represents the sequence
  let G : V → V := fun x => lam omega fun n => kk x (app E (opair n (app B (opair n x))))
  let m : K.Fnc := ⟨lam q G, q, hq, isFn_lam q⟩
  have hmd : m.dm = q := (isFn_lam q).dom_eq
  have hmv : ∀ {c x : V}, Pr c q → x ∈ c → m.ev x = G (x ∩ sUnion q) := fun {c x} hc hx => by
    change app (lam q G) (x ∩ sUnion m.dm) = _
    rw [hmd]; exact app_lam (hc.2 x hx)
  have hm1 : IsFn (K.cls m) omega := (up_cls_iff (P := fun _ c => IsFn (c 0) omega) (by prove_up) K ![m]).2
    ⟨q, hq, fun j => by fin_cases j; change Pr q m.dm; rw [hmd]; exact .refl q, fun x hx => by
      change IsFn (m.ev x) omega; rw [hmv (.refl q) hx]; exact isFn_lam _⟩
  have hm2 : IsFn (π (K.cls m)) omega := by
    have := e.isFn_iff.2 hm1
    rwa [e.map_omega] at this
  refine ⟨K.cls m, hm2.ext hg fun n' hn' => ?_⟩
  obtain ⟨n, hn, rfl⟩ := i.exists_omega hn'
  obtain ⟨r, b, hr, hrq, hb, hFn, hEq⟩ := hcap n hn
  let φ : V := app E (opair n b)
  obtain ⟨hφS, hφJ, hφ⟩ := hFk hn hFn
  let f : K.Fnc := J.toFnc (.countable hl) hφS hφJ
  have hkey : app (K.cls m) (K.j n) = K.cls f := by
    rw [← cls_cstFnc]
    refine (up_cls_iff (P := fun _ c => app (c 0) (c 1) = c 2) (by prove_up) K ![m, J.cstFnc (.countable hl) n, f]).2 ?_
    obtain ⟨c, hc, hcr, hcf⟩ := K.exists_common ![m, J.cstFnc (.countable hl) n, f] r hr
    refine ⟨c, hc, hcf, fun x hx => ?_⟩
    change app (m.ev x) ((J.cstFnc (.countable hl) n).ev x) = f.ev x
    have h1 : (J.cstFnc (.countable hl) n).ev x = n := by
      have h2 := hcf 1
      change Pr c (J.cstFnc (.countable hl) n).dm at h2
      have h3 : (J.cstFnc (.countable hl) n).dm = upair ∅ ∅ := dom_cstF n
      have h4 : x ∩ sUnion (J.cstFnc (.countable hl) n).dm = ∅ := by have := h2.2 x hx; rw [h3] at this ⊢; simpa using this
      rw [TowerUF.Fnc.ev, h4]; exact app_cstF n
    rw [h1, hmv (hcr.trans hrq) hx, show app (G (x ∩ sUnion q)) n = _ from app_lam hn]
    have h5 : app B (opair n (x ∩ sUnion q)) = b := by
      have := hb _ (hcr.2 x hx)
      rwa [inter_inter_of hrq.1] at this
    rw [h5, kk, inter_inter_of hEq]; rfl
  have h9 : app (π (K.cls m)) (i n) = π (app (K.cls m) (K.j n)) := by
    rw [← hπ.j_omega hn]; exact (e.map_app _ _).symm
  rw [hφ f rfl, h9, hkey]

end Generic

end ZFC

end SetModel
