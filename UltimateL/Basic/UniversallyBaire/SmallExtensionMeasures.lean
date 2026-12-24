module

public import UltimateL.Basic.StationaryTower.OmegaClosed
public import UltimateL.Basic.UniversallyBaire.MeasureSystem

/-!
# Complete ultrafilters in small generic extensions

Let `U` be an ultrafilter of `V` on `V_κ` that is closed under intersections of families that are indexed by elements of `V_κ` (`IsCM`), let `ℙ ∈ V_κ`, and let `G` be `V`-generic for `ℙ`.

* `Generic.exists_mem_subset`: for each family of sets in `V[G]` that is indexed by the reals there is a set of `U` that is contained in all sets of the
  family that belong to `U`.
* `Generic.exists_mem_agree`: a function of `V[G]` on `V_κ` with values in `V` agrees with a function of `V` on a set of `U`.
* `Generic.exists_uniform`: for a sequence `σ ∈ V[G]` of such ultrafilters there are sets `B(s) ∈ σ(s(n))`, for the finite sequences `s` of length
  `n + 1`, such that `⟨B(e ↾ (n + 1))⟩` has no thread unless `⟨σ(e(n))⟩` is countably complete (`CC`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V] {ℙ : ForcingNotion V} {κ : V}

theorem IsCM.self_mem {Y U : V} (hU : IsCM κ Y U) (h0 : ∅ ∈ Vs κ) : Y ∈ U := by
  have h1 := hU.inter ∅ ∅ h0 fun i hi => (notMem_empty i hi).elim
  exact hU.up _ _ h1 (fun y hy => ((mem_sep).1 hy).1) (Subset.refl _)

theorem IsCM.inter_mem {Y U Z Z' : V} (hκ : IsLim κ) (hω : omega ∈ κ) (hU : IsCM κ Y U) (hZ : Z ∈ U) (hZ' : Z' ∈ U) : Z ∩ Z' ∈ U := by
  let F : V := lam (succ (succ ∅)) fun i => sep (Z ∪ Z') fun y => (i = ∅ → y ∈ Z) ∧ (i ≠ ∅ → y ∈ Z')
  have h0 : (∅ : V) ∈ succ (succ ∅) := mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))
  have h1 : succ (∅ : V) ∈ succ (succ ∅) := mem_succ.2 (.inr rfl)
  have hF : ∀ i, i ∈ succ (succ (∅ : V)) → ∀ y, y ∈ app F i ↔ (y ∈ Z ∨ y ∈ Z') ∧ (i = ∅ → y ∈ Z) ∧ (i ≠ ∅ → y ∈ Z') := fun i hi y => by
    rw [show app F i = _ from app_lam hi, mem_sep, mem_union]
  have hF0 : app F ∅ = Z := SetModel.ext fun y => by
    rw [hF _ h0]; exact ⟨fun h => h.2.1 rfl, fun h => ⟨.inl h, fun _ => h, fun h' => (h' rfl).elim⟩⟩
  have hF1 : ∀ i, i ∈ succ (succ (∅ : V)) → i ≠ ∅ → app F i = Z' := fun i hi hne => SetModel.ext fun y => by
    rw [hF _ hi]; exact ⟨fun h => h.2.2 hne, fun h => ⟨.inr h, fun h' => (hne h').elim, fun _ => h⟩⟩
  have h2 : succ (succ (∅ : V)) ∈ Vs κ := ord_mem_Vs hκ (hκ.1.trans (succ_mem_omega (succ_mem_omega empty_mem_omega)) hω)
  have h3 := hU.inter _ F h2 fun i hi => by
    by_cases h : i = ∅
    · rw [h, hF0]; exact hZ
    · rw [hF1 i hi h]; exact hZ'
  refine hU.up _ _ h3 (fun y hy => ?_) fun y hy => hU.sub _ hZ y (mem_inter.1 hy).1
  obtain ⟨-, h4⟩ := (mem_sep).1 hy
  exact mem_inter.2 ⟨by rw [← hF0]; exact h4 _ h0, by rw [← hF1 _ h1 (succ_ne_empty _)]; exact h4 _ h1⟩

theorem IsFunc.mem_fins_omega {s n : V} (hs : IsFunc s (succ n) (omega : V)) (hn : n ∈ (omega : V)) : s ∈ fins (prod (omega : V) omega) := by
  refine fins_mono (fun z hz => ?_) _ (hs.mem_fins (succ_mem_omega hn))
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
  exact opair_mem_prod.2 ⟨mem_omega_subset (succ_mem_omega hn) a ha, hb⟩

namespace Generic

variable (G : Generic ℙ)

/-- The relation "`p` forces that the value of `F` at the set with the name `τ` is `f`". -/
theorem exists_decides_sel (F : G.Ext) : ∃ Q : V → V → V → Prop, (DP fun c : Fin 3 → V => Q (c 0) (c 1) (c 2)) ∧
    ∀ τ f, (∃ p, p ∈ G ∧ Q p τ f) ↔ app F (G.sel τ) = G.chkEmb f := by
  obtain ⟨Fn, rfl⟩ := G.val_surjective F
  obtain ⟨χ, hχ⟩ : UP.{u} fun A (c : Fin 3 → A) => app (c 0) (c 1) = c 2 := by prove_up
  refine ⟨fun p τ f => Forces ℙ.P ℙ.R χ p ![Fn, selN τ, chk f], DP.forces χ (.const _) (.const _) (.var 0) fun j => ?_, fun τ f => ?_⟩
  · fin_cases j
    · exact .const _
    · exact DT.selN (.var 1)
    · exact DT.chk (.var 2)
  · have h1 := G.realize_iff χ ![Fn, selN τ, chk f]
    rw [show (fun j => G.val ((![Fn, selN τ, chk f] : Fin 3 → V) j)) = ![G.val Fn, G.sel τ, G.chkEmb f] from by
      funext j; fin_cases j <;> rfl] at h1
    exact h1.symm.trans (hχ ⟨G.Ext⟩ ![G.val Fn, G.sel τ, G.chkEmb f]).symm

/-- Every set in the extension of elements of a set `X ∈ V` has a name that is a subset of `X × ℙ`. -/
theorem exists_sel_eq {X : V} {x : G.Ext} (hx : x ⊆ G.chkEmb X) : ∃ τ, τ ⊆ prod X ℙ.P ∧ G.sel τ = x := by
  obtain ⟨Q, hQ, hQ'⟩ := G.exists_decides_mem x
  have hQd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  have hτ : ∀ w, w ∈ sep (prod X ℙ.P) (fun w => Q (psnd w) (pfst w)) ↔ w ∈ prod X ℙ.P ∧ Q (psnd w) (pfst w) := fun w => mem_sep
  refine ⟨sep (prod X ℙ.P) fun w => Q (psnd w) (pfst w), fun w hw => ((hτ w).1 hw).1, SetModel.ext fun y => ?_⟩
  rw [G.mem_sel]
  constructor
  · rintro ⟨w, p, h1, hp, rfl⟩
    have h2 := ((hτ _).1 h1).2
    rw [pfst_opair, psnd_opair] at h2
    exact (hQ' w).1 ⟨p, hp, h2⟩
  · intro hy
    obtain ⟨w, hw, rfl⟩ := G.chkEmb.mem_map.1 (hx y hy)
    obtain ⟨p, hp, h1⟩ := (hQ' w).2 hy
    exact ⟨w, p, (hτ _).2 ⟨opair_mem_prod.2 ⟨hw, G.mem_P hp⟩, by rw [pfst_opair, psnd_opair]; exact h1⟩, hp, rfl⟩

variable (hκ : IsLim κ) (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ) {U : V} (hU : IsCM κ (Vs κ) U)

include hκ hω hP hU

omit hκ hω hP hU

/-- If `⟨σ(e(n))⟩` is not countably complete, then `b` is a sequence of sets without a thread that witnesses it. -/
def Wit (σ e b : V) : Prop :=
  ¬ CC (lam omega fun n => app σ (app e n)) → (∀ n, n ∈ (omega : V) → app b n ∈ app σ (app e n)) ∧ ¬ Thr b

@[defn] protected theorem DP.wit {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => Wit (f c) (g c) (h c) := by
  unfold Wit; prove_def

theorem exists_wit (σ e : V) : ∃ b, Wit σ e b := by
  by_cases h : CC (lam omega fun n => app σ (app e n))
  · exact ⟨∅, fun h' => (h' h).elim⟩
  · have h' := h
    unfold CC at h'
    push Not at h'
    obtain ⟨b, h1, h2⟩ := h'
    exact ⟨b, fun _ => ⟨fun n hn => by have := h1 n hn; rwa [app_lam hn] at this, h2⟩⟩

/-- `Z` is a lower bound of the witnesses `β(e)` for the sequences `e` that extend `s`. -/
def Low (σ β s Z : V) : Prop := ∀ n, n ∈ (omega : V) → IsFunc s (succ n) omega → Z ∈ app σ (app s n) ∧
  ∀ e, e ∈ Rl V → rst e (succ n) = s → ¬ CC (lam omega fun n => app σ (app e n)) → Z ⊆ app (app β e) n

@[defn] protected theorem DP.low {n : ℕ} {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => Low (f c) (g c) (h c) (k c) := by unfold Low; prove_def

end Generic

end ZF

section ZFC

variable [IsZFC V] {ℙ : ForcingNotion V} {κ : V}

namespace Generic

variable (G : Generic ℙ)

variable (hκ : IsLim κ) (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ) {U : V} (hU : IsCM κ (Vs κ) U)

include hκ hω hP hU

/-- **Uniform lower bounds.** -/
theorem exists_mem_subset (F : G.Ext) : ∃ Z, Z ∈ U ∧ ∀ r, IsFunc r omega omega → app F r ∈ G.chkEmb U → G.chkEmb Z ⊆ app F r := by
  obtain ⟨Q, hQ, hQ'⟩ := G.exists_decides_sel F
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => (hQ.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  have hωV : (omega : V) ∈ Vs κ := ord_mem_Vs hκ hω
  have hI : prod (power (prod (prod omega omega) ℙ.P)) ℙ.P ∈ Vs κ := prod_mem_Vs hκ (power_mem_Vs hκ (prod_mem_Vs hκ (prod_mem_Vs hκ hωV hωV) hP)) hP
  have h0 : ∅ ∈ Vs κ := isTrans_mem_Vs hκ (fun z hz => (notMem_empty z hz).elim) hP
  obtain ⟨F₀, -, hF₀⟩ := exists_fn (R := fun z Z => Z ∈ U ∧ ((∃ Z, Z ∈ U ∧ Q (psnd z) (pfst z) Z) → Q (psnd z) (pfst z) Z)) (prod (power (prod (prod omega omega) ℙ.P)) ℙ.P) fun z _ => by
    by_cases h : ∃ Z, Z ∈ U ∧ Q (psnd z) (pfst z) Z
    · obtain ⟨Z, h1, h2⟩ := h; exact ⟨Z, h1, fun _ => h2⟩
    · exact ⟨_, hU.self_mem h0, fun h' => (h h').elim⟩
  refine ⟨_, hU.inter _ F₀ hI fun i hi => (hF₀ i hi).1, fun r hr hrU => ?_⟩
  obtain ⟨Z, hZ, h1⟩ := G.chkEmb.mem_map.1 hrU
  obtain ⟨τ, hτ, rfl⟩ := G.exists_sel_eq (X := prod omega omega) (x := r) (by rw [G.chkEmb.map_prod, G.chkEmb.map_omega]; exact hr.1)
  obtain ⟨p, hp, h2⟩ := (hQ' τ Z).2 h1
  have hz : opair τ p ∈ prod (power (prod (prod omega omega) ℙ.P)) ℙ.P := opair_mem_prod.2 ⟨mem_power.2 hτ, G.mem_P hp⟩
  have h3 := (hF₀ _ hz).2 (by rw [pfst_opair, psnd_opair]; exact ⟨Z, hZ, h2⟩)
  rw [pfst_opair, psnd_opair] at h3
  rw [(hQ' τ _).1 ⟨p, hp, h3⟩, G.chkEmb.subset_iff]
  exact fun y hy => ((mem_sep).1 hy).2 _ hz

omit hω in
/-- **Agreement with functions of the ground model.** -/
theorem exists_mem_agree {f : G.Ext} (hf : ∀ u, u ∈ Vs κ → ∃ v, app f (G.chkEmb u) = G.chkEmb v) :
    ∃ Z f', Z ∈ U ∧ ∀ u, u ∈ Z → app f (G.chkEmb u) = G.chkEmb (app f' u) := by
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := G.exists_decides f
  have hQd : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) :=
    fun hf hg hh => (hQ.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption)
  have h0 : ∅ ∈ Vs κ := isTrans_mem_Vs hκ (fun z hz => (notMem_empty z hz).elim) hP
  let Yp : V → V := fun p => sep (Vs κ) fun u => ∃ v, Q p u v
  have hYp : ∀ p u, u ∈ Yp p ↔ u ∈ Vs κ ∧ ∃ v, Q p u v := fun p u => mem_sep
  have hYpd : DT fun c : Fin 1 → V => Yp (c 0) := by prove_def
  have hYpd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => Yp (f c) := fun hf => hYpd.subst (t := ![_]) fun i => by fin_cases i; exact hf
  obtain ⟨p, hp, h1⟩ := G.meets' (D := fun p => Yp p ∈ U ∨ ∃ u, u ∈ Vs κ ∧ ∀ r, Le ℙ.P ℙ.R r p → ¬ ∃ v, Q r u v) (by prove_def) fun q hq => by
    by_cases h : ∃ u, u ∈ Vs κ ∧ ∀ r, Le ℙ.P ℙ.R r q → ¬ ∃ v, Q r u v
    · exact ⟨q, ℙ.isPoset.refl hq, .inr h⟩
    · push Not at h
      let I : V := sep ℙ.P fun r => Le ℙ.P ℙ.R r q
      have hI : ∀ r, r ∈ I ↔ r ∈ ℙ.P ∧ Le ℙ.P ℙ.R r q := fun r => mem_sep
      have hIF : ∀ r, r ∈ I → app (lam I Yp) r = Yp r := fun r hr => app_lam hr
      obtain ⟨r, hr, h1⟩ := hU.union I (lam I Yp) (isTrans_mem_Vs hκ (fun r hr => ((hI r).1 hr).1) hP) (fun r hr u hu => by
        rw [hIF r hr] at hu; exact ((hYp r u).1 hu).1) (hU.up _ _ (hU.self_mem h0) (fun u hu => (mem_sep).2 ⟨hu, by
          obtain ⟨r, hr, h1⟩ := h u hu
          exact ⟨r, (hI r).2 ⟨hr.1, hr⟩, by rw [hIF r ((hI r).2 ⟨hr.1, hr⟩)]; exact (hYp r u).2 ⟨hu, h1⟩⟩⟩) fun u hu => ((mem_sep).1 hu).1)
      rw [hIF r hr] at h1
      exact ⟨r, ((hI r).1 hr).2, .inl h1⟩
  have h2 : Yp p ∈ U := h1.resolve_right fun ⟨u, hu, h2⟩ => by
    obtain ⟨v, hv⟩ := hf u hu
    obtain ⟨r, hr, h3⟩ := (hQ1 u v).2 hv
    obtain ⟨t, -, h4, h5⟩ := G.dir hr hp
    exact h2 t h5 ⟨v, hQ2 _ _ _ _ h3 h4⟩
  obtain ⟨f', -, hf'⟩ := exists_fn (R := fun u v => Q p u v) (Yp p) fun u hu => ((hYp p u).1 hu).2
  exact ⟨_, f', h2, fun u hu => (hQ1 _ _).1 ⟨p, hp, hf' u hu⟩⟩

end Generic

namespace Generic

variable (G : Generic ℙ)

variable (hκ : IsLim κ) (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ) {U : V} (hU : IsCM κ (Vs κ) U)

include hκ hω hP hU

omit hκ hω hP hU

include hκ hω hP

theorem exists_low {σ β : G.Ext} (hσ : IsFunc σ omega (G.chkEmb (cms κ (Vs κ)))) (hβ : ∀ e, e ∈ Rl G.Ext → Wit σ e (app β e)) (s : G.Ext) : ∃ Z, Low σ β s Z := by
  by_cases h : ∃ n, n ∈ (omega : G.Ext) ∧ IsFunc s (succ n) omega
  · obtain ⟨n, hn, hs⟩ := h
    have hnn : n ∈ succ n := mem_succ.2 (.inr rfl)
    obtain ⟨U, hU, h1⟩ := G.chkEmb.mem_map.1 (hσ.app_mem (hs.app_mem hnn))
    obtain ⟨Z, hZ, h2⟩ := G.exists_mem_subset hκ hω hP (mem_cms.1 hU) (lam (Rl G.Ext) fun e => app (app β e) n)
    refine ⟨G.chkEmb Z, fun n' _ hs' => ?_⟩
    obtain rfl : n = n' := succ_inj (hs.dom_eq.symm.trans hs'.dom_eq)
    refine ⟨by rw [h1]; exact G.chkEmb.mem_iff.2 hZ, fun e he hes hcc => ?_⟩
    have h3 := h2 e (mem_Rl.1 he)
    rw [app_lam he] at h3
    refine h3 ?_
    rw [← h1, ← hes, (mem_Rl.1 he).app_rst (mem_omega_subset (succ_mem_omega hn)) hnn]
    exact (hβ e he hcc).1 n hn
  · exact ⟨∅, fun n hn hs => (h ⟨n, hn, hs⟩).elim⟩

/-- **Uniform witnesses against countable completeness.** -/
theorem exists_uniform {σ : G.Ext} (hσ : IsFunc σ omega (G.chkEmb (cms κ (Vs κ)))) : ∃ B : G.Ext,
    (∀ n s, n ∈ (omega : G.Ext) → IsFunc s (succ n) omega → app B s ∈ app σ (app s n)) ∧
      ∀ e, IsFunc e omega omega → ¬ CC (lam omega fun n => app σ (app e n)) → ¬ Thr (lam omega fun n => app B (rst e (succ n))) := by
  obtain ⟨β, -, hβ⟩ := exists_fn (R := fun e b => Wit σ e b) (Rl G.Ext) fun e _ => exists_wit σ e
  obtain ⟨B, -, hB⟩ := exists_fn (R := fun s Z => Low σ β s Z) (fins (prod omega omega)) fun s _ => G.exists_low hκ hω hP hσ hβ s
  have hB1 : ∀ n s, n ∈ (omega : G.Ext) → IsFunc s (succ n) omega → app B s ∈ app σ (app s n) ∧
      ∀ e, e ∈ Rl G.Ext → rst e (succ n) = s → ¬ CC (lam omega fun n => app σ (app e n)) → app B s ⊆ app (app β e) n := fun n s hn hs =>
    hB s (hs.mem_fins_omega hn) n hn hs
  refine ⟨B, fun n s hn hs => (hB1 n s hn hs).1, fun e he hcc ht => ?_⟩
  have h1 := (hβ e (mem_Rl.2 he) hcc).2
  refine h1 (ht.congr fun n hn => ?_)
  rw [app_lam hn]
  exact (hB1 n _ hn (he.rst (mem_omega_subset (succ_mem_omega hn)))).2 e (mem_Rl.2 he) rfl hcc

end Generic

end ZFC

end SetModel
