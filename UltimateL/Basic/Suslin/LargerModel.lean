module

public import UltimateL.Basic.Determinacy.DependentChoice
public import UltimateL.Basic.Determinacy.Wadge
public import UltimateL.Basic.HODWoodin.ConeInaccessible
public import UltimateL.Basic.OrdinalDefinability.InL
public import UltimateL.Basic.Suslin.SuslinTrees

/-!
# Sets of reals that are not Suslin, and a larger model

* `AD.exists_not_isSuslin`: let `A` be a set in a model of ZF and the axiom of determinacy in which every set of reals is ordinal definable from `A` and a real. Then some set of reals is not
  Suslin. The example is the set of the pairs `⟨x, y⟩` of reals such that `y` is not ordinal definable from `A` and `x`. For each `x` there is such a `y`, because a well-ordered set of reals is
  countable (`AD.exists_not_isOD`). If the set were Suslin, a uniformizing function would be ordinal definable from `A` and a real `r`, and its value at `r` would be so as well.
* `CodesRel R ψ B`: the set of reals `R` codes the relations `ψ_n(x) ≤ ψ_n(y)` of the semiscale `ψ` on `B`. A model of ZF with the same reals that contains `B` and `R` has a semiscale on `B`
  (`EndEmb.exists_isSemiscale`).
* `InL.ad`: `L(A, ℝ)` satisfies AD if its sets of reals are universally Baire and there are arbitrarily large Woodin cardinals.
* `EndEmb.IsLarger`: a model `W` of ZF is a transitive class of a model of ZF, AD and DC with the same reals and ordinals in which all sets of reals of `W` are Suslin and co-Suslin.
  `IsUB.exists_larger`: such a model exists for `W = L(A, ℝ)`, `A` universally Baire, if the sets of reals of `L(ℝ, Γ^∞)` are universally Baire and universally Baire sets carry semiscales with
  universally Baire relations. Some universally Baire set `B` is not in `W`, by `AD.exists_not_isSuslin`, and by the Wadge lemma every set of reals of `W` is a continuous preimage of `B`. The larger
  model is `L(C, ℝ)`, where `C` codes `B` and the relations of semiscales on `B` and on its complement.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*.
-/

@[expose] public section

namespace SetModel

universe u v

section NotSuslin

variable {V : Type u} [L.Structure V] [IsZF V]

/-! ### A set of reals that is not Suslin -/

/-- The set of the reals is not countable. -/
theorem not_Rl_leC_omega : ¬ Rl V ≼ᶜ omega := fun h => by
  obtain ⟨f, -, h1, h2⟩ := exists_enum_omega (cstR (∅ : V)) h
  have hf : ∀ k, k ∈ (omega : V) → app f k ∈ Rl V := fun k hk => (h1 k hk).elim id fun h3 => h3 ▸ cstR_mem empty_mem_omega
  have hd : ∀ k, k ∈ (omega : V) → app (lam omega fun k => succ (app (app f k) k)) k = succ (app (app f k) k) := fun k hk => app_lam hk
  obtain ⟨k, hk, h3⟩ := h2 (lam omega fun k => succ (app (app f k) k)) (mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by
    rw [hd k hk]; exact succ_mem_omega ((mem_Rl.1 (hf k hk)).app_mem hk)))
  have h4 := hd k hk
  rw [← h3] at h4
  have h5 : app (app f k) k ∈ succ (app (app f k) k) := mem_succ.2 (.inr rfl)
  rw [← h4] at h5
  exact mem_irrefl _ h5

/-- Under AD, not all reals are ordinal definable from one parameter. -/
theorem AD.exists_not_isOD (h : AD V) (P : V) : ∃ y, y ∈ Rl V ∧ ¬ IsOD P y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨α, hα, h1⟩ := exists_leC_ord_of_isOD hcon
  exact not_Rl_leC_omega (h.countable_of_leC_ord (.refl _) hα h1)

/-- **Some set of reals is not Suslin**, if AD holds and every set of reals is ordinal definable from `A` and a real. -/
theorem AD.exists_not_isSuslin (h : AD V) {A : V} (hA : ∀ E, E ⊆ Rl V → IsODR A E) : ∃ E, E ⊆ Rl V ∧ ¬ IsSuslin E := by
  have hm : ∀ v, v ∈ sep (Rl V) (fun v => ¬ IsOD (opair A (evn v)) (odd v)) ↔ v ∈ Rl V ∧ ¬ IsOD (opair A (evn v)) (odd v) := fun v => mem_sep
  refine ⟨sep (Rl V) fun v => ¬ IsOD (opair A (evn v)) (odd v), fun v hv => ((hm v).1 hv).1, fun hE => ?_⟩
  obtain ⟨F, hF, h1⟩ := hE.exists_unif
  obtain ⟨r, hr, h2⟩ := hA F fun v hv => ((hm v).1 (hF v hv)).1
  obtain ⟨y, hy, h3⟩ := h.exists_not_isOD (opair A r)
  obtain ⟨z, ⟨hz, h4⟩, h5⟩ := h1 r hr ⟨y, hy, (hm _).2 ⟨jn_mem hr hy, by rwa [evn_jn hr hy, odd_jn hr hy]⟩⟩
  have h6 := ((hm _).1 (hF _ h4)).2
  rw [evn_jn hr hz, odd_jn hr hz] at h6
  refine h6 (IsOD.of_UP (Φ := fun A c z => z ∈ Rl A ∧ jn (c 0) z ∈ c 1) (by prove_up) (c := ![r, F]) (fun i => ?_) fun y => ⟨fun h7 => h5 y h7, fun h7 => h7 ▸ ⟨hz, h4⟩⟩)
  fin_cases i
  · exact .of_opair_right (.self r)
  · exact h2

end NotSuslin

/-! ### Semiscales in a submodel -/

/-- `e` embeds `W` as a transitive class in a model `W'` of ZF, AD and DC that has the same reals and the same ordinals, and every set of reals of `W` is Suslin and co-Suslin in `W'`. -/
structure EndEmb.IsLarger {W : Type u} {W' : Type v} [L.Structure W] [L.Structure W'] [IsZF W] [IsZF W'] (e : EndEmb W W') : Prop where
  ad : AD W'
  dc : DC W'
  rl : e (Rl W) = Rl W'
  ord : ∀ α, IsOrd α → ∃ β, e β = α
  scs : ∀ E, E ⊆ Rl W → SCS (e E)

section Sub

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

/-- The set of reals `R` codes the relations of the semiscale `ψ` on `B`. -/
def CodesRel (R ψ B : W) : Prop := ∀ n x y, n ∈ (omega : W) → x ∈ B → y ∈ B → (jn (cstR n) (jn x y) ∈ R ↔ app (app ψ n) x ⊆ app (app ψ n) y)

@[defn] protected theorem DP.codesRel {n : ℕ} {f g h : (Fin n → W) → W} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => CodesRel (f c) (g c) (h c) := by
  unfold SetModel.CodesRel; prove_def

/-- **A semiscale whose relations belong to a submodel gives a semiscale in the submodel.** -/
theorem EndEmb.exists_isSemiscale (hR : e (Rl W) = Rl U) {B R : W} {ψ : U} (hψ : IsSemiscale ψ (e B)) (h : CodesRel (e R) ψ (e B)) :
    ∃ ψ', IsSemiscale ψ' B ∧ CodesRel R ψ' B := by
  have hB : B ⊆ Rl W := e.subset_iff.1 (by rw [hR]; exact hψ.sub)
  have h1 : ∀ n x y, n ∈ (omega : W) → x ∈ B → y ∈ B → (jn (cstR n) (jn x y) ∈ R ↔ app (app ψ (e n)) (e x) ⊆ app (app ψ (e n)) (e y)) := fun n x y hn hx hy => by
    rw [← h _ _ _ (e.mem_omega_iff.2 hn) (e.mem_iff.2 hx) (e.mem_iff.2 hy), ← e.map_jn (hB x hx) (hB y hy), ← e.map_cstR,
      ← e.map_jn (cstR_mem hn) (jn_mem (hB x hx) (hB y hy)), e.mem_iff]
  have hO : ∀ n x, n ∈ (omega : W) → x ∈ B → IsOrd (app (app ψ (e n)) (e x)) := fun n x hn hx => hψ.isOrd _ _ (e.mem_omega_iff.2 hn) (e.mem_iff.2 hx)
  obtain ⟨ψ', hψ', h2⟩ := exists_fn_of_unique (R := fun n g => (∃ α, IsNm B g α) ∧ ∀ x y, x ∈ B → y ∈ B → (jn (cstR n) (jn x y) ∈ R ↔ app g x ⊆ app g y))
      (omega : W) (fun n hn => by
    obtain ⟨g, α, hg, h2⟩ := exists_norm (X := B) (R := fun x y => jn (cstR n) (jn x y) ∈ R) (fun x y hx hy => by
        rw [h1 n x y hn hx hy, h1 n y x hn hy hx]; exact ((hO n x hn hx).mem_or_subset (hO n y hn hy)).imp_left ((hO n y hn hy).1 _))
      (fun x y z hx hy hz => by rw [h1 n x y hn hx hy, h1 n y z hn hy hz, h1 n x z hn hx hz]; exact Subset.trans)
      fun C hC ⟨x₀, hx₀⟩ => by
        obtain ⟨α, -, ⟨z, hz, h3⟩, h4⟩ := (hO n x₀ hn (hC _ hx₀)).exists_least (P := fun α => ∃ z, z ∈ e C ∧ app (app ψ (e n)) z = α)
          ⟨e x₀, e.mem_iff.2 hx₀, rfl⟩
        obtain ⟨x, hx, rfl⟩ := e.mem_map.1 hz
        refine ⟨x, hx, fun y hy => (h1 n x y hn (hC x hx) (hC y hy)).2 ?_⟩
        rw [h3, ← (hO n y hn (hC y hy)).not_mem_iff (h3 ▸ hO n x hn (hC x hx))]
        exact fun h5 => h4 _ h5 ⟨e y, e.mem_iff.2 hy, rfl⟩
    exact ⟨g, ⟨α, hg⟩, h2⟩) fun n _ g g' ⟨⟨α, hg⟩, h2⟩ ⟨⟨α', hg'⟩, h3⟩ => (hg.unique hg' fun x y hx hy => by rw [← h2 x y hx hy, h3 x y hx hy]).1
  have h3 : ∀ n x y, n ∈ (omega : W) → x ∈ B → y ∈ B → app (app ψ' n) x = app (app ψ' n) y → app (app ψ (e n)) (e x) = app (app ψ (e n)) (e y) := fun n x y hn hx hy h4 => by
    have h5 := (h2 n hn).2
    exact Subset.antisymm ((h1 n x y hn hx hy).1 ((h5 x y hx hy).2 (h4 ▸ Subset.refl _))) ((h1 n y x hn hy hx).1 ((h5 y x hy hx).2 (h4 ▸ Subset.refl _)))
  refine ⟨ψ', ⟨hB, fun n hn => ?_, fun n x hn hx => ?_, fun s x hs hx hc hv => ?_⟩, fun n x y hn hx hy => (h2 n hn).2 x y hx hy⟩
  · obtain ⟨⟨α, hg⟩, -⟩ := h2 n hn
    exact hg.2.1.isFn
  · obtain ⟨⟨α, hg⟩, -⟩ := h2 n hn
    exact hg.1.mem (hg.2.1.app_mem hx)
  · refine e.mem_iff.1 (hψ.lim (e s) (e x) (by rw [← e.map_omega, e.isFunc_iff]; exact hs) (e.mem_Rl_iff.2 hx) (fun k hk => ?_) fun n hn => ?_)
    · obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
      obtain ⟨N, hN, h4⟩ := hc k hk'
      refine ⟨e N, e.mem_omega_iff.2 hN, fun i hi hNi => ?_⟩
      obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
      rw [← e.map_app, ← e.map_app, h4 i hi' (e.subset_iff.1 hNi), e.map_app]
    · obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
      obtain ⟨N, hN, h4⟩ := hv n hn'
      refine ⟨e N, e.mem_omega_iff.2 hN, fun i hi hNi => ?_⟩
      obtain ⟨i, hi', rfl⟩ := e.exists_omega hi
      rw [← e.map_app, ← e.map_app]
      exact h3 n _ _ hn' (hs.app_mem hi') (hs.app_mem hN) (h4 i hi' (e.subset_iff.1 hNi))

/-- A continuous function belongs to every submodel with the same reals. -/
theorem EndEmb.exists_isCts (hR : e (Rl W) = Rl U) {f : U} (hf : IsCts f) : ∃ g, IsCts g ∧ e g = f := by
  obtain ⟨c, hc, h1⟩ := exists_code_cts hf
  rw [← hR] at hc
  obtain ⟨c, -, rfl⟩ := e.mem_map.1 hc
  have h2 : e (lam (Rl W) (cf c)) = f := by
    rw [e.map_lam (F' := cf (e c)) fun x _ => e.map_cf c x, hR]; exact lam_cf_eq hf h1
  exact ⟨_, (e.isCts_iff hR).1 (by rwa [h2]), h2⟩

end Sub

/-! ### The larger model -/

section Larger

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V]

omit [Countable V] in
/-- Universally Baire sets are determined if there are arbitrarily large Woodin cardinals. -/
theorem ManyWoodin.isDet (hW : ManyWoodin V) {E : V} (hE : IsUB E) : IsDet omega evs E := by
  obtain ⟨δ', -, hδ'⟩ := hW ∅ isOrd_empty
  obtain ⟨δ, h, hδ⟩ := hW δ' hδ'.hasStrongEmb.1.1.1.1
  exact hE.isDet hδ.hasStrongEmb hδ'.hasStrongEmb h evs

variable {A : V}

omit [Countable V] in
/-- **`L(A, ℝ)` satisfies the axiom of determinacy** if its sets of reals are universally Baire and there are arbitrarily large Woodin cardinals. -/
theorem InL.ad (hW : ManyWoodin V) (h : ∀ E, InL (opair A (Rl V)) E → E ⊆ Rl V → IsUB E) : AD (classSub (InL (opair A (Rl V)))) := fun E hE =>
  ((InL.emb (opair A (Rl V))).isDet_iff fun _ hx => InL.exists_real A hx).1
    (hW.isDet (h _ E.2 (by have h1 := (InL.emb (opair A (Rl V))).subset_iff.2 hE; rwa [InL.emb_apply, InL.emb_apply, InL.coe_Rl] at h1)))

omit [Countable V] in
/-- One universally Baire set codes three others. -/
theorem IsUB.exists_join {B R₁ R₂ : V} (hB : IsUB B) (hR₁ : IsUB R₁) (hR₂ : IsUB R₂) :
    ∃ C : V, IsUB C ∧ ∀ x y z, x ∈ Rl V → y ∈ Rl V → z ∈ Rl V → (jn x (jn y z) ∈ C ↔ x ∈ B ∧ y ∈ R₁ ∧ z ∈ R₂) := by
  have he : ∀ x, x ∈ Rl V → app (lam (Rl V) fun x => evn x) x = evn x := fun x hx => app_lam hx
  have ho : ∀ x, x ∈ Rl V → app (lam (Rl V) fun x => odd x) x = odd x := fun x hx => app_lam hx
  refine ⟨_, (hB.pre isCts_evn).inter ((hR₁.pre (isCts_evn.comp isCts_odd)).inter (hR₂.pre (isCts_odd.comp isCts_odd))), fun x y z hx hy hz => ?_⟩
  have h3 := jn_mem hy hz
  have h4 := jn_mem hx h3
  rw [mem_inter, mem_inter, mem_pre, mem_pre, mem_pre, app_lam h4, app_lam h4, ho _ h4, app_lam h4, ho _ h4,
    odd_jn hx h3, he _ h3, ho _ h3, evn_jn hx h3, evn_jn hy hz, odd_jn hy hz]
  simp only [h4, true_and]

/-- **A larger model.** Let the sets of reals of `L(ℝ, Γ^∞)` be universally Baire, let there be arbitrarily large Woodin cardinals, and let every universally Baire set carry a semiscale whose
relations are coded by a universally Baire set. Then for every universally Baire set `A` there is a universally Baire set `B` such that `L(A, ℝ) ⊆ L(B, ℝ)`, and every set of reals of `L(A, ℝ)` is
Suslin and co-Suslin in `L(B, ℝ)`. -/
theorem IsUB.exists_larger (hW : ManyWoodin V) (hS : ∀ E, InL (opair (Rl V) (uBs V)) E → E ⊆ Rl V → IsUB E)
    (hsc : ∀ B : V, IsUB B → ∃ R, IsUB R ∧ ∃ ψ, IsSemiscale ψ B ∧ CodesRel R ψ B) (hA : IsUB A) :
    ∃ B : V, IsUB B ∧ ∃ h : ∀ z, InL (opair A (Rl V)) z → InL (opair B (Rl V)) z, (clsEmb h fun _ _ hx hy => hx.mem hy).IsLarger := by
  have hSA : ∀ C : V, IsUB C → ∀ F, InL (opair C (Rl V)) F → F ⊆ Rl V → IsUB F := fun C hC F hF hFR => hS F (hC.inL hF) hFR
  obtain ⟨e, hev⟩ : ∃ e : EndEmb (classSub (InL (opair A (Rl V)))) V, ∀ z, e z = z := ⟨InL.emb _, fun _ => rfl⟩
  have he : e (Rl _) = Rl V := (hev _).trans (InL.coe_Rl A)
  -- a universally Baire set `B` that is not in `L(A, ℝ)`
  obtain ⟨B, hB, hBA⟩ : ∃ B : V, IsUB B ∧ ¬ InL (opair A (Rl V)) B := by
    by_contra hcon
    push Not at hcon
    have h1 := InL.ad hW (hSA A hA)
    obtain ⟨E, hE, h2⟩ := h1.exists_not_isSuslin (A := InL.set A) fun E _ => InL.isODR hA.1 E
    have h3 := e.subset_iff.2 hE
    rw [he] at h3
    obtain ⟨R, hR, ψ, hψ, h4⟩ := hsc _ (hSA A hA (e E) (by rw [hev]; exact E.2) h3)
    obtain ⟨ψ', h5, -⟩ := e.exists_isSemiscale he (B := E) (R := ⟨R, hcon R hR⟩) hψ (by rwa [hev])
    exact h2 (h5.isSuslin h1.ccRl)
  -- the sets of reals of `L(A, ℝ)` are continuous preimages of `B`
  have hWa : ∀ F, InL (opair A (Rl V)) F → F ⊆ Rl V → ∃ f, IsCts f ∧ F = SetModel.pre (Rl V) f B := fun F hF hFR => by
    refine (IsUB.wadge hW (hSA A hA F hF hFR) hB).resolve_right fun ⟨f, hf, h1⟩ => hBA ?_
    obtain ⟨g, -, rfl⟩ := e.exists_isCts he hf
    have h2 : e (SetModel.pre (Rl _) g (Rl _ \ ⟨F, hF⟩)) = B := by rw [e.map_pre, e.map_sdiff, he, hev ⟨F, hF⟩, h1]
    rw [← h2, hev]; exact (SetModel.pre (Rl _) g (Rl _ \ ⟨F, hF⟩)).2
  obtain ⟨R₁, hR₁, ψ₁, hψ₁, h1⟩ := hsc B hB
  obtain ⟨R₂, hR₂, ψ₂, hψ₂, h2⟩ := hsc _ hB.compl
  obtain ⟨b, hb⟩ : ∃ b, b ∈ B := by
    by_contra h3
    push Not at h3
    refine hBA ?_
    rw [eq_empty_iff.2 h3, ← e.map_empty, hev]
    exact (∅ : classSub (InL (opair A (Rl V)))).2
  obtain ⟨c, hc⟩ : ∃ c, c ∈ Rl V \ B := by
    by_contra h3
    push Not at h3
    refine hBA ((Subset.antisymm hB.1 fun x hx => ?_ : B = Rl V) ▸ inL_right _ _)
    by_contra h4
    exact h3 x (mem_sdiff.2 ⟨hx, h4⟩)
  have hbR := hB.1 b hb
  have hcR := (mem_sdiff.1 hc).1
  have h0 := empty_mem_omega (V := V)
  obtain ⟨r₁, hr₁⟩ : ∃ r, r ∈ R₁ := ⟨_, (h1 ∅ b b h0 hb hb).2 (Subset.refl _)⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r, r ∈ R₂ := ⟨_, (h2 ∅ c c h0 hc hc).2 (Subset.refl _)⟩
  have hr₁R := hR₁.1 _ hr₁
  have hr₂R := hR₂.1 _ hr₂
  obtain ⟨C, hC, hmC⟩ := hB.exists_join hR₁ hR₂
  obtain ⟨e', hev'⟩ : ∃ e : EndEmb (classSub (InL (opair C (Rl V)))) V, ∀ z, e z = z := ⟨InL.emb _, fun _ => rfl⟩
  have he' : e' (Rl _) = Rl V := (hev' _).trans (InL.coe_Rl C)
  have hpre : ∀ {f D : V}, IsCts f → InL (opair C (Rl V)) D → ∃ g D', IsCts g ∧ e' D' = D ∧ e' (SetModel.pre (Rl _) g D') = SetModel.pre (Rl V) f D := fun {f D} hf hD => by
    obtain ⟨g, hg, rfl⟩ := e'.exists_isCts he' hf
    exact ⟨g, ⟨D, hD⟩, hg, hev' _, by rw [e'.map_pre, he', hev' ⟨D, hD⟩]⟩
  have hget : ∀ {f D : V}, IsCts f → D ⊆ Rl V → (∀ x, x ∈ Rl V → (app f x ∈ C ↔ x ∈ D)) → ∃ d, e' d = D := fun {f D} hf hD h3 => by
    obtain ⟨g, D', -, -, h4⟩ := hpre hf (inL_left C (Rl V))
    exact ⟨_, h4.trans (SetModel.ext fun x => mem_pre.trans ⟨fun ⟨hx, h5⟩ => (h3 x hx).1 h5, fun hx => ⟨hD x hx, (h3 x (hD x hx)).2 hx⟩⟩)⟩
  obtain ⟨b', hb'⟩ := hget (isCts_jn_left (jn_mem hr₁R hr₂R)) hB.1 fun x hx => by
    rw [app_lam hx, hmC x r₁ r₂ hx hr₁R hr₂R, and_iff_left ⟨hr₁, hr₂⟩]
  obtain ⟨s₁, hs₁⟩ := hget ((isCts_jn_right hbR).comp (isCts_jn_left hr₂R)) hR₁.1 fun x hx => by
    rw [app_lam hx, app_lam hx, app_lam (jn_mem hx hr₂R), hmC b x r₂ hbR hx hr₂R, and_iff_right hb, and_iff_left hr₂]
  obtain ⟨s₂, hs₂⟩ := hget ((isCts_jn_right hbR).comp (isCts_jn_right hr₁R)) hR₂.1 fun x hx => by
    rw [app_lam hx, app_lam hx, app_lam (jn_mem hr₁R hx), hmC b r₁ x hbR hr₁R hx, and_iff_right hb, and_iff_right hr₁]
  have had := InL.ad hW (hSA C hC)
  -- `B` is Suslin and co-Suslin in `L(C, ℝ)`
  have hbS : SCS b' := by
    obtain ⟨ψ, h3, -⟩ := e'.exists_isSemiscale he' (B := b') (R := s₁) (ψ := ψ₁) (by rwa [hb']) (by rwa [hb', hs₁])
    obtain ⟨ψ', h4, -⟩ := e'.exists_isSemiscale he' (B := Rl _ \ b') (R := s₂) (ψ := ψ₂) (by rwa [e'.map_sdiff, he', hb'])
      (by rwa [e'.map_sdiff, he', hb', hs₂])
    exact ⟨h3.isSuslin had.ccRl, h4.isSuslin had.ccRl⟩
  have hWb : ∀ F, InL (opair A (Rl V)) F → F ⊆ Rl V → ∃ d, SCS d ∧ e' d = F := fun F hF hFR => by
    obtain ⟨f, hf, rfl⟩ := hWa F hF hFR
    obtain ⟨g, hg, rfl⟩ := e'.exists_isCts he' hf
    exact ⟨_, hbS.pre hg, by rw [e'.map_pre, he', hb']⟩
  have hAC : InL (opair C (Rl V)) A := by
    obtain ⟨d, -, h3⟩ := hWb A (inL_left _ _) hA.1
    rw [← h3, hev']; exact d.2
  have hsub : ∀ z, InL (opair A (Rl V)) z → InL (opair C (Rl V)) z := fun z => InL.trans (InL.opair_mem hAC (inL_right _ _))
  have hcl : ∀ z, e' (clsEmb hsub (fun _ _ hx hy => hx.mem hy) z) = e z := fun z => by rw [hev', hev, coe_clsEmb]
  refine ⟨C, hC, hsub, had, InL.dc hC.1, e'.inj ((hcl _).trans (he.trans he'.symm)),
    fun α hα => ⟨⟨α, InL.ord _ ?_⟩, Subtype.ext (coe_clsEmb _ _ _)⟩, fun E hE => ?_⟩
  · rw [← hev' α]; exact e'.isOrd_iff.2 hα
  · have h3 := e.subset_iff.2 hE
    rw [he, hev] at h3
    obtain ⟨d, hd, h4⟩ := hWb E E.2 h3
    rwa [← e'.inj (h4.trans ((hev E).symm.trans (hcl E).symm))]

end Larger
end SetModel
