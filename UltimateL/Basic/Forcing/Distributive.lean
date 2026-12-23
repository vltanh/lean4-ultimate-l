module

public import UltimateL.Basic.Forcing.Closed
public import UltimateL.Basic.SetTheory.SmallSets
public import UltimateL.Basic.Forcing.Evaluate

/-!
# Distributivity of directed-closed forcing

Fewer than `κ` dense open sets of a `κ`-directed-closed forcing notion have a dense intersection
(`DirClosed.dense_inter`). So the forcing adds no function from a set of size less than `κ` to a set of the ground
model (`Generic.exists_eq_chk`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem DirClosed.dense_inter {κ P R I : V} (hκ : SmallCard κ) (hP : IsPoset P R) (hc : DirClosed κ P R)
    (hI : SizeLt I κ) {D : V → V → Prop} (hD : DP fun c : Fin 2 → V => D (c 0) (c 1))
    (hdense : ∀ i, i ∈ I → ∀ p, p ∈ P → ∃ q, Le P R q p ∧ D i q)
    (hopen : ∀ i q r, i ∈ I → D i q → Le P R r q → D i r) {p : V} (hp : p ∈ P) :
    ∃ q, Le P R q p ∧ ∀ i, i ∈ I → D i q := by
  have hD' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => D (f c) (g c) :=
    fun hf hg => DP.comp₂ hD hf hg
  obtain ⟨α, hα, j, hj, hjinj⟩ := hI
  have hαO := hκ.isOrd.mem hα
  -- the sets are indexed by the ordinal `α`
  let E : V → V → Prop := fun ξ q => ∀ i, i ∈ I → app j i = ξ → D i q
  have hE : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => E (f c) (g c) :=
    fun hf hg => by prove_def
  have hE1 : ∀ ξ q, q ∈ P → ∃ r, Le P R r q ∧ E ξ r := fun ξ q hq => by
    by_cases h : ∃ i, i ∈ I ∧ app j i = ξ
    · obtain ⟨i, hi, rfl⟩ := h
      obtain ⟨r, hr, h1⟩ := hdense i hi q hq
      exact ⟨r, hr, fun i' hi' h2 => hjinj i i' hi hi' h2.symm ▸ h1⟩
    · exact ⟨q, hP.refl hq, fun i hi h1 => (h ⟨i, hi, h1⟩).elim⟩
  obtain ⟨C, hC⟩ := exists_choice P
  let A : V → V → V := fun ξ h => sep P fun q => Le P R q p ∧ (∀ η, η ∈ ξ → Le P R q (app h η)) ∧ E ξ q
  have hA : ∀ ξ h q, q ∈ A ξ h ↔ q ∈ P ∧ Le P R q p ∧ (∀ η, η ∈ ξ → Le P R q (app h η)) ∧ E ξ q :=
    fun ξ h q => mem_sep
  have hAd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => A (f c) (g c) :=
    fun hf hg => by prove_def
  let s : V → V := recV fun ξ h => app C (A ξ h)
  have hs : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => s (f c) := fun hf => by prove_def
  have hs1 : ∀ ξ, s ξ = app C (A ξ (lam ξ s)) := fun ξ => recV_eq ξ
  -- a lower bound of the first conditions
  have hlow : ∀ ξ, ξ ∈ succ α → (∀ η, η ∈ ξ → s η ∈ A η (lam η s)) →
      ∃ r, Le P R r p ∧ ∀ η, η ∈ ξ → Le P R r (s η) := fun ξ hξ ih => by
    have hξκ : ξ ∈ κ := hκ.isOrd.trans hξ (hκ.succ_mem hα)
    have hξO := hκ.isOrd.mem hξκ
    have h1 : ∀ η η', η ∈ ξ → η' ∈ η → Le P R (s η) (s η') := fun η η' hη hη' => by
      have := ((hA _ _ _).1 (ih η hη)).2.2.1 η' hη'
      rwa [app_lam hη'] at this
    have h2 : ∀ η, η ∈ ξ → Le P R (s η) p := fun η hη => ((hA _ _ _).1 (ih η hη)).2.1
    have hm : ∀ q, q ∈ upair p p ∪ repl ξ s ↔ q = p ∨ ∃ η, η ∈ ξ ∧ q = s η := fun q => by
      rw [mem_union, mem_upair, or_self, mem_repl]
    obtain ⟨r, hr, h3⟩ := hc (upair p p ∪ repl ξ s) ⟨⟨p, (hm p).2 (.inl rfl)⟩, fun q hq => by
        rcases (hm q).1 hq with rfl | ⟨η, hη, rfl⟩
        · exact hp
        · exact (h2 η hη).1, fun q q' hq hq' => by
          rcases (hm q).1 hq with rfl | ⟨η, hη, rfl⟩
          · rcases (hm q').1 hq' with rfl | ⟨η', hη', rfl⟩
            · exact ⟨_, hq, hP.refl hp, hP.refl hp⟩
            · exact ⟨_, hq', h2 η' hη', hP.refl (h2 η' hη').1⟩
          · rcases (hm q').1 hq' with rfl | ⟨η', hη', rfl⟩
            · exact ⟨_, hq, hP.refl (h2 η hη).1, h2 η hη⟩
            · rcases (hξO.mem hη).trichotomy (hξO.mem hη') with h | rfl | h
              · exact ⟨_, hq', h1 η' η hη' h, hP.refl (h2 η' hη').1⟩
              · exact ⟨_, hq, hP.refl (h2 _ hη).1, hP.refl (h2 _ hη).1⟩
              · exact ⟨_, hq, hP.refl (h2 η hη).1, h1 η η' hη h⟩⟩
      (hκ.union (hκ.singleton p) (SmallCard.repl (by prove_def) ⟨ξ, hξκ, .refl _⟩))
    exact ⟨r, h3 p ((hm p).2 (.inl rfl)), fun η hη => h3 _ ((hm _).2 (.inr ⟨η, hη, rfl⟩))⟩
  have key : ∀ ξ, ξ ∈ α → s ξ ∈ A ξ (lam ξ s) := fun ξ hξ => by
    refine mem_induction (P := fun ξ => ξ ∈ α → s ξ ∈ A ξ (lam ξ s)) (by prove_def) (fun ξ ih hξ => ?_) ξ hξ
    obtain ⟨r, hr, h1⟩ := hlow ξ (mem_succ.2 (.inl hξ)) fun η hη => ih η hη (hαO.trans hη hξ)
    obtain ⟨q, hq, h2⟩ := hE1 ξ r hr.1
    rw [hs1]
    exact hC _ (fun q hq => ((hA _ _ q).1 hq).1) (nonempty_iff.2 ⟨q, (hA _ _ q).2 ⟨hq.1, hP.trans hq hr, fun η hη => by
      rw [app_lam hη]; exact hP.trans hq (h1 η hη), h2⟩⟩)
  obtain ⟨r, hr, h1⟩ := hlow α (by simp) key
  exact ⟨r, hr, fun i hi => hopen i (s (app j i)) r hi (((hA _ _ _).1 (key _ (hj.app_mem hi))).2.2.2 i hi rfl)
    (h1 _ (hj.app_mem hi))⟩

/-- A directed-closed forcing notion adds no short sequences of elements of the ground model. -/
theorem Generic.exists_eq_chk {ℙ : ForcingNotion V} (G : Generic ℙ) {κ I Y : V} (hκ : SmallCard κ)
    (hc : DirClosed κ ℙ.P ℙ.R) (hI : SizeLt I κ) {f : G.Ext}
    (hf : IsFunc f (G.val (chk I)) (G.val (chk Y))) : ∃ f₀, IsFunc f₀ I Y ∧ f = G.val (chk f₀) := by
  have hP := ℙ.isPoset
  obtain ⟨τ, rfl⟩ := G.val_surjective f
  obtain ⟨φ, hφ, -⟩ := (by unfold opair; prove_same : DP2 (fun c : Fin 3 → G.Ext => opair (c 0) (c 1) ∈ c 2)
    fun c : Fin 3 → G.Ext => opair (c 0) (c 1) ∈ c 2)
  let F : V → V → V → Prop := fun q i y => Forces ℙ.P ℙ.R φ q ![chk i, chk y, τ]
  have hF : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => F (f c) (g c) (h c) := by
    intro n f g h hf hg hh
    refine (DP.forces φ (v := ![fun c => chk (g c), fun c => chk (h c), fun _ => τ]) (.const _) (.const _) hf ?_).congr
      fun c => iff_of_eq (congrArg (Forces ℙ.P ℙ.R φ (f c)) ?_)
    · intro i; fin_cases i
      · exact (by prove_def : DT fun c => chk (g c))
      · exact (by prove_def : DT fun c => chk (h c))
      · exact .const _
    · ext i; fin_cases i <;> rfl
  have hval : ∀ i y, opair (G.val (chk i)) (G.val (chk y)) ∈ G.val τ ↔ ∃ q, q ∈ G ∧ F q i y := fun i y => by
    have h1 := G.realize_iff φ ![chk i, chk y, τ]
    rw [show (fun j => G.val (![chk i, chk y, τ] j)) = ![G.val (chk i), G.val (chk y), G.val τ] from by
      ext j; fin_cases j <;> rfl, ← hφ] at h1
    exact h1
  let D : V → V → Prop := fun i q => q ∈ ℙ.P ∧ ((∃ y, F q i y) ∨ ∀ r, Le ℙ.P ℙ.R r q → ∀ y, ¬ F r i y)
  have hDd : DP fun c : Fin 2 → V => D (c 0) (c 1) := by prove_def
  have hD' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => D (f c) (g c) :=
    fun hf hg => DP.comp₂ hDd hf hg
  obtain ⟨q, hq, h1⟩ := G.meets' (D := fun q => ∀ i, i ∈ I → D i q) (by prove_def) fun p hp =>
    hc.dense_inter hκ hP hI hDd (fun i _ p hp => by
      by_cases h : ∃ r, Le ℙ.P ℙ.R r p ∧ ∃ y, F r i y
      · obtain ⟨r, hr, h⟩ := h; exact ⟨r, hr, hr.1, .inl h⟩
      · push Not at h; exact ⟨p, hP.refl hp, hp, .inr h⟩)
      (fun i q r _ ⟨_, h⟩ hr => ⟨hr.1, h.imp (fun ⟨y, h⟩ => ⟨y, Forces.mono hP h hr⟩) fun h r' hr' =>
        h r' (hP.trans hr' hr)⟩) hp
  -- the values are decided by `q`
  have h2 : ∀ i, i ∈ I → ∃ y, F q i y := fun i hi => by
    refine (h1 i hi).2.resolve_right fun h => ?_
    obtain ⟨y, hy, -⟩ := hf.2 (G.val (chk i)) (by simpa)
    obtain ⟨-, y, -, rfl⟩ := opair_mem_prod.1 (hf.1 _ hy) |>.imp_right fun h => G.mem_val_chk.1 h
    obtain ⟨r, hr, h3⟩ := (hval i y).1 hy
    obtain ⟨r', -, h4, h5⟩ := G.dir hq hr
    exact h r' h4 y (Forces.mono hP h3 h5)
  have h3 : ∀ i y, F q i y → opair (G.val (chk i)) (G.val (chk y)) ∈ G.val τ := fun i y h => (hval i y).2 ⟨q, hq, h⟩
  let f₀ : V := sep (prod I Y) fun p => ∃ i, ∃ y, p = opair i y ∧ F q i y
  have hf₀ : ∀ i y, opair i y ∈ f₀ ↔ (i ∈ I ∧ y ∈ Y) ∧ F q i y := fun i y => by
    rw [show f₀ = sep (prod I Y) fun p => ∃ i, ∃ y, p = opair i y ∧ F q i y from rfl, mem_sep, opair_mem_prod]
    refine and_congr_right fun _ => ⟨?_, fun h => ⟨i, y, rfl, h⟩⟩
    rintro ⟨i', y', h, h'⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    exact h'
  have hfn : IsFunc f₀ I Y := by
    refine ⟨fun p hp => ((mem_sep).1 hp).1, fun i hi => ?_⟩
    obtain ⟨y, hy⟩ := h2 i hi
    have h4 := h3 i y hy
    have hyY : y ∈ Y := by simpa using (opair_mem_prod.1 (hf.1 _ h4)).2
    refine ⟨y, (hf₀ i y).2 ⟨⟨hi, hyY⟩, hy⟩, fun y' hy' => ?_⟩
    have h5 := h3 i y' ((hf₀ i y').1 hy').2
    have hi' : G.val (chk i) ∈ G.val (chk I) := by simpa
    have h6 := ((hf.opair_mem_iff hi').1 h5).trans ((hf.opair_mem_iff hi').1 h4).symm
    simpa using h6
  refine ⟨f₀, hfn, ?_⟩
  have hfn' : IsFunc (G.val (chk f₀)) (G.val (chk I)) (G.val (chk Y)) := G.chkEmb.isFunc_iff.2 hfn
  refine hf.ext hfn' fun u hu => ?_
  obtain ⟨i, hi, rfl⟩ := G.mem_val_chk.1 hu
  have h4 := h3 i _ ((hf₀ i _).1 (hfn.opair_app_mem hi)).2
  rw [← (hf.opair_mem_iff hu).1 h4]
  exact G.chkEmb.map_app f₀ i

end SetModel
