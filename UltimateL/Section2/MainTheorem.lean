module

public import UltimateL.Section2.ExistsFrame
public import UltimateL.Basic.Forcing.Transfer
public import UltimateL.Basic.SetTheory.LevyAbsoluteness
public import UltimateL.Basic.SetTheory.ReflectingExtension

/-!
# The proof of the main technical theorem

The argument of Section 2.1 of the paper. Suppose that a condition `p` of the tower forces that `¬ φ` holds of the value
`π([f])` of the collapse of the generic ultrapower, where `□^κ φ` holds of `f(x)` for `x ∈ p`. A self-generic model `𝒳`
that captures `p` gives an extension `𝒳[G]` in which `¬ φ(b)` holds for some `b` such that `□^κ φ(b)`. By equality
`eq:diamond`, the `Σ₂` formula `¬ φ` holds of `b` in the extension of `V_Θ` by the `κ`-directed-closed poset `𝕏_*`, which is a
contradiction (`false_of_forced`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace UltimateL

open SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V]

theorem SizeLt.of_omega1 {κ κ' x : V} (hκ' : SmallCard κ') (hκ : IsOmega1 κ) (h : SizeLt x κ) : SizeLt x κ' :=
  hκ'.of_countable (hκ.sizeLt_iff.1 h)

namespace Frame

variable {F : Frame V}

/-- Every condition of the tower is captured by a condition of `𝕏^*`, which belongs to a generic filter. -/
theorem exists_generic_captures [Countable V] {p : V} (hp : p ∈ F.P) :
    ∃ (K : Generic F.Xs) (X₀ : V), X₀ ∈ K ∧ X₀ ∩ sUnion p ∈ p := by
  obtain ⟨hpδ, hpst, hpκ⟩ := mem_condK.1 hp
  obtain ⟨X₀, hX₀E, -, hX₀κ, hcap⟩ := hpst.exists_isElem F.alg F.smallκ hpκ (fun z hz =>
      F.VsΘ_subset z (F.Vsl_subset z (F.Vsδ_subset z (F.sUnion_subset hpδ z hz))))
    (S := upair F.c F.c) (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ F.alg.const_mem) ⟨F.c, by simp⟩
    (by
      obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
      exact hω₁.sizeLt_iff.1 (hω₁.smallCard.singleton F.c))
  obtain ⟨K, hX₀⟩ := exists_generic F.Xs (p := X₀) (mem_xP.2 ⟨hX₀E, hX₀κ⟩)
  exact ⟨K, X₀, hX₀, hcap⟩

/-- `t` is a parameter of the frame: an element of `V_l` and a constant of the algebra `𝒜^*`. -/
def IsPar (F : Frame V) (t : V) : Prop := t ∈ Vs F.l ∧ SkF (Vs F.Λ) F.g F.c fun _ => t

/-- A constant of the algebra `𝒜^*` belongs to every condition of `𝕏^*`. -/
theorem const_mem {K : Generic F.Xs} {X t : V} (hX : X ∈ K) (h : SkF (Vs F.Λ) F.g F.c fun _ => t) : t ∈ X := by
  have hsk := isElem_iff.1 (isElem hX)
  obtain ⟨_, h0⟩ := hsk.nonempty
  exact hsk.skF (F := fun _ => t) h h0

variable {K : Generic F.Xs}

theorem coe_chk (x : 𝒳 K) : ((chk x : 𝒳 K) : V) = chk (x : V) :=
  Sub.eq₁ (M := 𝒳 K) (F := chk) (F' := chk) (by unfold chk opair; prove_same) x

theorem coe_fnS (N : 𝒳 K) : ((fnS (P𝒳 K).P N : 𝒳 K) : V) = fnS F.P N := by
  rw [← coe_condK K]
  exact Sub.eq₂ (M := 𝒳 K) (F := fnS) (F' := fnS) (by
    unfold fnS IsFn IsFunc dom ran prod opair; prove_same) (P𝒳 K).P N

theorem coe_genN : ((genN (P𝒳 K).P : 𝒳 K) : V) = genN F.P := by
  rw [← coe_condK K]
  exact Sub.eq₁ (M := 𝒳 K) (F := genN) (F' := genN) (by
    unfold genN selN nm chk pfst psnd opair succ; prove_same) (P𝒳 K).P

theorem coe_towerRel : (((P𝒳 K).R : 𝒳 K) : V) = towerRel F.P := by
  rw [← coe_condK K]
  exact Sub.eq₁ (M := 𝒳 K) (F := towerRel) (F' := towerRel) (by
    unfold towerRel Pr prod opair; prove_same) (P𝒳 K).P

/-- A statement about names in `𝒳` that is forced by a condition in `G` holds in `𝒳[G]`. -/
theorem realize_of_forces {p : 𝒳 K} (hp : p ∈ G K) {k : ℕ} (χ : L.BoundedFormula Empty k) (v : Fin k → 𝒳 K)
    (h : Forces F.P (towerRel F.P) χ (p : V) (fun i => (v i : V))) :
    χ.Realize Empty.elim fun i => (G K).val (v i) := by
  refine ((G K).realize_iff χ v).2 ⟨p, hp, (forces_map (Sub.inc (𝒳 K)) χ _ _ p v).1 ?_⟩
  simp only [Sub.inc_apply, coe_towerRel]
  rw [show (((P𝒳 K).P : 𝒳 K) : V) = F.P from coe_condK K]
  exact h

theorem realize_of_forces₃ {p : 𝒳 K} (hp : p ∈ G K) (χ : L.BoundedFormula Empty 3) {a b c : 𝒳 K}
    (h : Forces F.P (towerRel F.P) χ (p : V) ![(a : V), b, c]) :
    χ.Realize Empty.elim ![(G K).val a, (G K).val b, (G K).val c] := by
  have h1 := realize_of_forces hp χ ![a, b, c] (by
    rwa [show (fun i => ((![a, b, c] : Fin 3 → 𝒳 K) i : V)) = ![(a : V), b, c] from by funext i; fin_cases i <;> rfl])
  rwa [show (fun i => (G K).val ((![a, b, c] : Fin 3 → 𝒳 K) i)) = ![(G K).val a, (G K).val b, (G K).val c] from by
    funext i; fin_cases i <;> rfl] at h1

/-- The value of the collapse of the ultrapower at a function `q ∈ 𝒳` whose domain is weaker than a captured
condition. -/
theorem ε_collapse_eq {p N : 𝒳 K} {c' : (G K).Ext} (hpG : p ∈ G K) (hN : IsTrans (N : V)) {X : V} (hX : X ∈ K)
    (hcap : X ∩ sUnion (p : V) ∈ (p : V)) (hc : IsColl (G K).gen ((G K).chkEmb (fnS (P𝒳 K).P N)) c') {q : 𝒳 K}
    (hq : (q : V) ∈ X) (hqS : (q : V) ∈ fnS F.P N) (hpq : Pr (p : V) (dom (q : V))) :
    ε K (app c' ((G K).chkEmb q)) = K.chkEmb (kk X q) ∧
      kk (X ∩ sUnion (p : V)) (q : V) = kk X q ∧ kk X (q : V) ∈ (N : V) := by
  obtain ⟨hdP, hq1, hq2⟩ := mem_fnS.1 hqS
  have hdom := coe_dom q
  have hqG : dom q ∈ G K := (G K).up hpG (le_tow.2 ⟨(G K).mem_P hpG, mem_condK'.2 (hdom ▸ hdP),
    pr_iff.2 (hdom ▸ hpq)⟩)
  have hdX : dom (q : V) ∈ X := (Sub.mem_of₁ (M := F.sb (isElem hX)) (F := dom) (F' := dom)
    (by unfold dom opair; prove_same) ⟨hq, q.2.2⟩).1
  have h4 : kk (X ∩ sUnion (p : V)) (q : V) = kk X q := by rw [kk, kk, inter_inter_of hpq.1]
  refine ⟨?_, h4, ?_⟩
  · rw [isColl_value (isTrans_coe.2 hN) hc (Sub.coe_mem.1 (coe_fnS N ▸ hqS)) hqG]
    exact kk_eq hX hdP hdX
  · have := hpq.2 _ hcap
    rw [inter_inter_of hpq.1] at this
    exact hq2 _ this

/-- The formula `φ` holds in `V_Θ[H]` of the elements `b` of `V_Θ` such that `□ φ(b)`, for the cardinal `k`. -/
theorem realize_of_box [Countable V] {φ : L.BoundedFormula Empty 1} {k : V} {b : F.VΘ} (hk : k ∈ F.VΘ)
    (hsize : ∀ D, SizeLt D k → SizeLt D F.κ) (hb : Box k φ ![(b : V)]) :
    φ.Realize Empty.elim fun i => (H K).val (chk ((![b] : Fin 1 → F.VΘ) i)) := by
  let k' : F.VΘ := ⟨k, hk⟩
  have hcl : DirClosed k' F.PΘ.P F.PΘ.R := (Sub.iff₃ (M := F.VΘ) (P := DirClosed) (P' := DirClosed) (by
    unfold DirClosed SetModel.IsDirected Le SizeLt LeC IsInj IsFunc app ran prod opair; prove_same) _ _ _).2
      fun D hD hs => dirClosed_xR F.smallκ D hD (hsize D hs)
  refine box_iff.1 ((box_map (Sub.inc F.VΘ) φ k' ![b]).1 ?_) F.PΘ hcl (H K)
  rw [show (fun i => Sub.inc F.VΘ ((![b] : Fin 1 → F.VΘ) i)) = ![(b : V)] from by funext i; fin_cases i; rfl]
  exact hb

/-- The final argument, in `V[K]`: the values `τ i` of names in `V_l` cannot form a counterexample in `𝒳[G]` to the `Π₂`
formula `φ` at the value of `f`. -/
theorem false_of_counterexample [Countable V] {X : V} (hX : X ∈ K) {p f h N c : 𝒳 K} (hpG : p ∈ G K)
    (hcap : X ∩ sUnion (p : V) ∈ (p : V)) (hN : IsTrans (N : V)) (hfX : (f : V) ∈ X) (hhX : (h : V) ∈ X)
    (hf : (f : V) ∈ fnS F.P N) (hh : (h : V) ∈ fnS F.P N) (hpf : Pr (p : V) (dom (f : V))) (hph : Pr (p : V) (dom (h : V)))
    {m : ℕ} {τ : Fin m → 𝒳 K} (hτ : ∀ i, (τ i : V) ∈ Vs F.l) {i₀ : Fin m} {φ : L.BoundedFormula Empty 1}
    {ψ : L.BoundedFormula Empty m} (hψ : IsSigma1 ψ)
    (hφψ : ∀ (M : Type u) [L.Structure M] (v : Fin 1 → M), φ.Realize Empty.elim v →
      ∀ U : Fin m → M, U i₀ = v 0 → ψ.Realize Empty.elim U)
    (hbox : ∀ x, x ∈ (p : V) → Box (kk x (h : V)) φ ![kk x (f : V)])
    (k1 : IsColl (G K).gen ((G K).chkEmb (fnS (P𝒳 K).P N)) ((G K).val c))
    (k2 : app ((G K).val c) ((G K).chkEmb f) = (G K).val (τ i₀))
    (k3 : ¬ ψ.Realize Empty.elim fun i => (G K).val (τ i))
    (hcase : (∀ x, x ∈ (p : V) → IsOmega1 (kk x (h : V))) ∨
      F.κ = F.δ ∧ app ((G K).val c) ((G K).chkEmb h) = (G K).val (chk (δ' K))) : False := by
  obtain ⟨e1, e2, e3⟩ := ε_collapse_eq hpG hN hX hcap k1 hfX hf hpf
  obtain ⟨e4, e5, e6⟩ := ε_collapse_eq hpG hN hX hcap k1 hhX hh hph
  have hNΘ := isTrans_Vs F.limΘ.1 _ N.2.2
  have hb := hbox _ hcap
  rw [e2, e5] at hb
  -- the poset `𝕏_*` is directed closed for the cardinal of the box
  have hsize : ∀ D, SizeLt D (kk X (h : V)) → SizeLt D F.κ := fun D hD => by
    rcases hcase with h4 | ⟨h4, h5⟩
    · have := h4 _ hcap
      rw [e5] at this
      exact SizeLt.of_omega1 F.smallκ this hD
    · rw [h5, ε_chk, e_δ, h4, K.chkEmb.eq_iff] at e4
      rw [← e4] at hD
      rwa [h4]
  let b : F.VΘ := ⟨kk X (f : V), mem_VΘ.2 (hNΘ _ e3)⟩
  have hH := realize_of_box (K := K) (b := b) (mem_VΘ.2 (hNΘ _ e6)) hsize hb
  -- the `Π₂` formula in `V_Θ[H]`, for the names of the counterexample
  choose U hU using fun i => exists_j_eq (K := K) (hτ i)
  have hU₀ : U i₀ = (H K).chkEmb b := (j K).inj ((ε K).inj (by rw [hU, ← k2, e1, ε_j, η_chk]))
  have h6 := (j K).realize_sigma1 hψ U (hφψ _ _ hH U hU₀)
  simp only [hU] at h6
  exact k3 h6

end Frame

theorem exists_frame' {δ κ Θ T : V} (hδ : IsSupercompact δ) (hκ : κ = δ ∨ IsOmega1 κ) (hΘ : IsLim Θ)
    (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) (hc : ∀ s, s ⊆ Vs Θ → SizeLt s δ → s ∈ Vs Θ)
    (hT : T ∈ Vs Θ) (hδT : δ ∈ T) {a b c d e : V} (hT' : a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ d ∈ T ∧ e ∈ T) {m : ℕ} {τ : Fin m → V}
    (hτ : ∀ i, τ i ∈ T) : ∃ F : Frame V, F.δ = δ ∧ F.κ = κ ∧ F.Θ = Θ ∧ (F.IsPar a ∧ F.IsPar b ∧ F.IsPar c ∧ F.IsPar d ∧
      F.IsPar e) ∧ ∀ i, F.IsPar (τ i) := by
  obtain ⟨F, h1, h2, h3, ht⟩ := exists_frame hδ hκ hΘ hr hc hT hδT (Fin.append ![a, b, c, d, e] τ) fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hT'
      fin_cases i <;> assumption
    · rw [Fin.append_right]; exact hτ i
  have ht1 : ∀ i, F.IsPar (![a, b, c, d, e] i) := fun i => by
    have := ht (Fin.castAdd m i); rwa [Fin.append_left] at this
  have ht2 : ∀ i, F.IsPar (τ i) := fun i => by
    have := ht (Fin.natAdd 5 i); rwa [Fin.append_right] at this
  exact ⟨F, h1, h2, h3, ⟨ht1 0, ht1 1, ht1 2, ht1 3, ht1 4⟩, ht2⟩

/-- The final argument, in a model with a reflecting stage `V_Θ` that contains the parameters. -/
theorem false_of_forced [Countable V] {δ κ Θ T : V} (hδ : IsSupercompact δ) (hκ : κ = δ ∨ IsOmega1 κ) (hΘ : IsLim Θ)
    (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) (hc : ∀ s, s ⊆ Vs Θ → SizeLt s δ → s ∈ Vs Θ)
    (hT : T ∈ Vs Θ) (hδT : δ ∈ T) {p f h N cn : V} (hT' : p ∈ T ∧ f ∈ T ∧ h ∈ T ∧ N ∈ T ∧ cn ∈ T) {m : ℕ} {τ : Fin m → V}
    (hτ : ∀ i, τ i ∈ T) {i₀ : Fin m} (hp : p ∈ condK κ δ) (hN : IsTrans N) (hf : f ∈ fnS (condK κ δ) N)
    (hh : h ∈ fnS (condK κ δ) N) (hpf : Pr p (dom f)) (hph : Pr p (dom h)) {φ : L.BoundedFormula Empty 1}
    {ψ : L.BoundedFormula Empty m} (hψ : IsSigma1 ψ)
    (hφψ : ∀ (M : Type u) [L.Structure M] (v : Fin 1 → M), φ.Realize Empty.elim v →
      ∀ U : Fin m → M, U i₀ = v 0 → ψ.Realize Empty.elim U)
    (hbox : ∀ x, x ∈ p → Box (kk x h) φ ![kk x f]) {χ₁ χ₂ : L.BoundedFormula Empty 3}
    (hχ₁ : ∀ (A : ZModel.{u}) (c : Fin 3 → A), IsColl (c 0) (c 1) (c 2) ↔ χ₁.Realize Empty.elim c)
    (hχ₂ : ∀ (A : ZModel.{u}) (c : Fin 3 → A), app (c 0) (c 1) = c 2 ↔ χ₂.Realize Empty.elim c)
    (h1 : Forces (condK κ δ) (towerRel (condK κ δ)) χ₁ p ![genN (condK κ δ), chk (fnS (condK κ δ) N), cn])
    (h2 : Forces (condK κ δ) (towerRel (condK κ δ)) χ₂ p ![cn, chk f, τ i₀])
    (h3 : Forces (condK κ δ) (towerRel (condK κ δ)) (∼ψ) p τ)
    (hcase : (∀ x, x ∈ p → IsOmega1 (kk x h)) ∨
      κ = δ ∧ Forces (condK κ δ) (towerRel (condK κ δ)) χ₂ p ![cn, chk h, chk δ]) : False := by
  obtain ⟨F, rfl, rfl, rfl, ⟨htp, htf, hth, htN, htc⟩, ht2⟩ := exists_frame' hδ hκ hΘ hr hc hT hδT hT' hτ
  -- a generic filter with a condition that captures `p`
  obtain ⟨K, X₀, hX₀, hcap⟩ := Frame.exists_generic_captures (F := F) hp
  have h𝒳 : ∀ {t : V}, F.IsPar t → t ∈ Frame.𝒳 K := fun h =>
    Frame.mem_𝒳_of hX₀ (Frame.const_mem hX₀ h.2) (F.Vsl_subset _ h.1)
  let p' : Frame.𝒳 K := ⟨p, h𝒳 htp⟩
  let f' : Frame.𝒳 K := ⟨f, h𝒳 htf⟩
  let h' : Frame.𝒳 K := ⟨h, h𝒳 hth⟩
  let N' : Frame.𝒳 K := ⟨N, h𝒳 htN⟩
  let cn' : Frame.𝒳 K := ⟨cn, h𝒳 htc⟩
  let τ' : Fin m → Frame.𝒳 K := fun i => ⟨τ i, h𝒳 (ht2 i)⟩
  have hpG : p' ∈ Frame.G K := Frame.mem_G.2 ⟨hp, X₀, hX₀, Frame.const_mem hX₀ htp.2, hcap⟩
  -- the forced statements, in `𝒳[G]`
  have k1 : IsColl (Frame.G K).gen ((Frame.G K).chkEmb (fnS (Frame.P𝒳 K).P N')) ((Frame.G K).val cn') :=
    (hχ₁ ⟨(Frame.G K).Ext⟩ ![_, _, _]).2 (Frame.realize_of_forces₃ hpG χ₁ (by
      rw [Frame.coe_genN, Frame.coe_chk, Frame.coe_fnS]; exact h1))
  have k2 : app ((Frame.G K).val cn') ((Frame.G K).chkEmb f') = (Frame.G K).val (τ' i₀) :=
    (hχ₂ ⟨(Frame.G K).Ext⟩ ![_, _, _]).2 (Frame.realize_of_forces₃ hpG χ₂ (by rw [Frame.coe_chk]; exact h2))
  have k3 : ¬ ψ.Realize Empty.elim fun i => (Frame.G K).val (τ' i) := Frame.realize_of_forces hpG (∼ψ) τ' h3
  have k4 : (∀ x, x ∈ (p' : V) → IsOmega1 (kk x (h' : V))) ∨
      F.κ = F.δ ∧ app ((Frame.G K).val cn') ((Frame.G K).chkEmb h') = (Frame.G K).val (chk (Frame.δ' K)) := by
    rcases hcase with h4 | ⟨h4, h5⟩
    · exact .inl h4
    · exact .inr ⟨h4, (hχ₂ ⟨(Frame.G K).Ext⟩ ![_, _, _]).2 (Frame.realize_of_forces₃ hpG χ₂ (by
        rw [Frame.coe_chk, Frame.coe_chk]; exact h5))⟩
  exact Frame.false_of_counterexample (p := p') (f := f') (h := h') (N := N') (c := cn') (τ := τ') (i₀ := i₀) (φ := φ)
    (ψ := ψ) hX₀ hpG hcap hN (Frame.const_mem hX₀ htf.2) (Frame.const_mem hX₀ hth.2) hf hh hpf hph
    (fun i => (ht2 i).1) hψ hφψ hbox k1 k2 k3 k4

end UltimateL
