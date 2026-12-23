module

public import UltimateL.Section2.ExistsFrame
public import UltimateL.Basic.Forcing.BethFixed
public import UltimateL.Basic.Forcing.BoxExtension
public import UltimateL.Basic.Forcing.Transfer
public import UltimateL.Basic.SetTheory.LevyAbsoluteness
public import UltimateL.Basic.SetTheory.ReflectingExtension

/-!
# The proof of the main technical theorem

The argument of Section 2.1 of the paper. Suppose that a condition `p` of the tower forces that `¬ φ` holds of the value
`π([f])` of the collapse of the generic ultrapower, where `□^κ φ` holds of `f(x)` for `x ∈ p`. A self-generic model `𝒳`
that captures `p` gives an extension `𝒳[G]` in which `¬ φ(b)` holds for some `b` such that `□^κ φ(b)`.

Let `λ` be a beth fixed point such that `V_λ` contains the names involved. Then `¬ φ(b)` holds in `𝒳[G]_λ̄`, which is `V[H]_λ̄` by equality
`eq:diamond`. The ordinal `λ̄` is a beth fixed point of `V[H]` (`Frame.isBeth_of_equality`), and so the `Σ₂` formula `¬ φ` holds of `b` in `V[H]`
(`Frame.not_realize_of_equality`). But `H` is generic for the `κ`-directed-closed poset `𝕏_*`, and `□^κ φ(b)` gives `φ(b)` in `V[H]`: a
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
condition.

Departure from the paper: the paper takes a name `τ_a` that the weakest condition forces to be equal to `π([f])`. Only the conditions below the domain of `f` force
this. Here the statement is about a condition `p` below the domain of `f`, and the collapse is that of the ultrapower of a transitive set `N` that contains
the values of `f`. -/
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

/-- The poset `𝕏_*` is directed closed for the cardinal of the box modality, which is `ω₁`, or `δ` for the full tower. -/
theorem sizeLt_of_case {X : V} {p h : 𝒳 K} {c : (G K).Ext} (hcap : X ∩ sUnion (p : V) ∈ (p : V))
    (e4 : ε K (app c ((G K).chkEmb h)) = K.chkEmb (kk X h)) (e5 : kk (X ∩ sUnion (p : V)) (h : V) = kk X h)
    (hcase : (∀ x, x ∈ (p : V) → IsOmega1 (kk x (h : V))) ∨
      F.κ = F.δ ∧ app c ((G K).chkEmb h) = (G K).val (chk (δ' K))) (D : V) (hD : SizeLt D (kk X (h : V))) : SizeLt D F.κ := by
  rcases hcase with h4 | ⟨h4, h5⟩
  · have := h4 _ hcap
    rw [e5] at this
    exact SizeLt.of_omega1 F.smallκ this hD
  · rw [h5, ε_chk, e_δ, h4, K.chkEmb.eq_iff] at e4
    rw [← e4] at hD
    rwa [h4]

/-- The formula `φ` holds in `V[H]` of the sets `b` such that `□ φ(b)`, for the cardinal `k`. -/
theorem realize_of_box [Countable V] {φ : L.BoundedFormula Empty 1} {k b : V} (hsize : ∀ D, SizeLt D k → SizeLt D F.κ)
    (hb : Box k φ ![b]) : φ.Realize Empty.elim ![(H K).chkEmb b] := by
  have h := box_iff.1 hb F.Xl (fun D hD hs => dirClosed_xR F.smallκ D hD (hsize D hs)) (H K)
  rwa [show (fun i => (H K).val (chk ((![b] : Fin 1 → V) i))) = ![(H K).chkEmb b] from by funext i; fin_cases i; rfl] at h

/-- If `s` is a beth fixed point of `𝒳[G]` and `s < μ`, then the image `s̄ = α` of `s` under the collapse is a beth fixed point of `V[H]`: an injection
that shows the contrary has rank less than `μ̄`, and `𝒳[G]` and `V[H]` have the same sets of rank less than `μ̄`. -/
theorem isBeth_of_equality {s μ : 𝒳 K} {α : V} (h : e K s = K.chkEmb α) (hs : IsBeth ((G K).chkEmb s))
    (hμ : IsReg (μ : V)) (hsμ : (s : V) ∈ (μ : V)) (hδμ : F.δ ∈ (μ : V)) (hμl : (μ : V) ∈ F.l) : IsBeth ((H K).chkEmb α) := by
  obtain ⟨β, hβ, -, hβ'⟩ := exists_e_eq_chk (K := K) hμ.1.1
  have h1 : η K ((H K).chkEmb α) = ε K ((G K).chkEmb s) := (η_chk α).trans (h.symm.trans (ε_chk s).symm)
  have hμ' : IsLim μ := (Sub.iff₁ (M := 𝒳 K) (P := IsLim) (P' := IsLim) (by unfold IsLim IsOrd succ; prove_same) μ).2 hμ.1
  have hβl : IsLim ((H K).chkEmb β) := by
    rw [← (η K).isLim_iff, η_chk, ← hβ', (e K).isLim_iff]; exact hμ'
  have hαβ : (H K).chkEmb α ∈ (H K).chkEmb β := by
    rw [← (η K).mem_iff, η_chk, η_chk, ← h, ← hβ', (e K).mem_iff]; exact Sub.coe_mem.1 hsμ
  have heq : ∀ y, y ∈ Vs ((H K).chkEmb β) → ∃ w, ε K w = η K y := fun y hy =>
    (equality hμ hδμ hμl (by rw [hβ', ← η_chk, (η K).mem_Vs_iff hβl.1]; exact hy)).2 ⟨y, rfl⟩
  refine ⟨by rw [← (η K).isLim_iff, h1, (ε K).isLim_iff]; exact hs.1, ?_, fun a ha ⟨f, hf⟩ => ?_⟩
  · rw [← (η K).mem_iff, h1, (η K).map_omega, ← (ε K).map_omega, (ε K).mem_iff]; exact hs.2.1
  · have ha' := Vs_mono (hβl.1.mem hαβ) hβl.1 (hβl.1.1 _ hαβ) _ ha
    obtain ⟨a', h2⟩ := heq a ha'
    obtain ⟨f', h3⟩ := heq f (isTrans_mem_Vs hβl hf.1.1 (prod_mem_Vs hβl (ord_mem_Vs hβl hαβ) ha'))
    refine hs.2.2 a' ?_ ⟨f', ?_⟩
    · rw [← (ε K).mem_Vs_iff hs.1.1, h2, ← h1, (η K).mem_Vs_iff (hβl.1.mem hαβ)]; exact ha
    · rw [← (ε K).isInj_iff, h3, h2, ← h1, (η K).isInj_iff]; exact hf

/-- The step from `𝒳[G]_s̄` to `V[H]`. Let `s` be a beth fixed point such that `V_s` has the tower and names for its sets of names, and let `φ` be a
`Π₂` formula. If `¬ φ(b)` holds in `𝒳[G]_s̄`, then it holds in `V[H]_s̄`, by equality `eq:diamond`, and in `V[H]`, because `s̄` is a beth
fixed point of `V[H]`. -/
theorem not_realize_of_equality [Countable V] {s μ : 𝒳 K} (hs : IsBeth (s : V)) (hP : F.P ∈ Vs (s : V))
    (hN : ∀ α, α ∈ (s : V) → nmL F.P α ∈ Vs (s : V)) (hμ : IsReg (μ : V)) (hsμ : (s : V) ∈ (μ : V)) (hδμ : F.δ ∈ (μ : V))
    (hμl : (μ : V) ∈ F.l) {φ : L.BoundedFormula Empty 1} (hφ : IsPi2 φ) {b : V} {b' : seg ((G K).chkEmb s)}
    (hb : ε K b' = K.chkEmb b) (h : ¬ φ.Realize Empty.elim ![b']) : ¬ φ.Realize Empty.elim ![(H K).chkEmb b] := by
  -- `s` is a beth fixed point of `𝒳[G]`
  have hs' : IsBeth s := (Sub.iff₁ (M := 𝒳 K) (P := IsBeth) (P' := IsBeth) (by
    unfold IsBeth IsLim IsOrd LeC IsInj IsFunc app ran prod opair succ; prove_same) s).2 hs
  have hN' : (P𝒳 K).P ∈ Vs s ∧ ∀ α, α ∈ s → nmL (P𝒳 K).P α ∈ Vs s := (Sub.iff₂ (M := 𝒳 K)
    (P := fun s P => P ∈ Vs s ∧ ∀ α, α ∈ s → nmL P α ∈ Vs s) (P' := fun s P => P ∈ Vs s ∧ ∀ α, α ∈ s → nmL P α ∈ Vs s) (by
      unfold nmL nm opair succ; prove_same) s (P𝒳 K).P).2 (by
        rw [show (((P𝒳 K).P : 𝒳 K) : V) = F.P from coe_condK K]; exact ⟨hP, hN⟩)
  have hsG := (G K).isBeth_chk hs' hN'.1 hN'.2
  -- the image of `s` under the collapse
  obtain ⟨α, hα, -, h1⟩ := exists_e_eq_chk (K := K) hs.1.1
  have hB := isBeth_of_equality h1 hsG hμ hsμ hδμ hμl
  have h0 : ε K ((G K).chkEmb s) = e K s := ε_chk s
  have h2 : η K ((H K).chkEmb α) = ε K ((G K).chkEmb s) := (η_chk α).trans (h1.symm.trans h0.symm)
  have h3 : ∀ u, u ∈ Vs (e K s) → u ∈ Vs (e K μ) := by
    have hμO : IsOrd (e K μ) := (e K).isOrd_iff.2
      ((Sub.iff₁ (M := 𝒳 K) (P := IsOrd) (P' := IsOrd) (by unfold IsOrd; prove_same) μ).2 hμ.1.1)
    have h4 : e K s ∈ e K μ := (e K).mem_iff.2 (Sub.coe_mem.1 hsμ)
    exact Vs_mono (hμO.mem h4) hμO (hμO.1 _ h4)
  -- equality of the two rank-initial segments
  obtain ⟨t, ht⟩ := exists_segEquiv (ε K) (η K) (α := (G K).chkEmb s) (β := (H K).chkEmb α) (fun x hx => by
      have h4 : ε K x ∈ Vs (e K s) := by rw [← h0, (ε K).mem_Vs_iff hsG.1.1]; exact hx
      obtain ⟨y, hy⟩ := (equality hμ hδμ hμl (h3 _ h4)).1 ⟨x, rfl⟩
      exact ⟨y, by rw [← (η K).mem_Vs_iff hB.1.1, hy, h2, (ε K).mem_Vs_iff hsG.1.1]; exact hx, hy⟩) fun y hy => by
      have h4 : η K y ∈ Vs (e K s) := by rw [h1, ← η_chk, (η K).mem_Vs_iff hB.1.1]; exact hy
      obtain ⟨x, hx⟩ := (equality hμ hδμ hμl (h3 _ h4)).2 ⟨y, rfl⟩
      exact ⟨x, by rw [← (ε K).mem_Vs_iff hsG.1.1, hx, ← h2, (η K).mem_Vs_iff hB.1.1]; exact hy, hx⟩
  have h5 : ((t b' : seg ((H K).chkEmb α)) : (H K).Ext) = (H K).chkEmb b := (η K).inj (by rw [ht, hb, η_chk])
  have : Countable (H K).Ext := (H K).val_surjective.countable
  intro h6
  refine h ((realize_equiv t φ ![b']).1 (hB.realize_of_pi2 hφ _ ?_))
  rwa [show (fun i => ((t ((![b'] : Fin 1 → _) i) : seg ((H K).chkEmb α)) : (H K).Ext)) = ![(H K).chkEmb b] from by
    funext i; fin_cases i; exact h5]

/-- The final argument, in `V[K]`: the values `τ i` of names in `V_s` cannot form a counterexample in `𝒳[G]` to the `Π₂`
formula `φ` at the value of `f`. In the paper `s` is `λ` and `μ` is `λ⁺⁺`.

Departure from the paper: the paper takes `λ` with `V_λ ≺_{Σ₂} V`. Here `λ` is a beth fixed point such that `V_λ` contains the names of the witnesses of the `Σ₂`
formula `¬ φ`, which is what the argument uses. -/
theorem false_of_counterexample [Countable V] {X : V} (hX : X ∈ K) {p f h N c s μ : 𝒳 K} (hpG : p ∈ G K)
    (hcap : X ∩ sUnion (p : V) ∈ (p : V)) (hN : IsTrans (N : V)) (hfX : (f : V) ∈ X) (hhX : (h : V) ∈ X)
    (hf : (f : V) ∈ fnS F.P N) (hh : (h : V) ∈ fnS F.P N) (hpf : Pr (p : V) (dom (f : V))) (hph : Pr (p : V) (dom (h : V)))
    (hs : IsBeth (s : V)) (hPs : F.P ∈ Vs (s : V)) (hNs : ∀ α, α ∈ (s : V) → nmL F.P α ∈ Vs (s : V)) (hμ : IsReg (μ : V))
    (hsμ : (s : V) ∈ (μ : V)) (hδμ : F.δ ∈ (μ : V)) (hμl : (μ : V) ∈ F.l)
    {m : ℕ} {τ : Fin m → 𝒳 K} (hτ : ∀ i, (τ i : V) ∈ Vs (s : V)) {i₀ : Fin m} {φ : L.BoundedFormula Empty 1} (hφ : IsPi2 φ)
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
  have hb := hbox _ hcap
  rw [e2, e5] at hb
  -- the poset `𝕏_*` is directed closed for the cardinal of the box
  have hsize := sizeLt_of_case hcap e4 e5 hcase
  -- `¬ φ(b)` in the rank-initial segment of `𝒳[G]`
  have hsO : IsOrd s := (Sub.iff₁ (M := 𝒳 K) (P := IsOrd) (P' := IsOrd) (by unfold IsOrd; prove_same) s).2 hs.1.1
  have hVs : ((Vs s : 𝒳 K) : V) = Vs (s : V) := Sub.eq₁ (M := 𝒳 K) (F := Vs) (F' := Vs) (by prove_same) s
  let U : Fin m → seg ((G K).chkEmb s) := fun i => ⟨(G K).val (τ i), (G K).val_mem_Vs hsO (Sub.coe_mem.1 (hVs ▸ hτ i))⟩
  have h1 : ¬ φ.Realize Empty.elim ![U i₀] := fun h => k3
    ((segEmb ((G K).chkEmb.isOrd_iff.2 hsO)).realize_sigma1 hψ U (hφψ _ _ h U rfl))
  exact not_realize_of_equality hs hPs hNs hμ hsμ hδμ hμl hφ (b := kk X (f : V)) (b' := U i₀)
    (by rw [← e1, k2]) h1 (realize_of_box hsize hb)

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
    (hh : h ∈ fnS (condK κ δ) N) (hpf : Pr p (dom f)) (hph : Pr p (dom h)) {φ : L.BoundedFormula Empty 1} (hφ : IsPi2 φ)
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
  -- a beth fixed point `s` such that `V_s` contains the parameters, and a regular cardinal `μ > s`
  have hTO := isTrans_Vs hΘ.1 _ hT
  have hδΘ := hTO _ hδT
  have hPΘ : condK κ δ ∈ Vs Θ := isTrans_mem_Vs hΘ (fun a ha => (mem_condK.1 ha).1)
    (Vs_mem_Vs hΘ (by have := (mem_Vs hΘ.1).1 hδΘ; rwa [rk_ord hδ.1] at this))
  obtain ⟨u, hu, s, μ, rfl, hs, hTs, hPs, hNs, hμ, hsμ⟩ := exists_mem_of_reflects hr (P := fun x u => ∃ s μ, u = opair s μ ∧
      IsBeth s ∧ pfst x ∈ Vs s ∧ psnd x ∈ Vs s ∧ (∀ α, α ∈ s → nmL (psnd x) α ∈ Vs s) ∧ IsReg μ ∧ s ∈ μ) (by
        unfold IsBeth IsReg IsLim IsOrd LeC IsInj IsFunc nmL nm pfst psnd app ran prod opair succ; prove_same)
    (opair_mem_Vs hΘ hT hPΘ) (by
      obtain ⟨s, hs, h1, h2⟩ := exists_isBeth_nmL (condK κ δ) (opair T (condK κ δ))
      obtain ⟨μ, hμ, hsμ⟩ := exists_smallCard_mem hs.1.1
      have h3 := isTrans_Vs hs.1.1
      have h4 := h3 _ h1 (upair T (condK κ δ)) (by simp [opair])
      exact ⟨_, s, μ, rfl, hs, by rw [pfst_opair]; exact h3 _ h4 _ (by simp), by rw [psnd_opair]; exact h3 _ h4 _ (by simp),
        by rw [psnd_opair]; exact h2, hμ.1, hsμ⟩)
  rw [pfst_opair] at hTs
  rw [psnd_opair] at hPs hNs
  have hsT := isTrans_Vs hs.1.1 _ hTs
  have hδμ : δ ∈ μ := hμ.1.1.trans (by have := (mem_Vs hs.1.1).1 (hsT _ hδT); rwa [rk_ord hδ.1] at this) hsμ
  have hsμΘ : upair s μ ∈ Vs Θ := isTrans_Vs hΘ.1 _ hu _ (by simp [opair])
  have hT₁ : ∀ {x}, x ∈ T → x ∈ T ∪ upair s μ := fun h => mem_union.2 (.inl h)
  obtain ⟨F, rfl, rfl, rfl, ⟨htp, htf, hth, htN, htc⟩, ht⟩ := exists_frame' hδ hκ hΘ hr hc (union_mem_Vs hΘ hT hsμΘ) (hT₁ hδT)
    ⟨hT₁ hT'.1, hT₁ hT'.2.1, hT₁ hT'.2.2.1, hT₁ hT'.2.2.2.1, hT₁ hT'.2.2.2.2⟩ (τ := Fin.append ![s, μ] τ) fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; fin_cases i <;> simp
      · rw [Fin.append_right]; exact hT₁ (hτ i)
  have hts : F.IsPar s := by have := ht (Fin.castAdd m 0); rwa [Fin.append_left] at this
  have htμ : F.IsPar μ := by have := ht (Fin.castAdd m 1); rwa [Fin.append_left] at this
  have ht2 : ∀ i, F.IsPar (τ i) := fun i => by have := ht (Fin.natAdd 2 i); rwa [Fin.append_right] at this
  -- a generic filter with a condition that captures `p`
  obtain ⟨K, X₀, hX₀, hcap⟩ := Frame.exists_generic_captures (F := F) hp
  have h𝒳 : ∀ {t : V}, F.IsPar t → t ∈ Frame.𝒳 K := fun h =>
    Frame.mem_𝒳_of hX₀ (Frame.const_mem hX₀ h.2) (F.Vsl_subset _ h.1)
  let p' : Frame.𝒳 K := ⟨p, h𝒳 htp⟩
  let f' : Frame.𝒳 K := ⟨f, h𝒳 htf⟩
  let h' : Frame.𝒳 K := ⟨h, h𝒳 hth⟩
  let N' : Frame.𝒳 K := ⟨N, h𝒳 htN⟩
  let cn' : Frame.𝒳 K := ⟨cn, h𝒳 htc⟩
  let s' : Frame.𝒳 K := ⟨s, h𝒳 hts⟩
  let μ' : Frame.𝒳 K := ⟨μ, h𝒳 htμ⟩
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
  have hμl : μ ∈ F.l := by have := (mem_Vs F.lim_l.1).1 htμ.1; rwa [rk_ord hμ.1.1] at this
  exact Frame.false_of_counterexample (p := p') (f := f') (h := h') (N := N') (c := cn') (s := s') (μ := μ') (τ := τ') (i₀ := i₀)
    (φ := φ) (ψ := ψ) hX₀ hpG hcap hN (Frame.const_mem hX₀ htf.2) (Frame.const_mem hX₀ hth.2) hf hh hpf hph
    hs hPs hNs hμ hsμ hδμ hμl (fun i => hsT _ (hτ i)) hφ hψ hφψ hbox k1 k2 k3 k4

end UltimateL
