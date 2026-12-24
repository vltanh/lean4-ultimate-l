module

public import UltimateL.Basic.Determinacy.RealizedCopies
public import UltimateL.Basic.SetTheory.Lift
public import UltimateL.Basic.UniversallyBaire.Threads

/-!
# There are no continuously ill-founded sequences of ultrapowers

* `exists_isCl`: every countable set is included in a countable set with the closure properties `IsCl`.
* `CtsIll`: models `Q(n)` and extenders `E(n) ∈ Q(n)` for `n < ω`, such that `Q(n + 1)` is an element, and a level, of the ultrapower of an earlier model
  `Q(k(n))` by `E(n)`.
* `CtsIll.false`: there is no such sequence. The models would be copied to models `R(n)` with `R(n + 1) ∈ R(n)`.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Lemma 2.8.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### Countable closed sets -/

/-- The operations of `IsCl` and the formation of pairs. -/
noncomputable def cloF (x y : V) : V :=
  ((upair (opair x y) (snoc x y) ∪ upair (app x y) (SatF x)) ∪ (upair (lam omega (app x)) (cmpA (pfst x) (psnd x) y) ∪
    upair (sepS (pfst x) (psnd x) y) (lam x fun u => u))) ∪ upair (cst x y) (cst x y)

@[defn] protected theorem DT.cloF {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => cloF (f c) (g c) := by unfold SetModel.cloF; prove_def

/-! ### The sequences of ultrapowers -/

/-- The condition on the stage `n` of the sequence. -/
structure CtsStage (Q k W E P B C D N v L n : V) : Prop where
  k_mem : app k n ∈ succ n
  coll : CollW (app Q n)
  ult : UltCtx (app Q (app k n)) (app W n) (app E n) (app P n) (app B n) (app C n)
  isUlt : IsUlt (app E n) (app P n) (app B n) (app C n) (app Q (app k n)) (app N n) (app v n)
  mem : app W n ∈ app Q n ∧ app E n ∈ app Q n ∧ app P n ∈ app Q n ∧ app B n ∈ app Q n ∧ app C n ∈ app Q n
  mem' : app P n ∈ app Q (app k n)
  pairB : prod (app B n) (app B n) ⊆ app B n
  lvl : IsLvl (app N n) (app Q (succ n))
  hull : HullP (app N n) (app Q (succ n)) (app D n) (app L n)
  D_mem : app D n ∈ app C n
  D_sub : app D n ⊆ app Q (succ n)
  D_trans : IsTrans (app D n)
  D_pair : prod (app D n) (app D n) ⊆ app D n
  D_nat : omega ∈ app D n ∧ Vs omega ∈ app D n
  agree : ∀ m, m ∈ n → app D m ⊆ app D n
  k_lt : app k n ∈ n → app P n ∈ app D (app k n)

/-- The sequences of ultrapowers that are continuously ill-founded: every model is an element of an ultrapower of an earlier one. -/
def CtsIll (Q k W E P B C D N v L : V) : Prop := (∀ n, n ∈ (omega : V) → IsMdl (app Q n)) ∧ ∀ n, n ∈ (omega : V) → CtsStage Q k W E P B C D N v L n

/-- The copies of the first `n + 1` models: `s(m)` is the pair of an elementary map from the part of `Q(m)` in `X` and its target. -/
def CopInv (Q D X s n : V) : Prop := IsFunc s (succ n) (prod (power (prod X (app Q ∅))) (succ (app Q ∅))) ∧ ∀ m, m ∈ succ n →
  PEmb (pfst (app s m)) (X ∩ app Q m) (app Q m) (psnd (app s m)) ∧ IsMdl (psnd (app s m)) ∧ CollW (psnd (app s m)) ∧
    (∀ i, i ∈ m → ∀ x, x ∈ X → x ∈ app D i → app (pfst (app s m)) x = app (pfst (app s i)) x) ∧ ∀ i, m = succ i → psnd (app s m) ∈ psnd (app s i)

@[defn] protected theorem DP.copInv {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => CopInv (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.CopInv; prove_def

/-- The set `X` contains the data and is closed under the choices of levels and of representations. -/
structure CopSet (Q k W E P B C D N v L X : V) : Prop where
  cl : IsCl X
  leC : X ≼ᶜ omega
  data : ∀ n, n ∈ (omega : V) → app k n ∈ X ∧ app Q n ∈ X ∧ app W n ∈ X ∧ app E n ∈ X ∧ app P n ∈ X ∧ app B n ∈ X ∧ app C n ∈ X ∧ app D n ∈ X ∧ app L n ∈ X
  lvlQ : ∀ n, n ∈ (omega : V) → ∀ x, x ∈ X → x ∈ app Q n → ∃ L, L ∈ X ∧ IsLvl (app Q n) L ∧ x ∈ L
  lvlN : ∀ n, n ∈ (omega : V) → ∀ x, x ∈ X → x ∈ app N n → ∃ L, L ∈ X ∧ IsLvl (app N n) L ∧ x ∈ L
  rep : ∀ n, n ∈ (omega : V) → RepIn X (app Q (app k n)) (app B n) (app C n) (app N n) (app v n)

namespace CtsIll

variable {Q k W E P B C D N v L : V} (h : CtsIll Q k W E P B C D N v L)

include h

theorem k_omega {m : V} (hm : m ∈ (omega : V)) : app k m ∈ (omega : V) := by
  rcases mem_succ.1 (h.2 m hm).k_mem with h1 | h1
  · exact isOrd_omega.1 m hm _ h1
  · rwa [h1]

variable {X : V} (hX : CopSet Q k W E P B C D N v L X)

include hX

theorem isDom_Q {m : V} (hm : m ∈ (omega : V)) : IsDom (X ∩ app Q m) (app Q m) :=
  hX.cl.isDom (h.1 m hm) ⟨_, (h.2 m hm).mem.1⟩ (hX.lvlQ m hm)

end CtsIll

end ZF

section ZFC

variable [IsZFC V]

theorem Vs_omega_leC : Vs omega ≼ᶜ (omega : V) := by
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
  have h1 : Vs (omega : V) = bigU omega Vs := SetModel.ext fun x => by
    rw [mem_bigU]
    exact ⟨fun hx => ⟨_, succ_mem_omega ((SetModel.mem_Vs isOrd_omega).1 hx), mem_Vs_succ_rk x⟩, fun ⟨k, hk, hx⟩ => Vs_mono (isOrd_omega.mem hk) isOrd_omega (isOrd_omega.1 k hk) x hx⟩
  rw [← hκ.sizeLt_iff, h1]
  exact hκ.smallCard.bigU hκ.smallCard.omega_lt (by prove_def) fun k hk => hκ.sizeLt_iff.2 (fins_leC_omega (Vs_mem_fins hk))

theorem exists_isCl {A : V} (hA : A ≼ᶜ omega) : ∃ X, A ⊆ X ∧ X ≼ᶜ omega ∧ IsCl X ∧ ∀ x, x ∈ X → ∀ y, y ∈ X → opair x y ∈ X := by
  obtain ⟨κ, hκ⟩ := exists_omega1 (V := V)
  have hs := hκ.smallCard
  have hd : DT fun c : Fin 2 → V => cloF (c 0) (c 1) := by prove_def
  have h2 : ∀ x y : V, SizeLt (upair x y) κ := fun x y => by
    rw [show upair x y = upair x x ∪ upair y y from SetModel.ext fun z => by simp]
    exact hs.union (hs.singleton x) (hs.singleton y)
  let A' : V := (A ∪ Vs omega) ∪ upair omega (Vs omega)
  have hA' : SizeLt A' κ := hs.union (hs.union (hκ.sizeLt_iff.2 hA) (hκ.sizeLt_iff.2 Vs_omega_leC)) (h2 _ _)
  have hsub : A' ⊆ clo cloF A' := subset_clo hd
  have hcl : ∀ {x y}, x ∈ clo cloF A' → y ∈ clo cloF A' → ∀ z, z ∈ cloF x y → z ∈ clo cloF A' := fun hx hy z hz => clo_closed hd hx hy z hz
  have hW : Vs omega ⊆ clo cloF A' := fun x hx => hsub _ (mem_union.2 (.inl (mem_union.2 (.inr hx))))
  have h0 : ∅ ∈ clo cloF A' := hW _ (omega_subset_Vs empty_mem_omega)
  have hp : ∀ x, x ∈ clo cloF A' → ∀ y, y ∈ clo cloF A' → opair x y ∈ clo cloF A' := fun x hx y hy => hcl hx hy _ (by simp [cloF])
  refine ⟨clo cloF A', fun x hx => hsub _ (mem_union.2 (.inl (mem_union.2 (.inl hx)))), hκ.sizeLt_iff.1 (sizeLt_clo hd hs hA' fun x y _ _ =>
    hs.union (hs.union (hs.union (h2 _ _) (h2 _ _)) (hs.union (h2 _ _) (h2 _ _))) (h2 _ _)), ⟨hW, hsub _ (mem_union.2 (.inr (by simp))), hsub _ (mem_union.2 (.inr (by simp))),
      fun s hs => ?_, fun x hx y hy => hcl hx hy _ (by simp [cloF]), fun Q hQ => hcl hQ h0 _ (by simp [cloF]), fun s hs => hcl hs h0 _ (by simp [cloF]),
      fun B hB f hf i hi => ?_, fun B hB s hs Y hY => ?_, fun B hB => hcl hB h0 _ (by simp [cloF]), fun B hB x hx => hcl hB hx _ (by simp [cloF])⟩, hp⟩
  · obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
    refine omega_induction (P := fun k => ∀ s, IsFunc s k (clo cloF A') → s ∈ clo cloF A') (by prove_def) (fun s hs => ?_) (fun k hk ih s hs => ?_) hk s hs
    · rwa [show s = ∅ from eq_empty_iff.2 fun p hp => by obtain ⟨a, _, ha, -, -⟩ := mem_prod.1 (hs.1 p hp); exact notMem_empty a ha]
    · have h3 := hs.rst fun i hi => mem_succ.2 (.inl hi)
      have h4 := hs.app_mem (mem_succ.2 (.inr rfl))
      rw [show s = snoc (rst s k) (app s k) from hs.isFn.ext (isFunc_snoc h3 h4).isFn fun i hi => ?_]
      · exact hcl (ih _ h3) h4 _ (by simp [cloF])
      · rcases mem_succ.1 hi with hi | rfl
        · rw [app_snoc_of_mem h3 h4 hi, hs.app_rst (fun i hi => mem_succ.2 (.inl hi)) hi]
        · rw [app_snoc_last h3 h4]
  · exact hcl (hp _ hB _ hf) hi _ (by simp [cloF])
  · exact hcl (hp _ hB _ hs) hY _ (by simp [cloF])

namespace CtsIll

variable {Q k W E P B C D N v L : V} (h : CtsIll Q k W E P B C D N v L)

include h

theorem exists_copSet : ∃ X, CopSet Q k W E P B C D N v L X := by
  let Z : V := bigU omega (app Q) ∪ bigU omega (app N)
  have hZQ : ∀ {m x}, m ∈ (omega : V) → x ∈ app Q m → opair m x ∈ prod omega Z := fun hm hx => opair_mem_prod.2 ⟨hm, mem_union.2 (.inl ((mem_bigU).2 ⟨_, hm, hx⟩))⟩
  have hZN : ∀ {m x}, m ∈ (omega : V) → x ∈ app N m → opair m x ∈ prod omega Z := fun hm hx => opair_mem_prod.2 ⟨hm, mem_union.2 (.inr ((mem_bigU).2 ⟨_, hm, hx⟩))⟩
  obtain ⟨g₁, -, h1⟩ := exists_fn (R := fun z y => psnd z ∈ app Q (pfst z) → IsLvl (app Q (pfst z)) y ∧ psnd z ∈ y) (prod omega Z) fun z hz => by
    obtain ⟨m, x, hm, -, rfl⟩ := mem_prod.1 hz
    simp only [pfst_opair, psnd_opair]
    by_cases hx : x ∈ app Q m
    · obtain ⟨L, hL⟩ := (h.1 m hm).lvl x hx; exact ⟨L, fun _ => hL⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  obtain ⟨g₂, -, h2⟩ := exists_fn (R := fun z y => psnd z ∈ app N (pfst z) → IsLvl (app N (pfst z)) y ∧ psnd z ∈ y) (prod omega Z) fun z hz => by
    obtain ⟨m, x, hm, -, rfl⟩ := mem_prod.1 hz
    simp only [pfst_opair, psnd_opair]
    by_cases hx : x ∈ app N m
    · obtain ⟨L, hL⟩ := ((h.2 m hm).ult.isMdl (h.2 m hm).isUlt).lvl x hx; exact ⟨L, fun _ => hL⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  obtain ⟨g₃, -, h3⟩ := exists_fn (R := fun z y => psnd z ∈ app N (pfst z) → ∃ f, f ∈ Fun (app Q (app k (pfst z))) (app B (pfst z)) ∧ ∃ a, a ∈ app C (pfst z) ∧
      psnd z = app (app v (pfst z)) (opair f a) ∧ y = opair f a) (prod omega Z) fun z hz => by
    obtain ⟨m, x, hm, -, rfl⟩ := mem_prod.1 hz
    simp only [pfst_opair, psnd_opair]
    by_cases hx : x ∈ app N m
    · obtain ⟨f, hf, a, ha, e⟩ := (h.2 m hm).isUlt.surj x hx
      exact ⟨opair f a, fun _ => ⟨f, hf, a, ha, e, rfl⟩⟩
    · exact ⟨∅, fun h => (hx h).elim⟩
  obtain ⟨g₄, -, h4⟩ := exists_fn (R := fun z y => y = pfst (app g₃ z)) (prod omega Z) fun z _ => ⟨_, rfl⟩
  obtain ⟨g₅, -, h5⟩ := exists_fn (R := fun z y => y = psnd (app g₃ z)) (prod omega Z) fun z _ => ⟨_, rfl⟩
  let c : Fin 15 → V := ![Q, k, W, E, P, B, C, D, N, v, L, g₁, g₂, g₄, g₅]
  obtain ⟨X, hA, hXc, hX, hXp⟩ := exists_isCl (repl_leC omega (F := app (vc c)))
  have hc : ∀ i, c i ∈ X := fun i => hA _ ((mem_repl).2 ⟨_, num_mem_omega i, (app_vc c i).symm⟩)
  refine ⟨X, hX, hXc, fun m hm => ?_, fun m hm x hx hxQ => ?_, fun m hm x hx hxN => ?_, fun m hm x hx hxN => ?_⟩
  · have := fun i => hX.app_mem _ (hc i) _ (hX.nat_mem hm)
    exact ⟨this 1, this 0, this 2, this 3, this 4, this 5, this 6, this 7, this 10⟩
  · have h6 := h1 _ (hZQ hm hxQ)
    simp only [pfst_opair, psnd_opair] at h6
    exact ⟨_, hX.app_mem _ (hc 11) _ (hXp _ (hX.nat_mem hm) _ hx), h6 hxQ⟩
  · have h6 := h2 _ (hZN hm hxN)
    simp only [pfst_opair, psnd_opair] at h6
    exact ⟨_, hX.app_mem _ (hc 12) _ (hXp _ (hX.nat_mem hm) _ hx), h6 hxN⟩
  · have hz := hZN hm hxN
    have hzX := hXp _ (hX.nat_mem hm) _ hx
    have h6 := h3 _ hz
    simp only [pfst_opair, psnd_opair] at h6
    obtain ⟨f, hf, a, ha, h7, h8⟩ := h6 hxN
    have h10 := hX.app_mem _ (hc 13) _ hzX
    have h11 := hX.app_mem _ (hc 14) _ hzX
    change app g₄ (opair m x) ∈ X at h10
    change app g₅ (opair m x) ∈ X at h11
    rw [h4 _ hz, h8, pfst_opair] at h10
    rw [h5 _ hz, h8, psnd_opair] at h11
    exact ⟨f, h10, hf, a, h11, ha, h7⟩

end CtsIll

namespace CtsIll

variable {Q k W E P B C D N v L : V} (h : CtsIll Q k W E P B C D N v L)

include h

variable {X : V} (hX : CopSet Q k W E P B C D N v L X)

include hX

/-- **The copying argument, one step.** -/
theorem exists_next {s m : V} (hm : m ∈ (omega : V)) (hs : CopInv Q D X s m) : ∃ t, CopInv Q D X t (succ m) ∧ ∀ i, i ∈ succ m → app t i = app s i := by
  have hS := h.2 m hm
  have hk := h.k_omega hm
  have hm' := succ_mem_omega hm
  obtain ⟨hkX, hQX, hWX, hEX, hPX, hBX, hCX, hDX, hLX⟩ := hX.data m hm
  obtain ⟨hWQ, hEQ, hPQ, hBQ, hCQ⟩ := hS.mem
  obtain ⟨hτ, hRm, hRc, hag, -⟩ := hs.2 m (mem_succ.2 (.inr rfl))
  obtain ⟨hσ, hKm, hKc, -, -⟩ := hs.2 _ hS.k_mem
  generalize hτe : pfst (app s m) = τ at hτ hag
  generalize hRe : psnd (app s m) = R' at hτ hRm hRc
  generalize hσe : pfst (app s (app k m)) = σ at hσ
  generalize hKe : psnd (app s (app k m)) = R at hσ hKm hKc
  -- the maps agree on the sets that are measured
  have hag' : ∀ x, x ∈ X → (x ∈ app P m ∨ x = app P m) → app σ x = app τ x := fun x hx hxP => by
    rcases mem_succ.1 hS.k_mem with h1 | h1
    · have h2 := hS.k_lt h1
      have h3 : x ∈ app D (app k m) := hxP.elim (fun h4 => (h.2 _ hk).D_trans _ h2 _ h4) fun h4 => h4 ▸ h2
      rw [hag _ h1 x hx h3, hσe]
    · rw [← hσe, h1, hτe]
  have hQQ : ∀ {Y}, Y ∈ X → Y ∈ app P m → Y ∈ X ∩ app Q m := fun hY hYP => mem_inter.2 ⟨hY, (h.1 m hm).trans _ hPQ _ hYP⟩
  have hCC : ∀ {a}, a ∈ X → a ∈ app C m → a ∈ X ∩ app Q m := fun ha haC => mem_inter.2 ⟨ha, (h.1 m hm).trans _ hCQ _ haC⟩
  have dP := mem_inter.2 ⟨hPX, hPQ⟩
  have dB := mem_inter.2 ⟨hBX, hBQ⟩
  have dC := mem_inter.2 ⟨hCX, hCQ⟩
  have dE := mem_inter.2 ⟨hEX, hEQ⟩
  have hBe := hag' _ hBX (.inl hS.ult.B_mem_P)
  have hU' := hS.ult.map hσ hKm hτ hRm (mem_inter.2 ⟨hWX, hWQ⟩) dE dP dB dC (mem_inter.2 ⟨hPX, hS.mem'⟩) (mem_inter.2 ⟨hBX, hS.ult.B_mem⟩)
    (hag' _ hPX (.inr rfl)) hBe hS.pairB
  obtain ⟨N', v', hN'⟩ := hU'.exists_isUlt
  have hctx : CopyCtx X (app Q (app k m)) (app W m) (app E m) (app P m) (app B m) (app C m) (app N m) (app v m) σ R (app τ (app W m)) (app τ (app E m)) (app τ (app P m))
      (app τ (app B m)) (app τ (app C m)) N' v' τ :=
    { cl := hX.cl, ult := hS.ult, isUlt := hS.isUlt, rep := hX.rep m hm, B_mem := hBX, emb := hσ, ult' := hU', isUlt' := hN', map_B := hBe
      map_P := fun Y hY hYP => by rw [hag' Y hY (.inl hYP)]; exact (hτ.mem_map (hQQ hY hYP) dP).2 hYP
      tau_mem := fun a ha haC => (hτ.mem_map (hCC ha haC) dC).2 haC
      tau_app := fun a ha haC i hi => by
        have hi' := hX.cl.nat_mem hi
        rw [hτ.map_app (hCC ha haC) (hτ.dom.fin _ (omega_subset_Vs hi)) (hCC (hX.cl.app_mem _ ha _ hi') (hS.ult.appC _ haC _)), hτ.map_nat hi]
      tau_fix := hτ.fix, tau_omega := hτ.nat, tau_codes := hτ.codes
      tau_ext := fun Y hY hYP a ha haC => by
        rw [hag' Y hY (.inl hYP)]
        exact hτ.d0 (p := fun _ c => c 2 ∈ app (c 0) (c 1)) (.memApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![app E m, Y, a])
          (forall_vecCons dE (forall_vecCons (hQQ hY hYP) (forall_vecCons (hCC ha haC) forall_vecEmpty))) }
  have hTm := h.1 _ hm'
  have hNd := hX.cl.isDom (hS.ult.isMdl hS.isUlt) ⟨_, hS.lvl.mem⟩ (hX.lvlN m hm)
  have hTX := (hX.data _ hm').2.1
  have hTd := h.isDom_Q hX hm'
  obtain ⟨y, hy, hy1, hy2⟩ := exists_enum_omega ∅ ((leC_of_subset (y := X) fun x (hx : x ∈ X ∩ app Q (succ m)) => (mem_inter.1 hx).1).trans hX.leC)
  obtain ⟨ρ, S, hρ, hSm, hSc, hSR, hρD⟩ := hctx.exists_step hNd (T := app Q (succ m)) (D := app D m) (L := app L m) (R' := R') (y := y) hTX hS.lvl hTm
    (h.2 _ hm').coll hTd hDX hS.D_mem hS.D_trans hS.D_pair hS.D_nat.2 hS.D_nat.1 hLX hS.hull hS.D_sub (hy.isFunc fun i hi => (hy1 i hi).elim (fun h1 => h1) fun h1 => by
      rw [h1]; exact hTd.fin _ (omega_subset_Vs empty_mem_omega)) (fun x hx hxT => let ⟨i, hi, e⟩ := hy2 x (mem_inter.2 ⟨hx, hxT⟩); ⟨i, hi, e.symm⟩) hRm hRc (hτ.func.app_mem dC)
  -- the pair of the new map and its target
  have hQ0 := (h.1 ∅ empty_mem_omega).trans
  have hRQ : R' ∈ succ (app Q ∅) := by
    obtain ⟨a, b, -, hb, e⟩ := mem_prod.1 (hs.1.app_mem (mem_succ.2 (.inr rfl)))
    rwa [← hRe, e, psnd_opair]
  have hSQ : S ∈ app Q ∅ := by
    rcases mem_succ.1 hRQ with h1 | h1
    · exact hQ0 _ h1 _ hSR
    · rwa [← h1]
  have hnew : opair ρ S ∈ prod (power (prod X (app Q ∅))) (succ (app Q ∅)) := opair_mem_prod.2 ⟨mem_power.2 fun p hp => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hρ.func.1 p hp)
    exact opair_mem_prod.2 ⟨(mem_inter.1 ha).1, hQ0 _ hSQ _ hb⟩, mem_succ.2 (.inl hSQ)⟩
  have hold : ∀ {i}, i ∈ succ m → app (snoc s (opair ρ S)) i = app s i := fun hi => app_snoc_of_mem hs.1 hnew hi
  have hlast : app (snoc s (opair ρ S)) (succ m) = opair ρ S := app_snoc_last hs.1 hnew
  refine ⟨snoc s (opair ρ S), ⟨isFunc_snoc hs.1 hnew, fun j hj => ?_⟩, fun i hi => hold hi⟩
  rcases mem_succ.1 hj with hj | rfl
  · have hjω := isOrd_omega.1 _ hm' _ hj
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs.2 j hj
    rw [hold hj]
    refine ⟨h1, h2, h3, fun i hi x hx hxD => ?_, fun i hi => ?_⟩
    · rw [h4 i hi x hx hxD, hold ((isOrd_omega.mem hm').trans hi hj)]
    · rw [hold ((isOrd_omega.mem hm').trans (hi ▸ mem_succ.2 (.inr rfl)) hj)]; exact h5 i hi
  · rw [hlast, pfst_opair, psnd_opair]
    refine ⟨hρ, hSm, hSc, fun i hi x hx hxD => ?_, fun i hi => ?_⟩
    · rw [hold hi]
      rcases mem_succ.1 hi with hi' | rfl
      · rw [hρD x hx (hS.agree i hi' x hxD), hag i hi' x hx hxD]
      · rw [hρD x hx hxD, hτe]
    · obtain rfl := succ_inj hi
      rw [hold (mem_succ.2 (.inr rfl)), hRe]; exact hSR

omit hX in
/-- **There are no continuously ill-founded sequences of ultrapowers.** -/
theorem false : False := by
  obtain ⟨X, hX⟩ := h.exists_copSet
  have h0 := empty_mem_omega (V := V)
  let Z : V := prod (power (prod X (app Q ∅))) (succ (app Q ∅))
  have hD := h.isDom_Q hX h0
  -- the first copy is the identity
  have hid : IsFunc (lam (X ∩ app Q ∅) fun x => x) (X ∩ app Q ∅) (app Q ∅) := (isFn_lam _).isFunc fun x hx => by rw [app_lam hx]; exact (mem_inter.1 hx).2
  have hZ0 : opair (lam (X ∩ app Q ∅) fun x => x) (app Q ∅) ∈ Z := opair_mem_prod.2 ⟨mem_power.2 fun p hp => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hid.1 p hp)
    exact opair_mem_prod.2 ⟨(mem_inter.1 ha).1, hb⟩, mem_succ.2 (.inr rfl)⟩
  have he : IsFunc (∅ : V) ∅ Z := ⟨fun p hp => (notMem_empty p hp).elim, fun p hp => (notMem_empty p hp).elim⟩
  have hs0 := isFunc_snoc he hZ0
  have hI0 : CopInv Q D X (snoc ∅ (opair (lam (X ∩ app Q ∅) fun x => x) (app Q ∅))) ∅ := by
    refine ⟨hs0, fun m hm => ?_⟩
    obtain rfl : m = ∅ := (mem_succ.1 hm).elim (fun h => (notMem_empty _ h).elim) fun h => h
    rw [app_snoc_last he hZ0, pfst_opair, psnd_opair]
    refine ⟨.of_d0 hD (h.1 _ h0).trans hid (fun c hc => by rw [app_lam (hD.fin c hc)]) (by rw [app_lam hD.nat]) (by rw [app_lam hD.codes])
      (fun K hK hKQ => by rwa [app_lam hK]) (fun {j p} _ c hc => by rw [show (fun i => app (lam (X ∩ app Q ∅) fun x => x) (c i)) = c from funext fun i => app_lam (hc i)]),
      h.1 _ h0, (h.2 _ h0).coll, fun i hi => (notMem_empty _ hi).elim, fun i hi => (succ_ne_empty _ hi.symm).elim⟩
  obtain ⟨F, hF, hF0, hF1⟩ := exists_dc (S := FinSeq Z) (R := fun m s t => CopInv Q D X s m → CopInv Q D X t (succ m) ∧ ∀ i, i ∈ succ m → app t i = app s i) (by prove_def)
    (mem_FinSeq.2 ⟨_, succ_mem_omega h0, hs0⟩) fun m hm s hs => by
      by_cases hI : CopInv Q D X s m
      · obtain ⟨t, ht, ht'⟩ := h.exists_next hX hm hI
        exact ⟨t, mem_FinSeq.2 ⟨_, succ_mem_omega (succ_mem_omega hm), ht.1⟩, fun _ => ⟨ht, ht'⟩⟩
      · exact ⟨s, hs, fun h => (hI h).elim⟩
  have hI : ∀ m, m ∈ (omega : V) → CopInv Q D X (app F m) m := fun m hm =>
    omega_induction (P := fun m => CopInv Q D X (app F m) m) (by prove_def) (by rw [hF0]; exact hI0) (fun m hm ih => (hF1 m hm ih).1) hm
  refine not_descending_from (F := fun m => psnd (app (app F m) m)) (by prove_def) h0 fun m hm _ => ?_
  have h1 := ((hI _ (succ_mem_omega hm)).2 (succ m) (mem_succ.2 (.inr rfl))).2.2.2.2 m rfl
  rwa [(hF1 m hm (hI m hm)).2 m (mem_succ.2 (.inr rfl))] at h1

end CtsIll

end ZFC

end SetModel
