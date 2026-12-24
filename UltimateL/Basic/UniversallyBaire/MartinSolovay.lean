module

public import UltimateL.Basic.UniversallyBaire.SystemTrees
public import UltimateL.Basic.Forcing.Iteration
public import UltimateL.Basic.Forcing.SmallForcing
public import UltimateL.Basic.StationaryTower.MeasureTransfer

/-!
# Countable systems of measures define universally Baire sets

Let `G` be `V`-generic for `ℙ`. A set of reals `A` of `V[G]` is universally Baire if there are, for arbitrarily large `κ`, a sequence `σ` of
ultrafilters of `V` on `V_κ` that are closed under intersections of families that are indexed by elements of `V_κ` (`IsCM`), and a set `E` such that `x ∈ A` if and only if there is `e : ω → ω` with `(e(n), x ↾ n) ∈ E` for all `n` and `⟨σ(e(n))⟩`
countably complete, in the sense of `CC` (`Generic.isUB_of_measures`).

For a forcing notion `ℚ` of `V[G]` take `κ` larger than the iteration of `ℙ` and `ℚ`. In a `ℚ`-generic extension, a real `x` for which no such `e` exists is in
the projection of the second tree of the system, a form of the Martin–Solovay tree (`Generic.mem_proj₂`): the sequences through the uniform sets of `Generic.exists_uniform` have ranks, and the rank functions
agree with functions of `V` on large sets.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Ranks

variable {V : Type u} [L.Structure V] [IsZF V]

/-- One step down in the tree of the pairs `(s, u)` with `u ∈ B(s)`, for the sequences `s` that `E` and `x` admit. -/
def StepR (E x B y z : V) : Prop := ∃ n, n ∈ (omega : V) ∧ IsFunc (pfst z) (succ n) omega ∧ IsFunc (pfst y) (succ (succ n)) omega ∧ pfst z = rst (pfst y) (succ n) ∧
  (∀ l, l ∈ succ (succ n) → opair (app (pfst y) l) (rst x l) ∈ E) ∧ IsFn (psnd z) n ∧ IsFn (psnd y) (succ n) ∧ psnd z = rst (psnd y) n ∧
    psnd z ∈ app B (pfst z) ∧ psnd y ∈ app B (pfst y)

@[defn] protected theorem DP.stepR {n : ℕ} {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => StepR (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold StepR; prove_def

end Ranks

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The tree of the pairs `(s, u)` is well founded if no admitted sequence `e` gives a thread. -/
theorem exists_ranks_stepR {E x B Y : V} (hY : IsTrans Y)
    (h : ∀ e, IsFunc e omega omega → (∀ n, n ∈ (omega : V) → opair (app e n) (rst x n) ∈ E) → ¬ Thr (lam omega fun n => app B (rst e (succ n)))) :
    ∃ c : V, ∀ z, z ∈ prod (fins (prod omega omega)) Y → ∀ w, w ∈ app c z ↔ ∃ y, y ∈ prod (fins (prod omega omega)) Y ∧ StepR E x B y z ∧ w = app c y := by
  refine exists_collapse (R := StepR E x B) (by prove_def) fun D hD ⟨z₀, hz₀⟩ => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, -, h1⟩ := exists_dc (S := D) (R := fun _ z y => StepR E x B y z) (by prove_def) hz₀ fun _ _ z hz => hcon z hz
  let c₁ : V := lam omega fun k => pfst (app f k)
  let c₂ : V := lam omega fun k => psnd (app f k)
  have hc₁ : ∀ k, k ∈ (omega : V) → app c₁ k = pfst (app f k) := fun k hk => app_lam hk
  have hc₂ : ∀ k, k ∈ (omega : V) → app c₂ k = psnd (app f k) := fun k hk => app_lam hk
  have h2 : ∀ k, k ∈ (omega : V) → dom (app c₂ k) ∈ (omega : V) ∧ IsFunc (app c₁ k) (succ (dom (app c₂ k))) omega ∧ IsFunc (app c₂ k) (dom (app c₂ k)) Y ∧
      dom (app c₂ (succ k)) = succ (dom (app c₂ k)) ∧ app c₁ k = rst (app c₁ (succ k)) (succ (dom (app c₂ k))) ∧ app c₂ k = rst (app c₂ (succ k)) (dom (app c₂ k)) ∧
      (∀ l, l ∈ succ (succ (dom (app c₂ k))) → opair (app (app c₁ (succ k)) l) (rst x l) ∈ E) ∧ app c₂ k ∈ app B (app c₁ k) := fun k hk => by
    rw [hc₁ k hk, hc₂ k hk, hc₁ _ (succ_mem_omega hk), hc₂ _ (succ_mem_omega hk)]
    obtain ⟨n, hn, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h1 k hk
    obtain ⟨a, b, -, hb, h11⟩ := mem_prod.1 (hD _ (hf.app_mem hk))
    rw [h7.dom_eq, h8.dom_eq]
    refine ⟨hn, h3, h7.isFunc fun a' ha' => ?_, rfl, h5, h9, h6, h10⟩
    have h12 : psnd (app f k) ∈ Y := by rw [h11, psnd_opair]; exact hb
    exact hY.snd_mem (hY _ h12 _ (h7.mem_iff.2 ⟨a', ha', rfl⟩))
  obtain ⟨e, he, he1, he2⟩ := exists_glue (c := c₁) (Y := omega) fun k hk => by
    obtain ⟨h3, h4, -, h5, h6, -⟩ := h2 k hk
    rw [h4.dom_eq, (h2 _ (succ_mem_omega hk)).2.1.dom_eq, h5]
    exact ⟨succ_mem_omega h3, h4, rfl, h6⟩
  obtain ⟨t, ht, ht1, -⟩ := exists_glue (c := c₂) (Y := Y) fun k hk => by
    obtain ⟨h3, -, h4, h5, -, h6, -⟩ := h2 k hk
    exact ⟨h3, h4, h5, h6⟩
  refine h e he (fun l hl => ?_) ⟨t, ht.isFn, dom (app c₂ ∅), (h2 _ empty_mem_omega).1, fun n hn hmn => ?_⟩
  · have hl' := succ_mem_omega hl
    have h3 := (h2 l hl).2.2.2.2.2.2.1 l
    rw [he1 _ hl', (h2 _ hl').2.1.dom_eq, (h2 l hl).2.2.2.1] at h3
    have h4 : l ∈ succ (succ (dom (app c₂ l))) := by
      have h5 := he2 _ hl' l (mem_succ.2 (.inr rfl))
      rwa [(h2 _ hl').2.1.dom_eq, (h2 l hl).2.2.2.1] at h5
    rw [he.app_rst (mem_omega_subset (succ_mem_omega (succ_mem_omega (h2 l hl).1))) h4] at h3
    exact h3 h4
  · obtain ⟨k, hk, hkn⟩ : ∃ k, k ∈ (omega : V) ∧ dom (app c₂ k) = n := by
      refine omega_induction (P := fun n => dom (app c₂ ∅) ⊆ n → ∃ k, k ∈ (omega : V) ∧ dom (app c₂ k) = n) (by prove_def) (fun h0 => ?_) (fun n hn ih h0 => ?_) hn hmn
      · exact ⟨∅, empty_mem_omega, eq_empty_iff.2 fun z hz => notMem_empty z (h0 z hz)⟩
      · have h00 := isOrd_of_mem_omega (h2 _ empty_mem_omega).1
        rcases (h00.subset_iff (isOrd_of_mem_omega hn).succ).1 h0 with h3 | h3
        · obtain ⟨k, hk, h4⟩ := ih ((h00.mem_succ_iff (isOrd_of_mem_omega hn)).1 h3)
          exact ⟨succ k, succ_mem_omega hk, (h2 k hk).2.2.2.1.trans (congrArg succ h4)⟩
        · exact ⟨∅, empty_mem_omega, h3⟩
    have h3 := (h2 k hk).2.2.2.2.2.2.2
    rw [he1 k hk, ht1 k hk, (h2 k hk).2.1.dom_eq, hkn] at h3
    rw [app_lam hn]; exact h3

end ZFC

namespace Generic

variable {V : Type u} [L.Structure V] [IsZFC V] {ℙ : ForcingNotion V} (G : Generic ℙ) {κ μ : V}

/-- The functions of `V` that agree on large sets with the ranks. -/
theorem exists_rank_functions (hκ : IsLim κ) (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ) (hμ : SmallCard μ) (hκμ : SizeLt (Vs κ) μ) (hPμ : SizeLt ℙ.P μ) {σ E x B : G.Ext}
    (hσ : IsFunc σ omega (G.chkEmb (cms κ (Vs κ)))) (hB : ∀ n s, n ∈ (omega : G.Ext) → IsFunc s (succ n) omega → app B s ∈ app σ (app s n))
    {c : G.Ext} (hc : ∀ z, z ∈ prod (fins (prod omega omega)) (G.chkEmb (Vs κ)) → ∀ w, w ∈ app c z ↔ ∃ y, y ∈ prod (fins (prod omega omega)) (G.chkEmb (Vs κ)) ∧ StepR E x B y z ∧ w = app c y)
    {s : G.Ext} (hs : s ∈ fins (prod (omega : G.Ext) omega)) : ∃ φ Z, φ ∈ funcs (Vs κ) (succ μ) ∧ Z ⊆ Vs κ ∧ (∀ u, u ∈ Z → app φ u ∈ μ) ∧
      (∀ u, u ∈ Z → G.chkEmb (app φ u) = rk (app c (opair s (G.chkEmb u)))) ∧ (∀ u, u ∈ Vs κ → u ∉ Z → app φ u = μ) ∧
        ∀ n, n ∈ (omega : G.Ext) → IsFunc s (succ n) omega → G.chkEmb Z ∈ app σ (app s n) ∧ G.chkEmb Z ⊆ app B s := by
  let i := G.chkEmb
  have hμ' := G.smallCard_chk hμ hPμ
  have hμO := hμ'.1.1.1
  have hS : SizeLt (prod (fins (prod omega omega)) (i (Vs κ))) (i μ) := by
    refine SmallCard.prod hμ' (fins_sizeLt hμ' (SmallCard.prod hμ' (SmallCard.of_countable hμ' (.refl _)) (SmallCard.of_countable hμ' (.refl _)))) ?_
    obtain ⟨β, hβ, h1⟩ := hκμ
    exact ⟨i β, i.mem_iff.2 hβ, i.leC h1⟩
  have hrk : ∀ u, u ∈ Vs κ → rk (app c (opair s (i u))) ∈ i μ := fun u hu =>
    (mem_Vs hμO).1 (rank_mem_Vs hμ' hS (fun z hz w hw => by obtain ⟨y, hy, -, h1⟩ := (hc z hz w).1 hw; exact ⟨y, hy, h1⟩) _ (opair_mem_prod.2 ⟨hs, i.mem_iff.2 hu⟩))
  obtain ⟨Z, f', hZ, hf', hZn⟩ : ∃ Z f' : V, Z ⊆ Vs κ ∧ (∀ u, u ∈ Z → rk (app c (opair s (i u))) = i (app f' u)) ∧
      ∀ n, n ∈ (omega : G.Ext) → IsFunc s (succ n) omega → i Z ∈ app σ (app s n) ∧ i Z ⊆ app B s := by
    by_cases h : ∃ n, n ∈ (omega : G.Ext) ∧ IsFunc s (succ n) omega
    · obtain ⟨n, hn, hsn⟩ := h
      obtain ⟨U, hU, h1⟩ := i.mem_map.1 (hσ.app_mem (hsn.app_mem (mem_succ.2 (.inr rfl))))
      have hUc := mem_cms.1 hU
      obtain ⟨Z, f', hZ, h2⟩ := G.exists_mem_agree hκ hP hUc (f := lam (i (Vs κ)) fun u => rk (app c (opair s u))) fun u hu => by
        rw [app_lam (i.mem_iff.2 hu)]
        obtain ⟨v, -, h3⟩ := i.mem_map.1 (hrk u hu)
        exact ⟨v, h3⟩
      have h3 := hB n s hn hsn
      rw [h1] at h3
      obtain ⟨Z', hZ', h4⟩ := i.mem_map.1 h3
      have h5 := hUc.inter_mem hκ hω hZ hZ'
      refine ⟨Z ∩ Z', f', fun u hu => hUc.sub _ hZ u (mem_inter.1 hu).1, fun u hu => ?_, fun n' _ hsn' => ?_⟩
      · rw [← h2 u (mem_inter.1 hu).1, app_lam (i.mem_iff.2 (hUc.sub _ hZ u (mem_inter.1 hu).1))]
      · obtain rfl : n = n' := succ_inj (hsn.dom_eq.symm.trans hsn'.dom_eq)
        rw [h1, h4]
        exact ⟨i.mem_iff.2 h5, i.subset_iff.2 fun u hu => (mem_inter.1 hu).2⟩
    · exact ⟨∅, ∅, fun u hu => (notMem_empty u hu).elim, fun u hu => (notMem_empty u hu).elim, fun n hn hsn => (h ⟨n, hn, hsn⟩).elim⟩
  have hf'μ : ∀ u, u ∈ Z → app f' u ∈ μ := fun u hu => by
    have h1 := hrk u (hZ u hu)
    rwa [hf' u hu, i.mem_iff] at h1
  obtain ⟨φ, hφ, h1⟩ := exists_fn (R := fun u v => (u ∈ Z ∧ v = app f' u) ∨ (u ∉ Z ∧ v = μ)) (Vs κ) fun u _ => by
    by_cases hu : u ∈ Z
    · exact ⟨_, .inl ⟨hu, rfl⟩⟩
    · exact ⟨_, .inr ⟨hu, rfl⟩⟩
  have h2 : ∀ u, u ∈ Z → app φ u = app f' u := fun u hu => (h1 u (hZ u hu)).elim (fun h => h.2) fun h => (h.1 hu).elim
  have h3 : ∀ u, u ∈ Vs κ → u ∉ Z → app φ u = μ := fun u hu hu' => (h1 u hu).elim (fun h => (hu' h.1).elim) fun h => h.2
  refine ⟨φ, Z, mem_funcs.2 (hφ.isFunc fun u hu => ?_), hZ, fun u hu => by rw [h2 u hu]; exact hf'μ u hu, fun u hu => by rw [h2 u hu]; exact (hf' u hu).symm, h3, hZn⟩
  by_cases hu' : u ∈ Z
  · rw [h2 u hu']; exact mem_succ.2 (.inl (hf'μ u hu'))
  · rw [h3 u hu hu']; exact mem_succ.2 (.inr rfl)

/-- **The second tree in a small extension.** A real `x` for which no `e` admitted by `E` gives a countably complete sequence is in the projection of the second tree. -/
theorem mem_proj₂ (hκ : IsLim κ) (hω : omega ∈ κ) (hP : ℙ.P ∈ Vs κ) (hμ : SmallCard μ) (hκμ : SizeLt (Vs κ) μ) (hPμ : SizeLt ℙ.P μ)
    {W : Type v} [L.Structure W] [IsZFC W] {i : EndEmb V W} (j : EndEmb W G.Ext) (hji : ∀ a, j (i a) = G.chkEmb a) {π ρ E ν σ S α : W}
    (hσ : IsFunc σ omega (i (cms κ (Vs κ)))) (hS : i (funcs (Vs κ) (succ μ)) ⊆ S) (hρ : ∀ z, z ∈ S → app ρ z ∈ α ∧ app π (app ρ z) = z)
    (hν : IsFunc ν omega (fins (prod omega omega))) {x : G.Ext} (hx : IsFunc x omega omega)
    (h : ∀ e, IsFunc e omega omega → (∀ n, n ∈ (omega : G.Ext) → opair (app e n) (rst x n) ∈ j E) → ¬ CC (lam omega fun n => app (j σ) (app e n))) :
    x ∈ proj (j (iniTree α (Cond₂ π E ν (i (decR κ (funcs (Vs κ) (succ μ)))) σ))) (j α) := by
  let k := G.chkEmb
  have hκO := hκ.1
  have hσ' : IsFunc (j σ) omega (k (cms κ (Vs κ))) := by rw [← hji, ← j.map_omega]; exact j.isFunc_iff.2 hσ
  obtain ⟨B, hB, hB'⟩ := G.exists_uniform hκ hω hP hσ'
  have hYt : IsTrans (k (Vs κ)) := k.isTrans_iff.2 (isTrans_Vs hκO)
  obtain ⟨c, hc⟩ := exists_ranks_stepR (E := j E) (x := x) (B := B) hYt fun e he h1 => hB' e he (h e he h1)
  obtain ⟨Φ, -, hΦ⟩ := exists_fn (R := fun s f => f ∈ k (funcs (Vs κ) (succ μ)) ∧ ∃ Z, Z ⊆ k (Vs κ) ∧ (∀ u, u ∈ Z → app f u ∈ k μ ∧ app f u = rk (app c (opair s u))) ∧
      (∀ u, u ∈ k (Vs κ) → u ∉ Z → app f u = k μ) ∧ ∀ n, n ∈ (omega : G.Ext) → IsFunc s (succ n) omega → Z ∈ app (j σ) (app s n) ∧ Z ⊆ app B s) (fins (prod omega omega)) fun s hs => by
    obtain ⟨φ, Z, h1, h2, h3, h4, h5, h6⟩ := G.exists_rank_functions hκ hω hP hμ hκμ hPμ hσ' hB hc hs
    refine ⟨k φ, k.mem_iff.2 h1, k Z, k.subset_iff.2 h2, k.forall_mem.2 fun u hu => ?_, k.forall_mem.2 fun u hu hu' => ?_, h6⟩
    · rw [← k.map_app]; exact ⟨k.mem_iff.2 (h3 u hu), h4 u hu⟩
    · rw [← k.map_app, h5 u hu fun h => hu' (k.mem_iff.2 h)]
  have hν' : ∀ n, n ∈ (omega : G.Ext) → app (j ν) n ∈ fins (prod (omega : G.Ext) omega) := fun n hn => by
    have h1 : IsFunc (j ν) omega (fins (prod omega omega)) := by
      have h2 := j.isFunc_iff.2 hν
      rwa [j.map_fins, j.map_prod, j.map_omega] at h2
    exact h1.app_mem hn
  have hρ' : ∀ z, z ∈ j S → app (j ρ) z ∈ j α ∧ app (j π) (app (j ρ) z) = z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := j.mem_map.1 hz
    rw [← j.map_app, ← j.map_app, j.mem_iff, j.eq_iff]; exact hρ w hw
  have hgS : ∀ n, n ∈ (omega : G.Ext) → app Φ (app (j ν) n) ∈ j S := fun n hn => j.subset_iff.2 hS _ (by rw [hji]; exact (hΦ _ (hν' n hn)).1)
  let y : G.Ext := lam omega fun n => app (j ρ) (app Φ (app (j ν) n))
  have hy : IsFunc y omega (j α) := (isFn_lam _).isFunc fun n hn => by rw [show app y n = _ from app_lam hn]; exact (hρ' _ (hgS n hn)).1
  refine j.mem_proj_iniTree (by prove_def) hx hy fun l s t₀ hl hs ht₀ hsx hty j₁ j₂ n hj₁ hj₂ hn h1 h2 h3 => ?_
  have hl' := j.mem_omega_iff.2 hl
  have hsl := mem_omega_subset (succ_mem_omega hl)
  have hsl' := mem_omega_subset (succ_mem_omega hl')
  rw [j.map_succ] at hsx hty
  have hv : ∀ m, m ∈ succ l → j (app π (app t₀ m)) = app Φ (app (j ν) (j m)) := fun m hm => by
    have hm' : j m ∈ succ (j l) := by rw [← j.map_succ]; exact j.mem_iff.2 hm
    rw [j.map_app, j.map_app, hty, hy.app_rst hsl' hm', show app y (j m) = _ from app_lam (hsl' _ hm'), (hρ' _ (hgS _ (hsl' _ hm'))).2]
  have hnω := mem_omega_subset hl n hn
  have hnω' := j.mem_omega_iff.2 hnω
  -- the two sequences
  have hs' : IsFunc (j (app ν j₂)) (succ (succ (j n))) omega := by rw [← j.map_succ, ← j.map_succ, ← j.map_omega]; exact j.isFunc_iff.2 h1
  have hs₁ : j (app ν j₁) = rst (j (app ν j₂)) (succ (j n)) := by rw [h2, j.map_rst, j.map_succ]
  have hs₂ : IsFunc (j (app ν j₁)) (succ (j n)) omega := by rw [hs₁]; exact hs'.rst fun z hz => mem_succ.2 (.inl hz)
  have hcomp : ∀ m, m ∈ succ (succ (j n)) → opair (app (j (app ν j₂)) m) (rst x m) ∈ j E := fun m hm => by
    rw [← j.map_succ, ← j.map_succ] at hm
    obtain ⟨m, hm₀, rfl⟩ := j.mem_map.1 hm
    have h4 := j.mem_iff.2 (h3 m hm₀)
    have h5 : m ∈ succ l := by
      rcases mem_succ.1 hm₀ with hm | rfl
      · rcases mem_succ.1 hm with hm | rfl
        · exact mem_succ.2 (.inl ((isOrd_of_mem_omega hl).trans hm hn))
        · exact mem_succ.2 (.inl hn)
      · exact ((isOrd_of_mem_omega hnω).succ.mem_succ_iff (isOrd_of_mem_omega hl)).2 (succ_subset_of_mem hl hn)
    have h7 : j m ⊆ succ (j l) := by rw [← j.map_succ]; exact j.subset_iff.2 ((isOrd_of_mem_omega hl).succ.1 m h5)
    rwa [j.map_opair, j.map_app, j.map_rst, hsx, rst_rst h7] at h4
  have hf₁ := hν' _ (hsl' _ (by rw [← j.map_succ]; exact j.mem_iff.2 hj₁))
  have hf₂ := hν' _ (hsl' _ (by rw [← j.map_succ]; exact j.mem_iff.2 hj₂))
  obtain ⟨hF₁, Z₁, h4, h5, h6, h7⟩ := hΦ _ hf₁
  obtain ⟨hF₂, Z₂, h8, h9, h10, h11⟩ := hΦ _ hf₂
  rw [← j.map_app] at hf₁ hf₂ hF₁ hF₂ h5 h6 h7 h9 h10 h11
  obtain ⟨φ₁, hφ₁, h12⟩ := k.mem_map.1 hF₁
  obtain ⟨φ₂, hφ₂, h13⟩ := k.mem_map.1 hF₂
  obtain ⟨-, h14⟩ := h7 _ hnω' hs₂
  obtain ⟨h15, h16⟩ := h11 _ (succ_mem_omega hnω') hs'
  obtain ⟨U, hU, h17⟩ := k.mem_map.1 (hσ'.app_mem (hs'.app_mem (mem_succ.2 (.inr rfl))))
  rw [h17] at h15
  obtain ⟨Z, hZ, rfl⟩ := k.mem_map.1 h15
  rw [← k.map_omega] at hnω'
  obtain ⟨n₀, hn₀, h18⟩ := k.mem_map.1 hnω'
  rw [← j.mem_iff, hji, j.map_opair, j.map_opair, j.map_opair, hv _ hj₁, hv _ hj₂, j.map_app, j.map_app, j.map_succ, ← j.map_app, ← j.map_app, h12, h13, h17, h18, ← k.map_opair, ← k.map_opair,
    ← k.map_opair, k.mem_iff, mem_decR]
  refine ⟨⟨⟨hφ₁, hφ₂⟩, hn₀, hU⟩, (mem_cms.1 hU).up _ _ hZ (fun u hu => (mem_sep).2 ⟨k.subset_iff.1 h8 u hu, fun huf => ?_⟩) fun u hu => ((mem_sep).1 hu).1⟩
  have hu' := k.mem_iff.2 hu
  obtain ⟨h19, h20⟩ := h9 _ hu'
  have huY := k.subset_iff.1 h8 u hu
  have hrY : rst u n₀ ∈ Vs κ := isTrans_mem_Vs hκ rst_subset huY
  have huf' : IsFn (k u) (succ (j n)) := by rw [h18, ← k.map_succ]; exact k.isFn_iff.2 huf
  rw [← k.mem_iff, k.map_app, k.map_app, ← h12, ← h13]
  by_cases hr : k (rst u n₀) ∈ Z₁
  · rw [h20, (h5 _ hr).2]
    refine rk_mem ((hc _ (opair_mem_prod.2 ⟨hf₁, k.mem_iff.2 hrY⟩) _).2 ⟨_, opair_mem_prod.2 ⟨hf₂, k.mem_iff.2 huY⟩, ?_, rfl⟩)
    unfold StepR
    rw [pfst_opair, pfst_opair, psnd_opair, psnd_opair]
    have h21 : k (rst u n₀) = rst (k u) (j n) := by rw [k.map_rst, h18]
    exact ⟨j n, by rw [h18, ← k.map_omega]; exact k.mem_iff.2 hn₀, hs₂, hs', hs₁, hcomp, by rw [h21]; exact huf'.rst fun z hz => mem_succ.2 (.inl hz), huf', h21, h14 _ hr, h16 _ hu'⟩
  · rw [h6 _ (k.mem_iff.2 hrY) hr]; exact h19

/-- **Countable systems of measures define universally Baire sets.** -/
theorem isUB_of_measures [Countable V] {A : G.Ext} (hA : A ⊆ Rl G.Ext) (h : ∀ a : V, ∃ κ, IsLim κ ∧ omega ∈ κ ∧ a ∈ Vs κ ∧ ∃ σ E : G.Ext,
    IsFunc σ omega (G.chkEmb (cms κ (Vs κ))) ∧ E ⊆ prod omega (fins (prod omega omega)) ∧ ∀ x, IsFunc x omega omega → (x ∈ A ↔ ∃ e, IsFunc e omega omega ∧
      CC (lam omega fun n => app σ (app e n)) ∧ ∀ n, n ∈ (omega : G.Ext) → opair (app e n) (rst x n) ∈ E)) : IsUB A := by
  refine isUB_of_isCompl hA fun ℚ => ?_
  obtain ⟨ℙ', hℙ'⟩ := G.exists_iteration ℚ
  obtain ⟨κ, hκ, hω, ha, σ, E, hσ, hE, hσE⟩ := h (opair ℙ.P ℙ'.P)
  let i := G.chkEmb
  have hYt := isTrans_Vs hκ.1
  have hP : ℙ.P ∈ Vs κ := by
    have h1 : upair ℙ.P ℙ.P ∈ opair ℙ.P ℙ'.P := by unfold opair; exact mem_upair.2 (.inl rfl)
    exact hYt _ (hYt _ ha _ h1) _ (mem_upair.2 (.inl rfl))
  have hP' : ℙ'.P ∈ Vs κ := hYt.snd_mem ha
  obtain ⟨B, hB, hB'⟩ := G.exists_uniform hκ hω hP hσ
  -- a cardinal above the ranks
  obtain ⟨μ, hμc, hμm⟩ := exists_hartogs (Vs κ)
  have hμ : SmallCard μ := smallCard_hartogs (A := Vs κ) (leC_of_subset fun n hn => ord_mem_Vs hκ (hκ.1.trans hn hω)) (leC_of_subset fun z hz => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz; exact opair_mem_Vs hκ ha hb) hμc.1 hμm
  have hκμ : SizeLt (Vs κ) μ := by
    obtain ⟨β, hβ, h1, h2⟩ := exists_card (Vs κ)
    exact ⟨β, (hμm β).2 ⟨hβ.1, h2⟩, h1⟩
  -- the enumerations
  let S : G.Ext := prod (prod omega omega) (i (Vs κ)) ∪ i (funcs (Vs κ) (succ μ))
  obtain ⟨α, π, hα, hπ, hran, -⟩ := exists_ordinal_enum S
  obtain ⟨ρ, -, hρ⟩ := exists_fn (R := fun z ξ => ξ ∈ α ∧ app π ξ = z) S fun z hz => by
    obtain ⟨ξ, hξ⟩ := mem_ran.1 (hran ▸ hz)
    obtain ⟨ξ', hξ', h1⟩ := hπ.mem_iff.1 hξ
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    exact ⟨ξ, hξ', rfl⟩
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := G.Ext)
  have hs := hω₁.smallCard
  have hω' : SizeLt (omega : G.Ext) ω₁ := SmallCard.of_countable hs (.refl _)
  obtain ⟨ν, hν, hν1, hν2⟩ := exists_enum_omega ∅ (hω₁.sizeLt_iff.1 (fins_sizeLt hs (SmallCard.prod hs hω' hω')))
  have hνf : IsFunc ν omega (fins (prod omega omega)) := hν.isFunc fun n hn => (hν1 n hn).elim (fun h => h) fun h => by rw [h]; exact empty_mem_fins _
  let T₀ : G.Ext := iniTree α (Cond₁ π E B)
  let T₁ : G.Ext := iniTree α (Cond₂ π E ν (i (decR κ (funcs (Vs κ) (succ μ)))) σ)
  have hT₀ : IsTreeOn T₀ α := isTreeOn_iniTree (by prove_def)
  have hT₁ : IsTreeOn T₁ α := isTreeOn_iniTree (by prove_def)
  refine ⟨T₀, T₁, α, IsCompl.of_forall hA hα hT₀ hT₁ (fun x hx => (hσE x (mem_proj.1 hx).1).2 (exists_of_mem_proj₁ hE hB' hx)) (fun x hx hxA => ?_) fun H x hx => ?_⟩
  · obtain ⟨e, he, hcc, heE⟩ := (hσE x (mem_proj.1 hx).1).1 hxA
    refine i.not_cc_of_mem_proj₂ hν2 (fun a ha => ?_) hx he heE hcc
    obtain ⟨U, hU, h1⟩ := i.mem_map.1 (hσ.app_mem ha)
    exact ⟨i (Vs κ), by rw [h1]; exact i.mem_iff.2 ((mem_cms.1 hU).self_mem (ord_mem_Vs hκ (hκ.1.trans empty_mem_omega hω)))⟩
  obtain ⟨K, e', he'⟩ := hℙ' H
  let j : EndEmb G.Ext K.Ext := e'.comp H.chkEmb
  have hx' : IsFunc (e' x) omega omega := e'.isReal_iff.2 hx
  have h1 : ∀ T, IsTreeOn T α → (e' x ∈ proj (j T) (j α) ↔ x ∈ proj (H.chkEmb T) (H.chkEmb α)) := fun T hT => e'.mem_proj_iff (H.chkEmb.isTreeOn hT)
  by_cases h2 : ∃ e, IsFunc e omega omega ∧ (∀ n, n ∈ (omega : K.Ext) → opair (app e n) (rst (e' x) n) ∈ j E) ∧ CC (lam omega fun n => app (j σ) (app e n))
  · obtain ⟨e, he, heE, hcc⟩ := h2
    have h3 : ∀ n, n ∈ (omega : K.Ext) → app (j B) (rst e (succ n)) ∈ app (j σ) (app e n) ∧ app (j B) (rst e (succ n)) ⊆ j (i (Vs κ)) := fun n hn => by
      obtain ⟨n, hn', rfl⟩ := j.exists_omega hn
      have hn1 := succ_mem_omega hn'
      have hns : j n ∈ succ (j n) := mem_succ.2 (.inr rfl)
      obtain ⟨s, hs, h4⟩ := j.exists_fin_func hn1 (t := rst e (j (succ n))) (by rw [j.map_omega]; exact he.rst (mem_omega_subset (j.mem_omega_iff.2 hn1)))
      rw [j.map_succ] at h4
      have h5 : app e (j n) = j (app s n) := by rw [j.map_app, ← h4, he.app_rst (mem_omega_subset (succ_mem_omega hn)) hns]
      rw [h4, h5, ← j.map_app, ← j.map_app, j.mem_iff, j.subset_iff]
      have h6 := hB n s hn' hs
      refine ⟨h6, ?_⟩
      obtain ⟨U, hU, h7⟩ := i.mem_map.1 (hσ.app_mem (hs.app_mem (mem_succ.2 (.inr rfl) : n ∈ succ n)))
      rw [h7] at h6
      obtain ⟨Z, hZ, h8⟩ := i.mem_map.1 h6
      rw [h8]; exact i.subset_iff.2 ((mem_cms.1 hU).sub _ hZ)
    refine .inl ((h1 T₀ hT₀).1 (j.mem_proj₁ (i.isTrans_iff.2 hYt) (fun z hz => mem_union.2 (.inl hz)) hρ hx' he heE (fun n hn => (h3 n hn).2) (hcc _ fun n hn => ?_)))
    rw [app_lam hn, app_lam hn]; exact (h3 n hn).1
  · push Not at h2
    exact .inr ((h1 T₁ hT₁).1 (K.mem_proj₂ hκ hω hP' hμ hκμ (SmallCard.subset (hYt _ hP') hκμ) j he' hσ (fun z hz => mem_union.2 (.inr hz)) hρ hνf hx' h2))

end Generic

end SetModel
