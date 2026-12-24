module

public import UltimateL.Basic.Determinacy.BranchContradiction
public import UltimateL.Basic.Determinacy.SeedMeasures
public import UltimateL.Basic.Determinacy.Games

/-!
# The theorem of Martin and Steel on homogeneous trees

* `msT`: the tree of the pairs `(s, u)` such that `u_i(f) ∈ u_l(g)` for almost all `f`, where `g` is the projection of `f`.
* `MSys.exists_homSys`: this tree has a homogeneity system, and its projection is the set of the sequences `x` whose section has ranks.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Theorem 5.11 and Section 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

local macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.memApp ?_ ?_ ?_)

/-- The value of a record at the number `i`. -/
local notation:max st "⟪" i "⟫" => app st (num i)

section ZF

variable [IsZF V]

/-! ### The tree -/

/-- `u_i(f) ∈ u_l(g)` for almost all `f`, for the measure of `s ↾ i`, its predecessor `l`, and an element `g` that is related to `f`. -/
def StpT (Γ ν l s u i : V) : Prop := ∃ X, X ∈ app ν (rst s i) ∧ ∀ f, f ∈ X → ∃ g, opair (rst s i) (opair f g) ∈ Γ ∧ app (app u i) f ∈ app (app u (app l (rst s i))) g

@[defn] protected theorem DP.stpT {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => StpT (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.StpT; prove_def

/-- The tree of the pairs of sequences with `StpT` for all indices different from `0`. -/
noncomputable def msT (Γ ν l S Y : V) : V := sep (prod (FinSeq S) (FinSeq Y)) fun p => dom (pfst p) = dom (psnd p) ∧
  ∀ i, i ∈ dom (pfst p) → i ≠ ∅ → StpT Γ ν l (pfst p) (psnd p) i

theorem mem_msT {Γ ν l S Y s u : V} : opair s u ∈ msT Γ ν l S Y ↔ ∃ k, k ∈ (omega : V) ∧ IsFunc s k S ∧ IsFunc u k Y ∧ ∀ i, i ∈ k → i ≠ ∅ → StpT Γ ν l s u i := by
  rw [msT, mem_sep, pfst_opair, psnd_opair, opair_mem_prod]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨hk, hs⟩ := mem_FinSeq_dom h1
    exact ⟨_, hk, hs, h3 ▸ (mem_FinSeq_dom h2).2, h4⟩
  · rintro ⟨k, hk, h1, h2, h3⟩
    rw [h1.dom_eq, h2.dom_eq]
    exact ⟨⟨mem_FinSeq_of_isFunc hk h1, mem_FinSeq_of_isFunc hk h2⟩, rfl, h3⟩

theorem rst_of_dom_subset {f x Y a : V} (hf : IsFunc f x Y) (h : x ⊆ a) : rst f a = f := SetModel.ext fun p => by
  rw [mem_rst_iff]
  refine and_iff_left_of_imp fun hp => ?_
  obtain ⟨i, y, hi, -, rfl⟩ := mem_prod.1 (hf.1 p hp)
  exact ⟨i, h _ hi, y, rfl⟩

/-- Ranks for the section of `x`: functions `ρ_k` with values in `top` that decrease along the relation `Γ`. -/
def RkB (Γ Z l top x ρ : V) : Prop := (∀ k, k ∈ (omega : V) → ∀ f, f ∈ Z → app (app ρ k) f ∈ top) ∧ ∀ k, k ∈ (omega : V) → ∀ f g, opair (rst x (succ k)) (opair f g) ∈ Γ →
  app l (rst x (succ k)) ≠ ∅ → app (app ρ (succ k)) f ∈ app (app ρ (app l (rst x (succ k)))) g

@[defn] protected theorem DP.rkB {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => RkB (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.RkB; prove_def

variable {A B D Γ Z R c c' S ν l Y I q r top κ : V}

/-- The measures of the seeds of all nodes. -/
noncomputable def msM (r S Y : V) : V := lam (FinSeq S) fun s => sdm (Nodes.seed r s) (app r s)⟪1⟫ (FinSeq Y)

theorem app_msM {s : V} (hs : s ∈ FinSeq S) : app (msM r S Y) s = sdm (Nodes.seed r s) (app r s)⟪1⟫ (FinSeq Y) :=
  app_lam (F := fun s => sdm (Nodes.seed r s) (app r s)⟪1⟫ (FinSeq Y)) hs

namespace Nodes

/-- The sections of the tree have measure one. -/
theorem large (hr : Nodes A B D Γ Z c S Y ν l r) (h : MSys A B D Γ Z R c c' S ν l Y) (hA' : PowCl A) (hY' : FinSeq Y ∈ A) (hκ : IsOrd κ) (hω : omega ∈ κ) (hκB : Vs κ ⊆ B)
    {s : V} (hs : s ∈ FinSeq S) : sep (FinSeq Y) (fun u => opair s u ∈ msT Γ ν l S Y) ∈ sdm (seed r s) (app r s)⟪1⟫ (FinSeq Y) := by
  have hA := h.mc.mdl
  have hge := hr.ge s hs
  have hj := hge.emb
  have hBA := hA.trans _ h.B_mem_A
  have ht := hr.seed_mem h.Y_mem hY' hs
  have hcm := isCM_sdm hge hA hA' hY' ht hκ hκB hBA
  obtain ⟨hn, hsf⟩ := mem_FinSeq_dom hs
  have htf := hr.isFunc_seed hs
  have hnA := hj.dom.fin _ (omega_subset_Vs hn)
  have hnf := hj.fix_nat hn
  -- the sequences of the length of `s`
  let T₀ : V := sep (FinSeq Y) fun u => IsFunc u (dom s) Y
  have hT₀' : ∀ u, u ∈ T₀ ↔ u ∈ FinSeq Y ∧ IsFunc u (dom s) Y := fun u => (mem_sep)
  have hT₀ : T₀ ⊆ FinSeq Y := fun u hu => ((mem_sep).1 hu).1
  have h0 : T₀ ∈ sdm (seed r s) (app r s)⟪1⟫ (FinSeq Y) := by
    have h1 := (hj.d0 (p := fun _ c => ∀ u, u ∈ c 0 → IsFunc u (c 1) (c 2) → u ∈ c 3) (by prove_dl) (c := ![FinSeq Y, dom s, Y, T₀])
      (forall_vecCons hY' (forall_vecCons hnA (forall_vecCons h.Y_mem (forall_vecCons (hA' _ hY' _ hT₀) forall_vecEmpty))))).2 fun u hu hu' => (hT₀' u).2 ⟨hu, hu'⟩
    change ∀ u, u ∈ app (app r s)⟪1⟫ (FinSeq Y) → IsFunc u (app (app r s)⟪1⟫ (dom s)) (app (app r s)⟪1⟫ Y) → u ∈ app (app r s)⟪1⟫ T₀ at h1
    rw [hnf] at h1
    exact mem_sdm.2 ⟨hT₀, h1 _ ht htf⟩
  -- the condition at one index
  let T₁ : V → V := fun i => sep (FinSeq Y) fun u => IsFunc u (dom s) Y ∧ StpT Γ ν l s u i
  have hT₁' : ∀ i u, u ∈ T₁ i ↔ u ∈ FinSeq Y ∧ IsFunc u (dom s) Y ∧ StpT Γ ν l s u i := fun i u => (mem_sep)
  have hT₁ : ∀ i, T₁ i ⊆ FinSeq Y := fun i u hu => ((mem_sep).1 hu).1
  have h1 : ∀ i, i ∈ dom s → i ≠ ∅ → T₁ i ∈ sdm (seed r s) (app r s)⟪1⟫ (FinSeq Y) := fun i hi hi0 => by
    have hi' : i ∈ succ (dom s) := mem_succ.2 (.inl hi)
    obtain ⟨hsi, hdi⟩ := rst_mem_FinSeq hs hi'
    have hli : app l (rst s i) ∈ i := by have := h.l_mem _ hsi (by rwa [hdi]); rwa [hdi] at this
    have hin := (isOrd_of_mem_omega hn).1 _ hi
    have hiω := isOrd_omega.1 _ hn _ hi
    have hlω := isOrd_omega.1 _ hiω _ hli
    obtain ⟨Λ, hΛ, hYΛ, -⟩ := hA.exists_lvl ![] forall_vecEmpty Y h.Y_mem
    have h2 := (hj.d0 (p := fun _ c => ∀ u, u ∈ c 0 → IsFunc u (c 1) (c 2) → (∃ X, X ∈ c 3 ∧ ∀ f, f ∈ X → ∃ g, g ∈ c 4 ∧ GmW (c 5) (c 6) f g ∧ ∃ F, F ∈ c 7 ∧ F = app u (c 8) ∧
        ∃ F', F' ∈ c 7 ∧ F' = app u (c 9) ∧ ∃ w, w ∈ c 7 ∧ w = app F f ∧ w ∈ app F' g) → u ∈ c 10) (by prove_dl)
      (c := ![FinSeq Y, dom s, Y, app ν (rst s i), Z, Γ, rst s i, Λ, i, app l (rst s i), T₁ i])
      (forall_vecCons hY' (forall_vecCons hnA (forall_vecCons h.Y_mem (forall_vecCons (h.U_mem_A hsi) (forall_vecCons h.Z_mem_A (forall_vecCons h.Γ_mem_A (forall_vecCons (h.s_mem_A hsi)
        (forall_vecCons hΛ.mem (forall_vecCons (hj.dom.fin _ (omega_subset_Vs hiω)) (forall_vecCons (hj.dom.fin _ (omega_subset_Vs hlω))
          (forall_vecCons (hA' _ hY' _ (hT₁ i)) forall_vecEmpty)))))))))))).2 fun u hu hu' ⟨X, hX, h3⟩ => (hT₁' i u).2 ⟨hu, hu', X, hX, fun f hf => by
        obtain ⟨g, -, h4, F, -, rfl, F', -, rfl, w, -, rfl, h5⟩ := h3 f hf
        exact ⟨g, gmW_iff.1 h4, h5⟩⟩
    change ∀ u, u ∈ app (app r s)⟪1⟫ (FinSeq Y) → IsFunc u (app (app r s)⟪1⟫ (dom s)) (app (app r s)⟪1⟫ Y) → (∃ X, X ∈ app (app r s)⟪1⟫ (app ν (rst s i)) ∧ ∀ f, f ∈ X →
      ∃ g, g ∈ app (app r s)⟪1⟫ Z ∧ GmW (app (app r s)⟪1⟫ Γ) (app (app r s)⟪1⟫ (rst s i)) f g ∧ ∃ F, F ∈ app (app r s)⟪1⟫ Λ ∧ F = app u (app (app r s)⟪1⟫ i) ∧
        ∃ F', F' ∈ app (app r s)⟪1⟫ Λ ∧ F' = app u (app (app r s)⟪1⟫ (app l (rst s i))) ∧ ∃ w, w ∈ app (app r s)⟪1⟫ Λ ∧ w = app F f ∧ w ∈ app F' g) → u ∈ app (app r s)⟪1⟫ (T₁ i) at h2
    rw [hnf, hj.fix_nat hiω, hj.fix_nat hlω, hge.fix _ (h.seqs _ hsi)] at h2
    obtain ⟨X, hX, h3⟩ := hr.low s hs i hi' hi0
    have hΛ' := hj.lvl _ hΛ.mem hΛ
    have hYΛ' := hΛ'.trans _ ((hj.mem_iff h.Y_mem hΛ.mem).2 hYΛ)
    refine mem_sdm.2 ⟨hT₁ i, h2 _ ht htf ⟨X, hX, fun f hf => ?_⟩⟩
    obtain ⟨g, h4, h5⟩ := h3 f hf
    have e1 : app (seed r s) i = app (app r s)⟪2⟫ i := (hr.func s hs).app_rst (fun _ hz => mem_succ.2 (.inl hz)) hi
    have e2 : app (seed r s) (app l (rst s i)) = app (app r s)⟪2⟫ (app l (rst s i)) := (hr.func s hs).app_rst (fun _ hz => mem_succ.2 (.inl hz)) (hin _ hli)
    have h6 := hYΛ' _ (htf.app_mem hi)
    exact ⟨g, (h.rel_map hge h4).2, gmW_iff.2 h4, _, h6, rfl, _, hYΛ' _ (htf.app_mem (hin _ hli)), rfl, _, hΛ'.app_mem' h6 f, rfl, by rw [e1, e2]; exact h5⟩
  -- the intersection
  let F : V := lam (succ (dom s)) fun i => sep (FinSeq Y) fun u => IsFunc u (dom s) Y ∧ (i ∈ dom s → i ≠ ∅ → StpT Γ ν l s u i)
  have hF : ∀ {i}, i ∈ succ (dom s) → app F i = sep (FinSeq Y) fun u => IsFunc u (dom s) Y ∧ (i ∈ dom s → i ≠ ∅ → StpT Γ ν l s u i) := fun hi =>
    app_lam (F := fun i => sep (FinSeq Y) fun u => IsFunc u (dom s) Y ∧ (i ∈ dom s → i ≠ ∅ → StpT Γ ν l s u i)) hi
  have h2 := hcm.inter (succ (dom s)) F (Vs_mono isOrd_omega hκ (hκ.1 _ hω) _ (omega_subset_Vs (succ_mem_omega hn))) fun i hi => by
    rw [hF hi]
    by_cases h3 : i ∈ dom s ∧ i ≠ ∅
    · exact hcm.up _ _ (h1 i h3.1 h3.2) (fun u hu => by obtain ⟨h4, h5, h6⟩ := (hT₁' i u).1 hu; exact (mem_sep).2 ⟨h4, h5, fun _ _ => h6⟩)
        fun u hu => ((mem_sep).1 hu).1
    · exact hcm.up _ _ h0 (fun u hu => by obtain ⟨h4, h5⟩ := (hT₀' u).1 hu; exact (mem_sep).2 ⟨h4, h5, fun h6 h7 => (h3 ⟨h6, h7⟩).elim⟩)
        fun u hu => ((mem_sep).1 hu).1
  refine hcm.up _ _ h2 (fun u hu => ?_) fun u hu => ((mem_sep).1 hu).1
  obtain ⟨h3, h4⟩ := (mem_sep).1 hu
  have h5 : ∀ i, i ∈ succ (dom s) → IsFunc u (dom s) Y ∧ (i ∈ dom s → i ≠ ∅ → StpT Γ ν l s u i) := fun i hi => by
    have := h4 i hi; rw [hF hi] at this; exact ((mem_sep).1 this).2
  exact (mem_sep).2 ⟨h3, mem_msT.2 ⟨_, hn, hsf, (h5 _ (mem_succ.2 (.inr rfl))).1, fun i hi hi0 => (h5 i (mem_succ.2 (.inl hi))).2 hi hi0⟩⟩

/-- A function on an element of `A` with values in an element of `A` belongs to `A`. -/
theorem _root_.SetModel.PowCl.fun_mem {A f a b : V} (hA' : PowCl A) (hA : IsMdl A) (ha : a ∈ A) (hb : b ∈ A) (hf : IsFunc f a b) : f ∈ A := by
  obtain ⟨Λ, hΛ, h1, h2⟩ := hA.exists_lvl ![a] (forall_vecCons ha forall_vecEmpty) b hb
  exact hA' _ (hA.trans _ hΛ.mem _ (hΛ.prod_mem (h2 0) h1)) _ fun p hp => hf.1 p hp

end Nodes

end ZF

section ZFC

variable [IsZFC V]

section

local macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.memApp ?_ ?_ ?_)

variable {A B D Γ Z R c c' S ν l Y I q r top κ : V}

namespace Nodes

/-- The map of the last ultrapower restricts the functions of the seed. -/
theorem seed_succ (hr : Nodes A B D Γ Z c S Y ν l r) (hY : Y ∈ A) {s m : V} (hs : s ∈ FinSeq S) (hm : dom s = succ m) :
    app (ultEmb (app r (rst s m))⟪0⟫ (app r s)⟪15⟫ (app r s)⟪19⟫) (seed r (rst s m)) = rst (seed r s) m ∧ rst (seed r s) m = rst (app r s)⟪2⟫ m ∧
      seed r (rst s m) ∈ (app r (rst s m))⟪0⟫ := by
  have hmω : succ m ∈ (omega : V) := hm ▸ (mem_FinSeq_dom hs).1
  have hms : m ⊆ succ m := fun z hz => mem_succ.2 (.inl hz)
  have hm' : m ∈ (omega : V) := isOrd_omega.1 _ hmω _ (mem_succ.2 (.inr rfl))
  obtain ⟨hsm, hd⟩ := rst_mem_FinSeq hs (i := m) (hm.symm ▸ mem_succ.2 (.inl (mem_succ.2 (.inr rfl))))
  obtain ⟨-, h1, h2, h3, h4, -⟩ := hr.stp s hs m hm
  have hge := hr.ge _ hsm
  have hi := h1.pEmb h2
  have hu := hr.func _ hsm
  rw [hd] at hu
  have hYM := hge.emb.mem hY
  have hfin : ∀ {f k}, k ∈ (omega : V) → IsFunc f k (app (app r (rst s m))⟪1⟫ Y) → f ∈ (app r (rst s m))⟪0⟫ := fun hk hf =>
    hi.dom.seq _ (mem_FinSeq_of_isFunc hk (hf.isFn.isFunc fun i hi => hge.mdl.trans _ hYM _ (hf.app_mem hi)))
  have h5 := hi.map_rst hYM (hfin hmω hu) (hi.dom.fin _ (omega_subset_Vs hmω)) (hi.dom.fin _ (omega_subset_Vs hm')) (hfin hm' (hu.rst hms)) hu hms
  rw [hi.fix_nat hm', ← h4, rst_rst hms] at h5
  have h6 : rst (seed r s) m = rst (app r s)⟪2⟫ m := by rw [seed, hm, rst_rst hms]
  refine ⟨?_, h6, ?_⟩
  · rw [h6, seed, hd]; exact h5
  · rw [seed, hd]; exact hfin hm' (hu.rst hms)

/-- **The measures along a sequence with ranks are countably complete.** -/
theorem cc_of_ranks (hr : Nodes A B D Γ Z c S Y ν l r) (h : MSys A B D Γ Z R c c' S ν l Y) (hA' : PowCl A) (hY' : FinSeq Y ∈ A) (hq : Lad A D I q) (htop : top ∈ I)
    (hsm : SmallCard top) (hYt : FinSeq Y ∈ Vs top) (hYc : SizeLt (FinSeq Y) top) {x ρ : V} (hx : IsFunc x omega S) (hρ : RkB Γ Z l top x ρ) :
    CC (lam omega fun k => app (msM r S Y) (rst x k)) := fun Bs hBs => by
  by_contra hThr
  have hA := h.mc.mdl
  have hω0 := empty_mem_omega (V := V)
  have hsω : ∀ {k}, k ∈ (omega : V) → succ k ∈ (omega : V) := fun hk => succ_mem_omega hk
  have hBs' : ∀ {k}, k ∈ (omega : V) → app Bs k ⊆ FinSeq Y ∧ seed r (rst x k) ∈ app (app r (rst x k))⟪1⟫ (app Bs k) := fun {k} hk => by
    have h1 := hBs k hk
    rw [app_lam hk, app_msM (mem_seq hx hk).1] at h1
    exact mem_sdm.1 h1
  obtain ⟨ϱ, hϱ, hϱ', hϱd⟩ := exists_ranks (Y := FinSeq Y) hThr
  have hI := hq.mem.1
  have htopA := hA.trans _ hI _ htop
  have hZ := h.Z_mem_A
  have hval : ∀ {k t}, k ∈ (omega : V) → t ∈ FinSeq Y → rk (app (app ϱ k) t) ∈ top := fun {k t} hk ht => by
    have h1 := hϱ' top hsm hYt hYc k hk
    have h2 := ((hϱ k hk).exists_isFunc ∅)
    obtain ⟨X, -, h3⟩ := h2
    have hT := isTrans_Vs hsm.1.1.1
    have h4 : app (app ϱ k) t ∈ Vs top := hT _ (hT _ (hT _ h1 _ (h3.opair_app_mem ht)) (upair t (app (app ϱ k) t)) (by simp [opair])) _ (by simp)
    exact (SetModel.mem_Vs hsm.1.1.1).1 h4
  -- the ordinals of the even row
  obtain ⟨φ, -, hφ⟩ := exists_fn (R := fun k F => F ∈ A ∧ IsFunc F (FinSeq Y) I ∧ (k = ∅ → ∀ t, t ∈ FinSeq Y → app F t = top) ∧
      (k ≠ ∅ → ∀ t, t ∈ FinSeq Y → app F t = rk (app (app ϱ k) t))) (omega : V) (fun k hk => by
    by_cases hk0 : k = ∅
    · have h1 : IsFunc (lam (FinSeq Y) fun _ => top) (FinSeq Y) I := (isFn_lam _).isFunc fun t ht => by rw [app_lam ht]; exact htop
      exact ⟨_, hA'.fun_mem hA hY' hI h1, h1, fun _ t ht => app_lam ht, fun h2 => (h2 hk0).elim⟩
    · have h1 : IsFunc (lam (FinSeq Y) fun t => rk (app (app ϱ k) t)) (FinSeq Y) I := (isFn_lam _).isFunc fun t ht => by
        rw [app_lam ht]; exact hq.trans _ htop _ (hval hk ht)
      exact ⟨_, hA'.fun_mem hA hY' hI h1, h1, fun h2 => (hk0 h2).elim, fun _ t ht => app_lam (F := fun t => rk (app (app ϱ k) t)) ht⟩) (by prove_def)
  -- the ordinals of the odd row
  obtain ⟨ψ, -, hψ⟩ := exists_fn (R := fun k F => F ∈ A ∧ IsFunc F Z I ∧ (k = ∅ → ∀ t, t ∈ Z → app F t = top) ∧
      (k ≠ ∅ → ∀ t, t ∈ Z → app F t = app (app ρ k) t)) (omega : V) (fun k hk => by
    by_cases hk0 : k = ∅
    · have h1 : IsFunc (lam Z fun _ => top) Z I := (isFn_lam _).isFunc fun t ht => by rw [app_lam ht]; exact htop
      exact ⟨_, hA'.fun_mem hA hZ hI h1, h1, fun _ t ht => app_lam ht, fun h2 => (h2 hk0).elim⟩
    · have h1 : IsFunc (lam Z fun t => app (app ρ k) t) Z I := (isFn_lam _).isFunc fun t ht => by
        rw [app_lam ht]; exact hq.trans _ htop _ (hρ.1 k hk t ht)
      exact ⟨_, hA'.fun_mem hA hZ hI h1, h1, fun h2 => (hk0 h2).elim, fun _ t ht => app_lam (F := fun t => app (app ρ k) t) ht⟩) (by prove_def)
  let a : V := lam omega fun k => app (app (app r (rst x k))⟪1⟫ (app φ k)) (seed r (rst x k))
  let b : V := lam omega fun k => app (app (app r (rst x k))⟪4⟫ (app ψ k)) (app r (rst x k))⟪5⟫
  have ha : ∀ {k}, k ∈ (omega : V) → app a k = app (app (app r (rst x k))⟪1⟫ (app φ k)) (seed r (rst x k)) := fun hk =>
    app_lam (F := fun k => app (app (app r (rst x k))⟪1⟫ (app φ k)) (seed r (rst x k))) hk
  have hb : ∀ {k}, k ∈ (omega : V) → app b k = app (app (app r (rst x k))⟪4⟫ (app ψ k)) (app r (rst x k))⟪5⟫ := fun hk =>
    app_lam (F := fun k => app (app (app r (rst x k))⟪4⟫ (app ψ k)) (app r (rst x k))⟪5⟫) hk
  have hconst : ∀ {j M F X t : V}, PEmb j A A M → F ∈ A → X ∈ A → (∀ t, t ∈ X → app F t = top) → t ∈ app j X → app (app j F) t = app j top := fun {j M F X t} hj hF hX h1 ht => by
    have h2 := (hj.d0 (p := fun _ c => ∀ t, t ∈ c 0 → c 1 = app (c 2) t) (by prove_dl) (c := ![X, top, F])
      (forall_vecCons hX (forall_vecCons htopA (forall_vecCons hF forall_vecEmpty)))).2 fun t ht => (h1 t ht).symm
    exact (h2 t ht).symm
  have hs0 := (mem_seq hx hω0).1
  have hroot := hr.root
  rw [show (∅ : V) = rst x ∅ from (rst_empty x).symm] at hroot
  have hge : ∀ {k}, k ∈ (omega : V) → GE A B (app r (rst x k))⟪1⟫ (app r (rst x k))⟪0⟫ := fun hk => hr.ge _ (mem_seq hx hk).1
  have hrec : ∀ {k}, k ∈ (omega : V) → Rec A B D Γ Z c (app r (rst x k))⟪3⟫ (app r (rst x k))⟪4⟫ (app r (rst x k))⟪5⟫ (app r (rst x k))⟪6⟫ (app r (rst x k))⟪7⟫ (app r (rst x k))⟪8⟫
    (app r (rst x k))⟪9⟫ := fun hk => hr.recs _ (mem_seq hx hk).1
  have ha0 : app a ∅ = app (app r (rst x ∅))⟪1⟫ top := by
    rw [ha hω0]
    exact hconst (hge hω0).emb (hφ _ hω0).1 hY' ((hφ _ hω0).2.2.1 rfl) (hr.seed_mem h.Y_mem hY' hs0)
  have hb0 : app b ∅ = app (app r (rst x ∅))⟪4⟫ top := by
    rw [hb hω0]
    exact hconst (hrec hω0).1.emb (hψ _ hω0).1 hZ ((hψ _ hω0).2.2.1 rfl) (hrec hω0).2.1
  refine hr.false_of_descending h hq hx (a := a) (b := b) ?_ ?_ (fun k hk => ?_) fun k hk => ?_
  · rw [ha0, hb0, hroot.2]
  · rw [ha0]; exact ((hge hω0).emb.mem_iff htopA hI).2 htop
  · -- the even row
    obtain ⟨hsS, hd⟩ := mem_seq hx (hsω hk)
    have hks : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
    obtain ⟨e1, e2, e3⟩ := hr.seed_succ h.Y_mem hsS hd
    rw [rst_rst hks] at e1 e3
    obtain ⟨-, -, h1, h2, h3, -⟩ := hr.link h hx hk
    have hi := h1.pEmb h2
    have hj := hge hk
    have hj' := hge (hsω hk)
    have hφA := (hφ k hk).1
    rw [ha hk, ha (hsω hk), hi.map_app' hj.mdl (hj.emb.mem hφA) e3, e1, ← app_cmp_of_isFunc hj.emb.func hφA, ← h3]
    have hkA := hj'.emb.dom.fin _ (omega_subset_Vs hk)
    have hkA' := hj'.emb.dom.fin _ (omega_subset_Vs (hsω hk))
    have h4 : ∀ t', t' ∈ app Bs (succ k) → ∀ t, t ∈ app Bs k → IsFunc t' (succ k) Y → IsFunc t k Y → (∀ p, p ∈ t → p ∈ t') → ∃ w, w ∈ I ∧ w = app (app φ k) t ∧
        ∃ w', w' ∈ I ∧ w' = app (app φ (succ k)) t' ∧ w' ∈ w := fun t' ht' t ht h4 h5 h6 => by
      have h7 := (hBs' hk).1 _ ht
      have h8 := (hBs' (hsω hk)).1 _ ht'
      refine ⟨_, (hφ k hk).2.1.app_mem h7, rfl, _, (hφ _ (hsω hk)).2.1.app_mem h8, rfl, ?_⟩
      rw [(hφ _ (hsω hk)).2.2.2 (succ_ne_empty k) t' h8]
      by_cases hk0 : k = ∅
      · rw [(hφ k hk).2.2.1 hk0 t h7]; exact hval (hsω hk) h8
      · rw [(hφ k hk).2.2.2 hk0 t h7]; exact rk_mem (hϱd k hk t t' ht ht' h7 h8 h5.isFn h4.isFn h6)
    have h5 := (hj'.emb.d0 (p := fun _ c => ∀ t', t' ∈ c 0 → ∀ t, t ∈ c 1 → IsFunc t' (c 2) (c 3) → IsFunc t (c 4) (c 3) → (∀ p, p ∈ t → p ∈ t') →
        ∃ w, w ∈ c 5 ∧ w = app (c 6) t ∧ ∃ w', w' ∈ c 5 ∧ w' = app (c 7) t' ∧ w' ∈ w) (by prove_dl) (c := ![app Bs (succ k), app Bs k, succ k, Y, k, I, app φ k, app φ (succ k)])
      (forall_vecCons (hA' _ hY' _ (hBs' (hsω hk)).1) (forall_vecCons (hA' _ hY' _ (hBs' hk).1) (forall_vecCons hkA' (forall_vecCons h.Y_mem (forall_vecCons hkA (forall_vecCons hI
        (forall_vecCons hφA (forall_vecCons (hφ _ (hsω hk)).1 forall_vecEmpty))))))))).2 h4
    have hf := hr.isFunc_seed hsS
    rw [hd] at hf
    have h6 := h5 (seed r (rst x (succ k))) (hBs' (hsω hk)).2 (rst (seed r (rst x (succ k))) k)
    change _ ∈ app (app r (rst x (succ k)))⟪1⟫ (app Bs k) → IsFunc _ (app (app r (rst x (succ k)))⟪1⟫ (succ k)) (app (app r (rst x (succ k)))⟪1⟫ Y) →
      IsFunc _ (app (app r (rst x (succ k)))⟪1⟫ k) (app (app r (rst x (succ k)))⟪1⟫ Y) → _ at h6
    rw [hj'.emb.fix_nat hk, hj'.emb.fix_nat (hsω hk)] at h6
    have h7 : rst (seed r (rst x (succ k))) k ∈ app (app r (rst x (succ k)))⟪1⟫ (app Bs k) := by
      have h8 := (hr.seed_restr h.Y_mem (hA' _ hY' _ (hBs' hk).1) hsS (k := k) (by rw [hd]; exact mem_succ.2 (.inl (mem_succ.2 (.inr rfl))))).2
      rw [rst_rst hks] at h8
      rw [e2]; exact h8 (hBs' hk).2
    obtain ⟨w, -, rfl, w', -, rfl, h8⟩ := h6 h7 hf (hf.rst hks) rst_subset
    exact h8
  · -- the odd row
    obtain ⟨hsS, hd⟩ := mem_seq hx (hsω hk)
    obtain ⟨hl, ⟨h1, h2, h3, h4, -⟩, -⟩ := hr.link h hx hk
    have hlω := isOrd_omega.1 _ (hsω hk) _ hl
    have hi := h1.pEmb h2
    have hj := (hrec hlω).1
    have hj' := (hrec (hsω hk)).1
    have hψA := (hψ _ hlω).1
    have hgZ := (hrec hlω).2.1
    rw [hb hlω, hb (hsω hk), hi.map_app' hj.mdl (hj.emb.mem hψA) (hj.mdl.trans _ (hj.emb.mem hZ) _ hgZ), ← app_cmp_of_isFunc hj.emb.func hψA, ← h3]
    have h5 : ∀ f, f ∈ Z → ∀ g, g ∈ Z → GmW Γ (rst x (succ k)) f g → ∃ w, w ∈ I ∧ w = app (app ψ (app l (rst x (succ k)))) g ∧ ∃ w', w' ∈ I ∧ w' = app (app ψ (succ k)) f ∧ w' ∈ w :=
      fun f hf g hg h5 => by
        refine ⟨_, (hψ _ hlω).2.1.app_mem hg, rfl, _, (hψ _ (hsω hk)).2.1.app_mem hf, rfl, ?_⟩
        rw [(hψ _ (hsω hk)).2.2.2 (succ_ne_empty k) f hf]
        by_cases hk0 : app l (rst x (succ k)) = ∅
        · rw [(hψ _ hlω).2.2.1 hk0 g hg]; exact hρ.1 _ (hsω hk) f hf
        · rw [(hψ _ hlω).2.2.2 hk0 g hg]; exact hρ.2 k hk f g (gmW_iff.1 h5) hk0
    have h6 := (hj'.emb.d0 (p := fun _ c => ∀ f, f ∈ c 0 → ∀ g, g ∈ c 0 → GmW (c 1) (c 2) f g → ∃ w, w ∈ c 3 ∧ w = app (c 4) g ∧ ∃ w', w' ∈ c 3 ∧ w' = app (c 5) f ∧ w' ∈ w)
      (by prove_dl) (c := ![Z, Γ, rst x (succ k), I, app ψ (app l (rst x (succ k))), app ψ (succ k)]) (forall_vecCons hZ (forall_vecCons h.Γ_mem_A (forall_vecCons (h.s_mem_A hsS)
        (forall_vecCons hI (forall_vecCons hψA (forall_vecCons (hψ _ (hsω hk)).1 forall_vecEmpty))))))).2 h5
    have h7 := h6 (app r (rst x (succ k)))⟪5⟫ (hrec (hsω hk)).2.1 _ (h.rel_map hj' h4).2
    change GmW (app (app r (rst x (succ k)))⟪4⟫ Γ) (app (app r (rst x (succ k)))⟪4⟫ (rst x (succ k))) _ _ → _ at h7
    rw [hj'.fix _ (h.seqs _ hsS)] at h7
    obtain ⟨w, -, rfl, w', -, rfl, h8⟩ := h7 (gmW_iff.2 h4)
    exact h8

end Nodes

end

section

local macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.memApp ?_ ?_ ?_)

variable {A B D Γ Z R c c' S ν l Y I q r top κ : V}

/-- **The theorem of Martin and Steel**: the sequences whose section has ranks are the projection of a homogeneous tree. The hypothesis `hrk` says that a sequence of functions that
decrease almost everywhere gives ranks. -/
theorem MSys.exists_homSys (h : MSys A B D Γ Z R c c' S ν l Y) (hA' : PowCl A) (hY' : FinSeq Y ∈ A) (hκ : IsOrd κ) (hω : omega ∈ κ) (hκB : Vs κ ⊆ B) (hq : Lad A D I q)
    (htop : top ∈ I) (hsm : SmallCard top) (hYt : FinSeq Y ∈ Vs top) (hYc : SizeLt (FinSeq Y) top)
    (hrk : ∀ x, IsFunc x omega S → (∃ y, IsFunc y omega Y ∧ ∀ i, i ∈ (omega : V) → i ≠ ∅ → StpT Γ ν l x y i) → ∃ ρ, RkB Γ Z l top x ρ) :
    ∃ T μ, IsHomSys κ (FinSeq Y) S Y T μ ∧ ∀ x, x ∈ projM T S Y ↔ IsFunc x omega S ∧ ∃ ρ, RkB Γ Z l top x ρ := by
  obtain ⟨r, hr⟩ := h.exists_nodes
  have hA := h.mc.mdl
  have hBA := hA.trans _ h.B_mem_A
  -- the condition of the tree for restrictions of two sequences
  have hstp : ∀ {s u i k : V}, i ≠ ∅ → i ∈ k → k ∈ (omega : V) → ∀ {s' u' a : V}, k ⊆ a → IsFunc u' a Y → s = rst s' k → u = rst u' k → IsFunc (rst s' i) i S →
      (StpT Γ ν l s u i ↔ StpT Γ ν l s' u' i) := fun {s u i k} hi0 hi hk {s' u' a} hka hu' hs hu hsi => by
    have hik := (isOrd_of_mem_omega hk).1 _ hi
    have hiω := isOrd_omega.1 _ hk _ hi
    subst hs; subst hu
    have hli : app l (rst s' i) ∈ i := by
      have := h.l_mem _ (mem_FinSeq_of_isFunc hiω hsi) (by rwa [hsi.dom_eq]); rwa [hsi.dom_eq] at this
    unfold StpT
    rw [rst_rst hik, hu'.app_rst hka hi, hu'.app_rst hka (hik _ hli)]
  have hproj : ∀ {x y : V}, IsFunc x omega S → IsFunc y omega Y → ((∀ k, k ∈ (omega : V) → opair (rst x k) (rst y k) ∈ msT Γ ν l S Y) ↔
      ∀ i, i ∈ (omega : V) → i ≠ ∅ → StpT Γ ν l x y i) := fun {x y} hx hy => by
    constructor
    · intro h1 i hi hi0
      have h2 := succ_mem_omega hi
      obtain ⟨k, hk, h3, -, h4⟩ := mem_msT.1 (h1 _ h2)
      obtain rfl : succ i = k := (hx.rst (mem_omega_subset h2)).dom_eq.symm.trans h3.dom_eq
      exact (hstp hi0 (mem_succ.2 (.inr rfl)) h2 (mem_omega_subset h2) hy rfl rfl (hx.rst (mem_omega_subset hi))).1 (h4 i (mem_succ.2 (.inr rfl)) hi0)
    · intro h1 k hk
      refine mem_msT.2 ⟨k, hk, hx.rst (mem_omega_subset hk), hy.rst (mem_omega_subset hk), fun i hi hi0 => ?_⟩
      have hiω := isOrd_omega.1 _ hk _ hi
      exact (hstp hi0 hi hk (mem_omega_subset hk) hy rfl rfl (hx.rst (mem_omega_subset hiω))).2 (h1 i hiω hi0)
  have hrestr : ∀ s u k, opair s u ∈ msT Γ ν l S Y → k ∈ (omega : V) → opair (rst s k) (rst u k) ∈ msT Γ ν l S Y := fun s u k h1 hk => by
    obtain ⟨m, hm, hs, hu, h2⟩ := mem_msT.1 h1
    by_cases h3 : k ∈ m
    · have hkm := (isOrd_of_mem_omega hm).1 _ h3
      refine mem_msT.2 ⟨k, hk, hs.rst hkm, hu.rst hkm, fun i hi hi0 => ?_⟩
      exact (hstp hi0 hi hk hkm hu rfl rfl (hs.rst fun z hz => hkm _ ((isOrd_of_mem_omega hk).1 _ hi _ hz))).2 (h2 i (hkm _ hi) hi0)
    · have hmk : m ⊆ k := by
        rcases (isOrd_of_mem_omega hk).trichotomy (isOrd_of_mem_omega hm) with h4 | rfl | h4
        exacts [(h3 h4).elim, fun _ hz => hz, (isOrd_of_mem_omega hk).1 _ h4]
      rwa [rst_of_dom_subset hs hmk, rst_of_dom_subset hu hmk]
  have hcc : ∀ x, IsFunc x omega S → (∃ ρ, RkB Γ Z l top x ρ) → CC (lam omega fun k => app (msM r S Y) (rst x k)) := fun x hx ⟨ρ, hρ⟩ =>
    hr.cc_of_ranks h hA' hY' hq htop hsm hYt hYc hx hρ
  have hlarge : ∀ s, s ∈ FinSeq S → sep (FinSeq Y) (fun u => opair s u ∈ msT Γ ν l S Y) ∈ app (msM r S Y) s := fun s hs => by
    rw [app_msM hs]; exact hr.large h hA' hY' hκ hω hκB hs
  refine ⟨msT Γ ν l S Y, msM r S Y, ⟨fun s u h1 => ?_, hrestr, fun s hs => ?_, hlarge, fun s hs k hk X hX => ?_, fun x hx ⟨y, hy, h1⟩ => ?_⟩, fun x => ?_⟩
  · obtain ⟨k, hk, h2, h3, -⟩ := mem_msT.1 h1
    exact ⟨k, hk, h2, h3⟩
  · rw [app_msM hs]; exact isCM_sdm (hr.ge s hs) hA hA' hY' (hr.seed_mem h.Y_mem hY' hs) hκ hκB hBA
  · -- coherence
    have hk' : k ∈ succ (dom s) := mem_succ.2 (.inl hk)
    obtain ⟨hsk, hdk⟩ := rst_mem_FinSeq hs hk'
    rw [app_msM hsk] at hX
    obtain ⟨hXY, hX'⟩ := mem_sdm.1 hX
    have hXA := hA' _ hY' _ hXY
    obtain ⟨hn, hsf⟩ := mem_FinSeq_dom hs
    have hkω := isOrd_omega.1 _ hn _ hk
    have hkn := (isOrd_of_mem_omega hn).1 _ hk
    have hj := (hr.ge s hs).emb
    let X' : V := sep (FinSeq Y) fun u => rst u k ∈ X
    have hX'' : ∀ u, u ∈ X' ↔ u ∈ FinSeq Y ∧ rst u k ∈ X := fun u => (mem_sep)
    have hsub : X' ⊆ FinSeq Y := fun u hu => ((hX'' u).1 hu).1
    have h1 := (hj.d0 (p := fun _ c => ∀ u, u ∈ c 0 → ∀ w, w ∈ c 1 → IsFunc w (c 2) (c 3) → (∀ p, p ∈ w → p ∈ u) → u ∈ c 4) (by prove_dl) (c := ![FinSeq Y, X, k, Y, X'])
      (forall_vecCons hY' (forall_vecCons hXA (forall_vecCons (hj.dom.fin _ (omega_subset_Vs hkω)) (forall_vecCons h.Y_mem (forall_vecCons (hA' _ hY' _ hsub) forall_vecEmpty)))))).2
      fun u hu w hw hw' hwu => (hX'' u).2 ⟨hu, (eq_rst_of_subset (mem_FinSeq_dom hu).2 hw' hwu).2 ▸ hw⟩
    have h2 := h1 _ (hr.seed_mem h.Y_mem hY' hs) (rst (Nodes.seed r s) k)
    change _ ∈ app (app r s)⟪1⟫ X → IsFunc _ (app (app r s)⟪1⟫ k) (app (app r s)⟪1⟫ Y) → _ at h2
    rw [hj.fix_nat hkω] at h2
    rw [app_msM hs]
    refine mem_sdm.2 ⟨hsub, h2 ?_ ((hr.isFunc_seed hs).rst hkn) rst_subset⟩
    rw [Nodes.seed, rst_rst hkn]
    exact (hr.seed_restr h.Y_mem hXA hs hk').2 hX'
  · exact hcc x hx (hrk x hx ⟨y, hy, (hproj hx hy).1 h1⟩)
  · rw [mem_projM]
    refine and_congr_right fun hx => ⟨fun ⟨y, hy, h1⟩ => hrk x hx ⟨y, hy, (hproj hx hy).1 h1⟩, fun hρ => ?_⟩
    obtain ⟨t, ht, m, hm, h1⟩ := hcc x hx hρ (lam omega fun k => sep (FinSeq Y) fun u => opair (rst x k) u ∈ msT Γ ν l S Y) fun k hk => by
      rw [app_lam (F := fun k => sep (FinSeq Y) fun u => opair (rst x k) u ∈ msT Γ ν l S Y) hk, app_lam (F := fun k => app (msM r S Y) (rst x k)) hk]
      exact hlarge _ (Nodes.mem_seq hx hk).1
    have h2 : ∀ k, k ∈ (omega : V) → m ⊆ k → opair (rst x k) (rst t k) ∈ msT Γ ν l S Y := fun k hk hmk => by
      have h3 := h1 k hk hmk
      rw [app_lam (F := fun k => sep (FinSeq Y) fun u => opair (rst x k) u ∈ msT Γ ν l S Y) hk] at h3
      exact ((mem_sep).1 h3).2
    have h3 : ∀ k, k ∈ (omega : V) → opair (rst x k) (rst t k) ∈ msT Γ ν l S Y := fun k hk => by
      by_cases h4 : m ⊆ k
      · exact h2 k hk h4
      · have hkm : k ⊆ m := by
          rcases (isOrd_of_mem_omega hk).trichotomy (isOrd_of_mem_omega hm) with h5 | rfl | h5
          exacts [(isOrd_of_mem_omega hm).1 _ h5, fun _ hz => hz, (h4 ((isOrd_of_mem_omega hk).1 _ h5)).elim]
        have h5 := hrestr _ _ k (h2 m hm fun _ hz => hz) hk
        rwa [rst_rst hkm, rst_rst hkm] at h5
    refine ⟨t, ht.isFunc fun i hi => ?_, h3⟩
    obtain ⟨k, hk, h4, h5, -⟩ := mem_msT.1 (h3 _ (succ_mem_omega hi))
    obtain rfl : succ i = k := (hx.rst (mem_omega_subset (succ_mem_omega hi))).dom_eq.symm.trans h4.dom_eq
    have h6 := h5.app_mem (mem_succ.2 (.inr rfl))
    obtain ⟨X, -, h7⟩ := ht.exists_isFunc ∅
    rwa [h7.app_rst (mem_omega_subset hk) (mem_succ.2 (.inr rfl))] at h6

end

end ZFC

end SetModel
