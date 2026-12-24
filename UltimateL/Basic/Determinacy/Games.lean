module

public import UltimateL.Basic.Determinacy.InductiveSets
public import UltimateL.Basic.UniversallyBaire.SmallExtensionMeasures

/-!
# Infinite games, and the determinacy of homogeneous sets

Two players build a sequence `x : ω → M`. For a set `E`, one of them chooses `x n` for `n ∈ E`, and the other one for `n ∉ E`. A strategy is a function from the
finite sequences of elements of `M` to `M`, and `x` follows it on `E` when `x n = σ (x ↾ n)` for `n ∈ E`.

* `Wins M σ E A`: every `x` that follows `σ` on `E` belongs to `A`.
* `IsDet M E A`: one of the two players has a winning strategy in the game with the payoff set `A` for the player on `E`.
* `IsHomSys κ Z M Y T μ`: the measures `μ_s` are a homogeneity system for the tree `T` on `M × Y`.
* `IsHomSys.isDet`: **the games on homogeneous sets are determined** (Martin), when `M ∈ V_κ` for the completeness `κ` of the measures.

## References

* D. A. Martin, *Measurable cardinals and analytic games*, Fund. Math. 66 (1970).
* J. R. Steel, *The derived model theorem*, Theorem 1.7.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### Games -/

/-- The sequence `x` follows `σ` at the moves of `E`. -/
def Follows (σ E x : V) : Prop := ∀ n, n ∈ (omega : V) → n ∈ E → app x n = app σ (rst x n)

@[defn] protected theorem DP.follows {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => Follows (f c) (g c) (h c) := by
  unfold SetModel.Follows; prove_def

/-- `σ` is a winning strategy for the player who moves at the elements of `E`, in the game on `M` with the payoff set `A` for this player. -/
def Wins (M σ E A : V) : Prop := IsFunc σ (FinSeq M) M ∧ ∀ x, IsFunc x omega M → Follows σ E x → x ∈ A

@[defn] protected theorem DP.wins {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => Wins (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.Wins; prove_def

/-- The game on `M` with the payoff set `A` for the player who moves at the elements of `E` is determined. -/
def IsDet (M E A : V) : Prop := (∃ σ, Wins M σ E A) ∨ ∃ σ, Wins M σ (omega \ E) (funcs omega M \ A)

@[defn] protected theorem DP.isDet {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => IsDet (f c) (g c) (h c) := by
  unfold SetModel.IsDet; prove_def

/-! ### Finite sequences -/

theorem IsFunc.snoc_rst {x M k : V} (hx : IsFunc x omega M) (hk : k ∈ (omega : V)) : snoc (SetModel.rst x k) (app x k) = SetModel.rst x (succ k) := by
  rw [snoc, (hx.rst (mem_omega_subset hk)).dom_eq, rst_succ hx hk]

theorem IsFunc.rst_snoc {s k M a : V} (hs : IsFunc s k M) (ha : a ∈ M) : SetModel.rst (snoc s a) k = s := by
  have h1 := isFunc_snoc hs ha
  have h2 : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
  exact (h1.rst h2).ext hs fun i hi => by rw [h1.app_rst h2 hi, app_snoc_of_mem hs ha hi]

theorem rst_empty (x : V) : rst x ∅ = ∅ := eq_empty_iff.2 fun _ hz =>
  let ⟨_, a, ha, _⟩ := mem_rst_iff.1 hz; notMem_empty a ha

theorem IsFunc.rst_mem_FinSeq {x M k : V} (hx : IsFunc x omega M) (hk : k ∈ (omega : V)) : SetModel.rst x k ∈ FinSeq M :=
  mem_FinSeq.2 ⟨k, hk, hx.rst (mem_omega_subset hk)⟩

theorem exists_omega_max {m k : V} (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) : ∃ N, N ∈ (omega : V) ∧ m ⊆ N ∧ k ∈ N := by
  rcases (isOrd_of_mem_omega (succ_mem_omega hk)).mem_or_subset (isOrd_of_mem_omega hm) with h | h
  · exact ⟨m, hm, Subset.refl m, (isOrd_of_mem_omega hm).1 _ h _ (by simp)⟩
  · exact ⟨succ k, succ_mem_omega hk, h, by simp⟩

/-! ### Homogeneous sets -/

/-- `μ` is a homogeneity system for the tree `T` on `M × Y`: the `μ_s` are ultrafilters on `Z`, closed under intersections indexed by elements of `V_κ`; the set
`T_s` belongs to `μ_s`; they are compatible with restriction; and `⟨μ_{x ↾ n}⟩` is countably complete when `x` is in the projection of `T`. -/
structure IsHomSys (κ Z M Y T μ : V) : Prop where
  tree : ∀ s u, opair s u ∈ T → ∃ k, k ∈ (omega : V) ∧ IsFunc s k M ∧ IsFunc u k Y
  restr : ∀ s u k, opair s u ∈ T → k ∈ (omega : V) → opair (rst s k) (rst u k) ∈ T
  cm : ∀ s, s ∈ FinSeq M → IsCM κ Z (app μ s)
  large : ∀ s, s ∈ FinSeq M → sep Z (fun u => opair s u ∈ T) ∈ app μ s
  coh : ∀ s, s ∈ FinSeq M → ∀ k, k ∈ dom s → ∀ X, X ∈ app μ (rst s k) → sep Z (fun u => rst u k ∈ X) ∈ app μ s
  cc : ∀ x, IsFunc x omega M → (∃ y, IsFunc y omega Y ∧ ∀ k, k ∈ (omega : V) → opair (rst x k) (rst y k) ∈ T) →
    CC (lam omega fun k => app μ (rst x k))

/-- The projection of a tree on `M × Y`. -/
noncomputable def projM (T M Y : V) : V := sep (funcs omega M) fun x => ∃ y, IsFunc y omega Y ∧ ∀ k, k ∈ (omega : V) → opair (rst x k) (rst y k) ∈ T

@[defn] protected theorem DT.projM {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => projM (f c) (g c) (h c) := by
  unfold SetModel.projM; prove_def

theorem mem_projM {T M Y x : V} : x ∈ projM T M Y ↔ IsFunc x omega M ∧ ∃ y, IsFunc y omega Y ∧ ∀ k, k ∈ (omega : V) → opair (rst x k) (rst y k) ∈ T := by
  rw [projM, mem_sep, mem_funcs]

theorem projM_omega (T Y : V) : projM T omega Y = proj T Y := ext fun x => by rw [mem_projM, mem_proj]; rfl

/-- The position `p` extended by the moves `a` and `b`. -/
noncomputable def nxt (p a b : V) : V := opair (snoc (pfst p) a) (snoc (psnd p) b)

@[defn] protected theorem DT.nxt {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => nxt (f c) (g c) (h c) := by
  unfold SetModel.nxt; prove_def

theorem nxt_rst {x y M Y k : V} (hx : IsFunc x omega M) (hy : IsFunc y omega Y) (hk : k ∈ (omega : V)) :
    nxt (opair (rst x k) (rst y k)) (app x k) (app y k) = opair (rst x (succ k)) (rst y (succ k)) := by
  rw [nxt, pfst_opair, psnd_opair, hx.snoc_rst hk, hy.snoc_rst hk]

/-- The step of the inductive definition of the positions from which the second player leaves the tree `T`. -/
def LoseStep (E M Y T p X : V) : Prop :=
  (dom (pfst p) ∈ E → ∀ a b, a ∈ M → b ∈ Y → nxt p a b ∈ T → nxt p a b ∈ X) ∧
    (dom (pfst p) ∉ E → ∃ a, a ∈ M ∧ ∀ b, b ∈ Y → nxt p a b ∈ T → nxt p a b ∈ X)

@[defn] protected theorem DP.loseStep {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) : DP fun c => LoseStep (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.LoseStep; prove_def

/-- A play that follows the strategy given by the measures and stays in the projection of the tree has a thread that is a play of the auxiliary game. -/
theorem IsHomSys.exists_thread {κ Z M Y T μ E g σ x : V} (h : IsHomSys κ Z M Y T μ) (hκ : IsLim κ) (hω : omega ∈ κ)
    (hσ' : ∀ s, s ∈ FinSeq M → sep Z (fun u => app g (opair s u) = app σ s) ∈ app μ s) (hx : IsFunc x omega M) (hfol : Follows σ (omega \ E) x)
    (hxA : x ∈ projM T M Y) : ∃ t, IsFunc t omega Y ∧ ∀ k, k ∈ (omega : V) → opair (rst x k) (rst t k) ∈ T ∧ (k ∉ E → app g (opair (rst x k) (rst t k)) = app x k) := by
  have hd : ∀ k, k ∈ (omega : V) → dom (rst x k) = k := fun k hk => (hx.rst (mem_omega_subset hk)).dom_eq
  let B : V := lam omega fun k => sep Z fun u => opair (rst x k) u ∈ T ∧ ∀ i, i ∈ k → i ∉ E → app g (opair (rst x i) (rst u i)) = app x i
  have hB : ∀ k, k ∈ (omega : V) → ∀ u, u ∈ app B k ↔ u ∈ Z ∧ opair (rst x k) u ∈ T ∧ ∀ i, i ∈ k → i ∉ E → app g (opair (rst x i) (rst u i)) = app x i :=
    fun k hk u => by rw [show app B k = _ from app_lam hk, mem_sep]
  obtain ⟨t, ht, m, hm, h1⟩ := h.cc x hx (mem_projM.1 hxA).2 B fun k hk => by
    rw [app_lam hk]
    have hs := hx.rst_mem_FinSeq hk
    have hc := h.cm _ hs
    have hωκ : k ∈ Vs κ := ord_mem_Vs hκ (hκ.1.trans hk hω)
    have h2 := hc.inter k (lam k fun i => sep Z fun u => i ∉ E → app g (opair (rst x i) (rst u i)) = app x i) hωκ fun i hi => by
      rw [app_lam hi]
      have hiω := mem_omega_subset hk i hi
      by_cases hE : i ∈ E
      · exact hc.up _ _ (h.large _ hs) (fun u hu => (mem_sep).2 ⟨((mem_sep).1 hu).1, fun h' => (h' hE).elim⟩) fun u hu => ((mem_sep).1 hu).1
      · have h3 := hσ' _ (hx.rst_mem_FinSeq hiω)
        rw [← hfol i hiω (mem_sdiff.2 ⟨hiω, hE⟩)] at h3
        have hik : i ⊆ k := (isOrd_of_mem_omega hk).1 i hi
        have h4 := h.coh _ hs i (by rwa [hd k hk]) _ (by rwa [rst_rst hik])
        refine hc.up _ _ h4 (fun u hu => ?_) fun u hu => ((mem_sep).1 hu).1
        obtain ⟨hu, h5⟩ := (mem_sep).1 hu
        exact (mem_sep).2 ⟨hu, fun _ => ((mem_sep).1 h5).2⟩
    refine hc.up _ _ (hc.inter_mem hκ hω (h.large _ hs) h2) (fun u hu => ?_) fun u hu => ((hB k hk u).1 hu).1
    obtain ⟨h3, h4⟩ := mem_inter.1 hu
    obtain ⟨hu, h3⟩ := (mem_sep).1 h3
    refine (hB k hk u).2 ⟨hu, h3, fun i hi hE => ?_⟩
    have h5 := ((mem_sep).1 h4).2 i hi
    rw [app_lam hi] at h5
    exact ((mem_sep).1 h5).2 hE
  have h2 : ∀ N, N ∈ (omega : V) → m ⊆ N → IsFunc (rst t N) N Y ∧ opair (rst x N) (rst t N) ∈ T ∧
      ∀ i, i ∈ N → i ∉ E → app g (opair (rst x i) (rst t i)) = app x i := fun N hN hmN => by
    obtain ⟨-, h3, h4⟩ := (hB N hN _).1 (h1 N hN hmN)
    obtain ⟨k, -, h5, h6⟩ := h.tree _ _ h3
    rw [← h5.dom_eq, hd N hN] at h6
    exact ⟨h6, h3, fun i hi hE => by rw [← h4 i hi hE, rst_rst ((isOrd_of_mem_omega hN).1 i hi)]⟩
  have htY : IsFunc t omega Y := ht.isFunc fun k hk => by
    obtain ⟨N, hN, hmN, hkN⟩ := exists_omega_max hm hk
    rw [← ht.app_rst (mem_omega_subset hN) hkN]; exact (h2 N hN hmN).1.app_mem hkN
  refine ⟨t, htY, fun k hk => ?_⟩
  obtain ⟨N, hN, hmN, hkN⟩ := exists_omega_max hm hk
  have h4 := (isOrd_of_mem_omega hN).1 k hkN
  have h5 := h.restr _ _ k (h2 N hN hmN).2.1 hk
  rw [rst_rst h4, rst_rst h4] at h5
  exact ⟨h5, (h2 N hN hmN).2.2 k hkN⟩

end ZF

section ZFC

variable [IsZFC V]

/-- The player on `E` wins the game on the projection of a tree `T` if some position is not in a set `W` that contains the positions with `LoseStep`. -/
theorem exists_wins_of_notMem {E M Y T W m₀ : V} (hm₀ : m₀ ∈ M) (htree : ∀ s u, opair s u ∈ T → ∃ k, k ∈ (omega : V) ∧ IsFunc s k M ∧ IsFunc u k Y)
    (hW : ∀ p, p ∈ T → LoseStep E M Y T p W → p ∈ W) (h0 : opair ∅ ∅ ∈ T) (h0' : opair ∅ ∅ ∉ W) : ∃ σ, Wins M σ E (projM T M Y) := by
  obtain ⟨σ₁, -, hσ₁⟩ := exists_fn (R := fun p a => a ∈ M ∧ (p ∉ W → dom (pfst p) ∈ E → ∃ b, b ∈ Y ∧ nxt p a b ∈ T ∧ nxt p a b ∉ W)) T fun p hp => by
    by_cases h : p ∉ W ∧ dom (pfst p) ∈ E
    · by_contra hcon
      push Not at hcon
      refine h.1 (hW p hp ⟨fun _ a b ha hb hT => ?_, fun h' => (h' h.2).elim⟩)
      by_contra hn
      obtain ⟨-, -, h3⟩ := hcon a ha
      exact hn (h3 b hb hT)
    · exact ⟨m₀, hm₀, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  obtain ⟨C, -, hC⟩ := exists_fn (R := fun z b => pfst z ∉ W → (dom (pfst (pfst z)) ∈ E → psnd z = app σ₁ (pfst z)) →
      b ∈ Y ∧ nxt (pfst z) (psnd z) b ∈ T ∧ nxt (pfst z) (psnd z) b ∉ W) (prod T M) fun z hz => by
    obtain ⟨p, a, hp, ha, rfl⟩ := mem_prod.1 hz
    simp only [pfst_opair, psnd_opair]
    by_cases hpW : p ∈ W
    · exact ⟨∅, fun h => (h hpW).elim⟩
    by_cases hE : dom (pfst p) ∈ E
    · obtain ⟨b, hb⟩ := (hσ₁ p hp).2 hpW hE
      exact ⟨b, fun _ h => by rw [h hE]; exact hb⟩
    · by_contra hcon
      refine hpW (hW p hp ⟨fun h => (hE h).elim, fun _ => ⟨a, ha, fun b hb hT => ?_⟩⟩)
      by_contra hn
      exact hcon ⟨b, fun _ _ => ⟨hb, hT, hn⟩⟩
  let F : V → V → V := fun x k => natRec ∅ (fun k u => snoc u (app C (opair (opair (rst x k) u) (app x k)))) k
  have hF : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) := fun hf hg => by prove_def
  have hF0 : ∀ x, F x ∅ = ∅ := fun x => natRec_empty (by prove_def)
  have hF1 : ∀ x k, k ∈ (omega : V) → F x (succ k) = snoc (F x k) (app C (opair (opair (rst x k) (F x k)) (app x k))) := fun x k hk =>
    natRec_succ (H := fun k u => snoc u (app C (opair (opair (rst x k) u) (app x k)))) (by prove_def) hk
  have hFr : ∀ x, IsFunc x omega M → ∀ m, m ∈ (omega : V) → ∀ k, k ∈ (omega : V) → k ⊆ m → F (rst x m) k = F x k := fun x hx m hm k hk => by
    refine omega_induction (P := fun k => k ⊆ m → F (rst x m) k = F x k) (by prove_def) (fun _ => by rw [hF0, hF0]) (fun k hk ih hkm => ?_) hk
    have h1 : k ⊆ m := fun z hz => hkm z (mem_succ.2 (.inl hz))
    rw [hF1 _ k hk, hF1 _ k hk, ih h1, rst_rst h1, hx.app_rst (mem_omega_subset hm) (hkm k (mem_succ.2 (.inr rfl)))]
  obtain ⟨σ, hσ, hσ'⟩ := exists_fn (R := fun s a => a ∈ M ∧ (opair s (F s (dom s)) ∈ T → a = app σ₁ (opair s (F s (dom s))))) (FinSeq M) fun s _ => by
    by_cases h : opair s (F s (dom s)) ∈ T
    · exact ⟨_, (hσ₁ _ h).1, fun _ => rfl⟩
    · exact ⟨m₀, hm₀, fun h' => (h h').elim⟩
  refine ⟨σ, hσ.isFunc fun s hs => (hσ' s hs).1, fun x hx hfol => ?_⟩
  have key : ∀ k, k ∈ (omega : V) → opair (rst x k) (F x k) ∈ T ∧ opair (rst x k) (F x k) ∉ W := fun k hk => by
    refine omega_induction (P := fun k => opair (rst x k) (F x k) ∈ T ∧ opair (rst x k) (F x k) ∉ W) (by prove_def) ?_ (fun k hk ih => ?_) hk
    · rw [hF0, rst_empty]; exact ⟨h0, h0'⟩
    · have hd : dom (rst x k) = k := (hx.rst (mem_omega_subset hk)).dom_eq
      have h1 := hC _ (opair_mem_prod.2 ⟨ih.1, hx.app_mem hk⟩)
      simp only [pfst_opair, psnd_opair] at h1
      obtain ⟨-, h2⟩ := h1 ih.2 fun hE => by
        rw [hd] at hE
        have h3 := (hσ' _ (hx.rst_mem_FinSeq hk)).2
        rw [hd, hFr x hx k hk k hk (Subset.refl k)] at h3
        rw [hfol k hk hE, h3 ih.1]
      rw [nxt, pfst_opair, psnd_opair, hx.snoc_rst hk] at h2
      rw [hF1 x k hk]; exact h2
  have hFf : ∀ k, k ∈ (omega : V) → IsFunc (F x k) k Y := fun k hk => by
    obtain ⟨k', -, h1, h2⟩ := htree _ _ (key k hk).1
    rwa [← h1.dom_eq, (hx.rst (mem_omega_subset hk)).dom_eq] at h2
  have hc : ∀ k, k ∈ (omega : V) → app (lam omega (F x)) k = F x k := fun k hk => app_lam hk
  have hFb : ∀ k, k ∈ (omega : V) → app C (opair (opair (rst x k) (F x k)) (app x k)) ∈ Y := fun k hk => by
    have h1 := hFf _ (succ_mem_omega hk)
    rw [hF1 x k hk] at h1
    have h2 := h1.app_mem (a := k) (by simp)
    have h3 : opair k (app C (opair (opair (rst x k) (F x k)) (app x k))) ∈ snoc (F x k) (app C (opair (opair (rst x k) (F x k)) (app x k))) :=
      (opair_mem_snoc (hFf k hk)).2 (.inr ⟨rfl, rfl⟩)
    exact (opair_mem_prod.1 (h1.1 _ h3)).2
  obtain ⟨y, hy, h1, -⟩ := exists_glue (c := lam omega (F x)) (Y := Y) fun k hk => by
    rw [hc k hk, hc _ (succ_mem_omega hk), (hFf k hk).dom_eq, (hFf _ (succ_mem_omega hk)).dom_eq]
    exact ⟨hk, hFf k hk, rfl, by rw [hF1 x k hk, (hFf k hk).rst_snoc (hFb k hk)]⟩
  refine mem_projM.2 ⟨hx, y, hy, fun k hk => ?_⟩
  have h2 := h1 k hk
  rw [hc k hk, (hFf k hk).dom_eq] at h2
  exact h2 ▸ (key k hk).1

/-- **The games on homogeneous sets are determined** (Martin). -/
theorem IsHomSys.isDet {κ Z M Y T μ E : V} (h : IsHomSys κ Z M Y T μ) (hκ : IsLim κ) (hω : omega ∈ κ) (hM : M ∈ Vs κ) (hM0 : ∃ a, a ∈ M) :
    IsDet M E (projM T M Y) := by
  obtain ⟨m₀, hm₀⟩ := hM0
  obtain ⟨W, r, -, hW, hW'⟩ := exists_inductive_set T (Φ := fun p X => LoseStep E M Y T p X) (by prove_def) fun p X X' hX hp =>
    ⟨fun hE a b ha hb hT => hX _ (hp.1 hE a b ha hb hT), fun hE => (hp.2 hE).imp fun a ha => ⟨ha.1, fun b hb hT => hX _ (ha.2 b hb hT)⟩⟩
  by_cases h0 : opair ∅ ∅ ∈ T ∧ opair (∅ : V) ∅ ∉ W
  · exact .inl (exists_wins_of_notMem hm₀ h.tree hW' h0.1 h0.2)
  refine .inr ?_
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun p a => a ∈ M ∧ (p ∈ W → dom (pfst p) ∉ E → ∀ b, b ∈ Y → nxt p a b ∈ T → nxt p a b ∈ W ∧ app r (nxt p a b) ∈ app r p)) T
    fun p _ => by
      by_cases hp : p ∈ W ∧ dom (pfst p) ∉ E
      · obtain ⟨a, ha, h1⟩ := (hW p hp.1).2.2 hp.2
        exact ⟨a, ha, fun _ _ b hb hT => (mem_sep).1 (h1 b hb hT)⟩
      · exact ⟨m₀, hm₀, fun h1 h2 => (hp ⟨h1, h2⟩).elim⟩
  obtain ⟨σ, hσ, hσ'⟩ := exists_fn (R := fun s a => a ∈ M ∧ sep Z (fun u => app g (opair s u) = a) ∈ app μ s) (FinSeq M) fun s hs => by
    have h1 := (h.cm s hs).union M (lam M fun a => sep Z fun u => app g (opair s u) = a) hM
      (fun a ha => by rw [app_lam ha]; exact fun u hu => ((mem_sep).1 hu).1)
      ((h.cm s hs).up _ _ (h.large s hs) (fun u hu => ?_) fun u hu => ((mem_sep).1 hu).1)
    · obtain ⟨a, ha, h2⟩ := h1
      exact ⟨a, ha, by rwa [app_lam ha] at h2⟩
    · obtain ⟨hu, h2⟩ := (mem_sep).1 hu
      exact (mem_sep).2 ⟨hu, _, (hg _ h2).1, by rw [app_lam (hg _ h2).1]; exact (mem_sep).2 ⟨hu, rfl⟩⟩
  refine ⟨σ, hσ.isFunc fun s hs => (hσ' s hs).1, fun x hx hfol => mem_sdiff.2 ⟨mem_funcs.2 hx, fun hxA => ?_⟩⟩
  have hd : ∀ k, k ∈ (omega : V) → dom (rst x k) = k := fun k hk => (hx.rst (mem_omega_subset hk)).dom_eq
  obtain ⟨t, htY, h3⟩ := h.exists_thread hκ hω (fun s hs => (hσ' s hs).2) hx hfol hxA
  have hstep : ∀ k, k ∈ (omega : V) → opair (rst x k) (rst t k) ∈ W → opair (rst x (succ k)) (rst t (succ k)) ∈ W ∧
      app r (opair (rst x (succ k)) (rst t (succ k))) ∈ app r (opair (rst x k) (rst t k)) := fun k hk hkW => by
    have h4 := (h3 _ (succ_mem_omega hk)).1
    rw [← nxt_rst hx htY hk] at h4 ⊢
    by_cases hE : k ∈ E
    · exact (mem_sep).1 ((hW _ hkW).2.1 (by rwa [pfst_opair, hd k hk]) _ _ (hx.app_mem hk) (htY.app_mem hk) h4)
    · have h5 := (hg _ (h3 k hk).1).2 hkW (by rwa [pfst_opair, hd k hk]) _ (htY.app_mem hk)
      rw [(h3 k hk).2 hE] at h5
      exact h5 h4
  have hWk : ∀ k, k ∈ (omega : V) → opair (rst x k) (rst t k) ∈ W := fun k hk => by
    refine omega_induction (P := fun k => opair (rst x k) (rst t k) ∈ W) (by prove_def) ?_ (fun k hk ih => (hstep k hk ih).1) hk
    have h4 := (h3 ∅ empty_mem_omega).1
    rw [rst_empty, rst_empty] at h4 ⊢
    by_contra hcon
    exact h0 ⟨h4, hcon⟩
  exact not_descending_from (F := fun k => app r (opair (rst x k) (rst t k))) (by prove_def) empty_mem_omega fun k hk _ => (hstep k hk (hWk k hk)).2

end ZFC

end SetModel
