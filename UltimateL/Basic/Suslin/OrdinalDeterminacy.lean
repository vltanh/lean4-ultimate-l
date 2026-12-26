module

public import UltimateL.Basic.Determinacy.DependentChoice
public import UltimateL.Basic.Determinacy.ExistsPartitionCardinals
public import UltimateL.Basic.Determinacy.Games
public import UltimateL.Basic.Determinacy.NormedTrees

/-!
# Ordinal determinacy

Two players build a sequence `p : ω → M`, where `M` is a nonempty set that injects into an ordinal below `Θ`. The payoff is read off a real: it is `{p : f(p) ∈ B}` for a function `f` such that each
digit of `f(p)` depends on finitely many elements of `p`. Under AD and dependent choice for the reals, these games are determined if `B` is Suslin and co-Suslin (`AD.ordinal_det`,
`AD.ordinal_det_lip`, `AD.isDet_of_scs`). A strategy is a function from the finite sequences of elements of `M` to `M` (`IsDet`).

The set `{p : f(p) ∈ B}` and its complement are the projections of trees `T` and `T'` on `M × Y` and `M × Y'` (`IsSuslin.exists_tree_payoff`). Let `κ` be a partition cardinal above the sizes of `M`,
`Y` and `Y'`. In the auxiliary game for `T` the opponent of the player with the payoff `projM T M Y` also builds a strictly increasing map to `κ` of the section of `T` over the play, for the
Brouwer–Kleene order.

* `sct T Y u`: the section of the tree `T` over the sequence `u`. `IncM κ R Y T u k`: the function `k` is a strictly increasing map of the section over `u` to `κ`.
* `AD.exists_wins_of_ranked`: if all positions of the auxiliary game at the start have ranks, then the player with the payoff `projM T M Y` wins. The strategy takes the answer for almost all maps
  `k`: there is a club in `κ` such that the answer is the same for all maps of the type of the club.
* `notMem_projM_of_maps`: a play with coherent increasing maps of its sections is not in the projection.
* `AD.isDet_projM`: a game is determined if the payoff and its complement are projections of trees on small well-ordered sets.

## References

* Y. N. Moschovakis, *Ordinal games and playful models*, Cabal Seminar 77–79 (1981).
* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 7.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Sections of a tree and their increasing maps -/

/-- The section of the tree `T` over the sequence `u`: the finite sequences `t` of elements of `Y` that are not longer than `u`, such that `(u ↾ |t|, t)` is in `T`. -/
noncomputable def sct (T Y u : V) : V := sep (FinSeq Y) fun t => dom t ⊆ dom u ∧ opair (rst u (dom t)) t ∈ T

@[defn] protected theorem DT.sct {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => sct (f c) (g c) (h c) := by unfold SetModel.sct; prove_def

/-- The function `k` is a strictly increasing map to `κ` of the section of `T` over `u`, for the Brouwer–Kleene order that comes from the order `R` of `Y`. -/
def IncM (κ R Y T u k : V) : Prop := IsFunc k (sct T Y u) κ ∧ ∀ s t, s ∈ sct T Y u → t ∈ sct T Y u → opair s t ∈ kbR R Y → app k s ∈ app k t

@[defn] protected theorem DP.incM {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => IncM (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.IncM; prove_def

/-- After the move `ξ` at the position `u` with the map `k`, the map `k'` is a legal extension of `k`. -/
def StpM (κ R Y T u k ξ k' : V) : Prop := IncM κ R Y T (snoc u ξ) k' ∧ rst k' (sct T Y u) = k

@[defn] protected theorem DP.stpM {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) :
    DP fun c => StpM (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by unfold SetModel.StpM; prove_def

/-- The step of the inductive definition of the positions `(u, k)` from which the opponent cannot continue to extend his map for ever: the player on `E` has a move after which all legal maps lead to
`X`, or it is the turn of the opponent and all his moves and legal maps lead to `X`. -/
def EscStep (M E κ R Y T p X : V) : Prop :=
  (dom (pfst p) ∈ E → ∃ ξ, ξ ∈ M ∧ ∀ k', StpM κ R Y T (pfst p) (psnd p) ξ k' → opair (snoc (pfst p) ξ) k' ∈ X) ∧
    (dom (pfst p) ∉ E → ∀ ξ k', ξ ∈ M → StpM κ R Y T (pfst p) (psnd p) ξ k' → opair (snoc (pfst p) ξ) k' ∈ X)

@[defn] protected theorem DP.escStep {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) :
    DP fun c => EscStep (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by unfold SetModel.EscStep; prove_def

theorem EscStep.mono {M E κ R Y T p X X' : V} (h : EscStep M E κ R Y T p X) (hX : X ⊆ X') : EscStep M E κ R Y T p X' :=
  ⟨fun hE => let ⟨ξ, hξ, h1⟩ := h.1 hE; ⟨ξ, hξ, fun k' hk' => hX _ (h1 k' hk')⟩, fun hE ξ k' hξ hk' => hX _ (h.2 hE ξ k' hξ hk')⟩

section Sections

variable {M T Y R κ C S S' u p k t a b : V}

theorem mem_sct : t ∈ sct T Y u ↔ t ∈ FinSeq Y ∧ dom t ⊆ dom u ∧ opair (rst u (dom t)) t ∈ T := mem_sep

theorem sct_subset : sct T Y u ⊆ FinSeq Y := fun _ ht => (mem_sct.1 ht).1

theorem mem_sct_rst (hp : IsFunc p omega M) (ha : a ⊆ omega) : t ∈ sct T Y (rst p a) ↔ t ∈ FinSeq Y ∧ dom t ⊆ a ∧ opair (rst p (dom t)) t ∈ T := by
  rw [mem_sct, (hp.rst ha).dom_eq]
  exact and_congr_right fun _ => and_congr_right fun h => by rw [rst_rst h]

theorem mem_sct_play (hp : IsFunc p omega M) : t ∈ sct T Y p ↔ t ∈ FinSeq Y ∧ opair (rst p (dom t)) t ∈ T := by
  rw [mem_sct, hp.dom_eq]
  exact and_congr_right fun ht => and_iff_right (mem_omega_subset (mem_FinSeq_dom ht).1)

theorem sct_rst_mono (hp : IsFunc p omega M) (hb : b ⊆ omega) (hab : a ⊆ b) : sct T Y (rst p a) ⊆ sct T Y (rst p b) := fun t ht => by
  obtain ⟨h1, h2, h3⟩ := (mem_sct_rst hp (Subset.trans hab hb)).1 ht
  exact (mem_sct_rst hp hb).2 ⟨h1, Subset.trans h2 hab, h3⟩

theorem sct_rst_subset (hp : IsFunc p omega M) (ha : a ⊆ omega) : sct T Y (rst p a) ⊆ sct T Y p := fun t ht => by
  obtain ⟨h1, -, h3⟩ := (mem_sct_rst hp ha).1 ht
  exact (mem_sct_play hp).2 ⟨h1, h3⟩

/-- The section over a finite sequence is well-ordered. -/
theorem isWellOn_sct (hR : IsWellOn R Y) (hu : u ∈ FinSeq M) : IsWellOn (kbR R Y) (sct T Y u) :=
  isWellOn_kbR_of_bounded hR sct_subset (mem_FinSeq_dom hu).1 fun _ ht => (mem_sct.1 ht).2.1

/-- The section over a play that is not in the projection of the tree is well-ordered. -/
theorem isWellOn_sct_play (hR : IsWellOn R Y) (hT : ∀ s t k, opair s t ∈ T → k ∈ (omega : V) → k ⊆ dom t → opair (rst s k) (rst t k) ∈ T) (hp : IsFunc p omega M)
    (h : p ∉ projM T M Y) : IsWellOn (kbR R Y) (sct T Y p) :=
  isWellOn_kbR hR sct_subset fun ⟨y, hy, h1⟩ => h (mem_projM.2 ⟨hp, y, hy, fun k hk => by
    obtain ⟨s, hs, h2, h3⟩ := h1 k hk
    have h4 := hT _ _ k ((mem_sct_play hp).1 hs).2 hk h2
    rwa [rst_rst h2, h3] at h4⟩)

/-- The restriction of a function of type `C` is of type `C`. -/
theorem OfType.rst (hk : OfType R S' C k) (hS : S ⊆ S') : OfType R S C (SetModel.rst k S) := by
  obtain ⟨h, hh, rfl⟩ := hk
  have hs : prod S omega ⊆ prod S' (omega : V) := fun p hp => by
    obtain ⟨w, m, hw, hm, rfl⟩ := mem_prod.1 hp; exact opair_mem_prod.2 ⟨hS w hw, hm⟩
  have ha : ∀ {w m}, w ∈ S → m ∈ (omega : V) → app (SetModel.rst h (prod S omega)) (opair w m) = app h (opair w m) := fun hw hm =>
    hh.1.app_rst hs (opair_mem_prod.2 ⟨hw, hm⟩)
  refine ⟨SetModel.rst h (prod S omega), ⟨hh.1.rst hs, fun w m w' m' hw hm hw' hm' h2 => ?_⟩, ?_⟩
  · rw [ha hw hm, ha hw' hm']; exact hh.2 w m w' m' (hS w hw) hm (hS w' hw') hm' h2
  · rw [bs, rst_lam (by prove_def) hS]
    exact lam_congr fun w hw => bigU_congr fun m hm => (ha hw hm).symm

/-- A function of type `C` on the section over `u` is an increasing map. -/
theorem OfType.incM (hκ : SmallCard κ) (hC : C ⊆ κ) (hk : OfType (kbR R Y) (sct T Y u) C k) : IncM κ R Y T u k :=
  ⟨SetModel.mem_funcs.1 (hk.mem_funcs hκ hC), fun _ _ hs ht hst => hk.app_mem hκ hC hs ht hst⟩

/-- **A play with coherent increasing maps of its sections is not in the projection of the tree**: along a branch the values descend. -/
theorem notMem_projM_of_maps {K : V → V} (hK : DT fun c : Fin 1 → V => K (c 0)) (hp : IsFunc p omega M) (h : ∀ m, m ∈ (omega : V) → IncM κ R Y T (rst p m) (K m))
    (h' : ∀ m, m ∈ (omega : V) → rst (K (succ m)) (sct T Y (rst p m)) = K m) : p ∉ projM T M Y := by
  have hK' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => K (f c) := fun hf => hK.subst (t := fun _ => _) fun _ => hf
  intro hcon
  obtain ⟨-, y, hy, h1⟩ := mem_projM.1 hcon
  have hd : ∀ {m}, m ∈ (omega : V) → dom (rst y m) = m := fun hm => (hy.rst (mem_omega_subset hm)).dom_eq
  have hs : ∀ m i, m ∈ (omega : V) → i ∈ (omega : V) → m ⊆ i → rst y m ∈ sct T Y (rst p i) := fun m i hm hi hmi =>
    (mem_sct_rst hp (mem_omega_subset hi)).2 ⟨hy.rst_mem_FinSeq hm, by rwa [hd hm], by rw [hd hm]; exact h1 m hm⟩
  refine not_descending_from (F := fun m => app (K m) (rst y m)) (by prove_def) empty_mem_omega fun m hm _ => ?_
  have hm' := succ_mem_omega hm
  have h2 : m ⊆ succ m := fun z hz => mem_succ.2 (.inl hz)
  have h3 := hs m m hm hm (Subset.refl m)
  have h4 := (h _ hm').2 _ _ (hs _ _ hm' hm' (Subset.refl _)) (hs m _ hm hm' h2) (opair_mem_kbR.2 ⟨hy.rst_mem_FinSeq hm', hy.rst_mem_FinSeq hm, m, by rw [hd hm']; exact mem_succ.2 (.inr rfl),
    by rw [rst_rst h2, rst_rst (Subset.refl m)], .inl (hd hm).symm⟩)
  rwa [← (h _ hm').1.app_rst (sct_rst_mono hp (mem_omega_subset hm') h2) h3, h' m hm] at h4

end Sections

/-! ### The player with ranked positions wins -/

section Strategy

variable {M E T Y R κ W r i l : V}

/-- **The strategy from the partition cardinal.** Suppose that all positions in `W` satisfy the inductive clause for positions of smaller rank, and that `W` contains all positions over the empty
sequence. Then the player on `E` wins the game on `M` with the payoff `projM T M Y`. -/
theorem AD.exists_wins_of_ranked (h : AD V) (hκ : IsPC κ) (hI : IsImR κ) (hl : l ∈ κ) (hi : IsInj i M l) (h0 : ∃ a, a ∈ M) (hR : IsWellOn R Y) (hY : SizeLt (FinSeq Y) κ)
    (hT : ∀ s t k, opair s t ∈ T → k ∈ (omega : V) → k ⊆ dom t → opair (rst s k) (rst t k) ∈ T)
    (hW : ∀ q, q ∈ W → IsOrd (app r q) ∧ EscStep M E κ R Y T q (sep W fun q' => app r q' ∈ app r q)) (hs : ∀ k, IncM κ R Y T ∅ k → opair ∅ k ∈ W) :
    ∃ σ, Wins M σ E (projM T M Y) := by
  have hsl := hκ.smallCard
  have hκO := hsl.isOrd
  have hlO := hκO.mem hl
  obtain ⟨a₀, ha₀⟩ := h0
  have hl0 : (∅ : V) ∈ l := isOrd_empty.mem_of_subset_of_mem hlO (fun z hz => (notMem_empty z hz).elim) (hi.1.app_mem ha₀)
  have hSz : ∀ u, SizeLt (sct T Y u) κ := fun u => SmallCard.subset sct_subset hY
  -- the good moves at a position, and the least one
  let Q : V → V → V → Prop := fun u k ξ => ξ ∈ M ∧ ∀ k', StpM κ R Y T u k ξ k' → opair (snoc u ξ) k' ∈ sep W fun q' => app r q' ∈ app r (opair u k)
  have hQ : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => Q (f c) (g c) (h c) := fun hf hg hh => by prove_def
  let N : V → V → V := fun u k => lst fun η => ∃ ξ, Q u k ξ ∧ app i ξ = η
  have hN : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => N (f c) (g c) := fun hf hg => by prove_def
  have hN1 : ∀ u k ξ, Q u k ξ → ∃ ξ', Q u k ξ' ∧ app i ξ' = N u k := fun u k ξ hξ =>
    (lst_spec (P := fun η => ∃ ξ, Q u k ξ ∧ app i ξ = η) (hlO.mem (hi.1.app_mem hξ.1)) ⟨ξ, hξ, rfl⟩).2.1
  have hN2 : ∀ u k, N u k ∈ l := fun u k => by
    rcases lst_eq_iff.1 (rfl : N u k = _) with ⟨-, ⟨ξ, hξ, h1⟩, -⟩ | ⟨-, h1⟩
    · rw [← h1]; exact hi.1.app_mem hξ.1
    · rw [h1]; exact hl0
  -- the strategy
  obtain ⟨σ, hσ, hσ'⟩ := exists_fn_of_leC_ord hlO ⟨i, hi⟩ (R := fun u ξ => ∃ C, IsClub κ C ∧ ∀ k, OfType (kbR R Y) (sct T Y u) C k → (∃ ξ', Q u k ξ') → Q u k ξ) (FinSeq M) fun u hu => by
    obtain ⟨C, hC, h1⟩ := exists_constant hκ (isWellOn_sct (T := T) hR hu) (hSz u) hl (F := N u) (by prove_def) fun k _ => hN2 u k
    by_cases h2 : ∃ k, OfType (kbR R Y) (sct T Y u) C k ∧ ∃ ξ, Q u k ξ
    · obtain ⟨k, hk, ξ, hξ⟩ := h2
      obtain ⟨ξ', hξ', h3⟩ := hN1 u k ξ hξ
      refine ⟨ξ', hξ'.1, C, hC, fun k' hk' ⟨η, hη⟩ => ?_⟩
      obtain ⟨η', hη', h4⟩ := hN1 u k' η hη
      rwa [hi.2 ξ' η' hξ'.1 hη'.1 (by rw [h3, h4, h1 k k' hk hk'])]
    · exact ⟨a₀, ha₀, C, hC, fun k hk h3 => (h2 ⟨k, hk, h3⟩).elim⟩
  refine ⟨σ, hσ.isFunc fun u hu => (hσ' u hu).1, fun p hp hfol => by_contra fun hcon => ?_⟩
  have hpu : ∀ {m}, m ∈ (omega : V) → rst p m ∈ FinSeq M := fun hm => hp.rst_mem_FinSeq hm
  -- one club for all moves of the play
  obtain ⟨g, -, hg⟩ := h.isImR_power hκO hI
  obtain ⟨c, hc, hc'⟩ := h.exists_seq (P := fun m x => IsClub κ (app g x) ∧
      (m ∈ E → ∀ k, OfType (kbR R Y) (sct T Y (rst p m)) (app g x) k → (∃ ξ', Q (rst p m) k ξ') → Q (rst p m) k (app p m))) fun m hm => by
    obtain ⟨C, hC, h1⟩ := (hσ' _ (hpu hm)).2
    obtain ⟨x, hx, rfl⟩ := hg C (mem_power.2 hC.1)
    exact ⟨x, hx, hC, fun hE k hk hξ => by rw [hfol m hm hE]; exact h1 k hk hξ⟩
  have hC := isClub_family hsl hsl.omega_lt (C := fun m => app g (app c m)) (by prove_def) fun m hm => (hc' m hm).1
  generalize hCe : sep κ (fun α => ∀ m, m ∈ (omega : V) → α ∈ app g (app c m)) = C at hC
  have hCs : ∀ {m}, m ∈ (omega : V) → C ⊆ app g (app c m) := fun hm α hα => by rw [← hCe] at hα; exact ((mem_sep).1 hα).2 _ hm
  -- a function of this type on the section over the play
  obtain ⟨k, hk⟩ := exists_ofType hsl (isWellOn_sct_play hR hT hp hcon) (hSz p) hC
  let K : V → V := fun m => rst k (sct T Y (rst p m))
  have hKt : ∀ {m}, m ∈ (omega : V) → OfType (kbR R Y) (sct T Y (rst p m)) C (K m) := fun hm => hk.rst (sct_rst_subset hp (mem_omega_subset hm))
  have hKi : ∀ {m}, m ∈ (omega : V) → IncM κ R Y T (rst p m) (K m) := fun hm => (hKt hm).incM hsl hC.1
  have hKs : ∀ {m}, m ∈ (omega : V) → StpM κ R Y T (rst p m) (K m) (app p m) (K (succ m)) := fun hm =>
    ⟨by rw [hp.snoc_rst hm]; exact hKi (succ_mem_omega hm), rst_rst (sct_rst_mono hp (mem_omega_subset (succ_mem_omega hm)) fun z hz => mem_succ.2 (.inl hz))⟩
  have hstep : ∀ m, m ∈ (omega : V) → opair (rst p m) (K m) ∈ W →
      opair (rst p (succ m)) (K (succ m)) ∈ sep W fun q' => app r q' ∈ app r (opair (rst p m) (K m)) := fun m hm hmW => by
    obtain ⟨-, h1, h2⟩ := hW _ hmW
    simp only [pfst_opair, psnd_opair, (hp.rst (mem_omega_subset hm)).dom_eq] at h1 h2
    rw [← hp.snoc_rst hm]
    by_cases hE : m ∈ E
    · exact ((hc' m hm).2 hE _ ((hKt hm).mono (hCs hm)) (h1 hE)).2 _ (hKs hm)
    · exact h2 hE _ _ (hp.app_mem hm) (hKs hm)
  have hall : ∀ m, m ∈ (omega : V) → opair (rst p m) (K m) ∈ W := fun m hm => by
    refine omega_induction (P := fun m => opair (rst p m) (K m) ∈ W) (by prove_def) ?_ (fun m hm ih => ((mem_sep).1 (hstep m hm ih)).1) hm
    have h1 := hKi (empty_mem_omega (V := V))
    rw [rst_empty] at h1 ⊢
    exact hs _ h1
  exact not_descending_from (F := fun m => app r (opair (rst p m) (K m))) (by prove_def) empty_mem_omega fun m hm _ => ((mem_sep).1 (hstep m hm (hall m hm))).2

end Strategy

/-! ### Both opponents cannot survive -/

section Survive

variable {M E T T' Y Y' R R' κ W W' u k : V}

/-- The positions of the auxiliary game. -/
noncomputable def posM (M Y κ : V) : V := prod (FinSeq M) (power (prod (FinSeq Y) κ))

@[defn] protected theorem DT.posM {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => posM (f c) (g c) (h c) := by unfold SetModel.posM; prove_def

theorem IncM.mem_posM (h : IncM κ R Y T u k) (hu : u ∈ FinSeq M) : opair u k ∈ posM M Y κ :=
  opair_mem_prod.2 ⟨hu, mem_power.2 fun p hp => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h.1.1 p hp)
    exact opair_mem_prod.2 ⟨sct_subset a ha, hb⟩⟩

/-- At a position outside `W` the opponent can continue. -/
theorem exists_step_of_notMem (hW : ∀ q, q ∈ posM M Y κ → EscStep M E κ R Y T q W → q ∈ W) (hu : u ∈ FinSeq M) (hk : IncM κ R Y T u k) (h : opair u k ∉ W) :
    (dom u ∈ E ∧ ∀ ξ, ξ ∈ M → ∃ k', StpM κ R Y T u k ξ k' ∧ opair (snoc u ξ) k' ∉ W) ∨ (dom u ∉ E ∧ ∃ ξ, ξ ∈ M ∧ ∃ k', StpM κ R Y T u k ξ k' ∧ opair (snoc u ξ) k' ∉ W) := by
  have h1 := mt (hW _ (hk.mem_posM hu)) h
  rw [EscStep, pfst_opair, psnd_opair] at h1
  by_cases hE : dom u ∈ E
  · refine .inl ⟨hE, fun ξ hξ => ?_⟩
    by_contra h2
    exact h1 ⟨fun _ => ⟨ξ, hξ, fun k' hk' => by_contra fun h3 => h2 ⟨k', hk', h3⟩⟩, fun h3 => (h3 hE).elim⟩
  · refine .inr ⟨hE, ?_⟩
    by_contra h2
    exact h1 ⟨fun h3 => (hE h3).elim, fun _ ξ k' hξ hk' => by_contra fun h3 => h2 ⟨ξ, hξ, k', hk', h3⟩⟩

/-- **It is impossible that the opponent of the player on `E` survives in the game for `T` and the opponent of the other player in the game for `T'`**, if every play is in one of the two
projections: together they would build a play with increasing maps of both sections. -/
theorem false_of_survive (hD : DCon (prod (FinSeq M) (prod (power (prod (FinSeq Y) κ)) (power (prod (FinSeq Y') κ)))))
    (hW : ∀ q, q ∈ posM M Y κ → EscStep M E κ R Y T q W → q ∈ W) (hW' : ∀ q, q ∈ posM M Y' κ → EscStep M (omega \ E) κ R' Y' T' q W' → q ∈ W')
    (h1 : ∃ k, IncM κ R Y T ∅ k ∧ opair ∅ k ∉ W) (h2 : ∃ k, IncM κ R' Y' T' ∅ k ∧ opair ∅ k ∉ W') (hTT : ∀ p, IsFunc p omega M → p ∈ projM T M Y ∨ p ∈ projM T' M Y') : False := by
  obtain ⟨k₀, hk₀, h1⟩ := h1
  obtain ⟨k₀', hk₀', h2⟩ := h2
  let Sv : V → Prop := fun z => (IncM κ R Y T (pfst z) (pfst (psnd z)) ∧ opair (pfst z) (pfst (psnd z)) ∉ W) ∧ IncM κ R' Y' T' (pfst z) (psnd (psnd z)) ∧ opair (pfst z) (psnd (psnd z)) ∉ W'
  have hm : ∀ {a b c}, opair a (opair b c) ∈ sep (prod (FinSeq M) (prod (power (prod (FinSeq Y) κ)) (power (prod (FinSeq Y') κ)))) Sv ↔
      (a ∈ FinSeq M ∧ b ∈ power (prod (FinSeq Y) κ) ∧ c ∈ power (prod (FinSeq Y') κ)) ∧ (IncM κ R Y T a b ∧ opair a b ∉ W) ∧ IncM κ R' Y' T' a c ∧ opair a c ∉ W' := by
    intro a b c
    rw [mem_sep, opair_mem_prod, opair_mem_prod]
    simp only [Sv, pfst_opair, psnd_opair]
  have hmk : ∀ {a b c}, a ∈ FinSeq M → (IncM κ R Y T a b ∧ opair a b ∉ W) → (IncM κ R' Y' T' a c ∧ opair a c ∉ W') →
      opair a (opair b c) ∈ sep (prod (FinSeq M) (prod (power (prod (FinSeq Y) κ)) (power (prod (FinSeq Y') κ)))) Sv := fun ha hb hc =>
    hm.2 ⟨⟨ha, (opair_mem_prod.1 (hb.1.mem_posM ha)).2, (opair_mem_prod.1 (hc.1.mem_posM ha)).2⟩, hb, hc⟩
  obtain ⟨f, hf, hf0, hfs⟩ := (hD.sub fun _ hz => ((mem_sep).1 hz).1).exists_seq (x₀ := opair ∅ (opair k₀ k₀')) (R := fun z z' => ∃ ξ, ξ ∈ M ∧ pfst z' = snoc (pfst z) ξ ∧
      rst (pfst (psnd z')) (sct T Y (pfst z)) = pfst (psnd z) ∧ rst (psnd (psnd z')) (sct T' Y' (pfst z)) = psnd (psnd z)) (hmk (empty_mem_FinSeq M) ⟨hk₀, h1⟩ ⟨hk₀', h2⟩) fun z hz => by
    obtain ⟨a, z', -, hz', rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨b, c, -, -, rfl⟩ := mem_prod.1 hz'
    obtain ⟨⟨ha, -⟩, ⟨hb, hbW⟩, hc, hcW⟩ := hm.1 hz
    obtain ⟨ξ, hξ, ⟨b', hb', hb'W⟩, c', hc', hc'W⟩ : ∃ ξ, ξ ∈ M ∧ (∃ b', StpM κ R Y T a b ξ b' ∧ opair (snoc a ξ) b' ∉ W) ∧ ∃ c', StpM κ R' Y' T' a c ξ c' ∧ opair (snoc a ξ) c' ∉ W' := by
      rcases exists_step_of_notMem hW ha hb hbW with ⟨hE, h3⟩ | ⟨hE, ξ, hξ, h3⟩ <;> rcases exists_step_of_notMem hW' ha hc hcW with ⟨hE', h4⟩ | ⟨hE', η, hη, h4⟩
      · exact ((mem_sdiff.1 hE').2 hE).elim
      · exact ⟨η, hη, h3 η hη, h4⟩
      · exact ⟨ξ, hξ, h3, h4 ξ hξ⟩
      · exact (hE' (mem_sdiff.2 ⟨(mem_FinSeq_dom ha).1, hE⟩)).elim
    refine ⟨_, hmk (snoc_mem_FinSeq ha hξ) ⟨hb'.1, hb'W⟩ ⟨hc'.1, hc'W⟩, ξ, hξ, ?_⟩
    simp only [pfst_opair, psnd_opair]
    exact ⟨trivial, hb'.2, hc'.2⟩
  -- the play and its maps
  have hfz : ∀ {m}, m ∈ (omega : V) → pfst (app f m) ∈ FinSeq M ∧ Sv (app f m) := fun hm' => by
    obtain ⟨h3, h4⟩ := (mem_sep).1 (hf.app_mem hm')
    obtain ⟨a, z', ha, -, h5⟩ := mem_prod.1 h3
    exact ⟨by rw [h5, pfst_opair]; exact ha, h4⟩
  have hfd : ∀ m, m ∈ (omega : V) → dom (pfst (app f m)) = m := fun m hm' => by
    refine omega_induction (P := fun m => dom (pfst (app f m)) = m) (by prove_def) (by rw [hf0, pfst_opair, dom_empty]) (fun m hm' ih => ?_) hm'
    obtain ⟨ξ, hξ, h3, -⟩ := hfs m hm'
    rw [h3, (isFunc_snoc (mem_FinSeq_dom (hfz hm').1).2 hξ).dom_eq, ih]
  obtain ⟨p, hp, h3, -⟩ := exists_glue (c := lam omega fun m => pfst (app f m)) (Y := M) fun m hm' => by
    obtain ⟨ξ, hξ, h3, -⟩ := hfs m hm'
    have h4 := (mem_FinSeq_dom (hfz hm').1).2
    rw [app_lam hm', app_lam (succ_mem_omega hm'), hfd m hm', hfd _ (succ_mem_omega hm')]
    rw [hfd m hm'] at h4
    exact ⟨hm', h4, rfl, by rw [h3, h4.rst_snoc hξ]⟩
  have hpf : ∀ m, m ∈ (omega : V) → pfst (app f m) = rst p m := fun m hm' => by
    have h4 := h3 m hm'
    rwa [app_lam hm', hfd m hm'] at h4
  have h4 : ∀ m, m ∈ (omega : V) → rst (pfst (psnd (app f (succ m)))) (sct T Y (rst p m)) = pfst (psnd (app f m)) ∧
      rst (psnd (psnd (app f (succ m)))) (sct T' Y' (rst p m)) = psnd (psnd (app f m)) := fun m hm' => by
    obtain ⟨ξ, hξ, -, h5⟩ := hfs m hm'
    rwa [hpf m hm'] at h5
  rcases hTT p hp with h5 | h5
  · exact notMem_projM_of_maps (K := fun m => pfst (psnd (app f m))) (by prove_def) hp (fun m hm' => by rw [← hpf m hm']; exact (hfz hm').2.1.1) (fun m hm' => (h4 m hm').1) h5
  · exact notMem_projM_of_maps (K := fun m => psnd (psnd (app f m))) (by prove_def) hp (fun m hm' => by rw [← hpf m hm']; exact (hfz hm').2.2.1) (fun m hm' => (h4 m hm').2) h5

end Survive

/-! ### Determinacy -/

section Det

variable {M E T T' Y Y' R R' κ l : V}

/-- **Games on small sets with a payoff given by trees.** Let `κ` be a partition cardinal that is an image of the reals. Let `T` and `T'` be trees on `M × Y` and `M × Y'`, where `M` injects into an
ordinal below `κ` and `Y`, `Y'` are well-ordered sets with fewer than `κ` finite sequences, such that `projM T' M Y'` is the complement of `projM T M Y`. Then the games on `M` with the payoff
`projM T M Y` are determined. -/
theorem AD.isDet_projM (h : AD V) (hd : DCon (Rl V)) (hκ : IsPC κ) (hI : IsImR κ) (hl : l ∈ κ) (hM : M ≼ᶜ l) (h0 : ∃ a, a ∈ M) (hR : IsWellOn R Y) (hR' : IsWellOn R' Y')
    (hY : SizeLt (FinSeq Y) κ) (hY' : SizeLt (FinSeq Y') κ) (hT : ∀ s t k, opair s t ∈ T → k ∈ (omega : V) → k ⊆ dom t → opair (rst s k) (rst t k) ∈ T)
    (hT' : ∀ s t k, opair s t ∈ T' → k ∈ (omega : V) → k ⊆ dom t → opair (rst s k) (rst t k) ∈ T') (hTT : projM T' M Y' = funcs omega M \ projM T M Y) (E : V) :
    IsDet M E (projM T M Y) := by
  obtain ⟨i, hi⟩ := hM
  have hsl := hκ.smallCard
  have hκO := hsl.isOrd
  have hωκ : omega ⊆ κ := hκO.1 _ hκ.2.1
  -- the positions form an image of the reals
  have hMI : IsImR M := by
    obtain ⟨a, ha⟩ := h0
    refine (hI.of_subset (T := repl M (app i)) (fun z hz => ?_) ⟨_, mem_repl_of_mem ha⟩).image (F := fun η => sUnion (sep M fun ξ => app i ξ = η)) (fun z hz => ?_) fun ξ hξ =>
      ⟨_, mem_repl_of_mem hξ, ?_⟩
    · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hz
      exact hκO.trans (hi.1.app_mem hξ) hl
    all_goals
      have h1 : ∀ ξ, ξ ∈ M → sUnion (sep M fun ξ' => app i ξ' = app i ξ) = ξ := fun ξ hξ => SetModel.ext fun z => mem_sUnion.trans
        ⟨fun ⟨ξ', hξ', hz⟩ => by rwa [hi.2 ξ' ξ ((mem_sep).1 hξ').1 hξ ((mem_sep).1 hξ').2] at hz, fun hz => ⟨ξ, (mem_sep).2 ⟨hξ, rfl⟩, hz⟩⟩
    · obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hz
      change sUnion _ ∈ M
      rwa [h1 ξ hξ]
    · exact h1 ξ hξ
  have hP : ∀ {Z : V}, SizeLt (FinSeq Z) κ → IsImR (power (prod (FinSeq Z) κ)) := fun ⟨α, hα, h1⟩ =>
    (h.isImR_power_prod hκO hωκ hI).power_of_leC (prod_leC (h1.trans (leC_of_subset (hκO.1 α hα))) (.refl κ))
  have hD := (hMI.FinSeq.prod ((hP hY).prod (hP hY'))).dcon hd
  -- the positions with ranks in the two auxiliary games
  obtain ⟨W, r, -, hW1, hW2⟩ := exists_inductive_set (posM M Y κ) (Φ := fun q X => EscStep M E κ R Y T q X) (by prove_def) fun q X X' hX hq => hq.mono hX
  obtain ⟨W', r', -, hW1', hW2'⟩ := exists_inductive_set (posM M Y' κ) (Φ := fun q X => EscStep M (omega \ E) κ R' Y' T' q X) (by prove_def) fun q X X' hX hq => hq.mono hX
  by_cases h1 : ∀ k, IncM κ R Y T ∅ k → opair ∅ k ∈ W
  · exact .inl (h.exists_wins_of_ranked hκ hI hl hi h0 hR hY hT hW1 h1)
  by_cases h2 : ∀ k, IncM κ R' Y' T' ∅ k → opair ∅ k ∈ W'
  · have h3 := h.exists_wins_of_ranked hκ hI hl hi h0 hR' hY' hT' hW1' h2
    rw [hTT] at h3
    exact .inr h3
  push Not at h1 h2
  refine (false_of_survive hD hW2 hW2' h1 h2 fun p hp => ?_).elim
  rw [hTT]
  by_cases h3 : p ∈ projM T M Y
  · exact .inl h3
  · exact .inr (mem_sdiff.2 ⟨mem_funcs.2 hp, h3⟩)

end Det

/-! ### Payoffs that are read off a real -/

/-- The function `f` sends the sequences `ω → M` to reals, and each digit of `f(p)` depends on finitely many elements of `p`. -/
def IsCtsM (M f : V) : Prop := IsFunc f (funcs omega M) (Rl V) ∧
  ∀ p k, p ∈ funcs omega M → k ∈ (omega : V) → ∃ m, m ∈ (omega : V) ∧ ∀ q, q ∈ funcs omega M → rst q m = rst p m → app (app f q) k = app (app f p) k

@[defn] protected theorem DP.isCtsM {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsCtsM (f c) (g c) := by unfold SetModel.IsCtsM; prove_def

/-- The function `f` sends the sequences `ω → M` to reals, and the first `k` elements of `p` determine the first `k` digits of `f(p)`. -/
def IsLipM (M f : V) : Prop := IsFunc f (funcs omega M) (Rl V) ∧
  ∀ p q k, p ∈ funcs omega M → q ∈ funcs omega M → k ∈ (omega : V) → rst p k = rst q k → rst (app f p) k = rst (app f q) k

@[defn] protected theorem DP.isLipM {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsLipM (f c) (g c) := by unfold SetModel.IsLipM; prove_def

section Uniform

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.sct (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => sct (f A c) (g A c) (h A c) := by unfold SetModel.sct; prove_up

@[defnu] protected theorem UP.isCtsM (hf : UT f) (hg : UT g) : UP fun A c => IsCtsM (f A c) (g A c) := by unfold SetModel.IsCtsM; prove_up

@[defnu] protected theorem UP.isLipM (hf : UT f) (hg : UT g) : UP fun A c => IsLipM (f A c) (g A c) := by unfold SetModel.IsLipM; prove_up

end Uniform

section Payoff

variable {M Y l f B γ θ : V}

theorem IsLipM.isCtsM (hf : IsLipM M f) : IsCtsM M f := ⟨hf.1, fun _ k hp hk => ⟨succ k, succ_mem_omega hk, fun _ hq h =>
  app_eq_of_rst (hf.1.app_mem hp) (hf.1.app_mem hq) hk (hf.2 _ _ _ hq hp (succ_mem_omega hk) h)⟩⟩

/-- **The payoff `{p : f(p) ∈ B}` for a Suslin set `B`** is the projection of a tree on `M × (ω × γ)`, for an infinite ordinal `γ` below `Θ`. -/
theorem IsSuslin.exists_tree_payoff (hB : IsSuslin B) (hθ : IsTheta θ) (hf : IsCtsM M f) : ∃ γ T, γ ∈ θ ∧ omega ⊆ γ ∧
    (∀ s t k, opair s t ∈ T → k ∈ (omega : V) → k ⊆ dom t → opair (rst s k) (rst t k) ∈ T) ∧ projM T M (prod omega γ) = sep (funcs omega M) fun p => app f p ∈ B := by
  obtain ⟨γ, T₀, hγ, hωγ, hT₀, rfl⟩ := hB.exists_tree_lt_theta hθ
  let D : V → V → Prop := fun s t => dom s = dom t ∧ opair (fsq t) (snq t) ∈ T₀ ∧ ∃ q, q ∈ funcs omega M ∧ rst q (dom t) = s ∧ rst (app f q) (dom t) = fsq t
  have hD : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => D (f c) (g c) := fun hf hg => by prove_def
  obtain ⟨T, hm⟩ : ∃ T, ∀ s t, opair s t ∈ T ↔ (s ∈ FinSeq M ∧ t ∈ FinSeq (prod omega γ)) ∧ D s t :=
    ⟨sep (prod (FinSeq M) (FinSeq (prod omega γ))) fun z => D (pfst z) (psnd z), fun s t => by rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]⟩
  refine ⟨γ, T, hγ, hωγ, fun s t k hst hk hkt => ?_, SetModel.ext fun p => ?_⟩
  · obtain ⟨⟨hs, ht⟩, h1, h2, q, hq, rfl, h4⟩ := (hm s t).1 hst
    have ht' := (mem_FinSeq_dom ht).2
    have hd := (ht'.rst hkt).dom_eq
    have hq' := mem_funcs.1 hq
    refine (hm _ _).2 ⟨⟨?_, mem_FinSeq.2 ⟨k, hk, ht'.rst hkt⟩⟩, ?_, ?_, q, hq, ?_, ?_⟩
    · rw [rst_rst hkt]; exact hq'.rst_mem_FinSeq hk
    · rw [rst_rst hkt, hd, (hq'.rst (mem_omega_subset hk)).dom_eq]
    · rw [← rst_fsq ht' hkt, ← rst_snq ht' hkt]; exact hT₀.2 _ _ k h2 hk
    · rw [hd, rst_rst hkt]
    · rw [hd, ← rst_fsq ht' hkt, ← h4, rst_rst hkt]
  · rw [mem_projM, mem_sep, mem_funcs]
    refine and_congr_right fun hp => ⟨fun ⟨y, hy, h1⟩ => ?_, fun h1 => ?_⟩
    · have hd : ∀ {k}, k ∈ (omega : V) → dom (rst y k) = k := fun hk => (hy.rst (mem_omega_subset hk)).dom_eq
      have hw := isFunc_fsq hy
      have h2 : app f p = fsq y := Rl_ext (hf.1.app_mem (mem_funcs.2 hp)) (mem_Rl.2 hw) fun k hk => by
        obtain ⟨m, hm', h2⟩ := hf.2 p k (mem_funcs.2 hp) hk
        obtain ⟨N, hN, hmN, hkN⟩ := exists_omega_max hm' hk
        obtain ⟨-, -, -, q, hq, h3, h4⟩ := (hm _ _).1 (h1 N hN)
        have hNω := mem_omega_subset hN
        rw [hd hN] at h3 h4
        rw [← rst_fsq hy hNω] at h4
        rw [← h2 q hq (by rw [← rst_rst hmN, h3, rst_rst hmN]), ← (mem_Rl.1 (hf.1.app_mem hq)).app_rst hNω hkN, h4, hw.app_rst hNω hkN]
      rw [h2]
      refine mem_proj.2 ⟨hw, snq y, isFunc_snq hy, fun k hk => ?_⟩
      have h3 := ((hm _ _).1 (h1 k hk)).2.2.1
      rwa [← rst_fsq hy (mem_omega_subset hk), ← rst_snq hy (mem_omega_subset hk)] at h3
    · obtain ⟨hw, b, hb, h2⟩ := mem_proj.1 h1
      obtain ⟨y, hy, h3, h4⟩ := exists_zip hw hb
      refine ⟨y, hy, fun k hk => (hm _ _).2 ⟨⟨hp.rst_mem_FinSeq hk, hy.rst_mem_FinSeq hk⟩, ?_, ?_, p, mem_funcs.2 hp, ?_⟩⟩
      · rw [(hp.rst (mem_omega_subset hk)).dom_eq, (hy.rst (mem_omega_subset hk)).dom_eq]
      · rw [← rst_fsq hy (mem_omega_subset hk), ← rst_snq hy (mem_omega_subset hk), h3, h4]; exact h2 k hk
      · rw [(hy.rst (mem_omega_subset hk)).dom_eq, ← rst_fsq hy (mem_omega_subset hk), h3]; exact ⟨rfl, rfl⟩

/-- A set that injects into an infinite ordinal has no more finite sequences than this ordinal. -/
theorem FinSeq_leC_of_leC (h : Y ≼ᶜ γ) (hγ : IsOrd γ) (hω : omega ⊆ γ) : FinSeq Y ≼ᶜ γ := by
  obtain ⟨j, hj, hinj⟩ := h
  have hF : ∀ {s i}, i ∈ dom s → app (lam (dom s) fun i => app j (app s i)) i = app j (app s i) := fun hi => app_lam hi
  refine (leC_of (y := FinSeq γ) (F := fun s => lam (dom s) fun i => app j (app s i)) (fun s hs => ?_) fun s t hs ht he => ?_).trans (FinSeq_leC_ord hγ hω)
  · obtain ⟨h1, h2⟩ := mem_FinSeq_dom hs
    exact mem_FinSeq.2 ⟨_, h1, (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hj.app_mem (h2.app_mem hi)⟩
  · have h1 := (mem_FinSeq_dom hs).2
    have h2 := (mem_FinSeq_dom ht).2
    have h3 : dom s = dom t := by
      have h4 := congrArg dom he
      rwa [(isFn_lam _).dom_eq, (isFn_lam _).dom_eq] at h4
    rw [← h3] at h2
    refine h1.ext h2 fun i hi => hinj _ _ (h1.app_mem hi) (h2.app_mem hi) ?_
    rw [← hF hi, he, hF (h3 ▸ hi)]

/-- **Determinacy of games on sets that inject into an ordinal below `Θ`** (Moschovakis, Woodin). Under AD and dependent choice for the reals, let `M` be a nonempty set that injects into an ordinal
`l ∈ Θ`, and let `f` send the sequences `ω → M` to reals, such that each digit of a value depends on finitely many elements of the sequence. If `B` is Suslin and co-Suslin, then the games on `M` with
the payoff `{p : f(p) ∈ B}` are determined. -/
theorem AD.isDet_of_scs (h : AD V) (hd : DCon (Rl V)) (hθ : IsTheta θ) (hl : l ∈ θ) (hM : M ≼ᶜ l) (h0 : ∃ a, a ∈ M) (hf : IsCtsM M f) (hB : SCS B) (E : V) :
    IsDet M E (sep (funcs omega M) fun p => app f p ∈ B) := by
  obtain ⟨γ, T, hγ, hω, hT, h1⟩ := hB.1.exists_tree_payoff hθ hf
  obtain ⟨γ', T', hγ', hω', hT', h1'⟩ := hB.2.exists_tree_payoff hθ hf
  obtain ⟨κ, hκθ, h2, hκ, -⟩ := h.exists_isPC hθ (hθ.isOrd.union_mem hl (hθ.isOrd.union_mem hγ hγ'))
  have hκO := hκ.smallCard.isOrd
  have h3 : ∀ {α}, α ∈ θ → α ⊆ l ∪ (γ ∪ γ') → α ∈ κ := fun hα h => (hθ.isOrd.mem hα).mem_of_subset_of_mem hκO h h2
  have hI : IsImR κ := hθ.isImR hκθ fun h4 => notMem_empty _ (h4 ▸ h2)
  have hS : ∀ {α}, α ∈ θ → omega ⊆ α → α ∈ κ → SizeLt (FinSeq (prod omega α)) κ := fun hα hωα hακ =>
    ⟨_, hακ, FinSeq_leC_of_leC ((prod_leC (leC_of_subset hωα) (.refl _)).trans (square_leC_ord (hθ.isOrd.mem hα) hωα)) (hθ.isOrd.mem hα) hωα⟩
  have hW : ∀ {α}, α ∈ θ → IsWellOn (lexR (memR omega) omega (memR α) α) (prod omega α) := fun hα => isWellOn_lexR (isWellOn_memR isOrd_omega) (isWellOn_memR (hθ.isOrd.mem hα))
  have hγκ := h3 hγ fun z hz => mem_union.2 (.inr (mem_union.2 (.inl hz)))
  have hγκ' := h3 hγ' fun z hz => mem_union.2 (.inr (mem_union.2 (.inr hz)))
  rw [← h1]
  refine h.isDet_projM hd hκ hI (h3 hl fun z hz => mem_union.2 (.inl hz)) hM h0 (hW hγ) (hW hγ') (hS hγ hω hγκ) (hS hγ' hω' hγκ') hT hT' (SetModel.ext fun p => ?_) E
  rw [h1, h1', mem_sdiff, mem_sep, mem_sep, mem_sdiff]
  exact ⟨fun ⟨hp, _, h4⟩ => ⟨hp, fun h5 => h4 h5.2⟩, fun ⟨hp, h4⟩ => ⟨hp, hf.1.app_mem hp, fun h5 => h4 ⟨hp, h5⟩⟩⟩

/-- **Ordinal determinacy**, for a payoff that is read off a real by a function each digit of whose values depends on finitely many moves. -/
theorem AD.ordinal_det (h : AD V) (hd : DCon (Rl V)) (hθ : IsTheta θ) (hl : l ∈ θ) (h0 : l ≠ ∅) (hf : IsCtsM l f) (hB : SCS B) :
    IsDet l evs (sep (funcs omega l) fun p => app f p ∈ B) := h.isDet_of_scs hd hθ hl (.refl l) (nonempty_iff.1 h0) hf hB evs

/-- **Ordinal determinacy**, for a payoff that is read off a real by a Lipschitz function. -/
theorem AD.ordinal_det_lip (h : AD V) (hd : DCon (Rl V)) (hθ : IsTheta θ) (hl : l ∈ θ) (h0 : l ≠ ∅) (hf : IsLipM l f) (hB : SCS B) :
    IsDet l evs (sep (funcs omega l) fun p => app f p ∈ B) := h.ordinal_det hd hθ hl h0 hf.isCtsM hB

end Payoff

end SetModel
