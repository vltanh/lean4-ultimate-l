module

public import UltimateL.Basic.Determinacy.MeasureCoding
public import UltimateL.Basic.UniversallyBaire.SuslinSets

/-!
# Trees on normed ordinals

* `IsSuslin.exists_tree_isImR`, `IsSuslin.exists_tree_lt_theta`: a Suslin set of reals is the projection of a tree on an infinite ordinal below `Θ`. The ordinals on the leftmost branches of a tree
  form an image of the reals, and the tree can be restricted to them.
* `TreeCd F`: the set `F` of reals codes a tree on an ordinal. One part of `F` is the strict prewellorder of a map `π` of the reals onto an infinite ordinal, one part gives the pairs of finite
  sequences of the tree in terms of `π`, and one part is the projection of the tree (`TreeCd.exists_tree`). Every Suslin set is the projection of a tree with such a code
  (`IsSuslin.exists_treeCd`).
* `ReflectsGood.exists_normed_tree`: let `𝒟` be a good class that reflects real formulas. If a real formula holds for some Suslin set, then it holds for the projection of a tree on a `𝒟`-normed
  ordinal, since `TreeCd` is given by a real formula.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 6.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Trees on ordinals below `Θ` -/

section Theta

variable {E θ : V}

/-- **A Suslin set is the projection of a tree on an infinite ordinal that is an image of the reals.** -/
theorem IsSuslin.exists_tree_isImR (hE : IsSuslin E) : ∃ κ T, IsOrd κ ∧ omega ⊆ κ ∧ IsImR κ ∧ IsTreeOn T κ ∧ E = proj T κ := by
  obtain ⟨T, α, hα, hT, rfl⟩ := hE
  by_cases h0 : ∃ x, x ∈ proj T α
  swap
  · refine ⟨omega, ∅, isOrd_omega, Subset.refl _, isImR_omega, ⟨fun z hz => (notMem_empty z hz).elim, fun s t n h _ => (notMem_empty _ h).elim⟩, SetModel.ext fun x =>
      ⟨fun hx => (h0 ⟨x, hx⟩).elim, fun hx => ?_⟩⟩
    obtain ⟨-, y, -, h⟩ := mem_proj.1 hx
    exact (notMem_empty _ (h ∅ empty_mem_omega)).elim
  -- the values of the leftmost branches
  let O : V := sep α fun ξ => ∃ x, x ∈ proj T α ∧ ∃ n, n ∈ (omega : V) ∧ ξ = app (lmb T α x) n
  have hOm : ∀ ξ, ξ ∈ O ↔ ξ ∈ α ∧ ∃ x, x ∈ proj T α ∧ ∃ n, n ∈ (omega : V) ∧ ξ = app (lmb T α x) n := fun ξ => mem_sep
  have hO : ∀ ξ, ξ ∈ O → IsOrd ξ := fun ξ hξ => hα.mem ((hOm ξ).1 hξ).1
  have hb : ∀ x, x ∈ proj T α → IsBranch T α x (lmb T α x) := fun x hx => (isLeftmost_lmb hα hx).1
  have hbO : ∀ x, x ∈ proj T α → ∀ n, n ∈ (omega : V) → app (lmb T α x) n ∈ O := fun x hx n hn => (hOm _).2 ⟨(hb x hx).1.app_mem hn, x, hx, n, hn, rfl⟩
  have hc : IsImR (col O O) := by
    obtain ⟨x, hx⟩ := h0
    refine (isImR_Rl.prod isImR_omega).of_cover ⟨_, col_mem_col (hbO x hx ∅ empty_mem_omega) (hbO x hx ∅ empty_mem_omega)⟩ (F := fun p => col O (app (lmb T α (pfst p)) (psnd p)))
      fun z hz => ?_
    obtain ⟨ξ, hξ, -, rfl⟩ := mem_col.1 hz
    obtain ⟨-, x, hx, n, hn, rfl⟩ := (hOm ξ).1 hξ
    exact ⟨opair x n, opair_mem_prod.2 ⟨mem_Rl.2 (mem_proj.1 hx).1, hn⟩, by rw [pfst_opair, psnd_opair]⟩
  obtain ⟨κ, hκ, hω, hI, hs⟩ : ∃ κ, IsOrd κ ∧ omega ⊆ κ ∧ IsImR κ ∧ col O O ⊆ κ := by
    have h1 := isOrd_otp hO
    rcases h1.trichotomy isOrd_omega with h | h | h
    · exact ⟨omega, isOrd_omega, Subset.refl _, isImR_omega, isOrd_omega.1 _ h⟩
    · exact ⟨omega, isOrd_omega, Subset.refl _, isImR_omega, h ▸ Subset.refl _⟩
    · exact ⟨_, h1, h1.1 _ h, hc, Subset.refl _⟩
  have hf : IsInj (lam O fun ξ => col O ξ) O κ := ⟨(isFn_lam _).isFunc fun ξ hξ => by rw [app_lam hξ]; exact hs _ (col_mem_col hξ hξ), fun ξ ξ' hξ hξ' h => by
    rw [app_lam hξ, app_lam hξ'] at h; exact (isExt_of_isOrd hO).col_inj hξ hξ' h⟩
  have hC : DP fun c : Fin 3 → V => (fun _ s t => opair s t ∈ T) (c 0) (c 1) (c 2) := by prove_def
  have hS : proj (iniTree O fun _ s t => opair s t ∈ T) O = proj T α := SetModel.ext fun x => by
    rw [mem_proj_iniTree_iff hC]
    constructor
    · rintro ⟨hx, y, hy, h1⟩
      refine mem_proj.2 ⟨hx, y, hy.isFn.isFunc fun k hk => ((hOm _).1 (hy.app_mem hk)).1, fun n hn => ?_⟩
      have h2 := hT.2 _ _ n (h1 n hn) hn
      have h3 : n ⊆ succ n := fun k hk => mem_succ.2 (.inl hk)
      rwa [rst_rst h3, rst_rst h3] at h2
    · exact fun hx => ⟨(mem_proj.1 hx).1, _, (hb x hx).1.isFn.isFunc fun n hn => hbO x hx n hn, fun k hk => (hb x hx).2 _ (succ_mem_omega hk)⟩
  have h1 : proj (ordTree _ (iniTree O fun _ s t => opair s t ∈ T) O κ) κ = _ := (EndEmb.id V).proj_ordTree (isTreeOn_iniTree hC) hf
  exact ⟨κ, _, hκ, hω, hI, isTreeOn_ordTree _ _ O κ, hS.symm.trans h1.symm⟩

/-- **A Suslin set is the projection of a tree on an infinite ordinal below `Θ`.** -/
theorem IsSuslin.exists_tree_lt_theta (hE : IsSuslin E) (hθ : IsTheta θ) : ∃ κ T, κ ∈ θ ∧ omega ⊆ κ ∧ IsTreeOn T κ ∧ E = proj T κ := by
  obtain ⟨κ, T, hκ, hω, hI, hT, h⟩ := hE.exists_tree_isImR
  exact ⟨κ, T, hθ.mem_of_isImR hκ hI, hω, hT, h⟩

end Theta

/-! ### Codes of trees -/

section Codes

variable {F E κ π T a b x y z : V}

/-- The relation `a ≺ b` of the code `F`. -/
def PtL (F a b : V) : Prop := mk (num 1) (jn a b) ∈ F

/-- The pair of `y ↾ (n + 1)` and the sequence of the images of the sections `0, …, n` of `z` is in the tree with the code `F`. -/
def PtT (F y m z : V) : Prop := mk (num 2) (jn y (jn (cstR m) z)) ∈ F

/-- The set of reals with the code `F`: the projection of the tree. -/
noncomputable def ptP (F : V) : V := sep (Rl V) fun y => mk (num 0) y ∈ F

/-- The set `F` of reals codes a tree on an infinite ordinal. The relation `≺` is the strict part of a prewellorder of the reals and has an infinite ascending sequence, the pairs of the tree depend
only on the classes of the sections, and `ptP F` is the projection of the tree. -/
def TreeCd (F : V) : Prop :=
  (∀ a, a ∈ Rl V → ¬ PtL F a a) ∧
    (∀ a, a ∈ Rl V → ∀ b, b ∈ Rl V → ∀ c, c ∈ Rl V → PtL F a b → PtL F b c → PtL F a c) ∧
      (∀ a, a ∈ Rl V → ∀ b, b ∈ Rl V → ∀ c, c ∈ Rl V → PtL F a b → PtL F a c ∨ PtL F c b) ∧
        (¬ ∃ z, z ∈ Rl V ∧ ∀ k, k ∈ (omega : V) → PtL F (sc z (succ k)) (sc z k)) ∧
          (∃ z, z ∈ Rl V ∧ ∀ k, k ∈ (omega : V) → PtL F (sc z k) (sc z (succ k))) ∧
            (∀ y, y ∈ Rl V → ∀ y', y' ∈ Rl V → ∀ z, z ∈ Rl V → ∀ z', z' ∈ Rl V → ∀ m, m ∈ (omega : V) →
              (∀ i, i ∈ (omega : V) → i ∈ succ m → app y i = app y' i ∧ ¬ PtL F (sc z i) (sc z' i) ∧ ¬ PtL F (sc z' i) (sc z i)) → PtT F y m z → PtT F y' m z') ∧
              ∀ y, y ∈ Rl V → (mk (num 0) y ∈ F ↔ ∃ z, z ∈ Rl V ∧ ∀ m, m ∈ (omega : V) → PtT F y m z)

@[defn] protected theorem DP.ptL {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => PtL (f c) (g c) (h c) := by unfold SetModel.PtL; prove_def

@[defn] protected theorem DP.ptT {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => PtT (f c) (g c) (h c) (k c) := by
  unfold SetModel.PtT; prove_def

@[defn] protected theorem DT.ptP {f : (Fin n → V) → V} (hf : DT f) : DT fun c => ptP (f c) := by unfold SetModel.ptP; prove_def

theorem mem_ptP : y ∈ ptP F ↔ y ∈ Rl V ∧ mk (num 0) y ∈ F := mem_sep

/-- One real formula says that `E` codes a tree whose projection satisfies `ψ`. -/
theorem UR.treeCd (ψ : RF 1) : UR fun A E (c : Fin 1 → A) => TreeCd E ∧ ψ.Real (ptP E) c := by
  refine UR.and (by unfold TreeCd PtL PtT; prove_ur) ?_
  obtain ⟨θ, h⟩ : UR fun A E (c : Fin 1 → A) => mk (num 0) (c 0) ∈ E := by prove_ur
  refine ⟨θ.subst (n := 0) Fin.elim0 ψ, fun A E c hc => (iff_of_eq (congrArg (ψ.Real · c) (SetModel.ext fun y => ?_))).trans (RF.real_subst _ ψ _ hc).symm⟩
  rw [mem_ptP, RF.mem_ext]
  refine and_congr_right fun hy => (h A E (Fin.snoc (c ∘ Fin.elim0) y) fun i => ?_)
  fin_cases i; exact hy

/-- Dependent choice for the reals gives countable choice for sets of reals. -/
theorem DCon.exists_real_seq (hD : DCon (Rl V)) {P : V → V → Prop} (h : ∀ k, k ∈ (omega : V) → ∃ y, y ∈ Rl V ∧ P k y)
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) : ∃ z, z ∈ Rl V ∧ ∀ k, k ∈ (omega : V) → P k (sc z k) := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hP hf hg
  have h1 : DCon (prod omega (Rl V)) := hD.image (g := lam (Rl V) fun w => opair (tg w) (odd w)) ((isFn_lam _).isFunc fun w hw => by
    rw [app_lam hw]; exact opair_mem_prod.2 ⟨tg_mem hw, odd_mem hw⟩) fun p hp => by
      obtain ⟨k, y, hk, hy, rfl⟩ := mem_prod.1 hp
      exact ⟨mk k y, mk_mem hk hy, by rw [app_lam (mk_mem hk hy), tg_mk hk hy, odd_mk hk hy]⟩
  obtain ⟨f, hf, h2⟩ := h1.exists_omega h
  obtain ⟨z, hz, h3⟩ := exists_sc hf
  exact ⟨z, hz, fun k hk => by rw [h3 k hk]; exact h2 k hk⟩

/-- **The tree with a given code.** -/
theorem TreeCd.exists_tree (hD : DCon (Rl V)) (h : TreeCd F) : ∃ κ π T, omega ⊆ κ ∧ IsNm (Rl V) π κ ∧
    (∀ a b, a ∈ Rl V → b ∈ Rl V → (app π a ∈ app π b ↔ PtL F a b)) ∧ IsTreeOn T κ ∧ proj T κ = ptP F := by
  obtain ⟨h1, h2, h3, h4, ⟨z₀, hz₀, h5⟩, h6, h7⟩ := h
  obtain ⟨π, κ, hπ, h8⟩ := exists_norm (X := Rl V) (R := fun a b => ¬ PtL F b a)
    (fun x y hx hy => or_iff_not_imp_left.2 fun h => fun h' => h1 x hx (h2 x hx y hy x hx h' (not_not.1 h)))
    (fun x y z hx hy hz hxy hyz hzx => (h3 z hz x hx y hy hzx).elim hyz hxy)
    fun B hB ⟨x, hx⟩ => by
      by_contra hcon
      push Not at hcon
      obtain ⟨f, hf, -, h9⟩ := (hD.sub hB).exists_seq (R := fun a b => PtL F b a) hx hcon
      obtain ⟨z, hz, h10⟩ := exists_sc (hf.isFn.isFunc fun k hk => hB _ (hf.app_mem hk))
      exact h4 ⟨z, hz, fun k hk => by rw [h10 k hk, h10 _ (succ_mem_omega hk)]; exact h9 k hk⟩
  have hL : ∀ a b, a ∈ Rl V → b ∈ Rl V → (app π a ∈ app π b ↔ PtL F a b) := fun a b ha hb => by rw [hπ.mem_iff ha hb, ← h8 b a hb ha, not_not]
  have hω : (omega : V) ⊆ κ := fun k hk => by
    have h9 : k ⊆ app π (sc z₀ k) := omega_induction (P := fun k => k ⊆ app π (sc z₀ k)) (by prove_def) (fun w hw => (notMem_empty w hw).elim) (fun k hk ih w hw => by
      have h10 := (hL _ _ (sc_mem hz₀ hk) (sc_mem hz₀ (succ_mem_omega hk))).2 (h5 k hk)
      have ho := hπ.isOrd_app (sc_mem hz₀ (succ_mem_omega hk))
      rcases mem_succ.1 hw with hw | rfl
      · exact ho.trans (ih w hw) h10
      · rcases ((isOrd_of_mem_omega hk).subset_iff (ho.mem h10)).1 ih with h11 | h11
        · exact ho.trans h11 h10
        · rwa [← h11] at h10) hk
    have h10 := hπ.2.1.app_mem (sc_mem hz₀ hk)
    rcases ((isOrd_of_mem_omega hk).subset_iff (hπ.1.mem h10)).1 h9 with h11 | h11
    · exact hπ.1.trans h11 h10
    · rwa [← h11] at h10
  let C : V → V → V → Prop := fun k s t => ∃ y, y ∈ Rl V ∧ ∃ z, z ∈ Rl V ∧ s = rst y (succ k) ∧ (∀ i, i ∈ succ k → app t i = app π (sc z i)) ∧ PtT F y k z
  have hC : DP fun c : Fin 3 → V => C (c 0) (c 1) (c 2) := by dsimp only [C]; prove_def
  refine ⟨κ, π, iniTree κ C, hω, hπ, hL, isTreeOn_iniTree hC, SetModel.ext fun x => ?_⟩
  rw [mem_proj_iniTree_iff hC, mem_ptP, mem_Rl]
  refine and_congr_right fun hx => ?_
  have hs : ∀ {k}, k ∈ (omega : V) → succ k ⊆ omega := fun hk => mem_omega_subset (succ_mem_omega hk)
  rw [h7 x (mem_Rl.2 hx)]
  constructor
  · rintro ⟨g, hg, h9⟩
    obtain ⟨z, hz, h10⟩ := hD.exists_real_seq (P := fun i a => app π a = app g i) fun i hi => hπ.2.2 _ (hg.app_mem hi)
    refine ⟨z, hz, fun m hm => ?_⟩
    obtain ⟨y, hy, z', hz', h11, h12, h13⟩ := h9 m hm
    refine h6 y hy x (mem_Rl.2 hx) z' hz' z hz m hm (fun i hi him => ?_) h13
    have h14 : app π (sc z' i) = app π (sc z i) := by rw [← h12 i him, hg.app_rst (hs hm) him, h10 i hi]
    refine ⟨by rw [← (mem_Rl.1 hy).app_rst (hs hm) him, ← h11, hx.app_rst (hs hm) him], fun h => ?_, fun h => ?_⟩
    · exact mem_irrefl _ (h14 ▸ (hL _ _ (sc_mem hz' hi) (sc_mem hz hi)).2 h)
    · exact mem_irrefl _ (h14 ▸ (hL _ _ (sc_mem hz hi) (sc_mem hz' hi)).2 h)
  · rintro ⟨z, hz, h9⟩
    have hg : IsFunc (lam omega fun i => app π (sc z i)) omega κ := (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hπ.2.1.app_mem (sc_mem hz hi)
    exact ⟨_, hg, fun k hk => ⟨x, mem_Rl.2 hx, z, hz, rfl, fun i hi => by rw [hg.app_rst (hs hk) hi, app_lam (hs hk i hi)], h9 k hk⟩⟩

/-- **Every Suslin set is the projection of a tree with a code.** -/
theorem IsSuslin.exists_treeCd (hD : DCon (Rl V)) (hE : IsSuslin E) : ∃ F, F ⊆ Rl V ∧ TreeCd F ∧ ptP F = E := by
  obtain ⟨κ, T, hκ, hω, hI, hT, rfl⟩ := hE.exists_tree_isImR
  obtain ⟨π, hπ⟩ := (isImR_iff_exists_isNm hκ).1 hI
  let F : V := sep (Rl V) fun w => (tg w = num 0 ∧ odd w ∈ proj T κ) ∨ (tg w = num 1 ∧ app π (evn (odd w)) ∈ app π (odd (odd w))) ∨
    (tg w = num 2 ∧ opair (rst (evn (odd w)) (succ (tg (evn (odd (odd w)))))) (lam (succ (tg (evn (odd (odd w))))) fun i => app π (sc (odd (odd (odd w))) i)) ∈ T)
  have hF : ∀ w, w ∈ F ↔ w ∈ Rl V ∧ ((tg w = num 0 ∧ odd w ∈ proj T κ) ∨ (tg w = num 1 ∧ app π (evn (odd w)) ∈ app π (odd (odd w))) ∨
    (tg w = num 2 ∧ opair (rst (evn (odd w)) (succ (tg (evn (odd (odd w)))))) (lam (succ (tg (evn (odd (odd w))))) fun i => app π (sc (odd (odd (odd w))) i)) ∈ T)) :=
    fun w => mem_sep
  have hN := fun k : ℕ => num_mem_omega (V := V) k
  have hF0 : ∀ y, y ∈ Rl V → (mk (num 0) y ∈ F ↔ y ∈ proj T κ) := fun y hy => by
    rw [hF, and_iff_right (mk_mem (hN 0) hy), tg_mk (hN 0) hy, odd_mk (hN 0) hy]; simp [num_eq_iff]
  have hF1 : ∀ a b, a ∈ Rl V → b ∈ Rl V → (PtL F a b ↔ app π a ∈ app π b) := fun a b ha hb => by
    have h1 := jn_mem ha hb
    rw [PtL, hF, and_iff_right (mk_mem (hN 1) h1), tg_mk (hN 1) h1, odd_mk (hN 1) h1, evn_jn ha hb, odd_jn ha hb]; simp [num_eq_iff]
  have hF2 : ∀ y m z, y ∈ Rl V → m ∈ (omega : V) → z ∈ Rl V →
      (PtT F y m z ↔ opair (rst y (succ m)) (lam (succ m) fun i => app π (sc z i)) ∈ T) := fun y m z hy hm hz => by
    have h1 := jn_mem (cstR_mem hm) hz
    have h2 := jn_mem hy h1
    rw [PtT, hF, and_iff_right (mk_mem (hN 2) h2), tg_mk (hN 2) h2, odd_mk (hN 2) h2, evn_jn hy h1, odd_jn hy h1, evn_jn (cstR_mem hm) hz, odd_jn (cstR_mem hm) hz,
      show tg (cstR m) = m from app_cstR empty_mem_omega]
    simp [num_eq_iff]
  have ho : ∀ {a}, a ∈ Rl V → IsOrd (app π a) := fun ha => hπ.isOrd_app ha
  have hs : ∀ {k}, k ∈ (omega : V) → succ k ⊆ omega := fun hk => mem_omega_subset (succ_mem_omega hk)
  refine ⟨F, fun w hw => ((hF w).1 hw).1, ⟨fun a ha => ?_, fun a ha b hb c hc h1 h2 => ?_, fun a ha b hb c hc h1 => ?_, fun ⟨z, hz, h1⟩ => ?_, ?_,
    fun y hy y' hy' z hz z' hz' m hm h1 h2 => ?_, fun y hy => ?_⟩, SetModel.ext fun y => ?_⟩
  · rw [hF1 a a ha ha]; exact mem_irrefl _
  · rw [hF1 _ _ ha hb] at h1; rw [hF1 _ _ hb hc] at h2; rw [hF1 _ _ ha hc]
    exact (ho hc).trans h1 h2
  · rw [hF1 _ _ ha hb] at h1; rw [hF1 _ _ ha hc, hF1 _ _ hc hb]
    rcases (ho ha).trichotomy (ho hc) with h | h | h
    · exact .inl h
    · exact .inr (h ▸ h1)
    · exact .inr ((ho hb).trans h h1)
  · refine not_descending (c := π) (f := lam omega fun k => sc z k) fun k hk => ?_
    rw [app_lam hk, app_lam (succ_mem_omega hk)]
    exact (hF1 _ _ (sc_mem hz (succ_mem_omega hk)) (sc_mem hz hk)).1 (h1 k hk)
  · obtain ⟨z, hz, h1⟩ := hD.exists_real_seq (P := fun k a => app π a = k) fun k hk => hπ.2.2 k (hω k hk)
    exact ⟨z, hz, fun k hk => (hF1 _ _ (sc_mem hz hk) (sc_mem hz (succ_mem_omega hk))).2 (by rw [h1 k hk, h1 _ (succ_mem_omega hk)]; exact mem_succ.2 (.inr rfl))⟩
  · rw [hF2 y m z hy hm hz] at h2
    rw [hF2 y' m z' hy' hm hz']
    have h3 : rst y' (succ m) = rst y (succ m) := ((mem_Rl.1 hy').rst (hs hm)).ext ((mem_Rl.1 hy).rst (hs hm)) fun i hi => by
      rw [(mem_Rl.1 hy').app_rst (hs hm) hi, (mem_Rl.1 hy).app_rst (hs hm) hi, (h1 i (hs hm i hi) hi).1]
    have h4 : lam (succ m) (fun i => app π (sc z' i)) = lam (succ m) fun i => app π (sc z i) := lam_congr fun i hi => by
      have h5 := hs hm i hi
      obtain ⟨-, h6, h7⟩ := h1 i h5 hi
      rw [hF1 _ _ (sc_mem hz h5) (sc_mem hz' h5)] at h6
      rw [hF1 _ _ (sc_mem hz' h5) (sc_mem hz h5)] at h7
      exact (((ho (sc_mem hz' h5)).trichotomy (ho (sc_mem hz h5))).resolve_left h7).resolve_right h6
    rwa [h3, h4]
  · rw [hF0 y hy, mem_proj, and_iff_right (mem_Rl.1 hy)]
    constructor
    · rintro ⟨g, hg, h1⟩
      obtain ⟨z, hz, h2⟩ := hD.exists_real_seq (P := fun i a => app π a = app g i) fun i hi => hπ.2.2 _ (hg.app_mem hi)
      refine ⟨z, hz, fun m hm => (hF2 y m z hy hm hz).2 ?_⟩
      rw [show lam (succ m) (fun i => app π (sc z i)) = rst g (succ m) from (isFn_lam _).isFunc (fun i hi => by
        rw [app_lam hi, h2 i (hs hm i hi)]; exact hg.app_mem (hs hm i hi)) |>.ext (hg.rst (hs hm)) fun i hi => by rw [app_lam hi, hg.app_rst (hs hm) hi, h2 i (hs hm i hi)]]
      exact h1 _ (succ_mem_omega hm)
    · rintro ⟨z, hz, h1⟩
      have hg : IsFunc (lam omega fun i => app π (sc z i)) omega κ := (isFn_lam _).isFunc fun i hi => by rw [app_lam hi]; exact hπ.2.1.app_mem (sc_mem hz hi)
      refine ⟨_, hg, fun m hm => ?_⟩
      have h2 := (hF2 y m z hy hm hz).1 (h1 m hm)
      rw [show lam (succ m) (fun i => app π (sc z i)) = rst (lam omega fun i => app π (sc z i)) (succ m) from (isFn_lam _).isFunc (fun i hi => by
        rw [app_lam hi]; exact hπ.2.1.app_mem (sc_mem hz (hs hm i hi))) |>.ext (hg.rst (hs hm)) fun i hi => by rw [app_lam hi, hg.app_rst (hs hm) hi, app_lam (hs hm i hi)]] at h2
      have h3 := hT.2 _ _ m h2 hm
      have h4 : m ⊆ succ m := fun k hk => mem_succ.2 (.inl hk)
      rwa [rst_rst h4, rst_rst h4] at h3
  · rw [mem_ptP]
    exact ⟨fun ⟨hy, h1⟩ => (hF0 y hy).1 h1, fun h1 => ⟨mem_Rl.2 (mem_proj.1 h1).1, (hF0 y (mem_Rl.2 (mem_proj.1 h1).1)).2 h1⟩⟩

end Codes

/-- **Trees on normed ordinals.** Let `𝒟` be a good class that reflects real formulas, and assume dependent choice for the reals. If the real formula `ψ` holds at `x` for some Suslin set, then it
holds at `x` for the projection of a tree on a `𝒟`-normed ordinal. -/
theorem ReflectsGood.exists_normed_tree {𝒟 : V → Prop} (hr : ReflectsGood 𝒟) (h𝒟 : IsGood 𝒟) (hD : DCon (Rl V)) {ψ : RF 1} {x E : V} (hx : x ∈ Rl V) (hE : IsSuslin E)
    (h : ψ.Real E ![x]) : ∃ κ T, IsNormed 𝒟 κ ∧ IsTreeOn T κ ∧ ψ.Real (proj T κ) ![x] := by
  obtain ⟨φ, h1⟩ := UR.treeCd.{u} ψ
  have h2 := fun F : V => h1 ⟨V⟩ F ![x] fun i => by fin_cases i; exact hx
  obtain ⟨F₀, hF₀, h3, rfl⟩ := hE.exists_treeCd hD
  obtain ⟨F, hF, h4⟩ := hr φ x hx ⟨F₀, hF₀, (h2 F₀).1 ⟨h3, h⟩⟩
  obtain ⟨h5, h6⟩ := (h2 F).2 h4
  obtain ⟨κ, π, T, hω, hπ, hL, hT, h7⟩ := h5.exists_tree hD
  refine ⟨κ, T, ⟨hω, π, hπ, ?_⟩, hT, h7 ▸ h6⟩
  refine Eq.mp (congrArg 𝒟 (SetModel.ext fun w => ?_)) (h𝒟.pre _ _ hF (isCts_mk (num_mem_omega 1)))
  rw [mem_pre, mem_sep]
  refine and_congr_right fun hw => ?_
  rw [app_lam hw, hL _ _ (evn_mem hw) (odd_mem hw), PtL, jn_evn_odd hw]

end SetModel
