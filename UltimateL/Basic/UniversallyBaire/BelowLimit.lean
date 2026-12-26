module

public import UltimateL.Basic.Reflection.CompareTrees
public import UltimateL.Basic.StationaryTower.HullPair
public import UltimateL.Basic.UniversallyBaire.HomogeneousTrees

/-!
# Real quantifiers below a limit of Woodin cardinals

Let `l` be the supremum of an increasing sequence of Woodin cardinals below an inaccessible cardinal `μ`, and let `S₀`, `S₁` be trees on `ω × α`, `α < μ`, whose projections complement each
other in all extensions by posets in `V_l`. Then the set of the reals `y` with `jn y z ∈ p[S₀]` for some real `z` is the projection of a tree that has a complementing tree for the same
posets (`exists_complTree_real`).

The first tree is the tree for a real quantifier (`exOrd`), and it has this projection in every outer model. The second tree exists if the sets missed by the first tree are not stationary
(`exists_complTree_sup`). If they are stationary, then they form a condition of the countable tower at one of the Woodin cardinals, and there is a hull pair whose first submodel `X` has a
missed trace (`exists_hullPair`). So the collapse of the second submodel `Y` has a real `y` in the projection of the image of the first tree that is not in the projection of its collapse.
The real `z` that belongs to `y` is in the collapse of `Y`, where the image of `S₀` has the same reals as the collapse of `S₀`, a contradiction (`HullPair.tr_notMem_missP`).

The argument takes place in the model `V_μ`. All posets in `V_l`, their filters and the reals of their extensions are the same for `V_μ` and for the universe (`Generic.exists_push`,
`Generic.exists_eq_pull`). `CmBelow l S₀ S₁ α` expresses by one formula in all models that the projections of `S₀` and `S₁` complement each other in the extensions by the posets in `V_l`.

## References

* J. R. Steel, *The derived model theorem*, Sections 4 and 6.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Extensions of a model that contains all the subsets of its elements -/

section Full

variable {A V : Type u} [L.Structure A] [L.Structure V] [IsZF A] [IsZF V] {e : EndEmb A V} (he : e.Full) {ℙ : ForcingNotion A}

include he

/-- A filter that is generic over a model `A` with `P(x) ⊆ A` for all `x ∈ A` is generic over the larger model. -/
theorem Generic.exists_push (k : Generic ℙ) : ∃ (K : Generic (e.mapF ℙ)) (E : EndEmb k.Ext K.Ext), ∀ x, E (k.chkEmb x) = K.chkEmb (e x) := by
  let K : Generic (e.mapF ℙ) := {
    carrier := {p | ∃ q, q ∈ k ∧ p = e q}
    mem_P := by rintro p ⟨q, hq, rfl⟩; exact e.mem_iff.2 (k.mem_P hq)
    up := by
      rintro p r ⟨q, hq, rfl⟩ h
      obtain ⟨r, -, rfl⟩ := e.mem_map.1 (show r ∈ e ℙ.P from h.2.1)
      exact ⟨r, k.up hq (e.le_iff.1 h), rfl⟩
    dir := by
      rintro p r ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩
      obtain ⟨r, hr, h1, h2⟩ := k.dir hq hq'
      exact ⟨e r, ⟨r, hr, rfl⟩, e.le_iff.2 h1, e.le_iff.2 h2⟩
    meets := fun D hD => by
      obtain ⟨D', hD'⟩ := he (w := ℙ.P) (u := D ∩ e ℙ.P) fun z hz => (mem_inter.1 hz).2
      have hm : ∀ {d}, d ∈ D' ↔ e d ∈ D ∧ d ∈ ℙ.P := fun {d} => by rw [← e.mem_iff, ← hD', mem_inter, e.mem_iff]
      obtain ⟨d, hd, h⟩ := k.meets D' fun p hp => by
        obtain ⟨d, hd, h⟩ := hD (e p) (e.mem_iff.2 hp)
        obtain ⟨d, hd', rfl⟩ := e.mem_map.1 (show d ∈ e ℙ.P from h.1)
        exact ⟨d, hm.2 ⟨hd, hd'⟩, e.le_iff.1 h⟩
      exact ⟨e d, (hm.1 hd).1, d, h, rfl⟩ }
  have hK : ∀ q, (K.chkEmb.comp e) q ∈ K.gen ↔ q ∈ k := fun q => by
    rw [EndEmb.comp_apply]
    exact (K.chk_mem_gen (p := e q)).trans ⟨fun ⟨q', h, h'⟩ => e.eq_iff.1 h' ▸ h, fun h => ⟨q, h, rfl⟩⟩
  exact ⟨K, Generic.evEmb (K.chkEmb.comp e) hK, fun x => Generic.evEmb_chk (K.chkEmb.comp e) hK x⟩

/-- A subset of a set of `A` that is in the extension of the larger model is in the extension of `A`. -/
theorem Generic.exists_eq_pull (K : Generic (e.mapF ℙ)) {E : EndEmb (K.pull e).Ext K.Ext} (hE : ∀ x, E ((K.pull e).chkEmb x) = K.chkEmb (e x)) {a : A} {x : K.Ext}
    (hx : x ⊆ K.chkEmb (e a)) : ∃ y, x = E y := by
  obtain ⟨Q, hQ, hQ'⟩ := K.exists_decides_mem x
  have hQd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  obtain ⟨t, ht⟩ := he (w := prod a ℙ.P) (u := sep (e (prod a ℙ.P)) fun w => Q (psnd w) (pfst w)) fun z hz => ((mem_sep).1 hz).1
  have htm : ∀ w q, opair w q ∈ t ↔ (w ∈ a ∧ q ∈ ℙ.P) ∧ Q (e q) (e w) := fun w q => by
    rw [← e.mem_iff, ← ht, mem_sep, e.mem_iff, opair_mem_prod, e.map_opair, pfst_opair, psnd_opair]
  refine ⟨(K.pull e).sel t, (E.eq_of fun u => ?_).symm⟩
  constructor
  · intro hu
    obtain ⟨w, hw, rfl⟩ := K.chkEmb.mem_map.1 (hx u hu)
    obtain ⟨w, hwa, rfl⟩ := e.mem_map.1 hw
    obtain ⟨p, hp, h1⟩ := (hQ' _).2 hu
    obtain ⟨q, hq, rfl⟩ := e.mem_map.1 (show p ∈ e ℙ.P from K.mem_P hp)
    exact ⟨_, (Generic.mem_sel _).2 ⟨w, q, (htm w q).2 ⟨⟨hwa, hq⟩, h1⟩, hp, rfl⟩, (hE w).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, q, h1, hq, rfl⟩ := (Generic.mem_sel _).1 hy
    have h2 := (hQ' (e w)).1 ⟨e q, hq, ((htm w q).1 h1).2⟩
    rw [← hE] at h2
    exact h2

end Full

/-! ### Complementing trees for the small posets, by one formula -/

theorem UP.compl_proj : UP.{u} fun A (c : Fin 3 → _) => proj (c 0) (c 2) = Rl A \ proj (c 1) (c 2) := by prove_up

/-- A formula that says that the projections of two trees complement each other. -/
noncomputable def cmF : L.BoundedFormula Empty 3 := UP.compl_proj.{u}.choose

section Compl

variable {V : Type u} [L.Structure V] [IsZF V] {P R S₀ S₁ α l p : V}

/-- The condition `p` forces that the projections of `S₀` and `S₁` complement each other. -/
def CmP (P R S₀ S₁ α p : V) : Prop := Forces P R cmF.{u} p ![chk S₀, chk S₁, chk α]

@[defnu] protected theorem UP.cmP {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅)
    (h₆ : UT f₆) : UP fun A c => CmP (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  refine (UP.forces cmF.{u} (v := ![fun A c => chk (f₃ A c), fun A c => chk (f₄ A c), fun A c => chk (f₅ A c)]) h₁ h₂ h₆ ?_).congr
    fun A c => iff_of_eq (congrArg (Forces (f₁ A c) (f₂ A c) cmF.{u} (f₆ A c)) ?_)
  · intro i; fin_cases i
    · exact h₃.chk
    · exact h₄.chk
    · exact h₅.chk
  · ext i; fin_cases i <;> rfl

/-- The truth lemma for `CmP`. -/
theorem compl_proj_iff {ℙ : ForcingNotion V} (G : Generic ℙ) :
    proj (G.chkEmb S₀) (G.chkEmb α) = Rl G.Ext \ proj (G.chkEmb S₁) (G.chkEmb α) ↔ ∃ p, p ∈ G ∧ CmP ℙ.P ℙ.R S₀ S₁ α p := by
  have h1 := G.realize_iff cmF.{u} ![chk S₀, chk S₁, chk α]
  rw [show (fun j => G.val ((![chk S₀, chk S₁, chk α] : Fin 3 → V) j)) = ![G.chkEmb S₀, G.chkEmb S₁, G.chkEmb α] from by funext j; fin_cases j <;> rfl] at h1
  exact (UP.compl_proj.{u}.choose_spec ⟨G.Ext⟩ ![G.chkEmb S₀, G.chkEmb S₁, G.chkEmb α]).trans h1

/-- All posets in `V_l` force that the projections of `S₀` and `S₁` complement each other. -/
def CmBelow (l S₀ S₁ α : V) : Prop := ∀ P, P ∈ Vs l → ∀ R, R ∈ Vs l → IsPoset P R → ∀ p, p ∈ P → CmP P R S₀ S₁ α p

theorem UP.cmBelow : UP.{u} fun _ (c : Fin 4 → _) => CmBelow (c 0) (c 1) (c 2) (c 3) := by unfold CmBelow; prove_up

theorem cmBelow_iff [Countable V] : CmBelow l S₀ S₁ α ↔ ∀ ℙ : ForcingNotion V, ℙ.P ∈ Vs l → ℙ.R ∈ Vs l → ∀ G : Generic ℙ,
    proj (G.chkEmb S₀) (G.chkEmb α) = Rl G.Ext \ proj (G.chkEmb S₁) (G.chkEmb α) := by
  refine ⟨fun h ℙ hP hR G => ?_, fun h P hP R hR hPR p hp => Forces.of_dense hPR hp fun q hq => ?_⟩
  · obtain ⟨p, hp⟩ := G.exists_mem
    exact (compl_proj_iff G).2 ⟨p, hp, h _ hP _ hR ℙ.isPoset p (G.mem_P hp)⟩
  · obtain ⟨G, hG⟩ := exists_generic ⟨P, R, hPR⟩ hq.1
    obtain ⟨r, hr, h1⟩ := (compl_proj_iff G).1 (h ⟨P, R, hPR⟩ hP hR G)
    obtain ⟨s, -, h2, h3⟩ := G.dir hG hr
    exact ⟨s, h2, Forces.mono hPR h1 h3⟩

end Compl

/-! ### Trees in a submodel -/

theorem EndEmb.isTreeOn_iff {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {T Y : W} : IsTreeOn (e T) (e Y) ↔ IsTreeOn T Y := by
  refine ⟨fun h => ⟨fun z hz => ?_, fun s t n h1 hn => ?_⟩, e.isTreeOn⟩
  · obtain ⟨n, hn, s, t, hs, ht, h1⟩ := h.1 _ (e.mem_iff.2 hz)
    obtain ⟨s, t, rfl, rfl, rfl⟩ := e.opair_eq h1
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    exact ⟨n, hn', s, t, e.isFunc_iff.1 (by rwa [e.map_omega]), e.isFunc_iff.1 ht, rfl⟩
  · have h2 := h.2 (e s) (e t) (e n) (by rw [← e.map_opair]; exact e.mem_iff.2 h1) (e.mem_omega_iff.2 hn)
    rwa [← e.map_rst, ← e.map_rst, ← e.map_opair, e.mem_iff] at h2

/-- If the projections of two trees on ordinals complement each other in an outer model, then they do in the smaller model. -/
theorem EndEmb.compl_proj {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {S T α : W} (hα : IsOrd α) (hS : IsTreeOn S α) (hT : IsTreeOn T α)
    (h : proj (e S) (e α) = Rl U \ proj (e T) (e α)) : proj S α = Rl W \ proj T α := ext fun x => by
  rw [← e.mem_proj_iff_of_ord hS (.of_ord hα), h, mem_sdiff, mem_sdiff, e.mem_proj_iff_of_ord hT (.of_ord hα), e.mem_Rl_iff]

/-- A tree on `ω × Y`, with `Y ∈ V_μ`, belongs to `V_μ`. -/
theorem IsTreeOn.mem_Vs {V : Type u} [L.Structure V] [IsZF V] {T Y μ : V} (hT : IsTreeOn T Y) (hμ : IsLim μ) (hω : omega ∈ μ) (hY : Y ∈ Vs μ) : T ∈ Vs μ := by
  have hω' := ord_mem_Vs hμ hω
  refine isTrans_mem_Vs hμ (fun z hz => ?_) (prod_mem_Vs hμ (power_mem_Vs hμ (prod_mem_Vs hμ hω' hω')) (power_mem_Vs hμ (prod_mem_Vs hμ hω' hY)))
  obtain ⟨n, hn, s, t, hs, ht, rfl⟩ := hT.1 z hz
  have h1 : ∀ {r X}, IsFunc r n X → r ∈ power (prod (omega : V) X) := fun {r X} hr => mem_power.2 fun w hw => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hr.1 w hw)
    exact opair_mem_prod.2 ⟨mem_omega_subset hn a ha, hb⟩
  exact opair_mem_prod.2 ⟨h1 hs, h1 ht⟩

/-! ### The tree for a real quantifier -/

section ExTree

/-- The tree for a real quantifier on a tree on `ω × Y`, moved to `ω × κ` along an injection `f` of `ω × Y` into `κ`. -/
noncomputable def exOrd {V : Type u} [L.Structure V] [IsZF V] (f T Y κ : V) : V := ordTree f (exTree T Y) (prod omega Y) κ

@[defnu] protected theorem UT.exOrd {n : ℕ} {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => exOrd (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold SetModel.exOrd ordTree exTree imgTree iniTree fsq snq; prove_up

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) {f T Y κ : W}

theorem isTreeOn_exOrd (f T Y κ : W) : IsTreeOn (exOrd f T Y κ) κ := isTreeOn_ordTree _ _ _ _

/-- In every outer model, `y` is in the projection of `exOrd f T Y κ` if and only if `jn y z` is in the projection of `T` for some real `z`. -/
theorem EndEmb.mem_proj_exOrd (hT : IsTreeOn T Y) (hf : IsInj f (prod omega Y) κ) {y : U} :
    y ∈ proj (e (exOrd f T Y κ)) (e κ) ↔ y ∈ Rl U ∧ ∃ z, z ∈ Rl U ∧ jn y z ∈ proj (e T) (e Y) := by
  rw [exOrd, e.proj_ordTree (isTreeOn_exTree T Y) hf, e.mem_proj_exTree hT]

end ExTree

/-! ### Hull pairs and the tree for a real quantifier -/

/-- **The trace of `X` is not missed.** Let `S₀` and `S₁` be trees of `X` whose projections complement each other, also in the extensions by the posets below `l`. Then the trace of `X` on
`V_{ρ+1}`, `ρ < l`, is not missed by the tree for the real quantifier on `S₀`. -/
theorem HullPair.tr_notMem_missP {A V : Type u} [L.Structure A] [L.Structure V] [IsZF A] [IsZF V] [Countable A] {i : EndEmb A V} {δ l : A} (P : HullPair i δ l)
    (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) {S₀ S₁ α f κ ρ : A} (hS₀X : S₀ ∈ P.X) (hS₁X : S₁ ∈ P.X) (hαX : α ∈ P.X) (hfX : f ∈ P.X) (hκX : κ ∈ P.X) (hρX : ρ ∈ P.X) (hα : IsOrd α) (hS₀ : IsTreeOn S₀ α)
    (hS₁ : IsTreeOn S₁ α) (hc : proj S₁ α = Rl A \ proj S₀ α) (hC : CmBelow l S₀ S₁ α) (hf : IsInj f (prod omega α) κ) (hκ : IsOrd κ) (hρ : IsLim ρ) (hρl : ρ ∈ l) :
    P.tr (Vs (succ ρ)) ∉ missP (exOrd f S₀ α κ) κ ρ := fun h => by
  lift S₀ to P.X using hS₀X
  lift S₁ to P.X using hS₁X
  lift α to P.X using hαX
  lift f to P.X using hfX
  lift κ to P.X using hκX
  lift ρ to P.X using hρX
  let j := Sub.inc P.X
  -- the properties of the trees in `X`
  have hα' : IsOrd α := (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) j ![α]).1 hα
  have hκ' : IsOrd κ := (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) j ![κ]).1 hκ
  have hρ' : IsLim ρ := (UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) j ![ρ]).1 hρ
  have hS₀' : IsTreeOn S₀ α := (UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) j ![S₀, α]).1 hS₀
  have hS₁' : IsTreeOn S₁ α := (UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) j ![S₁, α]).1 hS₁
  have hc' : proj S₁ α = Rl P.X \ proj S₀ α := (UP.map_iff (P := fun A c => proj (c 0) (c 2) = Rl A \ proj (c 1) (c 2)) (by prove_up) j ![S₁, S₀, α]).1 hc
  have hf' : IsInj f (prod omega α) κ := (UP.map_iff (P := fun _ c => IsInj (c 0) (prod omega (c 1)) (c 2)) (by prove_up) j ![f, α, κ]).1 hf
  have hC' : CmBelow P.lX S₀ S₁ α := (UP.map_iff UP.cmBelow j ![P.lX, S₀, S₁, α]).1 hC
  have hcm : ∀ ℚ : ForcingNotion P.X, ℚ.P ∈ Vs P.lX → ℚ.R ∈ Vs P.lX → IsCompl ℚ (proj S₀ α) S₀ S₁ α := fun ℚ hP hR => ⟨hα', hS₀', hS₁', rfl, hc', cmBelow_iff.1 hC' ℚ hP hR⟩
  -- a new real of the collapse of `Y`
  have hT : ((exOrd f S₀ α κ : P.X) : A) = exOrd (f : A) S₀ α κ := UT.map_eq (f := fun _ c => exOrd (c 0) (c 1) (c 2) (c 3)) (by prove_up) j ![f, S₀, α, κ]
  rw [← hT] at h
  obtain ⟨y, hy, h1, h2⟩ := P.exists_mem_proj (isTreeOn_exOrd f S₀ α κ) hκ' hρ' (Sub.coe_mem.1 hρl) h
  have hjT : P.j (exOrd f S₀ α κ) = exOrd (P.j f) (P.j S₀) (P.j α) (P.j κ) := UT.map_eq (f := fun _ c => exOrd (c 0) (c 1) (c 2) (c 3)) (by prove_up) P.j ![f, S₀, α, κ]
  have hjf : IsInj (P.j f) (prod omega (P.j α)) (P.j κ) := (UP.map_iff (P := fun _ c => IsInj (c 0) (prod omega (c 1)) (c 2)) (by prove_up) P.j ![f, α, κ]).2 hf'
  rw [P.cY.mem_proj_iff_of_ord (P.isTreeOn_j (isTreeOn_exOrd f S₀ α κ)) (.of_ord (P.isOrd_j hκ')), hjT] at h1
  obtain ⟨-, z, hz, h3⟩ := ((EndEmb.id P.Y).mem_proj_exOrd (P.isTreeOn_j hS₀') hjf).1 h1
  -- the real given by `y` and `z` is in the projection of the collapse of `S₀`
  have h4 : jn y z ∈ P.j (proj S₀ α) := by rw [P.j_proj]; exact h3
  have h5 := (P.mem_j_iff (fun n hn => hcm _ (P.towerQ_mem hinc hn).1 (P.towerQ_mem hinc hn).2) (jn_mem hy hz)).1 h4
  rw [P.cY.map_jn hy hz] at h5
  exact h2 ((P.cX.mem_proj_exOrd hS₀' hf').2 ⟨P.cY_mem_Rl.2 hy, _, P.cY_mem_Rl.2 hz, h5⟩)

/-! ### The missed sets are not stationary -/

/-- An increasing sequence of ordinals with its first terms removed. -/
theorem exists_shift {V : Type u} [L.Structure V] [IsZF V] {δ l n : V} (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n)) (hO : ∀ n, n ∈ (omega : V) → IsOrd (app δ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) (hn : n ∈ (omega : V)) : ∃ δ', IsFunc δ' omega l ∧ app δ' ∅ = app δ n ∧
      (∀ m, m ∈ (omega : V) → ∃ k, k ∈ (omega : V) ∧ app δ' m = app δ k) ∧ (∀ m, m ∈ (omega : V) → app δ' m ∈ app δ' (succ m)) ∧
      ∀ ξ, ξ ∈ l ↔ ∃ m, m ∈ (omega : V) ∧ ξ ∈ app δ' m := by
  have h1 : ∀ m, m ∈ (omega : V) → app (lam omega fun m => app δ (addN n m)) m = app δ (addN n m) := fun m hm => app_lam (F := fun m => app δ (addN n m)) hm
  have hle : ∀ m, m ∈ (omega : V) → app δ m ⊆ app δ (addN n m) := fun m hm => by
    refine omega_induction (P := fun n => app δ m ⊆ app δ (addN n m)) (by unfold addN; prove_def) (by rw [zero_addN hm]; exact Subset.refl _) (fun n hn ih => ?_) hn
    have h2 := addN_mem hn hm
    rw [succ_addN hm]
    exact fun z hz => (hO _ (succ_mem_omega h2)).trans (ih z hz) (hinc _ h2)
  refine ⟨lam omega fun m => app δ (addN n m), (isFn_lam _).isFunc fun m hm => ?_, by rw [h1 _ empty_mem_omega, addN_zero], fun m hm => ⟨_, addN_mem hn hm, h1 m hm⟩, fun m hm => ?_,
    fun ξ => ⟨fun hξ => ?_, ?_⟩⟩
  · rw [h1 m hm]; exact (hsup _).2 ⟨_, succ_mem_omega (addN_mem hn hm), hinc _ (addN_mem hn hm)⟩
  · rw [h1 m hm, h1 _ (succ_mem_omega hm), addN_succ]; exact hinc _ (addN_mem hn hm)
  · obtain ⟨m, hm, h2⟩ := (hsup ξ).1 hξ
    exact ⟨m, hm, by rw [h1 m hm]; exact hle m hm ξ h2⟩
  · rintro ⟨m, hm, h2⟩
    rw [h1 m hm] at h2
    exact (hsup ξ).2 ⟨_, addN_mem hn hm, h2⟩

section Main

variable {V : Type u} [L.Structure V] [IsZFC V] [Countable V]

/-- The sets missed by the tree for a real quantifier are not stationary below a limit `l` of Woodin cardinals, in the model `V_μ`, if the projections of the trees `S₀` and `S₁`
complement each other in the extensions by the posets below `l`. -/
theorem not_isStat_missP_exOrd {μ : V} (hμ : IsInacc μ) [IsZF (setSub (Vs μ))] {δ : V} {l S₀ S₁ α f κ ρ : setSub (Vs μ)} (hδ : ∀ n, n ∈ (omega : V) → HasStrongEmb (app δ n))
    (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n)) (hsup : ∀ ξ, ξ ∈ (l : V) ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) (hα : IsOrd α) (hS₀ : IsTreeOn S₀ α)
    (hS₁ : IsTreeOn S₁ α) (hc : proj S₁ α = Rl (setSub (Vs μ)) \ proj S₀ α) (hC : CmBelow l S₀ S₁ α) (hf : IsInj f (prod omega α) κ) (hκ : IsOrd κ) (hρ : IsLim ρ) (hρl : ρ ∈ l) :
    ¬ (IsStat (missP (exOrd f S₀ α κ) κ ρ) ∧ sUnion (missP (exOrd f S₀ α κ) κ ρ) = Vs (succ ρ)) := fun ⟨hst, hU⟩ => by
  have hμl := hμ.isLim
  have hT := isTrans_Vs hμl.1
  let e := setEmb hT
  have he : e.Full := full_setEmb_Vs hμl
  have hlim : ∀ n, n ∈ (omega : V) → IsLim (app δ n) := fun n hn => (hδ n hn).1.1.1
  -- drop the terms below `ρ`
  obtain ⟨n, hn, hρn⟩ := (hsup _).1 (SetModel.coe_mem_coe.2 hρl)
  obtain ⟨δ', h1, h2, h3, h4, h5⟩ := exists_shift hinc (fun n hn => (hlim n hn).1) hsup hn
  have hδ'μ : δ' ∈ Vs μ := isTrans_mem_Vs hμl h1.1 (prod_mem_Vs hμl (ord_mem_Vs hμl hμ.smallCard.2.1) l.2)
  -- the missed sets form a condition
  have hρO : IsOrd (succ ρ) := hρ.1.succ
  have hb : ((missP (exOrd f S₀ α κ) κ ρ : setSub (Vs μ)) : V) ∈ condQ (app δ' ∅) := by
    refine mem_condQ.2 ⟨?_, he.isStat_iff.2 hst, (e.forall_mem (P := fun x => x ≼ᶜ omega)).2 fun x hx => ?_⟩
    · rw [h2]
      have h6 : (Vs (succ (ρ : V))) ∈ Vs (app δ n) := Vs_mem_Vs (hlim n hn) ((hlim n hn).2.2 _ hρn)
      refine isTrans_mem_Vs (hlim n hn) (fun x hx => ?_) (power_mem_Vs (hlim n hn) h6)
      obtain ⟨x, hx', rfl⟩ := e.mem_map.1 (show x ∈ e (missP (exOrd f S₀ α κ) κ ρ) from hx)
      rw [mem_power, show Vs (succ (ρ : V)) = e (Vs (succ ρ)) by rw [he.map_Vs hρO, e.map_succ]; rfl]
      exact e.subset_iff.2 (mem_missP.1 hx').1
    · rw [← e.map_omega]; exact he.leC_iff.2 (mem_missP.1 hx).2.1
  obtain ⟨P, -, hP, hPb⟩ := exists_hullPair hμ (δ := ⟨δ', hδ'μ⟩) (l := l) (b := missP (exOrd f S₀ α κ) κ ρ)
    (c₀ := opair (opair S₀ S₁) (opair (opair α f) (opair κ ρ))) (fun m hm => by obtain ⟨k, hk, h6⟩ := h3 m hm; exact h6 ▸ hδ k hk) h4 h5 hb
  have hfst : ∀ {x}, x ∈ P.X → pfst x ∈ P.X := fun {x} hx => UT.mem_sub (f := fun _ c => pfst (c 0)) (by prove_up) P.X ![x] fun i => by fin_cases i; exact hx
  have hsnd : ∀ {x}, x ∈ P.X → psnd x ∈ P.X := fun {x} hx => UT.mem_sub (f := fun _ c => psnd (c 0)) (by prove_up) P.X ![x] fun i => by fin_cases i; exact hx
  have q1 := hfst (hfst hP)
  have q2 := hsnd (hfst hP)
  have q3 := hfst (hfst (hsnd hP))
  have q4 := hsnd (hfst (hsnd hP))
  have q5 := hfst (hsnd (hsnd hP))
  have q6 := hsnd (hsnd (hsnd hP))
  simp only [pfst_opair, psnd_opair] at q1 q2 q3 q4 q5 q6
  rw [hU] at hPb
  refine P.tr_notMem_missP (fun m hm => SetModel.coe_mem_coe.1 ?_) q1 q2 q3 q4 q5 q6 hα hS₀ hS₁ hc hC hf hκ hρ hρl hPb
  have h6 := h4 _ (show (m : V) ∈ (omega : V) by have h7 := SetModel.coe_mem_coe.2 hm; rwa [show ((omega : setSub (Vs μ)) : V) = omega from e.map_omega] at h7)
  rwa [show ((app (⟨δ', hδ'μ⟩ : setSub (Vs μ)) m : setSub (Vs μ)) : V) = app δ' m from e.map_app _ _,
    show ((app (⟨δ', hδ'μ⟩ : setSub (Vs μ)) (succ m) : setSub (Vs μ)) : V) = app δ' (succ (m : V)) by rw [← setEmb_apply hT, e.map_app, e.map_succ]; rfl]

/-- **Real quantifiers below a limit of Woodin cardinals.** Let `l` be the supremum of an increasing sequence of Woodin cardinals (`IsWoodin.hasStrongEmb`), below an inaccessible cardinal `μ`,
and let `S₀`, `S₁` be trees on `ω × α`, `α < μ`, that complement each other for all the posets in `V_l`, with `p[S₀] = B`. Then there are trees `T'` and `S'` that complement each other
for the same posets, with `p[T'] = {y : ∃ z, jn y z ∈ B}`. In every outer model `p[T']` is the set of the reals `y` with `jn y z ∈ p[S₀]` for some real `z`. -/
theorem exists_complTree_real {μ δ l B S₀ S₁ α : V} (hμ : IsInacc μ) (hlμ : l ∈ μ) (hαμ : α ∈ μ) (hδ : ∀ n, n ∈ (omega : V) → HasStrongEmb (app δ n))
    (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n)) (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n)
    (h : ∀ ℚ : ForcingNotion V, ℚ.P ∈ Vs l → ℚ.R ∈ Vs l → IsCompl ℚ B S₀ S₁ α) :
    ∃ T' S' β, (∀ (U : Type u) [L.Structure U] [IsZF U] (e : EndEmb V U) (y : U), y ∈ proj (e T') (e β) ↔ y ∈ Rl U ∧ ∃ z, z ∈ Rl U ∧ jn y z ∈ proj (e S₀) (e α)) ∧
      ∀ ℚ : ForcingNotion V, ℚ.P ∈ Vs l → ℚ.R ∈ Vs l → IsCompl ℚ (sep (Rl V) fun y => ∃ z, z ∈ Rl V ∧ jn y z ∈ B) T' S' β := by
  have hμl := hμ.isLim
  have hT := isTrans_Vs hμl.1
  have hlim : ∀ n, n ∈ (omega : V) → IsLim (app δ n) := fun n hn => (hδ n hn).1.1.1
  have hl : IsLim l := isLim_of_sup hlim hinc hsup
  -- the trees, by a trivial poset
  obtain ⟨hα, hS₀, hS₁, hB, hB', -⟩ : IsCompl (levyCol (∅ : V)) B S₀ S₁ α := by
    have h0 := ord_mem_Vs hl (empty_mem_lim hl)
    have h1 : colP (∅ : V) ∈ Vs l := isTrans_mem_Vs hl (fun q hq => mem_upair.2 (.inl (eq_empty_of_mem_colP hq))) (upair_mem_Vs hl h0 h0)
    refine h _ h1 (isTrans_mem_Vs hl (fun z hz => ?_) (prod_mem_Vs hl h1 h1))
    change z ∈ colR ∅ at hz
    rw [colR, mem_sep] at hz
    exact hz.1
  have hω := hμ.smallCard.2.1
  have hαμ' := ord_mem_Vs hμl hαμ
  -- the submodel `V_μ`
  have : IsZFC (setSub (Vs μ)) := hμ.isZFC_Vs
  have : Countable (setSub (Vs μ)) := inferInstanceAs (Countable {x // x ∈ setSub (Vs μ)})
  let e := setEmb hT
  have he : e.Full := full_setEmb_Vs hμl
  obtain ⟨l, rfl⟩ : ∃ x, e x = l := ⟨⟨l, ord_mem_Vs hμl hlμ⟩, rfl⟩
  obtain ⟨S₀, rfl⟩ : ∃ x, e x = S₀ := ⟨⟨S₀, hS₀.mem_Vs hμl hω hαμ'⟩, rfl⟩
  obtain ⟨S₁, rfl⟩ : ∃ x, e x = S₁ := ⟨⟨S₁, hS₁.mem_Vs hμl hω hαμ'⟩, rfl⟩
  obtain ⟨α, rfl⟩ : ∃ x, e x = α := ⟨⟨α, hαμ'⟩, rfl⟩
  have hαA := e.isOrd_iff.1 hα
  have hS₀A := e.isTreeOn_iff.1 hS₀
  have hS₁A := e.isTreeOn_iff.1 hS₁
  have hlA := e.isLim_iff.1 hl
  have hVl : ∀ {x}, x ∈ Vs l ↔ e x ∈ Vs (e l) := fun {x} => by rw [← he.map_Vs hlA.1, e.mem_iff]
  have hc : proj S₁ α = Rl (setSub (Vs μ)) \ proj S₀ α := e.compl_proj hαA hS₁A hS₀A (by rw [hB', hB])
  have hC : CmBelow l S₀ S₁ α := cmBelow_iff.2 fun ℙ hP hR G => by
    obtain ⟨K, E, hE⟩ := G.exists_push he
    have h1 := (h (e.mapF ℙ) (hVl.1 hP) (hVl.1 hR)).generic K
    rw [← hE, ← hE, ← hE] at h1
    exact E.compl_proj (G.chkEmb.isOrd_iff.2 hαA) (G.chkEmb.isTreeOn hS₀A) (G.chkEmb.isTreeOn hS₁A) h1
  -- the trees for the quantifier
  obtain ⟨κ, hκ, f, hf⟩ := (WellOrderable.of_ord (isOrd_omega (V := setSub (Vs μ)))).prod (.of_ord hαA)
  have hT' := isTreeOn_exOrd f S₀ α κ
  obtain ⟨S, β, hβ, hS, hdis, hcov⟩ := exists_complTree_sup (T := exOrd f S₀ α κ) (α := κ) hlA (fun ξ hξ => by
    obtain ⟨n, hn, h1⟩ := (hsup _).1 (e.mem_iff.2 hξ)
    obtain ⟨ρ, hρ, h2⟩ := e.mem_map.1 ((hsup _).2 ⟨_, succ_mem_omega hn, hinc n hn⟩)
    exact ⟨ρ, hρ, e.isLim_iff.1 (h2 ▸ hlim n hn), e.mem_iff.1 (h2 ▸ h1)⟩) fun ρ hρl hρ =>
      not_isStat_missP_exOrd hμ hδ hinc hsup hαA hS₀A hS₁A hc hC hf hκ hρ hρl
  have hγ := hκ.union hβ
  have hκγ : κ ⊆ κ ∪ β := fun z hz => mem_union.2 (.inl hz)
  have hβγ : β ⊆ κ ∪ β := fun z hz => mem_union.2 (.inr hz)
  have hpT : ∀ {U : Type u} [L.Structure U] [IsZF U] (i : EndEmb V U), proj (i (e (exOrd f S₀ α κ))) (i (e (κ ∪ β))) = proj (i (e (exOrd f S₀ α κ))) (i (e κ)) := fun i =>
    (i.isTreeOn (e.isTreeOn hT')).proj_eq (i.subset_iff.2 (e.subset_iff.2 hκγ))
  have hpS : ∀ {U : Type u} [L.Structure U] [IsZF U] (i : EndEmb V U), proj (i (e S)) (i (e (κ ∪ β))) = proj (i (e S)) (i (e β)) := fun i =>
    (i.isTreeOn (e.isTreeOn hS)).proj_eq (i.subset_iff.2 (e.subset_iff.2 hβγ))
  have hch : ∀ (U : Type u) [L.Structure U] [IsZF U] (i : EndEmb V U) (y : U), y ∈ proj (i (e (exOrd f S₀ α κ))) (i (e (κ ∪ β))) ↔
      y ∈ Rl U ∧ ∃ z, z ∈ Rl U ∧ jn y z ∈ proj (i (e S₀)) (i (e α)) := fun U _ _ i y => by
    rw [hpT i]; exact (i.comp e).mem_proj_exOrd hS₀A hf
  have hB1 : ∀ y, y ∈ proj (e (exOrd f S₀ α κ)) (e (κ ∪ β)) ↔ y ∈ sep (Rl V) fun y => ∃ z, z ∈ Rl V ∧ jn y z ∈ B := fun y => by
    rw [mem_sep, ← hB]; exact hch V (EndEmb.id V) y
  refine ⟨_, _, _, hch, fun ℚ hP hR => IsCompl.of_forall (fun y hy => ((mem_sep).1 hy).1) (e.isOrd_iff.2 hγ) (e.isTreeOn (hT'.mono hκγ)) (e.isTreeOn (hS.mono hβγ))
    (fun y hy => (hB1 y).1 hy) (fun y hy hy' => ?_) fun G x hx => ?_⟩
  · -- the projections are disjoint
    have h1 := (hB1 y).2 hy'
    rw [show proj (e (exOrd f S₀ α κ)) (e (κ ∪ β)) = _ from hpT (EndEmb.id V)] at h1
    rw [show proj (e S) (e (κ ∪ β)) = _ from hpS (EndEmb.id V)] at hy
    obtain ⟨z, h2, h3⟩ := (e.disjoint_proj_of_ord hS hT' (.of_ord hβ) (.of_ord hκ)).1 ⟨y, hy, h1⟩
    exact hdis z ⟨h2, h3⟩
  · -- the projections cover the reals of the extension
    obtain ⟨P, hP', hP''⟩ := e.mem_map.1 (show ℚ.P ∈ e (Vs l) by rw [he.map_Vs hlA.1]; exact hP)
    obtain ⟨R, hR', hR''⟩ := e.mem_map.1 (show ℚ.R ∈ e (Vs l) by rw [he.map_Vs hlA.1]; exact hR)
    obtain ⟨P₀, R₀, hPR⟩ := ℚ
    obtain rfl : P₀ = e P := hP''
    obtain rfl : R₀ = e R := hR''
    let ℙ : ForcingNotion (setSub (Vs μ)) := ⟨P, R, e.isPoset_iff.1 hPR⟩
    have key : ∀ (K : Generic (e.mapF ℙ)) (x : K.Ext), IsFunc x omega omega → x ∈ proj (K.chkEmb (e (exOrd f S₀ α κ))) (K.chkEmb (e (κ ∪ β))) ∨
        x ∈ proj (K.chkEmb (e S)) (K.chkEmb (e (κ ∪ β))) := fun K x hx => by
      obtain ⟨E, hE⟩ := K.exists_pullEmb e
      obtain ⟨y, rfl⟩ := K.exists_eq_pull he hE (a := prod omega omega) (x := x) (by rw [e.map_prod, e.map_omega, K.chkEmb.map_prod, K.chkEmb.map_omega]; exact hx.1)
      let k := K.pull e
      rw [hpT K.chkEmb, hpS K.chkEmb, ← hE, ← hE, ← hE, ← hE, E.mem_proj_iff_of_ord (k.chkEmb.isTreeOn hT') (.of_ord (k.chkEmb.isOrd_iff.2 hκ)),
        E.mem_proj_iff_of_ord (k.chkEmb.isTreeOn hS) (.of_ord (k.chkEmb.isOrd_iff.2 hβ))]
      exact or_iff_not_imp_left.2 (hcov ℙ hP' hR' k y (mem_Rl.2 (E.isReal_iff.1 hx)))
    exact key G x hx

end Main

end SetModel
