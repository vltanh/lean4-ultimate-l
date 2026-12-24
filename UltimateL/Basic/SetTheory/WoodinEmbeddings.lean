module

public import UltimateL.Basic.SetTheory.SetModels

/-!
# The embeddings of a Woodin cardinal

* `SetEmb.restrict`: the restriction of an elementary embedding of sets to an element of its domain.
* `StrongEmb A κ l μ N j`: an elementary embedding `j : V_μ → N` with critical point `κ`, where `μ` is an uncountable regular cardinal,
  `l < j(κ)`, `V_l ⊆ j(V_κ)`, and `j(A ∩ V_κ)` agrees with `A` below `l`.
* `IsWoodin.exists_strongEmb`: for a Woodin cardinal `δ`, `A ⊆ V_δ` and `α < δ`, there is one `κ` above `α` with such an embedding for
  every `l < δ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

theorem EndEmb.rIn_iff {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] (e : EndEmb W U) {A : W} {n : ℕ}
    (φ : L.BoundedFormula Empty n) : ∀ c : Fin n → W, RIn (e A) φ (fun i => e (c i)) ↔ RIn A φ c := by
  have ht : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (c : Fin n → W), tv t (fun i => e (c i)) = e (tv t c) := fun t c => by
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => rfl
    | func f _ => exact f.elim
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t => exact fun c => by change tv s _ = tv t _ ↔ tv s c = tv t c; rw [ht, ht, e.eq_iff]
  | rel r ts =>
    cases r
    exact fun c => by change tv (ts 0) _ ∈ tv (ts 1) _ ↔ tv (ts 0) c ∈ tv (ts 1) c; rw [ht, ht, e.mem_iff]
  | imp φ ψ ih₁ ih₂ => exact fun c => imp_congr (ih₁ c) (ih₂ c)
  | @all n φ ih =>
    intro c
    have hs : ∀ x : W, (Fin.snoc (fun i => e (c i)) (e x) : Fin (n + 1) → U) = fun i => e ((Fin.snoc c x : Fin (n + 1) → W) i) :=
      fun x => by funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    change (∀ x, x ∈ e A → RIn (e A) φ (Fin.snoc _ x)) ↔ ∀ x, x ∈ A → RIn A φ (Fin.snoc c x)
    rw [e.forall_mem (P := fun x => RIn (e A) φ (Fin.snoc (fun i => e (c i)) x))]
    exact forall_congr' fun x => imp_congr_right fun _ => by rw [hs, ih]

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

namespace SetEmb

variable {j M N : V} (h : SetEmb j M N)
include h

/-- A statement that is absolute for `M` and `N` is preserved by the embedding. -/
theorem iff_of {P : (Fin n → V) → Prop} {PM : (Fin n → setSub M) → Prop} {PN : (Fin n → setSub N) → Prop} (h2 : DP2 PM PN)
    (hPM : ∀ c, PM c ↔ P fun i => c i) (hPN : ∀ c, PN c ↔ P fun i => c i) (c : Fin n → V) (hc : ∀ i, c i ∈ M) :
    P (fun i => app j (c i)) ↔ P c :=
  (hPN fun i => h.emb ⟨c i, hc i⟩).symm.trans ((h2.map h.emb fun i => ⟨c i, hc i⟩).trans (hPM _))

theorem mem_iff {x y : V} (hx : x ∈ M) (hy : y ∈ M) : app j x ∈ app j y ↔ x ∈ y :=
  h.iff_of (P := fun c : Fin 2 → V => c 0 ∈ c 1) (PM := fun c => c 0 ∈ c 1) (PN := fun c => c 0 ∈ c 1) (by prove_same)
    (fun _ => SetModel.coe_mem_coe.symm) (fun _ => SetModel.coe_mem_coe.symm) ![x, y] (by simp [Fin.forall_fin_two, hx, hy])

theorem eq_iff {x y : V} (hx : x ∈ M) (hy : y ∈ M) : app j x = app j y ↔ x = y :=
  h.iff_of (P := fun c : Fin 2 → V => c 0 = c 1) (PM := fun c => c 0 = c 1) (PN := fun c => c 0 = c 1) (by prove_same)
    (fun _ => Subtype.ext_iff) (fun _ => Subtype.ext_iff) ![x, y] (by simp [Fin.forall_fin_two, hx, hy])

/-- The restriction to an element of the domain. -/
theorem restrict (hM : IsTrans M) (hN : IsTrans N) {X : V} (hX : X ∈ M) : SetEmb (lam X (app j)) X (app j X) where
  func := (isFn_lam X).isFunc fun x hx => by rw [app_lam hx]; exact (h.mem_iff (hM X hX x hx) hX).2 hx
  rIn {n} φ c hc := by
    have hcM : ∀ i, c i ∈ M := fun i => hM X hX _ (hc i)
    rw [show (fun i => app (lam X (app j)) (c i)) = fun i => app j (c i) from funext fun i => app_lam (hc i)]
    have h1 := h.iff_of (P := fun c : Fin (n + 1) → V => RIn (c (Fin.last n)) φ fun i => c i.castSucc)
      (PM := fun c => RIn (c (Fin.last n)) φ fun i => c i.castSucc) (PN := fun c => RIn (c (Fin.last n)) φ fun i => c i.castSucc)
      (DP2.rIn φ (.var _) fun i => .var _) (fun c => ((setEmb hM).rIn_iff φ fun i => c i.castSucc).symm)
      (fun c => ((setEmb hN).rIn_iff φ fun i => c i.castSucc).symm) (Fin.snoc c X) (Fin.lastCases (by simpa using hX) fun i => by simpa using hcM i)
    simpa using h1

omit h [IsZF V] in
theorem _root_.SetModel.forall_setSub {M : V} {P : V → Prop} (h : ∀ x, x ∉ M → P x) : (∀ x : setSub M, P x) ↔ ∀ x, P x :=
  ⟨fun h1 x => by_cases (fun hx : x ∈ M => h1 ⟨x, hx⟩) (h x), fun h1 x => h1 x⟩

omit h [IsZF V] in
theorem _root_.SetModel.IsTrans.of_opair_mem [IsZ V] {M x y : V} (hM : IsTrans M) (h : opair x y ∈ M) : x ∈ M ∧ y ∈ M := by
  have h1 : upair x y ∈ M := hM _ h _ (by simp [opair])
  exact ⟨hM _ h1 x (by simp), hM _ h1 y (by simp)⟩

omit h in
/-- A quantifier over `M` in a statement about a pair `(d, x)` in an element of `M`. -/
theorem _root_.SetModel.forall_opair_iff {M : V} (hM : IsTrans M) [IsZT (setSub M)] (d B : setSub M) {Q : V → Prop} :
    (∀ x : setSub M, opair d x ∈ B → Q x) ↔ ∀ x, opair (d : V) x ∈ (B : V) → Q x := by
  rw [← forall_setSub (M := M) (P := fun x => opair (d : V) x ∈ (B : V) → Q x) fun x hx h =>
    (hx (hM.of_opair_mem (hM _ B.2 _ h)).2).elim]
  refine forall_congr' fun x => imp_congr_left ?_
  rw [← SetModel.coe_mem_coe]
  exact iff_of_eq (congrArg (· ∈ (B : V)) ((setEmb hM).map_opair d x))

/-- The image of a transitive set is transitive. -/
theorem isTrans_app (hM : IsTrans M) (hN : IsTrans N) {X : V} (hX : X ∈ M) (hXt : IsTrans X) : IsTrans (app j X) := by
  have key : ∀ {M : V}, IsTrans M → ∀ c : Fin 1 → setSub M, (∀ y : setSub M, y ∈ c 0 → ∀ z : setSub M, z ∈ y → z ∈ c 0) ↔
      IsTrans (c 0 : V) := fun {M} hM c => by
    constructor
    · exact fun h y hy z hz => SetModel.coe_mem_coe.2 (h ⟨y, hM _ (c 0).2 y hy⟩ (SetModel.coe_mem_coe.1 hy)
        ⟨z, hM _ (hM _ (c 0).2 y hy) z hz⟩ (SetModel.coe_mem_coe.1 hz))
    · exact fun h y hy z hz => SetModel.coe_mem_coe.1 (h y (SetModel.coe_mem_coe.2 hy) z (SetModel.coe_mem_coe.2 hz))
  exact (h.iff_of (P := fun c : Fin 1 → V => IsTrans (c 0)) (PM := fun c => ∀ y, y ∈ c 0 → ∀ z, z ∈ y → z ∈ c 0)
    (PN := fun c => ∀ y, y ∈ c 0 → ∀ z, z ∈ y → z ∈ c 0) (by prove_same) (key hM) (key hN) ![X] (by simpa using hX)).2 hXt

/-- The critical point of an elementary embedding of a transitive set is an infinite limit ordinal. -/
theorem isLim_crit (hM : IsTrans M) (hN : IsTrans N) {κ : V} (hκ : IsOrd κ) (hκM : κ ∈ M) (hc : IsCrit j κ) :
    IsLim κ ∧ omega ⊆ κ := by
  have h0 : κ ≠ ∅ := fun h0 => by
    have key : ∀ {M : V}, IsTrans M → ∀ c : Fin 1 → setSub M, (∀ y : setSub M, y ∉ c 0) ↔ ∀ y, y ∉ (c 0 : V) := fun {M} hM c =>
      (forall_congr' fun y => not_congr SetModel.coe_mem_coe.symm).trans
        (forall_setSub (P := fun y => y ∉ (c 0 : V)) fun y hy h => hy (hM _ (c 0).2 y h))
    have h1 := (h.iff_of (P := fun c : Fin 1 → V => ∀ y, y ∉ c 0) (PM := fun c => ∀ y, y ∉ c 0)
      (PN := fun c => ∀ y, y ∉ c 0) (by prove_same) (key hM) (key hN) ![κ] (by simpa using hκM)).2 (by simp [h0])
    exact h1 κ hc.2
  have hs : ∀ α, α ∈ κ → succ α ∈ κ := fun α hα => by
    have hαO := hκ.mem hα
    rcases hαO.succ.trichotomy hκ with h1 | h1 | h1
    · exact h1
    · exfalso
      have key : ∀ {M : V}, IsTrans M → ∀ c : Fin 2 → setSub M, (∀ y : setSub M, y ∈ c 0 ↔ y ∈ c 1 ∨ y = c 1) ↔
          ∀ y, y ∈ (c 0 : V) ↔ y ∈ (c 1 : V) ∨ y = c 1 := fun {M} hM c =>
        (forall_congr' fun y => iff_congr SetModel.coe_mem_coe.symm (or_congr SetModel.coe_mem_coe.symm Subtype.ext_iff)).trans
          (forall_setSub (P := fun y => y ∈ (c 0 : V) ↔ y ∈ (c 1 : V) ∨ y = c 1) fun y hy => iff_of_false (fun h => hy (hM _ (c 0).2 y h))
            fun h => hy (h.elim (fun h => hM _ (c 1).2 y h) fun h => h ▸ (c 1).2))
      have h2 := (h.iff_of (P := fun c : Fin 2 → V => ∀ y, y ∈ c 0 ↔ y ∈ c 1 ∨ y = c 1) (PM := fun c => ∀ y, y ∈ c 0 ↔ y ∈ c 1 ∨ y = c 1)
        (PN := fun c => ∀ y, y ∈ c 0 ↔ y ∈ c 1 ∨ y = c 1) (by prove_same) (key hM) (key hN) ![κ, α]
        (by simpa [Fin.forall_fin_two] using ⟨hκM, hM κ hκM α hα⟩)).2 fun y => by
          change y ∈ κ ↔ _; rw [← h1]; exact mem_succ
      have h3 := (h2 κ).1 hc.2
      change κ ∈ app j α ∨ κ = app j α at h3
      rw [hc.1 α hα] at h3
      exact h3.elim (fun h3 => mem_irrefl κ (hκ.trans h3 hα)) fun h3 => mem_irrefl κ (h3 ▸ hα)
    · rcases mem_succ.1 h1 with h2 | h2
      · exact (mem_irrefl κ (hκ.trans h2 hα)).elim
      · exact (mem_irrefl κ (h2 ▸ hα)).elim
  have hl : IsLim κ := ⟨hκ, nonempty_iff.1 h0, hs⟩
  exact ⟨hl, fun n hn => omega_induction (P := fun n => n ∈ κ) (by prove_def) (empty_mem_lim hl) (fun n _ h => hs n h) hn⟩

variable (hM : IsTrans M) (hN : IsTrans N) [IsZT (setSub M)]
include hM hN

theorem map_opair {x y : V} (hx : x ∈ M) (hy : y ∈ M) : opair x y ∈ M ∧ app j (opair x y) = opair (app j x) (app j y) := by
  have := IsZT.of_emb h.emb
  have h1 : ((opair (⟨x, hx⟩ : setSub M) ⟨y, hy⟩ : setSub M) : V) = opair x y := (setEmb hM).map_opair _ _
  have h2 := h1 ▸ (opair (⟨x, hx⟩ : setSub M) ⟨y, hy⟩).2
  refine ⟨h2, ?_⟩
  exact (h.iff_of (P := fun c : Fin 3 → V => c 0 = opair (c 1) (c 2)) (PM := fun c => c 0 = opair (c 1) (c 2))
    (PN := fun c => c 0 = opair (c 1) (c 2)) (by unfold opair; prove_same)
    (fun c => ((setEmb hM).eq_iff.symm.trans (by rw [(setEmb hM).map_opair]; rfl)))
    (fun c => ((setEmb hN).eq_iff.symm.trans (by rw [(setEmb hN).map_opair]; rfl))) ![opair x y, x, y]
    (Fin.forall_fin_succ.2 ⟨h2, by simp [Fin.forall_fin_succ, hx, hy]⟩)).2 rfl

omit hM hN [IsZT (setSub M)] in
/-- An operation that is absolute for `M` and `N` commutes with the embedding. -/
theorem map_of {F : (Fin n → V) → V} {FM : (Fin n → setSub M) → setSub M} {FN : (Fin n → setSub N) → setSub N} (h2 : DT2 FM FN)
    (hFM : ∀ c, (FM c : V) = F fun i => c i) (hFN : ∀ c, (FN c : V) = F fun i => c i) (c : Fin n → V) (hc : ∀ i, c i ∈ M) :
    F c ∈ M ∧ app j (F c) = F fun i => app j (c i) := by
  have h1 := congrArg Subtype.val (h2.map h.emb fun i => ⟨c i, hc i⟩)
  have h3 : (FM fun i => ⟨c i, hc i⟩ : V) = F c := hFM _
  refine ⟨h3 ▸ (FM _).2, ?_⟩
  rw [← h3]
  exact h1.symm.trans (hFN _)

theorem map_app {f x : V} (hf : f ∈ M) (hx : x ∈ M) : app f x ∈ M ∧ app j (app f x) = app (app j f) (app j x) := by
  have := IsZT.of_emb h.emb
  exact h.map_of (F := fun c : Fin 2 → V => app (c 0) (c 1)) (FM := fun c => app (c 0) (c 1)) (FN := fun c => app (c 0) (c 1))
    (by unfold SetModel.app ran; prove_same) (fun c => (setEmb hM).map_app _ _) (fun c => (setEmb hN).map_app _ _) ![f, x]
    (by simp [Fin.forall_fin_two, hf, hx])

theorem subset_iff {x y : V} (hx : x ∈ M) (hy : y ∈ M) : app j x ⊆ app j y ↔ x ⊆ y := by
  have := IsZT.of_emb h.emb
  exact h.iff_of (P := fun c : Fin 2 → V => c 0 ⊆ c 1) (PM := fun c => c 0 ⊆ c 1) (PN := fun c => c 0 ⊆ c 1) (by prove_same)
    (fun _ => (setEmb hM).subset_iff.symm) (fun _ => (setEmb hN).subset_iff.symm) ![x, y] (by simp [Fin.forall_fin_two, hx, hy])

theorem map_empty : app j ∅ = ∅ := by
  have := IsZT.of_emb h.emb
  exact (h.map_of (n := 0) (F := fun _ => ∅) (FM := fun _ => ∅) (FN := fun _ => ∅) (by prove_same) (fun _ => (setEmb hM).map_empty)
    (fun _ => (setEmb hN).map_empty) ![] fun i => i.elim0).2

theorem map_omega : omega ∈ M ∧ app j omega = omega := by
  have := IsZT.of_emb h.emb
  exact h.map_of (n := 0) (F := fun _ => omega) (FM := fun _ => omega) (FN := fun _ => omega) (by prove_same)
    (fun _ => (setEmb hM).map_omega) (fun _ => (setEmb hN).map_omega) ![] fun i => i.elim0

/-- The image of a set that a function `r ∈ M` enumerates in a type below the critical point. -/
theorem mem_app_iff {r X α : V} (hr : r ∈ M) (hrX : IsFunc r α X) (hsur : ∀ x, x ∈ X → ∃ ξ, ξ ∈ α ∧ x = app r ξ) (hX : X ∈ M)
    (hα : α ∈ M) (hid : ∀ ξ, ξ ∈ α → app j ξ = ξ) (hjα : app j α = α) {y : V} : y ∈ app j X ↔ ∃ x, x ∈ X ∧ y = app j x := by
  have := IsZT.of_emb h.emb
  constructor
  · intro hy
    have key : ∀ {M : V} (hM : IsTrans M) [IsZT (setSub M)] (c : Fin 3 → setSub M),
        (∀ x, x ∈ c 0 → ∃ ξ, ξ ∈ c 1 ∧ x = app (c 2) ξ) ↔ ∀ x, x ∈ (c 0 : V) → ∃ ξ, ξ ∈ (c 1 : V) ∧ x = app (c 2 : V) ξ := fun {M} hM _ c => by
      refine Iff.trans ?_ ((setEmb hM).forall_mem (x := c 0) (P := fun x => ∃ ξ, ξ ∈ (c 1 : V) ∧ x = app (c 2 : V) ξ)).symm
      refine forall_congr' fun x => imp_congr_right fun _ => ?_
      refine Iff.trans ?_ ((setEmb hM).exists_mem (x := c 1) (P := fun ξ => (x : V) = app (c 2 : V) ξ)).symm
      refine exists_congr fun ξ => and_congr_right fun _ => ?_
      rw [← (setEmb hM).eq_iff, (setEmb hM).map_app]; rfl
    have h1 := (h.iff_of (P := fun c : Fin 3 → V => ∀ x, x ∈ c 0 → ∃ ξ, ξ ∈ c 1 ∧ x = app (c 2) ξ)
      (PM := fun c => ∀ x, x ∈ c 0 → ∃ ξ, ξ ∈ c 1 ∧ x = app (c 2) ξ) (PN := fun c => ∀ x, x ∈ c 0 → ∃ ξ, ξ ∈ c 1 ∧ x = app (c 2) ξ)
      (by unfold SetModel.app ran; prove_same) (key hM) (key hN) ![X, α, r] (by simp [Fin.forall_fin_succ, hX, hα, hr])).2 hsur
    obtain ⟨ξ, hξ, h2⟩ := h1 y hy
    change ξ ∈ app j α at hξ
    change y = app (app j r) ξ at h2
    rw [hjα] at hξ
    refine ⟨_, hrX.app_mem hξ, ?_⟩
    rw [h2, (h.map_app hM hN hr (hM α hα ξ hξ)).2, hid ξ hξ]
  · rintro ⟨x, hx, rfl⟩; exact (h.mem_iff (hM X hX x hx) hX).2 hx

end SetEmb

/-- An elementary embedding `j : V_μ → N` with critical point `κ` that is `l`-strong for `A`. -/
structure StrongEmb (A κ l μ N j : V) : Prop where
  card : SmallCard μ
  κ_mem : κ ∈ μ
  lim : IsLim κ
  omega_sub : omega ⊆ κ
  trans : IsTrans N
  emb : SetEmb j (Vs μ) N
  crit : IsCrit j κ
  l_mem : l ∈ app j κ
  Vs_sub : Vs l ⊆ app j (Vs κ)
  agree : app j (A ∩ Vs κ) ∩ Vs l = A ∩ Vs l

/-- A regular cardinal is a limit of limit ordinals. -/
theorem SmallCard.exists_isLim {δ α : V} (hδ : SmallCard δ) (hα : α ∈ δ) :
    ∃ l, l ∈ δ ∧ IsLim l ∧ α ∈ l ∧ ∀ β, β ∈ l → ∃ k, k ∈ (omega : V) ∧ β ⊆ addN α k ∧ addN α k ∈ l := by
  have hδO := hδ.isOrd
  obtain ⟨l, hl, hαl, hlm⟩ := exists_add_omega (hδO.mem hα)
  have h3 : ∀ k, k ∈ (omega : V) → addN α k ∈ δ := fun k hk =>
    omega_induction (P := fun k => addN α k ∈ δ) (by unfold addN; prove_def) (by rwa [addN_zero])
      (fun k _ h => by rw [addN_succ]; exact hδ.1.1.2.2 _ h) hk
  obtain ⟨γ, hγ, h4⟩ := hδ.bounded hδ.omega_lt (F := addN α) (by unfold addN; prove_def) h3
  refine ⟨l, hl.1.mem_of_subset_of_mem hδO (fun z hz => ?_) hγ, hl, hαl, hlm⟩
  obtain ⟨k, hk, h5, -⟩ := hlm z hz
  exact (hl.1.mem hz).mem_of_subset_of_mem (hδO.mem hγ) h5 (h4 k hk)

/-- An inaccessible cardinal with the strong embeddings of a Woodin cardinal. -/
def HasStrongEmb (δ : V) : Prop := IsInacc δ ∧ ∀ A α, α ∈ δ → ∃ κ, κ ∈ δ ∧ α ∈ κ ∧ ∀ l, l ∈ δ → ∃ μ N j, StrongEmb A κ l μ N j

namespace StrongEmb

variable {A κ l μ N j : V} (h : StrongEmb A κ l μ N j)
include h

theorem isTrans_Vs : IsTrans (Vs μ) := SetModel.isTrans_Vs h.card.1.1.1

theorem isZT : IsZT (setSub (Vs μ)) := isZT_Vs h.card.1.1 h.card.2.1

theorem isZT' : IsZT (setSub N) := have := h.isZT; IsZT.of_emb h.emb.emb

theorem Vsκ_mem : Vs κ ∈ Vs μ := Vs_mem_Vs h.card.1.1 h.κ_mem

theorem mem_of_mem {x : V} (hx : x ∈ Vs κ) : x ∈ Vs μ := h.isTrans_Vs _ h.Vsκ_mem x hx

theorem mem_of_subset {x : V} (hx : x ⊆ Vs κ) : x ∈ Vs μ := isTrans_mem_Vs h.card.1.1 hx h.Vsκ_mem

theorem lam_Vs_mem : lam κ Vs ∈ Vs μ := h.mem_of_subset fun p hp => by
  obtain ⟨β, hβ, rfl⟩ := (mem_lam).1 hp
  exact opair_mem_Vs h.lim (ord_mem_Vs h.lim hβ) (Vs_mem_Vs h.lim hβ)

theorem omega_mem : omega ∈ κ := by
  have := h.isZT
  rcases (isOrd_omega.subset_iff h.lim.1).1 h.omega_sub with h1 | h1
  · exact h1
  · exact (mem_irrefl κ (by simpa [← h1, (h.emb.map_omega h.isTrans_Vs h.trans).2] using h.crit.2)).elim

/-- The embedding is the identity on `V_κ`. -/
theorem app_eq_self {x : V} (hx : x ∈ Vs κ) : app j x = x := by
  have := h.isZT
  have := h.isZT'
  have hμ := h.card.1.1
  have hκO := h.lim.1
  let w : V := lam κ Vs
  have hw : ∀ β, β ∈ κ → app w β = Vs β := fun β hβ => app_lam hβ
  have hwM : w ∈ Vs μ := h.lam_Vs_mem
  have hκM : κ ∈ Vs μ := ord_mem_Vs hμ h.κ_mem
  have key : ∀ {M : V} (hM : IsTrans M) [IsZT (setSub M)] (c : Fin 2 → setSub M),
      (∀ β, β ∈ c 0 → ∀ x, x ∈ app (c 1) β → ∃ γ, γ ∈ β ∧ x ⊆ app (c 1) γ) ↔
        ∀ β, β ∈ (c 0 : V) → ∀ x, x ∈ app (c 1 : V) β → ∃ γ, γ ∈ β ∧ x ⊆ app (c 1 : V) γ := fun {M} hM _ c => by
    refine Iff.trans ?_ ((setEmb hM).forall_mem (x := c 0) (P := fun β => ∀ x, x ∈ app (c 1 : V) β → ∃ γ, γ ∈ β ∧ x ⊆ app (c 1 : V) γ)).symm
    refine forall_congr' fun β => imp_congr_right fun _ => ?_
    rw [show app (c 1 : V) (setEmb hM β) = setEmb hM (app (c 1) β) from ((setEmb hM).map_app _ _).symm, (setEmb hM).forall_mem]
    refine forall_congr' fun x => imp_congr_right fun _ => ?_
    rw [(setEmb hM).exists_mem]
    refine exists_congr fun γ => and_congr_right fun _ => ?_
    rw [show app (c 1 : V) (setEmb hM γ) = setEmb hM (app (c 1) γ) from ((setEmb hM).map_app _ _).symm, (setEmb hM).subset_iff]
  have h1 := (h.emb.iff_of (P := fun c : Fin 2 → V => ∀ β, β ∈ c 0 → ∀ x, x ∈ app (c 1) β → ∃ γ, γ ∈ β ∧ x ⊆ app (c 1) γ)
    (PM := fun c => ∀ β, β ∈ c 0 → ∀ x, x ∈ app (c 1) β → ∃ γ, γ ∈ β ∧ x ⊆ app (c 1) γ)
    (PN := fun c => ∀ β, β ∈ c 0 → ∀ x, x ∈ app (c 1) β → ∃ γ, γ ∈ β ∧ x ⊆ app (c 1) γ)
    (by unfold SetModel.app ran; prove_same) (key h.isTrans_Vs) (key h.trans) ![κ, w] (by simp [Fin.forall_fin_two, hκM, hwM])).2
    fun β hβ x hx => by
      change β ∈ κ at hβ
      change x ∈ app w β at hx
      change ∃ γ, γ ∈ β ∧ x ⊆ app w γ
      rw [hw β hβ] at hx
      obtain ⟨γ, hγ, h2⟩ := mem_Vs'.1 hx
      exact ⟨γ, hγ, by rwa [hw γ (hκO.trans hγ hβ)]⟩
  have hcr := h.crit
  have hκj : ∀ β, β ∈ κ → β ∈ app j κ := fun β hβ => by
    have := (h.emb.mem_iff (h.isTrans_Vs κ hκM β hβ) hκM).2 hβ
    rwa [hcr.1 β hβ] at this
  have h2 : ∀ β, β ∈ κ → app (app j w) β ⊆ Vs β := by
    intro β hβ
    refine mem_induction (P := fun β => β ∈ κ → app (app j w) β ⊆ Vs β) (by prove_def) (fun β ih hβ x hx => ?_) β hβ
    obtain ⟨γ, hγ, h3⟩ := h1 β (hκj β hβ) x hx
    exact mem_Vs'.2 ⟨γ, hγ, Subset.trans h3 (ih γ hγ (hκO.trans hγ hβ))⟩
  have h3 : ∀ β, β ∈ κ → app j (Vs β) ⊆ Vs β := fun β hβ => by
    have := (h.emb.map_app h.isTrans_Vs h.trans hwM (h.isTrans_Vs κ hκM β hβ)).2
    rw [hw β hβ, hcr.1 β hβ] at this
    rw [this]; exact h2 β hβ
  -- the induction on the rank
  have h4 : ∀ β, β ∈ κ → ∀ x, x ∈ Vs β → app j x = x := by
    intro β hβ
    refine mem_induction (P := fun β => β ∈ κ → ∀ x, x ∈ Vs β → app j x = x) (by prove_def) (fun β ih hβ x hx => ?_) β hβ
    obtain ⟨γ, hγ, h5⟩ := mem_Vs'.1 hx
    have hγκ := hκO.trans hγ hβ
    have hVγ := Vs_mem_Vs h.lim hγκ
    have hxM := h.mem_of_subset (Subset.trans h5 (SetModel.isTrans_Vs hκO _ hVγ))
    have h6 : ∀ y, y ∈ Vs γ → y ∈ Vs μ := fun y hy => h.mem_of_mem (SetModel.isTrans_Vs hκO _ hVγ y hy)
    refine SetModel.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · have hy' := h3 γ hγκ y ((h.emb.subset_iff h.isTrans_Vs h.trans hxM (h.mem_of_mem hVγ)).2 h5 y hy)
      rw [← ih γ hγ hγκ y hy'] at hy
      exact (h.emb.mem_iff (h6 y hy') hxM).1 hy
    · have := (h.emb.mem_iff (h6 y (h5 y hy)) hxM).2 hy
      rwa [ih γ hγ hγκ y (h5 y hy)] at this
  obtain ⟨β, hβ, h5⟩ := mem_Vs'.1 hx
  exact h4 (succ β) (h.lim.2.2 _ hβ) x (mem_Vs'.2 ⟨β, by simp, h5⟩)

end StrongEmb

end ZF

section ZFC

variable [IsZFC V]

/-- An elementary embedding of `V_θ` with critical point `κ`, where `θ` does not inject into `κ`, restricts to an elementary embedding of
`V_μ`, where `μ` is the cardinal successor of `κ`. -/
theorem SetEmb.exists_restrict {j θ N κ : V} (hθ : IsOrd θ) (hκ : IsOrd κ) (hc : ¬ θ ≼ᶜ κ) (hN : IsTrans N) (h : SetEmb j (Vs θ) N)
    (hcr : IsCrit j κ) : ∃ μ N' j', SmallCard μ ∧ κ ∈ μ ∧ IsLim κ ∧ omega ⊆ κ ∧ IsTrans N' ∧ SetEmb j' (Vs μ) N' ∧
      μ ⊆ θ ∧ ∀ x, x ∈ Vs μ → app j' x = app j x := by
  have hκθ : κ ∈ θ := (hκ.mem_or_subset hθ).resolve_right fun h1 => hc (leC_of_subset h1)
  have hκV : κ ∈ Vs θ := by rw [mem_Vs hθ, rk_ord hκ]; exact hκθ
  obtain ⟨hl, hω⟩ := h.isLim_crit (isTrans_Vs hθ) hN hκ hκV hcr
  obtain ⟨μ, hμ, hμ'⟩ := exists_succCard (leC_of_subset hω)
  have hsub : μ ⊆ θ := fun α hα => by
    obtain ⟨h1, h2⟩ := (hμ' α).1 hα
    exact (h1.mem_or_subset hθ).resolve_right fun h3 => hc ((leC_of_subset h3).trans h2)
  have hκμ := (hμ' κ).2 ⟨hκ, .refl _⟩
  rcases (hμ.isOrd.subset_iff hθ).1 hsub with h1 | h1
  · have hX : Vs μ ∈ Vs θ := by
      rw [mem_Vs hθ]
      exact (isOrd_rk _).mem_of_subset_of_mem hθ (rk_subset hμ.isOrd fun x hx => (mem_Vs hμ.isOrd).1 hx) h1
    exact ⟨μ, app j (Vs μ), _, hμ, hκμ, hl, hω, h.isTrans_app (isTrans_Vs hθ) hN hX (isTrans_Vs hμ.isOrd),
      h.restrict (isTrans_Vs hθ) hN hX, hsub, fun x hx => app_lam hx⟩
  · subst h1
    exact ⟨μ, N, j, hμ, hκμ, hl, hω, hN, h, hsub, fun _ _ => rfl⟩

/-- **The embeddings of a Woodin cardinal.** For `A ⊆ V_δ` and `α < δ` there is one `κ` above `α` such that for every `l < δ` an elementary
embedding with critical point `κ` is `l`-strong for `A`. -/
theorem IsWoodin.exists_strongEmb {δ A α : V} (hδ : IsWoodin δ) (hα : α ∈ δ) :
    ∃ κ, κ ∈ δ ∧ α ∈ κ ∧ ∀ l, l ∈ δ → ∃ μ N j, StrongEmb A κ l μ N j := by
  have hlδ : IsLim δ := hδ.1.1.1
  have hδO := hlδ.1
  have hωδ : omega ∈ δ := hδ.1.2.1
  let o : V := succ ∅
  let t : V := succ (succ ∅)
  have hot : o ≠ t := fun h => by
    have h1 : o ∈ t := mem_succ.2 (.inr rfl)
    rw [← h] at h1
    exact mem_irrefl o h1
  have h0o : (∅ : V) ≠ o := (succ_ne_empty _).symm
  have h0t : (∅ : V) ≠ t := (succ_ne_empty _).symm
  let β : V := succ (α ∪ omega)
  have hβδ : β ∈ δ := hlδ.2.2 _ (hδO.union_mem hα hωδ)
  have hβO := hδO.mem hβδ
  let A' : V := sep (Vs δ) fun p => (∃ x, p = opair ∅ x) ∨ (∃ x, x ∈ A ∧ p = opair o x) ∨ ∃ x, x ∈ β ∧ p = opair t x
  have hA' : ∀ p, p ∈ A' ↔ p ∈ Vs δ ∧ ((∃ x, p = opair ∅ x) ∨ (∃ x, x ∈ A ∧ p = opair o x) ∨ ∃ x, x ∈ β ∧ p = opair t x) :=
    fun p => mem_sep
  have h0 : ∀ x, opair ∅ x ∈ A' ↔ opair ∅ x ∈ Vs δ := fun x => by
    rw [hA', and_iff_left (.inl ⟨x, rfl⟩)]
  have h1 : ∀ x, opair o x ∈ A' ↔ opair o x ∈ Vs δ ∧ x ∈ A := fun x => by
    rw [hA']
    refine and_congr_right fun _ => ⟨?_, fun h => .inr (.inl ⟨x, h, rfl⟩)⟩
    rintro (⟨y, h⟩ | ⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    · exact (h0o (opair_inj.1 h).1.symm).elim
    · rwa [(opair_inj.1 h).2]
    · exact (hot (opair_inj.1 h).1).elim
  have h2 : ∀ x, opair t x ∈ A' ↔ opair t x ∈ Vs δ ∧ x ∈ β := fun x => by
    rw [hA']
    refine and_congr_right fun _ => ⟨?_, fun h => .inr (.inr ⟨x, h, rfl⟩)⟩
    rintro (⟨y, h⟩ | ⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    · exact (h0t (opair_inj.1 h).1.symm).elim
    · exact (hot (opair_inj.1 h).1.symm).elim
    · rwa [(opair_inj.1 h).2]
  obtain ⟨κ, hκδ, hκ⟩ := hδ.2 A' fun p hp => ((hA' p).1 hp).1
  have hκO := hδO.mem hκδ
  -- the embedding for a limit ordinal above `l` and `β`
  have key : ∀ l, l ∈ δ → β ∈ κ ∧ ∃ μ N j, StrongEmb A κ l μ N j := fun l hl => by
    have hlO := hδO.mem hl
    obtain ⟨l', hl'δ, hl', hll', -⟩ := hδ.1.smallCard.exists_isLim (hδO.union_mem hl hβδ)
    have hll : l ∈ l' := hlO.mem_of_subset_of_mem hl'.1 (fun z hz => mem_union.2 (.inl hz)) hll'
    have hβl : β ∈ l' := hβO.mem_of_subset_of_mem hl'.1 (fun z hz => mem_union.2 (.inr hz)) hll'
    have hωl : omega ∈ l' := isOrd_omega.mem_of_subset_of_mem hl'.1 (fun z hz => mem_succ.2 (.inl (mem_union.2 (.inr hz)))) hβl
    obtain ⟨θ, hθ, hθc, N₀, j₀, hN₀, hj₀, hcr₀, hlj₀, hVl₀, hagr₀⟩ := hκ l' hl'δ
    obtain ⟨μ, N, j, hμ, hκμ, hκl, hωκ, hN, hj, hμθ, hjj⟩ := hj₀.setEmb.exists_restrict (hδO.mem hθ) hκO hθc hN₀ hcr₀
    have hμl := hμ.1.1
    have hμO := hμl.1
    have hT := isTrans_Vs hμO
    have : IsZT (setSub (Vs μ)) := isZT_Vs hμl hμ.2.1
    have hκV : κ ∈ Vs μ := ord_mem_Vs hμl hκμ
    have hWV : Vs κ ∈ Vs μ := Vs_mem_Vs hμl hκμ
    have hsV : ∀ X : V, X ∩ Vs κ ∈ Vs μ := fun X => isTrans_mem_Vs hμl (fun z hz => (mem_inter.1 hz).2) hWV
    have hκκ : ∀ α, α ∈ κ → app j α = α := fun α hα => by rw [hjj _ (hT κ hκV α hα)]; exact hcr₀.1 α hα
    have hjκ : app j κ = app j₀ κ := hjj κ hκV
    have hagr : app j (A' ∩ Vs κ) ∩ Vs l' = A' ∩ Vs l' := by rw [hjj _ (hsV A')]; exact hagr₀
    have : IsZT (setSub N) := IsZT.of_emb hj.emb
    have hκO' : IsOrd (app j κ) := (hj.iff_of (P := fun c : Fin 1 → V => IsOrd (c 0)) (PM := fun c => IsOrd (c 0))
      (PN := fun c => IsOrd (c 0)) (by unfold IsOrd; prove_same) (fun _ => (setEmb hT).isOrd_iff.symm)
      (fun _ => (setEmb hN).isOrd_iff.symm) ![κ] (by simpa using hκV)).2 hκO
    have hoκ : o ∈ κ := hωκ _ (succ_mem_omega empty_mem_omega)
    have htκ : t ∈ κ := hωκ _ (succ_mem_omega (succ_mem_omega empty_mem_omega))
    have hzκ : ∅ ∈ κ := hωκ _ empty_mem_omega
    have hpκ : ∀ {i x}, i ∈ κ → x ∈ Vs κ → opair i x ∈ Vs κ := fun hi hx => opair_mem_Vs hκl (ord_mem_Vs hκl hi) hx
    have hpl : ∀ {i x}, i ∈ (omega : V) → x ∈ Vs l' → opair i x ∈ Vs l' := fun hi hx =>
      opair_mem_Vs hl' (ord_mem_Vs hl' (hl'.1.trans hi hωl)) hx
    have hlδV : Vs l' ⊆ Vs δ := Vs_mono hl'.1 hδO (hδO.1 _ hl'δ)
    have hκδV : Vs κ ⊆ Vs δ := Vs_mono hκO hδO (hδO.1 _ hκδ)
    -- the embedding on the three parts of the code
    have tr : ∀ {B C i : V}, B ∈ Vs μ → C ∈ Vs μ → i ∈ κ → ((∀ x, opair i x ∈ app j B → x ∈ app j C) ↔ ∀ x, opair i x ∈ B → x ∈ C) :=
      fun {B C i} hB hC hi => by
        have h3 := hj.iff_of (P := fun c : Fin 3 → V => ∀ x, opair (c 2) x ∈ c 0 → x ∈ c 1)
          (PM := fun c => ∀ x, opair (c 2) x ∈ c 0 → x ∈ c 1) (PN := fun c => ∀ x, opair (c 2) x ∈ c 0 → x ∈ c 1)
          (by unfold opair; prove_same)
          (fun c => (forall_congr' fun x => imp_congr_right fun _ => SetModel.coe_mem_coe.symm).trans
            (forall_opair_iff hT (c 2) (c 0) (Q := (· ∈ (c 1 : V)))))
          (fun c => (forall_congr' fun x => imp_congr_right fun _ => SetModel.coe_mem_coe.symm).trans
            (forall_opair_iff hN (c 2) (c 0) (Q := (· ∈ (c 1 : V))))) ![B, C, i]
          (by simp [Fin.forall_fin_succ, hB, hC, hT κ hκV i hi])
        change (∀ x, opair (app j i) x ∈ app j B → x ∈ app j C) ↔ _ at h3
        rwa [hκκ i hi] at h3
    have tr' : ∀ {B C i : V}, B ∈ Vs μ → C ∈ Vs μ → i ∈ κ → ((∀ x, x ∈ app j C → opair i x ∈ app j B) ↔ ∀ x, x ∈ C → opair i x ∈ B) :=
      fun {B C i} hB hC hi => by
        have key : ∀ {M : V} (hM : IsTrans M) [IsZT (setSub M)] (c : Fin 3 → setSub M),
            (∀ x, x ∈ c 1 → opair (c 2) x ∈ c 0) ↔ ∀ x, x ∈ (c 1 : V) → opair (c 2 : V) x ∈ (c 0 : V) := fun {M} hM _ c => by
          refine Iff.trans ?_ ((setEmb hM).forall_mem (x := c 1) (P := fun x => opair (c 2 : V) x ∈ (c 0 : V))).symm
          refine forall_congr' fun x => imp_congr_right fun _ => ?_
          rw [← (setEmb hM).mem_iff, (setEmb hM).map_opair]; rfl
        have h3 := hj.iff_of (P := fun c : Fin 3 → V => ∀ x, x ∈ c 1 → opair (c 2) x ∈ c 0)
          (PM := fun c => ∀ x, x ∈ c 1 → opair (c 2) x ∈ c 0) (PN := fun c => ∀ x, x ∈ c 1 → opair (c 2) x ∈ c 0)
          (by unfold opair; prove_same) (key hT) (key hN) ![B, C, i]
          (by simp [Fin.forall_fin_succ, hB, hC, hT κ hκV i hi])
        change (∀ x, x ∈ app j C → opair (app j i) x ∈ app j B) ↔ _ at h3
        rwa [hκκ i hi] at h3
    refine ⟨?_, μ, N, j, hμ, hκμ, hκl, hωκ, hN, hj, ⟨hκκ, by rw [hjκ]; exact hcr₀.2⟩, ?_, fun x hx => ?_, SetModel.ext fun x => ?_⟩
    · by_contra hcon
      have hκβ : κ ⊆ β := (hβO.mem_or_subset hκO).resolve_left hcon
      have h3 := (tr' (hsV A') hκV htκ).2 fun x hx => mem_inter.2 ⟨(h2 x).2 ⟨hκδV _ (hpκ htκ (ord_mem_Vs hκl hx)), hκβ x hx⟩,
        hpκ htκ (ord_mem_Vs hκl hx)⟩
      have h4 := h3 β (hκO'.trans hβl (hjκ ▸ hlj₀))
      have h5 := mem_inter.2 ⟨h4, hpl (succ_mem_omega (succ_mem_omega empty_mem_omega)) (ord_mem_Vs hl' hβl)⟩
      rw [hagr] at h5
      exact mem_irrefl β ((h2 β).1 (mem_inter.1 h5).1).2
    · exact hκO'.trans hll (hjκ ▸ hlj₀)
    · have hx' : x ∈ Vs l' := Vs_mono hlO hl'.1 (hl'.1.1 _ hll) x hx
      have h3 := hpl empty_mem_omega hx'
      have h4 := mem_inter.2 ⟨(h0 x).2 (hlδV _ h3), h3⟩
      rw [← hagr] at h4
      exact (tr (hsV A') hWV hzκ).2 (fun y hy => ((isTrans_Vs hκO).of_opair_mem (mem_inter.1 hy).2).2) x (mem_inter.1 h4).1
    · have ho : o ∈ (omega : V) := succ_mem_omega empty_mem_omega
      rw [mem_inter, mem_inter]
      refine and_congr_left fun hx => ?_
      have hx' := hpl ho (Vs_mono hlO hl'.1 (hl'.1.1 _ hll) x hx)
      have h3 : x ∈ app j (A ∩ Vs κ) ↔ opair o x ∈ app j (A' ∩ Vs κ) := by
        refine ⟨fun h => (tr' (hsV A') (hsV A) hoκ).2 (fun y hy => ?_) x h, fun h => (tr (hsV A') (hsV A) hoκ).2 (fun y hy => ?_) x h⟩
        · obtain ⟨h4, h5⟩ := mem_inter.1 hy
          exact mem_inter.2 ⟨(h1 y).2 ⟨hκδV _ (hpκ hoκ h5), h4⟩, hpκ hoκ h5⟩
        · obtain ⟨h4, h5⟩ := mem_inter.1 hy
          exact mem_inter.2 ⟨((h1 y).1 h4).2, ((isTrans_Vs hκO).of_opair_mem h5).2⟩
      rw [h3]
      have h4 := congrArg (opair o x ∈ ·) hagr
      simp only [mem_inter, hx', and_true, eq_iff_iff] at h4
      rw [h4, h1, and_iff_right (hlδV _ hx')]
  obtain ⟨hβκ, -⟩ := key ∅ (empty_mem_lim hlδ)
  exact ⟨κ, hκδ, (hδO.mem hα).mem_of_subset_of_mem hκO (fun z hz => mem_succ.2 (.inl (mem_union.2 (.inl hz)))) hβκ,
    fun l hl => (key l hl).2⟩

theorem IsWoodin.hasStrongEmb {δ : V} (hδ : IsWoodin δ) : HasStrongEmb δ := ⟨hδ.1, fun _ _ hα => hδ.exists_strongEmb hα⟩

end ZFC

end SetModel
