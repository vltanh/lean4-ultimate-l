module

public import UltimateL.Basic.Determinacy.AxiomOfDeterminacy
public import UltimateL.Basic.Determinacy.RealFormulas
public import UltimateL.Basic.SetTheory.ConstructibleChoice

/-!
# Definability from a real and ordinals in `L(A, ℝ)`

Let `A` be a set of reals. `IsODR A z` says that `z` is ordinal definable from `⟨A, r⟩` for some real `r`.

* `isODR_of_inL`: every element of `L(A, ℝ)` has this property, and `InL.isODR` is the same statement in the sense of `L(A, ℝ)`. In terms of codes, each element is
  `odc ⟨A, r⟩ α β n` for a real `r`, ordinals `α`, `β` and a number `n` (`IsODR.exists_odc`).
* `EndEmb.dc_of_isODR`: let a transitive submodel `W` of a model of ZFC contain all reals, and let every element of `W` be definable in `W` from a fixed set, a real and
  ordinals. Then `W` satisfies the axiom of dependent choice.
* `InL.dc`: **`L(A, ℝ)` satisfies DC** when the axiom of choice holds in the universe.

## References

* R. M. Solovay, *The independence of DC from AD*, Cabal Seminar 76-77 (1978), 171-183.
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Definability from a real and ordinals -/

/-- The set `z` is ordinal definable from `A` and a real. -/
def IsODR (A z : V) : Prop := ∃ r, r ∈ Rl V ∧ IsOD (opair A r) z

@[defn] protected theorem DP.isODR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsODR (f c) (g c) := by unfold SetModel.IsODR; prove_def

@[defnu] protected theorem UP.isODR {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UP fun A c => IsODR (f A c) (g A c) := by
  unfold SetModel.IsODR; prove_up

namespace IsODR

variable {A z r s : V}

theorem of_jn_left (hr : r ∈ Rl V) (hs : s ∈ Rl V) (h : IsOD (opair A r) z) : IsOD (opair A (jn r s)) z := by
  have h1 : IsOD (jn r s) r := by simpa [evn_jn hr hs] using IsOD.op₁ (F := fun _ x => evn x) (by prove_up) (.self (jn r s))
  exact ((IsOD.of_opair_left (.self A)).opair (.of_opair_right h1)).trans h

theorem of_jn_right (hr : r ∈ Rl V) (hs : s ∈ Rl V) (h : IsOD (opair A s) z) : IsOD (opair A (jn r s)) z := by
  have h1 : IsOD (jn r s) s := by simpa [odd_jn hr hs] using IsOD.op₁ (F := fun _ x => odd x) (by prove_up) (.self (jn r s))
  exact ((IsOD.of_opair_left (.self A)).opair (.of_opair_right h1)).trans h

/-- One real serves for finitely many sets. -/
theorem exists_real : ∀ {k : ℕ} {c : Fin k → V}, (∀ i, IsODR A (c i)) → ∃ r, r ∈ Rl V ∧ ∀ i, IsOD (opair A r) (c i)
  | 0, _, _ => ⟨cstR ∅, cstR_mem empty_mem_omega, fun i => i.elim0⟩
  | k + 1, c, h => by
      obtain ⟨r, hr, h1⟩ := exists_real (c := Fin.init c) fun i => h i.castSucc
      obtain ⟨s, hs, h2⟩ := h (Fin.last k)
      exact ⟨jn r s, jn_mem hr hs, Fin.lastCases (of_jn_right hr hs h2) fun i => of_jn_left hr hs (h1 i)⟩

/-- **Closure under uniformly definable functions.** -/
theorem of_UT {k : ℕ} {f : ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : UT f) {c : Fin k → V} (hc : ∀ i, IsODR A (c i)) : IsODR A (f ⟨V⟩ c) :=
  let ⟨r, hr, h⟩ := exists_real hc; ⟨r, hr, .of_UT hf h⟩

theorem of_isOD (h : IsOD A z) : IsODR A z := ⟨cstR ∅, cstR_mem empty_mem_omega, .of_opair_left h⟩

theorem real (hr : r ∈ Rl V) : IsODR A r := ⟨r, hr, .of_opair_right (.self r)⟩

theorem op₂ {F : ∀ A : ZModel.{u}, A → A → A} (hF : UT fun A (c : Fin 2 → A) => F A (c 0) (c 1)) {x y : V} (hx : IsODR A x) (hy : IsODR A y) :
    IsODR A (F ⟨V⟩ x y) := of_UT hF (c := ![x, y]) fun i => by fin_cases i <;> [exact hx; exact hy]

theorem exists_odc (h : IsODR A z) : ∃ r α β n, r ∈ Rl V ∧ IsOrd α ∧ IsOrd β ∧ n ∈ (omega : V) ∧ z = odc (opair A r) α β n :=
  let ⟨r, hr, h⟩ := h; let ⟨α, β, n, hα, hβ, hn, h⟩ := h.exists_odc; ⟨r, α, β, n, hr, hα, hβ, hn, h⟩

/-- Finite sequences of sets that are definable from a real and ordinals. -/
theorem of_mem_FinSeq {M : V} (hM : ∀ x, x ∈ M → IsODR A x) (hs : s ∈ FinSeq M) : IsODR A s := by
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  refine omega_induction (P := fun k => ∀ s, IsFunc s k M → IsODR A s) (by prove_def) (fun s hs => ?_) (fun k hk ih s hs => ?_) hk s hs
  · rw [show s = ∅ from eq_empty_iff.2 fun p hp => by
      obtain ⟨a, b, ha, -, -⟩ := mem_prod.1 (hs.1 p hp)
      exact notMem_empty a ha]
    exact of_isOD .empty
  · have hk1 : k ∈ succ k := mem_succ.2 (.inr rfl)
    have hsub : k ⊆ succ k := fun i hi => mem_succ.2 (.inl hi)
    have h1 := hs.rst hsub
    have h2 : snoc (rst s k) (app s k) = s := (isFunc_snoc h1 (hs.app_mem hk1)).ext hs fun i hi => by
      rcases mem_succ.1 hi with hi | rfl
      · rw [app_snoc_of_mem h1 (hs.app_mem hk1) hi, hs.app_rst hsub hi]
      · rw [app_snoc_last h1 (hs.app_mem hk1)]
    rw [← h2]
    exact op₂ (F := fun _ s x => snoc s x) (by prove_up) (ih _ h1) (hM _ (hs.app_mem hk1))

end IsODR

/-- **Every element of `L(A, ℝ)` is definable from `A`, a real and ordinals.** -/
theorem isODR_of_inL {A z : V} (hA : A ⊆ Rl V) (h : InL (opair A (Rl V)) z) : IsODR A z := by
  have hAA : IsODR A A := .of_isOD (.self A)
  have hRl : IsODR A (Rl V) := .of_isOD (IsOD.of_UT (f := fun A (_ : Fin 0 → A) => Rl A) (by prove_up) (c := Fin.elim0) fun i => i.elim0)
  have hX : IsODR A (opair A (Rl V)) := .op₂ (F := fun _ x y => opair x y) (by prove_up) hAA hRl
  -- the transitive closure of the pair
  have hbase : ∀ z, z ∈ tc (upair (opair A (Rl V)) (opair A (Rl V))) → IsODR A z := fun z hz => by
    let T : V := upair (opair A (Rl V)) (opair A (Rl V)) ∪ (opair A (Rl V) ∪ (upair A (Rl V) ∪ (Rl V ∪ Vs omega)))
    have hT : ∀ z, z ∈ T ↔ z = opair A (Rl V) ∨ (z = upair A A ∨ z = upair A (Rl V)) ∨ (z = A ∨ z = Rl V) ∨ z ∈ Rl V ∨ z ∈ Vs (omega : V) := fun z => by
      simp only [T, mem_union, mem_upair, or_self, opair]
    have h1 : z ∈ T := tc_subset (fun y hy w hw => ?_) (fun w hw => (hT w).2 (.inl (by simpa using hw))) z hz
    · rcases (hT z).1 h1 with rfl | (rfl | rfl) | (rfl | rfl) | h | h
      · exact hX
      · exact .op₂ (F := fun _ x y => upair x y) (by prove_up) hAA hAA
      · exact .op₂ (F := fun _ x y => upair x y) (by prove_up) hAA hRl
      · exact hAA
      · exact hRl
      · exact .real h
      · exact .of_isOD (.of_mem_Vs_omega h)
    · rw [hT] at hy ⊢
      rcases hy with rfl | (rfl | rfl) | (rfl | rfl) | hy | hy
      · unfold opair at hw; rw [mem_upair] at hw; tauto
      · rw [mem_upair, or_self] at hw; tauto
      · rw [mem_upair] at hw; tauto
      · exact .inr (.inr (.inr (.inl (hA w hw))))
      · exact .inr (.inr (.inr (.inl hw)))
      · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 ((mem_Rl.1 hy).1 w hw)
        exact .inr (.inr (.inr (.inr (opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega ha) (ord_mem_Vs isLim_omega hb)))))
      · exact .inr (.inr (.inr (.inr (isTrans_Vs isOrd_omega y hy w hw))))
  obtain ⟨α, hα, hz⟩ := h
  refine IsOrd.induction (P := fun α => ∀ z, z ∈ Lv (opair A (Rl V)) α → IsODR A z) (fun α hα ih z hz => ?_) hα (by prove_def) z hz
  rcases mem_Lv.1 hz with hz | ⟨β, hβ, hz⟩
  · exact hbase z hz
  · obtain ⟨hzM, c, hc, s, hs, h1⟩ := mem_PDef.1 hz
    have h2 : z = sep (Lv (opair A (Rl V)) β) fun x => snoc s x ∈ Sat (Lv (opair A (Rl V)) β) c :=
      ext fun x => by rw [mem_sep]; exact ⟨fun hx => ⟨hzM x hx, (h1 x (hzM x hx)).1 hx⟩, fun hx => (h1 x hx.1).2 hx.2⟩
    rw [h2]
    refine IsODR.of_UT (f := fun _ d => sep (Lv (d 0) (d 1)) fun x => snoc (d 2) x ∈ Sat (Lv (d 0) (d 1)) (d 3)) (by prove_up)
      (c := ![opair A (Rl V), β, s, c]) fun i => ?_
    fin_cases i
    · exact hX
    · exact .of_isOD (.ord (hα.mem hβ))
    · exact .of_mem_FinSeq (ih β hβ) hs
    · exact .of_isOD (.of_mem_Vs_omega hc)

/-! ### `L(A, ℝ)` from inside -/

section Inner

variable {A : V}

/-- `A` as an element of `L(A, ℝ)`. -/
def InL.set (A : V) : classSub (InL (opair A (Rl V))) := ⟨A, inL_left _ _⟩

@[simp] theorem InL.coe_set (A : V) : (InL.set A : V) = A := rfl

/-- The reals are in `L(A, ℝ)`. -/
theorem InL.exists_real (A : V) {x : V} (hx : x ∈ Rl V) : ∃ y, InL.emb (opair A (Rl V)) y = x := ⟨⟨x, (inL_right _ _).mem hx⟩, rfl⟩

/-- The set of the reals of `L(A, ℝ)` is `ℝ`. -/
theorem InL.coe_Rl (A : V) : (Rl (classSub (InL (opair A (Rl V)))) : V) = Rl V :=
  (InL.emb (opair A (Rl V))).eq_of (x := Rl _) fun u => by
    constructor
    · intro hu
      obtain ⟨y, rfl⟩ := InL.exists_real A hu
      exact ⟨y, (EndEmb.mem_Rl_iff _).1 hu, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (EndEmb.mem_Rl_iff _).2 hy

/-- `V = L(A, ℝ)` holds in `L(A, ℝ)`. -/
theorem InL.forall_set (A : V) (x : classSub (InL (opair A (Rl V)))) : InL (opair (InL.set A) (Rl _)) x := by
  have h1 : opair (InL.set A) (Rl _) = InL.base (opair A (Rl V)) := (InL.emb (opair A (Rl V))).inj (by
    rw [EndEmb.map_opair, InL.emb_apply, InL.emb_apply, InL.coe_Rl]; rfl)
  rw [h1]; exact InL.forall_base _ x

/-- **In `L(A, ℝ)` every set is definable from `A`, a real and ordinals.** -/
theorem InL.isODR (hA : A ⊆ Rl V) (x : classSub (InL (opair A (Rl V)))) : IsODR (InL.set A) x := by
  refine isODR_of_inL ?_ (InL.forall_set A x)
  rw [← (InL.emb (opair A (Rl V))).subset_iff, InL.emb_apply, InL.emb_apply, InL.coe_Rl]; exact hA

end Inner

/-- `L(X)` is closed under pairs. -/
theorem InL.opair_mem {X x y : V} (hx : InL X x) (hy : InL X y) : InL X (opair x y) := by
  have h := (SetModel.opair (⟨x, hx⟩ : classSub (InL X)) ⟨y, hy⟩).2
  rwa [show ((SetModel.opair (⟨x, hx⟩ : classSub (InL X)) ⟨y, hy⟩ : classSub (InL X)) : V) = SetModel.opair x y from (InL.emb X).map_opair _ _] at h

/-- For a universally Baire set `A`, `L(A, ℝ)` is contained in `L(ℝ, Γ^∞)`. -/
theorem IsUB.inL {A x : V} (hA : IsUB A) (h : InL (opair A (Rl V)) x) : InL (opair (Rl V) (uBs V)) x :=
  InL.trans (InL.opair_mem ((inL_right _ _).mem (mem_uBs.2 hA)) (inL_left _ _)) h

/-! ### Dependent choice -/

/-- **Dependent choice in a submodel with all reals.** Let `W` be a transitive submodel of a model of ZFC that contains all reals, and let every element of `W` be definable
in `W` from `A`, a real and ordinals. Then `W` satisfies DC. -/
theorem EndEmb.dc_of_isODR {U : Type v} [L.Structure U] [IsZFC U] (e : EndEmb V U) (hR : ∀ x, x ∈ Rl U → ∃ y, e y = x) {A : V} (h : ∀ x : V, IsODR A x) :
    DC V := by
  intro S R x₀ hx₀ hS
  -- the first successor of `b` that is definable from `r`
  obtain ⟨F, hF⟩ : ∃ F : V → V → V, F = fun r b => pick (opair A r) fun y => y ∈ S ∧ opair b y ∈ R := ⟨_, rfl⟩
  have hFd : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) := fun hf hg => by subst hF; prove_def
  have hF1 : ∀ b, b ∈ S → ∃ r, r ∈ Rl V ∧ F r b ∈ S ∧ opair b (F r b) ∈ R := fun b hb => by
    obtain ⟨y, hy, hby⟩ := hS b hb
    obtain ⟨r, hr, h1⟩ := h y
    subst hF
    exact ⟨r, hr, (pick_spec (P := opair A r) (𝒜 := fun y => y ∈ S ∧ opair b y ∈ R) ⟨y, h1, hy, hby⟩).1⟩
  -- the pairs of a real and an element of `S`, with the step from one to the next
  obtain ⟨Q, hQ⟩ : ∃ Q : V, ∀ r b r' b', opair (opair r b) (opair r' b') ∈ Q ↔
      ((r ∈ Rl V ∧ b ∈ S) ∧ r' ∈ Rl V ∧ b' ∈ S) ∧ b' = F r' b ∧ opair b b' ∈ R :=
    ⟨sep (prod (prod (Rl V) S) (prod (Rl V) S)) fun p => psnd (psnd p) = F (pfst (psnd p)) (psnd (pfst p)) ∧ opair (psnd (pfst p)) (psnd (psnd p)) ∈ R,
      fun r b r' b' => by rw [mem_sep]; simp [opair_mem_prod]⟩
  obtain ⟨f, hf, hf0, hf1⟩ := exists_dc (S := e (prod (Rl V) S)) (s₀ := e (opair (cstR ∅) x₀)) (R := fun _ p q => opair p q ∈ e Q) (by prove_def)
    (e.mem_iff.2 (opair_mem_prod.2 ⟨cstR_mem empty_mem_omega, hx₀⟩)) fun k _ p hp => by
      obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
      obtain ⟨r, b, hr, hb, rfl⟩ := mem_prod.1 hp'
      obtain ⟨r', hr', h1, h2⟩ := hF1 b hb
      exact ⟨e (opair r' (F r' b)), e.mem_iff.2 (opair_mem_prod.2 ⟨hr', h1⟩), by
        rw [← e.map_opair, e.mem_iff, hQ]; exact ⟨⟨⟨hr, hb⟩, hr', h1⟩, rfl, h2⟩⟩
  have hf2 : ∀ m, m ∈ (omega : V) → ∃ r b r' b', app f (e m) = e (opair r b) ∧ app f (e (succ m)) = e (opair r' b') ∧ r' ∈ Rl V ∧ b ∈ S ∧ b' = F r' b ∧ opair b b' ∈ R :=
    fun m hm => by
      obtain ⟨p, hp, h1⟩ := e.mem_map.1 (hf.app_mem (e.mem_omega_iff.2 hm))
      obtain ⟨q, hq, h2⟩ := e.mem_map.1 (hf.app_mem (e.mem_omega_iff.2 (succ_mem_omega hm)))
      obtain ⟨r, b, hr, hb, rfl⟩ := mem_prod.1 hp
      obtain ⟨r', b', hr', hb', rfl⟩ := mem_prod.1 hq
      have h3 := hf1 _ (e.mem_omega_iff.2 hm)
      rw [← e.map_succ, h1, h2, ← e.map_opair, e.mem_iff, hQ] at h3
      exact ⟨r, b, r', b', h1, h2, hr', hb, h3.2⟩
  -- one real codes the reals, and the sequence is defined from it by recursion
  obtain ⟨z, hz, hz'⟩ := exists_sc_of (F := fun k => pfst (app f k)) fun k hk => by
    obtain ⟨p, hp, h1⟩ := e.mem_map.1 (hf.app_mem hk)
    obtain ⟨r, b, hr, hb, rfl⟩ := mem_prod.1 hp
    rw [h1, e.map_opair, pfst_opair]; exact e.mem_Rl_iff.2 hr
  obtain ⟨z, rfl⟩ := hR z hz
  obtain ⟨g, hg, hg0, hg1⟩ := exists_rec_omega x₀ (T := fun k b => F (sc z (succ k)) b) (by prove_def)
  have key : ∀ k, k ∈ (omega : U) → app (e g) k = psnd (app f k) := fun k hk => by
    refine omega_induction (P := fun k => app (e g) k = psnd (app f k)) (by prove_def) ?_ (fun k hk ih => ?_) hk
    · rw [hf0, e.map_opair, psnd_opair, ← e.map_empty, ← e.map_app, hg0]
    · obtain ⟨m, hm, rfl⟩ := e.exists_omega hk
      obtain ⟨r, b, r', b', h1, h2, -, -, h3, -⟩ := hf2 m hm
      have h4 : app g m = b := e.inj (by rw [e.map_app, ih, h1, e.map_opair, psnd_opair])
      have h5 : sc z (succ m) = r' := e.inj (by
        have h6 : e (sc z (succ m)) = sc (e z) (e (succ m)) := e.map_row _ _
        rw [h6, hz' _ (e.mem_omega_iff.2 (succ_mem_omega hm)), h2, e.map_opair, pfst_opair])
      rw [← e.map_succ, ← e.map_app, hg1 m hm, h2, e.map_opair, psnd_opair, h4, h5, h3]
  have hg2 : ∀ m, m ∈ (omega : V) → ∀ r b, app f (e m) = e (opair r b) → app g m = b := fun m hm r b h1 =>
    e.inj (by rw [e.map_app, key _ (e.mem_omega_iff.2 hm), h1, e.map_opair, psnd_opair])
  refine ⟨g, hg.isFunc fun m hm => ?_, hg0, fun m hm => ?_⟩
  · obtain ⟨r, b, -, -, h1, -, -, hb, -⟩ := hf2 m hm
    rwa [hg2 m hm r b h1]
  · obtain ⟨r, b, r', b', h1, h2, -, -, -, h3⟩ := hf2 m hm
    rwa [hg2 m hm r b h1, hg2 _ (succ_mem_omega hm) r' b' h2]

/-- **`L(A, ℝ)` satisfies the axiom of dependent choice** when the axiom of choice holds in the universe. -/
theorem InL.dc {V : Type u} [L.Structure V] [IsZFC V] {A : V} (hA : A ⊆ Rl V) : DC (classSub (InL (opair A (Rl V)))) :=
  (InL.emb (opair A (Rl V))).dc_of_isODR (fun _ hx => InL.exists_real A hx) (InL.isODR hA)

end SetModel
