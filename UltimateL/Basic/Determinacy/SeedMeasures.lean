module

public import UltimateL.Basic.Determinacy.Iterations
public import UltimateL.Basic.UniversallyBaire.Threads

/-!
# Measures from the maps of the construction

* `sdm t j Z`: the ultrafilter of the sets `X ⊆ Z` with `t ∈ j(X)`.
* `isCM_sdm`: it is complete for families indexed by elements of `V_κ`, if `j` is the identity on `V_κ`.
* `Nodes.seed`: the sequence `t_s` of the functions of the construction for `s`; `Nodes.seed_restr`: these sequences are compatible with restriction.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 5.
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

/-- `A` contains the subsets of its elements. -/
def PowCl (A : V) : Prop := ∀ x, x ∈ A → ∀ y, y ⊆ x → y ∈ A

/-- A function that is contained in another one is a restriction. -/
theorem eq_rst_of_subset {f w x k Y Y' : V} (hf : IsFunc f x Y) (hw : IsFunc w k Y') (h : w ⊆ f) : k ⊆ x ∧ w = rst f k := by
  have h1 : ∀ {i}, i ∈ k → i ∈ x ∧ app w i = app f i := fun {i} hi => by
    have h2 := h _ (hw.opair_app_mem hi)
    have h3 := (opair_mem_prod.1 (hf.1 _ h2)).1
    exact ⟨h3, (hf.opair_mem_iff h3).1 h2⟩
  have h2 : k ⊆ x := fun i hi => (h1 hi).1
  exact ⟨h2, hw.isFn.ext (hf.rst h2).isFn fun i hi => by rw [hf.app_rst h2 hi, (h1 hi).2]⟩

theorem mem_FinSeq_of_isFunc {k s M : V} (hk : k ∈ (omega : V)) (hs : IsFunc s k M) : s ∈ FinSeq M := mem_FinSeq.2 ⟨k, hk, hs⟩

namespace PEmb

variable {A M j : V} (hj : PEmb j A A M)

include hj

theorem map_FinSeq {Y : V} (hY : Y ∈ A) (hF : FinSeq Y ∈ A) : app j (FinSeq Y) = FinSeq (app j Y) := by
  have h1 := (hj.d0 (p := fun _ c => SeqW (c 0) (c 1) (c 2)) (.seqW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![omega, Y, FinSeq Y])
    (forall_vecCons hj.dom.nat (forall_vecCons hY (forall_vecCons hF forall_vecEmpty)))).2 (seqW_iff.2 rfl)
  change SeqW (app j omega) (app j Y) (app j (FinSeq Y)) at h1
  rw [hj.nat] at h1
  exact seqW_iff.1 h1

theorem fix_nat {i : V} (hi : i ∈ (omega : V)) : app j i = i := hj.fix i (omega_subset_Vs hi)

theorem map_rst {f k x Y : V} (hY : Y ∈ A) (hf : f ∈ A) (hx : x ∈ A) (hk : k ∈ A) (hr : rst f k ∈ A) (h : IsFunc f x Y) (hkx : k ⊆ x) :
    app j (rst f k) = rst (app j f) (app j k) := by
  have h1 := (hj.map_isFunc hf hx hY).2 h
  have h2 := (hj.map_isFunc hr hk hY).2 (h.rst hkx)
  exact (eq_rst_of_subset h1 h2 ((hj.subset_iff hr hf).2 rst_subset)).2

end PEmb

/-! ### The measure of a seed -/

/-- The set of the subsets `X` of `Z` with `t ∈ j(X)`. -/
noncomputable def sdm (t j Z : V) : V := sep (power Z) fun X => t ∈ app j X

@[defn] protected theorem DT.sdm {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => sdm (f c) (g c) (h c) := by
  unfold SetModel.sdm; prove_def

theorem mem_sdm {t j Z X : V} : X ∈ sdm t j Z ↔ X ⊆ Z ∧ t ∈ app j X := by rw [sdm, mem_sep, mem_power]

/-- **The measure of a seed is complete** for families indexed by the sets that the map fixes pointwise. -/
theorem isCM_sdm {A B M j t Z κ : V} (h : GE A B j M) (hA : IsMdl A) (hA' : PowCl A) (hZ : Z ∈ A) (ht : t ∈ app j Z) (hκ : IsOrd κ) (hκB : Vs κ ⊆ B) (hBA : B ⊆ A) :
    IsCM κ Z (sdm t j Z) := by
  have hj := h.emb
  have hsub : ∀ {X}, X ⊆ Z → X ∈ A := fun hX => hA' _ hZ _ hX
  -- families of subsets of `Z` belong to `A`
  have hfam : ∀ {I F}, I ∈ Vs κ → (∀ i, i ∈ I → app F i ⊆ Z) → lam I (app F) ∈ A := fun {I F} hI hF => by
    obtain ⟨Λ, hΛ, h1, h2⟩ := hA.exists_lvl ![I] (forall_vecCons (hBA _ (hκB _ hI)) forall_vecEmpty) Z hZ
    refine hA' _ (hA.trans _ hΛ.mem _ (hΛ.prod_mem (h2 0) (hΛ.pow _ h1))) _ fun p hp => ?_
    obtain ⟨i, hi, rfl⟩ := (mem_lam).1 hp
    exact opair_mem_prod.2 ⟨hi, mem_inter.2 ⟨mem_power.2 (hF i hi), hΛ.full _ h1 _ (hsub (hF i hi)) (hF i hi)⟩⟩
  have hfix : ∀ {I}, I ∈ Vs κ → app j I = I ∧ I ∈ A ∧ ∀ i, i ∈ I → app j i = i ∧ i ∈ A := fun {I} hI =>
    ⟨h.fix _ (hκB _ hI), hBA _ (hκB _ hI), fun i hi => ⟨h.fix _ (hκB _ (isTrans_Vs hκ _ hI _ hi)), hBA _ (hκB _ (isTrans_Vs hκ _ hI _ hi))⟩⟩
  have happ : ∀ {I F i}, I ∈ Vs κ → (∀ i, i ∈ I → app F i ⊆ Z) → i ∈ I → app (app j (lam I (app F))) i = app j (app F i) := fun {I F i} hI hF hi => by
    have h1 := hj.map_app' hA (hfam hI hF) ((hfix hI).2.2 i hi).2
    rw [app_lam hi, ((hfix hI).2.2 i hi).1] at h1
    exact h1.symm
  refine ⟨fun X hX => (mem_sdm.1 hX).1, fun X X' hX hXX' hX' => ?_, fun I F hI hF => ?_, fun I F hI hF hU => ?_⟩
  · have h1 := mem_sdm.1 hX
    exact mem_sdm.2 ⟨hX', (hj.subset_iff (hsub h1.1) (hsub hX')).2 hXX' _ h1.2⟩
  · have hF' : ∀ i, i ∈ I → app F i ⊆ Z := fun i hi => (mem_sdm.1 (hF i hi)).1
    let X : V := sep Z fun y => ∀ i, i ∈ I → y ∈ app F i
    have hX : X ⊆ Z := fun y hy => ((mem_sep).1 hy).1
    have h0 : ∀ y, y ∈ Z → (∀ i, i ∈ I → y ∈ app (lam I (app F)) i) → y ∈ X := fun y hy h2 =>
      (mem_sep).2 ⟨hy, fun i hi => by have := h2 i hi; rwa [app_lam hi] at this⟩
    have h1 := (hj.d0 (p := fun _ c => ∀ y, y ∈ c 0 → (∀ i, i ∈ c 1 → y ∈ app (c 2) i) → y ∈ c 3) (by prove_dl) (c := ![Z, I, lam I (app F), X])
      (forall_vecCons hZ (forall_vecCons (hfix hI).2.1 (forall_vecCons (hfam hI hF') (forall_vecCons (hsub hX) forall_vecEmpty))))).2 h0
    change ∀ y, y ∈ app j Z → (∀ i, i ∈ app j I → y ∈ app (app j (lam I (app F))) i) → y ∈ app j X at h1
    rw [(hfix hI).1] at h1
    exact mem_sdm.2 ⟨hX, h1 t ht fun i hi => by rw [happ hI hF' hi]; exact (mem_sdm.1 (hF i hi)).2⟩
  · let X : V := sep Z fun y => ∃ i, i ∈ I ∧ y ∈ app F i
    have hX : X ⊆ Z := fun y hy => ((mem_sep).1 hy).1
    have h0 : ∀ y, y ∈ X → ∃ i, i ∈ I ∧ y ∈ app (lam I (app F)) i := fun y hy => by
      obtain ⟨i, hi, h2⟩ := ((mem_sep).1 hy).2
      exact ⟨i, hi, by rwa [app_lam hi]⟩
    have h1 := (hj.d0 (p := fun _ c => ∀ y, y ∈ c 2 → ∃ i, i ∈ c 0 ∧ y ∈ app (c 1) i) (by prove_dl) (c := ![I, lam I (app F), X])
      (forall_vecCons (hfix hI).2.1 (forall_vecCons (hfam hI hF) (forall_vecCons (hsub hX) forall_vecEmpty)))).2 h0
    change ∀ y, y ∈ app j X → ∃ i, i ∈ app j I ∧ y ∈ app (app j (lam I (app F))) i at h1
    rw [(hfix hI).1] at h1
    obtain ⟨i, hi, h2⟩ := h1 t (mem_sdm.1 hU).2
    rw [happ hI hF hi] at h2
    exact ⟨i, hi, mem_sdm.2 ⟨hF i hi, h2⟩⟩

/-! ### The seeds of the nodes -/

namespace Nodes

variable {A B D Γ Z R c c' S ν l Y r : V}

/-- The functions of the construction for `s`, with indices below the length of `s`. -/
noncomputable def seed (r s : V) : V := rst (app r s)⟪2⟫ (dom s)

@[defn] protected theorem _root_.SetModel.DT.seed {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => seed (f c) (g c) := by
  unfold SetModel.Nodes.seed; prove_def

theorem isFunc_seed (hr : Nodes A B D Γ Z c S Y ν l r) {s : V} (hs : s ∈ FinSeq S) : IsFunc (seed r s) (dom s) (app (app r s)⟪1⟫ Y) :=
  (hr.func s hs).rst fun _ hz => mem_succ.2 (.inl hz)

theorem seed_mem (hr : Nodes A B D Γ Z c S Y ν l r) (hY : Y ∈ A) (hY' : FinSeq Y ∈ A) {s : V} (hs : s ∈ FinSeq S) : seed r s ∈ app (app r s)⟪1⟫ (FinSeq Y) := by
  rw [(hr.ge s hs).emb.map_FinSeq hY hY']
  exact mem_FinSeq_of_isFunc (mem_FinSeq_dom hs).1 (hr.isFunc_seed hs)

end Nodes

end ZF

section ZFC

variable [IsZFC V]

section

local macro_rules | `(tactic| dl_step) => `(tactic| with_reducible refine D0.memApp ?_ ?_ ?_)

namespace Nodes

variable {A B D Γ Z R c c' S ν l Y r : V}

/-- **The seeds are compatible with restriction.** -/
theorem seed_restr (hr : Nodes A B D Γ Z c S Y ν l r) (hY : Y ∈ A) {X : V} (hX : X ∈ A) {s k : V} (hs : s ∈ FinSeq S) (hk : k ∈ succ (dom s)) :
    rst (app r s)⟪2⟫ k ∈ app (app r s)⟪1⟫ X ↔ seed r (rst s k) ∈ app (app r (rst s k))⟪1⟫ X := by
  have key : ∀ m, m ∈ (omega : V) → ∀ s, IsFunc s m S → ∀ k, k ∈ succ m → (rst (app r s)⟪2⟫ k ∈ app (app r s)⟪1⟫ X ↔
      rst (app r (rst s k))⟪2⟫ k ∈ app (app r (rst s k))⟪1⟫ X) := fun m hm => by
    refine omega_induction (P := fun m => ∀ s, IsFunc s m S → ∀ k, k ∈ succ m → (rst (app r s)⟪2⟫ k ∈ app (app r s)⟪1⟫ X ↔
      rst (app r (rst s k))⟪2⟫ k ∈ app (app r (rst s k))⟪1⟫ X)) (by prove_def) (fun s hs k hk => ?_) (fun m hm ih s hs k hk => ?_) hm
    · obtain rfl : k = ∅ := (mem_succ.1 hk).resolve_left (notMem_empty _)
      rw [hs.rst_self]
    · rcases mem_succ.1 hk with hk | rfl
      · have hsS := mem_FinSeq_of_isFunc (succ_mem_omega hm) hs
        have hms : m ⊆ succ m := fun z hz => mem_succ.2 (.inl hz)
        have hsm := hs.rst hms
        have hsmS := mem_FinSeq_of_isFunc hm hsm
        have hkm : k ⊆ succ m := (isOrd_of_mem_omega (succ_mem_omega hm)).1 _ hk
        have hkm' : k ⊆ m := by
          rcases mem_succ.1 hk with h5 | rfl
          exacts [(isOrd_of_mem_omega hm).1 _ h5, fun _ hz => hz]
        obtain ⟨-, h1, h2, h3, h4, -⟩ := hr.stp s hsS m hs.dom_eq
        have hge := hr.ge _ hsmS
        have hi := h1.pEmb h2
        have hu := hr.func _ hsmS
        rw [hsm.dom_eq] at hu
        have hYM := hge.emb.mem hY
        have hfin : ∀ {f k}, k ∈ (omega : V) → IsFunc f k (app (app r (rst s m))⟪1⟫ Y) → f ∈ (app r (rst s m))⟪0⟫ := fun hk hf =>
          hi.dom.seq _ (mem_FinSeq_of_isFunc hk (hf.isFn.isFunc fun i hi => hge.mdl.trans _ hYM _ (hf.app_mem hi)))
        have hkω := isOrd_omega.1 _ (succ_mem_omega hm) _ hk
        have h5 := hi.map_rst hYM (hfin (succ_mem_omega hm) hu) (hi.dom.fin _ (omega_subset_Vs (succ_mem_omega hm))) (hi.dom.fin _ (omega_subset_Vs hkω))
          (hfin hkω (hu.rst hkm)) hu hkm
        rw [hi.fix_nat hkω, ← h4, rst_rst hkm] at h5
        rw [← h5, h3, app_cmp_of_isFunc hge.emb.func hX, hi.mem_iff (hfin hkω (hu.rst hkm)) (hge.emb.mem hX), ih _ hsm k hk, rst_rst hkm']
      · rw [hs.rst_self]
  obtain ⟨hm, hsf⟩ := mem_FinSeq_dom hs
  rw [seed, (rst_mem_FinSeq hs hk).2]
  exact key _ hm s hsf k hk

end Nodes

end

end ZFC

end SetModel
