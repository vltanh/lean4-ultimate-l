module

public import UltimateL.Basic.Determinacy.UltrapowerLos

/-!
# Embeddings of set models

* `IsDom D M`: `D` is a subset of the model `M` that contains the elements of `V_ω`, the finite sequences of its elements, a level around each of
  its elements, and the satisfaction relations of these levels. For example, `M` itself, or the intersection of `M` with an elementary submodel.
* `PEmb σ D M N`: `σ : D → N` is an elementary map from the part `D` of the model `M` to `N`: it maps levels to levels and preserves the
  satisfaction relations of the levels. This is a property inside `V`.
* `PEmb.d0`: such a map preserves the predicates that are given by bounded formulas.
* `PEmb.of_d0`: conversely, a map that preserves bounded formulas and maps levels to levels is elementary in this sense.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- The satisfaction relation of `Q` as a function on the codes of formulas. -/
noncomputable def SatF (Q : V) : V := lam (Vs omega) (Sat Q)

@[defn] protected theorem DT.SatF {f : (Fin n → V) → V} (hf : DT f) : DT fun c => SatF (f c) := by unfold SetModel.SatF; prove_def

theorem app_SatF {Q c : V} (hc : c ∈ Vs (omega : V)) : app (SatF Q) c = Sat Q c := by rw [SatF, app_lam hc]

/-- `D` is a part of the model `M` on which elementary maps can be defined. -/
structure IsDom (D M : V) : Prop where
  sub : D ⊆ M
  fin : Vs omega ⊆ D
  nat : omega ∈ D
  codes : Vs omega ∈ D
  seq : FinSeq D ⊆ D
  sat : ∀ Q, Q ∈ D → IsLvl M Q → SatF Q ∈ D
  lvl : ∀ x, x ∈ D → ∃ Q, Q ∈ D ∧ IsLvl M Q ∧ x ∈ Q

theorem isDom_iff {D M : V} : IsDom D M ↔ D ⊆ M ∧ Vs omega ⊆ D ∧ omega ∈ D ∧ Vs omega ∈ D ∧ FinSeq D ⊆ D ∧ (∀ Q, Q ∈ D → IsLvl M Q → SatF Q ∈ D) ∧
    ∀ x, x ∈ D → ∃ Q, Q ∈ D ∧ IsLvl M Q ∧ x ∈ Q :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

@[defn] protected theorem DP.isDom {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsDom (f c) (g c) :=
  (by prove_def : DP fun c => _).congr fun _ => isDom_iff

/-- `σ` is an elementary map from the part `D` of `M` to `N`. -/
structure PEmb (σ D M N : V) : Prop where
  dom : IsDom D M
  func : IsFunc σ D N
  fix : ∀ c, c ∈ Vs (omega : V) → app σ c = c
  nat : app σ omega = omega
  codes : app σ (Vs omega) = Vs omega
  lvl : ∀ Q, Q ∈ D → IsLvl M Q → IsLvl N (app σ Q)
  el : ∀ Q, Q ∈ D → IsLvl M Q → ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq D → s ∈ FinSeq Q → (s ∈ Sat Q c ↔ cmp σ s ∈ Sat (app σ Q) c)

theorem pEmb_iff {σ D M N : V} : PEmb σ D M N ↔ IsDom D M ∧ IsFunc σ D N ∧ (∀ c, c ∈ Vs (omega : V) → app σ c = c) ∧ app σ omega = omega ∧
    app σ (Vs omega) = Vs omega ∧ (∀ Q, Q ∈ D → IsLvl M Q → IsLvl N (app σ Q)) ∧
    ∀ Q, Q ∈ D → IsLvl M Q → ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq D → s ∈ FinSeq Q → (s ∈ Sat Q c ↔ cmp σ s ∈ Sat (app σ Q) c) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

@[defn] protected theorem DP.pEmb {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => PEmb (f₁ c) (f₂ c) (f₃ c) (f₄ c) := (by prove_def : DP fun c => _).congr fun _ => pEmb_iff

/-- A set model is a part of itself. -/
theorem IsMdl.isDom {M : V} (h : IsMdl M) (h0 : ∃ x, x ∈ M) : IsDom M M := by
  obtain ⟨x, hx⟩ := h0
  obtain ⟨Q, hQ, -⟩ := h.lvl x hx
  have h1 := h.trans _ hQ.mem
  refine ⟨Subset.refl _, fun z hz => h1 _ (hQ.trans _ hQ.codes _ hz), h1 _ hQ.nat, h1 _ hQ.codes, fun s hs => ?_, fun Q _ hQ => hQ.sat, fun x hx => ?_⟩
  · obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
    refine omega_induction (P := fun k => ∀ s, IsFunc s k M → s ∈ M) (by prove_def) (fun s hs => ?_) (fun k hk ih s hs => ?_) hk s hs
    · rw [show s = ∅ from eq_empty_iff.2 fun p hp => by obtain ⟨a, _, ha, -, -⟩ := mem_prod.1 (hs.1 p hp); exact notMem_empty a ha]
      exact h1 _ hQ.empty_mem
    · have h2 := ih _ (hs.rst fun i hi => mem_succ.2 (.inl hi))
      have h3 := hs.app_mem (mem_succ.2 (.inr rfl))
      obtain ⟨L, hL, h4, h5⟩ := h.exists_lvl ![app s k] (forall_vecCons h3 forall_vecEmpty) _ h2
      have h6 := hL.union_mem h4 (hL.pair _ (hL.opair_mem (hL.nat_mem hk) (h5 0)) _ (hL.opair_mem (hL.nat_mem hk) (h5 0)))
      convert h.trans _ hL.mem _ h6 using 1
      refine SetModel.ext fun p => ?_
      rw [mem_union, mem_upair, or_self]
      constructor
      · intro hp
        obtain ⟨i, y, hi, hy, rfl⟩ := mem_prod.1 (hs.1 p hp)
        rcases mem_succ.1 hi with hi | rfl
        · refine .inl (((hs.rst fun i hi => mem_succ.2 (.inl hi)).opair_mem_iff hi).2 ?_)
          rw [hs.app_rst (fun i hi => mem_succ.2 (.inl hi)) hi, (hs.opair_mem_iff (mem_succ.2 (.inl hi))).1 hp]
        · exact .inr (by rw [(hs.opair_mem_iff (mem_succ.2 (.inr rfl))).1 hp]; rfl)
      · rintro (hp | rfl)
        · exact rst_subset _ hp
        · exact hs.opair_app_mem (mem_succ.2 (.inr rfl))
  · obtain ⟨Q, hQ, h2⟩ := h.lvl x hx; exact ⟨Q, hQ.mem, hQ, h2⟩

namespace PEmb

variable {σ D M N : V} (h : PEmb σ D M N)

include h

/-- Finitely many elements of the domain belong to one level. -/
theorem exists_lvl {k : ℕ} {c : Fin k → V} (hc : ∀ i, c i ∈ D) : ∃ Q, Q ∈ D ∧ IsLvl M Q ∧ ∀ i, c i ∈ Q := by
  obtain ⟨Q, hQ, h1, h2⟩ := h.dom.lvl _ (h.dom.seq _ (sq_mem_FinSeq hc))
  refine ⟨Q, hQ, h1, fun i => ?_⟩
  have h3 := h1.app_mem h2 (h1.nat_mem (num_mem_omega i))
  rwa [app_sq hc] at h3

theorem realize {k : ℕ} (φ : L.BoundedFormula Empty k) {Q : V} (hQ : Q ∈ D) (hQ' : IsLvl M Q) {c : Fin k → V} (hc : ∀ i, c i ∈ D) (hcQ : ∀ i, c i ∈ Q) :
    (∀ i, app σ (c i) ∈ app σ Q) ∧ (RIn (app σ Q) φ (fun i => app σ (c i)) ↔ RIn Q φ c) := by
  have h1 := cmp_sq h.func hc
  have h2 := h.el Q hQ hQ' _ (code_mem_Vs (φ.imp φ)) _ (sq_mem_FinSeq hc) (sq_mem_FinSeq hcQ)
  have h3 : sq c ∈ Sat Q (code (φ.imp φ)) := (sq_mem_Sat _ hcQ).2 fun h => h
  have h4 := Sat_subset _ _ _ (h2.1 h3)
  rw [h1] at h4
  obtain ⟨m, hm, h5⟩ := mem_FinSeq.1 h4
  have h6 : num k = m := by
    rw [← h5.dom_eq, (isFunc_sq (c := fun i => app σ (c i)) fun i => h.func.app_mem (hc i)).dom_eq]
  have h7 : ∀ i, app σ (c i) ∈ app σ Q := fun i => by
    have := h5.app_mem (h6 ▸ num_mem_num i.2)
    rwa [app_sq fun i => h.func.app_mem (hc i)] at this
  refine ⟨h7, ?_⟩
  rw [← sq_mem_Sat φ hcQ, ← sq_mem_Sat φ h7, ← h1]
  exact (h.el Q hQ hQ' _ (code_mem_Vs φ) _ (sq_mem_FinSeq hc) (sq_mem_FinSeq hcQ)).symm

/-- An elementary map preserves bounded formulas. -/
theorem d0 {k : ℕ} {p : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hp : D0 p) {c : Fin k → V} (hc : ∀ i, c i ∈ D) :
    p ⟨V⟩ (fun i => app σ (c i)) ↔ p ⟨V⟩ c := by
  obtain ⟨φ, hφ, h1⟩ := hp
  obtain ⟨Q, hQ, hQ', h2⟩ := h.exists_lvl hc
  obtain ⟨h3, h4⟩ := h.realize φ hQ hQ' hc h2
  have h5 := (setEmb hQ'.trans).realize_delta0 hφ fun i => ⟨c i, h2 i⟩
  have h6 := (setEmb (h.lvl Q hQ hQ').trans).realize_delta0 hφ fun i => ⟨app σ (c i), h3 i⟩
  rw [h1, h1]
  refine (h6.trans ?_).trans h5.symm
  rw [← rIn_iff, ← rIn_iff]
  exact h4

end PEmb

/-- A map that preserves bounded formulas and maps levels to levels is elementary. -/
theorem PEmb.of_d0 {σ D M N : V} (hD : IsDom D M) (hM : IsTrans M) (hσ : IsFunc σ D N) (h1 : ∀ c, c ∈ Vs (omega : V) → app σ c = c) (h2 : app σ omega = omega)
    (h3 : app σ (Vs omega) = Vs omega) (h4 : ∀ Q, Q ∈ D → IsLvl M Q → IsLvl N (app σ Q))
    (h5 : ∀ {k : ℕ} {p : ∀ A : ZModel.{u}, (Fin k → A) → Prop}, D0 p → ∀ c : Fin k → V, (∀ i, c i ∈ D) → (p ⟨V⟩ (fun i => app σ (c i)) ↔ p ⟨V⟩ c)) :
    PEmb σ D M N := by
  refine ⟨hD, hσ, h1, h2, h3, h4, fun Q hQ hQM c hc s hs hsQ => ?_⟩
  have hO : ∀ {k}, k ∈ (omega : V) → k ∈ Vs (omega : V) := fun hk => (SetModel.mem_Vs isOrd_omega).2 (by rwa [rk_ord (isOrd_omega.mem hk)])
  have hnum : ∀ k : ℕ, (num k : V) ∈ D := fun k => hD.fin _ (hO (num_mem_omega k))
  have hSD := hD.sat Q hQ hQM
  -- the image of the satisfaction relation
  have key : app σ (SatF Q) = SatF (app σ Q) := by
    obtain ⟨L, hL, hLM, hL'⟩ := hD.lvl _ (hD.seq _ (sq_mem_FinSeq (c := ![Q, SatF Q]) (forall_vecCons hQ (forall_vecCons hSD forall_vecEmpty))))
    have h6 : ∀ i : Fin 2, ![Q, SatF Q] i ∈ L := fun i => by
      have := hLM.app_mem hL' (hLM.nat_mem (num_mem_omega i))
      rwa [app_sq (M := D) (forall_vecCons hQ (forall_vecCons hSD forall_vecEmpty))] at this
    have hQL := (IsLvl.iff_of_mem hM hLM (h6 0)).1 hQM
    have h7 := (h5 (p := fun _ c => ∃ F, F ∈ c 6 ∧ SeqW (c 4) (c 7) F ∧ SatW (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 7) F (c 8))
      (.bex ⟨_, fun _ _ => rfl⟩ (.and (.seqW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.satW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
        ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))
      ![∅, succ ∅, succ (succ ∅), succ (succ (succ ∅)), omega, Vs omega, L, Q, SatF Q]
      (forall_vecCons (hnum 0) (forall_vecCons (hnum 1) (forall_vecCons (hnum 2) (forall_vecCons (hnum 3) (forall_vecCons hD.nat (forall_vecCons hD.codes
        (forall_vecCons hL (forall_vecCons hQ (forall_vecCons hSD forall_vecEmpty)))))))))).2 ⟨FinSeq Q, hQL.finSeq, seqW_iff.2 rfl, (satW_iff hQL.empty_mem).2 rfl⟩
    obtain ⟨F, -, h8, h9⟩ := h7
    change SeqW (app σ omega) (app σ Q) F at h8
    change SatW (app σ (num 0)) (app σ (num 1)) (app σ (num 2)) (app σ (num 3)) (app σ omega) (app σ (Vs omega)) (app σ Q) F (app σ (SatF Q)) at h9
    rw [h2] at h8 h9
    rw [h3, h1 _ (hO (num_mem_omega 0)), h1 _ (hO (num_mem_omega 1)), h1 _ (hO (num_mem_omega 2)), h1 _ (hO (num_mem_omega 3))] at h9
    obtain rfl := seqW_iff.1 h8
    exact (satW_iff (h4 Q hQ hQM).empty_mem).1 h9
  have h6 := hD.seq s hs
  obtain ⟨k, hk, hsk⟩ := mem_FinSeq.1 hs
  have h7 : app σ s = cmp σ s := by
    have h8 := (h5 (p := fun _ c => IsFn (c 0) (c 1)) (.isFn ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ![s, k] (forall_vecCons h6 (forall_vecCons (hD.fin _ (hO hk)) forall_vecEmpty))).2 hsk.isFn
    change IsFn (app σ s) (app σ k) at h8
    rw [h1 k (hO hk)] at h8
    rw [SetModel.cmp, hsk.dom_eq]
    refine h8.ext (isFn_lam _) fun i hi => ?_
    have hiω := isOrd_omega.1 k hk i hi
    have h9 := (h5 (p := fun _ c => c 2 = app (c 0) (c 1)) (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ![s, i, app s i]
      (forall_vecCons h6 (forall_vecCons (hD.fin _ (hO hiω)) (forall_vecCons (hsk.app_mem hi) forall_vecEmpty)))).2 rfl
    change app σ (app s i) = app (app σ s) (app σ i) at h9
    rw [h1 i (hO hiω)] at h9
    rw [app_lam hi, h9]
  have h8 := h5 (p := fun _ c => c 2 ∈ app (c 0) (c 1)) (.memApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) ![SatF Q, c, s]
    (forall_vecCons hSD (forall_vecCons (hD.fin _ hc) (forall_vecCons h6 forall_vecEmpty)))
  change app σ s ∈ app (app σ (SatF Q)) (app σ c) ↔ s ∈ app (SatF Q) c at h8
  rw [h1 c hc, key, app_SatF hc, app_SatF hc, h7] at h8
  exact h8.symm

end SetModel
