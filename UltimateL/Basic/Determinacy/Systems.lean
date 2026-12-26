module

public import UltimateL.Basic.Determinacy.FlipSets
public import UltimateL.Basic.Determinacy.Games
public import UltimateL.Basic.SetTheory.LeastLevel
public import UltimateL.Basic.UniversallyBaire.SystemTrees

/-!
# Homogeneity systems

A homogeneity system with support `κ` assigns ultrafilters on the finite sequences of elements of `κ` to the nodes of a tree of finite sequences of numbers. Everything is
proved in ZF.

* `IsCohSeq κ U`: `U` is a coherent sequence of ultrafilters `U_n` on `FinSeq κ`, with the sequences of length `n` in `U_n`. `IsCohSeq.cc_iff`: it is countably complete (`CC`) if
  and only if all sets `B_n ∈ U_n` have a common thread `t : ω → κ`, with `t ↾ n ∈ B_n` for all `n`.
* `IsSys κ ν`: `ν` is a partial homogeneity system, defined on a nonempty tree `dom ν` of finite sequences of numbers. `SS ν`: the set of the reals `x` with all `x ↾ n` in `dom ν`, for
  which the sequence `⟨ν_{x ↾ n}⟩` is countably complete (`IsSys.mem_SS_iff`).
* `pushSys κ κ' ν`: the same system with a larger support (`IsSys.push`, `SS_pushSys`).
* `fullSys κ`: the system of the principal ultrafilters at the zero sequences (`isSys_fullSys`, `SS_fullSys`: it defines the set of all reals).
* `glueSys ν ν'`: the system `ν` at the sequences that begin with `0` and `ν'` at the others (`IsSys.glue`, `SS_glueSys`).

All of them are defined by the same formulas in all models of ZF.

## References

* J. R. Steel, *The derived model theorem*, Logic Colloquium 2006, Section 7.
* P. B. Larson, *Extensions of the axiom of determinacy*, Chapter 13.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Coherent sequences of ultrafilters -/

/-- `U_n` is an ultrafilter on the finite sequences of elements of `κ` that contains the set of the sequences of length `n`, and `U_n` projects to `U_k` for `k < n`. -/
structure IsCohSeq (κ U : V) : Prop where
  ult : ∀ n, n ∈ (omega : V) → IsUltOn (FinSeq κ) (app U n) ∧ sep (FinSeq κ) (fun u => dom u = n) ∈ app U n
  coh : ∀ n, n ∈ (omega : V) → ∀ k, k ∈ n → ∀ X, X ∈ app U k → sep (FinSeq κ) (fun u => rst u k ∈ X) ∈ app U n

theorem isCohSeq_iff {κ U : V} : IsCohSeq κ U ↔ (∀ n, n ∈ (omega : V) → IsUltOn (FinSeq κ) (app U n) ∧ sep (FinSeq κ) (fun u => dom u = n) ∈ app U n) ∧
    ∀ n, n ∈ (omega : V) → ∀ k, k ∈ n → ∀ X, X ∈ app U k → sep (FinSeq κ) (fun u => rst u k ∈ X) ∈ app U n :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

@[defn] protected theorem DP.isCohSeq {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsCohSeq (f c) (g c) := by
  simp only [isCohSeq_iff]; prove_def

section

variable {κ κ' ν ν' U B x s t X Y : V}

/-- For a set of the ultrafilter `U_n`, the sets `B_k`, `k ≤ n`, can be satisfied simultaneously. -/
theorem IsCohSeq.sep_mem (h : IsCohSeq κ U) (hB : ∀ m, m ∈ (omega : V) → app B m ∈ app U m) {m : V} (hm : m ∈ (omega : V)) :
    sep (FinSeq κ) (fun u => dom u = m ∧ ∀ k, k ∈ succ m → rst u k ∈ app B k) ∈ app U m := by
  have hd : ∀ {u m}, u ∈ FinSeq κ → dom u = m → rst u m = u := fun hu h1 => h1 ▸ (mem_FinSeq_dom hu).2.rst_self
  refine omega_induction (P := fun m => sep (FinSeq κ) (fun u => dom u = m ∧ ∀ k, k ∈ succ m → rst u k ∈ app B k) ∈ app U m) (by prove_def) ?_ (fun m hm ih => ?_) hm
  · have h1 := h.ult ∅ empty_mem_omega
    refine h1.1.up _ _ (h1.1.inter _ _ h1.2 (hB ∅ empty_mem_omega)) (fun u hu => ?_) fun u hu => ((mem_sep).1 hu).1
    obtain ⟨h2, h3⟩ := mem_inter.1 hu
    obtain ⟨h4, h5⟩ := (mem_sep).1 h2
    refine (mem_sep).2 ⟨h4, h5, fun k hk => ?_⟩
    obtain rfl := (mem_succ.1 hk).resolve_left (notMem_empty k)
    rwa [hd h4 h5]
  · have h1 := h.ult _ (succ_mem_omega hm)
    refine h1.1.up _ _ (h1.1.inter _ _ (h1.1.inter _ _ h1.2 (hB _ (succ_mem_omega hm))) (h.coh _ (succ_mem_omega hm) m (mem_succ.2 (.inr rfl)) _ ih))
      (fun u hu => ?_) fun u hu => ((mem_sep).1 hu).1
    obtain ⟨h2, h3⟩ := mem_inter.1 hu
    obtain ⟨h4, h5⟩ := mem_inter.1 h2
    obtain ⟨h6, h7⟩ := (mem_sep).1 h4
    refine (mem_sep).2 ⟨h6, h7, fun k hk => ?_⟩
    rcases mem_succ.1 hk with hk | rfl
    · have h8 := ((mem_sep).1 ((mem_sep).1 h3).2).2.2 k hk
      rwa [rst_rst fun z hz => (mem_succ.1 hk).elim (fun h => (isOrd_of_mem_omega hm).trans hz h) fun h => h ▸ hz] at h8
    · rwa [hd h6 h7]

/-- **Threads through all sets.** A coherent sequence `⟨U_n⟩` is countably complete if and only if for all `B_n ∈ U_n` there is `t : ω → κ` with `t ↾ n ∈ B_n` for all `n`. -/
theorem IsCohSeq.cc_iff (h : IsCohSeq κ U) :
    CC U ↔ ∀ B, (∀ m, m ∈ (omega : V) → app B m ∈ app U m) → ∃ t, IsFunc t omega κ ∧ ∀ m, m ∈ (omega : V) → rst t m ∈ app B m := by
  refine ⟨fun hc B hB => ?_, fun hc B hB => ?_⟩
  · have ha : ∀ {m}, m ∈ (omega : V) → app (lam omega fun m => sep (FinSeq κ) fun u => dom u = m ∧ ∀ k, k ∈ succ m → rst u k ∈ app B k) m =
        sep (FinSeq κ) fun u => dom u = m ∧ ∀ k, k ∈ succ m → rst u k ∈ app B k := fun hm => app_lam hm
    obtain ⟨t, ht, m, hm, h1⟩ := hc _ fun m hm => (ha hm).symm ▸ h.sep_mem hB hm
    have h2 : ∀ k, k ∈ (omega : V) → rst t k ∈ FinSeq κ ∧ rst t k ∈ app B k := fun k hk => by
      obtain ⟨N, hN, hmN, hkN⟩ := exists_omega_max hm hk
      have h3 := h1 N hN hmN
      rw [ha hN] at h3
      obtain ⟨h4, h5, h6⟩ := (mem_sep).1 h3
      have h7 := h6 k (mem_succ.2 (.inl hkN))
      rw [rst_rst ((isOrd_of_mem_omega hN).1 k hkN)] at h7
      refine ⟨?_, h7⟩
      rw [← rst_rst ((isOrd_of_mem_omega hN).1 k hkN)]
      exact (rst_mem_FinSeq h4 (mem_succ.2 (.inl (h5.symm ▸ hkN)))).1
    refine ⟨t, ht.isFunc fun k hk => ?_, fun k hk => (h2 k hk).2⟩
    have hs := succ_mem_omega hk
    obtain ⟨-, h3⟩ := mem_FinSeq_dom (h2 _ hs).1
    have h4 := h3.app_mem (a := k) (by rw [(ht.rst (mem_omega_subset hs)).dom_eq]; exact mem_succ.2 (.inr rfl))
    rwa [ht.app_rst (mem_omega_subset hs) (mem_succ.2 (.inr rfl))] at h4
  · obtain ⟨t, ht, h1⟩ := hc B hB
    exact ⟨t, ht.isFn, ∅, empty_mem_omega, fun m hm _ => h1 m hm⟩

/-! ### Systems -/

/-- A partial homogeneity system on `ω` with support `κ`: the values are ultrafilters on the finite sequences of elements of `κ`. -/
structure IsSys (κ ν : V) : Prop where
  fn : ∃ d, IsFn ν d ∧ d ⊆ FinSeq omega
  root : ∅ ∈ dom ν
  restr : ∀ s k, s ∈ dom ν → k ∈ dom s → rst s k ∈ dom ν
  ult : ∀ s, s ∈ dom ν → IsUltOn (FinSeq κ) (app ν s) ∧ sep (FinSeq κ) (fun u => dom u = dom s) ∈ app ν s
  coh : ∀ s, s ∈ dom ν → ∀ k, k ∈ dom s → ∀ X, X ∈ app ν (rst s k) → sep (FinSeq κ) (fun u => rst u k ∈ X) ∈ app ν s

theorem isSys_iff : IsSys κ ν ↔ (∃ d, IsFn ν d ∧ d ⊆ FinSeq omega) ∧ ∅ ∈ dom ν ∧ (∀ s k, s ∈ dom ν → k ∈ dom s → rst s k ∈ dom ν) ∧
    (∀ s, s ∈ dom ν → IsUltOn (FinSeq κ) (app ν s) ∧ sep (FinSeq κ) (fun u => dom u = dom s) ∈ app ν s) ∧
      ∀ s, s ∈ dom ν → ∀ k, k ∈ dom s → ∀ X, X ∈ app ν (rst s k) → sep (FinSeq κ) (fun u => rst u k ∈ X) ∈ app ν s :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

@[defn] protected theorem DP.isSys {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsSys (f c) (g c) := by simp only [isSys_iff]; prove_def

/-- The set of reals that the system defines. -/
noncomputable def SS (ν : V) : V := sep (Rl V) fun x => (∀ n, n ∈ (omega : V) → rst x n ∈ dom ν) ∧ CC (lam omega fun n => app ν (rst x n))

@[defn] protected theorem DT.SS {f : (Fin n → V) → V} (hf : DT f) : DT fun c => SS (f c) := by unfold SetModel.SS; prove_def

theorem mem_SS : x ∈ SS ν ↔ x ∈ Rl V ∧ (∀ m, m ∈ (omega : V) → rst x m ∈ dom ν) ∧ CC (lam omega fun m => app ν (rst x m)) := by rw [SS, mem_sep]

namespace IsSys

theorem isFn (h : IsSys κ ν) : IsFn ν (dom ν) := let ⟨_, h1, _⟩ := h.fn; h1.dom_eq.symm ▸ h1

theorem mem_FinSeq (h : IsSys κ ν) (hs : s ∈ dom ν) : s ∈ FinSeq (omega : V) := let ⟨_, h1, h2⟩ := h.fn; h2 s (h1.dom_eq ▸ hs)

/-- The ultrafilters along a branch of the tree of a system form a coherent sequence. -/
theorem isCohSeq (h : IsSys κ ν) (hx : IsFunc x omega omega) (hd : ∀ m, m ∈ (omega : V) → rst x m ∈ dom ν) :
    IsCohSeq κ (lam omega fun m => app ν (rst x m)) := by
  have h1 : ∀ {m}, m ∈ (omega : V) → dom (rst x m) = m := fun hm => (hx.rst (mem_omega_subset hm)).dom_eq
  refine ⟨fun m hm => ?_, fun m hm k hk X hX => ?_⟩
  · have h2 := h.ult _ (hd m hm)
    rw [h1 hm] at h2
    rwa [app_lam hm]
  · have hkω := mem_omega_subset hm k hk
    rw [app_lam hkω] at hX
    rw [app_lam hm]
    refine h.coh _ (hd m hm) k (by rwa [h1 hm]) X ?_
    rwa [rst_rst ((isOrd_of_mem_omega hm).1 k hk)]

/-- The real `x` is in the set of the system if and only if its initial segments are nodes and all sets `B_n ∈ ν_{x ↾ n}` have a common thread. -/
theorem mem_SS_iff (h : IsSys κ ν) : x ∈ SS ν ↔ x ∈ Rl V ∧ (∀ m, m ∈ (omega : V) → rst x m ∈ dom ν) ∧
    ∀ B, (∀ m, m ∈ (omega : V) → app B m ∈ app ν (rst x m)) → ∃ t, IsFunc t omega κ ∧ ∀ m, m ∈ (omega : V) → rst t m ∈ app B m := by
  rw [mem_SS]
  refine and_congr_right fun hx => and_congr_right fun hd => (h.isCohSeq (mem_Rl.1 hx) hd).cc_iff.trans ?_
  refine forall_congr' fun B => imp_congr_left (forall_congr' fun m => imp_congr_right fun hm => ?_)
  rw [app_lam hm]

/-- At the root a system has the principal ultrafilter at the empty sequence. -/
theorem mem_root (h : IsSys κ ν) : X ∈ app ν ∅ ↔ X ⊆ FinSeq κ ∧ ∅ ∈ X := by
  obtain ⟨h1, h2⟩ := h.ult ∅ h.root
  have h3 : ∀ {u}, u ∈ sep (FinSeq κ) (fun u => dom u = dom ∅) → u = ∅ := fun hu => by
    obtain ⟨h3, h4⟩ := (mem_sep).1 hu
    rw [dom_empty] at h4
    rw [← (mem_FinSeq_dom h3).2.rst_self, h4, rst_empty]
  refine ⟨fun hX => ⟨h1.sub X hX, ?_⟩, fun ⟨hX, h4⟩ => h1.up _ _ h2 (fun u hu => h3 hu ▸ h4) hX⟩
  obtain ⟨u, hu⟩ := h1.nonempty (h1.inter _ _ h2 hX)
  exact h3 (mem_inter.1 hu).1 ▸ (mem_inter.1 hu).2

theorem app_root_eq (h : IsSys κ ν) (h' : IsSys κ ν') : app ν ∅ = app ν' ∅ := ext fun X => by rw [h.mem_root, h'.mem_root]

end IsSys

/-! ### Change of the support -/

/-- The system `ν` with support `κ` as a system with support `κ' ⊇ κ`. -/
noncomputable def pushSys (κ κ' ν : V) : V := lam (dom ν) fun s => sep (power (FinSeq κ')) fun X => X ∩ FinSeq κ ∈ app ν s

@[defn] protected theorem DT.pushSys {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => pushSys (f c) (g c) (h c) := by
  unfold SetModel.pushSys; prove_def

theorem dom_pushSys : dom (pushSys κ κ' ν) = dom ν := (isFn_lam _).dom_eq

theorem mem_app_pushSys (hs : s ∈ dom ν) : X ∈ app (pushSys κ κ' ν) s ↔ X ⊆ FinSeq κ' ∧ X ∩ FinSeq κ ∈ app ν s := by
  rw [pushSys, app_lam hs, mem_sep, mem_power]

theorem inter_eq_of_subset (h : X ⊆ Y) : X ∩ Y = X := ext fun z => by rw [mem_inter]; exact ⟨And.left, fun hz => ⟨hz, h z hz⟩⟩

/-- An ultrafilter on a subset gives an ultrafilter on the set. -/
theorem IsUltOn.push {Z Z' : V} (h : IsUltOn Z U) (hZ : Z ⊆ Z') : IsUltOn Z' (sep (power Z') fun X => X ∩ Z ∈ U) := by
  have hm : ∀ X, X ∈ sep (power Z') (fun X => X ∩ Z ∈ U) ↔ X ⊆ Z' ∧ X ∩ Z ∈ U := fun X => by rw [mem_sep, mem_power]
  refine ⟨fun X hX => ((hm X).1 hX).1, fun X Y hX hXY hY => (hm Y).2 ⟨hY, h.up _ _ ((hm X).1 hX).2 (fun z hz => ?_) fun z hz => (mem_inter.1 hz).2⟩,
    fun X Y hX hY => (hm _).2 ⟨fun z hz => ((hm X).1 hX).1 z (mem_inter.1 hz).1, ?_⟩, fun X hX => ?_, fun h1 => ?_⟩
  · exact mem_inter.2 ⟨hXY z (mem_inter.1 hz).1, (mem_inter.1 hz).2⟩
  · refine h.up _ _ (h.inter _ _ ((hm X).1 hX).2 ((hm Y).1 hY).2) (fun z hz => ?_) fun z hz => (mem_inter.1 hz).2
    simp only [mem_inter] at hz ⊢
    exact ⟨⟨hz.1.1, hz.2.1⟩, hz.1.2⟩
  · refine (h.dich (X ∩ Z) fun z hz => (mem_inter.1 hz).2).imp (fun h1 => (hm X).2 ⟨hX, h1⟩) fun h1 => (hm _).2 ⟨fun z hz => (mem_sdiff.1 hz).1, ?_⟩
    refine h.up _ _ h1 (fun z hz => ?_) fun z hz => (mem_inter.1 hz).2
    simp only [mem_inter, mem_sdiff] at hz ⊢
    exact ⟨⟨hZ z hz.1, fun h2 => hz.2 ⟨h2, hz.1⟩⟩, hz.1⟩
  · obtain ⟨z, hz⟩ := h.nonempty ((hm ∅).1 h1).2
    exact notMem_empty z (mem_inter.1 hz).1

/-- The principal ultrafilter at `z`. -/
theorem isUltOn_principal {Z z : V} (hz : z ∈ Z) : IsUltOn Z (sep (power Z) fun X => z ∈ X) := by
  have hm : ∀ X, X ∈ sep (power Z) (fun X => z ∈ X) ↔ X ⊆ Z ∧ z ∈ X := fun X => by rw [mem_sep, mem_power]
  refine ⟨fun X hX => ((hm X).1 hX).1, fun X Y hX hXY hY => (hm Y).2 ⟨hY, hXY z ((hm X).1 hX).2⟩, fun X Y hX hY => (hm _).2 ⟨fun w hw => ((hm X).1 hX).1 w (mem_inter.1 hw).1,
    mem_inter.2 ⟨((hm X).1 hX).2, ((hm Y).1 hY).2⟩⟩, fun X hX => ?_, fun h1 => notMem_empty z ((hm ∅).1 h1).2⟩
  by_cases h1 : z ∈ X
  · exact .inl ((hm X).2 ⟨hX, h1⟩)
  · exact .inr ((hm _).2 ⟨fun w hw => (mem_sdiff.1 hw).1, mem_sdiff.2 ⟨hz, h1⟩⟩)

theorem IsSys.push (h : IsSys κ ν) (hκ : κ ⊆ κ') : IsSys κ' (pushSys κ κ' ν) := by
  have hF := FinSeq_mono hκ
  refine ⟨⟨dom ν, isFn_lam _, fun s hs => h.mem_FinSeq hs⟩, ?_, ?_, ?_, ?_⟩ <;> rw [dom_pushSys]
  · exact h.root
  · exact h.restr
  · intro s hs
    refine ⟨?_, (mem_app_pushSys hs).2 ⟨fun u hu => ((mem_sep).1 hu).1, (h.ult s hs).1.up _ _ (h.ult s hs).2 (fun u hu => ?_) fun u hu => (mem_inter.1 hu).2⟩⟩
    · rw [pushSys, app_lam hs]; exact (h.ult s hs).1.push hF
    · obtain ⟨h1, h2⟩ := (mem_sep).1 hu
      exact mem_inter.2 ⟨(mem_sep).2 ⟨hF u h1, h2⟩, h1⟩
  · intro s hs k hk X hX
    obtain ⟨-, h1⟩ := (mem_app_pushSys (h.restr s k hs hk)).1 hX
    refine (mem_app_pushSys hs).2 ⟨fun u hu => ((mem_sep).1 hu).1, (h.ult s hs).1.up _ _ (h.coh s hs k hk _ h1) (fun u hu => ?_) fun u hu => (mem_inter.1 hu).2⟩
    obtain ⟨h2, h3⟩ := (mem_sep).1 hu
    exact mem_inter.2 ⟨(mem_sep).2 ⟨hF u h2, (mem_inter.1 h3).1⟩, h2⟩

/-- The change of the support does not change the set of reals. -/
theorem SS_pushSys (h : IsSys κ ν) (hκ : κ ⊆ κ') : SS (pushSys κ κ' ν) = SS ν := ext fun x => by
  have hF := FinSeq_mono hκ
  rw [mem_SS, mem_SS, dom_pushSys]
  refine and_congr_right fun _ => and_congr_right fun hd => ⟨fun hc B hB => ?_, fun hc B hB => ?_⟩
  · refine hc B fun m hm => ?_
    have h1 := hB m hm
    rw [app_lam hm] at h1 ⊢
    have h2 := (h.ult _ (hd m hm)).1.sub _ h1
    exact (mem_app_pushSys (hd m hm)).2 ⟨fun u hu => hF u (h2 u hu), by rwa [inter_eq_of_subset h2]⟩
  · refine (hc (lam omega fun m => app B m ∩ FinSeq κ) fun m hm => ?_).congr fun m hm => ?_
    · have h1 := hB m hm
      rw [app_lam hm] at h1
      rw [app_lam hm, app_lam hm]
      exact ((mem_app_pushSys (hd m hm)).1 h1).2
    · rw [app_lam hm]; exact fun u hu => (mem_inter.1 hu).1

/-! ### The system of all reals -/

/-- The system with the principal ultrafilters at the zero sequences. -/
noncomputable def fullSys (κ : V) : V := lam (FinSeq omega) fun s => sep (power (FinSeq κ)) fun X => (lam (dom s) fun _ => ∅) ∈ X

@[defn] protected theorem DT.fullSys {f : (Fin n → V) → V} (hf : DT f) : DT fun c => fullSys (f c) := by unfold SetModel.fullSys; prove_def

theorem dom_fullSys : dom (fullSys κ) = FinSeq omega := (isFn_lam _).dom_eq

theorem zero_mem_FinSeq (hκ : ∅ ∈ κ) {m : V} (hm : m ∈ (omega : V)) : lam m (fun _ => ∅) ∈ FinSeq κ :=
  SetModel.mem_FinSeq.2 ⟨m, hm, (isFn_lam m).isFunc fun k hk => by rwa [app_lam hk]⟩

theorem mem_app_fullSys (hs : s ∈ FinSeq (omega : V)) : X ∈ app (fullSys κ) s ↔ X ⊆ FinSeq κ ∧ (lam (dom s) fun _ => ∅) ∈ X := by
  rw [fullSys, app_lam hs, mem_sep, mem_power]

theorem isSys_fullSys (hκ : ∅ ∈ κ) : IsSys κ (fullSys κ) := by
  refine ⟨⟨_, isFn_lam _, Subset.refl _⟩, ?_, ?_, ?_, ?_⟩ <;> rw [dom_fullSys]
  · exact empty_mem_FinSeq _
  · exact fun s k hs hk => (rst_mem_FinSeq hs (mem_succ.2 (.inl hk))).1
  · intro s hs
    have h1 := zero_mem_FinSeq hκ (mem_FinSeq_dom hs).1
    refine ⟨?_, (mem_app_fullSys hs).2 ⟨fun u hu => ((mem_sep).1 hu).1, (mem_sep).2 ⟨h1, (isFn_lam _).dom_eq⟩⟩⟩
    rw [fullSys, app_lam hs]; exact isUltOn_principal h1
  · intro s hs k hk X hX
    have h1 := rst_mem_FinSeq hs (mem_succ.2 (.inl hk))
    have h2 := ((mem_app_fullSys h1.1).1 hX).2
    rw [h1.2] at h2
    refine (mem_app_fullSys hs).2 ⟨fun u hu => ((mem_sep).1 hu).1, (mem_sep).2 ⟨zero_mem_FinSeq hκ (mem_FinSeq_dom hs).1, ?_⟩⟩
    rwa [rst_lam (by prove_def) ((isOrd_of_mem_omega (mem_FinSeq_dom hs).1).1 k hk)]

theorem SS_fullSys : SS (fullSys κ) = Rl V := ext fun x => by
  rw [mem_SS, dom_fullSys]
  refine ⟨And.left, fun hx => ⟨hx, fun m hm => (mem_Rl.1 hx).rst_mem_FinSeq hm, fun B hB => ⟨lam omega fun _ => ∅, isFn_lam _, ∅, empty_mem_omega, fun m hm _ => ?_⟩⟩⟩
  have h1 := hB m hm
  rw [app_lam hm] at h1
  have h2 := ((mem_app_fullSys ((mem_Rl.1 hx).rst_mem_FinSeq hm)).1 h1).2
  rw [((mem_Rl.1 hx).rst (mem_omega_subset hm)).dom_eq] at h2
  rwa [rst_lam (by prove_def) (mem_omega_subset hm)]

/-! ### Two systems side by side -/

open Classical in
/-- The system `ν` at the sequences `s` with `s(0) = 0` and at the empty sequence, and `ν'` at the others. -/
noncomputable def glueSys (ν ν' : V) : V :=
  lam (sep (FinSeq omega) fun s => (app s ∅ = ∅ ∧ s ∈ dom ν) ∨ (app s ∅ ≠ ∅ ∧ s ∈ dom ν')) fun s => if app s ∅ = ∅ then app ν s else app ν' s

open Classical in
@[defn] protected theorem DT.glueSys {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => glueSys (f c) (g c) := by unfold SetModel.glueSys; prove_def

theorem app_empty_left (x : V) : app ∅ x = ∅ := eq_empty_iff.2 fun z hz => by
  obtain ⟨y, hy, -⟩ := mem_sUnion.1 hz
  obtain ⟨a, ha⟩ := mem_ran.1 ((mem_sep).1 hy).1
  exact notMem_empty _ ha

theorem mem_dom_glueSys : s ∈ dom (glueSys ν ν') ↔ s ∈ FinSeq (omega : V) ∧ ((app s ∅ = ∅ ∧ s ∈ dom ν) ∨ (app s ∅ ≠ ∅ ∧ s ∈ dom ν')) := by
  classical
  rw [glueSys, (isFn_lam _).dom_eq, mem_sep]

theorem app_glueSys_zero (hs : s ∈ dom (glueSys ν ν')) (h : app s ∅ = ∅) : app (glueSys ν ν') s = app ν s := by
  classical
  rw [glueSys, (isFn_lam _).dom_eq] at hs
  rw [glueSys, app_lam hs, ite_eq_left h]

theorem app_glueSys_ne (hs : s ∈ dom (glueSys ν ν')) (h : app s ∅ ≠ ∅) : app (glueSys ν ν') s = app ν' s := by
  classical
  rw [glueSys, (isFn_lam _).dom_eq] at hs
  rw [glueSys, app_lam hs, ite_eq_right h]

/-- The root and the nodes on the side of `ν'` form a copy of `ν'`: at the root both systems have the same ultrafilter. -/
theorem IsSys.app_glueSys_root (h : IsSys κ ν) (h' : IsSys κ ν') : app (glueSys ν ν') ∅ = app ν' ∅ := by
  rw [app_glueSys_zero (mem_dom_glueSys.2 ⟨empty_mem_FinSeq _, .inl ⟨app_empty_left _, h.root⟩⟩) (app_empty_left _), h.app_root_eq h']

theorem IsSys.glue (h : IsSys κ ν) (h' : IsSys κ ν') : IsSys κ (glueSys ν ν') := by
  classical
  have hr : ∀ {s k}, s ∈ FinSeq (omega : V) → k ∈ dom s → rst s k = ∅ ∨ app (rst s k) ∅ = app s ∅ := fun {s k} hs hk => by
    obtain ⟨h1, h2⟩ := mem_FinSeq_dom hs
    have hko := isOrd_of_mem_omega (mem_omega_subset h1 k hk)
    by_cases h0 : k = ∅
    · exact .inl (by rw [h0, rst_empty])
    · obtain ⟨z, hz⟩ := nonempty_iff.1 h0
      refine .inr (h2.app_rst ((isOrd_of_mem_omega h1).1 k hk) ?_)
      exact (isOrd_empty.mem_or_subset hko).resolve_right fun h3 => notMem_empty z (h3 z hz)
  have hroot : ∅ ∈ dom (glueSys ν ν') := mem_dom_glueSys.2 ⟨empty_mem_FinSeq _, .inl ⟨app_empty_left _, h.root⟩⟩
  have hres : ∀ s k, s ∈ dom (glueSys ν ν') → k ∈ dom s → rst s k ∈ dom (glueSys ν ν') := fun s k hs hk => by
    obtain ⟨h1, h2⟩ := mem_dom_glueSys.1 hs
    rcases hr h1 hk with h3 | h3
    · rwa [h3]
    · refine mem_dom_glueSys.2 ⟨(rst_mem_FinSeq h1 (mem_succ.2 (.inl hk))).1, ?_⟩
      rw [h3]
      exact h2.imp (fun h2 => ⟨h2.1, h.restr s k h2.2 hk⟩) fun h2 => ⟨h2.1, h'.restr s k h2.2 hk⟩
  refine ⟨⟨_, isFn_lam _, fun s hs => ((mem_sep).1 hs).1⟩, hroot, hres, fun s hs => ?_, fun s hs k hk X hX => ?_⟩
  · obtain ⟨-, h2 | h2⟩ := mem_dom_glueSys.1 hs
    · rw [app_glueSys_zero hs h2.1]; exact h.ult s h2.2
    · rw [app_glueSys_ne hs h2.1]; exact h'.ult s h2.2
  · obtain ⟨h1, h2 | h2⟩ := mem_dom_glueSys.1 hs
    · rw [app_glueSys_zero hs h2.1]
      refine h.coh s h2.2 k hk X ?_
      rwa [app_glueSys_zero (hres s k hs hk)] at hX
      rcases hr h1 hk with h3 | h3
      · rw [h3]; exact app_empty_left _
      · rw [h3, h2.1]
    · rw [app_glueSys_ne hs h2.1]
      refine h'.coh s h2.2 k hk X ?_
      rcases hr h1 hk with h3 | h3
      · rw [h3, h.app_glueSys_root h'] at hX; rwa [h3]
      · rwa [app_glueSys_ne (hres s k hs hk) (h3 ▸ h2.1)] at hX

/-- The reals of the glued system are those of `ν` that begin with `0`, and those of `ν'` that do not. -/
theorem SS_glueSys (h : IsSys κ ν) (h' : IsSys κ ν') : x ∈ SS (glueSys ν ν') ↔ (app x ∅ = ∅ ∧ x ∈ SS ν) ∨ (app x ∅ ≠ ∅ ∧ x ∈ SS ν') := by
  by_cases hx : x ∈ Rl V
  swap
  · exact iff_of_false (fun h1 => hx (mem_SS.1 h1).1) fun h1 => hx (h1.elim (fun h1 => (mem_SS.1 h1.2).1) fun h1 => (mem_SS.1 h1.2).1)
  have hxf := mem_Rl.1 hx
  have hr : ∀ {m}, m ∈ (omega : V) → rst x m = ∅ ∨ app (rst x m) ∅ = app x ∅ := fun {m} hm => by
    rcases omega_cases hm with rfl | ⟨k, hk, rfl⟩
    · exact .inl (rst_empty x)
    · refine .inr (hxf.app_rst (mem_omega_subset hm) ?_)
      exact (isOrd_empty.mem_succ_iff (isOrd_of_mem_omega hk)).2 fun z hz => (notMem_empty z hz).elim
  have hF : ∀ {m}, m ∈ (omega : V) → rst x m ∈ FinSeq (omega : V) := fun hm => hxf.rst_mem_FinSeq hm
  -- the two systems have the same nodes and values along `x`
  have key : ∀ {μ : V}, (∀ m, m ∈ (omega : V) → (rst x m ∈ dom (glueSys ν ν') ↔ rst x m ∈ dom μ) ∧
      (rst x m ∈ dom μ → app (glueSys ν ν') (rst x m) = app μ (rst x m))) → (x ∈ SS (glueSys ν ν') ↔ x ∈ SS μ) := fun {μ} h1 => by
    rw [mem_SS, mem_SS]
    have h2 : (∀ m, m ∈ (omega : V) → rst x m ∈ dom (glueSys ν ν')) ↔ ∀ m, m ∈ (omega : V) → rst x m ∈ dom μ :=
      forall_congr' fun m => imp_congr_right fun hm => (h1 m hm).1
    rw [h2]
    refine and_congr_right fun _ => and_congr_right fun h2 => ?_
    have h3 : ∀ m, m ∈ (omega : V) → app (lam omega fun m => app (glueSys ν ν') (rst x m)) m = app (lam omega fun m => app μ (rst x m)) m := fun m hm => by
      rw [app_lam hm, app_lam hm, (h1 m hm).2 (h2 m hm)]
    exact ⟨fun h4 => h4.congr h3, fun h4 => h4.congr fun m hm => (h3 m hm).symm⟩
  by_cases h0 : app x ∅ = ∅
  · simp only [h0, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    have h1 : ∀ {m}, m ∈ (omega : V) → app (rst x m) ∅ = ∅ := fun hm => (hr hm).elim (fun h1 => by rw [h1]; exact app_empty_left _) fun h1 => h1.trans h0
    have h2 : ∀ {m}, m ∈ (omega : V) → (rst x m ∈ dom (glueSys ν ν') ↔ rst x m ∈ dom ν) := fun hm => by
      rw [mem_dom_glueSys]
      exact ⟨fun h2 => h2.2.elim And.right fun h3 => (h3.1 (h1 hm)).elim, fun h2 => ⟨hF hm, .inl ⟨h1 hm, h2⟩⟩⟩
    exact key fun m hm => ⟨h2 hm, fun h3 => app_glueSys_zero ((h2 hm).2 h3) (h1 hm)⟩
  · simp only [h0, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    have hroot : ∅ ∈ dom (glueSys ν ν') := (h.glue h').root
    refine key fun m hm => ?_
    rcases hr hm with h1 | h1
    · rw [h1]; exact ⟨iff_of_true hroot h'.root, fun _ => h.app_glueSys_root h'⟩
    · have h2 : app (rst x m) ∅ ≠ ∅ := h1 ▸ h0
      have h3 : rst x m ∈ dom (glueSys ν ν') ↔ rst x m ∈ dom ν' := by
        rw [mem_dom_glueSys]
        exact ⟨fun h3 => h3.2.elim (fun h4 => (h2 h4.1).elim) And.right, fun h3 => ⟨hF hm, .inr ⟨h2, h3⟩⟩⟩
      exact ⟨h3, fun h4 => app_glueSys_ne (h3.2 h4) h2⟩

end

/-! ### Uniform definitions -/

section Uniform

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.thr (hf : UT f) : UP fun A c => Thr (f A c) := by unfold SetModel.Thr; prove_up

@[defnu] protected theorem UP.cc (hf : UT f) : UP fun A c => CC (f A c) := by unfold SetModel.CC; prove_up

@[defnu] protected theorem UP.isCohSeq (hf : UT f) (hg : UT g) : UP fun A c => IsCohSeq (f A c) (g A c) := by simp only [isCohSeq_iff]; prove_up

@[defnu] protected theorem UP.isSys (hf : UT f) (hg : UT g) : UP fun A c => IsSys (f A c) (g A c) := by simp only [isSys_iff]; prove_up

@[defnu] protected theorem UT.SS (hf : UT f) : UT fun A c => SS (f A c) := by unfold SetModel.SS; prove_up

@[defnu] protected theorem UT.pushSys (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => pushSys (f A c) (g A c) (h A c) := by unfold SetModel.pushSys; prove_up

@[defnu] protected theorem UT.fullSys (hf : UT f) : UT fun A c => fullSys (f A c) := by unfold SetModel.fullSys; prove_up

open Classical in
@[defnu] protected theorem UT.glueSys (hf : UT f) (hg : UT g) : UT fun A c => glueSys (f A c) (g A c) := by unfold SetModel.glueSys; prove_up

end Uniform

end SetModel
