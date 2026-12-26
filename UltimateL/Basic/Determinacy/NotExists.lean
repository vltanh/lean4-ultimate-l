module

public import UltimateL.Basic.Determinacy.PartitionMeasures
public import UltimateL.Basic.Determinacy.RepresentedOrdinals
public import UltimateL.Basic.Determinacy.DependentChoice

/-!
# The operator "there is no `y`" on homogeneity systems

Let `ν` be a homogeneity system with support `κ`, let `l` be a partition cardinal above `κ`, and let `D` be a tree of pairs `(s, u)` of finite sequences of numbers. This file defines a system for
the set of the reals `x` such that no `y` in the set of `ν` gives a branch `(x, y)` of `D`.

* `cod u`: the code of a finite sequence `u` of numbers. Proper initial segments have smaller codes (`cod_rst_lt`).
* `Alv D ν s`: the nodes `u` of `ν` with a code below the length of `s` and `(s ↾ |u|, u) ∈ D`. `nS κ D ν s`: the pairs `(u, t)` of such a node `u` and a sequence `t` of elements of `κ` of the same
  length, ordered by the Brouwer–Kleene order.
* `nPhi κ l D ν s f`: for a function `f` from `nS κ D ν s` to `l`, the sequence of the ordinals that the sections `t ↦ f(u, t)` represent modulo `ν_u`; the ordinal for `u` is at the place `cod u`.
* `nex κ l ρ D ν`: the system with support `ρ` whose ultrafilter at `s` is the image of the partition measure on the functions from `nS κ D ν s` to `l` under `nPhi κ l D ν s`.
* `ms κ l ρ D ν`: the tree of the pairs `(s, a)` for which the ordinals of `a` descend along the initial segments of the nodes in `Alv D ν s`.
* `NexHyp κ l ρ ν`: the hypotheses on these data. `AD.nexHyp`: under AD and DC they hold for the support of the ordinals represented modulo the ultrafilters in a set `Y` with the values of `ν`.
* `NexHyp.isSys`, `NexHyp.complete`, `NexHyp.isTreeOn_ms`, `NexHyp.ms_mem`: `nex κ l ρ D ν` is a system, its ultrafilters are closed under intersections of fewer than `l` sets, and the sections of
  the tree `ms κ l ρ D ν` are in its ultrafilters.
* `exists_agree`: functions of type `C` on the sets `S k` that agree on a well-ordered set `W`.
* `AD.SS_nex`, `AD.proj_ms`: under AD and DC the set of the system `nex κ l ρ D ν` and the projection of its tree are the set `nexR D (SS ν)` of the reals `x` without `y`.
* `nex_congr`: the value at `s` depends only on the values of `ν` at finitely many nodes. `isImR_nexY`: the ultrafilters of the systems `nex κ l ρ D ν`, for the systems `ν` with values in an image
  of the reals, form an image of the reals.

The partition relation is used only in the form `IsPC l`, with exponents below `l`. All sets are defined by the same formulas in all models of ZF.

## References

* J. R. Steel, *The derived model theorem*, Logic Colloquium 2006, Section 7.
* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 13.
* A. S. Kechris, *Homogeneous trees and projective scales*, Cabal Seminar 77–79.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Codes of finite sequences of numbers -/

/-- The code of a finite sequence `u` of numbers. -/
noncomputable def cod (u : V) : V := encn u (dom u)

@[defn] protected theorem DT.cod {f : (Fin n → V) → V} (hf : DT f) : DT fun c => cod (f c) := by unfold SetModel.cod; prove_def

section Codes

variable {u v k : V}

theorem encn_mem_of_finSeq (hu : u ∈ FinSeq (omega : V)) (hk : k ∈ (omega : V)) (h : k ⊆ dom u) : encn u k ∈ (omega : V) := by
  refine omega_induction (P := fun k => k ⊆ dom u → encn u k ∈ (omega : V)) (by prove_def) (fun _ => by rw [encn_empty]; exact empty_mem_omega) (fun k hk ih h => ?_) hk h
  rw [encn_succ u hk]
  exact pr_mem (ih fun z hz => h z (mem_succ.2 (.inl hz))) ((mem_FinSeq_dom hu).2.app_mem (h k (mem_succ.2 (.inr rfl))))

theorem cod_mem (hu : u ∈ FinSeq (omega : V)) : cod u ∈ (omega : V) := encn_mem_of_finSeq hu (mem_FinSeq_dom hu).1 (Subset.refl _)

theorem encn_rst (hu : u ∈ FinSeq (omega : V)) (hk : k ∈ (omega : V)) (h : k ⊆ dom u) : encn (rst u k) k = encn u k := by
  have h0 := (mem_FinSeq_dom hu).2
  refine omega_induction (P := fun j => j ⊆ k → encn (rst u k) j = encn u j) (by prove_def) (fun _ => by rw [encn_empty, encn_empty]) (fun j hj ih h1 => ?_) hk (Subset.refl k)
  have h2 := h1 j (mem_succ.2 (.inr rfl))
  rw [encn_succ _ hj, encn_succ _ hj, ih fun z hz => h1 z (mem_succ.2 (.inl hz)), h0.app_rst h h2]

theorem cod_rst (hu : u ∈ FinSeq (omega : V)) (hk : k ∈ succ (dom u)) : cod (rst u k) = encn u k := by
  have h1 := rst_mem_FinSeq hu hk
  have h2 := (mem_FinSeq_dom h1.1).1
  rw [h1.2] at h2
  rw [cod, h1.2, encn_rst hu h2]
  exact fun z hz => (mem_succ.1 hk).elim (fun h => (isOrd_of_mem_omega (mem_FinSeq_dom hu).1).trans hz h) fun h => h ▸ hz

/-- The codes of the initial segments increase with the length. -/
theorem encn_lt (hu : u ∈ FinSeq (omega : V)) {m : V} (hm : m ∈ (omega : V)) (h : m ⊆ dom u) (hk : k ∈ m) : encn u k ∈ encn u m := by
  refine omega_induction (P := fun m => m ⊆ dom u → ∀ k, k ∈ m → encn u k ∈ encn u m) (by prove_def) (fun _ k hk => (notMem_empty k hk).elim) (fun m hm ih h k hk => ?_) hm h k hk
  have h1 := encn_mem_of_finSeq hu hm fun z hz => h z (mem_succ.2 (.inl hz))
  have h2 := (mem_FinSeq_dom hu).2.app_mem (h m (mem_succ.2 (.inr rfl)))
  have h3 : encn u m ∈ encn u (succ m) := by rw [encn_succ u hm]; exact (mem_pr h1 h2).1
  rcases mem_succ.1 hk with hk | rfl
  · exact (isOrd_of_mem_omega (encn_mem_of_finSeq hu (succ_mem_omega hm) h)).trans (ih (fun z hz => h z (mem_succ.2 (.inl hz))) k hk) h3
  · exact h3

theorem cod_rst_lt (hu : u ∈ FinSeq (omega : V)) (hk : k ∈ dom u) : cod (rst u k) ∈ cod u := by
  rw [cod_rst hu (mem_succ.2 (.inl hk))]; exact encn_lt hu (mem_FinSeq_dom hu).1 (Subset.refl _) hk

/-- The length of a finite sequence is at most its code. -/
theorem dom_subset_cod (hu : u ∈ FinSeq (omega : V)) : dom u ⊆ cod u := by
  have key : ∀ m, m ∈ (omega : V) → m ⊆ dom u → m ⊆ encn u m := fun m hm => by
    refine omega_induction (P := fun m => m ⊆ dom u → m ⊆ encn u m) (by prove_def) (fun _ z hz => (notMem_empty z hz).elim) (fun m hm ih h k hk => ?_) hm
    have h1 : ∀ z, z ∈ m → z ∈ dom u := fun z hz => h z (mem_succ.2 (.inl hz))
    have h2 := encn_lt hu (succ_mem_omega hm) h (mem_succ.2 (.inr rfl))
    have h3 := isOrd_of_mem_omega (encn_mem_of_finSeq hu (succ_mem_omega hm) h)
    rcases mem_succ.1 hk with hk | rfl
    · exact h3.trans (ih h1 k hk) h2
    · exact (isOrd_of_mem_omega hm).mem_of_subset_of_mem h3 (ih h1) h2
  exact key _ (mem_FinSeq_dom hu).1 (Subset.refl _)

/-- Finite sequences with the same code are equal. -/
theorem cod_inj (hu : u ∈ FinSeq (omega : V)) (hv : v ∈ FinSeq (omega : V)) (h : cod u = cod v) : u = v := by
  have key : ∀ k, k ∈ (omega : V) → k ⊆ dom u → ∀ m, m ∈ (omega : V) → m ⊆ dom v → encn u k = encn v m → k = m ∧ rst u k = rst v k := fun k hk => by
    refine omega_induction (P := fun k => k ⊆ dom u → ∀ m, m ∈ (omega : V) → m ⊆ dom v → encn u k = encn v m → k = m ∧ rst u k = rst v k) (by prove_def)
      (fun _ m hm hm' h => ?_) (fun k hk ih hk' m hm hm' h => ?_) hk
    · rcases omega_cases hm with rfl | ⟨j, hj, rfl⟩
      · exact ⟨rfl, by rw [rst_empty, rst_empty]⟩
      · rw [encn_empty, encn_succ v hj] at h
        exact (pr_ne (encn_mem_of_finSeq hv hj fun z hz => hm' z (mem_succ.2 (.inl hz))) ((mem_FinSeq_dom hv).2.app_mem (hm' j (mem_succ.2 (.inr rfl)))) h.symm).elim
    · have h1 := hk' k (mem_succ.2 (.inr rfl))
      have h2 : k ⊆ dom u := fun z hz => hk' z (mem_succ.2 (.inl hz))
      have h3 := encn_mem_of_finSeq hu hk h2
      have h4 := (mem_FinSeq_dom hu).2.app_mem h1
      rcases omega_cases hm with rfl | ⟨j, hj, rfl⟩
      · rw [encn_empty, encn_succ u hk] at h
        exact (pr_ne h3 h4 h).elim
      · have h5 := hm' j (mem_succ.2 (.inr rfl))
        have h6 : j ⊆ dom v := fun z hz => hm' z (mem_succ.2 (.inl hz))
        rw [encn_succ u hk, encn_succ v hj] at h
        obtain ⟨h7, h8⟩ := pr_inj h3 h4 (encn_mem_of_finSeq hv hj h6) ((mem_FinSeq_dom hv).2.app_mem h5) h
        obtain ⟨rfl, h9⟩ := ih h2 j hj h6 h7
        refine ⟨rfl, ((mem_FinSeq_dom hu).2.rst hk').ext ((mem_FinSeq_dom hv).2.rst hm') fun i hi => ?_⟩
        rw [(mem_FinSeq_dom hu).2.app_rst hk' hi, (mem_FinSeq_dom hv).2.app_rst hm' hi]
        rcases mem_succ.1 hi with hi | rfl
        · rw [← (mem_FinSeq_dom hu).2.app_rst h2 hi, ← (mem_FinSeq_dom hv).2.app_rst h6 hi, h9]
        · exact h8
  obtain ⟨h1, h2⟩ := key _ (mem_FinSeq_dom hu).1 (Subset.refl _) _ (mem_FinSeq_dom hv).1 (Subset.refl _) h
  rw [← rst_dom_self hu, ← rst_dom_self hv, h2, h1]

end Codes

/-! ### Functions that agree on a well-ordered set -/

section Agree

variable {l R Q W C κ : V}

theorem IsWellOn.irrefl' {R S x : V} (h : IsWellOn R S) (hx : x ∈ S) : opair x x ∉ R := fun h1 => mem_irrefl _ ((h.wrk_mem_iff hx hx).2 h1)

/-- **Functions of type `C` that agree on a well-ordered set.** Let the sets `S k`, `k ∈ ω`, and `W` be well-ordered by `R` and of size less than the regular cardinal `l`. For a club `C` there
are functions `g_k` of type `C` on `S k`, such that `g_k` and `g_j` agree on the elements of `W`. The value at `v` is given by the order type of the elements of `W` below `v`, and, if `v` is
not in `W`, by the rank of `v` in `S k`. -/
theorem exists_agree (hl : SmallCard l) (hlc : IsCard l) (hR : ∀ x, x ∈ Q → ∀ y, y ∈ Q → ∀ z, z ∈ Q → opair x y ∈ R → opair y z ∈ R → opair x z ∈ R)
    (hWQ : W ⊆ Q) (hW : IsWellOn R W) (hWl : SizeLt W l) {S : V → V} (hS : DT fun c : Fin 1 → V => S (c 0)) (hSQ : ∀ k, k ∈ (omega : V) → S k ⊆ Q)
    (hSo : ∀ k, k ∈ (omega : V) → IsWellOn R (S k)) (hSl : ∀ k, k ∈ (omega : V) → SizeLt (S k) l) (hC : IsClub l C) :
    ∃ g, ∀ k, k ∈ (omega : V) → OfType R (S k) C (app g k) ∧
      ∀ j, j ∈ (omega : V) → ∀ v, v ∈ W → v ∈ S k → v ∈ S j → app (app g k) v = app (app g j) v := by
  have hS' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => S (f c) := fun hf => hS.subst (t := fun _ => _) fun _ => hf
  have hlO := hl.isOrd
  obtain ⟨c, hc, hc1, -⟩ := hC.exists_enum hl
  have hθ := hW.ran_wrk_mem hlc hWl
  have hθO := hW.isOrd_ran_wrk
  obtain ⟨η, hη, hη1⟩ := hl.bounded hl.omega_lt (F := fun k => ran (wrk R (S k))) (by prove_def) fun k hk => (hSo k hk).ran_wrk_mem hlc (hSl k hk)
  have hηO := hlO.mem hη
  -- the order type of the elements of `W` below `v`
  let ϱ : V → V := fun v => sep (ran (wrk R W)) fun β => ∃ w, w ∈ W ∧ opair w v ∈ R ∧ app (wrk R W) w = β
  have hϱ : DT fun c : Fin 1 → V => ϱ (c 0) := by prove_def
  have hϱ' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => ϱ (f c) := fun hf => hϱ.subst (t := fun _ => _) fun _ => hf
  have hϱm : ∀ {v β}, β ∈ ϱ v ↔ ∃ w, w ∈ W ∧ opair w v ∈ R ∧ app (wrk R W) w = β := fun {v β} =>
    (mem_sep).trans (and_iff_right_of_imp fun ⟨w, hw, _, h⟩ => hW.mem_ran_wrk.2 ⟨w, hw, h⟩)
  have hϱO : ∀ v, v ∈ Q → IsOrd (ϱ v) := fun v hv => by
    refine ⟨fun β hβ γ hγ => ?_, fun β hβ => ?_⟩
    · obtain ⟨w, hw, hwv, rfl⟩ := hϱm.1 hβ
      obtain ⟨w', hw', hw1, rfl⟩ := (hW.isRkOn_wrk.mem_iff hw).1 hγ
      exact hϱm.2 ⟨w', hw', hR _ (hWQ _ hw') _ (hWQ _ hw) _ hv hw1 hwv, rfl⟩
    · obtain ⟨w, hw, -, rfl⟩ := hϱm.1 hβ
      exact (hW.isOrd_wrk hw).1
  have hϱθ : ∀ v, v ∈ Q → ϱ v ∈ succ (ran (wrk R W)) := fun v hv => ((hϱO v hv).mem_succ_iff hθO).2 fun β hβ => ((mem_sep).1 hβ).1
  have hϱW : ∀ {v}, v ∈ W → ϱ v = app (wrk R W) v := fun {v} hv => SetModel.ext fun β => by
    rw [hϱm, hW.isRkOn_wrk.mem_iff hv]; simp only [eq_comm]
  -- the second coordinate
  let q : V → V → V := fun k v => sep η fun β => v ∈ W ∨ β ∈ app (wrk R (S k)) v
  have hq : DT fun c : Fin 2 → V => q (c 0) (c 1) := by prove_def
  have hq' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => q (f c) (g c) := fun {_ f g} hf hg => hq.subst (t := ![f, g]) fun i => by fin_cases i <;> assumption
  have hqW : ∀ {k v}, v ∈ W → q k v = η := fun {k v} hv => SetModel.ext fun β => (mem_sep).trans (and_iff_left (.inl hv))
  have hqk : ∀ {k v}, k ∈ (omega : V) → v ∈ S k → app (wrk R (S k)) v ∈ η := fun {k v} hk hv => hηO.trans ((hSo k hk).mem_ran_wrk.2 ⟨v, hv, rfl⟩) (hη1 k hk)
  have hqN : ∀ {k v}, k ∈ (omega : V) → v ∈ S k → v ∉ W → q k v = app (wrk R (S k)) v := fun {k v} hk hv hvW => SetModel.ext fun β =>
    (mem_sep).trans ⟨fun h1 => h1.2.resolve_left hvW, fun h1 => ⟨hηO.trans h1 (hqk hk hv), .inr h1⟩⟩
  have hqη : ∀ {k v}, k ∈ (omega : V) → v ∈ S k → q k v ∈ succ η := fun {k v} hk hv => by
    by_cases hvW : v ∈ W
    · rw [hqW hvW]; exact mem_succ.2 (.inr rfl)
    · rw [hqN hk hv hvW]; exact mem_succ.2 (.inl (hqk hk hv))
  -- the lexicographic order of the positions, and its rank function
  have hB := isWellOn_lexR (isWellOn_memR hηO.succ) (isWellOn_memR (isOrd_omega (V := V)))
  have hL := isWellOn_lexR (isWellOn_memR hθO.succ) hB
  have hLs : SizeLt (prod (succ (ran (wrk R W))) (prod (succ η) omega)) l := hl.prod ⟨_, hl.succ_mem hθ, .refl _⟩ (hl.prod ⟨_, hl.succ_mem hη, .refl _⟩ hl.omega_lt)
  have hLm : ∀ {a b n a' b' n' : V}, a ∈ succ (ran (wrk R W)) → b ∈ succ η → n ∈ (omega : V) → a' ∈ succ (ran (wrk R W)) → b' ∈ succ η → n' ∈ (omega : V) →
      (a ∈ a' ∨ (a = a' ∧ (b ∈ b' ∨ (b = b' ∧ n ∈ n')))) →
      opair (opair a (opair b n)) (opair a' (opair b' n')) ∈ lexR (memR (succ (ran (wrk R W)))) (succ (ran (wrk R W))) (lexR (memR (succ η)) (succ η) (memR omega) omega) (prod (succ η) omega) :=
    fun ha hb hn ha' hb' hn' h1 => opair_mem_lexR.2 ⟨⟨⟨ha, opair_mem_prod.2 ⟨hb, hn⟩⟩, ha', opair_mem_prod.2 ⟨hb', hn'⟩⟩, h1.imp (fun h2 => opair_mem_memR.2 ⟨ha, ha', h2⟩) fun h2 =>
      ⟨h2.1, opair_mem_lexR.2 ⟨⟨⟨hb, hn⟩, hb', hn'⟩, h2.2.imp (fun h3 => opair_mem_memR.2 ⟨hb, hb', h3⟩) fun h3 => ⟨h3.1, opair_mem_memR.2 ⟨hn, hn', h3.2⟩⟩⟩⟩⟩
  generalize lexR (memR (succ (ran (wrk R W)))) (succ (ran (wrk R W))) (lexR (memR (succ η)) (succ η) (memR omega) omega) (prod (succ η) omega) = L at hL hLm
  generalize hPos : prod (succ (ran (wrk R W))) (prod (succ η) omega) = Pos at hL hLs
  have hPl : ∀ p, p ∈ Pos → app (wrk L Pos) p ∈ l := fun p hp => hL.wrk_mem hlc hp (.mono (leC_of_subset fun z hz => ((mem_sep).1 hz).1) hLs)
  let hh : V → V := fun k => lam (prod (S k) omega) fun p => app c (app (wrk L Pos) (opair (ϱ (pfst p)) (opair (q k (pfst p)) (psnd p))))
  have hhd : DT fun c : Fin 1 → V => hh (c 0) := by prove_def
  have hhd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => hh (f c) := fun hf => hhd.subst (t := fun _ => _) fun _ => hf
  have happ : ∀ {k v n}, v ∈ S k → n ∈ (omega : V) → app (hh k) (opair v n) = app c (app (wrk L Pos) (opair (ϱ v) (opair (q k v) n))) := fun {k v n} hv hn => by
    refine (app_lam (opair_mem_prod.2 ⟨hv, hn⟩)).trans ?_
    rw [pfst_opair, psnd_opair]
  have hpos : ∀ {k v n}, k ∈ (omega : V) → v ∈ S k → n ∈ (omega : V) → opair (ϱ v) (opair (q k v) n) ∈ Pos := fun {k v n} hk hv hn => by
    rw [← hPos]; exact opair_mem_prod.2 ⟨hϱθ v (hSQ k hk v hv), opair_mem_prod.2 ⟨hqη hk hv, hn⟩⟩
  have hbs : ∀ {k v}, v ∈ S k → app (bs (S k) (hh k)) v = bigU omega fun n => app c (app (wrk L Pos) (opair (ϱ v) (opair (q k v) n))) := fun {k v} hv => by
    rw [bs, app_lam hv]
    exact bigU_congr fun n hn => happ hv hn
  refine ⟨lam omega fun k => bs (S k) (hh k), fun k hk => ⟨?_, fun j hj v hvW hvk hvj => ?_⟩⟩
  · rw [app_lam hk]
    refine ⟨hh k, ⟨(isFn_lam _).isFunc fun p hp => ?_, fun v n v' n' hv hn hv' hn' h1 => ?_⟩, rfl⟩
    · obtain ⟨v, n, hv, hn, rfl⟩ := mem_prod.1 hp
      rw [happ hv hn]
      exact hc.app_mem (hPl _ (hpos hk hv hn))
    · rw [happ hv hn, happ hv' hn']
      refine hc1 _ _ (hPl _ (hpos hk hv' hn')) ((hL.wrk_mem_iff (hpos hk hv hn) (hpos hk hv' hn')).2 (hLm (hϱθ v (hSQ k hk v hv)) (hqη hk hv) hn (hϱθ v' (hSQ k hk v' hv')) (hqη hk hv') hn' ?_))
      rcases h1 with h1 | ⟨rfl, h1⟩
      · by_cases hvW : v ∈ W
        · exact .inl (hϱm.2 ⟨v, hvW, h1, (hϱW hvW).symm⟩)
        · have h2 : ϱ v ⊆ ϱ v' := fun β hβ => by
            obtain ⟨w, hw, hwv, h3⟩ := hϱm.1 hβ
            exact hϱm.2 ⟨w, hw, hR _ (hWQ _ hw) _ (hSQ k hk v hv) _ (hSQ k hk v' hv') hwv h1, h3⟩
          rcases ((hϱO v (hSQ k hk v hv)).subset_iff (hϱO v' (hSQ k hk v' hv'))).1 h2 with h3 | h3
          · exact .inl h3
          · refine .inr ⟨h3, .inl ?_⟩
            rw [hqN hk hv hvW]
            by_cases hvW' : v' ∈ W
            · rw [hqW hvW']; exact hqk hk hv
            · rw [hqN hk hv' hvW']; exact ((hSo k hk).wrk_mem_iff hv hv').2 h1
      · exact .inr ⟨rfl, .inr ⟨rfl, h1⟩⟩
  · rw [app_lam hk, app_lam hj, hbs hvk, hbs hvj]
    refine bigU_congr fun n _ => ?_
    rw [hqW hvW, hqW hvW]

/-- The Brouwer–Kleene order is transitive on all pairs of finite sequences of the same length. -/
theorem bkR_trans (hκ : IsOrd κ) : ∀ x, x ∈ seqP κ → ∀ y, y ∈ seqP κ → ∀ z, z ∈ seqP κ → opair x y ∈ bkR κ → opair y z ∈ bkR κ → opair x z ∈ bkR κ := fun x hx y hy z hz => by
  have h1 : ∀ p, p ∈ seqP κ → dom (pfst p) ∈ (omega : V) := fun p hp => by
    obtain ⟨u, t, hu, -, -, rfl⟩ := mem_seqP.1 hp
    rw [pfst_opair]; exact (mem_FinSeq_dom hu).1
  have h2 : ∀ a b, a ∈ (omega : V) → b ∈ (omega : V) → ∃ N, N ∈ (omega : V) ∧ a ⊆ N ∧ b ⊆ N := fun a b ha hb =>
    ((isOrd_of_mem_omega ha).mem_or_subset (isOrd_of_mem_omega hb)).elim (fun h => ⟨b, hb, (isOrd_of_mem_omega hb).1 a h, Subset.refl _⟩) fun h => ⟨a, ha, Subset.refl _, h⟩
  obtain ⟨N, hN, h3, h4⟩ := h2 _ _ (h1 x hx) (h1 y hy)
  obtain ⟨M, hM, h5, h6⟩ := h2 _ _ hN (h1 z hz)
  have h7 := isWellOn_bkR_of_bounded (S := sep (seqP κ) fun p => dom (pfst p) ⊆ M) hκ (fun p hp => ((mem_sep).1 hp).1) hM fun u t hp => by
    have h8 := ((mem_sep).1 hp).2; rwa [pfst_opair] at h8
  exact h7.1 x ((mem_sep).2 ⟨hx, Subset.trans h3 h5⟩) y ((mem_sep).2 ⟨hy, Subset.trans h4 h5⟩) z ((mem_sep).2 ⟨hz, h6⟩)

end Agree

/-! ### The operator -/

/-- The nodes `u` of the system `ν` that are alive at `s`: the code of `u` is below the length of `s`, and `(s ↾ |u|, u)` is in the tree `D`. -/
noncomputable def Alv (D ν s : V) : V := sep (dom ν) fun u => cod u ∈ dom s ∧ opair (rst s (dom u)) u ∈ D

@[defn] protected theorem DT.Alv {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => Alv (f c) (g c) (h c) := by
  unfold SetModel.Alv; prove_def

/-- The pairs `(u, t)` of a node `u` that is alive at `s` and a sequence `t` of the same length of elements of `κ`. -/
noncomputable def nS (κ D ν s : V) : V := sep (seqP κ) fun p => pfst p ∈ Alv D ν s

@[defn] protected theorem DT.nS {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DT fun c => nS (f c) (g c) (h c) (k c) := by
  unfold SetModel.nS; prove_def

/-- The sequence of length `|s|` of the ordinals that the sections of the function `f` represent: at the code of a node `u` that is alive at `s` the ordinal of `t ↦ f(u, t)` modulo
`ν_u`, and `0` at the other numbers. -/
noncomputable def nPhi (κ l D ν s f : V) : V :=
  lam (dom s) fun i => bigU (sep (Alv D ν s) fun u => cod u = i) fun u => ur (FinSeq κ) l (app ν u) (lam (FinSeq κ) fun t => app f (opair u t))

@[defn] protected theorem DT.nPhi {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => nPhi (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.nPhi; prove_def

/-- **The system for "there is no `y`".** For a system `ν` with support `κ`, a partition cardinal `l` and a tree `D` of pairs, `X` is in the ultrafilter at `s` if the sequence of
ordinals `nPhi κ l D ν s f` is in `X` for almost all functions `f` from `nS κ D ν s` to `l`, for the partition measure of the Brouwer–Kleene order. The support is `ρ`. -/
noncomputable def nex (κ l ρ D ν : V) : V := lam (FinSeq omega) fun s => sep (power (FinSeq ρ)) fun X =>
  sep (funcs (nS κ D ν s) l) (fun f => nPhi κ l D ν s f ∈ X) ∈ pm l (bkR κ) (nS κ D ν s)

@[defn] protected theorem DT.nex {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => nex (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.nex; prove_def

/-- **The tree of the system `nex κ l ρ D ν`**: the pairs `(s, a)` of sequences of the same length such that the ordinal of `a` at the code of a node `u` that is alive at `s` is represented
modulo `ν_u`, and is below the image of the ordinal at each proper initial segment of `u` that is alive. -/
noncomputable def ms (κ l ρ D ν : V) : V := sep (prod (FinSeq omega) (FinSeq ρ)) fun p => dom (psnd p) = dom (pfst p) ∧ ∀ u, u ∈ Alv D ν (pfst p) →
  app (psnd p) (cod u) ∈ jO (FinSeq κ) l (app ν u) ∧ ∀ k, k ∈ dom u → rst u k ∈ Alv D ν (pfst p) →
    app (psnd p) (cod u) ∈ jj (FinSeq κ) l (app ν (rst u k)) (app ν u) k (app (psnd p) (cod (rst u k)))

@[defn] protected theorem DT.ms {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => ms (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.ms; prove_def

/-- The set of pairs `D` is closed under restriction. -/
def IsPairTree (D : V) : Prop := ∀ s u, opair s u ∈ D → ∀ k, k ∈ dom u → opair (rst s k) (rst u k) ∈ D

@[defn] protected theorem DP.isPairTree {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsPairTree (f c) := by unfold SetModel.IsPairTree; prove_def

/-- The reals `x` such that no real `y` in `B` gives a branch `(x, y)` of `D`. -/
noncomputable def nexR (D B : V) : V := sep (Rl V) fun x => ¬ ∃ y, y ∈ B ∧ ∀ n, n ∈ (omega : V) → opair (rst x n) (rst y n) ∈ D

@[defn] protected theorem DT.nexR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => nexR (f c) (g c) := by unfold SetModel.nexR; prove_def

/-- The hypotheses on the data of `nex κ l ρ D ν`: `ν` is a system with infinite support `κ` below the partition cardinal `l`, the functions to `l` are prewellordered modulo its
ultrafilters, and the ordinals that they represent are in `ρ`. -/
structure NexHyp (κ l ρ ν : V) : Prop where
  pc : IsPC l
  sys : IsSys κ ν
  sub : omega ⊆ κ
  mem : κ ∈ l
  ulp : ∀ u, u ∈ dom ν → IsUlp (FinSeq κ) l (app ν u)
  bd : ∀ u, u ∈ dom ν → jO (FinSeq κ) l (app ν u) ⊆ ρ

section Operator

variable {κ l ρ D ν s u t k f g a X x i θ : V}

theorem mem_Alv : u ∈ Alv D ν s ↔ u ∈ dom ν ∧ cod u ∈ dom s ∧ opair (rst s (dom u)) u ∈ D := by rw [Alv, mem_sep]

/-- Whether a node `u` is alive at the restriction of `g` to `k` depends only on `g` and on whether the code of `u` is below `k`. -/
theorem mem_Alv_rst (hν : IsSys κ ν) (hk : k ∈ (omega : V)) (hd : dom (rst g k) = k) : u ∈ Alv D ν (rst g k) ↔ u ∈ dom ν ∧ cod u ∈ k ∧ opair (rst g (dom u)) u ∈ D := by
  rw [mem_Alv, hd]
  refine and_congr_right fun hu => and_congr_right fun h => ?_
  rw [rst_rst fun z hz => (isOrd_of_mem_omega hk).trans (dom_subset_cod (hν.mem_FinSeq hu) z hz) h]

theorem opair_mem_nS : opair u t ∈ nS κ D ν s ↔ opair u t ∈ seqP κ ∧ u ∈ Alv D ν s := by rw [nS, mem_sep, pfst_opair]

theorem nS_subset : nS κ D ν s ⊆ seqP κ := fun _ hp => ((mem_sep).1 hp).1

theorem mem_nexR {B : V} : x ∈ nexR D B ↔ x ∈ Rl V ∧ ¬ ∃ y, y ∈ B ∧ ∀ n, n ∈ (omega : V) → opair (rst x n) (rst y n) ∈ D := by rw [nexR, mem_sep]

theorem mem_app_nex (hs : s ∈ FinSeq (omega : V)) : X ∈ app (nex κ l ρ D ν) s ↔
    X ⊆ FinSeq ρ ∧ sep (funcs (nS κ D ν s) l) (fun f => nPhi κ l D ν s f ∈ X) ∈ pm l (bkR κ) (nS κ D ν s) := by rw [nex, app_lam hs, mem_sep, mem_power]

theorem dom_nex : dom (nex κ l ρ D ν) = FinSeq omega := (isFn_lam _).dom_eq

/-- The image of an ultrafilter under a map. -/
theorem IsUltOn.map {Z Z' U : V} (h : IsUltOn Z U) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (hm : ∀ z, z ∈ Z → F z ∈ Z') :
    IsUltOn Z' (sep (power Z') fun X => sep Z (fun z => F z ∈ X) ∈ U) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  have h1 : ∀ X, X ∈ sep (power Z') (fun X => sep Z (fun z => F z ∈ X) ∈ U) ↔ X ⊆ Z' ∧ sep Z (fun z => F z ∈ X) ∈ U := fun X => by rw [mem_sep, mem_power]
  have h2 : ∀ X z, z ∈ sep Z (fun z => F z ∈ X) ↔ z ∈ Z ∧ F z ∈ X := fun X z => mem_sep
  refine ⟨fun X hX => ((h1 X).1 hX).1, fun X Y hX hXY hY => (h1 Y).2 ⟨hY, h.up _ _ ((h1 X).1 hX).2 (fun z hz => ?_) fun z hz => ((h2 Y z).1 hz).1⟩,
    fun X Y hX hY => (h1 _).2 ⟨fun z hz => ((h1 X).1 hX).1 z (mem_inter.1 hz).1, ?_⟩, fun X hX => ?_, fun h3 => ?_⟩
  · exact (h2 Y z).2 ⟨((h2 X z).1 hz).1, hXY _ ((h2 X z).1 hz).2⟩
  · refine h.up _ _ (h.inter _ _ ((h1 X).1 hX).2 ((h1 Y).1 hY).2) (fun z hz => ?_) fun z hz => ((h2 _ z).1 hz).1
    obtain ⟨h3, h4⟩ := mem_inter.1 hz
    exact (h2 _ z).2 ⟨((h2 X z).1 h3).1, mem_inter.2 ⟨((h2 X z).1 h3).2, ((h2 Y z).1 h4).2⟩⟩
  · refine (h.dich _ fun z hz => ((h2 X z).1 hz).1).imp (fun h3 => (h1 X).2 ⟨hX, h3⟩) fun h3 => (h1 _).2 ⟨fun z hz => (mem_sdiff.1 hz).1, ?_⟩
    refine h.up _ _ h3 (fun z hz => ?_) fun z hz => ((h2 _ z).1 hz).1
    obtain ⟨h4, h5⟩ := mem_sdiff.1 hz
    exact (h2 _ z).2 ⟨h4, mem_sdiff.2 ⟨hm z h4, fun h6 => h5 ((h2 X z).2 ⟨h4, h6⟩)⟩⟩
  · obtain ⟨z, hz⟩ := h.nonempty ((h1 _).1 h3).2
    exact notMem_empty _ ((h2 _ z).1 hz).2

namespace NexHyp

variable (h : NexHyp κ l ρ ν)

include h

theorem isOrd : IsOrd κ := h.pc.smallCard.isOrd.mem h.mem

theorem empty_mem_l : ∅ ∈ l := h.pc.smallCard.isOrd.trans empty_mem_omega h.pc.2.1

theorem isWellOn (hs : s ∈ FinSeq (omega : V)) : IsWellOn (bkR κ) (nS κ D ν s) := by
  have hd := (mem_FinSeq_dom hs).1
  refine isWellOn_bkR_of_bounded h.isOrd nS_subset hd fun u t hu z hz => ?_
  obtain ⟨h1, h2, -⟩ := mem_Alv.1 (opair_mem_nS.1 hu).2
  exact (isOrd_of_mem_omega hd).trans (dom_subset_cod (h.sys.mem_FinSeq h1) z hz) h2

theorem sizeLt : SizeLt (nS κ D ν s) l := ⟨κ, h.mem, (leC_of_subset nS_subset).trans (seqP_leC h.isOrd h.sub)⟩

theorem isUltOn (hs : s ∈ FinSeq (omega : V)) : IsUltOn (funcs (nS κ D ν s) l) (pm l (bkR κ) (nS κ D ν s)) := isUltOn_pm h.pc (h.isWellOn hs) h.sizeLt

/-- The sections of a function on a set of pairs, as functions on all finite sequences. -/
theorem section_mem {S : V} (hf : f ∈ funcs S l) (u : V) : lam (FinSeq κ) (fun t => app f (opair u t)) ∈ funcs (FinSeq κ) l :=
  mem_funcs.2 ((isFn_lam _).isFunc fun t ht => by
    rw [app_lam ht]
    by_cases h1 : opair u t ∈ S
    · exact (mem_funcs.1 hf).app_mem h1
    · rw [app_eq_empty_of_notMem (by rwa [(mem_funcs.1 hf).dom_eq])]; exact h.empty_mem_l)

omit h in
theorem app_nPhi (hν : IsSys κ ν) (hu : u ∈ Alv D ν s) : app (nPhi κ l D ν s f) (cod u) = ur (FinSeq κ) l (app ν u) (lam (FinSeq κ) fun t => app f (opair u t)) := by
  obtain ⟨h1, h2, -⟩ := mem_Alv.1 hu
  rw [nPhi, app_lam h2]
  refine SetModel.ext fun z => ?_
  rw [mem_bigU]
  refine ⟨fun ⟨v, hv, hz⟩ => ?_, fun hz => ⟨u, (mem_sep).2 ⟨hu, rfl⟩, hz⟩⟩
  obtain ⟨h3, h4⟩ := (mem_sep).1 hv
  rwa [cod_inj (hν.mem_FinSeq (mem_Alv.1 h3).1) (hν.mem_FinSeq h1) h4] at hz

omit h in
theorem app_nPhi_of_dead (hi : i ∈ dom s) (h1 : ∀ u, u ∈ Alv D ν s → cod u ≠ i) : app (nPhi κ l D ν s f) i = ∅ := by
  rw [nPhi, app_lam hi]
  refine eq_empty_iff.2 fun z hz => ?_
  obtain ⟨u, hu, -⟩ := (mem_bigU).1 hz
  exact h1 u ((mem_sep).1 hu).1 ((mem_sep).1 hu).2

theorem empty_mem_support : ∅ ∈ ρ := by
  have h1 := h.ulp ∅ h.sys.root
  have h2 : lam (FinSeq κ) (fun _ => ∅) ∈ funcs (FinSeq κ) l := mem_funcs.2 ((isFn_lam _).isFunc fun t ht => by rw [app_lam ht]; exact h.empty_mem_l)
  have h3 := h1.ur_mem_jO h2
  refine h.bd ∅ h.sys.root _ ((isOrd_empty.mem_or_subset h1.isOrd_jO).resolve_right fun h4 => notMem_empty _ (h4 _ h3))

theorem nPhi_mem (hs : s ∈ FinSeq (omega : V)) (hf : f ∈ funcs (nS κ D ν s) l) : nPhi κ l D ν s f ∈ FinSeq ρ := by
  refine mem_FinSeq.2 ⟨dom s, (mem_FinSeq_dom hs).1, IsFn.isFunc (isFn_lam _) fun i hi => ?_⟩
  by_cases h1 : ∃ u, u ∈ Alv D ν s ∧ cod u = i
  · obtain ⟨u, hu, rfl⟩ := h1
    have h2 := (mem_Alv.1 hu).1
    rw [app_nPhi h.sys hu]
    exact h.bd u h2 _ ((h.ulp u h2).ur_mem_jO (h.section_mem hf u))
  · push Not at h1
    rw [app_nPhi_of_dead hi h1]; exact h.empty_mem_support

omit h in
theorem dom_nPhi : dom (nPhi κ l D ν s f) = dom s := (isFn_lam _).dom_eq

theorem mem_Alv_rst_iff (hs : s ∈ FinSeq (omega : V)) (hk : k ∈ succ (dom s)) : u ∈ Alv D ν (rst s k) ↔ u ∈ Alv D ν s ∧ cod u ∈ k := by
  have h1 := rst_mem_FinSeq hs hk
  have hks : k ⊆ dom s := fun z hz => (mem_succ.1 hk).elim (fun h1 => (isOrd_of_mem_omega (mem_FinSeq_dom hs).1).trans hz h1) fun h1 => h1 ▸ hz
  rw [mem_Alv_rst h.sys (h1.2 ▸ (mem_FinSeq_dom h1.1).1) h1.2, mem_Alv]
  exact ⟨fun h2 => ⟨⟨h2.1, hks _ h2.2.1, h2.2.2⟩, h2.2.1⟩, fun h2 => ⟨h2.1.1, h2.2, h2.1.2.2⟩⟩

theorem nS_rst_subset (hs : s ∈ FinSeq (omega : V)) (hk : k ∈ succ (dom s)) : nS κ D ν (rst s k) ⊆ nS κ D ν s := fun p hp =>
  (mem_sep).2 ⟨((mem_sep).1 hp).1, ((h.mem_Alv_rst_iff hs hk).1 ((mem_sep).1 hp).2).1⟩

/-- The sequence for a restriction of `s` is the restriction of the sequence for `s`. -/
theorem nPhi_rst (hs : s ∈ FinSeq (omega : V)) (hk : k ∈ succ (dom s)) (hf : f ∈ funcs (nS κ D ν s) l) :
    rst (nPhi κ l D ν s f) k = nPhi κ l D ν (rst s k) (rst f (nS κ D ν (rst s k))) := by
  have hks : k ⊆ dom s := fun z hz => (mem_succ.1 hk).elim (fun h1 => (isOrd_of_mem_omega (mem_FinSeq_dom hs).1).trans hz h1) fun h1 => h1 ▸ hz
  have hS := h.nS_rst_subset (D := D) hs hk
  rw [nPhi, rst_lam (by prove_def) hks, nPhi, (rst_mem_FinSeq hs hk).2]
  refine lam_congr fun i hi => ?_
  have h2 : sep (Alv D ν s) (fun u => cod u = i) = sep (Alv D ν (rst s k)) fun u => cod u = i := SetModel.ext fun u => by
    rw [mem_sep, mem_sep, h.mem_Alv_rst_iff hs hk]
    exact ⟨fun h3 => ⟨⟨h3.1, h3.2 ▸ hi⟩, h3.2⟩, fun h3 => ⟨h3.1.1, h3.2⟩⟩
  rw [h2]
  refine bigU_congr fun u hu => ?_
  congr 1
  refine lam_congr fun t _ => ?_
  have hu' := ((mem_sep).1 hu).1
  by_cases h3 : opair u t ∈ seqP κ
  · rw [(mem_funcs.1 hf).app_rst hS (opair_mem_nS.2 ⟨h3, hu'⟩)]
  · rw [app_eq_empty_of_notMem (by rw [(mem_funcs.1 hf).dom_eq]; exact fun h4 => h3 (opair_mem_nS.1 h4).1),
      app_eq_empty_of_notMem (by rw [((mem_funcs.1 hf).rst hS).dom_eq]; exact fun h4 => h3 (opair_mem_nS.1 h4).1)]

/-- **The operator gives a system** with support `ρ`, defined at all finite sequences of numbers. -/
theorem isSys : IsSys ρ (nex κ l ρ D ν) := by
  refine ⟨⟨_, isFn_lam _, Subset.refl _⟩, ?_, ?_, ?_, ?_⟩ <;> rw [dom_nex]
  · exact empty_mem_FinSeq _
  · exact fun s k hs hk => (rst_mem_FinSeq hs (mem_succ.2 (.inl hk))).1
  · intro s hs
    have h1 := (h.isUltOn (D := D) hs).map (F := nPhi κ l D ν s) (by prove_def) fun f hf => h.nPhi_mem hs hf
    refine ⟨?_, (mem_app_nex hs).2 ⟨fun a ha => ((mem_sep).1 ha).1, ?_⟩⟩
    · rw [nex, app_lam hs]; exact h1
    · refine (h.isUltOn hs).up _ _ (h.isUltOn hs).top_mem (fun f hf => (mem_sep).2 ⟨hf, (mem_sep).2 ⟨h.nPhi_mem hs hf, dom_nPhi⟩⟩) fun f hf => ((mem_sep).1 hf).1
  · intro s hs k hk X hX
    have hk' : k ∈ succ (dom s) := mem_succ.2 (.inl hk)
    have h1 := (rst_mem_FinSeq hs hk').1
    obtain ⟨-, h2⟩ := (mem_app_nex h1).1 hX
    refine (mem_app_nex hs).2 ⟨fun a ha => ((mem_sep).1 ha).1, ?_⟩
    refine (h.isUltOn hs).sep_of (pm_restrict h.pc.smallCard (h.nS_rst_subset hs hk') h2) (by prove_def) fun f hf => ?_
    obtain ⟨h3, h4⟩ := (mem_sep).1 hf
    refine (mem_sep).2 ⟨h.nPhi_mem hs h3, ?_⟩
    rw [h.nPhi_rst hs hk' h3]; exact ((mem_sep).1 h4).2

/-- **Completeness.** The ultrafilters of the system `nex κ l ρ D ν` are closed under intersections of fewer than `l` sets. -/
theorem complete (hs : s ∈ FinSeq (omega : V)) {I : V} (hI : SizeLt I l) {Y : V → V} (hY : DT fun c : Fin 1 → V => Y (c 0))
    (h1 : ∀ i, i ∈ I → Y i ∈ app (nex κ l ρ D ν) s) : sep (FinSeq ρ) (fun a => ∀ i, i ∈ I → a ∈ Y i) ∈ app (nex κ l ρ D ν) s := by
  have hY' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => Y (f c) := fun hf => hY.subst (t := fun _ => _) fun _ => hf
  refine (mem_app_nex hs).2 ⟨fun a ha => ((mem_sep).1 ha).1, ?_⟩
  refine (h.isUltOn hs).sep_of (pm_complete h.pc (h.isWellOn hs) h.sizeLt hI (Y := fun i => sep (funcs (nS κ D ν s) l) fun f => nPhi κ l D ν s f ∈ Y i) (by prove_def)
    fun i hi => ((mem_app_nex hs).1 (h1 i hi)).2) (by prove_def) fun f hf => ?_
  obtain ⟨h2, h3⟩ := (mem_sep).1 hf
  exact (mem_sep).2 ⟨h.nPhi_mem hs h2, fun i hi => ((mem_sep).1 (h3 i hi)).2⟩

end NexHyp

/-! ### The tree of the system -/

theorem opair_mem_ms : opair s a ∈ ms κ l ρ D ν ↔ (s ∈ FinSeq (omega : V) ∧ a ∈ FinSeq ρ) ∧ dom a = dom s ∧ ∀ u, u ∈ Alv D ν s →
    app a (cod u) ∈ jO (FinSeq κ) l (app ν u) ∧ ∀ k, k ∈ dom u → rst u k ∈ Alv D ν s →
      app a (cod u) ∈ jj (FinSeq κ) l (app ν (rst u k)) (app ν u) k (app a (cod (rst u k))) := by
  rw [ms, mem_sep, opair_mem_prod]; simp only [pfst_opair, psnd_opair]

namespace NexHyp

variable (h : NexHyp κ l ρ ν)

include h

theorem isTreeOn_ms : IsTreeOn (ms κ l ρ D ν) ρ := by
  refine ⟨fun z hz => ?_, fun s a k hsa hk => ?_⟩
  · obtain ⟨s, a, hs, ha, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨h1, h2⟩ := mem_FinSeq_dom hs
    refine ⟨dom s, h1, s, a, h2, ?_, rfl⟩
    rw [← (opair_mem_ms.1 hz).2.1]; exact (mem_FinSeq_dom ha).2
  · obtain ⟨⟨hs, ha⟩, h1, h2⟩ := opair_mem_ms.1 hsa
    have hd := (mem_FinSeq_dom hs).1
    rcases (isOrd_of_mem_omega hk).mem_or_subset (isOrd_of_mem_omega hd) with h3 | h3
    · have hk1 : k ∈ succ (dom s) := mem_succ.2 (.inl h3)
      have hk2 : k ∈ succ (dom a) := by rwa [h1]
      have h4 : ∀ u, u ∈ Alv D ν (rst s k) → u ∈ Alv D ν s ∧ app (rst a k) (cod u) = app a (cod u) := fun u hu => by
        obtain ⟨h5, h6⟩ := (h.mem_Alv_rst_iff hs hk1).1 hu
        exact ⟨h5, (mem_FinSeq_dom ha).2.app_rst (by rw [h1]; exact (isOrd_of_mem_omega hd).1 k h3) h6⟩
      refine opair_mem_ms.2 ⟨⟨(rst_mem_FinSeq hs hk1).1, (rst_mem_FinSeq ha hk2).1⟩, by rw [(rst_mem_FinSeq hs hk1).2, (rst_mem_FinSeq ha hk2).2], fun u hu => ?_⟩
      obtain ⟨h5, h6⟩ := h4 u hu
      rw [h6]
      refine ⟨(h2 u h5).1, fun j hj hv => ?_⟩
      obtain ⟨h7, h8⟩ := h4 _ hv
      rw [h8]; exact (h2 u h5).2 j hj h7
    · rwa [rst_eq_self_of_subset hs h3, rst_eq_self_of_subset ha (h1.symm ▸ h3)]

/-- **The sections of the tree are in the ultrafilters of the system.** -/
theorem ms_mem (hs : s ∈ FinSeq (omega : V)) : sep (FinSeq ρ) (fun a => opair s a ∈ ms κ l ρ D ν) ∈ app (nex κ l ρ D ν) s := by
  have hl := h.pc.smallCard
  refine (mem_app_nex hs).2 ⟨fun a ha => ((mem_sep).1 ha).1, mem_pm.2 ⟨fun f hf => ((mem_sep).1 hf).1, l, isClub_self hl, fun f hf => ?_⟩⟩
  have hf' := hf.mem_funcs hl (Subset.refl l)
  have h0 := h.nPhi_mem hs hf'
  refine (mem_sep).2 ⟨hf', (mem_sep).2 ⟨h0, opair_mem_ms.2 ⟨⟨hs, h0⟩, dom_nPhi, fun u hu => ?_⟩⟩⟩
  have hu1 := (mem_Alv.1 hu).1
  rw [app_nPhi h.sys hu]
  refine ⟨(h.ulp u hu1).ur_mem_jO (h.section_mem hf' u), fun k hk hv => ?_⟩
  have hv1 := (mem_Alv.1 hv).1
  rw [app_nPhi h.sys hv]
  have huF := h.sys.mem_FinSeq hu1
  have hkω := isOrd_omega.trans hk (mem_FinSeq_dom huF).1
  refine ((h.ulp _ hv1).ur_mem_jj_iff (h.ulp u hu1) (fun t ht => rst_mem_FinSeq_of_mem_omega ht hkω) (fun X hX => h.sys.coh u hu1 k hk X hX) (h.section_mem hf' _) (h.section_mem hf' u)).2 ?_
  refine (h.ulp u hu1).ult.sep_of (h.sys.ult u hu1).2 (by prove_def) fun t ht => ?_
  obtain ⟨ht1, ht2⟩ := (mem_sep).1 ht
  have h2 : opair u t ∈ seqP κ := opair_mem_seqP.2 ⟨huF, ht1, ht2.symm⟩
  obtain ⟨h3, -, h4⟩ := rst_mem_bkR h2 hk
  rw [app_lam ht1, app_lam (rst_mem_FinSeq_of_mem_omega ht1 hkω)]
  exact hf.app_mem hl (Subset.refl l) (opair_mem_nS.2 ⟨h2, hu⟩) (opair_mem_nS.2 ⟨h3, hv⟩) h4

/-- **Branches of the tree give reals outside the projection.** If `x` is in the projection of the tree of the system `nex κ l ρ D ν`, there is no `y` in the set of `ν` with
`(x, y)` a branch of `D`: the ordinals of the branch at the codes of the initial segments of `y` would descend. -/
theorem proj_ms_subset (hDC : DC V) : proj (ms κ l ρ D ν) ρ ⊆ nexR D (SS ν) := fun x hx => by
  obtain ⟨hx, a, ha, hb⟩ := mem_proj.1 hx
  refine mem_nexR.2 ⟨mem_Rl.2 hx, fun ⟨y, hy, hxy⟩ => ?_⟩
  obtain ⟨hyR, hyd, hyc⟩ := mem_SS.1 hy
  have hyf := mem_Rl.1 hyR
  have hdx : ∀ {m}, m ∈ (omega : V) → dom (rst x m) = m := fun hm => (hx.rst (mem_omega_subset hm)).dom_eq
  have hdy : ∀ {m}, m ∈ (omega : V) → dom (rst y m) = m := fun hm => (hyf.rst (mem_omega_subset hm)).dom_eq
  refine (h.sys.isCohSeq hyf hyd).not_descending (l := l) (fun m hm => by rw [app_lam hm]; exact h.ulp _ (hyd m hm)) (hDC _) hyc (a := lam omega fun m => app a (cod (rst y m))) fun m hm => ?_
  have hsm := succ_mem_omega hm
  rw [app_lam hm, app_lam hsm, app_lam hm, app_lam hsm]
  have hu := hyd _ hsm
  have huF := h.sys.mem_FinSeq hu
  have hN := succ_mem_omega (cod_mem huF)
  have hmu : m ∈ dom (rst y (succ m)) := by rw [hdy hsm]; exact mem_succ.2 (.inr rfl)
  have hr : rst (rst y (succ m)) m = rst y m := rst_rst fun z hz => mem_succ.2 (.inl hz)
  have hlt := cod_rst_lt huF hmu
  rw [hr] at hlt
  have h1 : rst y (succ m) ∈ Alv D ν (rst x (succ (cod (rst y (succ m))))) := (mem_Alv_rst h.sys hN (hdx hN)).2 ⟨hu, mem_succ.2 (.inr rfl), by rw [hdy hsm]; exact hxy _ hsm⟩
  have h2 : rst y m ∈ Alv D ν (rst x (succ (cod (rst y (succ m))))) := (mem_Alv_rst h.sys hN (hdx hN)).2 ⟨hyd m hm, mem_succ.2 (.inl hlt), by rw [hdy hm]; exact hxy _ hm⟩
  have h3 := ((opair_mem_ms.1 (hb _ hN)).2.2 _ h1).2 m hmu (by rwa [hr])
  have hNs := mem_omega_subset hN
  rwa [hr, ha.app_rst hNs (mem_succ.2 (.inr rfl)), ha.app_rst hNs (mem_succ.2 (.inl hlt))] at h3

/-- A thread through the sections of the tree is a branch. -/
theorem SS_nex_subset_proj : SS (nex κ l ρ D ν) ⊆ proj (ms κ l ρ D ν) ρ := fun x hx => by
  obtain ⟨hxR, -, h1⟩ := h.isSys.mem_SS_iff.1 hx
  have hx := mem_Rl.1 hxR
  have hB : ∀ {m}, m ∈ (omega : V) → app (lam omega fun m => sep (FinSeq ρ) fun a => opair (rst x m) a ∈ ms κ l ρ D ν) m = sep (FinSeq ρ) fun a => opair (rst x m) a ∈ ms κ l ρ D ν :=
    fun hm => app_lam hm
  obtain ⟨t, ht, h2⟩ := h1 _ fun m hm => by rw [hB hm]; exact h.ms_mem (hx.rst_mem_FinSeq hm)
  refine mem_proj.2 ⟨hx, t, ht, fun m hm => ?_⟩
  have h3 := h2 m hm
  rw [hB hm] at h3
  exact ((mem_sep).1 h3).2

/-- **Reals outside the projection are in the set of the system.** The functions of `exists_agree`, for the well-founded tree of a witness, give a thread. -/
theorem nexR_subset_SS_nex (hAD : AD V) (hDC : DC V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hD : IsPairTree D) : nexR D (SS ν) ⊆ SS (nex κ l ρ D ν) := fun x hx => by
  obtain ⟨hxR, hxy⟩ := mem_nexR.1 hx
  have hx := mem_Rl.1 hxR
  have hdx : ∀ {m}, m ∈ (omega : V) → dom (rst x m) = m := fun hm => (hx.rst (mem_omega_subset hm)).dom_eq
  have hxF : ∀ {m}, m ∈ (omega : V) → rst x m ∈ FinSeq (omega : V) := fun hm => hx.rst_mem_FinSeq hm
  have hκO := h.isOrd
  -- the tree of the nodes that can be extended to a real `y`, and a witness for it
  have hSm : ∀ {u}, u ∈ sep (dom ν) (fun u => opair (rst x (dom u)) u ∈ D) ↔ u ∈ dom ν ∧ opair (rst x (dom u)) u ∈ D := mem_sep
  generalize sep (dom ν) (fun u => opair (rst x (dom u)) u ∈ D) = S at hSm
  obtain ⟨A, hA⟩ := hAD.exists_isWit hθ hκ h.sys (S := S) (fun u hu => (hSm.1 hu).1) (fun u hu k hk => by
      obtain ⟨h1, h2⟩ := hSm.1 hu
      have huF := h.sys.mem_FinSeq h1
      have h3 := hD _ _ h2 k hk
      rw [rst_rst ((isOrd_of_mem_omega (mem_FinSeq_dom huF).1).1 k hk)] at h3
      refine hSm.2 ⟨h.sys.restr u k h1 hk, ?_⟩
      rwa [(rst_mem_FinSeq huF (mem_succ.2 (.inl hk))).2]) fun y hy hyS hc => hxy ⟨y, mem_SS.2 ⟨hy, fun m hm => (hSm.1 (hyS m hm)).1, hc⟩, fun m hm => by
      have h1 := (hSm.1 (hyS m hm)).2
      rwa [((mem_Rl.1 hy).rst (mem_omega_subset hm)).dom_eq] at h1⟩
  have hW := hA.isWellOn_wT h.sys hκO
  refine h.isSys.mem_SS_iff.2 ⟨hxR, fun m hm => by rw [dom_nex]; exact hxF hm, fun B hB => ?_⟩
  -- clubs for the given sets, and their intersection
  obtain ⟨Cf, -, hCf⟩ := (hDC (prod omega (power l))).exists_omega (P := fun m C => IsClub l C ∧ ∀ f, OfType (bkR κ) (nS κ D ν (rst x m)) C f → nPhi κ l D ν (rst x m) f ∈ app B m) fun m hm => by
    obtain ⟨-, C, hC, h1⟩ := mem_pm.1 ((mem_app_nex (hxF hm)).1 (hB m hm)).2
    exact ⟨C, mem_power.2 hC.1, hC, fun f hf => ((mem_sep).1 (h1 f hf)).2⟩
  have hl := h.pc.smallCard
  have hC := isClub_family hl hl.omega_lt (C := fun m => app Cf m) (by prove_def) fun m hm => (hCf m hm).1
  obtain ⟨g, hg⟩ := exists_agree (S := fun m => nS κ D ν (rst x m)) hl h.pc.2.2.1 (bkR_trans hκO) wT_subset hW ⟨κ, h.mem, (leC_of_subset wT_subset).trans (seqP_leC hκO h.sub)⟩ (by prove_def)
    (fun _ _ => nS_subset) (fun m hm => h.isWellOn (hxF hm)) (fun _ _ => h.sizeLt) hC
  have hgF : ∀ {m}, m ∈ (omega : V) → app g m ∈ funcs (nS κ D ν (rst x m)) l := fun hm => (hg _ hm).1.mem_funcs hl hC.1
  have hgB : ∀ {m}, m ∈ (omega : V) → nPhi κ l D ν (rst x m) (app g m) ∈ app B m := fun {m} hm =>
    (hCf m hm).2 _ ((hg m hm).1.mono fun α hα => ((mem_sep).1 hα).2 m hm)
  -- the values do not depend on `m`
  have key : ∀ {m j i}, m ∈ (omega : V) → j ∈ (omega : V) → i ∈ m → i ∈ j → app (nPhi κ l D ν (rst x m) (app g m)) i = app (nPhi κ l D ν (rst x j) (app g j)) i := fun {m j i} hm hj him hij => by
    have hAl : ∀ {k u}, k ∈ (omega : V) → (u ∈ Alv D ν (rst x k) ↔ u ∈ dom ν ∧ cod u ∈ k ∧ opair (rst x (dom u)) u ∈ D) := fun hk => mem_Alv_rst h.sys hk (hdx hk)
    by_cases h1 : ∃ u, u ∈ Alv D ν (rst x m) ∧ cod u = i
    · obtain ⟨u, hu, rfl⟩ := h1
      obtain ⟨h2, -, h3⟩ := (hAl hm).1 hu
      have hu' := (hAl hj).2 ⟨h2, hij, h3⟩
      rw [app_nPhi h.sys hu, app_nPhi h.sys hu', (h.ulp u h2).ur_eq_iff (h.section_mem (hgF hm) u) (h.section_mem (hgF hj) u)]
      refine (h.ulp u h2).ult.sep_of (hA.wT_section_mem h.sys (hSm.2 ⟨h2, h3⟩)) (by prove_def) fun t ht => ?_
      obtain ⟨ht, h4⟩ := (mem_sep).1 ht
      have h5 := wT_subset _ h4
      rw [app_lam ht, app_lam ht]
      exact (hg m hm).2 j hj _ h4 (opair_mem_nS.2 ⟨h5, hu⟩) (opair_mem_nS.2 ⟨h5, hu'⟩)
    · push Not at h1
      rw [app_nPhi_of_dead (by rwa [hdx hm]) h1, app_nPhi_of_dead (by rwa [hdx hj]) fun u hu h2 => ?_]
      obtain ⟨h3, -, h4⟩ := (hAl hj).1 hu
      exact h1 u ((hAl hm).2 ⟨h3, h2 ▸ him, h4⟩) h2
  have hnF : ∀ {m}, m ∈ (omega : V) → IsFunc (nPhi κ l D ν (rst x m) (app g m)) m ρ := fun {m} hm => by
    have h1 := (mem_FinSeq_dom (h.nPhi_mem (hxF hm) (hgF hm))).2
    rwa [dom_nPhi, hdx hm] at h1
  have hT : IsFunc (lam omega fun i => app (nPhi κ l D ν (rst x (succ i)) (app g (succ i))) i) omega ρ := (isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]; exact (hnF (succ_mem_omega hi)).app_mem (mem_succ.2 (.inr rfl))
  refine ⟨_, hT, fun m hm => ?_⟩
  have h1 : rst (lam omega fun i => app (nPhi κ l D ν (rst x (succ i)) (app g (succ i))) i) m = nPhi κ l D ν (rst x m) (app g m) :=
    (hT.rst (mem_omega_subset hm)).ext (hnF hm) fun i hi => by
      have hiω := mem_omega_subset hm i hi
      rw [hT.app_rst (mem_omega_subset hm) hi, app_lam hiω]
      exact key (succ_mem_omega hiω) hm (mem_succ.2 (.inr rfl)) hi
  rw [h1]; exact hgB hm

end NexHyp

/-- **The operator "there is no `y`" on systems.** Assume AD and DC, and let `ν` be a system with infinite support `κ`, below the partition cardinal `l`. For a tree `D` of pairs the system
`nex κ l ρ D ν` defines the set of the reals `x` for which there is no real `y` in the set of `ν` with `(x, y)` a branch of `D`. -/
theorem AD.SS_nex (h : AD V) (hDC : DC V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hN : NexHyp κ l ρ ν) (hD : IsPairTree D) : SS (nex κ l ρ D ν) = nexR D (SS ν) :=
  SetModel.ext fun x => ⟨fun hx => hN.proj_ms_subset hDC x (hN.SS_nex_subset_proj x hx), fun hx => hN.nexR_subset_SS_nex h hDC hθ hκ hD x hx⟩

/-- The set of the system `nex κ l ρ D ν` is the projection of its tree. -/
theorem AD.proj_ms (h : AD V) (hDC : DC V) (hθ : IsTheta θ) (hκ : κ ∈ θ) (hN : NexHyp κ l ρ ν) (hD : IsPairTree D) : proj (ms κ l ρ D ν) ρ = nexR D (SS ν) :=
  SetModel.ext fun x => ⟨fun hx => hN.proj_ms_subset hDC x hx, fun hx => hN.SS_nex_subset_proj x (hN.nexR_subset_SS_nex h hDC hθ hκ hD x hx)⟩

/-- The hypotheses on the data of the operator, for the support that consists of the ordinals that are represented modulo the ultrafilters in a set `Y`. -/
theorem AD.nexHyp {Y : V} (h : AD V) (hDC : DC V) (hl : IsPC l) (hν : IsSys κ ν) (hω : omega ⊆ κ) (hκ : κ ∈ l) (hY : ∀ u, u ∈ dom ν → app ν u ∈ Y) :
    NexHyp κ l (jS (FinSeq κ) l Y) ν :=
  ⟨hl, hν, hω, hκ, fun u hu => h.isUlp (hν.ult u hu).1 hl.smallCard.isOrd (hDC _), fun u hu _ hz => mem_jS.2 ⟨_, hY u hu, hz⟩⟩

end Operator

/-! ### The set of the ultrafilters of the systems -/

section Values

variable {κ l ρ D ν ν' s Y : V}

/-- A system is defined exactly at the nodes where its value is not empty. -/
theorem IsSys.mem_dom_iff (h : IsSys κ ν) (u : V) : u ∈ dom ν ↔ u ∈ FinSeq (omega : V) ∧ app ν u ≠ ∅ :=
  ⟨fun hu => ⟨h.mem_FinSeq hu, fun h1 => notMem_empty _ (h1 ▸ (h.ult u hu).2)⟩, fun ⟨_, h1⟩ => by_contra fun h2 => h1 (app_eq_empty_of_notMem h2)⟩

/-- **Locality.** The value of `nex κ l ρ D ν` at `s` depends only on the values of `ν` at the sequences with a code below the length of `s`. -/
theorem nex_congr (h : ∀ u, u ∈ dom ν ↔ u ∈ FinSeq (omega : V) ∧ app ν u ≠ ∅) (h' : ∀ u, u ∈ dom ν' ↔ u ∈ FinSeq (omega : V) ∧ app ν' u ≠ ∅)
    (h1 : ∀ u, u ∈ FinSeq (omega : V) → cod u ∈ dom s → app ν u = app ν' u) : app (nex κ l ρ D ν) s = app (nex κ l ρ D ν') s := by
  by_cases hs : s ∈ FinSeq (omega : V)
  · have h2 : Alv D ν s = Alv D ν' s := SetModel.ext fun u => by
      rw [mem_Alv, mem_Alv, h u, h' u]
      exact ⟨fun ⟨⟨h3, h4⟩, h5, h6⟩ => ⟨⟨h3, h1 u h3 h5 ▸ h4⟩, h5, h6⟩, fun ⟨⟨h3, h4⟩, h5, h6⟩ => ⟨⟨h3, (h1 u h3 h5).symm ▸ h4⟩, h5, h6⟩⟩
    have h3 : nS κ D ν s = nS κ D ν' s := by rw [nS, nS, h2]
    have h4 : ∀ f, nPhi κ l D ν s f = nPhi κ l D ν' s f := fun f => by
      rw [nPhi, nPhi, h2]
      refine lam_congr fun i _ => bigU_congr fun u hu => ?_
      obtain ⟨h5, h6, -⟩ := mem_Alv.1 ((mem_sep).1 hu).1
      rw [h1 u ((h' u).1 h5).1 h6]
    rw [nex, nex, app_lam hs, app_lam hs, h3]
    simp only [h4]
  · rw [app_eq_empty_of_notMem (by rwa [dom_nex]), app_eq_empty_of_notMem (by rwa [dom_nex])]

/-- The set of the ultrafilters of the systems `nex κ l ρ D ν`, for the systems `ν` with support `κ` and values in `Y`. -/
noncomputable def nexY (κ l ρ D Y : V) : V := sep (power (power (FinSeq ρ))) fun U => ∃ ν s : V, IsSys κ ν ∧ (∀ u, u ∈ dom ν → app ν u ∈ Y) ∧ s ∈ FinSeq (omega : V) ∧
  U = app (nex κ l ρ D ν) s

@[defn] protected theorem DT.nexY {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => nexY (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.nexY; prove_def

theorem app_nex_mem_nexY (hν : IsSys κ ν) (hY : ∀ u, u ∈ dom ν → app ν u ∈ Y) (hs : s ∈ FinSeq (omega : V)) : app (nex κ l ρ D ν) s ∈ nexY κ l ρ D Y :=
  (mem_sep).2 ⟨mem_power.2 fun _ hX => mem_power.2 ((mem_app_nex hs).1 hX).1, ν, s, hν, hY, hs, rfl⟩

/-- **The ultrafilters of the systems `nex κ l ρ D ν` form an image of the reals**, if `Y` is an image of the reals: the ultrafilter at `s` is given by `s` and the finite sequence of the
values of `ν` at the sequences with a code below the length of `s`. -/
theorem isImR_nexY (hY : IsImR Y) (h0 : ∃ ν, IsSys κ ν ∧ ∀ u, u ∈ dom ν → app ν u ∈ Y) : IsImR (nexY κ l ρ D Y) := by
  have hE : IsImR (Y ∪ succ ∅) := by
    refine (isImR_omega.prod hY).of_cover (F := fun p => sep (psnd p) fun _ => pfst p ≠ ∅) ⟨∅, mem_union.2 (.inr (mem_succ.2 (.inr rfl)))⟩ fun U hU => ?_
    rcases mem_union.1 hU with hU | hU
    · refine ⟨opair (succ ∅) U, opair_mem_prod.2 ⟨succ_mem_omega empty_mem_omega, hU⟩, ?_⟩
      rw [pfst_opair, psnd_opair]
      exact SetModel.ext fun z => (mem_sep).trans (and_iff_left (succ_ne_empty _))
    · obtain ⟨U₀, hU₀⟩ := hY.nonempty
      refine ⟨opair ∅ U₀, opair_mem_prod.2 ⟨empty_mem_omega, hU₀⟩, ?_⟩
      rw [pfst_opair, psnd_opair, (mem_succ.1 hU).resolve_left (notMem_empty U)]
      exact eq_empty_iff.2 fun z hz => ((mem_sep).1 hz).2 rfl
  obtain ⟨ν₀, h1, h2⟩ := h0
  refine (hE.FinSeq.prod isImR_omega.FinSeq).of_cover (F := fun p => app (nex κ l ρ D (lam (sep (FinSeq omega) fun u => app (pfst p) (cod u) ≠ ∅) fun u => app (pfst p) (cod u))) (psnd p))
    ⟨_, app_nex_mem_nexY h1 h2 (empty_mem_FinSeq _)⟩ fun U hU => ?_
  obtain ⟨-, ν, s, hν, hνY, hs, rfl⟩ := (mem_sep).1 hU
  have hd := (mem_FinSeq_dom hs).1
  have h3 : ∀ {u}, u ∈ FinSeq (omega : V) → cod u ∈ dom s → app (lam (dom s) fun i => bigU (sep (dom ν) fun u => cod u = i) fun u => app ν u) (cod u) = app ν u := fun {u} hu hus => by
    rw [app_lam hus]
    refine SetModel.ext fun z => (mem_bigU).trans ⟨fun ⟨v, hv, hz⟩ => ?_, fun hz => ⟨u, (mem_sep).2 ⟨by_contra fun h4 => ?_, rfl⟩, hz⟩⟩
    · obtain ⟨h4, h5⟩ := (mem_sep).1 hv
      rwa [cod_inj (hν.mem_FinSeq h4) hu h5] at hz
    · rw [app_eq_empty_of_notMem h4] at hz; exact notMem_empty _ hz
  have h4 : IsFunc (lam (dom s) fun i => bigU (sep (dom ν) fun u => cod u = i) fun u => app ν u) (dom s) (Y ∪ succ ∅) := (isFn_lam _).isFunc fun i hi => by
    by_cases h5 : ∃ u, u ∈ dom ν ∧ cod u = i
    · obtain ⟨u, hu, rfl⟩ := h5
      rw [h3 (hν.mem_FinSeq hu) hi]; exact mem_union.2 (.inl (hνY u hu))
    · push Not at h5
      rw [app_lam hi]
      refine mem_union.2 (.inr (mem_succ.2 (.inr (eq_empty_iff.2 fun z hz => ?_))))
      obtain ⟨u, hu, -⟩ := (mem_bigU).1 hz
      exact h5 u ((mem_sep).1 hu).1 ((mem_sep).1 hu).2
  generalize lam (dom s) (fun i => bigU (sep (dom ν) fun u => cod u = i) fun u => app ν u) = c at h3 h4
  refine ⟨opair c s, opair_mem_prod.2 ⟨mem_FinSeq.2 ⟨_, hd, h4⟩, hs⟩, ?_⟩
  simp only [pfst_opair, psnd_opair]
  have h5 : ∀ u, app (lam (sep (FinSeq omega) fun u => app c (cod u) ≠ ∅) fun u => app c (cod u)) u = sep (app c (cod u)) fun _ => u ∈ FinSeq (omega : V) := fun u => by
    by_cases h6 : u ∈ sep (FinSeq omega) fun u => app c (cod u) ≠ ∅
    · rw [app_lam h6]
      exact SetModel.ext fun z => by rw [mem_sep]; exact (and_iff_left ((mem_sep).1 h6).1).symm
    · rw [app_eq_empty_of_notMem (by rwa [(isFn_lam _).dom_eq])]
      refine (eq_empty_iff.2 fun z hz => ?_).symm
      obtain ⟨h7, h8⟩ := (mem_sep).1 hz
      exact h6 ((mem_sep).2 ⟨h8, fun h9 => notMem_empty z (h9 ▸ h7)⟩)
  refine nex_congr (fun u => ?_) hν.mem_dom_iff fun u hu hus => ?_
  · rw [(isFn_lam _).dom_eq, mem_sep]
    refine and_congr_right fun hu => ?_
    rw [h5, show sep (app c (cod u)) (fun _ => u ∈ FinSeq (omega : V)) = app c (cod u) from SetModel.ext fun z => (mem_sep).trans (and_iff_left hu)]
  · rw [h5, h3 hu hus]
    exact SetModel.ext fun z => (mem_sep).trans (and_iff_left hu)

end Values

/-! ### Uniform definitions -/

section Uniform

variable {f f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.cod (hf : UT f) : UT fun A c => cod (f A c) := by unfold SetModel.cod; prove_up

@[defnu] protected theorem UT.Alv (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) : UT fun A c => Alv (f₁ A c) (f₂ A c) (f₃ A c) := by unfold SetModel.Alv; prove_up

@[defnu] protected theorem UT.nS (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) : UT fun A c => nS (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.nS; prove_up

@[defnu] protected theorem UT.nPhi (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UT fun A c => nPhi (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by unfold SetModel.nPhi; prove_up

@[defnu] protected theorem UT.nex (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) : UT fun A c => nex (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold SetModel.nex; prove_up

@[defnu] protected theorem UT.ms (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) : UT fun A c => ms (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold SetModel.ms; prove_up

@[defnu] protected theorem UP.isPairTree (hf : UT f) : UP fun A c => IsPairTree (f A c) := by unfold SetModel.IsPairTree; prove_up

@[defnu] protected theorem UT.nexR (h₁ : UT f₁) (h₂ : UT f₂) : UT fun A c => nexR (f₁ A c) (f₂ A c) := by unfold SetModel.nexR; prove_up

@[defnu] protected theorem UT.nexY (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) : UT fun A c => nexY (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold SetModel.nexY; prove_up

end Uniform

end SetModel
