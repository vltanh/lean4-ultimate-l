module

public import UltimateL.Basic.Suslin.LocalConditions
public import UltimateL.Basic.Suslin.StrongCodes
public import UltimateL.Basic.Suslin.SuslinDescent

/-!
# The Suslin representation of a union of sets with infinitary codes

Let `W` be a transitive class of a larger model `W'` (`EndEmb.IsLarger`), and let `D ∈ W` be a set of reals that is, in `W'`, the union over `α ∈ ρ` of the sets with the codes `app S α` and the nodes
`app R α`. In the game of `StrongCodes` the players build a sequence `p` of moves in `uuC κ₁ c ρ L I`, and the first player wins if the list of answers `asR B p` describes only elements of `D`.

* `Loc Z F`: the value `F v` for a sequence `v : ω → Z` depends on finitely many terms of `v`.
* `isSus_runs`: the set of the reals that are described at the second term by the answers in a run by a strategy `σ` of the first player is the projection of a tree on `ω × l`, if the set of the moves
  injects into the infinite ordinal `l`.
* `IsCodeSys.uuC_leC`: the set of the moves injects into `l` if `ρ` does and `l` bounds the ordinals of the indexings.
* `EndEmb.map_wwC`: the payoff set is the same in models with the same reals.
* `EndEmb.IsLarger.susOfCodes`: if `ρ` injects into `κ` and the ordinals of the indexings are at most `κ`, where `κ` is an infinite ordinal below the `Θ` of `W`, then `D` is the projection of a tree on
  `ω × κ` in `W`. The game is determined in `W'`, the second player does not win it, and the trees of `W'` on `ω × κ` belong to `W`.

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 11.
-/

@[expose] public section

namespace SetModel

universe u v

section Local

variable {V : Type u} [L.Structure V] [IsZF V]

/-! ### Locally determined values -/

/-- The value `F v` for a sequence `v : ω → Z` depends on finitely many terms of `v`. -/
def Loc (Z : V) {β : Sort*} (F : V → β) : Prop := ∀ v, IsFunc v omega Z → ∃ k, k ∈ (omega : V) ∧ ∀ v', IsFunc v' omega Z → rst v' k = rst v k → F v' = F v

variable {Z v v' : V} {β γ δ : Sort*}

theorem app_congr_rst (hv : IsFunc v omega Z) (hv' : IsFunc v' omega Z) {k j : V} (hk : k ∈ (omega : V)) (h : rst v' k = rst v k) (hj : j ∈ k) : app v' j = app v j := by
  rw [← hv.app_rst (mem_omega_subset hk) hj, ← h, hv'.app_rst (mem_omega_subset hk) hj]

theorem rst_eq_of_rst (hv : IsFunc v omega Z) (hv' : IsFunc v' omega Z) {k j : V} (hk : k ∈ (omega : V)) (h : rst v' k = rst v k) (hj : j ⊆ k) : rst v' j = rst v j := by
  have h1 := mem_omega_subset hk
  have h2 : j ⊆ omega := fun z hz => h1 z (hj z hz)
  exact (hv'.rst h2).ext (hv.rst h2) fun i hi => by rw [hv'.app_rst h2 hi, hv.app_rst h2 hi]; exact app_congr_rst hv hv' hk h (hj i hi)

theorem Loc.const (b : β) : Loc Z fun _ => b := fun _ _ => ⟨∅, empty_mem_omega, fun _ _ _ => rfl⟩

theorem Loc.congr {F G : V → β} (h : Loc Z F) (h1 : ∀ v, IsFunc v omega Z → G v = F v) : Loc Z G := fun v hv => by
  obtain ⟨k, hk, h2⟩ := h v hv
  exact ⟨k, hk, fun v' hv' h3 => by rw [h1 v' hv', h1 v hv, h2 v' hv' h3]⟩

/-- Values that are computed from two locally determined values are locally determined. This includes the logical connectives. -/
theorem Loc.map₂ {F : V → β} {G : V → γ} (hF : Loc Z F) (hG : Loc Z G) (H : β → γ → δ) : Loc Z fun v => H (F v) (G v) := fun v hv => by
  obtain ⟨k, hk, h1⟩ := hF v hv
  obtain ⟨m, hm, h2⟩ := hG v hv
  obtain ⟨N, hN, h3, h4⟩ := exists_omega_max hk hm
  have h5 : m ⊆ N := (isOrd_of_mem_omega hN).1 _ h4
  exact ⟨N, hN, fun v' hv' h => by dsimp only; rw [h1 v' hv' (rst_eq_of_rst hv hv' hN h h3), h2 v' hv' (rst_eq_of_rst hv hv' hN h h5)]⟩

theorem Loc.map {F : V → β} (hF : Loc Z F) (H : β → γ) : Loc Z fun v => H (F v) := hF.map₂ (.const (0 : ℕ)) fun b _ => H b

/-- A digit of a locally determined real at a locally determined place. -/
theorem Loc.app {X N : V → V} (hX : ∀ n, n ∈ (omega : V) → Loc Z fun v => app (X v) n) (hN : Loc Z N) (hNω : ∀ v, IsFunc v omega Z → N v ∈ (omega : V)) :
    Loc Z fun v => SetModel.app (X v) (N v) := fun v hv => by
  obtain ⟨k, hk, h1⟩ := hN v hv
  obtain ⟨m, hm, h2⟩ := hX _ (hNω v hv) v hv
  obtain ⟨M, hM, h3, h4⟩ := exists_omega_max hk hm
  have h5 : m ⊆ M := (isOrd_of_mem_omega hM).1 _ h4
  exact ⟨M, hM, fun v' hv' h => by dsimp only at h2 ⊢; rw [h1 v' hv' (rst_eq_of_rst hv hv' hM h h3), h2 v' hv' (rst_eq_of_rst hv hv' hM h h5)]⟩

/-- A term of the sequence. -/
theorem loc_app {n : V} (hn : n ∈ (omega : V)) : Loc Z fun v => app v n := fun _ hv =>
  ⟨succ n, succ_mem_omega hn, fun _ hv' h => app_congr_rst hv hv' (succ_mem_omega hn) h (mem_succ.2 (.inr rfl))⟩

/-- An initial segment of the sequence. -/
theorem loc_rst {n : V} (hn : n ∈ (omega : V)) : Loc Z fun v => rst v n := fun _ _ => ⟨n, hn, fun _ _ h => h⟩

end Local

/-! ### The runs by a strategy -/

section Runs

variable {V : Type u} [L.Structure V] [IsZF V] {U B σ l t : V}

/-- The truth of an atom at a locally determined real. -/
theorem loc_atm {Z : V} {Y : V → V} (hY : ∀ n, n ∈ (omega : V) → Loc Z fun v => app (Y v) n) (hYR : ∀ v, IsFunc v omega Z → Y v ∈ Rl V) (t : V) : Loc Z fun v => Atm (Y v) t := by
  by_cases h : ∃ n m, n ∈ (omega : V) ∧ m ∈ (omega : V) ∧ t = pr n m
  · obtain ⟨n, m, hn, hm, rfl⟩ := h
    exact ((hY n hn).map fun a => a = m).congr fun v hv => propext (atm_pr (hYR v hv) hn hm)
  · exact (Loc.const False).congr fun v hv => propext (iff_of_false (fun ⟨n, hn, h1⟩ => h ⟨n, _, hn, (mem_Rl.1 (hYR v hv)).app_mem hn, h1⟩) id)

/-- The conditions of `RlC` are locally determined. -/
theorem loc_rwC {Z i : V} {A Y G H H' : V → V} (hi : i ∈ (omega : V)) (hA : ∀ n, n ∈ (omega : V) → Loc Z fun v => app (A v) n) (hY : ∀ n, n ∈ (omega : V) → Loc Z fun v => app (Y v) n)
    (hG : ∀ n, n ∈ (omega : V) → Loc Z fun v => app (G v) n) (hH : ∀ n, n ∈ (omega : V) → Loc Z fun v => app (H v) n) (hH' : ∀ n, n ∈ (omega : V) → Loc Z fun v => app (H' v) n)
    (hYR : ∀ v, IsFunc v omega Z → Y v ∈ Rl V) (hGR : ∀ v, IsFunc v omega Z → G v ∈ Rl V) (hHR : ∀ v, IsFunc v omega Z → H v ∈ Rl V) (hHR' : ∀ v, IsFunc v omega Z → H' v ∈ Rl V)
    (hE : ∀ n, n ∈ (omega : V) → Loc Z fun v => encn (G v) n) (ht : t ∈ (omega : V)) : Loc Z fun v => RwC (A v) i (Y v) (G v) (H v) (H' v) t := by
  have ho := empty_mem_omega (V := V)
  have hn := fun k : ℕ => num_mem_omega (V := V) k
  have hHm : ∀ v, IsFunc v omega Z → app (H v) t ∈ (omega : V) := fun v hv => (mem_Rl.1 (hHR v hv)).app_mem ht
  have hHm' : ∀ v, IsFunc v omega Z → app (H' v) t ∈ (omega : V) := fun v hv => (mem_Rl.1 (hHR' v hv)).app_mem ht
  have d1 : Loc Z fun v => app (A v) (pr (num 5) (pr i (encn (G v) t))) := Loc.app hA ((hE t ht).map fun a => pr (num 5) (pr i a)) fun v hv => pr_mem (hn 5) (pr_mem hi (encn_mem (hGR v hv) ht))
  have d2 := hA _ (pr_mem (hn 0) (pr_mem hi ht))
  have d3 := hA _ (pr_mem (hn 3) (pr_mem ht ho))
  have d4 := hG t ht
  have d5 : Loc Z fun v => app (A v) (pr (num 4) (pr t (app (H v) t))) := Loc.app hA ((hH t ht).map fun a => pr (num 4) (pr t a)) fun v hv => pr_mem (hn 4) (pr_mem ht (hHm v hv))
  have d6 : Loc Z fun v => app (G v) (app (H v) t) := Loc.app hG (hH t ht) hHm
  have d7 : Loc Z fun v => app (A v) (pr (num 0) (pr i (app (H' v) t))) := Loc.app hA ((hH' t ht).map fun a => pr (num 0) (pr i a)) fun v hv => pr_mem (hn 0) (pr_mem hi (hHm' v hv))
  have d8 : Loc Z fun v => app (A v) (pr (num 1) (pr (app (H' v) t) t)) := Loc.app hA ((hH' t ht).map fun a => pr (num 1) (pr a t)) fun v hv => pr_mem (hn 1) (pr_mem (hHm' v hv) ht)
  have d9 : Loc Z fun v => app (G v) (app (H' v) t) := Loc.app hG (hH' t ht) hHm'
  have d10 := loc_atm hY hYR t
  have d11 := hA _ (pr_mem (hn 2) (pr_mem hi ho))
  have d12 := hG i hi
  have o := fun {F : V → V} (h : Loc Z F) => h.map fun a => a = succ ∅
  have c2 := (((o d2).map₂ (o d3) fun p q => (p, q)).map₂ ((o d4).map₂ ((o d5).map₂ (o d6) And) fun p q => ¬p → q) fun p q => p.1 → p.2 → q)
  have c3 := (o d7).map₂ ((o d8).map₂ ((o d9).map₂ d10 Iff) And) And
  exact (o d1).map₂ (c2.map₂ (c3.map₂ ((o d11).map₂ (o d12) And) And) And) And

/-- **The reals that are described in the runs by a strategy form a Suslin set.** -/
theorem isSus_runs (hl : IsOrd l) (hω : omega ⊆ l) (hU : U ≼ᶜ l) :
    IsSus l (sep (Rl V) fun y => ∃ p, IsFunc p omega U ∧ Follows σ evs p ∧ RlC (asR B p) (succ ∅) y) := by
  let Q : V → V → Prop := fun t v => (t ∈ (evs : V) → app (fsq (snq v)) t = app σ (rst (fsq (snq v)) t)) ∧
    RwC (asR B (fsq (snq v))) (succ ∅) (fsq v) (evn (snq (snq v))) (evn (odd (snq (snq v)))) (odd (odd (snq (snq v)))) t
  have hY : prod U omega ≼ᶜ l := (prod_leC hU (leC_of_subset hω)).trans (square_leC_ord hl hω)
  have h1 : (succ ∅ : V) ∈ omega := succ_mem_omega empty_mem_omega
  have p1 : ∀ {v}, IsFunc v omega (prod omega (prod U omega)) → IsFunc (snq v) omega (prod U omega) := fun hv => isFunc_snq hv
  have p2 : ∀ {v}, IsFunc v omega (prod omega (prod U omega)) → snq (snq v) ∈ Rl V := fun hv => mem_Rl.2 (isFunc_snq (p1 hv))
  have p3 : ∀ {v n}, IsFunc v omega (prod omega (prod U omega)) → n ∈ (omega : V) → rst (fsq (snq v)) n = fsq (snq (rst v n)) := fun hv hn => by
    rw [rst_fsq (p1 hv) (mem_omega_subset hn), rst_snq hv (mem_omega_subset hn)]
  have l1 : ∀ n, n ∈ (omega : V) → Loc (prod omega (prod U omega)) fun v => app (fsq v) n := fun n hn => ((loc_app hn).map pfst).congr fun v hv => app_fsq hv hn
  have l2 : ∀ n, n ∈ (omega : V) → Loc (prod omega (prod U omega)) fun v => app (snq (snq v)) n := fun n hn => ((loc_app hn).map fun a => psnd (psnd a)).congr fun v hv => by
    rw [app_snq (p1 hv) hn, app_snq hv hn]
  have l3 : ∀ n, n ∈ (omega : V) → Loc (prod omega (prod U omega)) fun v => app (asR B (fsq (snq v))) n := fun n hn => ((loc_rst hn).map fun a => bit (fsq (snq a) ∈ B)).congr fun v hv => by
    rw [app_asR hn, p3 hv hn]
  have l4 : ∀ n, n ∈ (omega : V) → Loc (prod omega (prod U omega)) fun v => app (evn (snq (snq v))) n := fun n hn => (l2 _ (dbl_mem hn)).congr fun v hv => app_evn hn
  have l5 : ∀ n, n ∈ (omega : V) → Loc (prod omega (prod U omega)) fun v => app (odd (snq (snq v))) n := fun n hn => (l2 _ (succ_mem_omega (dbl_mem hn))).congr fun v hv => app_odd hn
  have l6 : ∀ n, n ∈ (omega : V) → Loc (prod omega (prod U omega)) fun v => app (evn (odd (snq (snq v)))) n := fun n hn => (l5 _ (dbl_mem hn)).congr fun v hv => app_evn hn
  have l7 : ∀ n, n ∈ (omega : V) → Loc (prod omega (prod U omega)) fun v => app (odd (odd (snq (snq v)))) n := fun n hn => (l5 _ (succ_mem_omega (dbl_mem hn))).congr fun v hv => app_odd hn
  have l8 : ∀ n, n ∈ (omega : V) → Loc (prod omega (prod U omega)) fun v => encn (evn (snq (snq v))) n := fun n hn v hv => by
    have hs := mem_omega_subset hn
    refine ⟨dbl n, dbl_mem hn, fun v' hv' h => encn_congr (evn_mem (p2 hv')) (evn_mem (p2 hv)) hn
      (((mem_Rl.1 (evn_mem (p2 hv'))).rst hs).ext ((mem_Rl.1 (evn_mem (p2 hv))).rst hs) fun j hj => ?_)⟩
    have hjω := hs j hj
    have hd := dbl_mem hjω
    rw [(mem_Rl.1 (evn_mem (p2 hv'))).app_rst hs hj, (mem_Rl.1 (evn_mem (p2 hv))).app_rst hs hj, app_evn hjω, app_evn hjω, app_snq (p1 hv) hd, app_snq hv hd, app_snq (p1 hv') hd, app_snq hv' hd, app_congr_rst hv hv' (dbl_mem hn) h (dbl_lt' hn hj)]
  have key := isSus_of_locAt (Q := Q) hl hω hY (by prove_def) fun t ht => by
    have h2 : Loc (prod omega (prod U omega)) fun v => (t ∈ (evs : V) → app (fsq (snq v)) t = app σ (rst (fsq (snq v)) t)) :=
      (((loc_app ht).map₂ (loc_rst ht) fun a b => (t ∈ (evs : V) → pfst (psnd a) = app σ (fsq (snq b))))).congr fun v hv => by rw [app_fsq (p1 hv) ht, app_snq hv ht, p3 hv ht]
    have h3 := loc_rwC h1 l3 l1 l4 l6 l7 (fun v hv => mem_Rl.2 (isFunc_fsq hv)) (fun v hv => evn_mem (p2 hv)) (fun v hv => evn_mem (odd_mem (p2 hv))) (fun v hv => odd_mem (odd_mem (p2 hv))) l8 ht
    intro v hv
    obtain ⟨k, hk, h4⟩ := h2.map₂ h3 And v hv
    exact ⟨k, hk, fun v' hv' h => iff_of_eq (h4 v' hv' h)⟩
  rwa [show (sep (Rl V) fun y => ∃ v, IsFunc v omega (prod omega (prod U omega)) ∧ fsq v = y ∧ ∀ t, t ∈ (omega : V) → Q t v) = _ from SetModel.ext fun y => ?_] at key
  rw [mem_sep, mem_sep]
  refine and_congr_right fun hy => ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl, h2⟩
    exact ⟨_, isFunc_fsq (p1 hv), fun t ht he => (h2 t ht).1 he, _, _, _, evn_mem (p2 hv), evn_mem (odd_mem (p2 hv)), odd_mem (odd_mem (p2 hv)), fun t ht => (h2 t ht).2⟩
  · rintro ⟨p, hp, h2, G, h, h', hG, hh, hh', h3⟩
    obtain ⟨q, hq, rfl, h4⟩ := exists_zip hp (mem_Rl.1 (jn_mem hG (jn_mem hh hh')))
    obtain ⟨v, hv, rfl, rfl⟩ := exists_zip (mem_Rl.1 hy) hq
    refine ⟨v, hv, rfl, fun t ht => ⟨h2 t ht, ?_⟩⟩
    rw [h4, evn_jn hG (jn_mem hh hh'), odd_jn hG (jn_mem hh hh'), evn_jn hh hh', odd_jn hh hh']
    exact h3 t ht

end Runs

/-! ### The moves and the payoff -/

section Moves

variable {V : Type u} [L.Structure V] [IsZF V] {κ c ρ S L R g I l σ : V}

/-- **The set of the moves is small**, if the set of the tags is and the ordinals of the indexings are bounded. -/
theorem IsCodeSys.uuC_leC (hS : IsCodeSys κ ρ S L R g I) (hc : IsUltRk κ c) (hl : IsOrd l) (hω : omega ⊆ l) (hρ : ρ ≼ᶜ l) (hg : ∀ α, α ∈ ρ → app c (app g α) ⊆ l) : uuC κ c ρ L I ≼ᶜ l := by
  refine (leC_of_subset (y := prod ρ l) fun p hp => ?_).trans ((prod_leC hρ (.refl _)).trans (square_leC_ord hl hω))
  obtain ⟨α, f, ⟨hα, hf, h1⟩, rfl⟩ := (mem_mvU hc).1 hp
  have hI := (hS α hα).2.2
  refine opair_mem_prod.2 ⟨hα, hg α hα _ ((hc.mem_iff hI.bd).2 ⟨f, hf, h1.mono fun x hx h2 => ?_, rfl⟩)⟩
  obtain ⟨j, hj, h3⟩ := (mem_dmC hx hα).1 h2
  rw [h3]; exact hI.val x j hx hj

/-- There is a move if there is a tag. -/
theorem IsCodeSys.exists_mem_uuC (hS : IsCodeSys κ ρ S L R g I) (hκ : IsOrd κ) (hc : IsUltRk κ c) (h0 : ∃ α, α ∈ ρ) : ∃ p, p ∈ uuC κ c ρ L I := by
  obtain ⟨α, hα⟩ := h0
  obtain ⟨hC, hR, hI⟩ := hS α hα
  have h1 : ∀ x, x ∈ Rl V → app (lam (Rl V) fun x => ixC I α x (app R α)) x = ixC I α x (app R α) := fun x hx => app_lam hx
  have h2 : lam (Rl V) (fun x => ixC I α x (app R α)) ∈ Fnd κ := mem_Fnd.2 ⟨(isFn_lam _).isFunc fun x hx => by
    rw [h1 x hx]; exact hκ.trans (hI.val x _ hx hR) ((mem_Fnd.1 hI.bd).1.app_mem hx), fun x hx y hy h3 h4 => by rw [h1 x hx, h1 y hy]; exact hI.inv x y _ hx hy h3 h4 hR⟩
  exact ⟨_, (mem_mvU hc).2 ⟨α, _, ⟨hα, h2, .of_forall fun x hx => by rw [h1 x hx]; exact (mem_dmC hx hα).2 ⟨_, hR, rfl⟩⟩, rfl⟩⟩

end Moves

section Sub

variable {W : Type u} [L.Structure W] [IsZF W] {W' : Type v} [L.Structure W'] [IsZF W'] (e : EndEmb W W')

namespace EndEmb

theorem rwC_iff {a i y G h h' t : W} : RwC (e a) (e i) (e y) (e G) (e h) (e h') (e t) ↔ RwC a i y G h h' t := by
  unfold RwC
  simp only [← e.map_num, ← e.map_empty, ← e.map_succ, ← e.map_encn, ← e.map_app, ← e.map_pr, e.eq_iff, ne_eq, e.atm_iff]

/-- The image of an image of the reals is an image of the reals. -/
theorem isImR (hR : e (Rl W) = Rl W') {κ : W} (h : IsImR κ) : IsImR (e κ) := by
  obtain ⟨g, hg, h1⟩ := h
  refine ⟨e g, by rw [← hR, e.isFunc_iff]; exact hg, e.forall_mem.2 fun s hs => ?_⟩
  obtain ⟨x, hx, rfl⟩ := h1 s hs
  exact ⟨e x, hR ▸ e.mem_iff.2 hx, (e.map_app _ _).symm⟩

variable (hR : e (Rl W) = Rl W')

include hR

theorem rlC_iff {a i y : W} : RlC (e a) (e i) (e y) ↔ RlC a i y := by
  unfold RlC
  constructor
  · rintro ⟨G, h, h', hG, hh, hh', h1⟩
    rw [← hR] at hG hh hh'
    obtain ⟨G, h2, rfl⟩ := e.mem_map.1 hG
    obtain ⟨h, h3, rfl⟩ := e.mem_map.1 hh
    obtain ⟨h', h4, rfl⟩ := e.mem_map.1 hh'
    exact ⟨G, h, h', h2, h3, h4, fun t ht => e.rwC_iff.1 (h1 _ (e.mem_omega_iff.2 ht))⟩
  · rintro ⟨G, h, h', hG, hh, hh', h1⟩
    refine ⟨e G, e h, e h', hR ▸ e.mem_iff.2 hG, hR ▸ e.mem_iff.2 hh, hR ▸ e.mem_iff.2 hh', ?_⟩
    rw [← e.map_omega, e.forall_mem]
    exact fun t ht => e.rwC_iff.2 (h1 t ht)

/-- **The payoff set** is the same in models with the same reals. -/
theorem map_wwC (E : W) : e (wwC E) = wwC (e E) := by
  rw [wwC, wwC, ← hR]
  refine e.map_sep fun a ha => ?_
  rw [← e.map_omega, e.forall_mem]
  refine forall₂_congr fun i _ => ?_
  rw [e.forall_mem]
  exact forall₂_congr fun y _ => by rw [e.rlC_iff hR, e.mem_iff]

end EndEmb

end Sub

/-! ### The representation -/

section Main

variable {W : Type u} [L.Structure W] [IsZF W] {W' : Type v} [L.Structure W'] [IsZF W'] {e : EndEmb W W'}

/-- **Suslin representations from infinitary codes.** Let `κ` be an infinite ordinal below the `Θ` of `W`. A set of reals of `W` that is, in the larger model `W'`, a union of at most `κ` sets with
infinitary codes, whose indexings have ordinals at most `κ`, is the projection of a tree on `ω × κ` in `W`. -/
theorem EndEmb.IsLarger.susOfCodes (hL : e.IsLarger) : e.SusOfCodes := by
  intro θ κ D κ₁ c ρ S l R G I hθ hκ hω hD hκ₁ hc hρ hS hDD
  have hκO : IsOrd κ := hθ.1.mem hκ
  have hl : IsOrd (e κ) := e.isOrd_iff.2 hκO
  have hωl : omega ⊆ e κ := by rw [← e.map_omega, e.subset_iff]; exact hω
  have hκ0 : κ ≠ ∅ := fun h0 => notMem_empty ∅ (h0 ▸ hω _ empty_mem_omega)
  refine hL.isSus hθ hκ hω ?_
  have hSys : IsCodeSys κ₁ ρ S l R G I := fun α hα => ⟨(hS α hα).1, (hS α hα).2.1, (hS α hα).2.2.1⟩
  have hDD' : e D = ddC ρ S R := hDD
  have hUl : uuC κ₁ c ρ l I ≼ᶜ e κ := hSys.uuC_leC hc hl hωl hρ fun α hα => (hS α hα).2.2.2
  by_cases h0 : ∃ α, α ∈ ρ
  · obtain ⟨θ', hθ'⟩ := exists_isTheta (V := W')
    have hdet := hL.ad.isDet_of_scs (hL.dc _) hθ' (hθ'.mem_of_isImR hl (e.isImR hL.rl (hθ.isImR hκ hκ0))) hUl (hSys.exists_mem_uuC hκ₁.1 hc h0)
      (isCtsM_asR (uuC κ₁ c ρ l I) (bbC κ₁ c ρ S l R I)) (hL.scs (wwC D) fun a ha => ((mem_sep).1 ha).1) evs
    rw [e.map_wwC hL.rl, hDD'] at hdet
    obtain ⟨σ, hσ, h1⟩ := hdet.resolve_right (hSys.not_wins_second hL.ad hL.dc hκ₁ hc h0)
    have h2 : e D = sep (Rl W') fun y => ∃ p, IsFunc p omega (uuC κ₁ c ρ l I) ∧ Follows σ evs p ∧ RlC (asR (bbC κ₁ c ρ S l R I) p) (succ ∅) y := SetModel.ext fun y => by
      rw [mem_sep, hDD']
      constructor
      · exact fun hy => ⟨by obtain ⟨α, -, h3, -⟩ := mem_ddC.1 hy; exact h3, hSys.exists_run_of_tru hL.ad hL.dc hκ₁ hc hσ hy⟩
      · rintro ⟨hy, p, hp, h3, h4⟩
        have h5 := h1 p hp h3
        rw [mem_sep, app_lam (mem_funcs.2 hp)] at h5
        exact ((mem_sep).1 h5.2).2 _ (succ_mem_omega empty_mem_omega) y hy h4
    rw [h2]
    exact isSus_runs hl hωl hUl
  · have h1 : e D = proj ∅ (e κ) := SetModel.ext fun y => by
      rw [hDD', mem_ddC]
      refine iff_of_false (fun ⟨α, hα, _⟩ => h0 ⟨α, hα⟩) fun h2 => ?_
      obtain ⟨-, b, -, h3⟩ := mem_proj.1 h2
      exact notMem_empty _ (h3 ∅ empty_mem_omega)
    exact ⟨∅, ⟨fun z hz => (notMem_empty _ hz).elim, fun s t n h2 => (notMem_empty _ h2).elim⟩, h1⟩

end Main

end SetModel
