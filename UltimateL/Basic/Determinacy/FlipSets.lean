module

public import UltimateL.Basic.Determinacy.AxiomOfDeterminacy

/-!
# Ultrafilters under the axiom of determinacy

* `IsUltOn X U`: `U` is an ultrafilter on the set `X`.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Theorem 2.8.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Ultrafilters -/

/-- `U` is an ultrafilter on the set `X`. -/
structure IsUltOn (X U : V) : Prop where
  sub : ∀ Z, Z ∈ U → Z ⊆ X
  up : ∀ Z Z', Z ∈ U → Z ⊆ Z' → Z' ⊆ X → Z' ∈ U
  inter : ∀ Z Z', Z ∈ U → Z' ∈ U → Z ∩ Z' ∈ U
  dich : ∀ Z, Z ⊆ X → Z ∈ U ∨ X \ Z ∈ U
  ne : ∅ ∉ U

theorem isUltOn_iff {X U : V} : IsUltOn X U ↔ (∀ Z, Z ∈ U → Z ⊆ X) ∧ (∀ Z Z', Z ∈ U → Z ⊆ Z' → Z' ⊆ X → Z' ∈ U) ∧ (∀ Z Z', Z ∈ U → Z' ∈ U → Z ∩ Z' ∈ U) ∧
    (∀ Z, Z ⊆ X → Z ∈ U ∨ X \ Z ∈ U) ∧ ∅ ∉ U :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

@[defn] protected theorem DP.isUltOn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsUltOn (f c) (g c) := by
  simp only [isUltOn_iff]; prove_def

@[defnu] protected theorem UP.isUltOn {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UP fun A c => IsUltOn (f A c) (g A c) := by
  simp only [isUltOn_iff]; prove_up

namespace IsUltOn

variable {X U Z Z' : V} (h : IsUltOn X U)

include h

theorem top_mem : X ∈ U := (h.dich X (Subset.refl X)).elim id fun h1 => (h.ne (by
  rwa [show X \ X = (∅ : V) from eq_empty_iff.2 fun z hz => (mem_sdiff.1 hz).2 (mem_sdiff.1 hz).1] at h1)).elim

theorem disjoint (hZ : Z ∈ U) (hZ' : Z' ∈ U) (hd : ∀ z, z ∈ Z → z ∉ Z') : False :=
  h.ne (by have h1 := h.inter _ _ hZ hZ'; rwa [show Z ∩ Z' = ∅ from eq_empty_iff.2 fun z hz => hd z (mem_inter.1 hz).1 (mem_inter.1 hz).2] at h1)

theorem sdiff_mem_iff (hZ : Z ⊆ X) : X \ Z ∈ U ↔ Z ∉ U :=
  ⟨fun h1 h2 => h.disjoint h2 h1 fun _ hz hz' => (mem_sdiff.1 hz').2 hz, fun h1 => (h.dich Z hZ).resolve_left h1⟩

theorem nonempty (hZ : Z ∈ U) : ∃ z, z ∈ Z := nonempty_iff.1 fun h1 => h.ne (h1 ▸ hZ)

/-- If a set of the ultrafilter is covered by two sets, one of them is in the ultrafilter. -/
theorem of_cover {Y : V} (hY : Y ∈ U) (hZ : Z ⊆ X) (hZ' : Z' ⊆ X) (hc : ∀ y, y ∈ Y → y ∈ Z ∨ y ∈ Z') : Z ∈ U ∨ Z' ∈ U := by
  refine (h.dich Z hZ).imp_right fun h1 => h.up _ _ (h.inter _ _ hY h1) (fun z hz => ?_) hZ'
  obtain ⟨h2, h3⟩ := mem_inter.1 hz
  exact (hc z h2).resolve_left (mem_sdiff.1 h3).2

end IsUltOn

/-! ### Breakpoints -/

/-- The breakpoint `n` of the real `x`: `x(0) + (x(1) + 1) + … + (x(n) + 1)`. -/
noncomputable def bp (x n : V) : V := natRec (app x ∅) (fun k r => adn r (succ (app x (succ k)))) n

@[defn] protected theorem DT.bp {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => bp (f c) (g c) := by unfold SetModel.bp; prove_def

theorem bp_empty (x : V) : bp x ∅ = app x ∅ := natRec_empty (by prove_def)

theorem bp_succ (x : V) {k : V} (hk : k ∈ (omega : V)) : bp x (succ k) = adn (bp x k) (succ (app x (succ k))) :=
  natRec_succ (H := fun k r => adn r (succ (app x (succ k)))) (by prove_def) hk

theorem bp_mem {x k : V} (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) : bp x k ∈ (omega : V) :=
  omega_induction (P := fun k => bp x k ∈ (omega : V)) (by prove_def) (by rw [bp_empty]; exact (mem_Rl.1 hx).app_mem empty_mem_omega)
    (fun k hk ih => by rw [bp_succ x hk]; exact adn_mem ih (succ_mem_omega ((mem_Rl.1 hx).app_mem (succ_mem_omega hk)))) hk

/-- The breakpoints increase. -/
theorem bp_lt {x k m : V} (hx : x ∈ Rl V) (hm : m ∈ (omega : V)) (hk : k ∈ m) : bp x k ∈ bp x m := by
  refine omega_induction (P := fun m => ∀ k, k ∈ m → bp x k ∈ bp x m) (by prove_def) (fun k hk => (notMem_empty k hk).elim) (fun m hm ih k hk => ?_) hm k hk
  have h1 := (mem_Rl.1 hx).app_mem (succ_mem_omega hm)
  have h2 : bp x m ∈ bp x (succ m) := by rw [bp_succ x hm]; exact mem_adn_succ (bp_mem hx hm) h1
  rcases mem_succ.1 hk with h | rfl
  · exact (isOrd_of_mem_omega (bp_mem hx (succ_mem_omega hm))).1 _ h2 _ (ih k h)
  · exact h2

open Classical in
/-- The characteristic function of the set of the breakpoints of `x`. -/
noncomputable def Zb (x : V) : V := lam omega fun k => if ∃ m, m ∈ (omega : V) ∧ k = bp x m then succ ∅ else ∅

open Classical in
@[defn] protected theorem DT.Zb {f : (Fin n → V) → V} (hf : DT f) : DT fun c => Zb (f c) := by unfold SetModel.Zb; prove_def

open Classical in
theorem app_Zb {x k : V} (hk : k ∈ (omega : V)) : app (Zb x) k = if ∃ m, m ∈ (omega : V) ∧ k = bp x m then succ ∅ else ∅ := app_lam hk

theorem isFunc_Zb (x : V) : IsFunc (Zb x) omega omega := by
  classical
  have h : IsFn (Zb x) omega := isFn_lam _
  refine h.isFunc fun k hk => ?_
  rw [app_Zb hk]
  split
  · exact succ_mem_omega empty_mem_omega
  · exact empty_mem_omega

/-- If the breakpoints of `c` are those of `x` and one more number `k`, the characteristic functions differ at the digit `k` only. -/
theorem Zb_eq_flp {c x k : V} (hk : k ∈ (omega : V)) (h0 : ∀ m, m ∈ (omega : V) → k ≠ bp x m)
    (h : ∀ i, i ∈ (omega : V) → ((∃ m, m ∈ (omega : V) ∧ i = bp c m) ↔ i = k ∨ ∃ m, m ∈ (omega : V) ∧ i = bp x m)) : app (Zb x) k = ∅ ∧ Zb c = flp k (Zb x) := by
  classical
  have h1 : app (Zb x) k = ∅ := by rw [app_Zb hk, ite_eq_right fun ⟨m, hm, h2⟩ => h0 m hm h2]
  refine ⟨h1, (isFunc_Zb c).ext (isFunc_flp (isFunc_Zb x)) fun i hi => ?_⟩
  have hd : i ∈ dom (Zb x) := by rwa [(isFunc_Zb x).dom_eq]
  by_cases hik : i = k
  · subst hik
    rw [app_flp_self hd, h1, swp_empty, app_Zb hi, ite_eq_left ((h i hi).2 (.inl rfl))]
  · rw [app_flp_ne hd hik, app_Zb hi, app_Zb hi]
    exact if_congr ((h i hi).trans (or_iff_right hik)) rfl rfl

/-! ### Two plays against one strategy -/

open Classical in
/-- The digit `m` of the second play: the digits of `s` with the digit `i` left out, and the next digit increased by one. -/
noncomputable def shv (i s m : V) : V := if m ∈ i then app s m else if m = i then succ (app s (succ m)) else app s (succ m)

open Classical in
@[defn] protected theorem DT.shv {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => shv (f c) (g c) (h c) := by unfold SetModel.shv; prove_def

theorem shv_mem {i s m : V} (h : app s m ∈ (omega : V)) (h' : app s (succ m) ∈ (omega : V)) : shv i s m ∈ (omega : V) := by
  unfold shv
  split
  · exact h
  split
  · exact succ_mem_omega h'
  · exact h'

/-- **Two plays against one strategy.** Let `σ` be a strategy for the player who moves at the elements of `E`, where no two successive numbers are in `E`, and `i ∉ E`. There are plays `c` and
`x` that follow `σ`, such that the breakpoints of `c` are those of `x` and one more. The play `x` is `c` with the digit `i`, which is `0`, left out and the next digit increased by one. The other
player copies the answers of `σ` from each of the two plays to the other one. -/
theorem exists_flip_plays {σ E i : V} (hσ : IsFunc σ (FinSeq omega) omega) (hi : i ∈ (omega : V)) (hiE : i ∉ E) (hE : ∀ m, m ∈ E → succ m ∉ E) :
    ∃ c x k, c ∈ Rl V ∧ x ∈ Rl V ∧ k ∈ (omega : V) ∧ Follows σ E c ∧ Follows σ E x ∧ app (Zb x) k = ∅ ∧ Zb c = flp k (Zb x) := by
  classical
  have hsm : ∀ {m k : V}, k ∈ (omega : V) → m ∈ k → succ m ∈ succ k := fun hk hm => succ_mem_succ_of_mem (isOrd_of_mem_omega hk) hm
  -- the play `c`
  obtain ⟨c, hc, h1⟩ := exists_play (M := (omega : V))
    (fun s => if dom s ∈ E then app σ s else if i ∈ dom s then app σ (lam (sUnion (dom s)) fun m => shv i s m) else ∅) (by prove_def) fun s hs => by
      obtain ⟨hd, hsf⟩ := mem_FinSeq_dom hs
      split
      · exact hσ.app_mem hs
      split
      · rcases omega_cases hd with h2 | ⟨k, hk, h2⟩
        · rename_i h3; rw [h2] at h3; exact (notMem_empty _ h3).elim
        · rw [h2] at hsf ⊢
          rw [sUnion_succ (isOrd_of_mem_omega hk).1]
          exact hσ.app_mem (mem_FinSeq.2 ⟨k, hk, (isFn_lam _).isFunc fun m hm => by
            rw [app_lam hm]; exact shv_mem (hsf.app_mem (mem_succ.2 (.inl hm))) (hsf.app_mem (hsm hk hm))⟩)
      · exact empty_mem_omega
  have hcd : ∀ {k}, k ∈ (omega : V) → dom (rst c k) = k := fun hk => (hc.rst (mem_omega_subset hk)).dom_eq
  have hcE : Follows σ E c := fun k hk hkE => by rw [h1 k hk, hcd hk, ite_eq_left hkE]
  have hci : app c i = ∅ := by rw [h1 i hi, hcd hi, ite_eq_right hiE, ite_eq_right (mem_irrefl i)]
  -- the play `x`
  have hxa : ∀ {m}, m ∈ (omega : V) → app (lam omega fun m => shv i c m) m = shv i c m := fun hm => app_lam hm
  have hx : IsFunc (lam omega fun m => shv i c m) omega (omega : V) := (isFn_lam _).isFunc fun m hm => by
    rw [hxa hm]; exact shv_mem (hc.app_mem hm) (hc.app_mem (succ_mem_omega hm))
  have hxr : ∀ k, k ∈ (omega : V) → (lam k fun m => shv i (rst c (succ k)) m) = rst (lam omega fun m => shv i c m) k := fun k hk => by
    have hks := mem_omega_subset (succ_mem_omega hk)
    rw [rst_lam (by prove_def) (mem_omega_subset hk)]
    refine lam_congr fun m hm => ?_
    rw [shv, shv, hc.app_rst hks (mem_succ.2 (.inl hm)), hc.app_rst hks (hsm hk hm)]
  generalize (lam omega fun m => shv i c m) = x at hxa hx hxr
  have hx1 : ∀ m, m ∈ (omega : V) → m ∈ i → app x m = app c m := fun m hm h => by rw [hxa hm, shv, ite_eq_left h]
  have hx2 : app x i = succ (app c (succ i)) := by rw [hxa hi, shv, ite_eq_right (mem_irrefl i), ite_eq_left rfl]
  have hx3 : ∀ m, m ∈ (omega : V) → i ∈ m → app x m = app c (succ m) := fun m hm h => by
    rw [hxa hm, shv, ite_eq_right (mem_asymm h), ite_eq_right fun h2 : m = i => mem_irrefl i (h2 ▸ h)]
  have hxE : Follows σ E x := fun m hm hmE => by
    rcases (isOrd_of_mem_omega hm).trichotomy (isOrd_of_mem_omega hi) with h | rfl | h
    · rw [hx1 m hm h, hcE m hm hmE]
      congr 1
      refine (hc.rst (mem_omega_subset hm)).ext (hx.rst (mem_omega_subset hm)) fun j hj => ?_
      rw [hc.app_rst (mem_omega_subset hm) hj, hx.app_rst (mem_omega_subset hm) hj, hx1 j (mem_omega_subset hm j hj) ((isOrd_of_mem_omega hi).1 _ h _ hj)]
    · exact (hiE hmE).elim
    · rw [hx3 m hm h, h1 _ (succ_mem_omega hm), hcd (succ_mem_omega hm), ite_eq_right (hE m hmE), ite_eq_left (mem_succ.2 (.inl h)), sUnion_succ (isOrd_of_mem_omega hm).1, hxr m hm]
  have hcR := mem_Rl.2 hc
  have hxR := mem_Rl.2 hx
  -- the breakpoints
  have ha : ∀ m, m ∈ (omega : V) → m ∈ i → bp x m = bp c m := fun m hm => by
    refine omega_induction (P := fun m => m ∈ i → bp x m = bp c m) (by prove_def) (fun h => ?_) (fun m hm ih h => ?_) hm
    · rw [bp_empty, bp_empty, hx1 _ empty_mem_omega h]
    · rw [bp_succ x hm, bp_succ c hm, ih ((isOrd_of_mem_omega hi).1 _ h _ (mem_succ.2 (.inr rfl))), hx1 _ (succ_mem_omega hm) h]
  have hb : ∀ m, m ∈ (omega : V) → i ⊆ m → bp c (succ m) = bp x m := fun m hm => by
    refine omega_induction (P := fun m => i ⊆ m → bp c (succ m) = bp x m) (by prove_def) (fun h => ?_) (fun m hm ih h => ?_) hm
    · obtain rfl : i = ∅ := eq_empty_iff.2 fun z hz => notMem_empty z (h z hz)
      rw [bp_succ c empty_mem_omega, bp_empty, bp_empty, hci, hx2, empty_adn (succ_mem_omega (hc.app_mem (succ_mem_omega empty_mem_omega)))]
    · have hm' := succ_mem_omega hm
      rw [bp_succ c hm']
      rcases ((isOrd_of_mem_omega hi).subset_iff (isOrd_of_mem_omega hm')).1 h with h2 | rfl
      · rw [ih (((isOrd_of_mem_omega hi).mem_succ_iff (isOrd_of_mem_omega hm)).1 h2), bp_succ x hm, hx3 _ hm' h2]
      · have h3 := succ_mem_omega (hc.app_mem (succ_mem_omega hm'))
        rw [bp_succ c hm, hci, adn_succ _ empty_mem_omega, adn_empty, succ_adn _ h3, ← adn_succ _ h3, bp_succ x hm, hx2, ha m hm (mem_succ.2 (.inr rfl))]
  have hk := bp_mem hcR hi
  obtain ⟨h2, h3⟩ := Zb_eq_flp (c := c) (x := x) hk (fun m hm h2 => by
      rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hi) with h3 | h3
      · have h4 := bp_lt hcR hi h3
        rw [h2, ha m hm h3] at h4
        exact mem_irrefl _ h4
      · have h4 := bp_lt hcR (succ_mem_omega hm) (((isOrd_of_mem_omega hi).mem_succ_iff (isOrd_of_mem_omega hm)).2 h3)
        rw [h2, hb m hm h3] at h4
        exact mem_irrefl _ h4) fun j _ => by
    constructor
    · rintro ⟨m, hm, rfl⟩
      rcases (isOrd_of_mem_omega hm).trichotomy (isOrd_of_mem_omega hi) with h | rfl | h
      · exact .inr ⟨m, hm, (ha m hm h).symm⟩
      · exact .inl rfl
      · rcases omega_cases hm with rfl | ⟨m', hm', rfl⟩
        · exact (notMem_empty _ h).elim
        · exact .inr ⟨m', hm', hb m' hm' (((isOrd_of_mem_omega hi).mem_succ_iff (isOrd_of_mem_omega hm')).1 h)⟩
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨i, hi, rfl⟩
      · rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hi) with h | h
        · exact ⟨m, hm, ha m hm h⟩
        · exact ⟨succ m, succ_mem_omega hm, (hb m hm h).symm⟩
  exact ⟨c, x, _, hcR, hxR, hk, hcE, hxE, h2, h3⟩

/-! ### Flip sets -/

/-- **There is no flip set** under AD: no set `S` such that the change of a digit of a real from `0` to `1` always changes the membership in `S`. -/
theorem AD.false_of_flip (h : AD V) {S : V}
    (hS : ∀ n, n ∈ (omega : V) → ∀ z, IsFunc z omega omega → app z n = ∅ → (z ∈ S ↔ flp n z ∉ S)) : False := by
  have hm : ∀ w, w ∈ sep (Rl V) (fun w => Zb w ∈ S) ↔ w ∈ Rl V ∧ Zb w ∈ S := fun w => mem_sep
  rcases h (sep (Rl V) fun w => Zb w ∈ S) fun w hw => ((hm w).1 hw).1 with ⟨σ, hσ, h1⟩ | ⟨σ, hσ, h1⟩
  · obtain ⟨c, x, k, hc, hx, hk, h2, h3, h4, h5⟩ := exists_flip_plays (E := evs) hσ (i := succ ∅) (succ_mem_omega empty_mem_omega)
      (by have h2 := succ_dbl_notMem_evs (V := V) empty_mem_omega; rwa [dbl_empty] at h2) fun m hm => by
        obtain ⟨-, j, hj, rfl⟩ := mem_evs.1 hm
        exact succ_dbl_notMem_evs hj
    refine (hS k hk _ (isFunc_Zb x) h4).1 ((hm x).1 (h1 x (mem_Rl.1 hx) h3)).2 ?_
    rw [← h5]; exact ((hm c).1 (h1 c (mem_Rl.1 hc) h2)).2
  · obtain ⟨c, x, k, hc, hx, hk, h2, h3, h4, h5⟩ := exists_flip_plays (E := omega \ evs) hσ (i := ∅) empty_mem_omega
      (fun h2 => (mem_sdiff.1 h2).2 (by have h3 := dbl_mem_evs (V := V) empty_mem_omega; rwa [dbl_empty] at h3)) fun m hm hm' => by
        obtain ⟨hm, h2⟩ := mem_sdiff.1 hm
        obtain ⟨j, hj, rfl | rfl⟩ := dbl_cases hm
        · exact h2 (dbl_mem_evs hj)
        · rw [← dbl_succ hj] at hm'
          exact (mem_sdiff.1 hm').2 (dbl_mem_evs (succ_mem_omega hj))
    have h6 : ∀ w, w ∈ Rl V → Follows σ (omega \ evs) w → Zb w ∉ S := fun w hw h6 h7 => (mem_sdiff.1 (h1 w (mem_Rl.1 hw) h6)).2 ((hm w).2 ⟨hw, h7⟩)
    exact h6 x hx h3 ((hS k hk _ (isFunc_Zb x) h4).2 (by rw [← h5]; exact h6 c hc h2))

end SetModel
