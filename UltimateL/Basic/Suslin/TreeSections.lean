module

public import UltimateL.Basic.Reflection.CompareTrees
public import UltimateL.Basic.Suslin.PointedFunctions
public import UltimateL.Basic.Suslin.TraceList

/-!
# Sections of a tree, and codes for the members of a list of values

* `seT R δ e`: the tree of the pairs `(x ↾ k, t)` with `(⟨e, x⟩ ↾ k, t) ∈ R`, for a tree `R` on `ω × δ`. Its projection is the section `{x : ⟨e, x⟩ ∈ proj R δ}` (`mem_proj_seT`), and the ranks
  in its parts below an ordinal are those of `R` at the pair `⟨e, x⟩` (`trk_trT_seT`).
* `faL_iff`: the member of rank `β` of the list of the values of a function in the order of their first appearance, for a code `u` of `β`, described by a sequence of indices and a sequence of
  values. The description is positive in the relation "the value at `i` is `z`" and in the order of the indices.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*.
* Y. N. Moschovakis, *Descriptive set theory*, Section 4C.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The members of a list of values -/

section FirstAppearance

variable {R I v u z : V}

/-- The two sequences `c`, `d` of indices and values describe the list `faL R I v` at the ordinal with the code `u`: `d` is the sequence of the values at the indices `c`; the indices are ordered
as the numbers in the code, and different indices have different values; every index before a member of `c` has the value of an index before it; and `z` is the value at a last index. -/
structure IsFaCode (R I v u z c d : V) : Prop where
  val : ∀ j, j ∈ (omega : V) → app c j ∈ I ∧ app v (app c j) = app d j
  ord : ∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → (app u (pr i j) = ∅ ∧ (app c i = app c j ∨ opair (app c i) (app c j) ∈ R)) ∨
    (app u (pr i j) ≠ ∅ ∧ opair (app c j) (app c i) ∈ R ∧ app d i ≠ app d j)
  first : ∀ j q, j ∈ (omega : V) → q ∈ I → (app c j = q ∨ opair (app c j) q ∈ R) ∨ ∃ i, i ∈ (omega : V) ∧ app u (pr j i) ≠ ∅ ∧ app v q = app d i
  last : ∃ j, j ∈ (omega : V) ∧ (∀ i, i ∈ (omega : V) → app u (pr i j) = ∅) ∧ z = app d j

/-- **The members of the list of the values of a function**, described by sequences of indices and values. -/
theorem faL_iff (hR : IsWellOn R I) (hv : IsFn v I) : (∃ β, β ∈ dom (faL R I v) ∧ OrdCode u β ∧ z = app (faL R I v) β) ↔ ∃ c d, IsFaCode R I v u z c d := by
  have hW := isWellOn_faR hR hv
  constructor
  · rintro ⟨β, hβ, ⟨hβo, k, hk, hks, hku⟩, rfl⟩
    have hdo := isOrd_dom_faL hR hv
    have hkd : ∀ {j}, j ∈ (omega : V) → app k j ∈ dom (faL R I v) := fun hj => by
      rcases mem_succ.1 (hk.app_mem hj) with h | h
      · exact hdo.1 _ hβ _ h
      · exact h ▸ hβ
    have hko : ∀ {j}, j ∈ (omega : V) → IsOrd (app k j) := fun hj => hdo.mem (hkd hj)
    -- the indices of the first appearances
    obtain ⟨c, hc, h1⟩ := exists_fn_of_unique (R := fun j i => (i ∈ I ∧ app v i = app (faL R I v) (app k j)) ∧ ∀ i', i' ∈ I → app v i' = app (faL R I v) (app k j) → i = i' ∨ opair i i' ∈ R)
      (omega : V) (fun j hj => exists_first hR hv (app_faL_mem hR hv (hkd hj)).1) (fun j _ a b ⟨ha, ha'⟩ ⟨hb, hb'⟩ => by
        rcases ha' b hb.1 hb.2 with h | h
        · exact h
        rcases hb' a ha.1 ha.2 with h' | h'
        · exact h'.symm
        · exact (hR.irrefl ha.1 (hR.1 _ ha.1 _ hb.1 _ ha.1 h h')).elim)
    have h2 : ∀ j, j ∈ (omega : V) → app (lam omega fun j => app (faL R I v) (app k j)) j = app (faL R I v) (app k j) := fun j hj => app_lam hj
    have h3 : ∀ {i j}, i ∈ (omega : V) → j ∈ (omega : V) → (app k i ∈ app k j ↔ opair (app c i) (app c j) ∈ R) := fun {i j} hi hj => by
      obtain ⟨e1, e2⟩ := app_faL_mem hR hv (hkd hi)
      obtain ⟨e3, e4⟩ := app_faL_mem hR hv (hkd hj)
      rw [← opair_mem_faR_iff hR hv (h1 i hi).1 (h1 i hi).2 (h1 j hj).1 (h1 j hj).2, ← hW.wrk_mem_iff e1 e3, e2, e4]
    have h4 : ∀ {i j}, i ∈ (omega : V) → j ∈ (omega : V) → app k i = app k j → app c i = app c j := fun {i j} hi hj h => by
      rcases hR.2.1 _ (h1 i hi).1.1 _ (h1 j hj).1.1 with h5 | h5 | h5
      · exact (mem_irrefl _ (h ▸ (h3 hi hj).2 h5)).elim
      · exact h5
      · exact (mem_irrefl _ (h ▸ (h3 hj hi).2 h5)).elim
    refine ⟨c, lam omega fun j => app (faL R I v) (app k j), ⟨fun j hj => ⟨(h1 j hj).1.1, by rw [h2 j hj]; exact (h1 j hj).1.2⟩, fun i j hi hj => ?_, fun j q hj hq => ?_, ?_⟩⟩
    · rcases (hko hi).trichotomy (hko hj) with h | h | h
      · exact .inl ⟨(hku i j hi hj).2 ((hko hj).1 _ h), .inr ((h3 hi hj).1 h)⟩
      · exact .inl ⟨(hku i j hi hj).2 (h ▸ Subset.refl _), .inl (h4 hi hj h)⟩
      · refine .inr ⟨fun h5 => mem_irrefl _ ((hku i j hi hj).1 h5 _ h), (h3 hj hi).1 h, fun h5 => ?_⟩
        rw [h2 i hi, h2 j hj] at h5
        exact mem_irrefl _ (faL_inj hR hv (hkd hi) (hkd hj) h5 ▸ h)
    · by_cases h5 : app c j = q ∨ opair (app c j) q ∈ R
      · exact .inl h5
      right
      have h6 : opair q (app c j) ∈ R := ((hR.2.1 q hq _ (h1 j hj).1.1).resolve_right fun h => h5 (h.imp_left Eq.symm))
      have hq' : app v q ∈ ran v := hv.mem_ran_iff.2 ⟨q, hq, rfl⟩
      obtain ⟨q₀, hq₀, hq₀'⟩ := exists_first hR hv hq'
      have h7 : opair q₀ (app c j) ∈ R := (hq₀' q hq rfl).elim (fun h => h ▸ h6) fun h => hR.1 _ hq₀.1 _ hq _ (h1 j hj).1.1 h h6
      obtain ⟨e3, e4⟩ := app_faL_mem hR hv (hkd hj)
      have h8 : app (wrk (faR R I v) (ran v)) (app v q) ∈ app k j := by
        rw [← e4, hW.wrk_mem_iff hq' e3, opair_mem_faR_iff hR hv hq₀ hq₀' (h1 j hj).1 (h1 j hj).2]; exact h7
      obtain ⟨i, hi, h9⟩ := hks _ (hβo.succ.1 _ (hk.app_mem hj) _ h8)
      refine ⟨i, hi, fun h => mem_irrefl _ ((hku j i hj hi).1 h _ (h9 ▸ h8)), ?_⟩
      rw [h2 i hi, h9, (app_faL_wrk hR hv hq').2]
    · obtain ⟨j, hj, h5⟩ := hks β (mem_succ.2 (.inr rfl))
      exact ⟨j, hj, fun i hi => (hku i j hi hj).2 (h5 ▸ ((hko hi).mem_succ_iff hβo).1 (hk.app_mem hi)), by rw [h2 j hj, h5]⟩
  · rintro ⟨c, d, h⟩
    -- the members of `c` are the indices of the first appearances
    have h1 : ∀ {j}, j ∈ (omega : V) → ∀ q, q ∈ I → app v q = app d j → app c j = q ∨ opair (app c j) q ∈ R := fun {j} hj q hq h2 => by
      refine (h.first j q hj hq).resolve_right fun ⟨i, hi, h3, h4⟩ => ?_
      rcases h.ord j i hj hi with ⟨h5, -⟩ | ⟨-, -, h5⟩
      · exact h3 h5
      · exact h5 (h2.symm.trans h4)
    have hd : ∀ {j}, j ∈ (omega : V) → app d j ∈ ran v := fun hj => hv.mem_ran_iff.2 ⟨_, h.val _ hj⟩
    have h3 : ∀ {i j}, i ∈ (omega : V) → j ∈ (omega : V) → (app (wrk (faR R I v) (ran v)) (app d i) ∈ app (wrk (faR R I v) (ran v)) (app d j) ↔ opair (app c i) (app c j) ∈ R) :=
      fun {i j} hi hj => by rw [hW.wrk_mem_iff (hd hi) (hd hj), opair_mem_faR_iff hR hv (h.val i hi) (h1 hi) (h.val j hj) (h1 hj)]
    have hko : ∀ {j}, j ∈ (omega : V) → IsOrd (app (wrk (faR R I v) (ran v)) (app d j)) := fun hj => hW.isOrd_wrk (hd hj)
    have h4 : ∀ {i j}, i ∈ (omega : V) → j ∈ (omega : V) → (app u (pr i j) = ∅ ↔ app (wrk (faR R I v) (ran v)) (app d i) ⊆ app (wrk (faR R I v) (ran v)) (app d j)) := fun {i j} hi hj => by
      rcases h.ord i j hi hj with ⟨h5, h6 | h6⟩ | ⟨h5, h6, -⟩
      · refine iff_of_true h5 ?_
        rw [← (h.val i hi).2, h6, (h.val j hj).2]; exact Subset.refl _
      · exact iff_of_true h5 ((hko hj).1 _ ((h3 hi hj).2 h6))
      · exact iff_of_false h5 fun h7 => mem_irrefl _ (h7 _ ((h3 hj hi).2 h6))
    obtain ⟨j₀, hj₀, h5, rfl⟩ := h.last
    obtain ⟨h6, h7⟩ := app_faL_wrk hR hv (hd hj₀)
    have h8 : ∀ j, j ∈ (omega : V) → app (lam omega fun j => app (wrk (faR R I v) (ran v)) (app d j)) j = app (wrk (faR R I v) (ran v)) (app d j) := fun j hj => app_lam hj
    refine ⟨_, h6, ⟨hko hj₀, lam omega fun j => app (wrk (faR R I v) (ran v)) (app d j), (isFn_lam _).isFunc fun j hj => ?_, fun ξ hξ => ?_, fun i j hi hj => ?_⟩, h7.symm⟩
    · rw [h8 j hj]; exact ((hko hj).mem_succ_iff (hko hj₀)).2 ((h4 hj hj₀).1 (h5 j hj))
    · rcases mem_succ.1 hξ with h9 | rfl
      · obtain ⟨z', hz', h10, rfl⟩ := (hW.isRkOn_wrk.mem_iff (hd hj₀)).1 h9
        obtain ⟨q, hq, hq'⟩ := exists_first hR hv hz'
        rw [opair_mem_faR_iff hR hv hq hq' (h.val j₀ hj₀) (h1 hj₀)] at h10
        rcases h.first j₀ q hj₀ hq.1 with (h11 | h11) | ⟨i, hi, -, h11⟩
        · exact (hR.irrefl hq.1 (h11 ▸ h10)).elim
        · exact (hR.irrefl hq.1 (hR.1 _ hq.1 _ (h.val j₀ hj₀).1 _ hq.1 h10 h11)).elim
        · exact ⟨i, hi, by rw [h8 i hi, ← h11, hq.2]⟩
      · exact ⟨j₀, hj₀, h8 j₀ hj₀⟩
    · rw [h8 i hi, h8 j hj]; exact h4 hi hj

end FirstAppearance

/-! ### The sections of a tree -/

section SeT

/-- The tree of the pairs `(x ↾ k, t)` such that `(⟨e, x⟩ ↾ k, t)` is in `R`. -/
noncomputable def seT (R δ e : V) : V := sep (prod (FinSeq omega) (FinSeq δ)) fun z => ∃ x, x ∈ Rl V ∧ ∃ k, k ∈ (omega : V) ∧ pfst z = rst x k ∧ opair (rst (jn e x) k) (psnd z) ∈ R

@[defn] protected theorem DT.seT {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => seT (f c) (g c) (h c) := by
  unfold SetModel.seT; prove_def

variable {R δ γ e x k t : V} (hR : IsTreeOn R δ) (he : e ∈ Rl V)

include hR he

theorem opair_mem_seT (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) : opair (rst x k) t ∈ seT R δ e ↔ opair (rst (jn e x) k) t ∈ R := by
  have hd : ∀ {y}, y ∈ Rl V → ∀ {k}, k ∈ (omega : V) → dom (rst y k) = k := fun hy k hk => ((mem_Rl.1 hy).rst (mem_omega_subset hk)).dom_eq
  rw [seT, mem_sep, opair_mem_prod]
  simp only [pfst_opair, psnd_opair]
  constructor
  · rintro ⟨-, y, hy, k', hk', h1, h2⟩
    obtain rfl : k = k' := by rw [← hd hx hk, h1, hd hy hk']
    rwa [rst_jn_eq he hy he hx hk rfl h1]
  · intro h
    refine ⟨⟨mem_FinSeq.2 ⟨k, hk, (mem_Rl.1 hx).rst (mem_omega_subset hk)⟩, hR.ran_subset _ (mem_ran.2 ⟨_, h⟩)⟩, x, hx, k, hk, rfl, h⟩

theorem isTreeOn_seT : IsTreeOn (seT R δ e) δ := by
  have h1 : ∀ s t, opair s t ∈ seT R δ e → ∃ x, x ∈ Rl V ∧ ∃ k, k ∈ (omega : V) ∧ s = rst x k ∧ opair (rst (jn e x) k) t ∈ R := fun s t h => by
    rw [seT, mem_sep] at h
    simpa only [pfst_opair, psnd_opair] using h.2
  have h2 : ∀ {x k t}, x ∈ Rl V → k ∈ (omega : V) → opair (rst (jn e x) k) t ∈ R → IsFunc t k δ := fun hx hk h => by
    obtain ⟨m, -, h3, h4⟩ := hR.exists_of_mem h
    rwa [← h3.dom_eq, ((mem_Rl.1 (jn_mem he hx)).rst (mem_omega_subset hk)).dom_eq] at h4
  refine ⟨fun z hz => ?_, fun s t m h hm => ?_⟩
  · obtain ⟨s, t, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
    obtain ⟨x, hx, k, hk, rfl, h3⟩ := h1 s t hz
    exact ⟨k, hk, _, _, (mem_Rl.1 hx).rst (mem_omega_subset hk), h2 hx hk h3, rfl⟩
  · obtain ⟨x, hx, k, hk, rfl, h3⟩ := h1 s t h
    have h4 := hR.2 _ _ m h3 hm
    rcases (isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hk) with h5 | h5
    · have h6 := (isOrd_of_mem_omega hk).1 _ h5
      rw [rst_rst h6] at h4 ⊢
      exact (opair_mem_seT hR he hx hm).2 h4
    · have h6 : ∀ {f Y}, IsFunc f k Y → rst f m = f := fun hf => rst_of_dom_subset hf h5
      rw [h6 ((mem_Rl.1 hx).rst (mem_omega_subset hk)), h6 (h2 hx hk h3)]
      exact h

theorem isBranch_seT_iff {b : V} (hx : x ∈ Rl V) : IsBranch (seT R δ e) γ x b ↔ IsBranch R γ (jn e x) b :=
  and_congr_right fun _ => forall₂_congr fun _ hk => opair_mem_seT hR he hx hk

/-- The projection of the tree consists of the reals `x` with `⟨e, x⟩` in the projection of `R`. -/
theorem mem_proj_seT (hx : x ∈ Rl V) : x ∈ proj (seT R δ e) δ ↔ jn e x ∈ proj R δ := by
  rw [mem_proj, mem_proj, and_iff_right (mem_Rl.1 hx), and_iff_right (mem_Rl.1 (jn_mem he hx))]
  exact exists_congr fun b => isBranch_seT_iff hR he hx

theorem opair_mem_trT_seT (hx : x ∈ Rl V) (hk : k ∈ (omega : V)) : opair (rst x k) t ∈ trT (seT R δ e) γ ↔ opair (rst (jn e x) k) t ∈ trT R γ := by
  rw [opair_mem_trT, opair_mem_trT, opair_mem_seT hR he hx hk]

theorem mem_proj_trT_seT (hx : x ∈ Rl V) : x ∈ proj (trT (seT R δ e) γ) γ ↔ jn e x ∈ proj (trT R γ) γ := by
  rw [mem_proj, mem_proj, and_iff_right (mem_Rl.1 hx), and_iff_right (mem_Rl.1 (jn_mem he hx))]
  exact exists_congr fun b => and_congr_right fun _ => forall₂_congr fun _ hk => opair_mem_trT_seT hR he hx hk

theorem trk_trT_seT (hx : x ∈ Rl V) : trk (trT (seT R δ e) γ) γ x = trk (trT R γ) γ (jn e x) := by
  rw [trk, trk]
  congr 1
  refine SetModel.ext fun z => ?_
  constructor <;> intro hz <;> obtain ⟨r, t, hr, ht, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1 <;> rw [opair_mem_trR] at hz ⊢ <;>
    simpa only [opair_mem_trT_seT hR he hx (mem_FinSeq_dom hr).1] using hz

end SeT

end SetModel
