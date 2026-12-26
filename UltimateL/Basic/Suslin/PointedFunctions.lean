module

public import UltimateL.Basic.Determinacy.ConeMeasure

/-!
# Pointed functions

A set `Z` of reals is cofinal in the degrees if every real is below an element of `Z` in the degree `Dg`. A real `c` is pointed (`IsPt c`) if `c` and `w` are below the value `cf c w`, for all
reals `w`. Under AD every cofinal set contains the range `rg c` of a pointed function.

* `pcd S F`: a code of the function `F` on a set `S` of reals, given by a definable term. If each digit of `F(x)` depends on finitely many digits of `x ∈ S`, then `cf (pcd S F) x = F(x)` for all
  `x ∈ S` (`cf_pcd`).
* `smn`: a continuous function of two variables has continuously many codes: for each continuous `f` there is a continuous `S` such that `cf (S r) w = f (jn r w)`.
* `AD.exists_cofinal_cts`: for a cofinal set `Z` there is a continuous function with values in `Z` whose value at each `z` is above `z`.
* `AD.exists_pt`: a cofinal set contains `rg c` for a pointed `c`.
* `IsPt.exists_const`, `IsPt.exists_invariant`, `IsPt.exists_above`: a pointed function can be thinned out so that a given function to `ω` is constant on the range, a given function to the
  ordinals is invariant on the range, or all elements of the range are above a given real.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 9.
* D. A. Martin, *The axiom of determinateness and reduction principles in the analytical hierarchy*, 1968.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Codes of functions of two variables and of partial functions -/

section Codes

variable {S f c r x y k : V}

/-- The value at `x` of the function with the code `c` is `y` if the entries of `c` on `x` for the digit `k` are `0` or `y(k) + 1`, and not all `0`. -/
theorem cf_eq_of (hy : y ∈ Rl V) (h : ∀ k, k ∈ (omega : V) → ∃ n, n ∈ (omega : V) ∧ app c (pr k (encn x n)) = succ (app y k))
    (h' : ∀ k n, k ∈ (omega : V) → n ∈ (omega : V) → app c (pr k (encn x n)) ≠ ∅ → app c (pr k (encn x n)) = succ (app y k)) : cf c x = y := by
  refine ((isFn_lam _).isFunc (y := omega) fun k hk => ?_).ext (mem_Rl.1 hy) fun k hk => ?_
  · obtain ⟨n, hn, h1⟩ := h k hk
    have h2 : app (cf c x) k = app y k := app_cf_eq hk hn ((mem_Rl.1 hy).app_mem hk) (by rw [h1]; exact succ_ne_empty _) fun m hm => h' k m hk hm
    exact h2 ▸ (mem_Rl.1 hy).app_mem hk
  · obtain ⟨n, hn, h1⟩ := h k hk
    exact app_cf_eq hk hn ((mem_Rl.1 hy).app_mem hk) (by rw [h1]; exact succ_ne_empty _) fun m hm => h' k m hk hm

/-- The union of the natural numbers with a property is the only number with this property. -/
theorem sUnion_sep_omega_eq {P : V → Prop} {u : V} (hu : u ∈ (omega : V)) (h : P u) (h' : ∀ v, P v → v = u) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sUnion (sep omega P) = u := SetModel.ext fun z => by
  rw [mem_sUnion]
  refine ⟨fun ⟨v, hv, hz⟩ => ?_, fun hz => ⟨u, (mem_sep hP).2 ⟨hu, h⟩, hz⟩⟩
  rwa [← h' v ((mem_sep hP).1 hv).2]

theorem sUnion_sep_omega_empty {P : V → Prop} (h : ∀ v, v ∈ (omega : V) → ¬ P v) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    sUnion (sep omega P) = ∅ := eq_empty_iff.2 fun z hz => by
  obtain ⟨v, hv, -⟩ := mem_sUnion.1 hz
  exact h v ((mem_sep hP).1 hv).1 ((mem_sep hP).1 hv).2

/-- The entry `u` of the code of `F` on `S` at the number `j`: the digits `x ↾ n` with `j = ⌜k, x ↾ n⌝` decide the digit `k` of the value, and `u` is this digit plus one. -/
def PCd (S : V) (F : V → V) (j u : V) : Prop := ∃ x, x ∈ S ∧ ∃ n, n ∈ (omega : V) ∧ ∃ k, k ∈ (omega : V) ∧ j = pr k (encn x n) ∧ u = succ (app (F x) k) ∧
  ∀ y, y ∈ S → rst y n = rst x n → app (F y) k = app (F x) k

/-- A code of the function `F` on the set `S` of reals. -/
noncomputable def pcd (S : V) (F : V → V) : V := lam omega fun j => sUnion (sep omega (PCd S F j))

@[defn] protected theorem DT.pcd {f : (Fin n → V) → V} {F : (Fin n → V) → V → V} (hf : DT f) (hF : DT fun c : Fin (n + 1) → V => F (Fin.init c) (c (Fin.last n))) :
    DT fun c => pcd (f c) (F c) := by
  have hF' := @DT.closed₁ _ _ _ F hF
  unfold SetModel.pcd SetModel.PCd; prove_def

/-- **Codes of partial functions.** If each digit of `F(x)`, `x ∈ S`, depends on finitely many digits of `x`, then `pcd S F` is a code of `F` on `S`. -/
theorem cf_pcd {F : V → V} (hS : S ⊆ Rl V) (hF : ∀ x, x ∈ S → F x ∈ Rl V)
    (h : ∀ x, x ∈ S → ∀ k, k ∈ (omega : V) → ∃ n, n ∈ (omega : V) ∧ ∀ y, y ∈ S → rst y n = rst x n → app (F y) k = app (F x) k)
    (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : pcd S F ∈ Rl V ∧ ∀ x, x ∈ S → cf (pcd S F) x = F x := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  have hP : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => PCd S F (f c) (g c) := fun hf hg => by unfold PCd; prove_def
  have hu : ∀ {j u v}, PCd S F j u → PCd S F j v → v = u := by
    rintro j u v ⟨x, hx, n, hn, k, hk, rfl, rfl, h⟩ ⟨x', hx', n', hn', k', hk', h1, rfl, h'⟩
    obtain ⟨rfl, h2⟩ := pr_inj hk (encn_mem (hS x hx) hn) hk' (encn_mem (hS x' hx') hn') h1
    obtain ⟨rfl, h3⟩ := encn_inj (hS x hx) (hS x' hx') hn hn' h2
    rw [h x' hx' h3.symm]
  have hω : ∀ {j u}, PCd S F j u → u ∈ (omega : V) := by
    rintro j u ⟨x, hx, n, hn, k, hk, rfl, rfl, h⟩
    exact succ_mem_omega ((mem_Rl.1 (hF x hx)).app_mem hk)
  have ha : ∀ {j u}, j ∈ (omega : V) → PCd S F j u → app (pcd S F) j = u := fun hj h => by
    rw [pcd, app_lam hj]; exact sUnion_sep_omega_eq (hω h) h fun v hv => hu h hv
  have ha' : ∀ {j}, j ∈ (omega : V) → app (pcd S F) j ≠ ∅ → ∃ u, PCd S F j u ∧ app (pcd S F) j = u := fun {j} hj h => by
    by_cases h1 : ∃ u, PCd S F j u
    · obtain ⟨u, hu⟩ := h1; exact ⟨u, hu, ha hj hu⟩
    · refine (h ?_).elim
      rw [pcd, app_lam hj]; exact sUnion_sep_omega_empty fun v _ hv => h1 ⟨v, hv⟩
  refine ⟨mem_Rl.2 ((isFn_lam _).isFunc fun j hj => ?_), fun x hx => cf_eq_of (hF x hx) (fun k hk => ?_) fun k n hk hn h1 => ?_⟩
  · by_cases h1 : app (pcd S F) j = ∅
    · exact h1 ▸ empty_mem_omega
    · obtain ⟨u, hu, h2⟩ := ha' hj h1
      exact h2 ▸ hω hu
  · obtain ⟨n, hn, h1⟩ := h x hx k hk
    exact ⟨n, hn, ha (pr_mem hk (encn_mem (hS x hx) hn)) ⟨x, hx, n, hn, k, hk, rfl, rfl, h1⟩⟩
  · obtain ⟨u, ⟨x', hx', n', hn', k', hk', h2, rfl, h3⟩, h4⟩ := ha' (pr_mem hk (encn_mem (hS x hx) hn)) h1
    obtain ⟨rfl, h5⟩ := pr_inj hk (encn_mem (hS x hx) hn) hk' (encn_mem (hS x' hx') hn') h2
    obtain ⟨rfl, h6⟩ := encn_inj (hS x hx) (hS x' hx') hn hn' h5
    rw [h4, h3 x hx h6]

/-- Two pairs of reals agree below `n` if their halves do. -/
theorem rst_jn_eq {r r' w w' n : V} (hr : r ∈ Rl V) (hw : w ∈ Rl V) (hr' : r' ∈ Rl V) (hw' : w' ∈ Rl V) (hn : n ∈ (omega : V)) (h : rst r' n = rst r n) (h' : rst w' n = rst w n) :
    rst (jn r' w') n = rst (jn r w) n := by
  have hnω := mem_omega_subset hn
  refine ((mem_Rl.1 (jn_mem hr' hw')).rst hnω).ext ((mem_Rl.1 (jn_mem hr hw)).rst hnω) fun i hi => ?_
  rw [(mem_Rl.1 (jn_mem hr' hw')).app_rst hnω hi, (mem_Rl.1 (jn_mem hr hw)).app_rst hnω hi]
  have hO := isOrd_of_mem_omega hn
  obtain ⟨j, hj, h1⟩ := dbl_cases (hnω i hi)
  have hjn : j ∈ n := by
    rcases h1 with rfl | rfl
    · exact (isOrd_of_mem_omega hj).mem_of_subset_of_mem hO (subset_dbl hj) hi
    · exact (isOrd_of_mem_omega hj).mem_of_subset_of_mem hO (fun z hz => mem_succ.2 (.inl (subset_dbl hj z hz))) hi
  rcases h1 with rfl | rfl
  · rw [app_jn_dbl hr' hw' hj, app_jn_dbl hr hw hj, ← (mem_Rl.1 hr').app_rst hnω hjn, h, (mem_Rl.1 hr).app_rst hnω hjn]
  · rw [app_jn_succ_dbl hr' hw' hj, app_jn_succ_dbl hr hw hj, ← (mem_Rl.1 hw').app_rst hnω hjn, h', (mem_Rl.1 hw).app_rst hnω hjn]

/-- The entry `u` at the number `j` of the code of `w ↦ f (jn r w)`: the digits `r ↾ n` and `w ↾ n` with `j = ⌜k, w ↾ n⌝` decide the digit `k` of the value. -/
def SmE (f r j u : V) : Prop := ∃ w, w ∈ Rl V ∧ ∃ n, n ∈ (omega : V) ∧ ∃ k, k ∈ (omega : V) ∧ j = pr k (encn w n) ∧ u = succ (app (app f (jn r w)) k) ∧
  ∀ r', r' ∈ Rl V → ∀ w', w' ∈ Rl V → rst r' n = rst r n → rst w' n = rst w n → app (app f (jn r' w')) k = app (app f (jn r w)) k

@[defn] protected theorem DP.smE {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) : DP fun c => SmE (f c) (g c) (h c) (k c) := by
  unfold SetModel.SmE; prove_def

/-- A code of the function `w ↦ f (jn r w)`, where only finitely many digits of `r` are used for each digit of the code. -/
noncomputable def smC (f r : V) : V := lam omega fun j => sUnion (sep omega (SmE f r j))

@[defn] protected theorem DT.smC {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => smC (f c) (g c) := by unfold SetModel.smC; prove_def

/-- **Codes with parameters.** For a continuous function `f` there is a continuous function `S` such that `S r` is a code of `w ↦ f (jn r w)`. -/
theorem isCts_smC (hf : IsCts f) : IsCts (lam (Rl V) (smC f)) ∧ ∀ r w, r ∈ Rl V → w ∈ Rl V → cf (smC f r) w = app f (jn r w) := by
  have hfm : ∀ {r w k}, r ∈ Rl V → w ∈ Rl V → k ∈ (omega : V) → app (app f (jn r w)) k ∈ (omega : V) := fun hr hw hk =>
    (mem_Rl.1 (hf.1.app_mem (jn_mem hr hw))).app_mem hk
  have hu : ∀ {r j u v}, r ∈ Rl V → SmE f r j u → SmE f r j v → v = u := by
    rintro r j u v hr ⟨x, hx, n, hn, k, hk, rfl, rfl, h⟩ ⟨x', hx', n', hn', k', hk', h1, rfl, h'⟩
    obtain ⟨rfl, h2⟩ := pr_inj hk (encn_mem hx hn) hk' (encn_mem hx' hn') h1
    obtain ⟨rfl, h3⟩ := encn_inj hx hx' hn hn' h2
    rw [h r hr x' hx' rfl h3.symm]
  have hω : ∀ {r j u}, r ∈ Rl V → SmE f r j u → u ∈ (omega : V) := by
    rintro r j u hr ⟨x, hx, n, hn, k, hk, rfl, rfl, h⟩
    exact succ_mem_omega (hfm hr hx hk)
  have ha : ∀ {r j u}, r ∈ Rl V → j ∈ (omega : V) → SmE f r j u → app (smC f r) j = u := fun hr hj h => by
    rw [smC, app_lam hj]; exact sUnion_sep_omega_eq (hω hr h) h fun v hv => hu hr h hv
  have h0 : ∀ {r j}, j ∈ (omega : V) → (¬ ∃ u, SmE f r j u) → app (smC f r) j = ∅ := fun hj h => by
    rw [smC, app_lam hj]; exact sUnion_sep_omega_empty fun v _ hv => h ⟨v, hv⟩
  have hR : ∀ r, r ∈ Rl V → smC f r ∈ Rl V := fun r hr => mem_Rl.2 ((isFn_lam _).isFunc fun j hj => by
    by_cases h1 : ∃ u, SmE f r j u
    · obtain ⟨u, h1⟩ := h1
      exact ha hr hj h1 ▸ hω hr h1
    · exact h0 hj h1 ▸ empty_mem_omega)
  refine ⟨isCts_of_digits hR fun r hr j hj => ?_, fun r w hr hw => cf_eq_of (hf.1.app_mem (jn_mem hr hw)) (fun k hk => ?_) fun k n hk hn h1 => ?_⟩
  · -- the entries at `j` depend on the first `n` digits of `r`, where `j` is the code of `k` and `n` digits
    by_cases h1 : ∃ w, w ∈ Rl V ∧ ∃ n, n ∈ (omega : V) ∧ ∃ k, k ∈ (omega : V) ∧ j = pr k (encn w n)
    · obtain ⟨w, hw, n, hn, k, hk, rfl⟩ := h1
      have key : ∀ {r r' u}, r ∈ Rl V → r' ∈ Rl V → rst r' n = rst r n → SmE f r (pr k (encn w n)) u → SmE f r' (pr k (encn w n)) u := by
        rintro r r' u hr hr' hrr ⟨w₁, hw₁, n₁, hn₁, k₁, hk₁, h2, rfl, h3⟩
        obtain ⟨rfl, h4⟩ := pr_inj hk (encn_mem hw hn) hk₁ (encn_mem hw₁ hn₁) h2
        obtain ⟨rfl, h5⟩ := encn_inj hw hw₁ hn hn₁ h4
        exact ⟨w₁, hw₁, n, hn, k, hk, h2, by rw [h3 r' hr' w₁ hw₁ hrr rfl], fun r'' hr'' w'' hw'' h6 h7 => by
          rw [h3 r'' hr'' w'' hw'' (h6.trans hrr) h7, h3 r' hr' w₁ hw₁ hrr rfl]⟩
      refine ⟨n, hn, fun r' hr' hrr => ?_⟩
      by_cases h2 : ∃ u, SmE f r (pr k (encn w n)) u
      · obtain ⟨u, h2⟩ := h2
        rw [ha hr hj h2, ha hr' hj (key hr hr' hrr h2)]
      · rw [h0 hj h2, h0 hj fun ⟨u, h3⟩ => h2 ⟨u, key hr' hr hrr.symm h3⟩]
    · have h2 : ∀ r, ¬ ∃ u, SmE f r j u := fun r ⟨u, w, hw, n, hn, k, hk, h2, _⟩ => h1 ⟨w, hw, n, hn, k, hk, h2⟩
      exact ⟨∅, empty_mem_omega, fun r' _ _ => by rw [h0 hj (h2 r), h0 hj (h2 r')]⟩
  · obtain ⟨n, hn, h1⟩ := hf.exists_digits (jn_mem hr hw) hk
    exact ⟨n, hn, ha hr (pr_mem hk (encn_mem hw hn)) ⟨w, hw, n, hn, k, hk, rfl, rfl, fun r' hr' w' hw' h2 h3 => h1 _ (jn_mem hr' hw') (rst_jn_eq hr hw hr' hw' hn h2 h3)⟩⟩
  · have hj := pr_mem hk (encn_mem hw hn)
    by_cases h2 : ∃ u, SmE f r (pr k (encn w n)) u
    · obtain ⟨u, h2⟩ := h2
      rw [ha hr hj h2]
      obtain ⟨w', hw', n', hn', k', hk', h3, rfl, h4⟩ := h2
      obtain ⟨rfl, h5⟩ := pr_inj hk (encn_mem hw hn) hk' (encn_mem hw' hn') h3
      obtain ⟨rfl, h6⟩ := encn_inj hw hw' hn hn' h5
      rw [h4 r hr w hw rfl h6]
    · exact (h1 (h0 hj h2)).elim

/-- **Codes with parameters.** For a continuous function `f` of pairs of reals there is a continuous function `S` such that `S r` is a code of `w ↦ f (jn r w)` for each real `r`. -/
theorem smn (hf : IsCts f) : ∃ S, IsCts S ∧ ∀ r w, r ∈ Rl V → w ∈ Rl V → cf (app S r) w = app f (jn r w) :=
  ⟨_, (isCts_smC hf).1, fun r w hr hw => by rw [app_lam hr]; exact (isCts_smC hf).2 r w hr hw⟩

/-- Codes with parameters, for codes: for a code `d` of a continuous function there is a code `s` of a continuous function with `cf (cf s r) w = cf d (jn r w)`. -/
theorem smn_code {d : V} (hd : IsCts (lam (Rl V) (cf d))) : ∃ s, s ∈ Rl V ∧ IsCts (lam (Rl V) (cf s)) ∧ ∀ r w, r ∈ Rl V → w ∈ Rl V → cf (cf s r) w = cf d (jn r w) := by
  obtain ⟨S, hS, h⟩ := smn hd
  obtain ⟨s, hs, h1⟩ := exists_code_cts hS
  exact ⟨s, hs, by rwa [lam_cf_eq hS h1], fun r w hr hw => by rw [h1 r hr, h r w hr hw, app_lam (jn_mem hr hw)]⟩

end Codes

/-! ### Cofinal sets in the degrees -/

section Cofinal

variable {Z c r w x y z : V}

theorem dg_jn_iff (hr : r ∈ Rl V) (hw : w ∈ Rl V) : Dg (jn r w) x ↔ Dg r x ∧ Dg w x := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1.jn h.2⟩
  · have h1 := h.evn; rwa [evn_jn hr hw] at h1
  · have h1 := h.odd; rwa [odd_jn hr hw] at h1

/-- The elements above a given real in a cofinal set form a cofinal set. -/
theorem cofinal_above (hc : ∀ z, z ∈ Rl V → ∃ x, x ∈ Z ∧ Dg z x) (hy : y ∈ Rl V) (hz : z ∈ Rl V) : ∃ x, x ∈ sep Z (Dg y) ∧ Dg z x := by
  obtain ⟨x, hx, h⟩ := hc _ (jn_mem hy hz)
  obtain ⟨h1, h2⟩ := (dg_jn_iff hy hz).1 h
  exact ⟨x, (mem_sep).2 ⟨hx, h1⟩, h2⟩

/-- For a function `F` with ordinal values, the elements of a cofinal set with the least value in their degree form a cofinal set. -/
theorem cofinal_least (hc : ∀ z, z ∈ Rl V → ∃ x, x ∈ Z ∧ Dg z x) {F : V → V} (ho : ∀ x, x ∈ Z → IsOrd (F x)) (hz : z ∈ Rl V)
    (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : ∃ x, x ∈ sep Z (fun x => ∀ x', x' ∈ Z → Dg x x' → Dg x' x → F x ⊆ F x') ∧ Dg z x := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  obtain ⟨x, hx, hzx⟩ := hc z hz
  obtain ⟨α, hα, ⟨x', hx', h1, h2, rfl⟩, hmin⟩ := (ho x hx).exists_least (P := fun α => ∃ x', x' ∈ Z ∧ Dg x x' ∧ Dg x' x ∧ F x' = α) ⟨x, hx, .refl x, .refl x, rfl⟩
  refine ⟨x', (mem_sep).2 ⟨hx', fun x'' hx'' h3 h4 => ?_⟩, hzx.trans h1⟩
  exact ((ho x'' hx'').not_mem_iff (ho x' hx')).1 fun h5 => hmin _ h5 ⟨x'', hx'', h1.trans h3, h4.trans h2, rfl⟩

/-- **A cofinal set that is covered by countably many sets** has a cofinal intersection with one of them, under AD. -/
theorem AD.exists_cofinal_piece (h : AD V) (hc : ∀ z, z ∈ Rl V → ∃ x, x ∈ Z ∧ Dg z x) {P : V → V → Prop} (hP : ∀ x, x ∈ Z → ∃ n, n ∈ (omega : V) ∧ P n x)
    (hd : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) : ∃ n, n ∈ (omega : V) ∧ ∀ z, z ∈ Rl V → ∃ x, x ∈ sep Z (P n) ∧ Dg z x := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hd hf hg
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, h1⟩ := h.exists_seq (P := fun n z => ∀ x, x ∈ sep Z (P n) → ¬ Dg z x) hcon
  obtain ⟨r, hr, h2⟩ := isDegree_Dg.exists_bound hf
  obtain ⟨x, hx, hrx⟩ := hc r hr
  obtain ⟨n, hn, hnx⟩ := hP x hx
  exact h1 n hn x ((mem_sep).2 ⟨hx, hnx⟩) ((h2 n hn).trans hrx)

/-- **Continuous choice in a cofinal set.** Under AD, for a cofinal set `Z` of reals there is a code `d` of a continuous function with values in `Z` such that `z` is below `cf d z` for all `z`. -/
theorem AD.exists_cofinal_cts (h : AD V) (hc : ∀ z, z ∈ Rl V → ∃ x, x ∈ Z ∧ Dg z x) (hZ : Z ⊆ Rl V) :
    ∃ d, d ∈ Rl V ∧ IsCts (lam (Rl V) (cf d)) ∧ ∀ z, z ∈ Rl V → cf d z ∈ Z ∧ Dg z (cf d z) := by
  have hm : ∀ {x y}, x ∈ Rl V → y ∈ Rl V → (jn x y ∈ sep (Rl V) (fun w => ¬ (odd w ∈ Z ∧ Dg (evn w) (odd w))) ↔ ¬ (y ∈ Z ∧ Dg x y)) := fun hx hy => by
    rw [mem_sep, and_iff_right (jn_mem hx hy), evn_jn hx hy, odd_jn hx hy]
  rcases h.codes (A := sep (Rl V) fun w => ¬ (odd w ∈ Z ∧ Dg (evn w) (odd w))) fun w hw => ((mem_sep).1 hw).1 with ⟨d, hd, -, h1⟩ | ⟨d, hd, h0, h1⟩
  · obtain ⟨x, hx, hdx⟩ := hc d hd
    exact ((hm (cf_mem hd (hZ x hx)) (hZ x hx)).1 (h1 x (hZ x hx)) ⟨hx, hdx.cf (.refl x)⟩).elim
  · exact ⟨d, hd, h0, fun z hz => not_not.1 fun h2 => h1 z hz ((hm hz (cf_mem hd hz)).2 h2)⟩

end Cofinal

/-! ### Pointed functions -/

/-- The real `c` is *pointed*: `c` and `w` are below the value at `w` of the function with the code `c`, for all reals `w`. -/
def IsPt (c : V) : Prop := c ∈ Rl V ∧ ∀ w, w ∈ Rl V → Dg (jn c w) (cf c w)

@[defn] protected theorem DP.isPt {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsPt (f c) := by unfold SetModel.IsPt; prove_def

/-- The range of the function with the code `c`. -/
noncomputable def rg (c : V) : V := repl (Rl V) (cf c)

@[defn] protected theorem DT.rg {f : (Fin n → V) → V} (hf : DT f) : DT fun c => rg (f c) := by unfold SetModel.rg; prove_def

section Pointed

variable {A c w x y z : V}

theorem mem_rg : x ∈ rg c ↔ ∃ w, w ∈ Rl V ∧ x = cf c w := mem_repl

theorem cf_mem_rg (hw : w ∈ Rl V) : cf c w ∈ rg c := mem_rg.2 ⟨w, hw, rfl⟩

theorem rg_subset (hc : c ∈ Rl V) : rg c ⊆ Rl V := fun x hx => by
  obtain ⟨w, hw, rfl⟩ := mem_rg.1 hx
  exact cf_mem hc hw

/-- **Pointed functions exist** under AD: a set of reals that is cofinal in the degrees contains the range of a pointed function. -/
theorem AD.exists_pt (h : AD V) (hA : A ⊆ Rl V) (hc : ∀ z, z ∈ Rl V → ∃ x, x ∈ A ∧ Dg z x) : ∃ c, IsPt c ∧ rg c ⊆ A := by
  obtain ⟨d, hd, hd1, h1⟩ := h.exists_cofinal_cts hc hA
  obtain ⟨s, hs, -, h2⟩ := smn_code hd1
  have h3 := cf_mem hs hs
  refine ⟨cf s s, ⟨h3, fun w hw => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨h4, h5⟩ := (dg_jn_iff hs hw).1 (h1 _ (jn_mem hs hw)).2
    rw [h2 s w hs hw]
    exact ((h4.cf h4)).jn h5
  · obtain ⟨w, hw, rfl⟩ := mem_rg.1 hx
    rw [h2 s w hs hw]
    exact (h1 _ (jn_mem hs hw)).1

namespace IsPt

theorem dg_left (hc : IsPt c) (hx : x ∈ rg c) : Dg c x := by
  obtain ⟨w, hw, rfl⟩ := mem_rg.1 hx
  exact ((dg_jn_iff hc.1 hw).1 (hc.2 w hw)).1

theorem dg_cf (hc : IsPt c) (hw : w ∈ Rl V) : Dg w (cf c w) := ((dg_jn_iff hc.1 hw).1 (hc.2 w hw)).2

/-- Above `c` the value at `y` has the degree of `y`. -/
theorem cf_dg (hy : Dg c y) : Dg (cf c y) y := hy.cf (.refl y)

/-- The range of a pointed function is cofinal in the degrees. -/
theorem cofinal (hc : IsPt c) (hz : z ∈ Rl V) : ∃ x, x ∈ rg c ∧ Dg z x := ⟨_, cf_mem_rg hz, hc.dg_cf hz⟩

/-- An invariant function on the range of a pointed function extends to an invariant function on the cone above its code. -/
theorem extend (hc : IsPt c) {F : V → V} (hF : ∀ x y, x ∈ rg c → y ∈ rg c → Dg x y → Dg y x → F x = F y) :
    (∀ x, x ∈ rg c → F (cf c x) = F x) ∧ ∀ x y, x ∈ Rl V → y ∈ Rl V → Dg c x → Dg c y → Dg x y → Dg y x → F (cf c x) = F (cf c y) :=
  ⟨fun x hx => hF _ _ (cf_mem_rg (rg_subset hc.1 x hx)) hx (cf_dg (hc.dg_left hx)) (hc.dg_cf (rg_subset hc.1 x hx)),
    fun _ _ hx hy hcx hcy hxy hyx => hF _ _ (cf_mem_rg hx) (cf_mem_rg hy) ((cf_dg hcx).trans (hxy.trans (hc.dg_cf hy))) ((cf_dg hcy).trans (hyx.trans (hc.dg_cf hx)))⟩

/-- The range of a pointed function that is covered by countably many sets contains, up to thinning out, only elements of one of them. -/
theorem exists_piece (h : AD V) (hc : IsPt c) {P : V → V → Prop} (hP : ∀ x, x ∈ rg c → ∃ n, n ∈ (omega : V) ∧ P n x)
    (hd : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) : ∃ c' n, n ∈ (omega : V) ∧ IsPt c' ∧ rg c' ⊆ rg c ∧ ∀ x, x ∈ rg c' → P n x := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hd hf hg
  obtain ⟨n, hn, h1⟩ := h.exists_cofinal_piece (fun z hz => hc.cofinal hz) hP
  obtain ⟨c', hc', h2⟩ := h.exists_pt (fun x hx => rg_subset hc.1 x ((mem_sep).1 hx).1) h1
  exact ⟨c', n, hn, hc', fun x hx => ((mem_sep).1 (h2 x hx)).1, fun x hx => ((mem_sep).1 (h2 x hx)).2⟩

/-- A function to `ω` is constant on the range of a pointed function, up to thinning out. -/
theorem exists_const (h : AD V) (hc : IsPt c) {F : V → V} (hF : ∀ x, x ∈ rg c → F x ∈ (omega : V)) (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    ∃ c' i, i ∈ (omega : V) ∧ IsPt c' ∧ rg c' ⊆ rg c ∧ ∀ x, x ∈ rg c' → F x = i := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  exact hc.exists_piece h (P := fun i x => F x = i) fun x hx => ⟨_, hF x hx, rfl⟩

/-- The first `k` digits are the same for all elements of the range, up to thinning out. -/
theorem exists_rst_const (h : AD V) (hc : IsPt c) {k : V} (hk : k ∈ (omega : V)) :
    ∃ c', IsPt c' ∧ rg c' ⊆ rg c ∧ ∀ x y, x ∈ rg c' → y ∈ rg c' → rst x k = rst y k := by
  obtain ⟨c', i, -, h1, h2, h3⟩ := hc.exists_const h (F := fun x => encn x k) fun x hx => encn_mem (rg_subset hc.1 x hx) hk
  exact ⟨c', h1, h2, fun x y hx hy => (encn_inj (rg_subset h1.1 x hx) (rg_subset h1.1 y hy) hk hk ((h3 x hx).trans (h3 y hy).symm)).2⟩

/-- **Invariance.** A function with ordinal values is invariant on the range of a pointed function, up to thinning out. -/
theorem exists_invariant (h : AD V) (hc : IsPt c) {F : V → V} (hF : ∀ x, x ∈ rg c → IsOrd (F x)) (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    ∃ c', IsPt c' ∧ rg c' ⊆ rg c ∧ ∀ x y, x ∈ rg c' → y ∈ rg c' → Dg x y → Dg y x → F x = F y := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  obtain ⟨c', hc', h1⟩ := h.exists_pt (fun x hx => rg_subset hc.1 x ((mem_sep).1 hx).1) fun z hz => cofinal_least (Z := rg c) (F := F) (fun z hz => hc.cofinal hz) hF hz
  exact ⟨c', hc', fun x hx => ((mem_sep).1 (h1 x hx)).1, fun x y hx hy hxy hyx =>
    Subset.antisymm (((mem_sep).1 (h1 x hx)).2 y ((mem_sep).1 (h1 y hy)).1 hxy hyx) (((mem_sep).1 (h1 y hy)).2 x ((mem_sep).1 (h1 x hx)).1 hyx hxy)⟩

/-- All elements of the range are above a given real, up to thinning out. -/
theorem exists_above (h : AD V) (hc : IsPt c) (hy : y ∈ Rl V) : ∃ c', IsPt c' ∧ rg c' ⊆ rg c ∧ ∀ x, x ∈ rg c' → Dg y x := by
  obtain ⟨c', hc', h1⟩ := h.exists_pt (fun x hx => rg_subset hc.1 x ((mem_sep).1 hx).1) fun z hz => cofinal_above (Z := rg c) (fun z hz => hc.cofinal hz) hy hz
  exact ⟨c', hc', fun x hx => ((mem_sep).1 (h1 x hx)).1, fun x hx => ((mem_sep).1 (h1 x hx)).2⟩

end IsPt

end Pointed

/-! ### Uniform definitions and absoluteness -/

section Uniform

variable {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.pcd {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A} (hf : UT f) (hF : UT fun A (c : Fin (n + 1) → A) => F A (Fin.init c) (c (Fin.last n))) :
    UT fun A c => pcd (f A c) (F A c) := by
  have hF' : ∀ {m : ℕ} {t : Fin n → ∀ A : ZModel.{u}, (Fin m → A) → A} {g : ∀ A : ZModel.{u}, (Fin m → A) → A}, (∀ i, UT (t i)) → UT g →
      UT fun A c => F A (fun i => t i A c) (g A c) := fun ht hg => UT.closed₁' hF ht hg
  unfold SetModel.pcd SetModel.PCd; prove_up

@[defnu] protected theorem UP.smE (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) : UP fun A c => SmE (f A c) (g A c) (h A c) (k A c) := by unfold SetModel.SmE; prove_up

@[defnu] protected theorem UT.smC (hf : UT f) (hg : UT g) : UT fun A c => smC (f A c) (g A c) := by unfold SetModel.smC; prove_up

@[defnu] protected theorem UP.isPt (hf : UT f) : UP fun A c => IsPt (f A c) := by unfold SetModel.IsPt; prove_up

@[defnu] protected theorem UT.rg (hf : UT f) : UT fun A c => rg (f A c) := by unfold SetModel.rg; prove_up

end Uniform

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) (hR : e (Rl W) = Rl U)

include hR

/-- **Pointed functions are absolute** between models with the same reals. -/
theorem isPt_iff {c : W} : IsPt (e c) ↔ IsPt c := by
  unfold IsPt
  rw [e.mem_Rl_iff, ← hR, e.forall_mem]
  exact and_congr_right fun hc => forall₂_congr fun w hw => by rw [← e.map_jn hc hw, ← e.map_cf, e.dg_iff]

theorem map_rg (c : W) : e (rg c) = rg (e c) := e.eq_of fun x => by
  constructor
  · intro hx
    obtain ⟨w, hw, rfl⟩ := mem_rg.1 hx
    rw [← hR] at hw
    obtain ⟨w, hw', rfl⟩ := e.mem_map.1 hw
    exact ⟨_, cf_mem_rg hw', (e.map_cf _ _).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_rg.1 hy
    rw [e.map_cf]; exact cf_mem_rg (e.mem_Rl_iff.2 hw)

end EndEmb

end SetModel
