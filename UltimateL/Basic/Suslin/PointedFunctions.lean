module

public import UltimateL.Basic.Determinacy.ConeMeasure

/-!
# Pointed functions

* `pcd S F`: a code of the function `F` on a set `S` of reals, given by a definable term. If each digit of `F(x)` depends on finitely many digits of `x ∈ S`, then `cf (pcd S F) x = F(x)` for all
  `x ∈ S` (`cf_pcd`).
* `smn`: a continuous function of two variables has continuously many codes: for each continuous `F` there is a continuous `S` such that `cf (S r) w = F (jn r w)`.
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

end SetModel
