module

public import UltimateL.Basic.Determinacy.RealCodes

/-!
# The axiom of determinacy

`AD V` says that all games on `ω` with a payoff set of reals are determined in the model `V` of ZF; the first player moves at the even numbers. `DCon S` is dependent choice for relations on the set
`S`, and `DC V` is dependent choice for all sets.

* `CDet A`: the game with the payoff `A` is determined, with a code of a continuous function in place of a strategy. `IsDet.codes`: a determined game has this property.
* `AD.exists_seq`: under AD, countable choice holds for relations between numbers and reals.
* `AD.wadge_game`, `AD.wadge`: under AD, the Wadge game is determined for all sets of reals, and the lemma of Wadge holds.
* `DCon.image`, `DCon.sub`: dependent choice passes to images and to nonempty subsets.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 2.
* W. W. Wadge, *Reducibility and determinateness on the Baire space*, 1983.
-/

@[expose] public section

namespace SetModel

universe u

/-! ### Definitions -/

/-- The axiom of determinacy: games on `ω` are determined, where the first player moves at the even numbers. -/
def AD (V : Type u) [L.Structure V] [IsZF V] : Prop := ∀ A : V, A ⊆ Rl V → IsDet omega evs A

variable {V : Type u} [L.Structure V] [IsZF V]

/-- Dependent choice for relations on the set `S`. -/
def DCon (S : V) : Prop := ∀ R x₀ : V, x₀ ∈ S → (∀ x, x ∈ S → ∃ y, y ∈ S ∧ opair x y ∈ R) →
  ∃ f, IsFunc f omega S ∧ app f ∅ = x₀ ∧ ∀ n, n ∈ (omega : V) → opair (app f n) (app f (succ n)) ∈ R

@[defn] protected theorem DP.dcon {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DP fun c => DCon (f c) := by unfold SetModel.DCon; prove_def

/-- The axiom of dependent choice. -/
def DC (V : Type u) [L.Structure V] [IsZF V] : Prop := ∀ S : V, DCon S

/-- The game on `A` is determined, in terms of codes: the first player has a contraction, or the second player a continuous function. -/
def CDet (A : V) : Prop :=
  (∃ d, d ∈ Rl V ∧ IsContr (lam (Rl V) (cf d)) ∧ ∀ y, y ∈ Rl V → jn (cf d y) y ∈ A) ∨
    ∃ d, d ∈ Rl V ∧ IsCts (lam (Rl V) (cf d)) ∧ ∀ x, x ∈ Rl V → jn x (cf d x) ∉ A

@[defn] protected theorem DP.cdet {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DP fun c => CDet (f c) := by unfold SetModel.CDet; prove_def

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.evs : UT fun A (_ : Fin n → A) => (evs : A) := by unfold SetModel.evs; prove_up

@[defnu] protected theorem UP.isDet (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => IsDet (f A c) (g A c) (h A c) := by unfold SetModel.IsDet; prove_up

@[defnu] protected theorem UP.dcon (hf : UT f) : UP fun A c => DCon (f A c) := by unfold SetModel.DCon; prove_up

@[defnu] protected theorem UP.cdet (hf : UT f) : UP fun A c => CDet (f A c) := by unfold SetModel.CDet; prove_up

end Uniform

/-! ### Dependent choice -/

/-- Dependent choice for a definable relation. -/
theorem DCon.exists_seq {S x₀ : V} (h : DCon S) {R : V → V → Prop} (hx₀ : x₀ ∈ S) (hR : ∀ x, x ∈ S → ∃ y, y ∈ S ∧ R x y)
    (hd : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ f, IsFunc f omega S ∧ app f ∅ = x₀ ∧ ∀ n, n ∈ (omega : V) → R (app f n) (app f (succ n)) := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) := fun hf hg => DP.comp₂ hd hf hg
  have hm : ∀ x y, opair x y ∈ sep (prod S S) (fun p => R (pfst p) (psnd p)) ↔ (x ∈ S ∧ y ∈ S) ∧ R x y := fun x y => by
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  obtain ⟨f, hf, h0, h1⟩ := h (sep (prod S S) fun p => R (pfst p) (psnd p)) x₀ hx₀ fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hR x hx
    exact ⟨y, hy, (hm x y).2 ⟨⟨hx, hy⟩, hxy⟩⟩
  exact ⟨f, hf, h0, fun n hn => ((hm _ _).1 (h1 n hn)).2⟩

/-- Dependent choice passes to images. -/
theorem DCon.image {S S' g : V} (h : DCon S) (hg : IsFunc g S S') (hs : ∀ y, y ∈ S' → ∃ x, x ∈ S ∧ app g x = y) : DCon S' := by
  intro R y₀ hy₀ hR
  obtain ⟨x₀, hx₀, rfl⟩ := hs y₀ hy₀
  obtain ⟨f, hf, h0, h1⟩ := h.exists_seq (R := fun x x' => opair (app g x) (app g x') ∈ R) hx₀ fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hR _ (hg.app_mem hx)
    obtain ⟨x', hx', rfl⟩ := hs y hy
    exact ⟨x', hx', hxy⟩
  refine ⟨lam omega fun n => app g (app f n), (isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact hg.app_mem (hf.app_mem hn),
    by rw [app_lam empty_mem_omega, h0], fun n hn => ?_⟩
  rw [app_lam hn, app_lam (succ_mem_omega hn)]; exact h1 n hn

/-- Dependent choice passes to subsets. -/
theorem DCon.sub {S S' : V} (h : DCon S) (hs : S' ⊆ S) : DCon S' := by
  intro R x₀ hx₀ hR
  obtain ⟨f, hf, h0, h1⟩ := h.exists_seq (R := fun x x' => x ∈ S' → x' ∈ S' ∧ opair x x' ∈ R) (hs _ hx₀) fun x _ => by
    by_cases hx : x ∈ S'
    · obtain ⟨y, hy, hxy⟩ := hR x hx
      exact ⟨y, hs y hy, fun _ => ⟨hy, hxy⟩⟩
    · exact ⟨x₀, hs _ hx₀, fun h => (hx h).elim⟩
  have h2 : ∀ n, n ∈ (omega : V) → app f n ∈ S' := fun n hn =>
    omega_induction (P := fun n => app f n ∈ S') (by prove_def) (by rwa [h0]) (fun n hn ih => (h1 n hn ih).1) hn
  exact ⟨f, hf.isFn.isFunc h2, h0, fun n hn => (h1 n hn (h2 n hn)).2⟩

/-! ### Strategies as codes -/

theorem mem_evs_iff {n : V} (hn : n ∈ (omega : V)) : n ∈ (evs : V) ↔ ∃ k, k ∈ (omega : V) ∧ n = dbl k := by rw [mem_evs, and_iff_right hn]

/-- **Winning strategies as codes of functions.** If the first player wins, some contraction `cf d` sends each `y` to moves that win against `y`; if the second player wins, there is a continuous
function of this kind. -/
theorem IsDet.codes {A : V} (h : IsDet omega evs A) : CDet A := by
  rcases h with ⟨σ, hσ, h⟩ | ⟨σ, hσ, h⟩
  · obtain ⟨f, hf, h1⟩ := exists_isContr_of_strategy hσ fun n hn => mem_evs_iff hn
    obtain ⟨d, hd, h2⟩ := exists_code_cts hf.isCts
    refine .inl ⟨d, hd, by rwa [lam_cf_eq hf.isCts h2], fun y hy => ?_⟩
    obtain ⟨w, hw, h3, h4, h5⟩ := h1 y hy
    have h6 : jn (evn w) (odd w) = w := jn_evn_odd (mem_Rl.2 hw)
    rw [show odd w = y from h4, show evn w = app f y from h5] at h6
    rw [h2 y hy, h6]
    exact h w hw h3
  · obtain ⟨f, hf, h1⟩ := exists_isCts_of_strategy isHalf_dbl isHalf_succ_dbl (E := omega \ evs) hσ (fun k hk h => (mem_sdiff.1 h).2 (dbl_mem_evs hk))
      fun n hn h => by
        by_contra hcon
        exact h (mem_sdiff.2 ⟨hn, fun h1 => hcon ((mem_evs_iff hn).1 h1)⟩)
    obtain ⟨d, hd, h2⟩ := exists_code_cts hf
    refine .inr ⟨d, hd, by rwa [lam_cf_eq hf h2], fun x hx => ?_⟩
    obtain ⟨w, hw, h3, h4, h5⟩ := h1 x hx
    have h6 : jn (evn w) (odd w) = w := jn_evn_odd (mem_Rl.2 hw)
    rw [show evn w = x from h4, show odd w = app f x from h5] at h6
    rw [h2 x hx, h6]
    exact (mem_sdiff.1 (h w hw h3)).2

/-! ### Consequences of determinacy -/

theorem AD.codes (h : AD V) {A : V} (hA : A ⊆ Rl V) : CDet A := (h A hA).codes

/-- The first digit of a value of a contraction does not depend on the argument. -/
theorem IsContr.tg_eq {f x y : V} (hf : IsContr f) (hx : x ∈ Rl V) (hy : y ∈ Rl V) : tg (app f x) = tg (app f y) :=
  app_eq_of_rst (hf.1.app_mem hy) (hf.1.app_mem hx) empty_mem_omega (hf.2 x y ∅ hx hy empty_mem_omega (by rw [rst_empty, rst_empty]))

/-- **Countable choice for reals** follows from AD. -/
theorem AD.exists_seq (h : AD V) {P : V → V → Prop} (hP : ∀ n, n ∈ (omega : V) → ∃ x, x ∈ Rl V ∧ P n x)
    (hd : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) : ∃ f, IsFunc f omega (Rl V) ∧ ∀ n, n ∈ (omega : V) → P n (app f n) := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hd hf hg
  have hm : ∀ w, w ∈ sep (Rl V) (fun w => ¬ P (tg (evn w)) (odd w)) ↔ w ∈ Rl V ∧ ¬ P (tg (evn w)) (odd w) := fun w => mem_sep
  rcases h.codes (A := sep (Rl V) fun w => ¬ P (tg (evn w)) (odd w)) fun w hw => ((hm w).1 hw).1 with ⟨d, hd, h1, h2⟩ | ⟨d, hd, -, h2⟩
  · have h0 : cstR ∅ ∈ Rl V := cstR_mem empty_mem_omega
    obtain ⟨y, hy, h3⟩ := hP _ (tg_mem (cf_mem hd h0))
    have h4 := h1.tg_eq h0 hy
    rw [app_lam h0, app_lam hy] at h4
    refine (((hm _).1 (h2 y hy)).2 ?_).elim
    rwa [evn_jn (cf_mem hd hy) hy, odd_jn (cf_mem hd hy) hy, ← h4]
  · refine ⟨lam omega fun n => cf d (cstR n), (isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact cf_mem hd (cstR_mem hn), fun n hn => ?_⟩
    have h3 := cstR_mem hn
    have h4 := cf_mem hd h3
    rw [app_lam hn]
    by_contra hcon
    refine h2 _ h3 ((hm _).2 ⟨jn_mem h3 h4, ?_⟩)
    rwa [evn_jn h3 h4, odd_jn h3 h4, tg, app_cstR empty_mem_omega]

/-- **The Wadge game** for two sets of reals is determined under AD: the second player has a continuous function, or the first player a contraction. -/
theorem AD.wadge_game (h : AD V) {A : V} (hA : A ⊆ Rl V) (B : V) :
    (∃ f, IsCts f ∧ A = SetModel.pre (Rl V) f B) ∨ ∃ f, IsContr f ∧ ∀ y, y ∈ Rl V → (y ∈ B ↔ app f y ∉ A) := by
  have hm : ∀ {x y}, x ∈ Rl V → y ∈ Rl V → (jn x y ∈ sep (Rl V) (fun w => ¬ (evn w ∈ A ↔ odd w ∈ B)) ↔ ¬ (x ∈ A ↔ y ∈ B)) := fun hx hy => by
    rw [mem_sep, and_iff_right (jn_mem hx hy), evn_jn hx hy, odd_jn hx hy]
  rcases h.codes (A := sep (Rl V) fun w => ¬ (evn w ∈ A ↔ odd w ∈ B)) (fun w hw => ((mem_sep).1 hw).1) with ⟨d, hd, h1, h2⟩ | ⟨d, hd, h1, h2⟩
  · refine .inr ⟨_, h1, fun y hy => ?_⟩
    have h3 := (hm (cf_mem hd hy) hy).1 (h2 y hy)
    rw [app_lam hy]
    tauto
  · refine .inl ⟨_, h1, SetModel.ext fun x => ?_⟩
    have key : ∀ x, x ∈ Rl V → (x ∈ A ↔ cf d x ∈ B) := fun x hx => not_not.1 fun h3 => h2 x hx ((hm hx (cf_mem hd hx)).2 h3)
    rw [mem_pre]
    constructor
    · intro hx
      exact ⟨hA x hx, by rw [app_lam (hA x hx)]; exact (key x (hA x hx)).1 hx⟩
    · rintro ⟨hx, h3⟩
      rw [app_lam hx] at h3
      exact (key x hx).2 h3

/-- **The Wadge lemma** under AD: a set of reals `A` is a continuous preimage of `B`, or `B` is a continuous preimage of the complement of `A`. -/
theorem AD.wadge (h : AD V) {A B : V} (hA : A ⊆ Rl V) (hB : B ⊆ Rl V) :
    (∃ f, IsCts f ∧ A = SetModel.pre (Rl V) f B) ∨ ∃ f, IsCts f ∧ B = SetModel.pre (Rl V) f (Rl V \ A) := by
  refine (h.wadge_game hA B).imp_right fun ⟨f, hf, h1⟩ => ⟨f, hf.isCts, SetModel.ext fun y => ?_⟩
  rw [mem_pre, mem_sdiff]
  exact ⟨fun hy => ⟨hB y hy, hf.1.app_mem (hB y hy), (h1 y (hB y hy)).1 hy⟩, fun hy => (h1 y hy.1).2 hy.2.2⟩

end SetModel
