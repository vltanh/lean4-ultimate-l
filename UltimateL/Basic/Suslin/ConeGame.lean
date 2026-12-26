module

public import UltimateL.Basic.Suslin.OrdinalDeterminacy
public import UltimateL.Basic.Determinacy.KunenMeasures

/-!
# A game on the ultrapower by the cone measure

Let `ρ` be a set of tags, and for `x ∈ ℝ` and `α ∈ ρ` let `app D (opair x α)` be a countable nonempty set of elements of the ordinal `κ`, which depends only on the degree of `x`. The set `𝒰` of
moves consists of the pairs `⟨α, app c f⟩`, where `f` is a function in `Fnd κ` with `f(x) ∈ app D (opair x α)` on a cone, and `app c f` is its ordinal in the ultrapower of `κ`. The players
build a sequence in `𝒰`.

A *position over `x`* is a finite sequence of pairs `⟨p, u⟩` with `p ∈ 𝒰` and `u ∈ κ`. Let `M` be a set of pairs `⟨x, q⟩`, `q` a position over `x`, that depends only on the degree of `x`,
such that `⟨x, ⟨⟨pᵢ, fᵢ(x)⟩ : i < k⟩⟩ ∈ M` on a cone if `pᵢ = ⟨αᵢ, app c fᵢ⟩` for all `i < k`.

* `IsConeSys.not_wins_second`: suppose that `⟨pᵢ : i ∈ ω⟩` belongs to the payoff set `A` whenever there are a real `x` and a sequence `⟨uᵢ⟩` such that `⟨x, ⟨⟨pᵢ, uᵢ⟩ : i < k⟩⟩ ∈ M` for all `k`, and
  such that for each tag `α` that occurs every element of `app D (opair x α)` occurs as a `uᵢ` with this tag. Then the second player has no winning strategy in the game on `A`.
* `asP κ c U T`: the finite sequences of moves for which a relation `T` between reals and positions holds in the ultrapower. The set `mtP κ c U T` of the positions at `x` for which `T` holds at
  `x` if and only if it holds in the ultrapower has the properties of `M` (`AD.cn_mtP`, `mtP_congr`). `asR (asP κ c U T) p` is the real that lists for which initial segments of `p` the relation
  holds; it depends continuously on `p` (`isCtsM_asR`).
* `DCon.exists_run`: dependent choice for finite sequences that are extended one term at a time.

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 11.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Runs -/

/-- **Dependent choice for finite sequences.** If each finite sequence `s` with `P s` has an extension by one term `z` with `P (snoc s z)` and `R s z`, then there is an infinite sequence whose
initial segments have the property `P`, and each of whose terms is in the relation `R` with the initial segment before it. -/
theorem DCon.exists_run {Z : V} (hD : DCon (FinSeq Z)) {P : V → Prop} {R : V → V → Prop} (h0 : P ∅) (h : ∀ s, s ∈ FinSeq Z → P s → ∃ z, z ∈ Z ∧ P (snoc s z) ∧ R s z)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ w, IsFunc w omega Z ∧ ∀ k, k ∈ (omega : V) → P (rst w k) ∧ R (rst w k) (app w k) := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => hP.subst (t := fun _ => _) fun _ => hf
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) := fun hf hg => DP.comp₂ hR hf hg
  have hS : ∀ s, s ∈ sep (FinSeq Z) P ↔ s ∈ FinSeq Z ∧ P s := fun s => mem_sep hP
  obtain ⟨f, hf, hf0, hf1⟩ := (hD.sub (S' := sep (FinSeq Z) P) fun s hs => ((hS s).1 hs).1).exists_seq (R := fun s t => ∃ z, z ∈ Z ∧ t = snoc s z ∧ R s z)
    ((hS ∅).2 ⟨empty_mem_FinSeq Z, h0⟩) fun s hs => by
      obtain ⟨hs, hPs⟩ := (hS s).1 hs
      obtain ⟨z, hz, h1, h2⟩ := h s hs hPs
      exact ⟨_, (hS _).2 ⟨snoc_mem_FinSeq hs hz, h1⟩, z, hz, rfl, h2⟩
  have hfm := fun k hk => (hS _).1 (hf.app_mem (a := k) hk)
  have hd : ∀ k, k ∈ (omega : V) → dom (app f k) = k := fun k hk => by
    refine omega_induction (P := fun k => dom (app f k) = k) (by prove_def) (by rw [hf0, dom_empty]) (fun k hk ih => ?_) hk
    obtain ⟨z, hz, h1, -⟩ := hf1 k hk
    rw [h1, dom_snoc (hfm k hk).1 hz, ih]
  obtain ⟨w, hw, hw1, -⟩ := exists_glue (c := f) (Y := Z) fun k hk => by
    obtain ⟨h1, h2⟩ := mem_FinSeq_dom (hfm k hk).1
    obtain ⟨z, hz, h3, -⟩ := hf1 k hk
    exact ⟨h1, h2, by rw [h3, dom_snoc (hfm k hk).1 hz], by rw [h3, h2.rst_snoc hz]⟩
  have hw2 : ∀ k, k ∈ (omega : V) → rst w k = app f k := fun k hk => by
    have h1 := hw1 k hk
    rw [hd k hk] at h1; exact h1.symm
  refine ⟨w, hw, fun k hk => ⟨by rw [hw2 k hk]; exact (hfm k hk).2, ?_⟩⟩
  obtain ⟨z, hz, h1, h2⟩ := hf1 k hk
  have h3 := hw.snoc_rst hk
  rw [hw2 k hk, hw2 _ (succ_mem_omega hk), h1] at h3
  have h4 := (mem_FinSeq_dom (hfm k hk).1).2
  have h5 : app w k = z := by
    have h6 := congrArg (fun s => app s (dom (app f k))) h3
    simpa only [app_snoc_last h4 hz, app_snoc_last h4 (hw.app_mem hk)] using h6
  rwa [hw2 k hk, h5]

/-! ### Degrees -/

/-- The degree of the real `x`: the set of the reals `y` such that `x` and `y` are computed from each other. -/
noncomputable def dgC (x : V) : V := sep (Rl V) fun y => Dg x y ∧ Dg y x

@[defn] protected theorem DT.dgC {f : (Fin n → V) → V} (hf : DT f) : DT fun c => dgC (f c) := by unfold SetModel.dgC; prove_def

variable {x y : V}

theorem dgC_congr (h : Dg x y) (h' : Dg y x) : dgC x = dgC y := SetModel.ext fun z => by
  rw [dgC, dgC, mem_sep, mem_sep]
  exact and_congr_right fun _ => ⟨fun h1 => ⟨h'.trans h1.1, h1.2.trans h⟩, fun h1 => ⟨h.trans h1.1, h1.2.trans h'⟩⟩

theorem dg_of_dgC_eq (hy : y ∈ Rl V) (h : dgC x = dgC y) : Dg x y ∧ Dg y x := by
  have h1 : y ∈ dgC y := (mem_sep).2 ⟨hy, Dg.refl y, Dg.refl y⟩
  rw [← h] at h1
  exact ((mem_sep).1 h1).2

/-! ### Positions -/

/-- The sequence of the pairs `⟨pᵢ, fᵢ(x)⟩`, for a sequence `s` of pairs `⟨pᵢ, fᵢ⟩`. -/
noncomputable def evP (s x : V) : V := lam (dom s) fun i => opair (pfst (app s i)) (app (psnd (app s i)) x)

@[defn] protected theorem DT.evP {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => evP (f c) (g c) := by unfold SetModel.evP; prove_def

/-- The functions in the sequence `s` of pairs `⟨⟨αᵢ, ξᵢ⟩, fᵢ⟩` have the ordinals `ξᵢ` in the ultrapower. -/
def IsRepP (c s : V) : Prop := ∀ i, i ∈ dom s → app c (psnd (app s i)) = psnd (pfst (app s i))

@[defn] protected theorem DP.isRepP {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsRepP (f c) (g c) := by unfold SetModel.IsRepP; prove_def

open Classical in
/-- The tag of the `i`-th term of the sequence `s` of pairs `⟨⟨α, ξ⟩, u⟩`; the tag `α₀` if there is no such term. -/
noncomputable def tgP (α₀ s i : V) : V := if i ∈ dom s then pfst (pfst (app s i)) else α₀

open Classical in
@[defn] protected theorem DT.tgP {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => tgP (f c) (g c) (h c) := by unfold SetModel.tgP; prove_def

section Pos

variable {U κ s w x a f c d α₀ : V}

theorem dom_evP (s x : V) : dom (evP s x) = dom s := (isFn_lam _).dom_eq

theorem app_evP {i : V} (hi : i ∈ dom s) : app (evP s x) i = opair (pfst (app s i)) (app (psnd (app s i)) x) := app_lam hi

theorem isFunc_evP (hs : IsFunc s d (prod U (Fnd κ))) (hx : x ∈ Rl V) : IsFunc (evP s x) d (prod U κ) := by
  have h : IsFn (evP s x) (dom s) := isFn_lam _
  rw [hs.dom_eq] at h
  refine h.isFunc fun i hi => ?_
  obtain ⟨a, f, ha, hf, h1⟩ := mem_prod.1 (hs.app_mem hi)
  rw [app_evP (hs.dom_eq.symm ▸ hi), h1, pfst_opair, psnd_opair]
  exact opair_mem_prod.2 ⟨ha, (mem_Fnd.1 hf).1.app_mem hx⟩

theorem evP_mem (hs : s ∈ FinSeq (prod U (Fnd κ))) (hx : x ∈ Rl V) : evP s x ∈ FinSeq (prod U κ) :=
  let ⟨h1, h2⟩ := mem_FinSeq_dom hs; mem_FinSeq.2 ⟨_, h1, isFunc_evP h2 hx⟩

theorem rst_evP (hs : IsFunc s d (prod U (Fnd κ))) (hx : x ∈ Rl V) {m : V} (hm : m ⊆ d) : rst (evP s x) m = evP (rst s m) x :=
  ((isFunc_evP hs hx).rst hm).ext (isFunc_evP (hs.rst hm) hx) fun i hi => by
    rw [(isFunc_evP hs hx).app_rst hm hi, app_evP (hs.dom_eq.symm ▸ hm i hi), app_evP ((hs.rst hm).dom_eq.symm ▸ hi), hs.app_rst hm hi]

theorem evP_empty (x : V) : evP ∅ x = ∅ := eq_empty_iff.2 fun z hz => by
  obtain ⟨i, hi, -⟩ := (mem_lam).1 hz
  rw [dom_empty] at hi; exact notMem_empty _ hi

theorem evP_snoc (hs : s ∈ FinSeq (prod U (Fnd κ))) (ha : a ∈ U) (hf : f ∈ Fnd κ) (hx : x ∈ Rl V) : evP (snoc s (opair a f)) x = snoc (evP s x) (opair a (app f x)) := by
  have hz : opair a f ∈ prod U (Fnd κ) := opair_mem_prod.2 ⟨ha, hf⟩
  obtain ⟨-, h2⟩ := mem_FinSeq_dom hs
  have h3 := isFunc_snoc h2 hz
  have h4 : opair a (app f x) ∈ prod U κ := opair_mem_prod.2 ⟨ha, (mem_Fnd.1 hf).1.app_mem hx⟩
  have h5 := isFunc_evP h2 hx
  refine (isFunc_evP h3 hx).ext (isFunc_snoc h5 h4) fun i hi => ?_
  rw [app_evP (h3.dom_eq.symm ▸ hi)]
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc_of_mem h2 hz hi, app_snoc_of_mem h5 h4 hi, app_evP hi]
  · rw [app_snoc_last h2 hz, app_snoc_last h5 h4, pfst_opair, psnd_opair]

theorem fsq_evP (hs : IsFunc s d (prod U (Fnd κ))) (hx : x ∈ Rl V) : fsq (evP s x) = fsq s :=
  (isFunc_fsq (isFunc_evP hs hx)).ext (isFunc_fsq hs) fun i hi => by
    rw [app_fsq (isFunc_evP hs hx) hi, app_fsq hs hi, app_evP (hs.dom_eq.symm ▸ hi), pfst_opair]

theorem evP_congr {y : V} (hs : IsFunc s d (prod U (Fnd κ))) (hx : x ∈ Rl V) (hy : y ∈ Rl V) (h : Dg x y) (h' : Dg y x) : evP s x = evP s y :=
  (isFunc_evP hs hx).ext (isFunc_evP hs hy) fun i hi => by
    have hi' : i ∈ dom s := hs.dom_eq.symm ▸ hi
    obtain ⟨a, f, ha, hf, h1⟩ := mem_prod.1 (hs.app_mem hi)
    rw [app_evP hi', app_evP hi', h1, psnd_opair, (mem_Fnd.1 hf).2 x hx y hy h h']

theorem IsRepP.snoc (h : IsRepP c s) (hs : s ∈ FinSeq (prod U (Fnd κ))) (ha : a ∈ U) (hf : f ∈ Fnd κ) (h1 : app c f = psnd a) : IsRepP c (SetModel.snoc s (opair a f)) := fun i hi => by
  have hz : opair a f ∈ prod U (Fnd κ) := opair_mem_prod.2 ⟨ha, hf⟩
  obtain ⟨-, h2⟩ := mem_FinSeq_dom hs
  rw [dom_snoc hs hz] at hi
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc_of_mem h2 hz hi]; exact h i hi
  · rw [app_snoc_last h2 hz, pfst_opair, psnd_opair, h1]

theorem tgP_evP (α₀ s x i : V) : tgP α₀ (evP s x) i = tgP α₀ s i := by
  classical
  unfold tgP
  rw [dom_evP]
  by_cases h : i ∈ dom s
  · rw [ite_eq_left h, ite_eq_left h, app_evP h, pfst_opair]
  · rw [ite_eq_right h, ite_eq_right h]

theorem tgP_of_mem {i : V} (hi : i ∈ dom s) : tgP α₀ s i = pfst (pfst (app s i)) := by classical exact ite_eq_left hi

end Pos

/-! ### The losing positions -/

/-- The ultrapower data of the game: `U` is the set of the moves for the tags in `ρ` and the countable sets `app D (opair x α)`, and `M` is the set of the positions that are allowed. -/
structure IsConeSys (κ c ρ U D M : V) : Prop where
  ord : IsOrd κ
  rkf : IsUltRk κ c
  tag : ∃ α, α ∈ ρ
  mem_U : ∀ p, p ∈ U ↔ ∃ α f, (α ∈ ρ ∧ f ∈ Fnd κ ∧ Cn Dg fun x => app f x ∈ app D (opair x α)) ∧ p = opair α (app c f)
  sub : ∀ x α, x ∈ Rl V → α ∈ ρ → app D (opair x α) ⊆ κ
  ctb : ∀ x α, x ∈ Rl V → α ∈ ρ → app D (opair x α) ≼ᶜ omega
  ne : ∀ x α, x ∈ Rl V → α ∈ ρ → ∃ u, u ∈ app D (opair x α)
  invD : ∀ x y α, x ∈ Rl V → y ∈ Rl V → Dg x y → Dg y x → α ∈ ρ → app D (opair x α) = app D (opair y α)
  invM : ∀ x y q, x ∈ Rl V → y ∈ Rl V → Dg x y → Dg y x → opair x q ∈ M → opair y q ∈ M
  rep : ∀ s, s ∈ FinSeq (prod U (Fnd κ)) → IsRepP c s → Cn Dg fun x => opair x (evP s x) ∈ M

/-- Every allowed position after `q` in which the next pair has the tag `α` and the second component `u` belongs to `X`. -/
def ChP (U M x q α u X : V) : Prop := ∀ ξ, opair α ξ ∈ U → opair x (snoc q (opair (opair α ξ) u)) ∈ M → opair (dgC x) (snoc q (opair (opair α ξ) u)) ∈ X

/-- Every allowed position after `q` in which the next move is the answer of `σ` belongs to `X`. -/
def RsP (κ M σ x q X : V) : Prop := ∀ u, u ∈ κ → opair x (snoc q (opair (app σ (fsq q)) u)) ∈ M → opair (dgC x) (snoc q (opair (app σ (fsq q)) u)) ∈ X

/-- One step of the definition of the set of the lost positions: at an even length some challenge leads to `X`, at an odd length the answer of `σ` does. -/
def LsP (κ α₀ U D M σ z X : V) : Prop := ∃ x q, x ∈ Rl V ∧ z = opair (dgC x) q ∧
  ((dom q ∈ (evs : V) ∧ ∃ i, i ∈ (omega : V) ∧ ∃ u, u ∈ app D (opair x (tgP α₀ q i)) ∧ ChP U M x q (tgP α₀ q i) u X) ∨ (dom q ∉ (evs : V) ∧ RsP κ M σ x q X))

@[defn] protected theorem DP.chP {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => ChP (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.ChP; prove_def

@[defn] protected theorem DP.rsP {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => RsP (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.RsP; prove_def

@[defn] protected theorem DP.lsP {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇)
    (h₈ : DT f₈) : DP fun c => LsP (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by unfold SetModel.LsP; prove_def

section Game

variable {κ c ρ U D M A σ α₀ : V}

theorem LsP.mono {z X Y : V} (hXY : X ⊆ Y) (h : LsP κ α₀ U D M σ z X) : LsP κ α₀ U D M σ z Y := by
  obtain ⟨x, q, hx, hz, h⟩ := h
  refine ⟨x, q, hx, hz, h.imp (fun ⟨h1, i, hi, u, hu, h2⟩ => ⟨h1, i, hi, u, hu, fun ξ h3 h4 => hXY _ (h2 ξ h3 h4)⟩) fun ⟨h1, h2⟩ => ⟨h1, fun u hu h3 => hXY _ (h2 u hu h3)⟩⟩

variable (hS : IsConeSys κ c ρ U D M) (hα₀ : α₀ ∈ ρ)

include hS

theorem IsConeSys.tag_mem {p : V} (hp : p ∈ U) : pfst p ∈ ρ ∧ p = opair (pfst p) (psnd p) := by
  obtain ⟨α, f, ⟨hα, -⟩, rfl⟩ := (hS.mem_U p).1 hp
  rw [pfst_opair, psnd_opair]; exact ⟨hα, rfl⟩

theorem IsConeSys.chP_congr {x y q α u X : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (h : Dg x y) (h' : Dg y x) (h1 : ChP U M x q α u X) : ChP U M y q α u X := fun ξ h2 h3 => by
  rw [← dgC_congr h h']; exact h1 ξ h2 (hS.invM y x _ hy hx h' h h3)

theorem IsConeSys.rsP_congr {x y q X : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (h : Dg x y) (h' : Dg y x) (h1 : RsP κ M σ x q X) : RsP κ M σ y q X := fun u h2 h3 => by
  rw [← dgC_congr h h']; exact h1 u h2 (hS.invM y x _ hy hx h' h h3)

include hα₀

theorem IsConeSys.tgP_mem {B q : V} (hq : q ∈ FinSeq (prod U B)) (i : V) : tgP α₀ q i ∈ ρ := by
  by_cases hi : i ∈ dom q
  · obtain ⟨a, f, ha, -, h1⟩ := mem_prod.1 ((mem_FinSeq_dom hq).2.app_mem hi)
    rw [tgP_of_mem hi, h1, pfst_opair]; exact (hS.tag_mem ha).1
  · classical
    rw [show tgP α₀ q i = α₀ from ite_eq_right hi]; exact hα₀

theorem IsConeSys.lsP_iff {x q X : V} (hx : x ∈ Rl V) (hq : q ∈ FinSeq (prod U κ)) : LsP κ α₀ U D M σ (opair (dgC x) q) X ↔
    (dom q ∈ (evs : V) ∧ ∃ i, i ∈ (omega : V) ∧ ∃ u, u ∈ app D (opair x (tgP α₀ q i)) ∧ ChP U M x q (tgP α₀ q i) u X) ∨ (dom q ∉ (evs : V) ∧ RsP κ M σ x q X) := by
  refine ⟨fun ⟨y, q', hy, hz, h⟩ => ?_, fun h => ⟨x, q, hx, rfl, h⟩⟩
  obtain ⟨h1, rfl⟩ := opair_inj.1 hz
  obtain ⟨h2, h3⟩ := dg_of_dgC_eq hy h1
  refine h.imp (fun ⟨h4, i, hi, u, hu, h5⟩ => ⟨h4, i, hi, u, ?_, hS.chP_congr hy hx h3 h2 h5⟩) fun ⟨h4, h5⟩ => ⟨h4, hS.rsP_congr hy hx h3 h2 h5⟩
  rwa [hS.invD x y _ hx hy h2 h3 (hS.tgP_mem hα₀ hq i)]

omit hS hα₀ in
/-- The set of the lost positions, with ranks. -/
theorem exists_lostP (κ α₀ U D M σ : V) : ∃ W r : V, ∀ x q, x ∈ Rl V → q ∈ FinSeq (prod U κ) →
    (opair (dgC x) q ∈ W → LsP κ α₀ U D M σ (opair (dgC x) q) (sep W fun z => app r z ∈ app r (opair (dgC x) q))) ∧ (LsP κ α₀ U D M σ (opair (dgC x) q) W → opair (dgC x) q ∈ W) := by
  obtain ⟨W, r, -, h1, h2⟩ := exists_inductive_set (prod (repl (Rl V) dgC) (FinSeq (prod U κ))) (Φ := fun z X => LsP κ α₀ U D M σ z X) (by prove_def) fun _ _ _ hXY h => h.mono hXY
  exact ⟨W, r, fun x q hx hq => ⟨fun h => (h1 _ h).2, h2 _ (opair_mem_prod.2 ⟨mem_repl_of_mem hx, hq⟩)⟩⟩

omit hα₀ in
/-- **Choice of a move.** If on a cone some `u ∈ app D (opair x α)` has the property `Q x u`, which depends only on the degree of `x`, then such elements are the values of a function in `Fnd κ`,
and the function gives a move with the tag `α`. -/
theorem IsConeSys.exists_choice {α : V} (hα : α ∈ ρ) {Q : V → V → Prop} (hQi : ∀ x y u, x ∈ Rl V → y ∈ Rl V → Dg x y → Dg y x → Q x u → Q y u)
    (h : Cn Dg fun x => ∃ u, u ∈ app D (opair x α) ∧ Q x u) (hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by prove_def) :
    ∃ f, f ∈ Fnd κ ∧ opair α (app c f) ∈ U ∧ Cn Dg fun x => app f x ∈ app D (opair x α) ∧ Q x (app f x) := by
  have hQ' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  let Q' : V → V → Prop := fun x u => u ∈ app D (opair x α) ∧ Q x u
  have hQ'd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q' (f c) (g c) := fun hf hg => by prove_def
  have hQ'i : ∀ x y u, x ∈ Rl V → y ∈ Rl V → Dg x y → Dg y x → (Q' x u ↔ Q' y u) := fun x y u hx hy h2 h3 =>
    and_congr (by rw [hS.invD x y _ hx hy h2 h3 hα]) ⟨hQi x y u hx hy h2 h3, hQi y x u hy hx h3 h2⟩
  let f : V := lam (Rl V) fun x => lst fun u => Q' x u
  have hfa : ∀ x, x ∈ Rl V → app f x = lst fun u => Q' x u := fun x hx => app_lam hx
  have hfs : ∀ x, x ∈ Rl V → (∃ u, Q' x u) → Q' x (app f x) := fun x hx ⟨u, hu⟩ => by
    rw [hfa x hx]
    exact (lst_spec (P := fun u => Q' x u) (hS.ord.mem (hS.sub x α hx hα u hu.1)) hu).2.1
  have hf : f ∈ Fnd κ := by
    refine mem_Fnd.2 ⟨(isFn_lam _).isFunc fun x hx => ?_, fun x hx y hy h4 h5 => by rw [hfa x hx, hfa y hy]; simp only [hQ'i x y _ hx hy h4 h5]⟩
    by_cases h4 : ∃ u, Q' x u
    · exact hS.sub x α hx hα _ (hfs x hx h4).1
    · obtain ⟨u, hu⟩ := hS.ne x α hx hα
      change app f x ∈ κ
      rw [hfa x hx, show (lst fun u => Q' x u) = ∅ from ((lst_eq_iff).2 (.inr ⟨fun β hβ => h4 ⟨β, hβ.2.1⟩, rfl⟩)).symm]
      exact (isOrd_empty.mem_or_subset hS.ord).resolve_right fun h5 => notMem_empty u (h5 u (hS.sub x α hx hα u hu))
  have h1 : Cn Dg fun x => Q' x (app f x) := h.mono fun x hx h4 => hfs x hx h4
  exact ⟨f, hf, (hS.mem_U _).2 ⟨α, f, ⟨hα, hf, h1.mono fun x _ h4 => h4.1⟩, rfl⟩, h1⟩

/-- One step of the construction of a descending sequence of lost positions. -/
theorem IsConeSys.exists_descend (h : AD V) {W r s : V} (hσ : IsFunc σ (FinSeq U) U)
    (hW : ∀ x q, x ∈ Rl V → q ∈ FinSeq (prod U κ) → opair (dgC x) q ∈ W → LsP κ α₀ U D M σ (opair (dgC x) q) (sep W fun z => app r z ∈ app r (opair (dgC x) q)))
    (hs : s ∈ FinSeq (prod U (Fnd κ))) (hsr : IsRepP c s) (hsW : Cn Dg fun x => opair (dgC x) (evP s x) ∈ W) :
    ∃ z, z ∈ prod U (Fnd κ) ∧ IsRepP c (snoc s z) ∧ Cn Dg fun x => opair (dgC x) (evP (snoc s z) x) ∈ W ∧
      app r (opair (dgC x) (evP (snoc s z) x)) ∈ app r (opair (dgC x) (evP s x)) := by
  have hdg := isDegree_Dg (V := V)
  obtain ⟨hdo, hsf⟩ := mem_FinSeq_dom hs
  have hfs : fsq s ∈ FinSeq U := mem_FinSeq.2 ⟨_, hdo, isFunc_fsq hsf⟩
  let X : V → V := fun x => sep W fun z => app r z ∈ app r (opair (dgC x) (evP s x))
  have hX : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => X (f c) := fun hf => by prove_def
  have hXm : ∀ x z, z ∈ X x ↔ z ∈ W ∧ app r z ∈ app r (opair (dgC x) (evP s x)) := fun x z => mem_sep
  have hXi : ∀ x y, x ∈ Rl V → y ∈ Rl V → Dg x y → Dg y x → X x = X y := fun x y hx hy h1 h2 => by simp only [X, evP_congr hsf hx hy h1 h2, dgC_congr h1 h2]
  have hstep : Cn Dg fun x => (dom s ∈ (evs : V) ∧ ∃ i, i ∈ (omega : V) ∧ ∃ u, u ∈ app D (opair x (tgP α₀ s i)) ∧ ChP U M x (evP s x) (tgP α₀ s i) u (X x)) ∨
      (dom s ∉ (evs : V) ∧ RsP κ M σ x (evP s x) (X x)) := hsW.mono fun x hx h1 => by
    have h2 := (hS.lsP_iff hα₀ hx (evP_mem hs hx)).1 (hW x _ hx (evP_mem hs hx) h1)
    simpa only [dom_evP, tgP_evP] using h2
  -- it is enough to find a move and a function that represents it
  have key : ∀ a f, a ∈ U → f ∈ Fnd κ → app c f = psnd a →
      (Cn Dg fun x => opair x (snoc (evP s x) (opair a (app f x))) ∈ M → opair (dgC x) (snoc (evP s x) (opair a (app f x))) ∈ X x) →
        ∃ z, z ∈ prod U (Fnd κ) ∧ IsRepP c (snoc s z) ∧ Cn Dg fun x => opair (dgC x) (evP (snoc s z) x) ∈ W ∧
          app r (opair (dgC x) (evP (snoc s z) x)) ∈ app r (opair (dgC x) (evP s x)) := fun a f ha hf h1 h2 => by
    have hz : opair a f ∈ prod U (Fnd κ) := opair_mem_prod.2 ⟨ha, hf⟩
    have h3 := hsr.snoc hs ha hf h1
    refine ⟨_, hz, h3, ((hS.rep _ (snoc_mem_FinSeq hs hz) h3).and hdg h2).mono fun x hx ⟨h4, h5⟩ => ?_⟩
    rw [evP_snoc hs ha hf hx] at h4 ⊢
    exact (hXm _ _).1 (h5 h4)
  by_cases hd : dom s ∈ (evs : V)
  · have h1 : Cn Dg fun x => ∃ i, i ∈ (omega : V) ∧ ∃ u, u ∈ app D (opair x (tgP α₀ s i)) ∧ ChP U M x (evP s x) (tgP α₀ s i) u (X x) :=
      hstep.mono fun x _ h1 => (h1.resolve_right fun h2 => h2.1 hd).2
    -- the least challenge depends only on the degree, and its tag is constant on a cone
    let Q : V → V → V → Prop := fun x i u => u ∈ app D (opair x (tgP α₀ s i)) ∧ ChP U M x (evP s x) (tgP α₀ s i) u (X x)
    have hQi : ∀ x y i u, x ∈ Rl V → y ∈ Rl V → Dg x y → Dg y x → (Q x i u ↔ Q y i u) := fun x y i u hx hy h2 h3 => by
      have e1 := hS.invD x y _ hx hy h2 h3 (hS.tgP_mem hα₀ hs i)
      have e2 := evP_congr hsf hx hy h2 h3
      have e3 := hXi x y hx hy h2 h3
      constructor
      · rintro ⟨h4, h5⟩; exact ⟨e1 ▸ h4, by rw [← e2, ← e3]; exact hS.chP_congr hx hy h2 h3 h5⟩
      · rintro ⟨h4, h5⟩; exact ⟨e1 ▸ h4, by rw [e2, e3]; exact hS.chP_congr hy hx h3 h2 h5⟩
    obtain ⟨i, hi, h2⟩ := h.cn_const_omega hdg (F := fun x => lst fun i => i ∈ (omega : V) ∧ ∃ u, Q x i u) (h1.mono fun x _ ⟨i, hi, u, hu⟩ =>
      (lst_spec (P := fun i => i ∈ (omega : V) ∧ ∃ u, Q x i u) (isOrd_of_mem_omega hi) ⟨hi, u, hu⟩).2.1.1) fun x y hx hy h2 h3 => by simp only [hQi x y _ _ hx hy h2 h3]
    let α : V := tgP α₀ s i
    have hα : α ∈ ρ := hS.tgP_mem hα₀ hs i
    have h3 : Cn Dg fun x => ∃ u, Q x i u := (h1.and hdg h2).mono fun x _ ⟨⟨j, hj, u, hu⟩, h3⟩ =>
      h3 ▸ (lst_spec (P := fun i => i ∈ (omega : V) ∧ ∃ u, Q x i u) (isOrd_of_mem_omega hj) ⟨hj, u, hu⟩).2.1.2
    obtain ⟨f, hf, hU, h4⟩ := hS.exists_choice hα (Q := fun x u => ChP U M x (evP s x) α u (X x)) (fun x y u hx hy h4 h5 h6 => by
      rw [← evP_congr hsf hx hy h4 h5, ← hXi x y hx hy h4 h5]; exact hS.chP_congr hx hy h4 h5 h6) h3
    exact key _ f hU hf (psnd_opair _ _).symm (h4.mono fun x _ h4 => h4.2 _ hU)
  · have h1 : app σ (fsq s) ∈ U := hσ.app_mem hfs
    obtain ⟨α, f, ⟨hα, hf, h2⟩, h3⟩ := (hS.mem_U _).1 h1
    refine key _ f h1 hf (by rw [h3, psnd_opair]) (hstep.mono fun x hx h4 => ?_)
    have h5 := (h4.resolve_left fun h2 => hd h2.1).2 (app f x) ((mem_Fnd.1 hf).1.app_mem hx)
    rwa [fsq_evP hsf hx] at h5

/-- The empty position is not lost at some real at which it is allowed. -/
theorem IsConeSys.exists_not_lost (h : AD V) (hDC : DC V) {W r : V} (hσ : IsFunc σ (FinSeq U) U)
    (hW : ∀ x q, x ∈ Rl V → q ∈ FinSeq (prod U κ) → opair (dgC x) q ∈ W → LsP κ α₀ U D M σ (opair (dgC x) q) (sep W fun z => app r z ∈ app r (opair (dgC x) q))) :
    ∃ x, x ∈ Rl V ∧ opair x ∅ ∈ M ∧ opair (dgC x) ∅ ∉ W := by
  have hdg := isDegree_Dg (V := V)
  by_contra hcon
  push Not at hcon
  have he : IsRepP c (∅ : V) := fun i hi => by rw [dom_empty] at hi; exact (notMem_empty _ hi).elim
  obtain ⟨w, hw, h1⟩ := (hDC (FinSeq (prod U (Fnd κ)))).exists_run (P := fun s => IsRepP c s ∧ Cn Dg fun x => opair (dgC x) (evP s x) ∈ W)
    (R := fun s z => Cn Dg fun x => app r (opair (dgC x) (evP (snoc s z) x)) ∈ app r (opair (dgC x) (evP s x)))
    ⟨he, (hS.rep ∅ (empty_mem_FinSeq _) he).mono fun x hx h1 => by rw [evP_empty] at h1 ⊢; exact hcon x hx h1⟩ fun s hs ⟨h1, h2⟩ => by
      obtain ⟨z, hz, h3, h4⟩ := hS.exists_descend hα₀ h hσ hW hs h1 h2
      exact ⟨z, hz, ⟨h3, h4.mono fun _ _ h => h.1⟩, h4.mono fun _ _ h => h.2⟩
  obtain ⟨x, hx, h2⟩ := (Cn.all h hdg (P := fun k x => app r (opair (dgC x) (evP (rst w (succ k)) x)) ∈ app r (opair (dgC x) (evP (rst w k) x))) fun k hk => by
    have h2 := (h1 k hk).2
    rwa [hw.snoc_rst hk] at h2).exists hdg
  exact not_descending_from (F := fun k => app r (opair (dgC x) (evP (rst w k) x))) (by prove_def) empty_mem_omega fun k hk _ => h2 k hk

omit hS hα₀ in
theorem fsq_snoc {B C t z : V} (ht : t ∈ FinSeq (prod B C)) (hz : z ∈ prod B C) : fsq (snoc t z) = snoc (fsq t) (pfst z) := by
  obtain ⟨-, h2⟩ := mem_FinSeq_dom ht
  have h3 := isFunc_snoc h2 hz
  have h4 : pfst z ∈ B := by obtain ⟨b, d, hb, -, rfl⟩ := mem_prod.1 hz; rwa [pfst_opair]
  have h5 := isFunc_fsq h2
  refine (isFunc_fsq h3).ext (isFunc_snoc h5 h4) fun i hi => ?_
  rw [app_fsq h3 hi]
  rcases mem_succ.1 hi with hi | rfl
  · rw [app_snoc_of_mem h2 hz hi, app_snoc_of_mem h5 h4 hi, app_fsq h2 hi]
  · rw [app_snoc_last h2 hz, app_snoc_last h5 h4]

/-- **A run from a position that is not lost.** -/
theorem IsConeSys.exists_run (hDC : DC V) {W x : V} (hσ : IsFunc σ (FinSeq U) U)
    (hW : ∀ q, q ∈ FinSeq (prod U κ) → LsP κ α₀ U D M σ (opair (dgC x) q) W → opair (dgC x) q ∈ W) (hx : x ∈ Rl V) (h0 : opair x ∅ ∈ M) (h0' : opair (dgC x) ∅ ∉ W) :
    ∃ w, IsFunc w omega (prod U κ) ∧ (∀ k, k ∈ (omega : V) → opair x (rst w k) ∈ M) ∧ Follows σ (omega \ evs) (fsq w) ∧
      ∀ i u, i ∈ (omega : V) → u ∈ app D (opair x (pfst (pfst (app w i)))) → ∃ j, j ∈ (omega : V) ∧ pfst (pfst (app w j)) = pfst (pfst (app w i)) ∧ psnd (app w j) = u := by
  -- a term `⟨⟨p, u⟩, E⟩` contains an enumeration `E` of the elements for the tag of `p`
  let Z : V := prod (prod U κ) (funcs omega κ)
  let G : V → V := fun z => pfst (pfst (pfst z))
  have hG : ∀ p u E : V, G (opair (opair p u) E) = pfst p := fun p u E => by simp only [G, pfst_opair]
  have hD0 : ∀ p u, p ∈ U → u ∈ κ → ∃ E, opair (opair p u) E ∈ Z ∧ ∀ v, v ∈ app D (opair x (pfst p)) → ∃ k, k ∈ (omega : V) ∧ app E k = v := fun p u hp hu => by
    have hα := (hS.tag_mem hp).1
    obtain ⟨v₀, hv₀⟩ := hS.ne x _ hx hα
    obtain ⟨E, hE, h1, h2⟩ := exists_enum_omega v₀ (hS.ctb x _ hx hα)
    refine ⟨E, opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨hp, hu⟩, mem_funcs.2 (hE.isFunc fun k hk => ?_)⟩, h2⟩
    rcases h1 k hk with h3 | h3
    · exact hS.sub x _ hx hα _ h3
    · rw [h3]; exact hS.sub x _ hx hα _ hv₀
  let P : V → Prop := fun t => opair x (fsq t) ∈ M ∧ opair (dgC x) (fsq t) ∉ W ∧
    ∀ i, i ∈ dom t → ∀ u, u ∈ app D (opair x (G (app t i))) → ∃ k, k ∈ (omega : V) ∧ app (psnd (app t i)) k = u
  let R : V → V → Prop := fun t z => (dom t ∉ (evs : V) → pfst (pfst z) = app σ (fsq (fsq t))) ∧ ∀ i k, i ∈ dom t → k ∈ (omega : V) → dom t = dbl (pr i k) →
    app (psnd (app t i)) k ∈ app D (opair x (G (app t i))) → G z = G (app t i) ∧ psnd (pfst z) = app (psnd (app t i)) k
  have hfe : fsq ∅ = (∅ : V) := eq_empty_iff.2 fun z hz => by
    obtain ⟨i, hi, -⟩ := (mem_lam).1 hz
    rw [dom_empty] at hi; exact notMem_empty _ hi
  obtain ⟨w, hw, h1⟩ := (hDC (FinSeq Z)).exists_run (P := P) (R := R)
    ⟨by rwa [hfe], by rwa [hfe], fun i hi => by rw [dom_empty] at hi; exact (notMem_empty _ hi).elim⟩ fun t ht ⟨h1, h2, h3⟩ => by
      obtain ⟨hdo, htf⟩ := mem_FinSeq_dom ht
      have hqf := isFunc_fsq htf
      have hq : fsq t ∈ FinSeq (prod U κ) := mem_FinSeq.2 ⟨_, hdo, hqf⟩
      have hdq : dom (fsq t) = dom t := hqf.dom_eq
      have h4 : ¬ LsP κ α₀ U D M σ (opair (dgC x) (fsq t)) W := fun h5 => h2 (hW _ hq h5)
      rw [hS.lsP_iff hα₀ hx hq, hdq] at h4
      push Not at h4
      -- the condition on the next term follows from the one on its first component
      have key : ∀ p u, p ∈ U → u ∈ κ → opair x (snoc (fsq t) (opair p u)) ∈ M → opair (dgC x) (snoc (fsq t) (opair p u)) ∉ W → (dom t ∉ (evs : V) → p = app σ (fsq (fsq t))) →
          (∀ i k, i ∈ dom t → k ∈ (omega : V) → dom t = dbl (pr i k) → app (psnd (app t i)) k ∈ app D (opair x (G (app t i))) →
            pfst p = G (app t i) ∧ u = app (psnd (app t i)) k) → ∃ z, z ∈ Z ∧ P (snoc t z) ∧ R t z := fun p u hp hu h5 h6 h7 h8 => by
        obtain ⟨E, hE, h9⟩ := hD0 p u hp hu
        refine ⟨_, hE, ⟨?_, ?_, fun i hi v hv => ?_⟩, ?_, ?_⟩
        · rwa [fsq_snoc ht hE, pfst_opair]
        · rwa [fsq_snoc ht hE, pfst_opair]
        · rw [dom_snoc ht hE] at hi
          rcases mem_succ.1 hi with hi | rfl
          · rw [app_snoc_of_mem htf hE hi] at hv ⊢; exact h3 i hi v hv
          · rw [app_snoc_last htf hE] at hv ⊢
            rw [hG] at hv; rw [psnd_opair]
            exact h9 v hv
        · simpa only [pfst_opair] using h7
        · simpa only [hG, pfst_opair, psnd_opair] using h8
      by_cases hd : dom t ∈ (evs : V)
      · have h5 : ∀ i u, i ∈ (omega : V) → u ∈ app D (opair x (tgP α₀ (fsq t) i)) → ∃ ξ, opair (tgP α₀ (fsq t) i) ξ ∈ U ∧
            opair x (snoc (fsq t) (opair (opair (tgP α₀ (fsq t) i) ξ) u)) ∈ M ∧ opair (dgC x) (snoc (fsq t) (opair (opair (tgP α₀ (fsq t) i) ξ) u)) ∉ W := fun i u hi hu => by
          have h6 := h4.1 hd i hi u hu
          unfold ChP at h6
          push Not at h6
          exact h6
        by_cases h6 : ∃ i k, i ∈ dom t ∧ k ∈ (omega : V) ∧ dom t = dbl (pr i k) ∧ app (psnd (app t i)) k ∈ app D (opair x (G (app t i)))
        · obtain ⟨i, k, hi, hk, h7, h8⟩ := h6
          have hio := mem_omega_subset hdo i hi
          have h9 : tgP α₀ (fsq t) i = G (app t i) := by rw [tgP_of_mem (hdq.symm ▸ hi), app_fsq htf hi]
          rw [← h9] at h8
          obtain ⟨ξ, h10, h11, h12⟩ := h5 i _ hio h8
          refine key _ _ h10 (hS.sub x _ hx (hS.tgP_mem hα₀ hq i) _ h8) h11 h12 (fun h => (h hd).elim) fun i' k' hi' hk' h13 _ => ?_
          obtain ⟨rfl, rfl⟩ := pr_inj hio hk (mem_omega_subset hdo i' hi') hk' (dbl_inj (pr_mem hio hk) (pr_mem (mem_omega_subset hdo i' hi') hk') (h7.symm.trans h13))
          exact ⟨by rw [pfst_opair, h9], rfl⟩
        · obtain ⟨u, hu⟩ := hS.ne x _ hx (hS.tgP_mem hα₀ hq ∅)
          obtain ⟨ξ, h10, h11, h12⟩ := h5 ∅ _ empty_mem_omega hu
          exact key _ _ h10 (hS.sub x _ hx (hS.tgP_mem hα₀ hq ∅) _ hu) h11 h12 (fun h => (h hd).elim) fun i k hi hk h13 h14 => (h6 ⟨i, k, hi, hk, h13, h14⟩).elim
      · obtain ⟨u, hu, h5, h6⟩ : ∃ u, u ∈ κ ∧ opair x (snoc (fsq t) (opair (app σ (fsq (fsq t))) u)) ∈ M ∧ opair (dgC x) (snoc (fsq t) (opair (app σ (fsq (fsq t))) u)) ∉ W := by
          have h5 := h4.2 hd
          unfold RsP at h5
          push Not at h5
          exact h5
        refine key _ u (hσ.app_mem (mem_FinSeq.2 ⟨_, hdo, isFunc_fsq hqf⟩)) hu h5 h6 (fun _ => rfl) fun i k hi hk h7 => ?_
        exact (hd (h7 ▸ dbl_mem_evs (pr_mem (mem_omega_subset hdo i hi) hk))).elim
  have hwq := isFunc_fsq hw
  have hdw : ∀ k, k ∈ (omega : V) → dom (rst w k) = k := fun k hk => (hw.rst (mem_omega_subset hk)).dom_eq
  refine ⟨fsq w, hwq, fun k hk => ?_, fun k hk hkE => ?_, fun i u hi hu => ?_⟩
  · rw [rst_fsq hw (mem_omega_subset hk)]; exact (h1 k hk).1.1
  · have h2 := (h1 k hk).2.1
    rw [hdw k hk] at h2
    rw [app_fsq hwq hk, app_fsq hw hk, h2 (mem_sdiff.1 hkE).2, rst_fsq hwq (mem_omega_subset hk), rst_fsq hw (mem_omega_subset hk)]
  · rw [app_fsq hw hi] at hu ⊢
    have hsi := succ_mem_omega hi
    have h2 := (h1 _ hsi).1.2.2 i (by rw [hdw _ hsi]; exact mem_succ.2 (.inr rfl)) u
    rw [hw.app_rst (mem_omega_subset hsi) (mem_succ.2 (.inr rfl))] at h2
    obtain ⟨k, hk, h3⟩ := h2 hu
    have hj := dbl_mem (pr_mem hi hk)
    have hij : i ∈ dbl (pr i k) := subset_dbl (pr_mem hi hk) _ (mem_pr hi hk).1
    have h4 := (h1 _ hj).2.2 i k (by rw [hdw _ hj]; exact hij) hk (hdw _ hj)
    rw [hw.app_rst (mem_omega_subset hj) hij, h3] at h4
    obtain ⟨h5, h6⟩ := h4 hu
    exact ⟨_, hj, by rw [app_fsq hw hj]; exact h5, by rw [app_fsq hw hj]; exact h6⟩

/-- **The second player has no winning strategy.** -/
theorem IsConeSys.not_wins_second (h : AD V) (hDC : DC V)
    (hwin : ∀ x w, x ∈ Rl V → IsFunc w omega (prod U κ) → (∀ k, k ∈ (omega : V) → opair x (rst w k) ∈ M) →
      (∀ i u, i ∈ (omega : V) → u ∈ app D (opair x (pfst (pfst (app w i)))) → ∃ j, j ∈ (omega : V) ∧ pfst (pfst (app w j)) = pfst (pfst (app w i)) ∧ psnd (app w j) = u) →
        fsq w ∈ A) : ¬ ∃ σ, Wins U σ (omega \ evs) (funcs omega U \ A) := by
  rintro ⟨σ, hσ, h1⟩
  obtain ⟨W, r, hW⟩ := exists_lostP κ α₀ U D M σ
  obtain ⟨x, hx, h2, h3⟩ := hS.exists_not_lost hα₀ h hDC hσ fun x q hx hq => (hW x q hx hq).1
  obtain ⟨w, hw, h4, h5, h6⟩ := hS.exists_run hα₀ hDC hσ (fun q hq => (hW x q hx hq).2) hx h2 h3
  exact (mem_sdiff.1 (h1 _ (isFunc_fsq hw) h5)).2 (hwin x w hx hw h4 h6)

end Game

/-! ### Positions that agree with the ultrapower -/

section Mat

variable {κ c ρ U D T s s' : V}

/-- The set of the moves for the sets `app D (opair x α)`. -/
noncomputable def mvU (κ c ρ D : V) : V := sep (prod ρ (ran c)) fun p => ∃ α f, (α ∈ ρ ∧ f ∈ Fnd κ ∧ Cn Dg fun x => app f x ∈ app D (opair x α)) ∧ p = opair α (app c f)

@[defn] protected theorem DT.mvU {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => mvU (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold SetModel.mvU; prove_def

theorem mem_mvU (hc : IsUltRk κ c) {p : V} : p ∈ mvU κ c ρ D ↔ ∃ α f, (α ∈ ρ ∧ f ∈ Fnd κ ∧ Cn Dg fun x => app f x ∈ app D (opair x α)) ∧ p = opair α (app c f) := by
  rw [mvU, mem_sep]
  refine and_iff_right_of_imp ?_
  rintro ⟨α, f, ⟨hα, hf, -⟩, rfl⟩
  exact opair_mem_prod.2 ⟨hα, mem_ran.2 ⟨f, (hc.1.mem_iff).2 ⟨f, hf, rfl⟩⟩⟩

/-- The set of the finite sequences of moves for which `T` holds in the ultrapower: `T` holds on a cone for functions that represent the moves. -/
noncomputable def asP (κ c U T : V) : V := sep (FinSeq U) fun m => ∃ s, s ∈ FinSeq (prod U (Fnd κ)) ∧ fsq s = m ∧ IsRepP c s ∧ Cn Dg fun x => opair x (evP s x) ∈ T

@[defn] protected theorem DT.asP {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => asP (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold SetModel.asP; prove_def

/-- The set of the positions `q` at `x` for which `T` holds at `x` if and only if it holds in the ultrapower. -/
noncomputable def mtP (κ c U T : V) : V := sep (prod (Rl V) (FinSeq (prod U κ))) fun z => z ∈ T ↔ fsq (psnd z) ∈ asP κ c U T

@[defn] protected theorem DT.mtP {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) : DT fun c => mtP (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold SetModel.mtP; prove_def

theorem opair_mem_mtP {x q : V} : opair x q ∈ mtP κ c U T ↔ (x ∈ Rl V ∧ q ∈ FinSeq (prod U κ)) ∧ (opair x q ∈ T ↔ fsq q ∈ asP κ c U T) := by
  rw [mtP, mem_sep, opair_mem_prod, psnd_opair]

/-- Two sequences of functions that represent the same moves have the same values on a cone. -/
theorem AD.evP_eq (h : AD V) (hκ : IsOrd κ) (hc : IsUltRk κ c) {d : V} (hd : d ⊆ omega) (hs : IsFunc s d (prod U (Fnd κ))) (hs' : IsFunc s' d (prod U (Fnd κ))) (he : fsq s = fsq s')
    (h1 : IsRepP c s) (h1' : IsRepP c s') : Cn Dg fun x => evP s x = evP s' x := by
  have hdg := isDegree_Dg (V := V)
  have h2 : ∀ i, i ∈ d → pfst (app s i) = pfst (app s' i) := fun i hi => by rw [← app_fsq hs hi, he, app_fsq hs' hi]
  have h3 : ∀ i, i ∈ (omega : V) → Cn Dg fun x => i ∈ d → app (evP s x) i = app (evP s' x) i := fun i _ => by
    by_cases hi : i ∈ d
    · have hi1 : i ∈ dom s := hs.dom_eq.symm ▸ hi
      have hi2 : i ∈ dom s' := hs'.dom_eq.symm ▸ hi
      obtain ⟨a, f, ha, hf, h3⟩ := mem_prod.1 (hs.app_mem hi)
      obtain ⟨a', f', ha', hf', h3'⟩ := mem_prod.1 (hs'.app_mem hi)
      have h4 := h1 i hi1
      have h4' := h1' i hi2
      rw [h2 i hi, ← h4', h3, h3', psnd_opair, psnd_opair, hc.app_eq_iff h hκ hf hf'] at h4
      refine Cn.mono h4 fun x hx h5 _ => ?_
      rw [app_evP hi1, app_evP hi2, h2 i hi, h3, h3', psnd_opair, psnd_opair, h5]
    · exact Cn.of_forall fun x _ h4 => (hi h4).elim
  exact (Cn.all h hdg (P := fun i x => i ∈ d → app (evP s x) i = app (evP s' x) i) h3).mono fun x hx h4 =>
    (isFunc_evP hs hx).ext (isFunc_evP hs' hx) fun i hi => h4 i (hd i hi) hi

/-- **Positions that are given by representing functions agree with the ultrapower on a cone.** -/
theorem AD.cn_mtP (h : AD V) (hκ : IsOrd κ) (hc : IsUltRk κ c) (hT : ∀ x y q, x ∈ Rl V → y ∈ Rl V → Dg x y → Dg y x → opair x q ∈ T → opair y q ∈ T)
    (hs : s ∈ FinSeq (prod U (Fnd κ))) (h1 : IsRepP c s) : Cn Dg fun x => opair x (evP s x) ∈ mtP κ c U T := by
  have hdg := isDegree_Dg (V := V)
  obtain ⟨hd, hsf⟩ := mem_FinSeq_dom hs
  have hm : fsq s ∈ FinSeq U := mem_FinSeq.2 ⟨_, hd, isFunc_fsq hsf⟩
  have hi : ∀ x y, x ∈ Rl V → y ∈ Rl V → Dg x y → Dg y x → opair x (evP s x) ∈ T → opair y (evP s y) ∈ T := fun x y hx hy h2 h3 h4 => by
    rw [← evP_congr hsf hx hy h2 h3]; exact hT x y _ hx hy h2 h3 h4
  rcases Cn.dich h hdg (P := fun x => opair x (evP s x) ∈ T) hi with h2 | h2
  · refine h2.mono fun x hx h3 => opair_mem_mtP.2 ⟨⟨hx, evP_mem hs hx⟩, iff_of_true h3 ?_⟩
    rw [fsq_evP hsf hx]
    exact (mem_sep).2 ⟨hm, s, hs, rfl, h1, h2⟩
  · refine h2.mono fun x hx h3 => opair_mem_mtP.2 ⟨⟨hx, evP_mem hs hx⟩, iff_of_false h3 fun h4 => ?_⟩
    rw [fsq_evP hsf hx] at h4
    obtain ⟨-, s', hs', h5, h6, h7⟩ := (mem_sep).1 h4
    obtain ⟨-, hsf'⟩ := mem_FinSeq_dom hs'
    have hdd : dom s' = dom s := by rw [← (isFunc_fsq hsf').dom_eq, h5, (isFunc_fsq hsf).dom_eq]
    rw [hdd] at hsf'
    obtain ⟨z, hz, ⟨h8, h9⟩, h10⟩ := (((h.evP_eq hκ hc (mem_omega_subset hd) hsf' hsf h5 h6 h1).and hdg h7).and hdg h2).exists hdg
    rw [h8] at h9
    exact h10 h9

/-- Positions that agree with the ultrapower at a real do so at the reals of the same degree. -/
theorem mtP_congr (hT : ∀ x y q, x ∈ Rl V → y ∈ Rl V → Dg x y → Dg y x → opair x q ∈ T → opair y q ∈ T) (x y q : V) (hx : x ∈ Rl V) (hy : y ∈ Rl V) (h : Dg x y) (h' : Dg y x)
    (h1 : opair x q ∈ mtP κ c U T) : opair y q ∈ mtP κ c U T := by
  obtain ⟨⟨-, hq⟩, h2⟩ := opair_mem_mtP.1 h1
  exact opair_mem_mtP.2 ⟨⟨hy, hq⟩, ⟨fun h3 => h2.1 (hT y x q hy hx h' h h3), fun h3 => hT x y q hx hy h h' (h2.2 h3)⟩⟩

/-- The real that lists for which initial segments of the sequence `p` of moves `T` holds in the ultrapower. -/
noncomputable def asR (B p : V) : V := lam omega fun k => bit (rst p k ∈ B)

@[defn] protected theorem DT.asR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => asR (f c) (g c) := by unfold SetModel.asR; prove_def

theorem asR_mem (B p : V) : asR B p ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact bit_mem _)

theorem app_asR {B p k : V} (hk : k ∈ (omega : V)) : app (asR B p) k = bit (rst p k ∈ B) := app_lam hk

theorem isCtsM_asR (U B : V) : IsCtsM U (lam (funcs omega U) (asR B)) := by
  refine ⟨(isFn_lam _).isFunc fun p hp => by rw [app_lam hp]; exact asR_mem _ _, fun p k hp hk => ⟨k, hk, fun q hq h => ?_⟩⟩
  rw [app_lam hp, app_lam hq, app_asR hk, app_asR hk, h]

/-- The initial segments of a sequence of allowed positions: `T` holds at `x` for the same ones as in the ultrapower. -/
theorem app_asR_fsq {x w k : V} (hw : IsFunc w omega (prod U κ)) (hk : k ∈ (omega : V)) (h : opair x (rst w k) ∈ mtP κ c U T) :
    app (asR (asP κ c U T) (fsq w)) k = succ ∅ ↔ opair x (rst w k) ∈ T := by
  rw [app_asR hk, bit_eq_one, rst_fsq hw (mem_omega_subset hk), (opair_mem_mtP.1 h).2]

/-- Every sequence of moves is represented by a sequence of functions. -/
theorem DC.exists_repP (hDC : DC V) (hU : ∀ p, p ∈ U ↔ ∃ α f, (α ∈ ρ ∧ f ∈ Fnd κ ∧ Cn Dg fun x => app f x ∈ app D (opair x α)) ∧ p = opair α (app c f)) {p : V} (hp : IsFunc p omega U) :
    ∃ s, IsFunc s omega (prod U (Fnd κ)) ∧ fsq s = p ∧ IsRepP c s := by
  obtain ⟨F, hF, h1⟩ := (hDC (prod omega (Fnd κ))).exists_omega (P := fun k f => app c f = psnd (app p k)) fun k hk => by
    obtain ⟨α, f, ⟨-, hf, -⟩, h2⟩ := (hU _).1 (hp.app_mem hk)
    exact ⟨f, hf, by rw [h2, psnd_opair]⟩
  obtain ⟨s, hs, h2, h3⟩ := exists_zip hp hF
  refine ⟨s, hs, h2, fun i hi => ?_⟩
  rw [hs.dom_eq] at hi
  rw [← app_snq hs hi, ← app_fsq hs hi, h2, h3]; exact h1 i hi

end Mat

end SetModel
