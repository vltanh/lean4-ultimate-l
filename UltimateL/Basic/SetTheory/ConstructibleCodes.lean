module

public import UltimateL.Basic.Forcing.Evaluate
public import UltimateL.Basic.SetTheory.Constructible
public import UltimateL.Basic.SetTheory.Hessenberg
public import UltimateL.Basic.SetTheory.Lift
public import UltimateL.Basic.SetTheory.Skolem
public import UltimateL.Basic.UniversallyBaire.Absoluteness

/-!
# Codes for the elements of `L(ℝ, Γ)`

Let `R` be a set and `Γ` a set of subsets of `R`. Every element of `L(R, Γ)` is given by a finite sequence `A` of elements of `Γ`, a finite sequence `ζ` of ordinals and a hereditarily finite
code `c` (`exists_code`), under conditions that the set of the reals and the set of the universally Baire sets satisfy. The value `cval R Γ A ζ c` is defined by recursion on `c`. It is the
same in all transitive models that contain the parameters (`EndEmb.map_cval`).

Among the sequences `ζ` for which the value is a subset of `R` outside `Γ` there is a least one in a definable order (`IsLow`). So if some subset of `R` in `L(R, Γ)` is not in `Γ`, there is
such a set `{y : InBad R Γ A c m y}` that is defined from `R`, `Γ`, a finite sequence `A` of elements of `Γ` and elements of `V_ω`, without ordinals (`exists_inBad`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The part of the value of a code that is not defined by a formula. The numbers `0, …, 6` as first component `k` give `i`, `A(i)`, `⋃ A(i)`, `⟨R, Γ⟩`, `{R}`, `{R, Γ}` and `Γ`. -/
noncomputable def cbase (R Γ A k i : V) : V := sep (tc (upair (opair R Γ) (opair R Γ)) ∪ Vs omega) fun u =>
  (k = ∅ ∧ u ∈ i) ∨ (k = succ ∅ ∧ u ∈ app A i) ∨ (k = succ (succ ∅) ∧ u ∈ sUnion (app A i)) ∨ (k = succ (succ (succ ∅)) ∧ u ∈ opair R Γ) ∨
    (k = succ (succ (succ (succ ∅))) ∧ u = R) ∨ (k = succ (succ (succ (succ (succ ∅)))) ∧ (u = R ∨ u = Γ)) ∨ (k = succ (succ (succ (succ (succ (succ ∅))))) ∧ u ∈ Γ)

@[defn] protected theorem DT.cbase {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => cbase (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold cbase; prove_def

/-- One step of the recursion that computes the value of a code `⟨⟨k, i⟩, ⟨a, ⟨t, s⟩⟩⟩`. -/
noncomputable def cstep (R Γ A ζ c g : V) : V := cbase R Γ A (pfst (pfst c)) (psnd (pfst c)) ∪ sep (Lv (opair R Γ) (app ζ (pfst (psnd c)))) fun x =>
  snoc (lam (dom (psnd (psnd (psnd c)))) fun j => app g (app (psnd (psnd (psnd c))) j)) x ∈ Sat (Lv (opair R Γ) (app ζ (pfst (psnd c)))) (pfst (psnd (psnd c)))

@[defn] protected theorem DT.cstep {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => cstep (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold cstep; prove_def

/-- The value of the code `c`. -/
noncomputable def cval (R Γ A ζ c : V) : V := recT (cstep R Γ A ζ) c

@[defn] protected theorem DT.cval {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DT fun c => cval (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold cval; prove_def

variable {R Γ A ζ : V}

theorem mem_tc_of_mem_dom {s j : V} {N : V} (hs : IsFn s N) (hj : j ∈ N) : app s j ∈ tc s := by
  have h := hs.mem_iff.2 ⟨j, hj, rfl⟩
  have h1 : upair j (app s j) ∈ opair j (app s j) := by unfold opair; exact mem_upair.2 (.inr rfl)
  exact isTrans_tc s _ (isTrans_tc s _ (subset_tc s _ h) _ h1) _ (mem_upair.2 (.inr rfl))

theorem cval_eq {k i a t s N : V} (hs : IsFn s N) : cval R Γ A ζ (opair (opair k i) (opair a (opair t s))) =
    cbase R Γ A k i ∪ sep (Lv (opair R Γ) (app ζ a)) fun x => snoc (lam N fun j => cval R Γ A ζ (app s j)) x ∈ Sat (Lv (opair R Γ) (app ζ a)) t := by
  rw [cval, recT_eq, cstep]
  simp only [pfst_opair, psnd_opair, hs.dom_eq]
  have h1 : s ∈ tc (opair (opair k i) (opair a (opair t s))) := tc_mono mem_tc_opair s mem_tc_opair_right
  have h2 : ∀ j, j ∈ N → app (lam (tc (opair (opair k i) (opair a (opair t s)))) (recT (cstep R Γ A ζ))) (app s j) = cval R Γ A ζ (app s j) := fun j hj =>
    app_lam (tc_mono h1 _ (mem_tc_of_mem_dom hs hj))
  rw [lam_congr h2]

/-! ### Every element of `L(R, Γ)` has a code -/

theorem mem_Vs_omega_of_fins {s : V} (h : s ∈ fins (Vs (omega : V))) : s ∈ Vs (omega : V) := by
  refine fins_induction (P := fun s => s ∈ Vs (omega : V)) (ord_mem_Vs isLim_omega empty_mem_omega) (fun s x _ hx ih => ?_) h
  exact union_mem_Vs isLim_omega ih (upair_mem_Vs isLim_omega hx hx)

theorem FinSeq_subset_Vs_omega {s : V} (h : s ∈ FinSeq (Vs (omega : V))) : s ∈ Vs (omega : V) := by
  refine mem_Vs_omega_of_fins (fins_mono (fun z hz => ?_) _ ((mem_sep).1 h).1)
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
  exact opair_mem_Vs isLim_omega (ord_mem_Vs isLim_omega ha) hb

/-- The conditions on `R` and `Γ` under which the base of `L(R, Γ)` is coded by finitely many elements of `Γ`. -/
structure IsCodeBase (R Γ : V) : Prop where
  sub : ∀ A, A ∈ Γ → A ⊆ R
  univ : R ∈ Γ
  sing : ∀ x, x ∈ R → upair x x ∈ Γ
  fin : ∀ x, x ∈ R → x ⊆ Vs omega

theorem mem_tc_base (h : IsCodeBase R Γ) {z : V} (hz : z ∈ tc (upair (opair R Γ) (opair R Γ))) :
    z = opair R Γ ∨ z = upair R R ∨ z = upair R Γ ∨ z = Γ ∨ z ∈ Γ ∨ z ∈ R ∨ z ∈ Vs (omega : V) := by
  let T : V := upair (opair R Γ) (opair R Γ) ∪ (opair R Γ ∪ (upair R Γ ∪ (Γ ∪ (R ∪ Vs omega))))
  have hT : ∀ z, z ∈ T ↔ z = opair R Γ ∨ (z = upair R R ∨ z = upair R Γ) ∨ (z = R ∨ z = Γ) ∨ z ∈ Γ ∨ z ∈ R ∨ z ∈ Vs (omega : V) := fun z => by
    simp only [T, mem_union, mem_upair, or_self, opair]
  have h1 : z ∈ T := tc_subset (fun y hy w hw => ?_) (fun w hw => (hT w).2 (.inl (by simpa using hw))) z hz
  · rcases (hT z).1 h1 with h | (h | h) | (h | h) | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inr (.inl (h ▸ ‹IsCodeBase R Γ›.univ)))))
    all_goals tauto
  · rw [hT] at hy ⊢
    rcases hy with rfl | (rfl | rfl) | (rfl | rfl) | hy | hy | hy
    · unfold opair at hw; rw [mem_upair] at hw; tauto
    · rw [mem_upair, or_self] at hw; tauto
    · rw [mem_upair] at hw; tauto
    · tauto
    · tauto
    · exact .inr (.inr (.inr (.inr (.inl (h.sub y hy w hw)))))
    · exact .inr (.inr (.inr (.inr (.inr (h.fin y hy w hw)))))
    · exact .inr (.inr (.inr (.inr (.inr (isTrans_Vs isOrd_omega y hy w hw)))))

theorem cval_base {k i : V} : cval R Γ A ζ (opair (opair k i) (opair ∅ (opair ∅ ∅))) = cbase R Γ A k i := by
  rw [cval_eq (N := ∅) ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩]
  refine ext fun u => ?_
  rw [mem_union, mem_sep]
  exact or_iff_left fun h => not_mem_Sat_empty (Sat_subset _ _ _ h.2) h.2

theorem mem_cbase {k i u : V} : u ∈ cbase R Γ A k i ↔ (u ∈ tc (upair (opair R Γ) (opair R Γ)) ∨ u ∈ Vs (omega : V)) ∧ (
  (k = ∅ ∧ u ∈ i) ∨ (k = succ ∅ ∧ u ∈ app A i) ∨ (k = succ (succ ∅) ∧ u ∈ sUnion (app A i)) ∨ (k = succ (succ (succ ∅)) ∧ u ∈ opair R Γ) ∨
    (k = succ (succ (succ (succ ∅))) ∧ u = R) ∨ (k = succ (succ (succ (succ (succ ∅)))) ∧ (u = R ∨ u = Γ)) ∨ (k = succ (succ (succ (succ (succ (succ ∅))))) ∧ u ∈ Γ)) := by
  rw [cbase, mem_sep, mem_union]

theorem num_inj {i j : ℕ} (h : (num i : V) = num j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have h2 : (num i : V) ∈ num j := num_mem_num h1
    rw [h] at h2; exact (mem_irrefl _ h2).elim
  · exact h1
  · have h2 : (num j : V) ∈ num i := num_mem_num h1
    rw [h] at h2; exact (mem_irrefl _ h2).elim

/-- The elements of the base have codes. -/
theorem exists_base_code (h : IsCodeBase R Γ) {z : V} (hz : z ∈ tc (upair (opair R Γ) (opair R Γ))) :
    ∃ B, B ∈ Γ ∧ ∀ A i, i ∈ Vs (omega : V) → app A i = B → ∃ k i', k ∈ Vs (omega : V) ∧ i' ∈ Vs (omega : V) ∧ cbase R Γ A k i' = z := by
  have hk : ∀ k : ℕ, (num k : V) ∈ Vs (omega : V) := fun k => ord_mem_Vs isLim_omega (num_mem_omega k)
  have hX : opair R Γ ∈ tc (upair (opair R Γ) (opair R Γ)) := subset_tc _ _ (by simp)
  have hT := isTrans_tc (upair (opair R Γ) (opair R Γ))
  have hRΓ : upair R Γ ∈ tc (upair (opair R Γ) (opair R Γ)) := hT _ hX _ (by unfold opair; simp)
  have hR : R ∈ tc (upair (opair R Γ) (opair R Γ)) := hT _ hRΓ _ (by simp)
  have hΓ : Γ ∈ tc (upair (opair R Γ) (opair R Γ)) := hT _ hRΓ _ (by simp)
  have e : ∀ {i j : ℕ}, ((num i : V) = num j) ↔ i = j := ⟨num_inj, fun h => h ▸ rfl⟩
  have key : ∀ (k : ℕ) (i A u : V), u ∈ cbase R Γ A (num k) i ↔ (u ∈ tc (upair (opair R Γ) (opair R Γ)) ∨ u ∈ Vs (omega : V)) ∧ ((k = 0 ∧ u ∈ i) ∨ (k = 1 ∧ u ∈ app A i) ∨
      (k = 2 ∧ u ∈ sUnion (app A i)) ∨ (k = 3 ∧ u ∈ opair R Γ) ∨ (k = 4 ∧ u = R) ∨ (k = 5 ∧ (u = R ∨ u = Γ)) ∨ (k = 6 ∧ u ∈ Γ)) := fun k i A u => by
    rw [mem_cbase, ← e (i := k) (j := 0), ← e (i := k) (j := 1), ← e (i := k) (j := 2), ← e (i := k) (j := 3), ← e (i := k) (j := 4), ← e (i := k) (j := 5), ← e (i := k) (j := 6)]
    rfl
  rcases mem_tc_base h hz with rfl | rfl | rfl | rfl | h1 | h1 | h1
  · refine ⟨R, h.univ, fun A i hi _ => ⟨num 3, i, hk 3, hi, ext fun u => ?_⟩⟩
    rw [key]; simp
    exact fun hu => .inl (hT _ hX _ hu)
  · refine ⟨R, h.univ, fun A i hi _ => ⟨num 4, i, hk 4, hi, ext fun u => ?_⟩⟩
    rw [key]; simp
    rintro rfl; exact .inl hR
  · refine ⟨R, h.univ, fun A i hi _ => ⟨num 5, i, hk 5, hi, ext fun u => ?_⟩⟩
    rw [key]; simp
    rintro (rfl | rfl)
    · exact .inl hR
    · exact .inl hΓ
  · refine ⟨R, h.univ, fun A i hi _ => ⟨num 6, i, hk 6, hi, ext fun u => ?_⟩⟩
    rw [key]; simp
    exact fun hu => .inl (hT _ hΓ _ hu)
  · refine ⟨z, h1, fun A i hi hA => ⟨num 1, i, hk 1, hi, ext fun u => ?_⟩⟩
    rw [key]; simp [hA]
    exact fun hu => .inl (hT _ hR _ (h.sub z h1 u hu))
  · refine ⟨upair z z, h.sing z h1, fun A i hi hA => ⟨num 2, i, hk 2, hi, ext fun u => ?_⟩⟩
    rw [key]; simp [hA]
    exact fun hu => .inr (h.fin z h1 u hu)
  · refine ⟨R, h.univ, fun A i hi _ => ⟨num 0, z, hk 0, h1, ext fun u => ?_⟩⟩
    rw [key]; simp
    exact fun hu => .inr (isTrans_Vs isOrd_omega z h1 u hu)

/-- **Codes.** For every element `z` of `L_α(R, Γ)` there are finite sets `a ⊆ Γ` and `b ⊆ α` such that `z` has a code in `V_ω` for all finite sequences `A` and `ζ` that enumerate at
least the elements of `a` and `b`. -/
theorem exists_code (h : IsCodeBase R Γ) {α : V} (hα : IsOrd α) : ∀ z, z ∈ Lv (opair R Γ) α → ∃ a, a ∈ fins Γ ∧ ∃ b, b ∈ fins α ∧ ∀ A ζ,
    (∀ B, B ∈ a → ∃ i, i ∈ (omega : V) ∧ app A i = B) → (∀ ξ, ξ ∈ b → ∃ i, i ∈ (omega : V) ∧ app ζ i = ξ) → ∃ c, c ∈ Vs (omega : V) ∧ cval R Γ A ζ c = z := by
  refine mem_induction (P := fun α => IsOrd α → ∀ z, z ∈ Lv (opair R Γ) α → ∃ a, a ∈ fins Γ ∧ ∃ b, b ∈ fins α ∧ ∀ A ζ,
    (∀ B, B ∈ a → ∃ i, i ∈ (omega : V) ∧ app A i = B) → (∀ ξ, ξ ∈ b → ∃ i, i ∈ (omega : V) ∧ app ζ i = ξ) → ∃ c, c ∈ Vs (omega : V) ∧ cval R Γ A ζ c = z) (by prove_def)
    (fun α ih hα z hz => ?_) α hα
  have h0 : (∅ : V) ∈ Vs (omega : V) := ord_mem_Vs isLim_omega empty_mem_omega
  have hp : ∀ {x y : V}, x ∈ Vs omega → y ∈ Vs omega → opair x y ∈ Vs omega := opair_mem_Vs isLim_omega
  rcases mem_Lv.1 hz with hz | ⟨β, hβ, hz⟩
  · obtain ⟨B, hB, h1⟩ := exists_base_code h hz
    refine ⟨upair B B, singleton_mem_fins hB, ∅, empty_mem_fins _, fun A ζ hA _ => ?_⟩
    obtain ⟨i, hi, h2⟩ := hA B (by simp)
    obtain ⟨k, i', hk, hi', h3⟩ := h1 A i (ord_mem_Vs isLim_omega hi) h2
    exact ⟨_, hp (hp hk hi') (hp h0 (hp h0 h0)), cval_base.trans h3⟩
  · obtain ⟨hzL, t, ht, s, hs, h1⟩ := mem_PDef.1 hz
    obtain ⟨N, hN, hs⟩ := mem_FinSeq.1 hs
    have hNf : N ∈ fins (omega : V) := mem_fins_of_subset (self_mem_fins hN) (isOrd_omega.1 N hN)
    obtain ⟨f, hf, hf'⟩ := exists_fn_of_mem_omega (R := fun j p => pfst p ∈ fins Γ ∧ psnd p ∈ fins β ∧ ∀ A ζ, (∀ B, B ∈ pfst p → ∃ i, i ∈ (omega : V) ∧ app A i = B) →
        (∀ ξ, ξ ∈ psnd p → ∃ i, i ∈ (omega : V) ∧ app ζ i = ξ) → ∃ c, c ∈ Vs (omega : V) ∧ cval R Γ A ζ c = app s j) hN fun j hj => by
      obtain ⟨a, ha, b, hb, h2⟩ := ih β hβ (hα.mem hβ) _ (hs.app_mem hj)
      exact ⟨opair a b, by simpa using ha, by simpa using hb, by simpa using h2⟩
    refine ⟨bigU N fun j => pfst (app f j), fins_bigU (by prove_def) hNf fun j hj => (hf' j hj).1, (bigU N fun j => psnd (app f j)) ∪ upair β β,
      union_mem_fins (fins_bigU (by prove_def) hNf fun j hj => fins_mono (hα.1 β hβ) _ (hf' j hj).2.1) (singleton_mem_fins hβ), fun A ζ hA hζ => ?_⟩
    obtain ⟨g, hg, hg'⟩ := exists_fn_of_mem_omega (R := fun j c => c ∈ Vs (omega : V) ∧ cval R Γ A ζ c = app s j) hN fun j hj =>
      (hf' j hj).2.2 A ζ (fun B hB => hA B ((mem_bigU).2 ⟨j, hj, hB⟩)) fun ξ hξ => hζ ξ (mem_union.2 (.inl ((mem_bigU).2 ⟨j, hj, hξ⟩)))
    obtain ⟨i, hi, hiβ⟩ := hζ β (by simp)
    have hgV : g ∈ Vs (omega : V) := FinSeq_subset_Vs_omega (mem_FinSeq.2 ⟨N, hN, hg.isFunc fun j hj => (hg' j hj).1⟩)
    refine ⟨opair (opair ∅ ∅) (opair i (opair t g)), hp (hp h0 h0) (hp (ord_mem_Vs isLim_omega hi) (hp ht hgV)), ?_⟩
    rw [cval_eq hg, hiβ, show lam N (fun j => cval R Γ A ζ (app g j)) = s from (isFn_lam N).ext hs.isFn fun j hj => by rw [app_lam hj]; exact (hg' j hj).2]
    refine ext fun u => ?_
    rw [mem_union, mem_sep, mem_cbase]
    constructor
    · rintro (⟨-, h2⟩ | ⟨h2, h3⟩)
      · have h4 : ∀ k : ℕ, (∅ : V) = succ (num k) → False := fun k h => notMem_empty (num k) (h ▸ mem_succ.2 (.inr rfl))
        rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2
        · exact (notMem_empty _ h2.2).elim
        · exact (h4 0 h2.1).elim
        · exact (h4 1 h2.1).elim
        · exact (h4 2 h2.1).elim
        · exact (h4 3 h2.1).elim
        · exact (h4 4 h2.1).elim
        · exact (h4 5 h2.1).elim
      · exact (h1 u h2).2 h3
    · exact fun h2 => .inr ⟨hzL u h2, (h1 u (hzL u h2)).1 h2⟩

/-! ### The least sequence of ordinals -/

/-- The value of the code `c` at the sequence `ζ ∈ θ^m` is a subset of `R` that is not in `Γ`. -/
def BadS (R Γ A c m θ ζ : V) : Prop := IsFunc ζ m θ ∧ cval R Γ A ζ c ⊆ R ∧ cval R Γ A ζ c ∉ Γ

@[defn] protected theorem DP.badS {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => BadS (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold BadS; prove_def

/-- `ζ` is the least sequence with `BadS`: its bound `θ` is least, and `ζ` is the first one in the lexicographic order of `θ^m`. -/
def IsLow (R Γ A c m θ ζ : V) : Prop := IsOrd θ ∧ BadS R Γ A c m θ ζ ∧ (∀ θ', θ' ∈ θ → ¬ ∃ ζ', BadS R Γ A c m θ' ζ') ∧
  ∀ ζ', BadS R Γ A c m θ ζ' → ζ' = ζ ∨ ∃ k, k ∈ m ∧ rst ζ' k = rst ζ k ∧ app ζ k ∈ app ζ' k

@[defn] protected theorem DP.isLow {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => IsLow (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold IsLow; prove_def

/-- `y` belongs to the value of the code `c` at the least sequence of ordinals for which the value is a subset of `R` outside `Γ`. -/
def InBad (R Γ A c m y : V) : Prop := ∃ θ ζ, IsLow R Γ A c m θ ζ ∧ y ∈ cval R Γ A ζ c

@[defn] protected theorem DP.inBad {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => InBad (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold InBad; prove_def

variable {c m : V}

theorem rst_eq_of_mem {f g x i k : V} (hf : IsFn f x) (hg : IsFn g x) (hi : i ⊆ x) (hk : k ∈ i) (hki : k ⊆ i) (h : rst f i = rst g i) :
    rst f k = rst g k ∧ app f k = app g k :=
  ⟨(hf.rst fun z hz => hi z (hki z hz)).ext (hg.rst fun z hz => hi z (hki z hz)) fun u hu => by
    rw [hf.app_rst (fun z hz => hi z (hki z hz)) hu, hg.app_rst (fun z hz => hi z (hki z hz)) hu, ← hf.app_rst hi (hki u hu), h, hg.app_rst hi (hki u hu)],
   by rw [← hf.app_rst hi hk, h, hg.app_rst hi hk]⟩

theorem exists_isLow (hm : m ∈ (omega : V)) {θ ζ : V} (hθ : IsOrd θ) (h : BadS R Γ A c m θ ζ) : ∃ θ ζ, IsLow R Γ A c m θ ζ := by
  obtain ⟨θ, hθ, ⟨ζ₀, h₀⟩, hmin⟩ := hθ.exists_least (P := fun θ => ∃ ζ, BadS R Γ A c m θ ζ) ⟨ζ, h⟩
  have hmo := isOrd_of_mem_omega hm
  have key : ∀ i, i ∈ (omega : V) → i ⊆ m → ∃ ζ, BadS R Γ A c m θ ζ ∧ ∀ ζ', BadS R Γ A c m θ ζ' → rst ζ' i = rst ζ i ∨ ∃ k, k ∈ i ∧ rst ζ' k = rst ζ k ∧ app ζ k ∈ app ζ' k := by
    refine fun i hi => omega_induction (P := fun i => i ⊆ m → ∃ ζ, BadS R Γ A c m θ ζ ∧ ∀ ζ', BadS R Γ A c m θ ζ' → rst ζ' i = rst ζ i ∨
      ∃ k, k ∈ i ∧ rst ζ' k = rst ζ k ∧ app ζ k ∈ app ζ' k) (by prove_def) (fun h1 => ⟨ζ₀, h₀, fun ζ' h' => .inl ?_⟩) (fun i hi ih h1 => ?_) hi
    · exact (h'.1.isFn.rst h1).ext (h₀.1.isFn.rst h1) fun u hu => (notMem_empty u hu).elim
    · have him : i ∈ m := h1 i (by simp)
      have hio := isOrd_of_mem_omega hi
      have him' : i ⊆ m := fun z hz => h1 z (mem_succ.2 (.inl hz))
      obtain ⟨ζ₁, h2, h3⟩ := ih him'
      obtain ⟨ξ, hξ, ⟨ζ, h4, h5, rfl⟩, h6⟩ := (hθ.mem (h2.1.app_mem him)).exists_least (P := fun ξ => ∃ ζ, BadS R Γ A c m θ ζ ∧ rst ζ i = rst ζ₁ i ∧ app ζ i = ξ) ⟨ζ₁, h2, rfl, rfl⟩
      refine ⟨ζ, h4, fun ζ' h' => ?_⟩
      rcases h3 ζ' h' with h7 | ⟨k, hk, h7, h8⟩
      · rcases (hθ.mem (h'.1.app_mem him)).trichotomy hξ with h9 | h9 | h9
        · exact (h6 _ h9 ⟨ζ', h', h7, rfl⟩).elim
        · refine .inl ((h'.1.isFn.rst h1).ext (h4.1.isFn.rst h1) fun u hu => ?_)
          rw [h'.1.isFn.app_rst h1 hu, h4.1.isFn.app_rst h1 hu]
          rcases mem_succ.1 hu with hu | rfl
          · rw [← h'.1.isFn.app_rst him' hu, h7, ← h5, h4.1.isFn.app_rst him' hu]
          · exact h9
        · exact .inr ⟨i, by simp, h7.trans h5.symm, h9⟩
      · obtain ⟨h9, h10⟩ := rst_eq_of_mem h4.1.isFn h2.1.isFn him' hk (hio.1 k hk) h5
        exact .inr ⟨k, mem_succ.2 (.inl hk), h7.trans h9.symm, h10 ▸ h8⟩
  obtain ⟨ζ, h1, h2⟩ := key m hm (Subset.refl m)
  have h3 : ∀ {ζ}, BadS R Γ A c m θ ζ → rst ζ m = ζ := fun h => (h.1.isFn.rst (Subset.refl m)).ext h.1.isFn fun u hu => h.1.isFn.app_rst (Subset.refl m) hu
  exact ⟨θ, ζ, hθ, h1, hmin, fun ζ' h' => (h2 ζ' h').imp_left fun h4 => by rwa [h3 h', h3 h1] at h4⟩

theorem IsLow.unique (hm : m ∈ (omega : V)) {θ θ' ζ ζ' : V} (h : IsLow R Γ A c m θ ζ) (h' : IsLow R Γ A c m θ' ζ') : ζ = ζ' := by
  obtain rfl : θ = θ' := by
    rcases h.1.trichotomy h'.1 with h1 | h1 | h1
    · exact (h'.2.2.1 θ h1 ⟨ζ, h.2.1⟩).elim
    · exact h1
    · exact (h.2.2.1 θ' h1 ⟨ζ', h'.2.1⟩).elim
  rcases h'.2.2.2 ζ h.2.1 with h1 | ⟨k, hk, h1, h2⟩
  · exact h1
  rcases h.2.2.2 ζ' h'.2.1 with h3 | ⟨l, hl, h3, h4⟩
  · exact h3.symm
  have hmo := isOrd_of_mem_omega hm
  have hf := h.2.1.1.isFn; have hf' := h'.2.1.1.isFn
  rcases (hmo.mem hk).trichotomy (hmo.mem hl) with h5 | h5 | h5
  · have := (rst_eq_of_mem hf' hf (hmo.1 l hl) h5 ((hmo.mem hl).1 k h5) h3).2
    exact (mem_irrefl _ (this ▸ h2)).elim
  · subst h5; exact (mem_irrefl _ ((h.1.mem (h.2.1.1.app_mem hk)).trans h4 h2)).elim
  · have := (rst_eq_of_mem hf hf' (hmo.1 k hk) h5 ((hmo.mem hk).1 l h5) h1).2
    exact (mem_irrefl _ (this ▸ h4)).elim

/-- **A counterexample without ordinals.** If some subset of `R` in `L(R, Γ)` is not in `Γ`, then there is one of the form `{y : InBad R Γ A c m y}`. -/
theorem exists_inBad (h : IsCodeBase R Γ) {B : V} (hB : InL (opair R Γ) B) (hBR : B ⊆ R) (hBΓ : B ∉ Γ) :
    ∃ N, N ∈ (omega : V) ∧ ∃ A c m, IsFunc A N Γ ∧ c ∈ Vs (omega : V) ∧ m ∈ (omega : V) ∧ ∀ B', (∀ y, y ∈ B' ↔ InBad R Γ A c m y) → B' ⊆ R ∧ B' ∉ Γ := by
  obtain ⟨α, hα, hB⟩ := hB
  obtain ⟨a, ha, b, hb, h1⟩ := exists_code h hα B hB
  obtain ⟨N, hN, A, hA, hAa⟩ := exists_fin_enum ha
  obtain ⟨m, hm, ζ, hζ, hζb⟩ := exists_fin_enum hb
  have hen : ∀ {N f x X : V}, N ∈ (omega : V) → IsFunc f N X → ∀ {y}, y ∈ ran f → ∃ i, i ∈ (omega : V) ∧ app f i = y := fun hN hf y hy => by
    obtain ⟨i, hi⟩ := mem_ran.1 hy
    have h2 := (opair_mem_prod.1 (hf.1 _ hi)).1
    exact ⟨i, isOrd_omega.1 _ hN i h2, ((hf.opair_mem_iff h2).1 hi).symm⟩
  obtain ⟨c, hc, h2⟩ := h1 A ζ (fun B hB => hen (x := ∅) hN hA (hAa ▸ hB)) fun ξ hξ => hen (x := ∅) hm hζ (hζb ▸ hξ)
  obtain ⟨θ, ζ', h3⟩ := exists_isLow (R := R) (Γ := Γ) (A := A) (c := c) hm hα ⟨hζ, by rw [h2]; exact hBR, by rw [h2]; exact hBΓ⟩
  refine ⟨N, hN, A, c, m, hA, hc, hm, fun B' hB' => ?_⟩
  rw [show B' = cval R Γ A ζ' c from ext fun y => (hB' y).trans ⟨fun ⟨_, _, h4, h5⟩ => (h4.unique hm h3) ▸ h5, fun h4 => ⟨θ, ζ', h3, h4⟩⟩]
  exact h3.2.1.2

end Defs

/-! ### Absoluteness -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

@[simp] theorem map_cbase (R Γ A k i : W) : e (cbase R Γ A k i) = cbase (e R) (e Γ) (e A) (e k) (e i) := by
  have h0 : ∀ {x y : W}, e x = e y ↔ x = y := e.eq_iff
  rw [cbase, e.map_sep (P' := fun u => (e k = ∅ ∧ u ∈ e i) ∨ (e k = succ ∅ ∧ u ∈ app (e A) (e i)) ∨ (e k = succ (succ ∅) ∧ u ∈ sUnion (app (e A) (e i))) ∨
    (e k = succ (succ (succ ∅)) ∧ u ∈ opair (e R) (e Γ)) ∨ (e k = succ (succ (succ (succ ∅))) ∧ u = e R) ∨
    (e k = succ (succ (succ (succ (succ ∅)))) ∧ (u = e R ∨ u = e Γ)) ∨ (e k = succ (succ (succ (succ (succ (succ ∅))))) ∧ u ∈ e Γ)) fun u _ => ?_, cbase]
  · simp
  · rw [← e.map_empty]; simp only [← e.map_succ, ← e.map_app, ← e.map_sUnion, ← e.map_opair, e.mem_iff, e.eq_iff]

@[simp] theorem map_cval (R Γ A ζ c : W) : e (cval R Γ A ζ c) = cval (e R) (e Γ) (e A) (e ζ) (e c) := by
  refine e.map_recT (fun c g => ?_) c
  rw [cstep, map_union, map_cbase, e.map_pfst, e.map_pfst, e.map_psnd, e.map_pfst, cstep]
  congr 1
  rw [e.map_sep (P' := fun x => snoc (lam (dom (psnd (psnd (psnd (e c))))) fun j => app (e g) (app (psnd (psnd (psnd (e c)))) j)) x ∈
    Sat (Lv (opair (e R) (e Γ)) (app (e ζ) (pfst (psnd (e c))))) (pfst (psnd (psnd (e c))))) fun x _ => ?_]
  · simp
  · rw [← e.mem_iff, map_snoc, map_Sat, map_Lv, e.map_lam (F' := fun j => app (e g) (app (psnd (psnd (psnd (e c)))) j)) fun j _ => by simp]
    simp

theorem badS_iff {R Γ A c m θ ζ : W} : BadS (e R) (e Γ) (e A) (e c) (e m) (e θ) (e ζ) ↔ BadS R Γ A c m θ ζ := by
  unfold BadS; rw [← e.map_cval, e.isFunc_iff, e.subset_iff, e.mem_iff]

/-- The least sequence with `BadS` is the same in all transitive models that contain the parameters. -/
theorem isLow_iff {R Γ A c m θ ζ : W} (hm : m ∈ (omega : W)) : IsLow (e R) (e Γ) (e A) (e c) (e m) (e θ) (e ζ) ↔ IsLow R Γ A c m θ ζ := by
  have h0 : ∀ {θ : W} {ζ' : U}, BadS (e R) (e Γ) (e A) (e c) (e m) (e θ) ζ' → ∃ ζ₀, ζ' = e ζ₀ := fun h =>
    let ⟨ζ₀, _, h1⟩ := e.exists_fin_func hm h.1; ⟨ζ₀, h1⟩
  unfold IsLow
  rw [e.isOrd_iff, e.badS_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ⟨fun h θ' hθ' ⟨ζ', h1⟩ => h _ (e.mem_iff.2 hθ') ⟨_, e.badS_iff.2 h1⟩, fun h θ' hθ' ⟨ζ', h1⟩ => ?_⟩
    ⟨fun h ζ' h1 => ?_, fun h ζ' h1 => ?_⟩
  · obtain ⟨θ', hθ₀, rfl⟩ := e.mem_map.1 hθ'
    obtain ⟨ζ', rfl⟩ := h0 h1
    exact h _ hθ₀ ⟨_, e.badS_iff.1 h1⟩
  · rcases h _ (e.badS_iff.2 h1) with h2 | ⟨k, hk, h2, h3⟩
    · exact .inl (e.eq_iff.1 h2)
    · obtain ⟨k, hk₀, rfl⟩ := e.mem_map.1 hk
      rw [← e.map_rst, ← e.map_rst, e.eq_iff] at h2
      rw [← e.map_app, ← e.map_app, e.mem_iff] at h3
      exact .inr ⟨k, hk₀, h2, h3⟩
  · obtain ⟨ζ', rfl⟩ := h0 h1
    rcases h _ (e.badS_iff.1 h1) with h2 | ⟨k, hk, h2, h3⟩
    · exact .inl (e.eq_iff.2 h2)
    · refine .inr ⟨e k, e.mem_iff.2 hk, ?_, ?_⟩
      · rw [← e.map_rst, ← e.map_rst, h2]
      · rw [← e.map_app, ← e.map_app, e.mem_iff]; exact h3

/-- **Absoluteness of the counterexample**, for transitive models with the same ordinals. -/
theorem inBad_iff (hO : ∀ α : U, IsOrd α → ∃ β, e β = α) {R Γ A c m y : W} (hm : m ∈ (omega : W)) :
    InBad (e R) (e Γ) (e A) (e c) (e m) (e y) ↔ InBad R Γ A c m y := by
  constructor
  · rintro ⟨θ, ζ, h1, h2⟩
    obtain ⟨θ, rfl⟩ := hO θ h1.1
    obtain ⟨ζ, -, rfl⟩ := e.exists_fin_func hm h1.2.1.1
    exact ⟨θ, ζ, (e.isLow_iff hm).1 h1, by rwa [← e.map_cval, e.mem_iff] at h2⟩
  · rintro ⟨θ, ζ, h1, h2⟩
    exact ⟨e θ, e ζ, (e.isLow_iff hm).2 h1, by rwa [← e.map_cval, e.mem_iff]⟩

end EndEmb

/-! ### Uniform definability -/

section Uniform

variable {n : ℕ}

@[defnu] protected theorem UT.tc {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => tc (f A c) := by unfold SetModel.tc; prove_up

@[defnu] protected theorem UT.Sat {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => Sat (f A c) (g A c) := by
  unfold SetModel.Sat recT recU; prove_up

@[defnu] protected theorem UT.Lv {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => Lv (f A c) (g A c) := by
  unfold SetModel.Lv; prove_up

@[defnu] protected theorem UT.cbase {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UT fun A c => cbase (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.cbase; prove_up

@[defnu] protected theorem UT.cstep {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) (h₆ : UT f₆) :
    UT fun A c => cstep (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by unfold SetModel.cstep; prove_up

@[defnu] protected theorem UT.cval {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UT fun A c => cval (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.cval recT recU; prove_up

end Uniform

theorem UP.inBad : UP.{u} fun _ (c : Fin 6 → _) => InBad (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by unfold InBad IsLow BadS; prove_up

end SetModel
