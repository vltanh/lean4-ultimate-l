module

public import UltimateL.Basic.Determinacy.AxiomOfDeterminacy
public import UltimateL.Basic.Determinacy.ImagesOfReals

/-!
# The coding lemma

Universal sets of reals relative to two predicates, the recursion theorem, and the coding lemma of Moschovakis, in models of ZF.

* `Uc A C e`: the set of reals with the code `e` relative to the sets of reals `A` and `C`, which are used positively. It is a section of the least fixed point `Un A C` of clauses for the
  operations that the coding lemma needs (`mem_Un`, `mem_Uc_mk_zero` to `mem_Uc_mk_four`).
* `recursion`: the recursion theorem. For each `d` there is a code `e` with `Uc A C e = Uc A C (cf d e)`, the same for all `A` and `C`.
* `fib X π β`, `abv X π β`: the reals of `X` at which `π` has the value `β`, and the reals outside `X` or with a value above `β`. `cds l π e`: the set of the `β ∈ l` for which the set with the
  code `e` relative to `fib X π β` and `abv X π β` is not empty.
* `exists_code_of_cdet`: the coding lemma for an abstract family of predicates. It needs the determinacy of one game only, with the payoff `cdPay`.
* `coding`, `coding_set`: the uniform coding lemma and the coding lemma for a function `π` from a set of reals to an ordinal. `exists_cds`: every subset of `l` is `cds l π e` for some real `e`.
  Each of them needs one determined game, with the payoff `cdO`. The versions under AD are `AD.coding`, `AD.coding_set`, `AD.exists_cds`; `AD.isImR_power` is a consequence for power sets.

One formula defines each of these operations in all models of ZF. An end embedding between models of ZF with the same reals preserves them (`EndEmb.map_Un`, `EndEmb.map_Uc`, `EndEmb.map_cds`).

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Section 3.
* Y. N. Moschovakis, *Descriptive set theory*, 7D.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {n : ℕ}

@[defnu] protected theorem UT.num : ∀ k : ℕ, UT fun (A : ZModel.{u}) (_ : Fin n → A) => (num k : A)
  | 0 => UT.empty
  | k + 1 => (UT.num k).succ

/-! ### Universal sets -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The clauses for the statement that `p` is in the set with the code `e`; a premise "`q` is in the set with the code `c`" is written `jn c q ∈ X`. -/
def StC (A C X e p : V) : Prop :=
  (tg e = num 0 ∧ ∃ y, y ∈ Rl V ∧ jn (cf (odd e) y) p ∈ X) ∨
    (tg e = num 1 ∧ ∃ z, z ∈ A ∧ jn (cf (odd e) (mk (num 2) (jn e z))) p ∈ X) ∨
      (tg e = num 2 ∧ odd (odd e) ∈ C ∧ jn (evn (odd e)) p ∈ X) ∨
        (tg e = num 3 ∧ ((evn (odd e) ∈ A ∧ p = evn (odd (odd e))) ∨ jn (odd (odd (odd e))) p ∈ X)) ∨
          (tg e = num 4 ∧ jn (cf (odd e) e) p ∈ X)

@[defn] protected theorem DP.stC {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => StC (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.StC; prove_def

/-- One step of the inductive definition of the universal sets. -/
noncomputable def St (A C X : V) : V := sep (Rl V) fun w => StC A C X (evn w) (odd w)

@[defn] protected theorem DT.St {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => St (f c) (g c) (h c) := by
  unfold SetModel.St; prove_def

/-- The stage `n` of the inductive definition of the universal sets. -/
noncomputable def Us (A C n : V) : V := natRec ∅ (fun _ X => St A C X) n

@[defn] protected theorem DT.Us {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => Us (f c) (g c) (h c) := by
  unfold SetModel.Us; prove_def

/-- The least fixed point of the clauses `StC A C`. -/
noncomputable def Un (A C : V) : V := sep (Rl V) fun w => ∃ n, n ∈ (omega : V) ∧ w ∈ Us A C n

@[defn] protected theorem DT.Un {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => Un (f c) (g c) := by unfold SetModel.Un; prove_def

/-- The set of reals with the code `e`, relative to the sets of reals `A` and `C`. -/
noncomputable def Uc (A C e : V) : V := sep (Rl V) fun p => jn e p ∈ Un A C

@[defn] protected theorem DT.Uc {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => Uc (f c) (g c) (h c) := by
  unfold SetModel.Uc; prove_def

variable {A A' C C' X Y e p q w x y z d : V}

theorem StC.mono (hA : A ⊆ A') (hC : C ⊆ C') (hX : X ⊆ Y) (h : StC A C X e p) : StC A' C' Y e p := by
  rcases h with ⟨h, y, hy, h1⟩ | ⟨h, z, hz, h1⟩ | ⟨h, h1, h2⟩ | ⟨h, ⟨h1, h2⟩ | h1⟩ | ⟨h, h1⟩
  · exact .inl ⟨h, y, hy, hX _ h1⟩
  · exact .inr (.inl ⟨h, z, hA z hz, hX _ h1⟩)
  · exact .inr (.inr (.inl ⟨h, hC _ h1, hX _ h2⟩))
  · exact .inr (.inr (.inr (.inl ⟨h, .inl ⟨hA _ h1, h2⟩⟩)))
  · exact .inr (.inr (.inr (.inl ⟨h, .inr (hX _ h1)⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h, hX _ h1⟩)))

theorem mem_St : w ∈ St A C X ↔ w ∈ Rl V ∧ StC A C X (evn w) (odd w) := mem_sep

theorem St_mono (hA : A ⊆ A') (hC : C ⊆ C') (hX : X ⊆ Y) : St A C X ⊆ St A' C' Y := fun _ hw =>
  mem_St.2 ⟨(mem_St.1 hw).1, (mem_St.1 hw).2.mono hA hC hX⟩

theorem Us_empty (A C : V) : Us A C ∅ = ∅ := natRec_empty (by prove_def)

theorem Us_succ (A C : V) {n : V} (hn : n ∈ (omega : V)) : Us A C (succ n) = St A C (Us A C n) := natRec_succ (H := fun _ X => St A C X) (by prove_def) hn

theorem mem_Un' : w ∈ Un A C ↔ ∃ n, n ∈ (omega : V) ∧ w ∈ Us A C n := by
  rw [Un, mem_sep]
  refine and_iff_right_of_imp fun ⟨n, hn, h⟩ => ?_
  rcases omega_cases hn with rfl | ⟨m, hm, rfl⟩
  · rw [Us_empty] at h; exact (notMem_empty _ h).elim
  · rw [Us_succ A C hm] at h; exact (mem_St.1 h).1

theorem Us_subset_Un {n : V} (hn : n ∈ (omega : V)) : Us A C n ⊆ Un A C := fun _ hw => mem_Un'.2 ⟨n, hn, hw⟩

/-- `Un A C` is a fixed point of the clauses. -/
theorem mem_Un : w ∈ Un A C ↔ w ∈ St A C (Un A C) := by
  constructor
  · intro h
    obtain ⟨n, hn, h⟩ := mem_Un'.1 h
    rcases omega_cases hn with rfl | ⟨m, hm, rfl⟩
    · rw [Us_empty] at h; exact (notMem_empty _ h).elim
    · rw [Us_succ A C hm] at h
      exact St_mono (Subset.refl _) (Subset.refl _) (Us_subset_Un hm) _ h
  · intro h
    obtain ⟨hw, h⟩ := mem_St.1 h
    have key : (∃ n, n ∈ (omega : V) ∧ StC A C (Us A C n) (evn w) (odd w)) → w ∈ Un A C := fun ⟨n, hn, h⟩ =>
      mem_Un'.2 ⟨succ n, succ_mem_omega hn, by rw [Us_succ A C hn]; exact mem_St.2 ⟨hw, h⟩⟩
    refine key ?_
    rcases h with ⟨h, y, hy, h1⟩ | ⟨h, z, hz, h1⟩ | ⟨h, h1, h2⟩ | ⟨h, ⟨h1, h2⟩ | h1⟩ | ⟨h, h1⟩
    · obtain ⟨n, hn, h1⟩ := mem_Un'.1 h1
      exact ⟨n, hn, .inl ⟨h, y, hy, h1⟩⟩
    · obtain ⟨n, hn, h1⟩ := mem_Un'.1 h1
      exact ⟨n, hn, .inr (.inl ⟨h, z, hz, h1⟩)⟩
    · obtain ⟨n, hn, h2⟩ := mem_Un'.1 h2
      exact ⟨n, hn, .inr (.inr (.inl ⟨h, h1, h2⟩))⟩
    · exact ⟨∅, empty_mem_omega, .inr (.inr (.inr (.inl ⟨h, .inl ⟨h1, h2⟩⟩)))⟩
    · obtain ⟨n, hn, h1⟩ := mem_Un'.1 h1
      exact ⟨n, hn, .inr (.inr (.inr (.inl ⟨h, .inr h1⟩)))⟩
    · obtain ⟨n, hn, h1⟩ := mem_Un'.1 h1
      exact ⟨n, hn, .inr (.inr (.inr (.inr ⟨h, h1⟩)))⟩

/-- `Un A C` is the least set that is closed under the clauses. -/
theorem Un_subset (h : St A C X ⊆ X) : Un A C ⊆ X := fun w hw => by
  obtain ⟨n, hn, hw⟩ := mem_Un'.1 hw
  refine omega_induction (P := fun n => Us A C n ⊆ X) (by prove_def) (by rw [Us_empty]; exact fun z hz => (notMem_empty z hz).elim) (fun n hn ih => ?_) hn w hw
  rw [Us_succ A C hn]
  exact Subset.trans (St_mono (Subset.refl _) (Subset.refl _) ih) h

theorem mem_Uc : p ∈ Uc A C e ↔ p ∈ Rl V ∧ jn e p ∈ Un A C := mem_sep

theorem Uc_subset (A C e : V) : Uc A C e ⊆ Rl V := fun _ h => (mem_Uc.1 h).1

/-- The predicates are used positively. -/
theorem Uc_mono (hA : A ⊆ A') (hC : C ⊆ C') : Uc A C e ⊆ Uc A' C' e := fun _ hp =>
  mem_Uc.2 ⟨(mem_Uc.1 hp).1, Un_subset (fun _ hw => mem_Un.2 (St_mono hA hC (Subset.refl _) _ hw)) _ (mem_Uc.1 hp).2⟩

theorem mem_Uc_iff (he : e ∈ Rl V) (hp : p ∈ Rl V) : p ∈ Uc A C e ↔ StC A C (Un A C) e p := by
  rw [mem_Uc, and_iff_right hp, mem_Un, mem_St, and_iff_right (jn_mem he hp), evn_jn he hp, odd_jn he hp]

theorem jn_mem_Un (hp : p ∈ Rl V) : jn e p ∈ Un A C ↔ p ∈ Uc A C e := by rw [mem_Uc, and_iff_right hp]

theorem num_eq_iff {i j : ℕ} : (num i : V) = num j ↔ i = j := ⟨num_inj, fun h => h ▸ rfl⟩

/-- The set with the code `mk 0 d` is the union of the sets with the codes `cf d y`, for all reals `y`. -/
theorem mem_Uc_mk_zero (hd : d ∈ Rl V) : p ∈ Uc A C (mk (num 0) d) ↔ ∃ y, y ∈ Rl V ∧ p ∈ Uc A C (cf d y) := by
  by_cases hp : p ∈ Rl V
  · have h0 := num_mem_omega (V := V) 0
    rw [mem_Uc_iff (mk_mem h0 hd) hp, StC, tg_mk h0 hd, odd_mk h0 hd]
    simp [num_eq_iff, jn_mem_Un hp]
  · exact ⟨fun h => (hp (Uc_subset _ _ _ _ h)).elim, fun ⟨_, _, h⟩ => (hp (Uc_subset _ _ _ _ h)).elim⟩

/-- The set with the code `e = mk 1 d` is the union of the sets with the codes `cf d (mk 2 (jn e z))`, for `z` in the first predicate. -/
theorem mem_Uc_mk_one (hd : d ∈ Rl V) : p ∈ Uc A C (mk (num 1) d) ↔ ∃ z, z ∈ A ∧ p ∈ Uc A C (cf d (mk (num 2) (jn (mk (num 1) d) z))) := by
  by_cases hp : p ∈ Rl V
  · have h0 := num_mem_omega (V := V) 1
    rw [mem_Uc_iff (mk_mem h0 hd) hp, StC, tg_mk h0 hd, odd_mk h0 hd]
    simp [num_eq_iff, jn_mem_Un hp]
  · exact ⟨fun h => (hp (Uc_subset _ _ _ _ h)).elim, fun ⟨_, _, h⟩ => (hp (Uc_subset _ _ _ _ h)).elim⟩

/-- The set with the code `mk 2 (jn e z)` is the set with the code `e` if `z` is in the second predicate, and empty if not. -/
theorem mem_Uc_mk_two (he : e ∈ Rl V) (hz : z ∈ Rl V) : p ∈ Uc A C (mk (num 2) (jn e z)) ↔ z ∈ C ∧ p ∈ Uc A C e := by
  by_cases hp : p ∈ Rl V
  · have h0 := num_mem_omega (V := V) 2
    have hd := jn_mem he hz
    rw [mem_Uc_iff (mk_mem h0 hd) hp, StC, tg_mk h0 hd, odd_mk h0 hd, evn_jn he hz, odd_jn he hz]
    simp [num_eq_iff, jn_mem_Un hp]
  · exact ⟨fun h => (hp (Uc_subset _ _ _ _ h)).elim, fun ⟨_, h⟩ => (hp (Uc_subset _ _ _ _ h)).elim⟩

/-- The set with the code `mk 3 (jn x (jn q e))` is the set with the code `e`, with the point `q` added if `x` is in the first predicate. -/
theorem mem_Uc_mk_three (hx : x ∈ Rl V) (hq : q ∈ Rl V) (he : e ∈ Rl V) :
    p ∈ Uc A C (mk (num 3) (jn x (jn q e))) ↔ (x ∈ A ∧ p = q) ∨ p ∈ Uc A C e := by
  by_cases hp : p ∈ Rl V
  · have h0 := num_mem_omega (V := V) 3
    have hd := jn_mem hx (jn_mem hq he)
    rw [mem_Uc_iff (mk_mem h0 hd) hp, StC, tg_mk h0 hd, odd_mk h0 hd, evn_jn hx (jn_mem hq he), odd_jn hx (jn_mem hq he), evn_jn hq he, odd_jn hq he]
    simp [num_eq_iff, jn_mem_Un hp]
  · refine ⟨fun h => (hp (Uc_subset _ _ _ _ h)).elim, ?_⟩
    rintro (⟨-, rfl⟩ | h)
    · exact (hp hq).elim
    · exact (hp (Uc_subset _ _ _ _ h)).elim

/-- The set with the code `e = mk 4 d` is the set with the code `cf d e`. -/
theorem mem_Uc_mk_four (hd : d ∈ Rl V) : p ∈ Uc A C (mk (num 4) d) ↔ p ∈ Uc A C (cf d (mk (num 4) d)) := by
  by_cases hp : p ∈ Rl V
  · have h0 := num_mem_omega (V := V) 4
    rw [mem_Uc_iff (mk_mem h0 hd) hp, StC, tg_mk h0 hd, odd_mk h0 hd]
    simp [num_eq_iff, jn_mem_Un hp]
  · exact ⟨fun h => (hp (Uc_subset _ _ _ _ h)).elim, fun h => (hp (Uc_subset _ _ _ _ h)).elim⟩

/-- **The recursion theorem.** The code does not depend on the predicates. -/
theorem recursion (hd : d ∈ Rl V) : ∃ e, e ∈ Rl V ∧ ∀ A C : V, Uc A C e = Uc A C (cf d e) :=
  ⟨mk (num 4) d, mk_mem (num_mem_omega 4) hd, fun _ _ => SetModel.ext fun _ => mem_Uc_mk_four hd⟩

/-! ### The sections of a function with ordinal values -/

/-- The section of the function `π` on `X` at the value `β`. -/
noncomputable def fib (X π β : V) : V := sep X fun x => app π x = β

@[defn] protected theorem DT.fib {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => fib (f c) (g c) (h c) := by
  unfold SetModel.fib; prove_def

/-- The set of the reals outside `X` and of the reals at which the function `π` on `X` has a value above `β`. -/
noncomputable def abv (X π β : V) : V := sep (Rl V) fun x => x ∉ X ∨ β ∈ app π x

@[defn] protected theorem DT.abv {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => abv (f c) (g c) (h c) := by
  unfold SetModel.abv; prove_def

/-- The subset of `l` with the code `e`, for a function `π` from a set of reals onto `l`: the set of the `β ∈ l` at which the sections with the code `e` are not empty. -/
noncomputable def cds (l π e : V) : V := sep l fun β => ∃ p, p ∈ Uc (fib (dom π) π β) (abv (dom π) π β) e

@[defn] protected theorem DT.cds {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => cds (f c) (g c) (h c) := by
  unfold SetModel.cds; prove_def

variable {l π β : V}

theorem mem_fib : x ∈ fib X π β ↔ x ∈ X ∧ app π x = β := mem_sep

theorem mem_abv : x ∈ abv X π β ↔ x ∈ Rl V ∧ (x ∉ X ∨ β ∈ app π x) := mem_sep

theorem mem_abv_of_mem (hX : X ⊆ Rl V) (hx : x ∈ X) : x ∈ abv X π β ↔ β ∈ app π x := by
  rw [mem_abv, and_iff_right (hX x hx), or_iff_right (not_not.2 hx)]

theorem fib_subset (X π β : V) : fib X π β ⊆ X := fun _ hx => (mem_fib.1 hx).1

theorem abv_subset (X π β : V) : abv X π β ⊆ Rl V := fun _ hx => (mem_abv.1 hx).1

theorem mem_cds (hπ : IsFunc π X l) : β ∈ cds l π e ↔ β ∈ l ∧ ∃ p, p ∈ Uc (fib X π β) (abv X π β) e := by
  rw [cds, mem_sep, hπ.dom_eq]

theorem cds_subset (l π e : V) : cds l π e ⊆ l := fun _ h => ((mem_sep).1 h).1

end Defs

/-! ### The abstract coding lemma -/

section Abstract

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The code `e` is good: for all `i ∈ I`, the set with the code `e` relative to `A_i` and `C_i` is a subset of `B_i`. -/
def CdG (I A C B e : V) : Prop := e ∈ Rl V ∧ ∀ i, i ∈ I → Uc (app A i) (app C i) e ⊆ app B i

@[defn] protected theorem DP.cdG {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => CdG (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.CdG; prove_def

/-- The code `e` fails at `i ∈ J`: the set with the code `e` relative to `A_i` and `C_i` does not meet `T_i`. -/
def CdF (J A C T e i : V) : Prop := i ∈ J ∧ ∀ p, p ∈ Uc (app A i) (app C i) e → p ∉ app T i

@[defn] protected theorem DP.cdF {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => CdF (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.CdF; prove_def

/-- The payoff of the coding game. The first player has to play a good code. If the code of the second player is good as well, it has to fail at some `i` that is not above a failure of the
code of the first player, in the order `R`. -/
noncomputable def cdPay (I J R A C B T : V) : V := sep (Rl V) fun w =>
  CdG I A C B (evn w) ∧ (CdG I A C B (odd w) → ∃ i, CdF J A C T (odd w) i ∧ ∀ j, CdF J A C T (evn w) j → opair j i ∉ R)

@[defn] protected theorem DT.cdPay {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆)
    (h₇ : DT f₇) : DT fun c => cdPay (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.cdPay; prove_def

variable {I J R A C B T : V}

theorem cdPay_subset (I J R A C B T : V) : cdPay I J R A C B T ⊆ Rl V := fun _ h => ((mem_sep).1 h).1

theorem jn_mem_cdPay {x y : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) : jn x y ∈ cdPay I J R A C B T ↔
    CdG I A C B x ∧ (CdG I A C B y → ∃ i, CdF J A C T y i ∧ ∀ j, CdF J A C T x j → opair j i ∉ R) := by
  rw [cdPay, mem_sep, and_iff_right (jn_mem hx hy), evn_jn hx hy, odd_jn hx hy]

/-- **The abstract coding lemma.** The sets `A_i`, `C_i`, `B_i` and `T_i` are given for the `i` in a set `I` with a well-founded total relation `R`, and `J ⊆ I`. If the coding game is
determined, there is a code `e` such that for all `i ∈ I` the set with the code `e` relative to `A_i` and `C_i` is a subset of `B_i`, and for all `i ∈ J` it meets `T_i`. -/
theorem exists_code_of_cdet (hdet : CDet (cdPay I J R A C B T)) (hJ : J ⊆ I) (hA : ∀ i, i ∈ I → app A i ⊆ Rl V)
    (tri : ∀ i, i ∈ I → ∀ j, j ∈ I → opair i j ∈ R ∨ i = j ∨ opair j i ∈ R) (wf : ∀ S, S ⊆ I → (∃ i, i ∈ S) → ∃ i, i ∈ S ∧ ∀ j, j ∈ S → opair j i ∉ R)
    (H1 : ∀ i j z, i ∈ I → j ∈ I → z ∈ app A i → z ∈ app C j → opair j i ∈ R ∨ Rl V ⊆ app B j)
    (H2 : ∀ i j z, i ∈ J → j ∈ J → z ∈ app A i → opair j i ∈ R → z ∈ app C j)
    (H3 : ∀ i, i ∈ J → ∃ x p, x ∈ app A i ∧ p ∈ app T i ∧ p ∈ Rl V ∧ ∀ j, j ∈ I → x ∈ app A j → p ∈ app B j) :
    ∃ e, e ∈ Rl V ∧ (∀ i, i ∈ I → Uc (app A i) (app C i) e ⊆ app B i) ∧ ∀ i, i ∈ J → ∃ p, p ∈ Uc (app A i) (app C i) e ∧ p ∈ app T i := by
  by_contra hcon
  -- a good code has a least failure
  have hfail : ∀ e, CdG I A C B e → ∃ i, CdF J A C T e i ∧ ∀ j, CdF J A C T e j → opair j i ∉ R := fun e he => by
    have hm : ∀ i, i ∈ sep I (fun i => CdF J A C T e i) ↔ i ∈ I ∧ CdF J A C T e i := fun i => mem_sep
    obtain ⟨i, hi, h1⟩ := wf (sep I fun i => CdF J A C T e i) (fun i hi => ((hm i).1 hi).1) (by
      by_contra h
      refine hcon ⟨e, he.1, he.2, fun i hi => ?_⟩
      by_contra h1
      exact h ⟨i, (hm i).2 ⟨hJ i hi, hi, fun p hp hpT => h1 ⟨p, hp, hpT⟩⟩⟩)
    exact ⟨i, ((hm i).1 hi).2, fun j hj => h1 j ((hm j).2 ⟨hJ j hj.1, hj⟩)⟩
  rcases hdet with ⟨d, hd, -, h⟩ | ⟨d, hd, -, h⟩
  · -- the first player wins: the union of its codes, with one more point
    have hg : ∀ y, y ∈ Rl V → CdG I A C B (cf d y) := fun y hy => ((jn_mem_cdPay (cf_mem hd hy) hy).1 (h y hy)).1
    have he₁ : mk (num 0) d ∈ Rl V := mk_mem (num_mem_omega 0) hd
    have hG₁ : CdG I A C B (mk (num 0) d) := ⟨he₁, fun i hi p hp => by
      obtain ⟨y, hy, h1⟩ := (mem_Uc_mk_zero hd).1 hp
      exact (hg y hy).2 i hi p h1⟩
    obtain ⟨i₀, hi₀, hleast⟩ := hfail _ hG₁
    have hF₀ : ∀ y, y ∈ Rl V → CdF J A C T (cf d y) i₀ := fun y hy => ⟨hi₀.1, fun p hp => hi₀.2 p ((mem_Uc_mk_zero hd).2 ⟨y, hy, hp⟩)⟩
    obtain ⟨x, p, hx, hpT, hp, hpB⟩ := H3 i₀ hi₀.1
    have hxR := hA i₀ (hJ i₀ hi₀.1) x hx
    have hy : mk (num 3) (jn x (jn p (mk (num 0) d))) ∈ Rl V := mk_mem (num_mem_omega 3) (jn_mem hxR (jn_mem hp he₁))
    have hU : ∀ {A C q : V}, q ∈ Uc A C (mk (num 3) (jn x (jn p (mk (num 0) d)))) ↔ (x ∈ A ∧ q = p) ∨ q ∈ Uc A C (mk (num 0) d) := mem_Uc_mk_three hxR hp he₁
    generalize mk (num 3) (jn x (jn p (mk (num 0) d))) = y at hy hU
    have hGy : CdG I A C B y := ⟨hy, fun j hj q hq => by
      rcases hU.1 hq with ⟨h1, rfl⟩ | h1
      · exact hpB j hj h1
      · exact hG₁.2 j hj q h1⟩
    obtain ⟨i, hi, h1⟩ := ((jn_mem_cdPay (cf_mem hd hy) hy).1 (h y hy)).2 hGy
    have h2 : CdF J A C T (mk (num 0) d) i := ⟨hi.1, fun q hq => hi.2 q (hU.2 (.inr hq))⟩
    rcases tri i₀ (hJ _ hi₀.1) i (hJ _ hi.1) with h3 | rfl | h3
    · exact h1 i₀ (hF₀ y hy) h3
    · exact hi.2 p (hU.2 (.inl ⟨hx, rfl⟩)) hpT
    · exact hleast i h2 h3
  · -- the second player wins: a code that refers to itself
    have h2 : ∀ x, CdG I A C B x → CdG I A C B (cf d x) ∧ ∀ i, CdF J A C T (cf d x) i → ∃ j, CdF J A C T x j ∧ opair j i ∈ R := fun x hx => by
      have h1 := mt (jn_mem_cdPay hx.1 (cf_mem hd hx.1)).2 (h x hx.1)
      rw [and_iff_right hx, Classical.not_imp] at h1
      refine ⟨h1.1, fun i hi => ?_⟩
      by_contra h3
      exact h1.2 ⟨i, hi, fun j hj hji => h3 ⟨j, hj, hji⟩⟩
    have he : mk (num 1) d ∈ Rl V := mk_mem (num_mem_omega 1) hd
    have hU : ∀ {A C q : V}, q ∈ Uc A C (mk (num 1) d) ↔ ∃ z, z ∈ A ∧ q ∈ Uc A C (cf d (mk (num 2) (jn (mk (num 1) d) z))) := mem_Uc_mk_one hd
    generalize mk (num 1) d = e at he hU
    have hh : ∀ {z}, z ∈ Rl V → mk (num 2) (jn e z) ∈ Rl V := fun hz => mk_mem (num_mem_omega 2) (jn_mem he hz)
    have hUh : ∀ {A C q z : V}, z ∈ Rl V → (q ∈ Uc A C (mk (num 2) (jn e z)) ↔ z ∈ C ∧ q ∈ Uc A C e) := fun hz => mem_Uc_mk_two he hz
    have hG : CdG I A C B e := by
      by_contra hne
      have hm : ∀ i, i ∈ sep I (fun i => ¬ Uc (app A i) (app C i) e ⊆ app B i) ↔ i ∈ I ∧ ¬ Uc (app A i) (app C i) e ⊆ app B i := fun i => mem_sep
      obtain ⟨i₀, hi₀, hleast⟩ := wf (sep I fun i => ¬ Uc (app A i) (app C i) e ⊆ app B i) (fun i hi => ((hm i).1 hi).1) (by
        by_contra h3
        exact hne ⟨he, fun i hi => by_contra fun h4 => h3 ⟨i, (hm i).2 ⟨hi, h4⟩⟩⟩)
      obtain ⟨hi₀I, h3⟩ := (hm i₀).1 hi₀
      refine h3 fun q hq => ?_
      obtain ⟨z, hz, hq⟩ := hU.1 hq
      have hzR := hA i₀ hi₀I z hz
      refine (h2 _ ⟨hh hzR, fun j hj p hp => ?_⟩).1.2 i₀ hi₀I q hq
      obtain ⟨hzC, hp⟩ := (hUh hzR).1 hp
      rcases H1 i₀ j z hi₀I hj hz hzC with h4 | h4
      · by_contra h5
        exact hleast j ((hm j).2 ⟨hj, fun h6 => h5 (h6 p hp)⟩) h4
      · exact h4 p (Uc_subset _ _ _ p hp)
    obtain ⟨i₀, hi₀, hleast⟩ := hfail e hG
    obtain ⟨z, p, hz, -⟩ := H3 i₀ hi₀.1
    have hzR := hA i₀ (hJ _ hi₀.1) z hz
    obtain ⟨j, hj, hji⟩ := (h2 _ ⟨hh hzR, fun j hj p hp => hG.2 j hj p ((hUh hzR).1 hp).2⟩).2 i₀ ⟨hi₀.1, fun q hq => hi₀.2 q (hU.2 ⟨z, hz, hq⟩)⟩
    exact hleast j ⟨hj.1, fun q hq => hj.2 q ((hUh hzR).2 ⟨H2 i₀ j z hi₀.1 hj.1 hz hji, hq⟩)⟩ hji

end Abstract

/-! ### The coding lemma -/

section Coding

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The payoff of the game for the coding lemma, for the function `π` from the set of reals `X` to the ordinal `l` and the set `Z` of reals. -/
noncomputable def cdO (X l π Z : V) : V :=
  cdPay l (sep l fun β => ∃ p, p ∈ Z ∧ evn p ∈ fib X π β) (sep (prod l l) fun q => pfst q ∈ psnd q) (lam l fun β => fib X π β) (lam l fun β => abv X π β)
    (lam l fun β => sep Z fun p => evn p ∈ fib X π β) (lam l fun _ => Rl V)

@[defn] protected theorem DT.cdO {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DT fun c => cdO (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.cdO; prove_def

/-- The set of the reals whose first half has a value in `S` under the function `π` on `X`. -/
noncomputable def cdZ (X π S : V) : V := sep (Rl V) fun p => evn p ∈ X ∧ app π (evn p) ∈ S

@[defn] protected theorem DT.cdZ {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => cdZ (f c) (g c) (h c) := by
  unfold SetModel.cdZ; prove_def

/-- The set of the reals `p` that belong to the set with the code `e` relative to the predicates for the value of `π` at the first half of `p`. -/
noncomputable def cdS (X π e : V) : V := sep (Rl V) fun p => evn p ∈ X ∧ p ∈ Uc (fib X π (app π (evn p))) (abv X π (app π (evn p))) e

@[defn] protected theorem DT.cdS {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => cdS (f c) (g c) (h c) := by
  unfold SetModel.cdS; prove_def

variable {X l π Z S : V}

theorem cdO_subset (X l π Z : V) : cdO X l π Z ⊆ Rl V := cdPay_subset _ _ _ _ _ _ _

theorem mem_cdZ {p : V} : p ∈ cdZ X π S ↔ p ∈ Rl V ∧ evn p ∈ X ∧ app π (evn p) ∈ S := mem_sep

theorem mem_cdS {p e : V} : p ∈ cdS X π e ↔ p ∈ Rl V ∧ evn p ∈ X ∧ p ∈ Uc (fib X π (app π (evn p))) (abv X π (app π (evn p))) e := mem_sep

section

variable (hX : X ⊆ Rl V) (hl : IsOrd l) (hπ : IsFunc π X l)
include hX hl hπ

omit hπ in
/-- **The uniform coding lemma.** Let `X` be a set of reals, `l` an ordinal, `π` a function, and `Z` a set of reals, read as pairs. There is a code `e` such that for each `β ∈ l` the set
with the code `e` relative to `fib X π β` and `abv X π β` is a subset of the section `{p ∈ Z : evn p ∈ X ∧ π (evn p) = β}`, and not empty if the section is not empty. -/
theorem coding (hZ : Z ⊆ Rl V) (hdet : CDet (cdO X l π Z)) : ∃ e, e ∈ Rl V ∧ ∀ β, β ∈ l →
    (∀ p, p ∈ Uc (fib X π β) (abv X π β) e → p ∈ Z ∧ evn p ∈ fib X π β) ∧
      ((∃ p, p ∈ Z ∧ evn p ∈ fib X π β) → ∃ p, p ∈ Uc (fib X π β) (abv X π β) e) := by
  have hA : ∀ {β}, β ∈ l → app (lam l fun β => fib X π β) β = fib X π β := fun h => app_lam h
  have hC : ∀ {β}, β ∈ l → app (lam l fun β => abv X π β) β = abv X π β := fun h => app_lam h
  have hB : ∀ {β}, β ∈ l → app (lam l fun β => sep Z fun p => evn p ∈ fib X π β) β = sep Z fun p => evn p ∈ fib X π β := fun h => app_lam h
  have hB' : ∀ {β p}, p ∈ sep Z (fun p => evn p ∈ fib X π β) ↔ p ∈ Z ∧ evn p ∈ fib X π β := mem_sep
  have hT : ∀ {β}, β ∈ l → app (lam l fun _ => Rl V) β = Rl V := fun h => app_lam h
  have hJ : ∀ {β}, β ∈ sep l (fun β => ∃ p, p ∈ Z ∧ evn p ∈ fib X π β) ↔ β ∈ l ∧ ∃ p, p ∈ Z ∧ evn p ∈ fib X π β := mem_sep
  have hR : ∀ {α β}, α ∈ l → β ∈ l → (opair α β ∈ sep (prod l l) (fun q => pfst q ∈ psnd q) ↔ α ∈ β) := fun hα hβ => by
    rw [mem_sep, opair_mem_prod, pfst_opair, psnd_opair, and_iff_right ⟨hα, hβ⟩]
  obtain ⟨e, he, h1, h2⟩ := exists_code_of_cdet hdet (fun β h => (hJ.1 h).1) (fun β h => by rw [hA h]; exact Subset.trans (fib_subset _ _ _) hX)
    (fun α hα β hβ => by rw [hR hα hβ, hR hβ hα]; exact (hl.mem hα).trichotomy (hl.mem hβ))
    (fun S hS ⟨α, hα⟩ => by
      obtain ⟨β, hβ, h, hmin⟩ := (hl.mem (hS α hα)).exists_least (P := fun β => β ∈ S) hα
      exact ⟨β, h, fun γ hγ => by rw [hR (hS γ hγ) (hS β h)]; exact fun h3 => hmin γ h3 hγ⟩)
    (fun β γ z hβ hγ hz hz' => .inl (by
      rw [hA hβ, mem_fib] at hz
      rw [hC hγ, mem_abv_of_mem hX hz.1, hz.2] at hz'
      exact (hR hγ hβ).2 hz'))
    (fun β γ z hβ hγ hz h => by
      rw [hR (hJ.1 hγ).1 (hJ.1 hβ).1] at h
      rw [hA (hJ.1 hβ).1, mem_fib] at hz
      rwa [hC (hJ.1 hγ).1, mem_abv_of_mem hX hz.1, hz.2])
    (fun β hβ => by
      obtain ⟨hβ, p, hp, h⟩ := hJ.1 hβ
      refine ⟨evn p, p, by rwa [hA hβ], by rw [hT hβ]; exact hZ p hp, hZ p hp, fun γ hγ h' => ?_⟩
      rw [hA hγ] at h'
      rw [hB hγ]; exact hB'.2 ⟨hp, h'⟩)
  refine ⟨e, he, fun β hβ => ⟨fun p hp => ?_, fun h => ?_⟩⟩
  · have h3 := h1 β hβ
    rw [hA hβ, hC hβ, hB hβ] at h3
    exact hB'.1 (h3 p hp)
  · obtain ⟨p, hp, -⟩ := h2 β (hJ.2 ⟨hβ, h⟩)
    rw [hA hβ, hC hβ] at hp
    exact ⟨p, hp⟩

/-- **The coding lemma.** There is a code `e` such that `cdS X π e` is a subset of `Z` that meets the same sections of `π` as `Z`. -/
theorem coding_set (hZ : Z ⊆ Rl V) (hdet : CDet (cdO X l π Z)) : ∃ e, e ∈ Rl V ∧ cdS X π e ⊆ Z ∧
    ∀ p, p ∈ Z → evn p ∈ X → ∃ q, q ∈ cdS X π e ∧ app π (evn q) = app π (evn p) := by
  obtain ⟨e, he, h⟩ := coding hX hl hZ hdet
  refine ⟨e, he, fun p hp => ?_, fun p hp hpX => ?_⟩
  · obtain ⟨-, hpX, hp⟩ := mem_cdS.1 hp
    exact ((h _ (hπ.app_mem hpX)).1 p hp).1
  · have hβ := hπ.app_mem hpX
    obtain ⟨q, hq⟩ := (h _ hβ).2 ⟨p, hp, mem_fib.2 ⟨hpX, rfl⟩⟩
    obtain ⟨hqX, h1⟩ := mem_fib.1 ((h _ hβ).1 q hq).2
    exact ⟨q, mem_cdS.2 ⟨Uc_subset _ _ _ _ hq, hqX, by rwa [h1]⟩, h1⟩

/-- **Every subset of `l` has a code**, if `π` maps the set `X` of reals onto `l` and the game for this subset is determined. -/
theorem exists_cds (hs : ∀ β, β ∈ l → ∃ x, x ∈ X ∧ app π x = β) (hS : S ⊆ l) (hdet : CDet (cdO X l π (cdZ X π S))) : ∃ e, e ∈ Rl V ∧ cds l π e = S := by
  obtain ⟨e, he, h⟩ := coding hX hl (Z := cdZ X π S) (fun p hp => (mem_cdZ.1 hp).1) hdet
  refine ⟨e, he, SetModel.ext fun β => ?_⟩
  rw [mem_cds hπ]
  constructor
  · rintro ⟨hβ, p, hp⟩
    obtain ⟨h1, h2⟩ := (h β hβ).1 p hp
    rw [← (mem_fib.1 h2).2]
    exact (mem_cdZ.1 h1).2.2
  · intro hβ
    refine ⟨hS β hβ, (h β (hS β hβ)).2 ?_⟩
    obtain ⟨x, hx, rfl⟩ := hs β (hS β hβ)
    have hxR := hX x hx
    exact ⟨jn x x, mem_cdZ.2 ⟨jn_mem hxR hxR, by rw [evn_jn hxR hxR]; exact ⟨hx, hβ⟩⟩, by rw [evn_jn hxR hxR]; exact mem_fib.2 ⟨hx, rfl⟩⟩

end

/-- **The uniform coding lemma** under AD. -/
theorem AD.coding (h : AD V) (hX : X ⊆ Rl V) (hl : IsOrd l) (hZ : Z ⊆ Rl V) : ∃ e, e ∈ Rl V ∧ ∀ β, β ∈ l →
    (∀ p, p ∈ Uc (fib X π β) (abv X π β) e → p ∈ Z ∧ evn p ∈ fib X π β) ∧
      ((∃ p, p ∈ Z ∧ evn p ∈ fib X π β) → ∃ p, p ∈ Uc (fib X π β) (abv X π β) e) :=
  SetModel.coding hX hl hZ (h.codes (cdO_subset _ _ _ _))

/-- **The coding lemma** under AD. -/
theorem AD.coding_set (h : AD V) (hX : X ⊆ Rl V) (hl : IsOrd l) (hπ : IsFunc π X l) (hZ : Z ⊆ Rl V) : ∃ e, e ∈ Rl V ∧ cdS X π e ⊆ Z ∧
    ∀ p, p ∈ Z → evn p ∈ X → ∃ q, q ∈ cdS X π e ∧ app π (evn q) = app π (evn p) :=
  SetModel.coding_set hX hl hπ hZ (h.codes (cdO_subset _ _ _ _))

/-- **Codes of the subsets of an ordinal** under AD, for a map of a set of reals onto the ordinal. -/
theorem AD.exists_cds (h : AD V) (hX : X ⊆ Rl V) (hl : IsOrd l) (hπ : IsFunc π X l) (hs : ∀ β, β ∈ l → ∃ x, x ∈ X ∧ app π x = β) (hS : S ⊆ l) :
    ∃ e, e ∈ Rl V ∧ cds l π e = S :=
  SetModel.exists_cds hX hl hπ hs hS (h.codes (cdO_subset _ _ _ _))

/-- **The power set of an ordinal that is an image of the reals is an image of the reals**, under AD. -/
theorem AD.isImR_power (h : AD V) (hl : IsOrd l) (h' : IsImR l) : IsImR (power l) := by
  obtain ⟨π, hπ, hs⟩ := h'
  exact isImR_of (F := fun e => cds l π e) (fun e _ => mem_power.2 (cds_subset l π e)) fun S hS => h.exists_cds (Subset.refl _) hl hπ hs (mem_power.1 hS)

end Coding

/-! ### Uniform definitions -/

section Uniform

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.stC {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => StC (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.StC; prove_up

@[defnu] protected theorem UT.St (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => St (f A c) (g A c) (h A c) := by unfold SetModel.St; prove_up

@[defnu] protected theorem UT.Us (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => Us (f A c) (g A c) (h A c) := by unfold SetModel.Us; prove_up

@[defnu] protected theorem UT.Un (hf : UT f) (hg : UT g) : UT fun A c => Un (f A c) (g A c) := by unfold SetModel.Un; prove_up

@[defnu] protected theorem UT.Uc (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => Uc (f A c) (g A c) (h A c) := by unfold SetModel.Uc; prove_up

@[defnu] protected theorem UP.cdG {f₁ f₂ f₃ f₄ f₅ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅) :
    UP fun A c => CdG (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by unfold SetModel.CdG; prove_up

@[defnu] protected theorem UP.cdF {f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅)
    (h₆ : UT f₆) : UP fun A c => CdF (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by unfold SetModel.CdF; prove_up

@[defnu] protected theorem UT.cdPay {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) (h₅ : UT f₅)
    (h₆ : UT f₆) (h₇ : UT f₇) : UT fun A c => cdPay (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) := by unfold SetModel.cdPay; prove_up

@[defnu] protected theorem UT.fib (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => fib (f A c) (g A c) (h A c) := by unfold SetModel.fib; prove_up

@[defnu] protected theorem UT.abv (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => abv (f A c) (g A c) (h A c) := by unfold SetModel.abv; prove_up

@[defnu] protected theorem UT.cdZ (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => cdZ (f A c) (g A c) (h A c) := by unfold SetModel.cdZ; prove_up

@[defnu] protected theorem UT.cdS (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => cdS (f A c) (g A c) (h A c) := by unfold SetModel.cdS; prove_up

@[defnu] protected theorem UT.cdO {f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₁ : UT f₁) (h₂ : UT f₂) (h₃ : UT f₃) (h₄ : UT f₄) :
    UT fun A c => cdO (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by unfold SetModel.cdO; prove_up

@[defnu] protected theorem UT.cds (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => cds (f A c) (g A c) (h A c) := by unfold SetModel.cds; prove_up

end Uniform

/-! ### Absoluteness -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

@[simp] theorem map_num : ∀ k : ℕ, e (num k) = num k
  | 0 => e.map_empty
  | k + 1 => (e.map_succ _).trans (congrArg succ (map_num k))

variable (hR : e (Rl W) = Rl U)

include hR

/-- The clauses are absolute between models with the same reals. -/
theorem stC_iff {A C X d p : W} (hA : A ⊆ Rl W) (hd : d ∈ Rl W) (hp : p ∈ Rl W) : StC (e A) (e C) (e X) (e d) (e p) ↔ StC A C X d p := by
  have hod := odd_mem hd
  have h1 : ∀ {c q : W}, c ∈ Rl W → q ∈ Rl W → (jn (e c) (e q) ∈ e X ↔ jn c q ∈ X) := fun hc hq => by rw [← e.map_jn hc hq, e.mem_iff]
  have h2 : ∀ k : ℕ, tg (e d) = num k ↔ tg d = num k := fun k => by rw [← e.map_tg, ← e.map_num k, e.eq_iff]
  unfold StC
  refine or_congr (and_congr (h2 _) ?_) (or_congr (and_congr (h2 _) ?_) (or_congr (and_congr (h2 _) (and_congr ?_ ?_)) (or_congr (and_congr (h2 _) (or_congr ?_ ?_))
    (and_congr (h2 _) ?_))))
  · rw [← hR, e.exists_mem (P := fun y => jn (cf (odd (e d)) y) (e p) ∈ e X)]
    refine exists_congr fun y => and_congr_right fun hy => ?_
    rw [← e.map_odd, ← e.map_cf, h1 (cf_mem hod hy) hp]
  · rw [e.exists_mem (P := fun z => jn (cf (odd (e d)) (SetModel.mk (num 2) (jn (e d) z))) (e p) ∈ e X)]
    refine exists_congr fun z => and_congr_right fun hz => ?_
    have h3 := jn_mem hd (hA z hz)
    rw [← e.map_jn hd (hA z hz), ← e.map_num 2, ← e.map_mk (num_mem_omega 2) h3, ← e.map_odd, ← e.map_cf, h1 (cf_mem hod (mk_mem (num_mem_omega 2) h3)) hp]
  · rw [← e.map_odd, ← e.map_odd, e.mem_iff]
  · rw [← e.map_odd, ← e.map_evn, h1 (evn_mem hod) hp]
  · rw [← e.map_odd, ← e.map_evn, ← e.map_odd, ← e.map_evn, e.mem_iff, e.eq_iff]
  · rw [← e.map_odd, ← e.map_odd, ← e.map_odd, h1 (odd_mem (odd_mem hod)) hp]
  · rw [← e.map_odd, ← e.map_cf, h1 (cf_mem hod hd) hp]

theorem map_St {A : W} (C X : W) (hA : A ⊆ Rl W) : e (St A C X) = St (e A) (e C) (e X) := by
  rw [St, e.map_sep (P' := fun w => StC (e A) (e C) (e X) (evn w) (odd w)) fun w hw => by rw [← e.map_evn, ← e.map_odd, e.stC_iff hR hA (evn_mem hw) (odd_mem hw)], hR]
  rfl

theorem map_Us {A : W} (C n : W) (hA : A ⊆ Rl W) : e (Us A C n) = Us (e A) (e C) (e n) := by
  rw [Us, e.map_natRec (H' := fun _ X => St (e A) (e C) X) fun _ X => e.map_St hR C X hA, e.map_empty]; rfl

/-- **The universal sets are absolute** between models of ZF with the same reals. -/
theorem map_Un {A : W} (C : W) (hA : A ⊆ Rl W) : e (Un A C) = Un (e A) (e C) := by
  rw [Un, e.map_sep (P' := fun w => ∃ n, n ∈ (omega : U) ∧ w ∈ Us (e A) (e C) n) fun w _ => ?_, hR]
  · rfl
  · rw [← e.map_omega, e.exists_mem (P := fun n => e w ∈ Us (e A) (e C) n)]
    exact exists_congr fun n => and_congr_right fun _ => by rw [← e.map_Us hR C n hA, e.mem_iff]

theorem map_Uc {A d : W} (C : W) (hA : A ⊆ Rl W) (hd : d ∈ Rl W) : e (Uc A C d) = Uc (e A) (e C) (e d) := by
  rw [Uc, e.map_sep (P' := fun p => jn (e d) p ∈ Un (e A) (e C)) fun p hp => by rw [← e.map_Un hR C hA, ← e.map_jn hd hp, e.mem_iff], hR]
  rfl

omit hR in
@[simp] theorem map_fib (X π β : W) : e (fib X π β) = fib (e X) (e π) (e β) :=
  e.map_sep (P' := fun x => app (e π) x = e β) fun x _ => by rw [← e.map_app, e.eq_iff]

theorem map_abv (X π β : W) : e (abv X π β) = abv (e X) (e π) (e β) := by
  rw [abv, e.map_sep (P' := fun x => x ∉ e X ∨ e β ∈ app (e π) x) fun x _ => by rw [← e.map_app, e.mem_iff, e.mem_iff], hR]; rfl

/-- **The coded subsets of an ordinal are absolute** between models of ZF with the same reals. -/
theorem map_cds {l π d : W} (hπ : dom π ⊆ Rl W) (hd : d ∈ Rl W) : e (cds l π d) = cds (e l) (e π) (e d) := by
  refine e.map_sep (P' := fun β => ∃ p, p ∈ Uc (fib (dom (e π)) (e π) β) (abv (dom (e π)) (e π) β) (e d)) fun β _ => ?_
  rw [← e.map_dom, ← e.map_fib, ← e.map_abv hR, ← e.map_Uc hR _ (Subset.trans (fib_subset _ _ _) hπ) hd]
  exact ⟨fun ⟨p, hp⟩ => let ⟨w, hw, _⟩ := e.mem_map.1 hp; ⟨w, hw⟩, fun ⟨p, hp⟩ => ⟨e p, e.mem_iff.2 hp⟩⟩

end EndEmb

end SetModel
