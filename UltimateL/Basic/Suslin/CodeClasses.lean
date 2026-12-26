module

public import UltimateL.Basic.Suslin.InfinitaryCodes
public import UltimateL.Basic.Determinacy.KunenMeasures
public import UltimateL.Basic.Determinacy.MeasureCoding

/-!
# Classes of the nodes of a code at a real

Let `S` be a code on `l` and `x` a real. `sgR x` is the countable set of the reals that are computed from `x`. The *trace* of a node `i` at `x` is the set `trN S x i` of the reals in `sgR x` at
which `i` is true, and its *class* `clN S x i` is the pair of the trace and of the set `faN S x i` of the traces of the successors (which is empty for the atoms).

* `AD.clN_countable`: under AD there are countably many classes at each real.
* `IsIndexing κ S l g I`: for `κ = ω₁`, the function `g` on the reals has values below `κ`, the number `app I (opair x i)` of the node `i` at `x` is an element of `app g x`, both depend only
  on the degree of `x`, and nodes with the same number at `x` have the same class at `x`. Nodes of the same class may have different numbers, and not every element of `app g x` has to be a
  number.
* `AD.isIndexing_std`: the *standard indexing* `ixN S l` numbers the classes by the order of their first nodes, with the bound `gmN S l`.

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 11.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Traces and classes -/

/-- The set of the reals that are computed from the real `x`. -/
noncomputable def sgR (x : V) : V := sep (Rl V) fun z => Dg z x

@[defn] protected theorem DT.sgR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => sgR (f c) := by unfold SetModel.sgR; prove_def

/-- The trace at `x` of the node `i` of the code `S`. -/
noncomputable def trN (S x i : V) : V := sep (sgR x) fun z => Tru S z i

@[defn] protected theorem DT.trN {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => trN (f c) (g c) (h c) := by
  unfold SetModel.trN; prove_def

/-- The set of the traces at `x` of the successors of the node `i` of the code `S`. It is empty if `i` is an atom. -/
noncomputable def faN (S x i : V) : V := repl (sep (app S i) fun _ => i ∉ (omega : V)) (trN S x)

@[defn] protected theorem DT.faN {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => faN (f c) (g c) (h c) := by
  unfold SetModel.faN; prove_def

/-- The class at `x` of the node `i` of the code `S`. -/
noncomputable def clN (S x i : V) : V := opair (trN S x i) (faN S x i)

@[defn] protected theorem DT.clN {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => clN (f c) (g c) (h c) := by
  unfold SetModel.clN; prove_def

variable {S l x y z i j κ g I : V}

theorem mem_sgR : z ∈ sgR x ↔ z ∈ Rl V ∧ Dg z x := mem_sep

theorem mem_trN : z ∈ trN S x i ↔ z ∈ sgR x ∧ Tru S z i := mem_sep

theorem mem_faN {t : V} : t ∈ faN S x i ↔ i ∉ (omega : V) ∧ ∃ a, a ∈ app S i ∧ t = trN S x a := by
  have h : ∀ a, a ∈ sep (app S i) (fun _ => i ∉ (omega : V)) ↔ a ∈ app S i ∧ i ∉ (omega : V) := fun a => mem_sep (by prove_def)
  rw [faN, mem_repl]
  simp only [h]
  exact ⟨fun ⟨a, ⟨h1, h2⟩, h3⟩ => ⟨h2, a, h1, h3⟩, fun ⟨h2, a, h1, h3⟩ => ⟨a, ⟨h1, h2⟩, h3⟩⟩

theorem sgR_countable (x : V) : sgR x ≼ᶜ omega := Dg.countable x

/-- The reals computed from two reals of the same degree are the same. -/
theorem sgR_congr (h : Dg x y) (h' : Dg y x) : sgR x = sgR y := SetModel.ext fun _ => by
  rw [mem_sgR, mem_sgR]; exact and_congr_right fun _ => ⟨fun h1 => h1.trans h, fun h1 => h1.trans h'⟩

theorem trN_congr (h : Dg x y) (h' : Dg y x) (S i : V) : trN S x i = trN S y i := by rw [trN, trN, sgR_congr h h']

theorem clN_congr (h : Dg x y) (h' : Dg y x) (S i : V) : clN S x i = clN S y i := by
  have h1 : ∀ i, trN S x i = trN S y i := trN_congr h h' S
  rw [clN, clN, h1]
  congr 1
  exact SetModel.ext fun t => by simp only [mem_faN, h1]

theorem power_omega_leC_reals : power (omega : V) ≼ᶜ Rl V := by
  refine leC_of (F := fun a => lam omega fun k => bit (k ∈ a)) (fun a _ => mem_Rl.2 ((isFn_lam _).isFunc fun k hk => ?_)) fun a b ha hb h => SetModel.ext fun k => ?_
  · rw [app_lam hk]; exact bit_mem _
  · have h1 : ∀ k, k ∈ (omega : V) → (k ∈ a ↔ k ∈ b) := fun k hk => by
      have h2 : app (lam omega fun k => bit (k ∈ a)) k = app (lam omega fun k => bit (k ∈ b)) k := by rw [h]
      rw [app_lam hk, app_lam hk] at h2
      rw [← bit_eq_one (V := V) (p := k ∈ a), h2, bit_eq_one]
    exact ⟨fun hk => (h1 k (mem_power.1 ha k hk)).1 hk, fun hk => (h1 k (mem_power.1 hb k hk)).2 hk⟩

theorem prod_reals_leC : prod (Rl V) (Rl V) ≼ᶜ Rl V := by
  refine leC_of (F := fun p => jn (pfst p) (psnd p)) (fun p hp => ?_) fun p q hp hq h => ?_
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hp
    rw [pfst_opair, psnd_opair]; exact jn_mem ha hb
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hp
    obtain ⟨a', b', ha', hb', rfl⟩ := mem_prod.1 hq
    simp only [pfst_opair, psnd_opair] at h
    obtain ⟨rfl, rfl⟩ := jn_inj ha hb ha' hb' h
    rfl

/-- **There are countably many classes at each real.** -/
theorem AD.clN_countable (h : AD V) (hS : IsCode S l) (x : V) : repl l (clN S x) ≼ᶜ omega := by
  have hl := hS.isOrd
  have hω : ∀ {a : V}, a ≼ᶜ omega → power a ≼ᶜ Rl V := fun ha => (power_leC ha).trans power_omega_leC_reals
  have h1 : repl l (trN S x) ≼ᶜ omega := h.leC_omega_of_leC_ord hl (repl_leC_of_leC_ord hl (.refl l)) ((leC_of_subset fun t ht => by
    obtain ⟨i, -, rfl⟩ := (mem_repl).1 ht
    exact mem_power.2 fun z hz => (mem_trN.1 hz).1).trans (hω (sgR_countable x)))
  have h2 : (omega : V) ≼ᶜ Rl V := leC_of (F := cstR) (fun _ hk => cstR_mem hk) fun a b _ _ h => by
    rw [← app_cstR (n := a) empty_mem_omega, h, app_cstR empty_mem_omega]
  refine h.leC_omega_of_leC_ord hl (repl_leC_of_leC_ord hl (.refl l)) ((leC_of_subset fun t ht => ?_).trans ((prod_leC (h1.trans h2) (hω h1)).trans prod_reals_leC))
  obtain ⟨i, hi, rfl⟩ := (mem_repl).1 ht
  refine opair_mem_prod.2 ⟨mem_repl_of_mem hi, mem_power.2 fun t ht => ?_⟩
  obtain ⟨-, a, ha, rfl⟩ := mem_faN.1 ht
  exact mem_repl_of_mem (hS.mem_of_mem hi ha)

/-! ### Indexings -/

/-- An *indexing* of the code `S` on `l`, for `κ = ω₁`: `app I (opair x i)` is the number of the node `i` at the real `x`. It is an element of the countable ordinal `app g x`, and both depend
only on the degree of `x`. Nodes with the same number at `x` have the same class at `x`. -/
structure IsIndexing (κ S l g I : V) : Prop where
  bd : g ∈ Fnd κ
  val : ∀ x i, x ∈ Rl V → i ∈ l → app I (opair x i) ∈ app g x
  inv : ∀ x y i, x ∈ Rl V → y ∈ Rl V → Dg x y → Dg y x → i ∈ l → app I (opair x i) = app I (opair y i)
  cls : ∀ x i j, x ∈ Rl V → i ∈ l → j ∈ l → app I (opair x i) = app I (opair x j) → clN S x i = clN S x j

theorem isIndexing_iff : IsIndexing κ S l g I ↔ g ∈ Fnd κ ∧ (∀ x i, x ∈ Rl V → i ∈ l → app I (opair x i) ∈ app g x) ∧
    (∀ x y i, x ∈ Rl V → y ∈ Rl V → Dg x y → Dg y x → i ∈ l → app I (opair x i) = app I (opair y i)) ∧
      ∀ x i j, x ∈ Rl V → i ∈ l → j ∈ l → app I (opair x i) = app I (opair x j) → clN S x i = clN S x j :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

@[defn] protected theorem DP.isIndexing {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => IsIndexing (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by simp only [isIndexing_iff]; prove_def

/-- The set of the first nodes of the classes at `x`. -/
noncomputable def fsN (S l x : V) : V := sep l fun i => ∀ j, j ∈ i → clN S x j ≠ clN S x i

@[defn] protected theorem DT.fsN {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => fsN (f c) (g c) (h c) := by
  unfold SetModel.fsN; prove_def

/-- The first node of the class of the node `i` at `x`. -/
noncomputable def frN (S x i : V) : V := lst fun j => clN S x j = clN S x i

@[defn] protected theorem DT.frN {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => frN (f c) (g c) (h c) := by
  unfold SetModel.frN; prove_def

/-- The order type of the set of the classes at each real, in the order of their first nodes. -/
noncomputable def gmN (S l : V) : V := lam (Rl V) fun x => col (fsN S l x) (fsN S l x)

@[defn] protected theorem DT.gmN {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => gmN (f c) (g c) := by unfold SetModel.gmN; prove_def

/-- The standard indexing of the code `S` on `l`: the classes are numbered in the order of their first nodes. -/
noncomputable def ixN (S l : V) : V := lam (prod (Rl V) l) fun p => col (fsN S l (pfst p)) (frN S (pfst p) (psnd p))

@[defn] protected theorem DT.ixN {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => ixN (f c) (g c) := by unfold SetModel.ixN; prove_def

theorem app_gmN (hx : x ∈ Rl V) : app (gmN S l) x = col (fsN S l x) (fsN S l x) := app_lam hx

theorem app_ixN (hx : x ∈ Rl V) (hi : i ∈ l) : app (ixN S l) (opair x i) = col (fsN S l x) (frN S x i) := by
  rw [ixN, app_lam (opair_mem_prod.2 ⟨hx, hi⟩), pfst_opair, psnd_opair]

theorem mem_fsN : i ∈ fsN S l x ↔ i ∈ l ∧ ∀ j, j ∈ i → clN S x j ≠ clN S x i := mem_sep

theorem frN_spec (hl : IsOrd l) (hi : i ∈ l) (S x : V) : frN S x i ∈ fsN S l x ∧ clN S x (frN S x i) = clN S x i := by
  obtain ⟨h1, h2, h3⟩ := lst_spec (P := fun j => clN S x j = clN S x i) (hl.mem hi) rfl
  have h4 : frN S x i ⊆ i := lst_subset (P := fun j => clN S x j = clN S x i) (hl.mem hi) rfl
  exact ⟨mem_fsN.2 ⟨h1.mem_of_subset_of_mem hl h4 hi, fun j hj h5 => h3 j hj (h5.trans h2)⟩, h2⟩

theorem ixN_inj_iff (hl : IsOrd l) (hx : x ∈ Rl V) (hi : i ∈ l) (hj : j ∈ l) : app (ixN S l) (opair x i) = app (ixN S l) (opair x j) ↔ clN S x i = clN S x j := by
  rw [app_ixN hx hi, app_ixN hx hj]
  have h1 : ∀ a, a ∈ fsN S l x → IsOrd a := fun a ha => hl.mem (mem_fsN.1 ha).1
  constructor
  · intro h
    rw [← (frN_spec hl hi S x).2, ← (frN_spec hl hj S x).2, (isExt_of_isOrd h1).col_inj (frN_spec hl hi S x).1 (frN_spec hl hj S x).1 h]
  · intro h; rw [frN, frN, h]

/-- **The standard indexing is an indexing.** -/
theorem AD.isIndexing_std (h : AD V) (hκ : IsOmega1 κ) (hS : IsCode S l) : IsIndexing κ S l (gmN S l) (ixN S l) := by
  have hl := hS.isOrd
  have hcg : ∀ x y, Dg x y → Dg y x → fsN S l x = fsN S l y := fun x y h1 h2 => by unfold fsN; simp only [clN_congr h1 h2]
  have h1 : ∀ x a, a ∈ fsN S l x → IsOrd a := fun x a ha => hl.mem (mem_fsN.1 ha).1
  refine ⟨mem_Fnd.2 ⟨(isFn_lam _).isFunc fun x hx => ?_, fun x hx y hy h2 h3 => by rw [app_gmN hx, app_gmN hy, hcg x y h2 h3]⟩, fun x i hx hi => ?_,
    fun x y i hx hy h2 h3 hi => ?_, fun x i j hx hi hj => (ixN_inj_iff hl hx hi hj).1⟩
  · rw [app_lam hx]
    have h4 : fsN S l x ≼ᶜ repl l (clN S x) := leC_of (F := fun i => clN S x i) (fun i hi => mem_repl_of_mem (mem_fsN.1 hi).1) fun i j hi hj h5 => by
      rcases (h1 x i hi).trichotomy (h1 x j hj) with h6 | h6 | h6
      · exact ((mem_fsN.1 hj).2 i h6 h5).elim
      · exact h6
      · exact ((mem_fsN.1 hi).2 j h6 h5.symm).elim
    refine (hκ.2 _).2 ⟨isOrd_otp (h1 x), (leC_of_bij (F := fun y => col (fsN S l x) y) (fun z hz => ?_) fun a b ha hb => (isExt_of_isOrd (h1 x)).col_inj ha hb).trans
      (h4.trans (h.clN_countable hS x))⟩
    obtain ⟨y, hy, -, rfl⟩ := mem_col.1 hz
    exact ⟨y, hy, rfl⟩
  · rw [app_gmN hx, app_ixN hx hi]
    exact col_mem_col (frN_spec hl hi S x).1 (frN_spec hl hi S x).1
  · rw [app_ixN hx hi, app_ixN hy hi, hcg x y h2 h3, frN, frN]
    simp only [clN_congr h2 h3]

end SetModel
