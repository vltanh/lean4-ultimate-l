module

public import UltimateL.Basic.SetTheory.Cardinals

/-!
# Products and unions of small sets

* `omega_prod_leC`: `ω × ω` injects into `ω`, by Cantor's enumeration of the pairs along diagonals.
* `not_power_leC`: the power set of a set does not inject into the set.
* `SmallCard κ`: `κ` is an uncountable regular cardinal such that the product of two sets of size less
  than `κ` has size less than `κ`. The inaccessible cardinals have this property. In a model of ZFC the first
  uncountable cardinal has it as well, and the union of fewer than `κ` sets of size less than `κ` has size
  less than `κ`.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### The enumeration of `ω × ω` -/

/-- The sum of natural numbers. -/
noncomputable def addN (m k : V) : V := recV (fun k g => m ∪ bigU k fun j => succ (app g j)) k

theorem addN_eq (m k : V) : addN m k = m ∪ bigU k fun j => succ (addN m j) := by
  refine (recV_eq (H := fun k g => m ∪ bigU k fun j => succ (app g j)) k).trans
    (congrArg _ (bigU_congr fun η hη => ?_))
  rw [app_lam hη (by prove_def)]; rfl

theorem addN_zero (m : V) : addN m ∅ = m := by
  rw [addN_eq]; exact ext fun z => by
    rw [mem_union, mem_bigU (by unfold addN; prove_def)]
    simp

theorem mem_addN_succ {m k : V} : addN m (succ k) = addN m k ∪ succ (addN m k) := by
  rw [addN_eq m (succ k)]
  have h : ∀ k, ∀ z, z ∈ (bigU k fun j => succ (addN m j)) ↔ ∃ j, j ∈ k ∧ z ∈ succ (addN m j) :=
    fun k z => mem_bigU (by unfold addN; prove_def)
  refine ext fun z => ?_
  rw [mem_union, h, mem_union]
  conv_rhs => rw [addN_eq m k, mem_union, h]
  constructor
  · rintro (h1 | ⟨j, hj, h1⟩)
    · exact .inl (.inl h1)
    · rcases mem_succ.1 hj with hj | rfl
      · exact .inl (.inr ⟨j, hj, h1⟩)
      · exact .inr (by rwa [addN_eq] at h1)
  · rintro ((h1 | ⟨j, hj, h1⟩) | h1)
    · exact .inl h1
    · exact .inr ⟨j, mem_succ.2 (.inl hj), h1⟩
    · exact .inr ⟨k, mem_succ.2 (.inr rfl), by rwa [addN_eq]⟩

theorem addN_succ (m k : V) : addN m (succ k) = succ (addN m k) := by
  rw [mem_addN_succ]; exact ext fun z => by simp only [mem_union, mem_succ]; tauto

theorem addN_mem {m k : V} (hm : m ∈ (omega : V)) (hk : k ∈ (omega : V)) : addN m k ∈ (omega : V) :=
  omega_induction (P := fun k => addN m k ∈ (omega : V)) (by unfold addN; prove_def)
    (by rwa [addN_zero]) (fun k _ h => by rw [addN_succ]; exact succ_mem_omega h) hk

theorem succ_addN {m k : V} (hk : k ∈ (omega : V)) : addN (succ m) k = succ (addN m k) :=
  omega_induction (P := fun k => addN (succ m) k = succ (addN m k)) (by unfold addN; prove_def)
    (by rw [addN_zero, addN_zero]) (fun k _ h => by rw [addN_succ, addN_succ, h]) hk

theorem zero_addN {k : V} (hk : k ∈ (omega : V)) : addN ∅ k = k :=
  omega_induction (P := fun k => addN (∅ : V) k = k) (by unfold addN; prove_def)
    (addN_zero _) (fun k _ h => by rw [addN_succ, h]) hk

/-- A natural number is `0` or a successor. -/
theorem omega_cases {k : V} (hk : k ∈ (omega : V)) : k = ∅ ∨ ∃ j, j ∈ (omega : V) ∧ k = succ j :=
  omega_induction (P := fun k => k = ∅ ∨ ∃ j, j ∈ (omega : V) ∧ k = succ j) (by prove_def)
    (.inl rfl) (fun k h _ => .inr ⟨k, h, rfl⟩) hk

/-- The pair after `p` in Cantor's enumeration: `(m, k + 1)` is followed by `(m + 1, k)`, and `(m, 0)` by
`(0, m + 1)`. -/
def NextPair (p q : V) : Prop :=
  (∃ m, ∃ k, p = opair m (succ k) ∧ q = opair (succ m) k) ∨ ∃ m, p = opair m ∅ ∧ q = opair ∅ (succ m)

/-- There is an enumeration of `ω × ω` in order type `ω`. -/
theorem exists_enum_pairs : ∃ f : V, IsFunc f omega (prod omega omega) ∧
    ∀ p : V, p ∈ prod (omega : V) omega → ∃ i, i ∈ (omega : V) ∧ app f i = p := by
  have hnext : ∀ p : V, p ∈ prod (omega : V) omega → ∃ q : V, NextPair p q := fun p hp => by
    obtain ⟨m, k, hm, hk, rfl⟩ := mem_prod.1 hp
    rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
    · exact ⟨_, .inr ⟨m, rfl, rfl⟩⟩
    · exact ⟨_, .inl ⟨m, j, rfl, rfl⟩⟩
  have huniq : ∀ p q r : V, NextPair p q → NextPair p r → q = r := by
    rintro p q r (⟨m, k, rfl, rfl⟩ | ⟨m, rfl, rfl⟩) (⟨m', k', h1, rfl⟩ | ⟨m', h1, rfl⟩) <;> obtain ⟨h2, h3⟩ := opair_inj.1 h1
    · rw [h2, succ_inj h3]
    · exact (succ_ne_empty _ h3).elim
    · exact (succ_ne_empty _ h3.symm).elim
    · rw [h2]
  obtain ⟨N, hN, hN'⟩ := exists_fn_of_unique (R := NextPair) (prod omega omega) hnext (fun p _ => huniq p) (by unfold NextPair; prove_def)
  have hNs : ∀ m k, m ∈ (omega : V) → k ∈ (omega : V) →
      app N (opair m (succ k)) = opair (succ m) k := fun m k hm hk => by
    rcases hN' _ (opair_mem_prod.2 ⟨hm, succ_mem_omega hk⟩) with ⟨m', k', h1, h2⟩ | ⟨m', h1, -⟩
    · obtain ⟨rfl, h3⟩ := opair_inj.1 h1
      rw [h2, succ_inj h3]
    · exact (succ_ne_empty _ (opair_inj.1 h1).2).elim
  have hN0 : ∀ m, m ∈ (omega : V) → app N (opair m ∅) = opair ∅ (succ m) := fun m hm => by
    rcases hN' _ (opair_mem_prod.2 ⟨hm, empty_mem_omega⟩) with ⟨m', k', h1, -⟩ | ⟨m', h1, h2⟩
    · exact (succ_ne_empty _ (opair_inj.1 h1).2.symm).elim
    · obtain ⟨rfl, -⟩ := opair_inj.1 h1
      exact h2
  -- the enumeration, by recursion
  let H : V → V → V := fun i g => bigU i (fun j => sep (app N (app g j)) fun _ => i = succ j) ∪
    sep (opair ∅ ∅) fun _ => i = ∅
  let s : V → V := recV H
  have hs : DT fun c : Fin 1 → V => s (c 0) := by prove_def
  have hs1 : ∀ i, s i = bigU i (fun j => sep (app N (s j)) fun _ => i = succ j) ∪
      sep (opair ∅ ∅) fun _ => i = ∅ := fun i => by
    refine (recV_eq (H := H) i).trans (congrArg
      (fun t : V => t ∪ sep (opair ∅ ∅) fun _ => i = ∅) (bigU_congr fun η hη => ?_))
    rw [app_lam hη (by prove_def)]
  have hs' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => s (f c) := fun hf =>
    hs.subst (t := fun _ => _) fun _ => hf
  have hs0 : s ∅ = opair ∅ ∅ := by
    rw [hs1]; exact ext fun z => by
      rw [mem_union, mem_bigU, mem_sep]; simp
  have hss : ∀ i, s (succ i) = app N (s i) := fun i => by
    rw [hs1]; exact ext fun z => by
      rw [mem_union, mem_bigU, mem_sep]
      constructor
      · rintro (⟨j, hj, h⟩ | ⟨-, h⟩)
        · obtain ⟨h1, h2⟩ := (mem_sep).1 h
          rwa [succ_inj h2]
        · exact (succ_ne_empty _ h).elim
      · exact fun h => .inl ⟨i, mem_succ.2 (.inr rfl), (mem_sep).2 ⟨h, rfl⟩⟩
  have hNm : ∀ p, p ∈ prod omega omega → app N p ∈ prod (omega : V) omega := fun p hp => by
    obtain ⟨m, k, hm, hk, rfl⟩ := mem_prod.1 hp
    rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
    · rw [hN0 m hm]; exact opair_mem_prod.2 ⟨empty_mem_omega, succ_mem_omega hm⟩
    · rw [hNs m j hm hj]; exact opair_mem_prod.2 ⟨succ_mem_omega hm, hj⟩
  have hsm : ∀ i, i ∈ (omega : V) → s i ∈ prod (omega : V) omega := fun i hi =>
    omega_induction (P := fun i => s i ∈ prod (omega : V) omega) (by prove_def)
      (by rw [hs0]; exact opair_mem_prod.2 ⟨empty_mem_omega, empty_mem_omega⟩)
      (fun i _ h => by rw [hss]; exact hNm _ h) hi
  -- every diagonal is enumerated
  have key : ∀ d, d ∈ (omega : V) → ∀ m k, m ∈ (omega : V) → k ∈ (omega : V) → addN m k = d →
      ∃ i, i ∈ (omega : V) ∧ s i = opair m k := by
    intro d hd
    refine omega_induction (P := fun d => ∀ m k, m ∈ (omega : V) → k ∈ (omega : V) → addN m k = d →
      ∃ i, i ∈ (omega : V) ∧ s i = opair m k) (by unfold addN; prove_def) ?_ ?_ hd
    · intro m k hm hk h
      rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
      · rw [addN_zero] at h
        exact ⟨∅, empty_mem_omega, by rw [hs0, h]⟩
      · rw [addN_succ] at h; exact (succ_ne_empty _ h).elim
    · intro d hd ih m k hm hk h
      revert k
      refine omega_induction (P := fun m => ∀ k, k ∈ (omega : V) → addN m k = succ d →
        ∃ i, i ∈ (omega : V) ∧ s i = opair m k) (by unfold addN; prove_def) ?_ ?_ hm
      · intro k hk h
        rw [zero_addN hk] at h
        obtain ⟨i, hi, h1⟩ := ih d ∅ hd empty_mem_omega (addN_zero d)
        exact ⟨succ i, succ_mem_omega hi, by rw [hss, h1, hN0 d hd, h]⟩
      · intro m hm ihm k hk h
        rw [succ_addN hk] at h
        obtain ⟨i, hi, h1⟩ := ihm (succ k) (succ_mem_omega hk) (by rw [addN_succ, h])
        exact ⟨succ i, succ_mem_omega hi, by rw [hss, h1, hNs m k hm hk]⟩
  refine ⟨lam omega s, (isFn_lam _ hs).isFunc fun i hi => by rw [app_lam hi hs]; exact hsm i hi,
    fun p hp => ?_⟩
  obtain ⟨m, k, hm, hk, rfl⟩ := mem_prod.1 hp
  obtain ⟨i, hi, h⟩ := key _ (addN_mem hm hk) m k hm hk rfl
  exact ⟨i, hi, by rw [app_lam hi hs, h]⟩

theorem omega_prod_leC : prod omega omega ≼ᶜ (omega : V) := by
  obtain ⟨f, -, h⟩ := exists_enum_pairs (V := V)
  exact leC_of_surj_ord isOrd_omega (F := app f) h

/-- The image under a definable operation of a set of size less than an ordinal has size less than the ordinal. -/
theorem SizeLt.repl {κ x : V} (hκ : IsOrd κ) (hx : SizeLt x κ) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    SizeLt (repl x F) κ := let ⟨α, hα, h⟩ := hx; ⟨α, hα, (repl_leC_of_leC_ord (hκ.mem hα) h hF).trans h⟩

/-! ### Small sets -/

/-- An uncountable regular cardinal such that sets of smaller size are closed under products. -/
def SmallCard (κ : V) : Prop :=
  IsReg κ ∧ omega ∈ κ ∧ ∀ x y, SizeLt x κ → SizeLt y κ → SizeLt (prod x y) κ

namespace SmallCard

variable {κ : V} (hκ : SmallCard κ)

include hκ

theorem isOrd : IsOrd κ := hκ.1.1.1

theorem omega_lt : SizeLt omega κ := ⟨omega, hκ.2.1, .refl _⟩

theorem of_countable {x : V} (h : x ≼ᶜ omega) : SizeLt x κ := ⟨omega, hκ.2.1, h⟩

theorem succ_mem {α : V} (h : α ∈ κ) : succ α ∈ κ := hκ.1.1.2.2 α h

/-- A function from a small set to `κ` is bounded. -/
theorem bounded {a : V} (ha : SizeLt a κ) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (h : ∀ x, x ∈ a → F x ∈ κ) : ∃ β, β ∈ κ ∧ ∀ x, x ∈ a → F x ∈ β := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨α, hα, i, hi, hinj⟩ := ha
  have h0 : ∅ ∈ κ := hκ.isOrd.trans empty_mem_omega hκ.2.1
  -- the function on `α` through the injection
  let R : V → V → Prop := fun ξ β => (∃ x, x ∈ a ∧ app i x = ξ ∧ β = F x) ∨
    ((¬ ∃ x, x ∈ a ∧ app i x = ξ) ∧ β = ∅)
  obtain ⟨g, hg, hg'⟩ := exists_fn_of_unique (R := R) α (fun ξ _ => by
    by_cases hx : ∃ x, x ∈ a ∧ app i x = ξ
    · obtain ⟨x, h1, h2⟩ := hx; exact ⟨F x, .inl ⟨x, h1, h2, rfl⟩⟩
    · exact ⟨∅, .inr ⟨hx, rfl⟩⟩) (by
    rintro ξ - y z (⟨x, h1, h2, rfl⟩ | ⟨h1, rfl⟩) (⟨x', h3, h4, rfl⟩ | ⟨h3, rfl⟩)
    · rw [hinj x x' h1 h3 (h2.trans h4.symm)]
    · exact (h3 ⟨x, h1, h2⟩).elim
    · exact (h1 ⟨x', h3, h4⟩).elim
    · rfl)
  obtain ⟨β, hβ, hb⟩ := hκ.1.2 α hα g (hg.isFunc fun ξ hξ => by
    rcases hg' ξ hξ with ⟨x, h1, -, h2⟩ | ⟨-, h2⟩
    · rw [h2]; exact h x h1
    · rw [h2]; exact h0)
  refine ⟨β, hβ, fun x hx => ?_⟩
  have h1 := hb _ (hi.app_mem hx)
  rcases hg' _ (hi.app_mem hx) with ⟨y, h2, h3, h4⟩ | ⟨h2, -⟩
  · obtain rfl := hinj y x h2 hx h3
    rwa [h4] at h1
  · exact (h2 ⟨x, hx, rfl⟩).elim

omit hκ in
theorem mono {x y : V} (h : x ≼ᶜ y) (hy : SizeLt y κ) : SizeLt x κ := SizeLt.mono h hy

omit hκ in
theorem subset {x y : V} (h : x ⊆ y) (hy : SizeLt y κ) : SizeLt x κ := .mono (leC_of_subset h) hy

theorem prod {x y : V} (hx : SizeLt x κ) (hy : SizeLt y κ) : SizeLt (prod x y) κ := hκ.2.2 x y hx hy

theorem singleton (x : V) : SizeLt (upair x x) κ := by
  refine hκ.of_countable (leC_of (F := fun _ => (∅ : V)) (fun _ _ => empty_mem_omega) fun a b ha hb _ => ?_)
  simp only [mem_upair, or_self] at ha hb
  rw [ha, hb]

theorem union {x y : V} (hx : SizeLt x κ) (hy : SizeLt y κ) : SizeLt (x ∪ y) κ := by
  classical
  obtain ⟨α, hα, i, hi, hi'⟩ := hx
  obtain ⟨β, hβ, j, hj, hj'⟩ := hy
  obtain ⟨γ, hγ, h1, h2⟩ : ∃ γ, γ ∈ κ ∧ α ⊆ γ ∧ β ⊆ γ := by
    rcases (hκ.isOrd.mem hα).mem_or_subset (hκ.isOrd.mem hβ) with h1 | h1
    · exact ⟨β, hβ, (hκ.isOrd.mem hβ).1 α h1, Subset.refl _⟩
    · exact ⟨α, hα, Subset.refl _, h1⟩
  refine .mono (y := SetModel.prod (succ (succ ∅)) γ) ?_ (hκ.prod (hκ.of_countable
    (leC_of_subset (isOrd_omega.1 _ (succ_mem_omega (succ_mem_omega empty_mem_omega))))) ⟨γ, hγ, .refl _⟩)
  refine leC_of (F := fun z => if z ∈ x then opair ∅ (app i z) else opair (succ ∅) (app j z)) (fun z hz => ?_) fun z w hz hw h => ?_
  · split_ifs with h
    · exact opair_mem_prod.2 ⟨mem_succ.2 (.inl (mem_succ.2 (.inr rfl))), h1 _ (hi.app_mem h)⟩
    · exact opair_mem_prod.2 ⟨mem_succ.2 (.inr rfl), h2 _ (hj.app_mem ((mem_union.1 hz).resolve_left h))⟩
  · split_ifs at h with h3 h4 h4
    · exact hi' z w h3 h4 (opair_inj.1 h).2
    · exact (succ_ne_empty _ (opair_inj.1 h).1.symm).elim
    · exact (succ_ne_empty _ (opair_inj.1 h).1).elim
    · exact hj' z w ((mem_union.1 hz).resolve_left h3) ((mem_union.1 hw).resolve_left h4) (opair_inj.1 h).2

end SmallCard

theorem succ_leC_omega {α : V} (h : α ≼ᶜ omega) : succ α ≼ᶜ omega := by
  classical
  obtain ⟨f, hf, hi⟩ := h
  refine leC_of (F := fun z => if z = α then (∅ : V) else succ (app f z)) (fun z hz => ?_)
    fun z w hz hw h => ?_
  · by_cases h : z = α
    · simp only [h, ite_true]; exact empty_mem_omega
    · simp only [h, ite_false]
      exact succ_mem_omega (hf.app_mem ((mem_succ.1 hz).resolve_right h))
  · by_cases h1 : z = α <;> by_cases h2 : w = α <;> simp only [h1, h2, ite_true, ite_false] at h
    · rw [h1, h2]
    · exact (succ_ne_empty _ h.symm).elim
    · exact (succ_ne_empty _ h).elim
    · exact hi z w ((mem_succ.1 hz).resolve_right h1) ((mem_succ.1 hw).resolve_right h2) (succ_inj h)

theorem power_leC {x y : V} (h : x ≼ᶜ y) : power x ≼ᶜ power y := by
  obtain ⟨f, hf, hi⟩ := h
  have hm : ∀ s z, z ∈ repl s (app f) ↔ ∃ a, a ∈ s ∧ z = app f a := fun s z => mem_repl
  have key : ∀ s t, s ⊆ x → t ⊆ x → repl s (app f) = repl t (app f) → s ⊆ t := fun s t hs ht h a ha => by
    have : app f a ∈ repl t (app f) := h ▸ (hm s _).2 ⟨a, ha, rfl⟩
    obtain ⟨b, hb, h'⟩ := (hm t _).1 this
    exact hi a b (hs a ha) (ht b hb) h' ▸ hb
  refine leC_of (F := fun s => repl s (app f)) (fun s hs => mem_power.2 fun z hz => ?_)
    fun s t hs ht h => Subset.antisymm (key s t (mem_power.1 hs) (mem_power.1 ht) h)
      (key t s (mem_power.1 ht) (mem_power.1 hs) h.symm)
  obtain ⟨a, ha, rfl⟩ := (hm s z).1 hz
  exact hf.app_mem (mem_power.1 hs a ha)

/-- **Cantor's theorem**: the power set of a set does not inject into the set. -/
theorem not_power_leC (x : V) : ¬ power x ≼ᶜ x := by
  rintro ⟨f, hf, hinj⟩
  have hD : ∀ a, a ∈ sep x (fun a => ∀ s, s ∈ power x → app f s = a → a ∉ s) ↔ a ∈ x ∧ ∀ s, s ∈ power x → app f s = a → a ∉ s := fun a => mem_sep
  have h1 : sep x (fun a => ∀ s, s ∈ power x → app f s = a → a ∉ s) ∈ power x := mem_power.2 fun a ha => ((hD a).1 ha).1
  have h2 : app f (sep x fun a => ∀ s, s ∈ power x → app f s = a → a ∉ s) ∉ sep x fun a => ∀ s, s ∈ power x → app f s = a → a ∉ s :=
    fun h => ((hD _).1 h).2 _ h1 rfl h
  refine h2 ((hD _).2 ⟨hf.app_mem h1, fun s hs h3 => ?_⟩)
  rwa [hinj s _ hs h1 h3]

theorem prod_subset_power (γ : V) : prod γ γ ⊆ power (power γ) := fun p hp => by
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hp
  refine mem_power.2 fun z hz => mem_power.2 fun w hw => ?_
  rcases mem_upair.1 hz with rfl | rfl
  · rw [mem_upair, or_self] at hw; exact hw ▸ ha
  · rcases mem_upair.1 hw with rfl | rfl <;> assumption

theorem IsInacc.power {κ x : V} (h : IsInacc κ) (hx : SizeLt x κ) : SizeLt (power x) κ := by
  obtain ⟨α, hα, h1⟩ := hx
  exact .mono (power_leC h1) (h.2.2 α hα)

/-- An inaccessible cardinal is closed under products. -/
theorem IsInacc.smallCard {κ : V} (h : IsInacc κ) : SmallCard κ := by
  refine ⟨h.1, h.2.1, fun x y ⟨α, hα, hx⟩ ⟨β, hβ, hy⟩ => ?_⟩
  have hO := h.1.1.1
  obtain ⟨γ, hγ, h1, h2⟩ : ∃ γ, γ ∈ κ ∧ α ⊆ γ ∧ β ⊆ γ := by
    rcases (hO.mem hα).mem_or_subset (hO.mem hβ) with h1 | h1
    · exact ⟨β, hβ, (hO.mem hβ).1 α h1, Subset.refl _⟩
    · exact ⟨α, hα, Subset.refl _, h1⟩
  refine .mono ((prod_leC (hx.trans (leC_of_subset h1)) (hy.trans (leC_of_subset h2))).trans
    (leC_of_subset (prod_subset_power γ))) (h.power (h.2.2 γ hγ))

end ZF

/-! ### Unions in models of ZFC -/

section ZFC

variable [IsZFC V]

/-- The union of sets that inject into `l`, indexed by `a`, injects into `a × l`. -/
theorem bigU_leC {a l : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (h : ∀ x, x ∈ a → F x ≼ᶜ l) : bigU a F ≼ᶜ prod a l := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨I, hI, hI'⟩ := exists_fn (R := fun x f => IsInj f (F x) l) a h
  obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun z x => x ∈ a ∧ z ∈ F x) (bigU a F)
    fun z hz => (mem_bigU hF).1 hz
  refine leC_of (F := fun z => opair (app g z) (app (app I (app g z)) z)) (fun z hz => ?_)
    fun z w hz hw hzw => ?_
  · obtain ⟨h1, h2⟩ := hg' z hz
    exact opair_mem_prod.2 ⟨h1, (hI' _ h1).1.app_mem h2⟩
  · obtain ⟨h1, h2⟩ := opair_inj.1 hzw
    obtain ⟨h3, h4⟩ := hg' z hz
    obtain ⟨-, h5⟩ := hg' w hw
    rw [← h1] at h2 h5
    exact (hI' _ h3).2 z w h4 h5 h2

namespace SmallCard

variable {κ : V}

theorem repl {x : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (hx : SizeLt x κ) :
    SizeLt (repl x F) κ := .mono (repl_leC x hF) hx

variable (hκ : SmallCard κ)

include hκ

/-- The union of a small family of small sets is small. -/
theorem bigU {a : V} (ha : SizeLt a κ) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (h : ∀ x, x ∈ a → SizeLt (F x) κ) : SizeLt (bigU a F) κ := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf =>
    hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨g, hg, hg'⟩ := exists_fn (R := fun x β => β ∈ κ ∧ F x ≼ᶜ β) a h
  obtain ⟨β, hβ, hb⟩ := hκ.bounded ha (F := app g) (by prove_def) fun x hx => (hg' x hx).1
  refine .mono (bigU_leC hF (l := β) fun x hx => (hg' x hx).2.trans (leC_of_subset ?_))
    (hκ.prod ha ⟨β, hβ, .refl _⟩)
  exact (hκ.isOrd.mem hβ).1 _ (hb x hx)

theorem sUnion {a : V} (ha : SizeLt a κ) (h : ∀ x, x ∈ a → SizeLt x κ) : SizeLt (sUnion a) κ := by
  have := hκ.bigU ha (F := fun x => x) (.var 0) h
  rwa [show SetModel.bigU a (fun x => x) = SetModel.sUnion a from ext fun z => by
    rw [mem_bigU, mem_sUnion]] at this

end SmallCard

/-- The Hartogs number of an infinite set `A` such that `A × A` injects into `A` is a regular cardinal closed under products. -/
theorem smallCard_hartogs {A κ : V} (hω : omega ≼ᶜ A) (hA : prod A A ≼ᶜ A) (hκ : IsOrd κ) (h : ∀ α, α ∈ κ ↔ IsOrd α ∧ α ≼ᶜ A) :
    SmallCard κ := by
  have hωκ : (omega : V) ∈ κ := (h _).2 ⟨isOrd_omega, hω⟩
  have h1 : ∀ {x : V}, x ≼ᶜ omega → x ≼ᶜ A := fun hx => hx.trans hω
  have hs : ∀ α, α ∈ κ → succ α ∈ κ := fun α hα => by
    obtain ⟨h2, h3⟩ := (h α).1 hα
    refine (h _).2 ⟨h2.succ, ?_⟩
    let F : V → V := fun x => sep (succ α) fun z => (x = ∅ ∧ z ∈ α) ∨ (x ≠ ∅ ∧ z = α)
    have hF : ∀ x z, z ∈ F x ↔ z ∈ succ α ∧ ((x = ∅ ∧ z ∈ α) ∨ (x ≠ ∅ ∧ z = α)) := fun x z => mem_sep
    have h4 : succ (succ (∅ : V)) ≼ᶜ A := h1 (succ_leC_omega (succ_leC_omega (leC_of_subset fun z hz => (notMem_empty z hz).elim)))
    refine (leC_of_subset (y := bigU (succ (succ ∅)) F) fun z hz => ?_).trans
      ((bigU_leC (by prove_def) fun x _ => ?_).trans ((prod_leC h4 (.refl _)).trans hA))
    · rcases mem_succ.1 hz with h5 | h5
      · exact (mem_bigU (by prove_def)).2 ⟨∅, mem_succ.2 (.inl (mem_succ.2 (.inr rfl))), (hF _ _).2 ⟨hz, .inl ⟨rfl, h5⟩⟩⟩
      · exact (mem_bigU (by prove_def)).2 ⟨succ ∅, mem_succ.2 (.inr rfl), (hF _ _).2 ⟨hz, .inr ⟨fun h6 =>
          notMem_empty ∅ (h6 ▸ mem_succ.2 (.inr rfl)), h5⟩⟩⟩
    · by_cases hx : x = ∅
      · exact (leC_of_subset fun z hz => (((hF _ _).1 hz).2.resolve_right fun h5 => h5.1 hx).2).trans h3
      · refine h1 ((leC_of_subset (y := succ α \ α) fun z hz => ?_).trans (leC_of (F := fun _ => ∅) (fun _ _ => empty_mem_omega)
          fun a b ha hb _ => ?_))
        · obtain ⟨h5, h6⟩ := (hF _ _).1 hz
          obtain rfl := (h6.resolve_left fun h7 => hx h7.1).2
          exact mem_sdiff.2 ⟨h5, mem_irrefl _⟩
        · obtain ⟨h5, h6⟩ := mem_sdiff.1 ha
          obtain ⟨h7, h8⟩ := mem_sdiff.1 hb
          rw [(mem_succ.1 h5).resolve_left h6, (mem_succ.1 h7).resolve_left h8]
  refine ⟨⟨⟨hκ, ⟨_, hωκ⟩, hs⟩, fun α hα f hf => ?_⟩, hωκ, fun x y hx hy => ?_⟩
  · have hm : ∀ z, z ∈ bigU α (app f) ↔ ∃ ξ, ξ ∈ α ∧ z ∈ app f ξ := fun z => mem_bigU
    have hO : IsOrd (bigU α (app f)) := isOrd_sUnion fun β hβ => by
      obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hβ
      exact hκ.mem (hf.app_mem hξ)
    have hc : bigU α (app f) ≼ᶜ A :=
      (bigU_leC (by prove_def) fun ξ hξ => ((h _).1 (hf.app_mem hξ)).2).trans ((prod_leC ((h _).1 hα).2 (.refl _)).trans hA)
    refine ⟨succ (bigU α (app f)), hs _ ((h _).2 ⟨hO, hc⟩), fun ξ hξ => ?_⟩
    exact ((hκ.mem (hf.app_mem hξ)).mem_succ_iff hO).2 fun z hz => (hm z).2 ⟨ξ, hξ, hz⟩
  · have hsize : ∀ {x}, SizeLt x κ → x ≼ᶜ A := fun ⟨α, hα, hx⟩ => hx.trans ((h _).1 hα).2
    obtain ⟨μ, hμ, h2, h3⟩ := exists_card (prod x y)
    exact ⟨μ, (h _).2 ⟨hμ.1, h3.trans ((prod_leC (hsize hx) (hsize hy)).trans hA)⟩, h2⟩

/-- The first uncountable cardinal is a regular cardinal closed under products. -/
theorem IsOmega1.smallCard {κ : V} (h : IsOmega1 κ) : SmallCard κ := smallCard_hartogs (.refl _) omega_prod_leC h.1 h.2

end ZFC

end SetModel
