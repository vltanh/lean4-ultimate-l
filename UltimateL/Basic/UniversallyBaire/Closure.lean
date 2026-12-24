module

public import UltimateL.Basic.UniversallyBaire.Defs
public import UltimateL.Basic.SetTheory.SmallSets
public import UltimateL.Basic.SetTheory.Lift

/-!
# Closure properties of the universally Baire sets

* `HasBP.sdiff`, `HasBP.union`, `HasBP.bigU`: the sets with the property of Baire in a topological space are closed under complements, unions of two sets and,
  in a model of ZFC, countable unions.
* `IsUB.compl`, `IsUB.bigU`, `IsUB.union`, `IsUB.inter`: so are the universally Baire sets of reals.
* `IsUB.pre`: the preimage of a universally Baire set under a continuous function from the reals to the reals is universally Baire.

## References

* Q. Feng, M. Magidor, W. H. Woodin, *Universally Baire sets of reals*, Set Theory of the Continuum, MSRI Publ. 26 (1992), Section 2.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {X τ : V}

section ZF

variable [IsZF V]

theorem IsTop.empty_mem (hX : IsTop X τ) : (∅ : V) ∈ τ := by
  have h : sUnion (∅ : V) = ∅ := SetModel.ext fun z => by simp [mem_sUnion]
  exact h ▸ hX.2.2.2 ∅ fun x hx => absurd hx (notMem_empty x)

/-- The union of the open sets with a property is open. -/
theorem IsTop.sUnion_sep (hX : IsTop X τ) (P : V → Prop) (hP : DP fun c : Fin 1 → V => P (c 0)) : sUnion (sep τ P) ∈ τ :=
  hX.2.2.2 _ fun _ hU => ((mem_sep hP).1 hU).1

/-- The property of Baire from a cover by countably many nowhere dense sets that are indexed by an arbitrary countable set. -/
theorem HasBP.of_cover {I B U : V} {N : V → V} (hN : DT fun c : Fin 1 → V => N (c 0)) (hI : I ≼ᶜ omega) (hU : U ∈ τ) (h1 : ∀ i, i ∈ I → IsNwd τ (N i))
    (h2 : ∀ x, x ∈ X → (∀ i, i ∈ I → x ∉ N i) → (x ∈ B ↔ x ∈ U)) : HasBP X τ B := by
  have hN' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => N (f c) := fun hf => hN.subst (t := fun _ => _) fun _ => hf
  have he : IsNwd τ (∅ : V) := fun W hW hx => ⟨W, hW, hx, Subset.refl _, fun x _ => notMem_empty x⟩
  obtain ⟨f, -, hf, hf'⟩ := exists_enum_omega ∅ hI
  obtain ⟨M, hM, hM'⟩ := exists_fn_of_unique (R := fun k Y => (app f k ∈ I ∧ Y = N (app f k)) ∨ (app f k ∉ I ∧ Y = ∅)) (omega : V) (fun k _ => by
    by_cases h : app f k ∈ I
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · exact ⟨_, .inr ⟨h, rfl⟩⟩) (fun k _ y z hy hz => by
    rcases hy with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hz with ⟨h', rfl⟩ | ⟨h', rfl⟩
    exacts [rfl, (h' h).elim, (h h').elim, rfl]) (by prove_def)
  refine ⟨U, hU, M, hM, fun k hk => ?_, fun x hx h3 => h2 x hx fun i hi hxi => ?_⟩
  · rcases hM' k hk with ⟨h, e⟩ | ⟨-, e⟩
    · rw [e]; exact h1 _ h
    · rw [e]; exact he
  · obtain ⟨k, hk, rfl⟩ := hf' i hi
    rcases hM' k hk with ⟨-, e⟩ | ⟨h, -⟩
    · exact h3 k hk (e ▸ hxi)
    · exact h hi

theorem HasBP.sdiff {B : V} (hX : IsTop X τ) (h : HasBP X τ B) : HasBP X τ (X \ B) := by
  obtain ⟨U, hU, N, -, h1, h2⟩ := h
  obtain ⟨W, hW, hW'⟩ : ∃ W, W ∈ τ ∧ ∀ x, x ∈ W ↔ ∃ O, O ∈ τ ∧ (∀ y, y ∈ O → y ∉ U) ∧ x ∈ O := by
    refine ⟨_, hX.sUnion_sep (fun O => ∀ y, y ∈ O → y ∉ U) (by prove_def), fun x => ?_⟩
    rw [mem_sUnion]
    exact ⟨fun ⟨O, hO, hx⟩ => ⟨O, ((mem_sep).1 hO).1, ((mem_sep).1 hO).2, hx⟩, fun ⟨O, hO, h3, hx⟩ => ⟨O, (mem_sep).2 ⟨hO, h3⟩, hx⟩⟩
  -- the boundary of `U` is nowhere dense
  have hb : IsNwd τ (X \ (U ∪ W)) := fun O hO ⟨x, hx⟩ => by
    by_cases h3 : ∃ y, y ∈ O ∧ y ∈ U
    · obtain ⟨y, hy, hyU⟩ := h3
      exact ⟨O ∩ U, hX.2.2.1 _ _ hO hU, ⟨y, mem_inter.2 ⟨hy, hyU⟩⟩, fun z hz => (mem_inter.1 hz).1, fun z hz h4 =>
        (mem_sdiff.1 h4).2 (mem_union.2 (.inl (mem_inter.1 hz).2))⟩
    · push Not at h3
      exact ⟨O, hO, ⟨x, hx⟩, Subset.refl _, fun z hz h4 => (mem_sdiff.1 h4).2 (mem_union.2 (.inr ((hW' z).2 ⟨O, hO, h3, hz⟩)))⟩
  classical
  refine HasBP.of_cover (I := succ omega) (N := fun i => if i = omega then X \ (U ∪ W) else app N i) (DT.ite (by prove_def) (by prove_def) (by prove_def))
    (succ_leC_omega (.refl _)) hW (fun i hi => ?_) fun x hx h3 => ?_
  · rcases mem_succ.1 hi with hi | rfl
    · rw [ite_eq_right fun e => mem_irrefl omega (e ▸ hi)]; exact h1 i hi
    · rw [ite_eq_left rfl]; exact hb
  · have h4 := h3 omega (mem_succ.2 (.inr rfl))
    rw [ite_eq_left rfl] at h4
    have h5 : x ∈ U ∪ W := by_contra fun h5 => h4 (mem_sdiff.2 ⟨hx, h5⟩)
    have h6 := h2 x hx fun k hk hxk => h3 k (mem_succ.2 (.inl hk)) (by rwa [ite_eq_right fun e => mem_irrefl omega (e ▸ hk)])
    rw [mem_sdiff, and_iff_right hx, h6]
    refine ⟨fun h7 => (mem_union.1 h5).resolve_left h7, fun h7 => ?_⟩
    obtain ⟨O, -, h8, hxO⟩ := (hW' x).1 h7
    exact h8 x hxO

theorem HasBP.union {A B : V} (hX : IsTop X τ) (hA : HasBP X τ A) (hB : HasBP X τ B) : HasBP X τ (A ∪ B) := by
  obtain ⟨U, hU, M, -, h1, h2⟩ := hA
  obtain ⟨W, hW, N, -, h3, h4⟩ := hB
  have hUW : U ∪ W ∈ τ := by
    rw [show U ∪ W = sUnion (upair U W) from SetModel.ext fun x => by simp [mem_sUnion]]
    exact hX.2.2.2 _ fun O hO => (mem_upair.1 hO).elim (· ▸ hU) (· ▸ hW)
  classical
  refine HasBP.of_cover (I := prod omega omega) (N := fun p => if pfst p = ∅ then app M (psnd p) else app N (psnd p))
    (DT.ite (by prove_def) (by prove_def) (by prove_def)) omega_prod_leC hUW (fun p hp => ?_) fun x hx h5 => ?_
  · obtain ⟨n, k, -, hk, rfl⟩ := mem_prod.1 hp
    rw [pfst_opair, psnd_opair]
    split
    · exact h1 k hk
    · exact h3 k hk
  · have h6 := h2 x hx fun k hk hxk => h5 (opair ∅ k) (opair_mem_prod.2 ⟨empty_mem_omega, hk⟩) (by rwa [pfst_opair, psnd_opair, ite_eq_left rfl])
    have h7 := h4 x hx fun k hk hxk => h5 (opair (succ ∅) k) (opair_mem_prod.2 ⟨succ_mem_omega empty_mem_omega, hk⟩) (by
      rwa [pfst_opair, psnd_opair, ite_eq_right (succ_ne_empty _)])
    rw [mem_union, mem_union, h6, h7]

/-- The complement of a universally Baire set is universally Baire. -/
theorem IsUB.compl {A : V} (hA : IsUB A) : IsUB (Rl V \ A) := by
  refine ⟨fun x hx => (mem_sdiff.1 hx).1, fun X τ f hX hf => ?_⟩
  rw [show SetModel.pre X f (Rl V \ A) = X \ SetModel.pre X f A from SetModel.ext fun x => ?_]
  · exact (hA.2 X τ f hX hf).sdiff hX
  · rw [mem_pre, mem_sdiff, mem_sdiff, mem_pre]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, fun h3 => h2 h3.2⟩, fun ⟨h1, h2⟩ => ⟨h1, hf.1.app_mem h1, fun h3 => h2 ⟨h1, h3⟩⟩⟩

theorem IsUB.union {A B : V} (hA : IsUB A) (hB : IsUB B) : IsUB (A ∪ B) := by
  refine ⟨fun x hx => (mem_union.1 hx).elim (hA.1 x) (hB.1 x), fun X τ f hX hf => ?_⟩
  rw [show SetModel.pre X f (A ∪ B) = SetModel.pre X f A ∪ SetModel.pre X f B from SetModel.ext fun x => by
    rw [mem_pre, mem_union, mem_union, mem_pre, mem_pre, and_or_left]]
  exact (hA.2 X τ f hX hf).union hX (hB.2 X τ f hX hf)

theorem IsUB.inter {A B : V} (hA : IsUB A) (hB : IsUB B) : IsUB (A ∩ B) := by
  have h := (hA.compl.union hB.compl).compl
  rwa [show Rl V \ ((Rl V \ A) ∪ (Rl V \ B)) = A ∩ B from SetModel.ext fun x => ?_] at h
  rw [mem_sdiff, mem_union, mem_sdiff, mem_sdiff, mem_inter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by_contra fun h3 => h2 (.inl ⟨h1, h3⟩), by_contra fun h3 => h2 (.inr ⟨h1, h3⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hA.1 x h1, fun h3 => h3.elim (fun h => h.2 h1) fun h => h.2 h2⟩

theorem sdiff_sdiff_Rl {A : V} (hA : A ⊆ Rl V) : Rl V \ (Rl V \ A) = A := SetModel.ext fun x => by
  rw [mem_sdiff, mem_sdiff]
  exact ⟨fun ⟨h1, h2⟩ => by_contra fun h3 => h2 ⟨h1, h3⟩, fun h => ⟨hA x h, fun h2 => h2.2 h⟩⟩

/-- The continuous functions from the reals to the reals. -/
def IsCts (F : V) : Prop := IsFunc F (Rl V) (Rl V) ∧ ∀ O, IsOpenR O → IsOpenR (pre (Rl V) F O)

@[defn] protected theorem DP.isCts {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsCts (f c) := by unfold SetModel.IsCts; prove_def

/-- The preimage of a universally Baire set under a continuous function is universally Baire. -/
theorem IsUB.pre {A F : V} (hA : IsUB A) (hF : IsCts F) : IsUB (pre (Rl V) F A) := by
  refine ⟨fun x hx => (mem_pre.1 hx).1, fun X τ f hX hf => ?_⟩
  have h1 : ∀ x, x ∈ X → app (lam X fun x => app F (app f x)) x = app F (app f x) := fun x hx => app_lam hx
  have h2 : ∀ B, SetModel.pre X (lam X fun x => app F (app f x)) B = SetModel.pre X f (SetModel.pre (Rl V) F B) := fun B => SetModel.ext fun x => by
    rw [mem_pre, mem_pre, mem_pre]
    exact ⟨fun ⟨h3, h4⟩ => ⟨h3, hf.1.app_mem h3, h1 x h3 ▸ h4⟩, fun ⟨h3, _, h4⟩ => ⟨h3, (h1 x h3).symm ▸ h4⟩⟩
  rw [← h2]
  exact hA.2 X τ _ hX ⟨(isFn_lam X).isFunc fun x hx => by rw [h1 x hx]; exact hF.1.app_mem (hf.1.app_mem hx), fun O hO => by
    rw [h2]; exact hf.2 _ (hF.2 O hO)⟩

end ZF

section ZFC

variable [IsZFC V]

theorem HasBP.bigU {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (hX : IsTop X τ) (h : ∀ n, n ∈ (omega : V) → HasBP X τ (F n)) :
    HasBP X τ (bigU omega F) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨G, -, hG⟩ := exists_fn (R := fun n z => pfst z ∈ τ ∧ (∀ k, k ∈ (omega : V) → IsNwd τ (app (psnd z) k)) ∧
    ∀ x, x ∈ X → (∀ k, k ∈ (omega : V) → x ∉ app (psnd z) k) → (x ∈ F n ↔ x ∈ pfst z)) (omega : V) fun n hn => by
      obtain ⟨U, hU, N, -, h1, h2⟩ := h n hn
      exact ⟨opair U N, by simpa using ⟨hU, h1, h2⟩⟩
  refine HasBP.of_cover (I := prod omega omega) (N := fun p => app (psnd (app G (pfst p))) (psnd p)) (by prove_def) omega_prod_leC
    (U := sUnion (repl omega fun n => pfst (app G n))) (hX.2.2.2 _ fun U hU => ?_) (fun p hp => ?_) fun x hx h3 => ?_
  · obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hU
    exact (hG n hn).1
  · obtain ⟨n, k, hn, hk, rfl⟩ := mem_prod.1 hp
    rw [pfst_opair, psnd_opair]; exact (hG n hn).2.1 k hk
  · have h4 : ∀ n, n ∈ (omega : V) → (x ∈ F n ↔ x ∈ pfst (app G n)) := fun n hn => (hG n hn).2.2 x hx fun k hk => by
      have := h3 (opair n k) (opair_mem_prod.2 ⟨hn, hk⟩)
      rwa [pfst_opair, psnd_opair] at this
    rw [mem_bigU hF, mem_sUnion]
    exact ⟨fun ⟨n, hn, h5⟩ => ⟨_, mem_repl_of_mem hn, (h4 n hn).1 h5⟩, fun ⟨U, hU, h5⟩ => by
      obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hU; exact ⟨n, hn, (h4 n hn).2 h5⟩⟩

/-- A countable union of universally Baire sets is universally Baire. -/
theorem IsUB.bigU {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (h : ∀ n, n ∈ (omega : V) → IsUB (F n)) : IsUB (bigU omega F) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  refine ⟨fun x hx => ?_, fun X τ f hX hf => ?_⟩
  · obtain ⟨n, hn, hx⟩ := (mem_bigU hF).1 hx
    exact (h n hn).1 _ hx
  · rw [show SetModel.pre X f (SetModel.bigU omega F) = SetModel.bigU omega fun n => SetModel.pre X f (F n) from SetModel.ext fun x => ?_]
    · exact HasBP.bigU (by prove_def) hX fun n hn => (h n hn).2 X τ f hX hf
    · rw [mem_pre, mem_bigU hF, mem_bigU (by prove_def)]
      exact ⟨fun ⟨h1, n, hn, h2⟩ => ⟨n, hn, mem_pre.2 ⟨h1, h2⟩⟩, fun ⟨n, hn, h2⟩ => ⟨(mem_pre.1 h2).1, n, hn, (mem_pre.1 h2).2⟩⟩

end ZFC

end SetModel
