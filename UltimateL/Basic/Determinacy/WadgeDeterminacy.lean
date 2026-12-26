module

public import UltimateL.Basic.Determinacy.AxiomOfDeterminacy

/-!
# The Wadge order under the axiom of determinacy

`WLe A B` says that the set of reals `A` is a continuous preimage of `B` or of its complement. This is a transitive relation in every model of ZF (`WLe.trans`), and any two sets of reals are
comparable under AD (`AD.wLe_total`).

* `rd A c`: the set of reals with the code `c` relative to `A`. Every set below `A` has a code (`WLe.exists_rd`).
* `jmp A`: the jump of `A`, a set of reals that is not below `A` (`not_wLe_jmp`).

One formula defines each of these notions in all models of ZF, and an end embedding between models of ZF with the same reals preserves them (`EndEmb.wLe_iff`, `EndEmb.map_rd`,
`EndEmb.map_jmp`).

## References

* W. W. Wadge, *Reducibility and determinateness on the Baire space*, 1983.
* R. Van Wesep, *Wadge degrees and descriptive set theory*, 1978.
* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {n : ℕ}

section ZF

variable {V : Type u} [L.Structure V] [IsZF V]

/-! ### The Wadge order -/

/-- The set of reals `A` is a continuous preimage of `B` or of the complement of `B`. -/
def WLe (A B : V) : Prop := ∃ f, IsCts f ∧ (A = SetModel.pre (Rl V) f B ∨ A = SetModel.pre (Rl V) f (Rl V \ B))

@[defn] protected theorem DP.wLe {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => WLe (f c) (g c) := by unfold SetModel.WLe; prove_def

variable {A B C c d f x : V}

/-- A function is continuous if and only if every digit of a value depends on finitely many digits of the argument. -/
theorem isCts_iff : IsCts f ↔ IsFunc f (Rl V) (Rl V) ∧ ∀ x, x ∈ Rl V → ∀ k, k ∈ (omega : V) →
    ∃ n, n ∈ (omega : V) ∧ ∀ y, y ∈ Rl V → rst y n = rst x n → app (app f y) k = app (app f x) k := by
  refine ⟨fun hf => ⟨hf.1, fun x hx k hk => hf.exists_digits hx hk⟩, fun ⟨hf, h⟩ => ?_⟩
  have h1 := isCts_of_digits (F := fun x => app f x) (fun x hx => hf.app_mem hx) h
  rwa [show lam (Rl V) (fun x => app f x) = f from (isFn_lam _).ext hf.isFn fun x hx => app_lam hx] at h1

/-- The Wadge order in terms of the values of the reduction. -/
theorem wLe_iff : WLe A B ↔ A ⊆ Rl V ∧ ∃ f, IsCts f ∧ ((∀ x, x ∈ Rl V → (x ∈ A ↔ app f x ∈ B)) ∨ ∀ x, x ∈ Rl V → (x ∈ A ↔ app f x ∉ B)) := by
  constructor
  · rintro ⟨f, hf, rfl | rfl⟩
    · exact ⟨fun x hx => (mem_pre.1 hx).1, f, hf, .inl fun x hx => by rw [mem_pre, and_iff_right hx]⟩
    · exact ⟨fun x hx => (mem_pre.1 hx).1, f, hf, .inr fun x hx => by rw [mem_pre, and_iff_right hx, mem_sdiff, and_iff_right (hf.1.app_mem hx)]⟩
  · rintro ⟨hA, f, hf, h | h⟩
    · exact ⟨f, hf, .inl (SetModel.ext fun x => ⟨fun hx => mem_pre.2 ⟨hA x hx, (h x (hA x hx)).1 hx⟩, fun hx => (h x (mem_pre.1 hx).1).2 (mem_pre.1 hx).2⟩)⟩
    · exact ⟨f, hf, .inr (SetModel.ext fun x => ⟨fun hx => mem_pre.2 ⟨hA x hx, mem_sdiff.2 ⟨hf.1.app_mem (hA x hx), (h x (hA x hx)).1 hx⟩⟩, fun hx =>
        (h x (mem_pre.1 hx).1).2 (mem_sdiff.1 (mem_pre.1 hx).2).2⟩)⟩

theorem WLe.subset (h : WLe A B) : A ⊆ Rl V := (wLe_iff.1 h).1

theorem WLe.refl (hA : A ⊆ Rl V) : WLe A A := wLe_iff.2 ⟨hA, _, isCts_id, .inl fun x hx => by rw [app_lam hx]⟩

theorem WLe.trans (h : WLe A B) (h' : WLe B C) : WLe A C := by
  obtain ⟨hA, f, hf, h⟩ := wLe_iff.1 h
  obtain ⟨-, g, hg, h'⟩ := wLe_iff.1 h'
  refine wLe_iff.2 ⟨hA, _, hg.comp hf, ?_⟩
  have h1 : ∀ x, x ∈ Rl V → app (lam (Rl V) fun x => app g (app f x)) x = app g (app f x) := fun x hx => app_lam hx
  rcases h with h | h <;> rcases h' with h' | h'
  · exact .inl fun x hx => by rw [h1 x hx, h x hx, h' _ (hf.1.app_mem hx)]
  · exact .inr fun x hx => by rw [h1 x hx, h x hx, h' _ (hf.1.app_mem hx)]
  · exact .inr fun x hx => by rw [h1 x hx, h x hx, h' _ (hf.1.app_mem hx)]
  · exact .inl fun x hx => by rw [h1 x hx, h x hx, h' _ (hf.1.app_mem hx), not_not]

/-- A set of reals and its complement have the same place in the Wadge order. -/
theorem wLe_compl_self (hA : A ⊆ Rl V) : WLe A (Rl V \ A) := wLe_iff.2 ⟨hA, _, isCts_id, .inr fun x hx => by rw [app_lam hx, mem_sdiff, and_iff_right hx, not_not]⟩

theorem compl_wLe_self (A : V) : WLe (Rl V \ A) A := wLe_iff.2 ⟨fun x hx => (mem_sdiff.1 hx).1, _, isCts_id, .inr fun x hx => by rw [app_lam hx, mem_sdiff, and_iff_right hx]⟩

/-- A continuous preimage is below the set. -/
theorem IsCts.pre_wLe (hf : IsCts f) (A : V) : WLe (SetModel.pre (Rl V) f A) A := ⟨f, hf, .inl rfl⟩

/-! ### Codes for the sets below a set of reals -/

/-- The set of reals with the code `c` relative to `A`: the set of the `x` with `cf (odd c) x ∈ A` if the first digit of `c` is `0`, and the set of the `x` with `cf (odd c) x ∉ A` if not. -/
noncomputable def rd (A c : V) : V := sep (Rl V) fun x => tg c = ∅ ↔ cf (odd c) x ∈ A

@[defn] protected theorem DT.rd {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => rd (f c) (g c) := by unfold SetModel.rd; prove_def

theorem mem_rd : x ∈ rd A c ↔ x ∈ Rl V ∧ (tg c = ∅ ↔ cf (odd c) x ∈ A) := mem_sep

theorem rd_subset (A c : V) : rd A c ⊆ Rl V := fun _ h => (mem_rd.1 h).1

/-- The set with the code `c` is below `A` if `odd c` is a code of a continuous function. -/
theorem rd_wLe (hc : IsCts (lam (Rl V) (cf (odd c)))) : WLe (rd A c) A := by
  refine wLe_iff.2 ⟨rd_subset A c, _, hc, ?_⟩
  by_cases h : tg c = ∅
  · exact .inl fun x hx => by rw [mem_rd, and_iff_right hx, app_lam hx, iff_true_left h]
  · exact .inr fun x hx => by rw [mem_rd, and_iff_right hx, app_lam hx, iff_false_left h]

/-- **Every set below `A` in the Wadge order has a code** relative to `A`. -/
theorem WLe.exists_rd (h : WLe B A) : ∃ c, c ∈ Rl V ∧ IsCts (lam (Rl V) (cf (odd c))) ∧ B = rd A c := by
  obtain ⟨hB, f, hf, h⟩ := wLe_iff.1 h
  obtain ⟨d, hd, h1⟩ := exists_code_cts hf
  have key : ∀ {t}, t ∈ (omega : V) → IsCts (lam (Rl V) (cf (odd (SetModel.mk t d)))) := fun ht => by rwa [odd_mk ht hd, lam_cf_eq hf h1]
  have h0 := empty_mem_omega (V := V)
  have h2 := succ_mem_omega h0
  rcases h with h | h
  · refine ⟨SetModel.mk ∅ d, mk_mem h0 hd, key h0, SetModel.ext fun x => ?_⟩
    rw [mem_rd, tg_mk h0 hd, odd_mk h0 hd, iff_true_left rfl]
    exact ⟨fun hx => ⟨hB x hx, by rw [h1 x (hB x hx)]; exact (h x (hB x hx)).1 hx⟩, fun ⟨hx, h3⟩ => (h x hx).2 (by rwa [← h1 x hx])⟩
  · refine ⟨SetModel.mk (succ ∅) d, mk_mem h2 hd, key h2, SetModel.ext fun x => ?_⟩
    rw [mem_rd, tg_mk h2 hd, odd_mk h2 hd, iff_false_left (succ_ne_empty _)]
    exact ⟨fun hx => ⟨hB x hx, by rw [h1 x (hB x hx)]; exact (h x (hB x hx)).1 hx⟩, fun ⟨hx, h3⟩ => (h x hx).2 (by rwa [← h1 x hx])⟩

theorem wLe_iff_exists_rd : WLe B A ↔ ∃ c, c ∈ Rl V ∧ IsCts (lam (Rl V) (cf (odd c))) ∧ B = rd A c :=
  ⟨WLe.exists_rd, fun ⟨_, _, hc, h⟩ => h ▸ rd_wLe hc⟩

/-! ### The jump -/

/-- The jump of the set of reals `A`. -/
noncomputable def jmp (A : V) : V := sep (Rl V) fun w => tg w = ∅ ↔ cf (odd w) (odd w) ∉ A

@[defn] protected theorem DT.jmp {f : (Fin n → V) → V} (hf : DT f) : DT fun c => jmp (f c) := by unfold SetModel.jmp; prove_def

theorem mem_jmp : x ∈ jmp A ↔ x ∈ Rl V ∧ (tg x = ∅ ↔ cf (odd x) (odd x) ∉ A) := mem_sep

theorem jmp_subset (A : V) : jmp A ⊆ Rl V := fun _ h => (mem_jmp.1 h).1

/-- **The jump of `A` is not below `A`.** -/
theorem not_wLe_jmp (A : V) : ¬ WLe (jmp A) A := fun h => by
  obtain ⟨-, f, hf, h⟩ := wLe_iff.1 h
  have key : ∀ {t}, t ∈ (omega : V) → ∃ c, c ∈ Rl V ∧ app f (SetModel.mk t c) = cf c c ∧ (SetModel.mk t c ∈ jmp A ↔ (t = ∅ ↔ cf c c ∉ A)) := fun {t} ht => by
    obtain ⟨c, hc, h1⟩ := exists_code_cts (hf.comp (isCts_mk ht))
    refine ⟨c, hc, by rw [h1 c hc, app_lam hc, app_lam hc], ?_⟩
    rw [mem_jmp, and_iff_right (mk_mem ht hc), tg_mk ht hc, odd_mk ht hc]
  have h0 := empty_mem_omega (V := V)
  have h2 := succ_mem_omega h0
  rcases h with h | h
  · obtain ⟨c, hc, h1, h3⟩ := key h0
    have h4 := h _ (mk_mem h0 hc)
    rw [h1, h3, iff_true_left rfl] at h4
    exact iff_not_self h4.symm
  · obtain ⟨c, hc, h1, h3⟩ := key h2
    have h4 := h _ (mk_mem h2 hc)
    rw [h1, h3, iff_false_left (succ_ne_empty _), not_not] at h4
    exact iff_not_self h4

/-- Under AD, any two sets of reals are comparable. -/
theorem AD.wLe_total (h : AD V) (hA : A ⊆ Rl V) (hB : B ⊆ Rl V) : WLe A B ∨ WLe B A :=
  (h.wadge hA hB).imp (fun ⟨f, hf, h1⟩ => ⟨f, hf, .inl h1⟩) fun ⟨f, hf, h1⟩ => ⟨f, hf, .inr h1⟩

theorem AD.wLe_jmp (h : AD V) (hA : A ⊆ Rl V) : WLe A (jmp A) := (h.wLe_total hA (jmp_subset A)).resolve_right (not_wLe_jmp A)

/-! ### The theorem of Martin and Monk -/

/-- Suppose that for each `n` the first player wins the Wadge game of `A_n` with `A_{n+1}` by the contraction `g₀(n)`, and the game with the complement of `A_{n+1}` by the contraction `g₁(n)`.
Then there is a flip set. -/
theorem exists_flip_of_contr {A g₀ g₁ : V}
    (h0 : ∀ n, n ∈ (omega : V) → IsContr (app g₀ n) ∧ ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ app (app g₀ n) y ∉ app A n))
    (h1 : ∀ n, n ∈ (omega : V) → IsContr (app g₁ n) ∧ ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ app (app g₁ n) y ∈ app A n)) :
    ∃ S : V, ∀ n, n ∈ (omega : V) → ∀ z, IsFunc z omega omega → app z n = ∅ → (z ∈ S ↔ flp n z ∉ S) := by
  -- the contractions that a real chooses
  let C : V → V → Prop := fun z F => ∀ n, n ∈ (omega : V) → (app z n = ∅ → app F n = app g₀ n) ∧ (app z n ≠ ∅ → app F n = app g₁ n)
  have hC : ∀ z F, C z F → ∀ n, n ∈ (omega : V) → IsContr (app F n) := fun z F hF n hn => by
    by_cases h2 : app z n = ∅
    · rw [(hF n hn).1 h2]; exact (h0 n hn).1
    · rw [(hF n hn).2 h2]; exact (h1 n hn).1
  have hCeq : ∀ z z' F F', C z F → C z' F' → ∀ n, n ∈ (omega : V) → app z n = app z' n → app F n = app F' n := fun z z' F F' hF hF' n hn he => by
    by_cases h2 : app z n = ∅
    · rw [(hF n hn).1 h2, (hF' n hn).1 (he ▸ h2)]
    · rw [(hF n hn).2 h2, (hF' n hn).2 (he ▸ h2)]
  have hex : ∀ z, ∃ F X, C z F ∧ IsFix F X := fun z => by
    obtain ⟨F, -, hF⟩ := exists_fn_of_unique (R := fun n y => (app z n = ∅ → y = app g₀ n) ∧ (app z n ≠ ∅ → y = app g₁ n)) (omega : V) (fun n _ => by
      by_cases h2 : app z n = ∅
      · exact ⟨_, fun _ => rfl, fun h => (h h2).elim⟩
      · exact ⟨_, fun h => (h2 h).elim, fun _ => rfl⟩) (fun n _ y y' hy hy' => by
      by_cases h2 : app z n = ∅
      · rw [hy.1 h2, hy'.1 h2]
      · rw [hy.2 h2, hy'.2 h2]) (by prove_def)
    obtain ⟨X, hX⟩ := exists_fixed (hC z F hF)
    exact ⟨F, X, hF, hX⟩
  -- the fixed point is unique
  have huniq : ∀ z F F' X X', C z F → C z F' → IsFix F X → IsFix F' X' → app X ∅ = app X' ∅ := fun z F F' X X' hF hF' hX hX' =>
    (mem_Rl.1 (hX.1.app_mem empty_mem_omega)).eq_of_rst (mem_Rl.1 (hX'.1.app_mem empty_mem_omega)) fun k hk =>
      hX.rst_eq hX' (hC z F hF) hk _ empty_mem_omega fun i hi _ _ => hCeq z z F F' hF hF' i hi rfl
  obtain ⟨S, hS⟩ : ∃ S : V, ∀ z F X, z ∈ Rl V → C z F → IsFix F X → (z ∈ S ↔ app X ∅ ∈ app A ∅) :=
    ⟨sep (Rl V) fun z => ∃ F X, (∀ n, n ∈ (omega : V) → (app z n = ∅ → app F n = app g₀ n) ∧ (app z n ≠ ∅ → app F n = app g₁ n)) ∧ IsFix F X ∧
      app X ∅ ∈ app A ∅, fun z F X hz hF hX => by
        rw [mem_sep, and_iff_right hz]
        exact ⟨fun ⟨F', X', hF', hX', h2⟩ => by rwa [huniq z F F' X X' hF hF' hX hX'], fun h2 => ⟨F, X, hF, hX, h2⟩⟩⟩
  refine ⟨S, fun n hn z hz hzn => ?_⟩
  have hz' := isFunc_flp (n := n) hz
  obtain ⟨F, x, hF, h2⟩ := hex z
  obtain ⟨F', x', hF', h2'⟩ := hex (flp n z)
  rw [hS z F x (mem_Rl.2 hz) hF h2, hS _ F' x' (mem_Rl.2 hz') hF' h2']
  have hd : ∀ i, i ∈ (omega : V) → i ≠ n → app F i = app F' i := fun i hi hin =>
    hCeq _ _ F F' hF hF' i hi (app_flp_ne (by rwa [hz.dom_eq]) hin).symm
  -- the two fixed points agree above `n`
  have hsn := succ_mem_omega hn
  have h3 : app x (succ n) = app x' (succ n) := (mem_Rl.1 (h2.1.app_mem hsn)).eq_of_rst (mem_Rl.1 (h2'.1.app_mem hsn)) fun k hk =>
    h2.rst_eq h2' (hC z F hF) hk _ hsn fun i hi hni _ => hd i hi fun h => mem_irrefl n (h ▸ hni n (mem_succ.2 (.inr rfl)))
  -- and they differ below
  have h4 : ∀ m, m ∈ (omega : V) → ∀ j, j ∈ (omega : V) → adn j m = n → (app x j ∈ app A j ↔ app x' j ∉ app A j) := fun m hm => by
    refine omega_induction (P := fun m => ∀ j, j ∈ (omega : V) → adn j m = n → (app x j ∈ app A j ↔ app x' j ∉ app A j)) (by prove_def) (fun j hj hjn => ?_) (fun m hm ih j hj hjn => ?_) hm
    · rw [adn_empty] at hjn
      subst hjn
      have h5 := h2'.1.app_mem hsn
      have h6 : app (flp j z) j ≠ ∅ := by rw [app_flp_self (by rwa [hz.dom_eq]), hzn]; exact swp_empty_ne
      rw [h2.2 j hj, h2'.2 j hj, h3, (hF j hj).1 hzn, (hF' j hj).2 h6, ← (h1 j hj).2 _ h5, (h0 j hj).2 _ h5, not_not]
    · have hj' := succ_mem_omega hj
      have h5 := ih _ hj' (by rw [succ_adn _ hm, ← adn_succ _ hm, hjn])
      have h6 : j ≠ n := fun h => mem_irrefl n (by have h7 := mem_adn_succ hj hm; rwa [hjn, h] at h7)
      have h7 := h2.1.app_mem hj'
      have h7' := h2'.1.app_mem hj'
      rw [h2.2 j hj, h2'.2 j hj, ← hd j hj h6]
      by_cases h8 : app z j = ∅
      · rw [(hF j hj).1 h8]
        have h9 := (h0 j hj).2 _ h7
        have h9' := (h0 j hj).2 _ h7'
        tauto
      · rw [(hF j hj).2 h8]
        have h9 := (h1 j hj).2 _ h7
        have h9' := (h1 j hj).2 _ h7'
        tauto
  exact h4 n hn ∅ empty_mem_omega (empty_adn hn)

/-- Under AD, a sequence of sets of reals in which no set is below the next one gives a flip set. -/
theorem AD.exists_flip_of_descending (h : AD V) (hA : ∀ n, n ∈ (omega : V) → app A n ⊆ Rl V) (hd : ∀ n, n ∈ (omega : V) → ¬ WLe (app A n) (app A (succ n))) :
    ∃ S : V, ∀ n, n ∈ (omega : V) → ∀ z, IsFunc z omega omega → app z n = ∅ → (z ∈ S ↔ flp n z ∉ S) := by
  -- codes of the contractions are reals, so AD gives the choice
  have key : ∀ {g d : V}, IsContr g → (∀ x, x ∈ Rl V → cf d x = app g x) → IsContr (lam (Rl V) (cf d)) := fun hg h1 => by rwa [lam_cf_eq hg.isCts h1]
  obtain ⟨c₀, -, h0⟩ := h.exists_seq (P := fun n d => IsContr (lam (Rl V) (cf d)) ∧ ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ cf d y ∉ app A n)) (fun n hn => by
    obtain ⟨g, hg, h1⟩ := (h.wadge_game (hA n hn) _).resolve_left fun ⟨f, hf, h1⟩ => hd n hn ⟨f, hf, .inl h1⟩
    obtain ⟨d, hd, h2⟩ := exists_code_cts hg.isCts
    exact ⟨d, hd, key hg h2, fun y hy => by rw [h2 y hy]; exact h1 y hy⟩) (by prove_def)
  obtain ⟨c₁, -, h1⟩ := h.exists_seq (P := fun n d => IsContr (lam (Rl V) (cf d)) ∧ ∀ y, y ∈ Rl V → (y ∈ app A (succ n) ↔ cf d y ∈ app A n)) (fun n hn => by
    obtain ⟨g, hg, h1⟩ := (h.wadge_game (hA n hn) (Rl V \ app A (succ n))).resolve_left fun ⟨f, hf, h1⟩ => hd n hn ⟨f, hf, .inr h1⟩
    obtain ⟨d, hd, h2⟩ := exists_code_cts hg.isCts
    refine ⟨d, hd, key hg h2, fun y hy => ?_⟩
    have h3 := h1 y hy
    rw [mem_sdiff, and_iff_right hy] at h3
    rw [h2 y hy]; exact not_iff_not.1 h3) (by prove_def)
  refine exists_flip_of_contr (A := A) (g₀ := lam omega fun n => lam (Rl V) fun x => cf (app c₀ n) x) (g₁ := lam omega fun n => lam (Rl V) fun x => cf (app c₁ n) x)
    (fun n hn => ?_) fun n hn => ?_
  · rw [app_lam hn]
    exact ⟨(h0 n hn).1, fun y hy => by rw [app_lam hy]; exact (h0 n hn).2 y hy⟩
  · rw [app_lam hn]
    exact ⟨(h1 n hn).1, fun y hy => by rw [app_lam hy]; exact (h1 n hn).2 y hy⟩

end ZF

/-! ### Uniform definitions -/

section Uniform

variable {f g : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.wLe (hf : UT f) (hg : UT g) : UP fun A c => WLe (f A c) (g A c) := by unfold SetModel.WLe IsCts SetModel.pre IsOpenR; prove_up

@[defnu] protected theorem UT.rd (hf : UT f) (hg : UT g) : UT fun A c => rd (f A c) (g A c) := by unfold SetModel.rd; prove_up

@[defnu] protected theorem UT.jmp (hf : UT f) : UT fun A c => jmp (f A c) := by unfold SetModel.jmp; prove_up

end Uniform

/-! ### Absoluteness -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem map_pre (X f A : W) : e (SetModel.pre X f A) = SetModel.pre (e X) (e f) (e A) :=
  e.map_sep (P' := fun x => app (e f) x ∈ e A) fun x _ => by rw [← e.map_app, e.mem_iff]

variable (hR : e (Rl W) = Rl U)

include hR

/-- **The set with the code `c` relative to `A` is absolute** between models of ZF with the same reals. -/
theorem map_rd (A c : W) : e (rd A c) = rd (e A) (e c) := by
  rw [rd, e.map_sep (P' := fun x => tg (e c) = ∅ ↔ cf (odd (e c)) x ∈ e A) fun x _ => by
    rw [← e.map_odd, ← e.map_cf, e.mem_iff, ← e.map_tg, ← e.map_empty, e.eq_iff], hR]
  rfl

theorem map_jmp (A : W) : e (jmp A) = jmp (e A) := by
  rw [jmp, e.map_sep (P' := fun x => tg x = ∅ ↔ cf (odd x) (odd x) ∉ e A) fun x _ => by
    rw [← e.map_odd, ← e.map_cf, e.mem_iff, ← e.map_tg, ← e.map_empty, e.eq_iff], hR]
  rfl

theorem isCts_iff {f : W} : IsCts (e f) ↔ IsCts f := by
  rw [SetModel.isCts_iff, SetModel.isCts_iff, ← hR, e.isFunc_iff, ← e.map_omega, e.forall_mem]
  refine and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ => ?_
  rw [e.forall_mem]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  rw [e.exists_mem (P := fun n => ∀ y, y ∈ e (Rl W) → rst y n = rst (e x) n → app (app (e f) y) (e k) = app (app (e f) (e x)) (e k))]
  refine exists_congr fun n => and_congr_right fun _ => ?_
  rw [e.forall_mem]
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  rw [← e.map_rst, ← e.map_rst, e.eq_iff, ← e.map_app, ← e.map_app, ← e.map_app, ← e.map_app, e.eq_iff]

/-- **The Wadge order is absolute** between models of ZF with the same reals. -/
theorem wLe_iff {A B : W} : WLe (e A) (e B) ↔ WLe A B := by
  constructor
  · rintro ⟨f, hf, h⟩
    obtain ⟨c, hc, h1⟩ := exists_code_cts hf
    rw [← hR] at hc
    obtain ⟨c, -, rfl⟩ := e.mem_map.1 hc
    have h2 : e (lam (Rl W) (cf c)) = f := by
      rw [e.map_lam (F' := cf (e c)) fun x _ => e.map_cf c x, hR]; exact lam_cf_eq hf h1
    subst h2
    refine ⟨_, (e.isCts_iff hR).1 hf, ?_⟩
    rwa [← hR, ← e.map_sdiff, ← e.map_pre, ← e.map_pre, e.eq_iff, e.eq_iff] at h
  · rintro ⟨f, hf, h⟩
    refine ⟨e f, (e.isCts_iff hR).2 hf, ?_⟩
    rwa [← hR, ← e.map_sdiff, ← e.map_pre, ← e.map_pre, e.eq_iff, e.eq_iff]

end EndEmb

end SetModel
