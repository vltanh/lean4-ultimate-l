module

public import UltimateL.Basic.Suslin.CodeClasses
public import UltimateL.Basic.Suslin.TreeTypes

/-!
# Codes for types over a tree

Let `T` be a tree on `ω × κ`. All types of finite sequences over `T` have codes in one code `tcS T κ` on the ordinal `tcL T κ`.

* `tru_tcn_ten_iff`, `tru_tcn_nine_iff`: the nodes `⟨μ, 10, s, ∅⟩` and `⟨μ, 9, s, ∅⟩` of this code are true at the elements and at the non-elements of `typ T κ s`. The ordinal `μ = rkU T κ` is
  the set of the ranks of finite sequences over reals outside the projection of `T`, and the node `⟨β, 2, t, w⟩` says that the rank of `t` is at least `β` (`tru_tcn_two_iff`).

The ultrapower `ulS S l c` of a code `S` on `l` by the cone filter is a code on the set `ulL l c` of the ranks of the functions in `Fnd l`. Under AD:

* `tru_ulS`: the rank of `f` is true at `y` if and only if `f(z)` is true at `y` for all `z` in a cone.
* `clN_ulS`: at each real `x`, the class of the rank of `f` is the class of `f(z)`, for all `z` in a cone. So the ultrapower has an indexing with the numbers of any given indexing of `S`
  (`IsIndexing.exists_ulS`).

A type `e` over `T`, which agrees with the type of a finite sequence on each countable set of reals, therefore has a code, and so has its complement: they are the sets coded by two nodes of the
ultrapower of `tcS T κ` (`AD.exists_cdA_type`, `AD.exists_code_type`).

## References

* P. B. Larson, *Extensions of the Axiom of Determinacy*, Chapter 11.
* T. M. Wilson, *Contributions to descriptive inner model theory*, Chapter 3.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### The ranks over a tree -/

section Ranks

variable {T κ x t γ β : V}

/-- The set of the ranks `trk T κ x t` for the reals `x` outside the projection of `T` and the finite sequences `t` of elements of `κ`. -/
noncomputable def rkU (T κ : V) : V := repl (prod (Rl V \ proj T κ) (FinSeq κ)) fun p => app (trk T κ (pfst p)) (psnd p)

@[defn] protected theorem DT.rkU {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => rkU (f c) (g c) := by unfold SetModel.rkU; prove_def

theorem mem_rkU : γ ∈ rkU T κ ↔ ∃ x t, x ∈ Rl V ∧ x ∉ proj T κ ∧ t ∈ FinSeq κ ∧ γ = app (trk T κ x) t := by
  rw [rkU, mem_repl]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, t, hx, ht, rfl⟩ := mem_prod.1 hp
    obtain ⟨hx, hxp⟩ := mem_sdiff.1 hx
    exact ⟨x, t, hx, hxp, ht, by rw [pfst_opair, psnd_opair]⟩
  · rintro ⟨x, t, hx, hxp, ht, rfl⟩
    exact ⟨_, opair_mem_prod.2 ⟨mem_sdiff.2 ⟨hx, hxp⟩, ht⟩, by rw [pfst_opair, psnd_opair]⟩

theorem isOrd_rkU (hκ : IsOrd κ) (hT : IsTreeOn T κ) : IsOrd (rkU T κ) := by
  refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩ <;> obtain ⟨x, t, hx, hxp, ht, rfl⟩ := mem_rkU.1 hy
  · obtain ⟨r, hr, -, rfl⟩ := (mem_trk hκ hT hx hxp ht).1 hz
    exact mem_rkU.2 ⟨x, r, hx, hxp, hr, rfl⟩
  · exact (isOrd_trk hκ hT hx hxp ht).1

/-- The elements of the rank of `t` are the ordinals that are at most the rank of a one-step extension of `t` in the tree over `x`. -/
theorem mem_trk_snoc (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hx : x ∈ Rl V) (h : x ∉ proj T κ) (ht : t ∈ FinSeq κ) (hγ : IsOrd γ) :
    γ ∈ app (trk T κ x) t ↔ ∃ ξ, ξ ∈ κ ∧ opair (rst x (succ (dom t))) (snoc t ξ) ∈ T ∧ γ ⊆ app (trk T κ x) (snoc t ξ) := by
  obtain ⟨hd, htf⟩ := mem_FinSeq_dom ht
  constructor
  · intro h1
    obtain ⟨r, hr, h2, rfl⟩ := (mem_trk hκ hT hx h ht).1 h1
    obtain ⟨-, h3, h4, h5⟩ := opair_mem_trR.1 h2
    obtain ⟨hrd, hrf⟩ := mem_FinSeq_dom hr
    have h6 := snoc_rst_of_mem hr h3
    rw [← h4] at h6
    have h7 := succ_subset_of_mem hrd h3
    refine ⟨app r (dom t), hrf.app_mem h3, ?_, ?_⟩
    · have h8 := hT.2 _ _ (succ (dom t)) h5 (succ_mem_omega hd)
      rwa [rst_rst h7, ← h6] at h8
    · rw [h6]
      rcases ((isOrd_of_mem_omega (succ_mem_omega hd)).subset_iff (isOrd_of_mem_omega hrd)).1 h7 with h8 | h8
      · exact (isOrd_trk hκ hT hx h (rst_mem_FinSeq_num hr (succ_mem_omega hd))).1 _ (trk_rst_mem hκ hT hx h hr h8 h5)
      · rw [h8, hrf.rst_self]; exact Subset.refl _
  · rintro ⟨ξ, hξ, h1, h2⟩
    have hs := snoc_mem_FinSeq ht hξ
    have hsd := dom_snoc ht hξ
    have h3 := trk_rst_mem (m := dom t) hκ hT hx h hs (by rw [hsd]; exact mem_succ.2 (.inr rfl)) (by rwa [hsd])
    rw [htf.rst_snoc hξ] at h3
    exact hγ.mem_of_subset_of_mem (isOrd_trk hκ hT hx h ht) h2 h3

end Ranks

/-! ### The code -/

section Circuit

variable {T κ c x β j t w β' j' t' w' k : V}

/-- A sequence of length `1`, which is used as a mark. -/
noncomputable def oneS : V := snoc ∅ ∅

open Classical in
/-- The first real of the code `c` if `w` is empty, and the second one otherwise. -/
noncomputable def crS (w c : V) : V := if w = ∅ then crL c else crR c

open Classical in
/-- The position in `c` of the digit `n` of the real `crS w c`. -/
noncomputable def poS (w n : V) : V := if w = ∅ then succ (dbl (dbl (succ (dbl n)))) else succ (dbl (succ (dbl (succ (dbl n)))))

/-- The set of the new nodes `⟨β, j, t, w⟩` of the code `tcS T κ`. -/
noncomputable def tcN (T κ : V) : V := prod (succ (rkU T κ)) (prod (num 11) (prod (FinSeq κ) (FinSeq κ)))

/-- The lexicographic order of these nodes. -/
noncomputable def tcR (T κ : V) : V := lexR (memR (succ (rkU T κ))) (succ (rkU T κ))
  (lexR (memR (num 11)) (num 11) (lexR (seqR κ) (FinSeq κ) (seqR κ) (FinSeq κ)) (prod (FinSeq κ) (FinSeq κ))) (prod (num 11) (prod (FinSeq κ) (FinSeq κ)))

/-- The atom `k` is a successor of the node `⟨β, j, t, w⟩`. For `j = 0` these are the atoms that contradict that `t` is an initial segment of the real `crS w c`, and for `j = 6, 7, 8` those that
contradict that `j - 6`, `dom t` and `dom w` are the three numbers of the code `c`. -/
def TcK (j t w k : V) : Prop := (j = num 0 ∧ ∃ i m, i ∈ dom t ∧ m ∈ (omega : V) ∧ m ≠ app t i ∧ k = pr (poS w i) m) ∨ ((j = num 6 ∨ j = num 7 ∨ j = num 8) ∧
  ((∃ m, m ∈ (omega : V) ∧ ¬ ((j = num 6 ∧ m = num 0) ∨ (j = num 7 ∧ m = num 1) ∨ (j = num 8 ∧ m = num 2)) ∧ k = pr (num 0) m) ∨
    (∃ m, m ∈ (omega : V) ∧ m ≠ dom t ∧ k = pr (num 1) m) ∨ ∃ m, m ∈ (omega : V) ∧ m ≠ dom w ∧ k = pr (num 3) m))

/-- The node `⟨β', j', t', w'⟩` is a successor of the node `⟨β, j, t, w⟩`. -/
def TcC (T κ β j t w β' j' t' w' : V) : Prop :=
  (j = num 1 ∧ j' = num 0 ∧ β' = ∅ ∧ opair t' t ∈ T ∧ w' = w) ∨
  (j = num 2 ∧ ((j' = num 1 ∧ β' = ∅ ∧ t' = t ∧ w' = w) ∨ (j' = num 3 ∧ β' ∈ β ∧ t' = t ∧ w' = w))) ∨
  (j = num 3 ∧ j' = num 2 ∧ β' = β ∧ (∃ ξ, ξ ∈ κ ∧ t' = snoc t ξ) ∧ w' = w) ∨
  (j = num 4 ∧ j' = num 2 ∧ β' = β ∧ t' = t ∧ w' = ∅) ∨
  (j = num 5 ∧ ((j' = num 4 ∧ β' = β ∧ t' = t ∧ w' = ∅) ∨ (j' = num 2 ∧ β' = β ∧ t' = w ∧ w' = oneS))) ∨
  (j = num 7 ∧ j' = num 1 ∧ β' = ∅ ∧ t' = t ∧ w' = ∅) ∨
  (j = num 8 ∧ ((j' = num 2 ∧ β' = β ∧ t' = ∅ ∧ (w' = ∅ ∨ w' = oneS)) ∨ (j' = num 5 ∧ β' ∈ β ∧ β' ≠ ∅ ∧ t' = t ∧ w' = w))) ∨
  (j = num 9 ∧ (j' = num 6 ∨ j' = num 7 ∨ j' = num 8) ∧ β' = β ∧ ∃ k k', k ∈ succ (dom t) ∧ k' ∈ succ (dom t) ∧ t' = rst t k ∧ w' = rst t k') ∨
  (j = num 10 ∧ j' = num 9 ∧ β' = β ∧ t' = t ∧ w' = ∅)

@[defn] protected theorem DT.oneS : DT fun _ : Fin n → V => (oneS : V) := .const _

open Classical in
@[defn] protected theorem DT.crS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => crS (f c) (g c) := by unfold SetModel.crS; prove_def

open Classical in
@[defn] protected theorem DT.poS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => poS (f c) (g c) := by unfold SetModel.poS; prove_def

@[defn] protected theorem DT.tcN {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => tcN (f c) (g c) := by unfold SetModel.tcN; prove_def

@[defn] protected theorem DT.tcR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => tcR (f c) (g c) := by unfold SetModel.tcR; prove_def

/-- The set of the pairs of a new node and an atom that is a successor of it. -/
noncomputable def tcA (T κ : V) : V := sep (prod (tcN T κ) omega) fun z => TcK (pfst (psnd (pfst z))) (pfst (psnd (psnd (pfst z)))) (psnd (psnd (psnd (pfst z)))) (psnd z)

/-- The set of the pairs of a new node and a new node that is a successor of it. -/
noncomputable def tcB (T κ : V) : V := sep (prod (tcN T κ) (tcN T κ)) fun z =>
  TcC T κ (pfst (pfst z)) (pfst (psnd (pfst z))) (pfst (psnd (psnd (pfst z)))) (psnd (psnd (psnd (pfst z))))
    (pfst (psnd z)) (pfst (psnd (psnd z))) (pfst (psnd (psnd (psnd z)))) (psnd (psnd (psnd (psnd z))))

theorem mem_tcA {z : V} : z ∈ tcA T κ ↔ z ∈ prod (tcN T κ) omega ∧ TcK (pfst (psnd (pfst z))) (pfst (psnd (psnd (pfst z)))) (psnd (psnd (psnd (pfst z)))) (psnd z) := by
  unfold tcA; exact mem_sep (by unfold TcK; prove_def)

theorem mem_tcB {z : V} : z ∈ tcB T κ ↔ z ∈ prod (tcN T κ) (tcN T κ) ∧ TcC T κ (pfst (pfst z)) (pfst (psnd (pfst z))) (pfst (psnd (psnd (pfst z)))) (psnd (psnd (psnd (pfst z))))
    (pfst (psnd z)) (pfst (psnd (psnd z))) (pfst (psnd (psnd (psnd z)))) (psnd (psnd (psnd (psnd z)))) := by
  unfold tcB; exact mem_sep (by unfold TcC; prove_def)

theorem mem_tcN : opair β (opair j (opair t w)) ∈ tcN T κ ↔ β ∈ succ (rkU T κ) ∧ j ∈ (num 11 : V) ∧ t ∈ FinSeq κ ∧ w ∈ FinSeq κ := by
  rw [tcN, opair_mem_prod, opair_mem_prod, opair_mem_prod]

theorem exists_of_mem_tcN {p : V} (hp : p ∈ tcN T κ) : ∃ β j t w, p = opair β (opair j (opair t w)) := by
  obtain ⟨β, a, -, ha, rfl⟩ := mem_prod.1 hp
  obtain ⟨j, b, -, hb, rfl⟩ := mem_prod.1 ha
  obtain ⟨t, w, -, -, rfl⟩ := mem_prod.1 hb
  exact ⟨β, j, t, w, rfl⟩

theorem opair_mem_tcA : opair (opair β (opair j (opair t w))) k ∈ tcA T κ ↔ (opair β (opair j (opair t w)) ∈ tcN T κ ∧ k ∈ (omega : V)) ∧ TcK j t w k := by
  rw [mem_tcA, opair_mem_prod]; simp only [pfst_opair, psnd_opair]

theorem opair_mem_tcB : opair (opair β (opair j (opair t w))) (opair β' (opair j' (opair t' w'))) ∈ tcB T κ ↔
    (opair β (opair j (opair t w)) ∈ tcN T κ ∧ opair β' (opair j' (opair t' w')) ∈ tcN T κ) ∧ TcC T κ β j t w β' j' t' w' := by
  rw [mem_tcB, opair_mem_prod]; simp only [pfst_opair, psnd_opair]

/-- **The code for the types over `T`.** -/
noncomputable def tcS (T κ : V) : V := xC (atC V) omega (tcR T κ) (tcN T κ) (tcA T κ) (tcB T κ)

/-- The ordinal of the code `tcS T κ`. -/
noncomputable def tcL (T κ : V) : V := xl omega (tcR T κ) (tcN T κ)

/-- The node `⟨β, j, t, w⟩` of the code `tcS T κ`. -/
noncomputable def tcn (T κ β j t w : V) : V := xn omega (tcR T κ) (tcN T κ) (opair β (opair j (opair t w)))

@[defn] protected theorem DT.tcS {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => tcS (f c) (g c) := by
  unfold SetModel.tcS SetModel.atC SetModel.tcA SetModel.tcB TcK TcC; prove_def

@[defn] protected theorem DT.tcL {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => tcL (f c) (g c) := by unfold SetModel.tcL; prove_def

@[defn] protected theorem DT.tcn {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DT fun c => tcn (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.tcn; prove_def

theorem oneS_mem (h0 : ∅ ∈ κ) : (oneS : V) ∈ FinSeq κ := snoc_mem_FinSeq (empty_mem_FinSeq κ) h0

theorem oneS_ne : (oneS : V) ≠ ∅ := nonempty_iff.2 ⟨opair (dom ∅) ∅, by unfold oneS snoc; simp⟩

section Nodes

variable (hκ : IsOrd κ) (hT : IsTreeOn T κ)

include hκ hT

theorem isWellOn_tcR : IsWellOn (tcR T κ) (tcN T κ) :=
  isWellOn_lexR (isWellOn_memR (isOrd_rkU hκ hT).succ) (isWellOn_lexR (isWellOn_memR (isOrd_of_mem_omega (num_mem_omega 11))) (isWellOn_lexR (isWellOn_seqR hκ) (isWellOn_seqR hκ)))

theorem isCode_tcS : IsCode (tcS T κ) (tcL T κ) := isCode_xC isCode_atC (isWellOn_tcR hκ hT)

theorem tcn_mem (h : opair β (opair j (opair t w)) ∈ tcN T κ) : tcn T κ β j t w ∈ tcL T κ := xn_mem_xl (isWellOn_tcR hκ hT) h

omit hκ hT in
theorem opair_mem_tcR (h : opair β (opair j (opair t w)) ∈ tcN T κ) (h' : opair β' (opair j' (opair t' w')) ∈ tcN T κ) (h1 : β ∈ β' ∨ (β = β' ∧ j ∈ j')) :
    opair (opair β (opair j (opair t w))) (opair β' (opair j' (opair t' w'))) ∈ tcR T κ := by
  obtain ⟨h2, h3, h4⟩ := mem_tcN.1 h
  obtain ⟨h2', h3', h4'⟩ := mem_tcN.1 h'
  have e := opair_mem_prod.2 h4
  have e' := opair_mem_prod.2 h4'
  exact opair_mem_lexR.2 ⟨⟨⟨h2, opair_mem_prod.2 ⟨h3, e⟩⟩, h2', opair_mem_prod.2 ⟨h3', e'⟩⟩, h1.imp (fun h => opair_mem_memR.2 ⟨h2, h2', h⟩) fun h => ⟨h.1,
    opair_mem_lexR.2 ⟨⟨⟨h3, e⟩, h3', e'⟩, .inl (opair_mem_memR.2 ⟨h3, h3', h.2⟩)⟩⟩⟩

/-- The successors of a node come before it. -/
theorem tcB_lt {p q : V} (h : opair p q ∈ tcB T κ) : opair q p ∈ tcR T κ := by
  obtain ⟨hp, hq⟩ := opair_mem_prod.1 (mem_tcB.1 h).1
  obtain ⟨β, j, t, w, rfl⟩ := exists_of_mem_tcN hp
  obtain ⟨β', j', t', w', rfl⟩ := exists_of_mem_tcN hq
  refine opair_mem_tcR hq hp ?_
  have hβ := (isOrd_rkU hκ hT).succ.mem (mem_tcN.1 hp).1
  have h0 : ∀ {i m : ℕ}, i < m → ∅ ∈ β ∨ ∅ = β ∧ (num i : V) ∈ num m := fun h => (empty_mem_or_eq hβ).imp_right fun h1 => ⟨h1, num_mem_num h⟩
  rcases (opair_mem_tcB.1 h).2 with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, ⟨rfl, rfl, -⟩ | ⟨rfl, h1, -⟩⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩⟩ |
    ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, ⟨rfl, rfl, -⟩ | ⟨rfl, h1, -⟩⟩ | ⟨rfl, rfl | rfl | rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩
  · exact h0 (by decide)
  · exact h0 (by decide)
  · exact .inl h1
  · exact .inr ⟨rfl, num_mem_num (by decide)⟩
  · exact .inr ⟨rfl, num_mem_num (by decide)⟩
  · exact .inr ⟨rfl, num_mem_num (by decide)⟩
  · exact .inr ⟨rfl, num_mem_num (by decide)⟩
  · exact h0 (by decide)
  · exact .inr ⟨rfl, num_mem_num (by decide)⟩
  · exact .inl h1
  · exact .inr ⟨rfl, num_mem_num (by decide)⟩
  · exact .inr ⟨rfl, num_mem_num (by decide)⟩
  · exact .inr ⟨rfl, num_mem_num (by decide)⟩
  · exact .inr ⟨rfl, num_mem_num (by decide)⟩

/-- **The truth value of a new node.** -/
theorem tru_tcn (hp : opair β (opair j (opair t w)) ∈ tcN T κ) : Tru (tcS T κ) c (tcn T κ β j t w) ↔ (∀ k, k ∈ (omega : V) → TcK j t w k → ¬ Atm c k) ∧
    ∀ β' j' t' w', opair β' (opair j' (opair t' w')) ∈ tcN T κ → TcC T κ β j t w β' j' t' w' → ¬ Tru (tcS T κ) c (tcn T κ β' j' t' w') := by
  rw [tcn, tcS, tru_xC_new isCode_atC (isWellOn_tcR hκ hT) hp fun q _ h => tcB_lt hκ hT h]
  refine and_congr (forall_congr' fun k => imp_congr_right fun hk => ?_) ⟨fun h β' j' t' w' hq h1 => h _ hq (opair_mem_tcB.2 ⟨⟨hp, hq⟩, h1⟩), fun h q hq h1 => ?_⟩
  · rw [opair_mem_tcA, tru_omega hk, and_iff_right ⟨hp, hk⟩]
  · obtain ⟨β', j', t', w', rfl⟩ := exists_of_mem_tcN hq
    exact h β' j' t' w' hq (opair_mem_tcB.1 h1).2

end Nodes

/-! ### The truth values of the nodes -/

section Digits

variable {i : V}

theorem poS_mem (w : V) (hi : i ∈ (omega : V)) : poS w i ∈ (omega : V) := by
  have h := succ_mem_omega (dbl_mem hi)
  unfold poS
  split_ifs
  · exact succ_mem_omega (dbl_mem (dbl_mem h))
  · exact succ_mem_omega (dbl_mem (succ_mem_omega (dbl_mem h)))

theorem crS_mem (w : V) (hc : c ∈ Rl V) : crS w c ∈ Rl V := by
  unfold crS
  split_ifs
  · exact crL_mem hc
  · exact crR_mem hc

theorem app_crS (w c : V) (hi : i ∈ (omega : V)) : app (crS w c) i = app c (poS w i) := by
  have h := succ_mem_omega (dbl_mem hi)
  unfold crS poS
  split_ifs
  · rw [crL, app_odd hi, app_evn h, app_odd (dbl_mem h)]
  · rw [crR, app_odd hi, app_odd h, app_odd (succ_mem_omega (dbl_mem h))]

theorem cnL_eq (c : V) : cnL c = app c (num 1) := by
  rw [cnL, tg, app_evn empty_mem_omega, dbl_empty, app_odd empty_mem_omega, dbl_empty]; rfl

theorem cnR_eq (c : V) : cnR c = app c (num 3) := by
  have h : succ (dbl (∅ : V)) = num 1 := by rw [dbl_empty]; rfl
  rw [cnR, tg, app_odd empty_mem_omega, h, app_odd (num_mem_omega 1), num, dbl_succ (num_mem_omega 0), num, dbl_empty]; rfl

theorem crS_empty (c : V) : crS ∅ c = crL c := ite_eq_left rfl

theorem crS_oneS (c : V) : crS oneS c = crR c := ite_eq_right oneS_ne

end Digits

section Truth

variable (hκ : IsOrd κ) (hT : IsTreeOn T κ) (hω : omega ⊆ κ) (hc : c ∈ Rl V)

include hκ hT

theorem empty_mem_succ_rkU : ∅ ∈ succ (rkU T κ) := empty_mem_succ_ord (isOrd_rkU hκ hT)

include hω hc

omit hω in
theorem tru_tcn_zero (hβ : β ∈ succ (rkU T κ)) (ht : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) :
    Tru (tcS T κ) c (tcn T κ β (num 0) t w) ↔ rst (crS w c) (dom t) = t := by
  obtain ⟨hd, ht'⟩ := mem_FinSeq_dom ht
  have hx := mem_Rl.1 (crS_mem w hc)
  have hxs := hx.rst (mem_omega_subset hd)
  rw [tru_tcn hκ hT (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, hw⟩)]
  constructor
  · rintro ⟨h, -⟩
    refine hxs.isFn.ext ht'.isFn fun n hn => ?_
    have hno := mem_omega_subset hd n hn
    rw [hx.app_rst (mem_omega_subset hd) hn, app_crS w c hno]
    by_contra hne
    have hm := (mem_Rl.1 hc).app_mem (poS_mem w hno)
    exact h _ (pr_mem (poS_mem w hno) hm) (.inl ⟨rfl, _, _, hn, hm, hne, rfl⟩) ⟨_, poS_mem w hno, rfl⟩
  · intro h
    refine ⟨fun j _ hj h1 => ?_, fun β' j' t' w' _ hq => ?_⟩
    · rcases hj with ⟨-, n, m, hn, hm, hne, rfl⟩ | ⟨h2, -⟩
      · have hno := mem_omega_subset hd n hn
        rw [atm_pr hc (poS_mem w hno) hm, ← app_crS w c hno] at h1
        exact hne (by rw [← h1, ← hx.app_rst (mem_omega_subset hd) hn, h])
      · simp [num_eq_iff] at h2
    · simp [TcC, num_eq_iff] at hq

theorem tru_tcn_one (hβ : β ∈ succ (rkU T κ)) (ht : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) :
    Tru (tcS T κ) c (tcn T κ β (num 1) t w) ↔ opair (rst (crS w c) (dom t)) t ∉ T := by
  have h0 := empty_mem_succ_rkU hκ hT
  have hs : ∀ s, opair s t ∈ T → s ∈ FinSeq κ ∧ dom s = dom t := fun s hs => by
    obtain ⟨n, hn, hs, ht⟩ := hT.exists_of_mem hs
    exact ⟨mem_FinSeq.2 ⟨n, hn, hs.isFn.isFunc fun i hi => hω _ (hs.app_mem hi)⟩, hs.dom_eq.trans ht.dom_eq.symm⟩
  rw [tru_tcn hκ hT (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, hw⟩)]
  constructor
  · rintro ⟨-, h⟩ h1
    obtain ⟨h2, h3⟩ := hs _ h1
    exact h ∅ (num 0) (rst (crS w c) (dom t)) w (mem_tcN.2 ⟨h0, num_mem_num (by decide), h2, hw⟩) (.inl ⟨rfl, rfl, rfl, h1, rfl⟩)
      ((tru_tcn_zero hκ hT hc h0 h2 hw).2 (by rw [h3]))
  · intro h
    refine ⟨fun j _ hj => by simp [TcK, num_eq_iff] at hj, fun β' j' t' w' _ hq h1 => ?_⟩
    simp only [TcC, num_eq_iff, true_and, OfNat.one_ne_ofNat, false_and, or_false] at hq
    obtain ⟨rfl, rfl, h3, rfl⟩ := hq
    have h2 := (tru_tcn_zero hκ hT hc h0 (hs t' h3).1 hw).1 h1
    rw [(hs t' h3).2] at h2
    exact h (h2.symm ▸ h3)

theorem tru_tcn_two (hβ : β ∈ succ (rkU T κ)) (ht : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) :
    Tru (tcS T κ) c (tcn T κ β (num 2) t w) ↔ opair (rst (crS w c) (dom t)) t ∈ T ∧ ∀ γ, γ ∈ β → ¬ Tru (tcS T κ) c (tcn T κ γ (num 3) t w) := by
  have h0 := empty_mem_succ_rkU hκ hT
  have hγ : ∀ γ, γ ∈ β → γ ∈ succ (rkU T κ) := fun γ h => (isOrd_rkU hκ hT).succ.trans h hβ
  rw [tru_tcn hκ hT (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, hw⟩)]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨not_not.1 fun h1 => ?_, fun γ h1 => ?_⟩
    · exact h ∅ (num 1) t w (mem_tcN.2 ⟨h0, num_mem_num (by decide), ht, hw⟩) (.inr (.inl ⟨rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩)) ((tru_tcn_one hκ hT hω hc h0 ht hw).2 h1)
    · exact h γ (num 3) t w (mem_tcN.2 ⟨hγ γ h1, num_mem_num (by decide), ht, hw⟩) (.inr (.inl ⟨rfl, .inr ⟨rfl, h1, rfl, rfl⟩⟩))
  · rintro ⟨h1, h2⟩
    refine ⟨fun j _ hj => by simp [TcK, num_eq_iff] at hj, fun β' j' t' w' _ hq => ?_⟩
    simp only [TcC, num_eq_iff, OfNat.ofNat_ne_one, Nat.reduceEqDiff, false_and, false_or, true_and, or_false] at hq
    rcases hq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, h3, rfl, rfl⟩
    · exact fun h => (tru_tcn_one hκ hT hω hc h0 ht hw).1 h h1
    · exact h2 _ h3

omit hω hc in
theorem tru_tcn_three (hβ : β ∈ succ (rkU T κ)) (ht : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) :
    Tru (tcS T κ) c (tcn T κ β (num 3) t w) ↔ ∀ ξ, ξ ∈ κ → ¬ Tru (tcS T κ) c (tcn T κ β (num 2) (snoc t ξ) w) := by
  rw [tru_tcn hκ hT (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, hw⟩)]
  constructor
  · rintro ⟨-, h⟩ ξ hξ
    exact h β (num 2) (snoc t ξ) w (mem_tcN.2 ⟨hβ, num_mem_num (by decide), snoc_mem_FinSeq ht hξ, hw⟩) (.inr (.inr (.inl ⟨rfl, rfl, rfl, ⟨ξ, hξ, rfl⟩, rfl⟩)))
  · intro h
    refine ⟨fun j _ hj => by simp [TcK, num_eq_iff] at hj, fun β' j' t' w' _ hq => ?_⟩
    simp only [TcC, num_eq_iff, OfNat.ofNat_ne_one, Nat.reduceEqDiff, false_and, false_or, true_and, or_false] at hq
    obtain ⟨rfl, rfl, ⟨ξ, hξ, rfl⟩, rfl⟩ := hq
    exact h ξ hξ

omit hω hc in
theorem tru_tcn_four (hβ : β ∈ succ (rkU T κ)) (ht : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) :
    Tru (tcS T κ) c (tcn T κ β (num 4) t w) ↔ ¬ Tru (tcS T κ) c (tcn T κ β (num 2) t ∅) := by
  rw [tru_tcn hκ hT (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, hw⟩)]
  constructor
  · rintro ⟨-, h⟩
    exact h β (num 2) t ∅ (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, empty_mem_FinSeq κ⟩) (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))))
  · intro h
    refine ⟨fun j _ hj => by simp [TcK, num_eq_iff] at hj, fun β' j' t' w' _ hq => ?_⟩
    simp only [TcC, num_eq_iff, OfNat.ofNat_ne_one, Nat.reduceEqDiff, false_and, false_or, true_and, or_false] at hq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
    exact h

omit hc in
theorem tru_tcn_five (hβ : β ∈ succ (rkU T κ)) (ht : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) :
    Tru (tcS T κ) c (tcn T κ β (num 5) t w) ↔ Tru (tcS T κ) c (tcn T κ β (num 2) t ∅) ∧ ¬ Tru (tcS T κ) c (tcn T κ β (num 2) w oneS) := by
  have h1 := oneS_mem (hω _ empty_mem_omega)
  rw [tru_tcn hκ hT (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, hw⟩)]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨not_not.1 fun h2 => ?_, ?_⟩
    · exact h β (num 4) t ∅ (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, empty_mem_FinSeq κ⟩) (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩)))))
        ((tru_tcn_four hκ hT hβ ht (empty_mem_FinSeq κ)).2 h2)
    · exact h β (num 2) w oneS (mem_tcN.2 ⟨hβ, num_mem_num (by decide), hw, h1⟩) (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr ⟨rfl, rfl, rfl, rfl⟩⟩)))))
  · rintro ⟨h2, h3⟩
    refine ⟨fun j _ hj => by simp [TcK, num_eq_iff] at hj, fun β' j' t' w' _ hq => ?_⟩
    simp only [TcC, num_eq_iff, OfNat.ofNat_ne_one, Nat.reduceEqDiff, false_and, false_or, true_and, or_false] at hq
    rcases hq with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact fun h => (tru_tcn_four hκ hT hβ ht (empty_mem_FinSeq κ)).1 h h2
    · exact h3

omit hκ hT hω in
/-- The atoms among the successors say that the numbers of the code `c` are `i`, `dom t` and `dom w`. -/
theorem forall_tcK_iff {i : ℕ} (hi : i < 3) :
    (∀ k, k ∈ (omega : V) → TcK (num (6 + i)) t w k → ¬ Atm c k) ↔ tg c = num i ∧ cnL c = dom t ∧ cnR c = dom w := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have h1 : ∀ m : V, ((num (6 + i) : V) = num 6 ∧ m = num 0 ∨ (num (6 + i) : V) = num 7 ∧ m = num 1 ∨ (num (6 + i) : V) = num 8 ∧ m = num 2) ↔ m = num i := fun m => by
    rcases hi' with rfl | rfl | rfl <;> simp [num_eq_iff]
  have h2 : (num (6 + i) : V) = num 6 ∨ (num (6 + i) : V) = num 7 ∨ (num (6 + i) : V) = num 8 := by rcases hi' with rfl | rfl | rfl <;> simp
  have h3 : (num (6 + i) : V) ≠ num 0 := fun h => by have := num_inj h; omega
  have hd : ∀ m, m ∈ (omega : V) → app c m ∈ (omega : V) := fun m hm => (mem_Rl.1 hc).app_mem hm
  simp only [TcK, h1, h2, h3, false_and, false_or, true_and]
  rw [cnL_eq, cnR_eq, show tg c = app c (num 0) from rfl]
  constructor
  · intro h
    refine ⟨by_contra fun h4 => ?_, by_contra fun h4 => ?_, by_contra fun h4 => ?_⟩
    · exact h _ (pr_mem (num_mem_omega 0) (hd _ (num_mem_omega 0))) (.inl ⟨_, hd _ (num_mem_omega 0), h4, rfl⟩) ⟨_, num_mem_omega 0, rfl⟩
    · exact h _ (pr_mem (num_mem_omega 1) (hd _ (num_mem_omega 1))) (.inr (.inl ⟨_, hd _ (num_mem_omega 1), h4, rfl⟩)) ⟨_, num_mem_omega 1, rfl⟩
    · exact h _ (pr_mem (num_mem_omega 3) (hd _ (num_mem_omega 3))) (.inr (.inr ⟨_, hd _ (num_mem_omega 3), h4, rfl⟩)) ⟨_, num_mem_omega 3, rfl⟩
  · rintro ⟨h4, h5, h6⟩ k - (⟨m, hm, h7, rfl⟩ | ⟨m, hm, h7, rfl⟩ | ⟨m, hm, h7, rfl⟩) h8 <;> rw [atm_pr hc (num_mem_omega _) hm] at h8
    · exact h7 (h8.symm.trans h4)
    · exact h7 (h8.symm.trans h5)
    · exact h7 (h8.symm.trans h6)

omit hω in
theorem tru_tcn_six (hβ : β ∈ succ (rkU T κ)) (ht : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) :
    Tru (tcS T κ) c (tcn T κ β (num 6) t w) ↔ tg c = num 0 ∧ cnL c = dom t ∧ cnR c = dom w := by
  rw [tru_tcn hκ hT (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, hw⟩), forall_tcK_iff (i := 0) hc (by decide)]
  exact and_iff_left fun β' j' t' w' _ hq => by simp [TcC, num_eq_iff] at hq

theorem tru_tcn_seven (hβ : β ∈ succ (rkU T κ)) (ht : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) :
    Tru (tcS T κ) c (tcn T κ β (num 7) t w) ↔ (tg c = num 1 ∧ cnL c = dom t ∧ cnR c = dom w) ∧ opair (rst (crL c) (dom t)) t ∈ T := by
  have h0 := empty_mem_succ_rkU hκ hT
  have he := empty_mem_FinSeq κ
  rw [tru_tcn hκ hT (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, hw⟩), forall_tcK_iff (i := 1) hc (by decide)]
  refine and_congr_right fun _ => ?_
  have h1 := tru_tcn_one hκ hT hω hc h0 ht he
  rw [crS_empty] at h1
  constructor
  · intro h
    exact not_not.1 fun h2 => h ∅ (num 1) t ∅ (mem_tcN.2 ⟨h0, num_mem_num (by decide), ht, he⟩) (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))))) (h1.2 h2)
  · intro h2 β' j' t' w' _ hq
    simp only [TcC, num_eq_iff, OfNat.ofNat_ne_one, Nat.reduceEqDiff, false_and, false_or, true_and, or_false] at hq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
    exact fun h => h1.1 h h2

theorem tru_tcn_eight (hβ : β ∈ succ (rkU T κ)) (ht : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) :
    Tru (tcS T κ) c (tcn T κ β (num 8) t w) ↔ (tg c = num 2 ∧ cnL c = dom t ∧ cnR c = dom w) ∧
      (¬ Tru (tcS T κ) c (tcn T κ β (num 2) ∅ ∅) ∧ ¬ Tru (tcS T κ) c (tcn T κ β (num 2) ∅ oneS)) ∧ ∀ γ, γ ∈ β → γ ≠ ∅ → ¬ Tru (tcS T κ) c (tcn T κ γ (num 5) t w) := by
  have he := empty_mem_FinSeq κ
  have h1 := oneS_mem (hω _ empty_mem_omega)
  have hγ : ∀ γ, γ ∈ β → γ ∈ succ (rkU T κ) := fun γ h => (isOrd_rkU hκ hT).succ.trans h hβ
  rw [tru_tcn hκ hT (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, hw⟩), forall_tcK_iff (i := 2) hc (by decide)]
  refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · have h2 : ∀ w', (w' = ∅ ∨ w' = oneS) → w' ∈ FinSeq κ → ¬ Tru (tcS T κ) c (tcn T κ β (num 2) ∅ w') := fun w' h2 h3 =>
      h β (num 2) ∅ w' (mem_tcN.2 ⟨hβ, num_mem_num (by decide), he, h3⟩) (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl ⟨rfl, rfl, rfl, h2⟩⟩)))))))
    exact ⟨⟨h2 _ (.inl rfl) he, h2 _ (.inr rfl) h1⟩, fun γ h3 h4 =>
      h γ (num 5) t w (mem_tcN.2 ⟨hγ γ h3, num_mem_num (by decide), ht, hw⟩) (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inr ⟨rfl, h3, h4, rfl, rfl⟩⟩)))))))⟩
  · rintro ⟨⟨h2, h3⟩, h4⟩ β' j' t' w' _ hq
    simp only [TcC, num_eq_iff, OfNat.ofNat_ne_one, Nat.reduceEqDiff, false_and, false_or, true_and, or_false] at hq
    rcases hq with ⟨rfl, rfl, rfl, rfl | rfl⟩ | ⟨rfl, h5, h6, rfl, rfl⟩
    · exact h2
    · exact h3
    · exact h4 _ h5 h6

omit hω hc in
theorem tru_tcn_nine (hβ : β ∈ succ (rkU T κ)) (ht : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) :
    Tru (tcS T κ) c (tcn T κ β (num 9) t w) ↔ ∀ k k', k ∈ succ (dom t) → k' ∈ succ (dom t) → ¬ Tru (tcS T κ) c (tcn T κ β (num 6) (rst t k) (rst t k')) ∧
      ¬ Tru (tcS T κ) c (tcn T κ β (num 7) (rst t k) (rst t k')) ∧ ¬ Tru (tcS T κ) c (tcn T κ β (num 8) (rst t k) (rst t k')) := by
  have hr : ∀ k, k ∈ succ (dom t) → rst t k ∈ FinSeq κ := fun k hk => rst_mem_FinSeq_num ht (mem_omega_subset (succ_mem_omega (mem_FinSeq_dom ht).1) _ hk)
  rw [tru_tcn hκ hT (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, hw⟩)]
  constructor
  · rintro ⟨-, h⟩ k k' hk hk'
    have h1 : ∀ j : ℕ, j < 11 → ((num j : V) = num 6 ∨ (num j : V) = num 7 ∨ (num j : V) = num 8) → ¬ Tru (tcS T κ) c (tcn T κ β (num j) (rst t k) (rst t k')) := fun j hj hj' =>
      h β (num j) _ _ (mem_tcN.2 ⟨hβ, num_mem_num hj, hr k hk, hr k' hk'⟩) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hj', rfl, k, k', hk, hk', rfl, rfl⟩))))))))
    exact ⟨h1 6 (by decide) (.inl rfl), h1 7 (by decide) (.inr (.inl rfl)), h1 8 (by decide) (.inr (.inr rfl))⟩
  · intro h
    refine ⟨fun j _ hj => by simp [TcK, num_eq_iff] at hj, fun β' j' t' w' _ hq => ?_⟩
    simp only [TcC, num_eq_iff, OfNat.ofNat_ne_one, Nat.reduceEqDiff, false_and, false_or, true_and, or_false] at hq
    obtain ⟨hj, rfl, k, k', hk, hk', rfl, rfl⟩ := hq
    obtain ⟨h1, h2, h3⟩ := h k k' hk hk'
    rcases hj with rfl | rfl | rfl <;> assumption

omit hω hc in
theorem tru_tcn_ten (hβ : β ∈ succ (rkU T κ)) (ht : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) :
    Tru (tcS T κ) c (tcn T κ β (num 10) t w) ↔ ¬ Tru (tcS T κ) c (tcn T κ β (num 9) t ∅) := by
  rw [tru_tcn hκ hT (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, hw⟩)]
  constructor
  · rintro ⟨-, h⟩
    exact h β (num 9) t ∅ (mem_tcN.2 ⟨hβ, num_mem_num (by decide), ht, empty_mem_FinSeq κ⟩) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))))))))
  · intro h
    refine ⟨fun j _ hj => by simp [TcK, num_eq_iff] at hj, fun β' j' t' w' _ hq => ?_⟩
    simp only [TcC, num_eq_iff, OfNat.ofNat_ne_one, Nat.reduceEqDiff, false_and, false_or, true_and] at hq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hq
    exact h

/-! ### The types -/

/-- The node `⟨β, 2, t, w⟩` says that `t` is in the tree over the real, and that `β` is at most the rank of `t`. -/
theorem tru_tcn_two_iff (hx : crS w c ∉ proj T κ) (hβ : β ∈ succ (rkU T κ)) (ht : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) :
    Tru (tcS T κ) c (tcn T κ β (num 2) t w) ↔ opair (rst (crS w c) (dom t)) t ∈ T ∧ β ⊆ app (trk T κ (crS w c)) t := by
  have hO := (isOrd_rkU hκ hT).succ
  refine mem_induction (P := fun β => β ∈ succ (rkU T κ) → ∀ t, t ∈ FinSeq κ → (Tru (tcS T κ) c (tcn T κ β (num 2) t w) ↔ opair (rst (crS w c) (dom t)) t ∈ T ∧ β ⊆ app (trk T κ (crS w c)) t))
    (by prove_def) (fun β ih hβ t ht => ?_) β hβ t ht
  rw [tru_tcn_two hκ hT hω hc hβ ht hw]
  refine and_congr_right fun _ => forall_congr' fun γ => imp_congr_right fun hγ => ?_
  have hγ' := hO.trans hγ hβ
  rw [tru_tcn_three hκ hT hγ' ht hw, mem_trk_snoc hκ hT (crS_mem w hc) hx ht (hO.mem hγ')]
  push Not
  refine exists_congr fun ξ => and_congr_right fun hξ => ?_
  rw [ih γ hγ hγ' _ (snoc_mem_FinSeq ht hξ), dom_snoc ht hξ]

/-- The node `⟨μ, 2, ∅, w⟩`, for the last ordinal `μ`, says that the real is in the projection of the tree. -/
theorem tru_tcn_proj (hw : w ∈ FinSeq κ) : Tru (tcS T κ) c (tcn T κ (rkU T κ) (num 2) ∅ w) ↔ crS w c ∈ proj T κ := by
  have hO := (isOrd_rkU hκ hT).succ
  have hμ : rkU T κ ∈ succ (rkU T κ) := mem_succ.2 (.inr rfl)
  have he := empty_mem_FinSeq κ
  constructor
  · intro h
    by_contra hx
    have h1 := ((tru_tcn_two_iff hκ hT hω hc hx hμ he hw).1 h).2
    exact mem_irrefl _ (h1 _ (mem_rkU.2 ⟨_, _, crS_mem w hc, hx, he, rfl⟩))
  · intro hx
    obtain ⟨-, y, hy, hb⟩ := mem_proj.1 hx
    have h1 : ∀ β, β ∈ succ (rkU T κ) → ∀ n, n ∈ (omega : V) → Tru (tcS T κ) c (tcn T κ β (num 2) (rst y n) w) := fun β => by
      refine mem_induction (P := fun β => β ∈ succ (rkU T κ) → ∀ n, n ∈ (omega : V) → Tru (tcS T κ) c (tcn T κ β (num 2) (rst y n) w)) (by prove_def) (fun β ih hβ n hn => ?_) β
      have hyn := hy.rst_mem_FinSeq hn
      refine (tru_tcn_two hκ hT hω hc hβ hyn hw).2 ⟨by rw [(hy.rst (mem_omega_subset hn)).dom_eq]; exact hb n hn, fun γ hγ h => ?_⟩
      have hγ' := hO.trans hγ hβ
      refine (tru_tcn_three hκ hT hγ' hyn hw).1 h (app y n) (hy.app_mem hn) ?_
      rw [hy.snoc_rst hn]
      exact ih γ hγ hγ' _ (succ_mem_omega hn)
    rw [← rst_empty y]; exact h1 _ hμ ∅ empty_mem_omega

omit hω hc in
/-- A sequence with rank not `0` is in the tree. -/
theorem mem_of_trk_ne (hx : x ∈ Rl V) (h : x ∉ proj T κ) (ht : t ∈ FinSeq κ) {γ : V} (hγ : γ ∈ app (trk T κ x) t) : opair (rst x (dom t)) t ∈ T := by
  obtain ⟨r, hr, h1, -⟩ := (mem_trk hκ hT hx h ht).1 hγ
  obtain ⟨-, h2, h3, h4⟩ := opair_mem_trR.1 h1
  have h5 := hT.2 _ _ (dom t) h4 (mem_FinSeq_dom ht).1
  rwa [rst_rst ((isOrd_of_mem_omega (mem_FinSeq_dom hr).1).1 _ h2), ← h3] at h5

/-- The node `⟨μ, 8, t, w⟩` compares the ranks of `t` and `w` over the two reals of `c`. -/
theorem tru_tcn_eight_iff (ht : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) : Tru (tcS T κ) c (tcn T κ (rkU T κ) (num 8) t w) ↔ (tg c = num 2 ∧ cnL c = dom t ∧ cnR c = dom w) ∧
    (crL c ∉ proj T κ ∧ crR c ∉ proj T κ) ∧ app (trk T κ (crL c)) t ⊆ app (trk T κ (crR c)) w := by
  have hO := (isOrd_rkU hκ hT).succ
  have hμ : rkU T κ ∈ succ (rkU T κ) := mem_succ.2 (.inr rfl)
  have he := empty_mem_FinSeq κ
  have h1 := oneS_mem (hω _ empty_mem_omega)
  rw [tru_tcn_eight hκ hT hω hc hμ ht hw, tru_tcn_proj hκ hT hω hc he, tru_tcn_proj hκ hT hω hc h1, crS_empty, crS_oneS]
  refine and_congr_right fun _ => and_congr_right fun ⟨hL, hR⟩ => ?_
  have hLo := isOrd_trk hκ hT (crL_mem hc) hL ht
  have hRo := isOrd_trk hκ hT (crR_mem hc) hR hw
  have key : ∀ γ, γ ∈ rkU T κ → (Tru (tcS T κ) c (tcn T κ γ (num 5) t w) ↔ (opair (rst (crL c) (dom t)) t ∈ T ∧ γ ⊆ app (trk T κ (crL c)) t) ∧
      ¬ (opair (rst (crR c) (dom w)) w ∈ T ∧ γ ⊆ app (trk T κ (crR c)) w)) := fun γ hγ => by
    have hγ' := hO.trans hγ hμ
    have h2 := tru_tcn_two_iff hκ hT hω hc (by rwa [crS_empty]) hγ' ht he
    have h3 := tru_tcn_two_iff hκ hT hω hc (by rwa [crS_oneS]) hγ' hw h1
    rw [crS_empty] at h2; rw [crS_oneS] at h3
    rw [tru_tcn_five hκ hT hω hγ' ht hw, h2, h3]
  constructor
  · intro h
    refine (hRo.mem_or_subset hLo).resolve_left fun h2 => ?_
    have h3 : app (trk T κ (crL c)) t ∈ rkU T κ := mem_rkU.2 ⟨_, _, crL_mem hc, hL, ht, rfl⟩
    exact h _ h3 (nonempty_iff.2 ⟨_, h2⟩) ((key _ h3).2 ⟨⟨mem_of_trk_ne hκ hT (crL_mem hc) hL ht h2, Subset.refl _⟩, fun h4 => mem_irrefl _ (h4.2 _ h2)⟩)
  · intro h γ hγ h0 h2
    obtain ⟨⟨-, h3⟩, h4⟩ := (key γ hγ).1 h2
    have h5 := Subset.trans h3 h
    obtain ⟨z, hz⟩ := nonempty_iff.1 h0
    exact h4 ⟨mem_of_trk_ne hκ hT (crR_mem hc) hR hw (h5 z hz), h5⟩

/-- **The node `⟨μ, 9, s, w⟩` codes the complement of the type of `s`.** -/
theorem tru_tcn_nine_iff (hs : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) : Tru (tcS T κ) c (tcn T κ (rkU T κ) (num 9) t w) ↔ c ∉ typ T κ t := by
  have hμ : rkU T κ ∈ succ (rkU T κ) := mem_succ.2 (.inr rfl)
  obtain ⟨hd, htf⟩ := mem_FinSeq_dom hs
  have hdo := isOrd_of_mem_omega hd
  have hL := cnL_mem hc
  have hR := cnR_mem hc
  have hr : ∀ k, k ∈ succ (dom t) → rst t k ∈ FinSeq κ ∧ dom (rst t k) = k := fun k hk => by
    have hk' := mem_omega_subset (succ_mem_omega hd) _ hk
    exact ⟨rst_mem_FinSeq_num hs hk', (htf.rst (((isOrd_of_mem_omega hk').mem_succ_iff hdo).1 hk)).dom_eq⟩
  rw [tru_tcn_nine hκ hT hμ hs hw, mem_typ, and_iff_right hc, TyC, ← (isOrd_of_mem_omega hL).mem_succ_iff hdo, ← (isOrd_of_mem_omega hR).mem_succ_iff hdo]
  constructor
  · rintro h ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨h4, h5, h6⟩ := h _ _ h1 h2
    obtain ⟨h7, h8⟩ := hr _ h1
    obtain ⟨h9, h10⟩ := hr _ h2
    rw [tru_tcn_six hκ hT hc hμ h7 h9, h8, h10] at h4
    rw [tru_tcn_seven hκ hT hω hc hμ h7 h9, h8, h10] at h5
    rw [tru_tcn_eight_iff hκ hT hω hc h7 h9, h8, h10] at h6
    rcases h3 with h3 | ⟨h3, h11⟩ | ⟨h3, h11, h12⟩
    · exact h4 ⟨h3, rfl, rfl⟩
    · exact h5 ⟨⟨h3, rfl, rfl⟩, h11⟩
    · exact h6 ⟨⟨h3, rfl, rfl⟩, h11, h12⟩
  · intro h k k' hk hk'
    obtain ⟨h7, h8⟩ := hr _ hk
    obtain ⟨h9, h10⟩ := hr _ hk'
    rw [tru_tcn_six hκ hT hc hμ h7 h9, tru_tcn_seven hκ hT hω hc hμ h7 h9, tru_tcn_eight_iff hκ hT hω hc h7 h9, h8, h10]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨h1, rfl, rfl⟩; exact h ⟨⟨hk, hk'⟩, .inl h1⟩
    · rintro ⟨⟨h1, rfl, rfl⟩, h2⟩; exact h ⟨⟨hk, hk'⟩, .inr (.inl ⟨h1, h2⟩)⟩
    · rintro ⟨⟨h1, rfl, rfl⟩, h2, h3⟩; exact h ⟨⟨hk, hk'⟩, .inr (.inr ⟨h1, h2, h3⟩)⟩

/-- **The node `⟨μ, 10, s, w⟩` codes the type of `s`.** -/
theorem tru_tcn_ten_iff (hs : t ∈ FinSeq κ) (hw : w ∈ FinSeq κ) : Tru (tcS T κ) c (tcn T κ (rkU T κ) (num 10) t w) ↔ c ∈ typ T κ t := by
  rw [tru_tcn_ten hκ hT (mem_succ.2 (.inr rfl)) hs hw, tru_tcn_nine_iff hκ hT hω hc hs (empty_mem_FinSeq κ), not_not]

end Truth

end Circuit

/-! ### The ultrapower of a code -/

section Ultrapower

variable {S l l' c f g x y z i j κ I : V}

/-- A definable relation between degrees and elements of an ordinal `l`, which is not empty on a cone, contains a function in `Fnd l` on a cone. -/
theorem exists_Fnd (hl : IsOrd l) (h0 : ∅ ∈ l) {P : V → V → Prop} (hinv : ∀ x y, x ∈ Rl V → y ∈ Rl V → Dg x y → Dg y x → ∀ b, P x b → P y b)
    (h : Cn Dg fun z => ∃ b, b ∈ l ∧ P z b) (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) : ∃ g, g ∈ Fnd l ∧ Cn Dg fun z => P z (app g z) := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hP hf hg
  have h1 : ∀ z, z ∈ Rl V → app (lam (Rl V) fun z => lst fun b => b ∈ l ∧ P z b) z = lst fun b => b ∈ l ∧ P z b := fun z hz => app_lam hz
  refine ⟨lam (Rl V) fun z => lst fun b => b ∈ l ∧ P z b, mem_Fnd.2 ⟨(isFn_lam _).isFunc fun z hz => ?_, fun x hx y hy hxy hyx => ?_⟩, h.mono fun z hz h2 => ?_⟩
  · rw [h1 z hz]
    rcases lst_eq_iff.1 (rfl : lst (fun b => b ∈ l ∧ P z b) = _) with h2 | ⟨-, h2⟩
    · exact h2.2.1.1
    · rwa [h2]
  · rw [h1 x hx, h1 y hy]
    congr 1
    exact funext fun b => propext (and_congr_right fun _ => ⟨hinv x y hx hy hxy hyx b, hinv y x hy hx hyx hxy b⟩)
  · obtain ⟨b, hb, h2⟩ := h2
    rw [h1 z hz]
    exact (lst_spec (P := fun b => b ∈ l ∧ P z b) (hl.mem hb) ⟨hb, h2⟩).2.1.2

/-- The set of the ranks of the functions in `Fnd l`. -/
noncomputable def ulL (l c : V) : V := repl (Fnd l) (app c)

/-- The ultrapower of the code `S` on `l` by the cone filter, for the rank function `c` of `Fnd l`. The rank of `g` is a successor of the rank of `f` if `g(z)` is a successor of `f(z)` in `S`
for all `z` in a cone. -/
noncomputable def ulS (S l c : V) : V := lam (ulL l c) fun a => sep a fun b => ∃ f g, f ∈ Fnd l ∧ g ∈ Fnd l ∧ app c f = a ∧ app c g = b ∧ Cn Dg fun z => app g z ∈ app S (app f z)

@[defn] protected theorem DT.ulL {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => ulL (f c) (g c) := by unfold SetModel.ulL; prove_def

@[defn] protected theorem DT.ulS {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => ulS (f c) (g c) (h c) := by unfold SetModel.ulS; prove_def

theorem mem_ulL {a : V} : a ∈ ulL l c ↔ ∃ f, f ∈ Fnd l ∧ a = app c f := mem_repl

theorem Fnd_app (hf : f ∈ Fnd l) (hz : z ∈ Rl V) : app f z ∈ l := (mem_Fnd.1 hf).1.app_mem hz

/-- An invariant property of the values of a function in `Fnd l` holds on a cone, or its negation does. -/
theorem Fnd_dich (h : AD V) (hf : f ∈ Fnd l) {P : V → Prop} (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : (Cn Dg fun z => P (app f z)) ∨ Cn Dg fun z => ¬ P (app f z) := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => hP.comp₁ hf
  exact Cn.dich h isDegree_Dg (P := fun z => P (app f z)) fun x y hx hy hxy hyx h1 => by rwa [← (mem_Fnd.1 hf).2 x hx y hy hxy hyx]

/-- The constant function on the reals. -/
theorem const_mem_Fnd (hi : i ∈ l) : lam (Rl V) (fun _ => i) ∈ Fnd l :=
  mem_Fnd.2 ⟨(isFn_lam _).isFunc fun x hx => by rwa [app_lam (F := fun _ => i) hx], fun x hx y hy _ _ => by rw [app_lam (F := fun _ => i) hx, app_lam (F := fun _ => i) hy]⟩

variable (h : AD V) (hS : IsCode S l) (hc : IsUltRk l c)

include hS hc

theorem isOrd_ulL : IsOrd (ulL l c) := by
  refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩ <;> obtain ⟨f, hf, rfl⟩ := mem_ulL.1 hy
  · obtain ⟨g, hg, -, rfl⟩ := (hc.mem_iff hf).1 hz
    exact mem_ulL.2 ⟨g, hg, rfl⟩
  · exact (hc.isOrd_app hS.isOrd hf).1

include h

/-- The ranks of the constant functions with values in `ω` are their values. -/
theorem app_const_omega (hk : i ∈ (omega : V)) : app c (lam (Rl V) fun _ => i) = i := by
  have hl := hS.isOrd
  refine mem_induction (P := fun i => i ∈ (omega : V) → app c (lam (Rl V) fun _ => i) = i) (by prove_def) (fun i ih hi => SetModel.ext fun a => ?_) i hk
  have hi' : ∀ {j}, j ∈ i → j ∈ (omega : V) := fun hj => mem_omega_subset hi _ hj
  rw [hc.mem_iff (const_mem_Fnd (hS.omega_subset i hi))]
  constructor
  · rintro ⟨f, hf, h1, rfl⟩
    have h2 : Cn Dg fun z => app f z ∈ i := h1.mono fun z hz h2 => by rwa [app_lam (F := fun _ => i) hz] at h2
    obtain ⟨m, hm, h3⟩ := h.cn_const_omega isDegree_Dg (F := app f) (h2.mono fun z _ => hi') fun x y hx hy hxy hyx => (mem_Fnd.1 hf).2 x hx y hy hxy hyx
    obtain ⟨z, -, h4, h5⟩ := Cn.exists isDegree_Dg (h2.and isDegree_Dg h3)
    have hmi : m ∈ i := h5 ▸ h4
    rw [(hc.app_eq_iff h hl hf (const_mem_Fnd (hS.omega_subset m hm))).2 (h3.mono fun z hz h6 => by rw [h6, app_lam (F := fun _ => m) hz]), ih m hmi hm]
    exact hmi
  · intro ha
    exact ⟨_, const_mem_Fnd (hS.omega_subset a (hi' ha)), Cn.of_forall fun z hz => by rwa [app_lam (F := fun _ => a) hz, app_lam (F := fun _ => i) hz], (ih a ha (hi' ha)).symm⟩

theorem omega_subset_ulL : (omega : V) ⊆ ulL l c := fun k hk => mem_ulL.2 ⟨_, const_mem_Fnd (hS.omega_subset k hk), (app_const_omega h hS hc hk).symm⟩

/-- The rank of a function is a natural number if and only if the function is constant with this value on a cone. -/
theorem app_eq_omega_iff (hf : f ∈ Fnd l) (hk : i ∈ (omega : V)) : app c f = i ↔ Cn Dg fun z => app f z = i := by
  conv_lhs => rw [← app_const_omega h hS hc hk]
  rw [hc.app_eq_iff h hS.isOrd hf (const_mem_Fnd (hS.omega_subset i hk))]
  exact ⟨fun h1 => h1.mono fun z hz h2 => by rwa [app_lam (F := fun _ => i) hz] at h2, fun h1 => h1.mono fun z hz h2 => by rwa [app_lam (F := fun _ => i) hz]⟩

theorem app_mem_omega_iff (hf : f ∈ Fnd l) : app c f ∈ (omega : V) ↔ Cn Dg fun z => app f z ∈ (omega : V) := by
  constructor
  · intro h1
    exact ((app_eq_omega_iff h hS hc hf h1).1 rfl).mono fun z _ h2 => by rwa [h2]
  · intro h1
    obtain ⟨m, hm, h2⟩ := h.cn_const_omega isDegree_Dg (F := app f) h1 fun x y hx hy hxy hyx => (mem_Fnd.1 hf).2 x hx y hy hxy hyx
    rwa [(app_eq_omega_iff h hS hc hf hm).2 h2]

theorem app_notMem_omega_iff (hf : f ∈ Fnd l) : app c f ∉ (omega : V) ↔ Cn Dg fun z => app f z ∉ (omega : V) := by
  rw [app_mem_omega_iff h hS hc hf]
  exact ⟨fun h1 => (Fnd_dich h hf (P := fun a => a ∈ (omega : V))).resolve_left h1, fun h1 h2 => h2.not isDegree_Dg h1⟩

/-- The successors of the rank of `f` are the ranks of the functions whose values are successors of the values of `f`. -/
theorem mem_app_ulS (hf : f ∈ Fnd l) {b : V} : b ∈ app (ulS S l c) (app c f) ↔ ∃ g, g ∈ Fnd l ∧ b = app c g ∧ Cn Dg fun z => app g z ∈ app S (app f z) := by
  have hl := hS.isOrd
  rw [ulS, app_lam (mem_ulL.2 ⟨f, hf, rfl⟩), mem_sep]
  constructor
  · rintro ⟨-, f', g, hf', hg, h1, rfl, h2⟩
    exact ⟨g, hg, rfl, (h2.and isDegree_Dg ((hc.app_eq_iff h hl hf' hf).1 h1)).mono fun z _ h3 => h3.2 ▸ h3.1⟩
  · rintro ⟨g, hg, rfl, h1⟩
    exact ⟨(hc.mem_iff hf).2 ⟨g, hg, h1.mono fun z hz h2 => hS.sub _ (Fnd_app hf hz) _ h2, rfl⟩, f, g, hf, hg, rfl, rfl, h1⟩

/-- **The ultrapower of a code is a code.** -/
theorem isCode_ulS : IsCode (ulS S l c) (ulL l c) :=
  ⟨isOrd_ulL hS hc, omega_subset_ulL h hS hc, isFn_lam _, fun i hi z hz => by rw [ulS, app_lam hi] at hz; exact ((mem_sep).1 hz).1⟩

/-- **The truth values in the ultrapower**: the rank of `f` is true at `y` if and only if `f(z)` is true at `y` for all `z` in a cone. -/
theorem tru_ulS (hf : f ∈ Fnd l) : Tru (ulS S l c) y (app c f) ↔ Cn Dg fun z => Tru S y (app f z) := by
  have hl := hS.isOrd
  have h0 : ∅ ∈ l := hS.omega_subset _ empty_mem_omega
  refine mem_induction (P := fun a => ∀ f, f ∈ Fnd l → app c f = a → (Tru (ulS S l c) y (app c f) ↔ Cn Dg fun z => Tru S y (app f z))) (by prove_def) (fun a ih f hf hfa => ?_) (app c f) f hf rfl
  by_cases hω : app c f ∈ (omega : V)
  · have h1 := (app_eq_omega_iff h hS hc hf hω).1 rfl
    constructor
    · exact fun h2 => h1.mono fun z _ h3 => by rw [h3, tru_omega hω]; rwa [tru_omega hω] at h2
    · intro h2
      obtain ⟨z, -, h3, h4⟩ := Cn.exists isDegree_Dg (h1.and isDegree_Dg h2)
      rw [h3, tru_omega hω] at h4; rwa [tru_omega hω]
  · have h1 := (app_notMem_omega_iff h hS hc hf).1 hω
    rw [(isCode_ulS h hS hc).tru_iff (mem_ulL.2 ⟨f, hf, rfl⟩) hω]
    constructor
    · intro h2
      refine (Fnd_dich h hf (P := fun a => Tru S y a)).resolve_right fun h3 => ?_
      obtain ⟨g, hg, h4⟩ := exists_Fnd hl h0 (P := fun z b => b ∈ app S (app f z) ∧ Tru S y b) (fun x z hx hz hxz hzx b => by rw [(mem_Fnd.1 hf).2 x hx z hz hxz hzx]; exact id)
        ((h1.and isDegree_Dg h3).mono fun z hz ⟨h4, h5⟩ => by
          rw [hS.tru_iff (Fnd_app hf hz) h4] at h5
          push Not at h5
          obtain ⟨b, hb, h6⟩ := h5
          exact ⟨b, hS.mem_of_mem (Fnd_app hf hz) hb, hb, h6⟩)
      have h5 : app c g ∈ app (ulS S l c) (app c f) := (mem_app_ulS h hS hc hf).2 ⟨g, hg, rfl, h4.mono fun _ _ h => h.1⟩
      exact h2 _ h5 ((ih _ (hfa ▸ (isCode_ulS h hS hc).sub _ (mem_ulL.2 ⟨f, hf, rfl⟩) _ h5) g hg rfl).2 (h4.mono fun _ _ h => h.2))
    · intro h2 b hb h3
      have h5 := hb
      obtain ⟨g, hg, rfl, h4⟩ := (mem_app_ulS h hS hc hf).1 hb
      have h6 := (ih _ (hfa ▸ (isCode_ulS h hS hc).sub _ (mem_ulL.2 ⟨f, hf, rfl⟩) _ h5) g hg rfl).1 h3
      obtain ⟨z, hz, ⟨h7, h8⟩, h9, h10⟩ := Cn.exists isDegree_Dg ((h4.and isDegree_Dg h6).and isDegree_Dg (h2.and isDegree_Dg h1))
      exact (hS.tru_iff (Fnd_app hf hz) h10).1 h9 _ h7 h8

/-- The trace of the rank of `f` at `x` is the trace of `f(z)` at `x`, for all `z` in a cone. -/
theorem trN_ulS (x : V) (hf : f ∈ Fnd l) : Cn Dg fun z => trN (ulS S l c) x (app c f) = trN S x (app f z) := by
  have h1 : Cn Dg fun z => ∀ t, t ∈ (omega : V) → (Tru (ulS S l c) (tvD x t) (app c f) ↔ Tru S (tvD x t) (app f z)) :=
    Cn.all h isDegree_Dg (P := fun t z => Tru (ulS S l c) (tvD x t) (app c f) ↔ Tru S (tvD x t) (app f z)) fun t _ => by
      rw [tru_ulS h hS hc hf]
      rcases Fnd_dich h hf (P := fun a => Tru S (tvD x t) a) with h2 | h2
      · exact h2.mono fun z _ h3 => iff_of_true h2 h3
      · exact h2.mono fun z _ h3 => iff_of_false (fun h4 => h4.not isDegree_Dg h2) h3
  refine h1.mono fun z _ h2 => SetModel.ext fun y => ?_
  rw [mem_trN, mem_trN]
  refine and_congr_right fun hy => ?_
  obtain ⟨t, ht, rfl⟩ := (mem_sgR.1 hy).2
  exact h2 t ht

/-- **The classes of the ultrapower.** The class of the rank of `f` at `x` is the class of `f(z)` at `x`, for all `z` in a cone. -/
theorem clN_ulS (x : V) (hf : f ∈ Fnd l) : Cn Dg fun z => clN (ulS S l c) x (app c f) = clN S x (app f z) := by
  have hl := hS.isOrd
  have h0 : ∅ ∈ l := hS.omega_subset _ empty_mem_omega
  -- the traces at `x` are countably many
  have h1 : repl l (trN S x) ≼ᶜ omega := (leC_of_subset fun t ht => by
    obtain ⟨i, hi, rfl⟩ := (mem_repl).1 ht
    exact (mem_repl).2 ⟨_, mem_repl_of_mem hi, by rw [clN, pfst_opair]⟩).trans (repl_leC_of_leC_ord isOrd_omega (h.clN_countable hS x) (F := pfst) |>.trans (h.clN_countable hS x))
  obtain ⟨E, hE, hE1, hE2⟩ := exists_enum_omega ∅ h1
  have key : ∀ a, a ∈ repl l (trN S x) → Cn Dg fun z => a ∈ faN (ulS S l c) x (app c f) ↔ a ∈ faN S x (app f z) := fun a ha => by
    have h2 : a ∈ faN (ulS S l c) x (app c f) ↔ Cn Dg fun z => a ∈ faN S x (app f z) := by
      rw [mem_faN, app_notMem_omega_iff h hS hc hf]
      simp only [mem_faN]
      constructor
      · rintro ⟨h2, b, hb, rfl⟩
        obtain ⟨g, hg, rfl, h3⟩ := (mem_app_ulS h hS hc hf).1 hb
        exact ((h2.and isDegree_Dg h3).and isDegree_Dg (trN_ulS h hS hc x hg)).mono fun z _ ⟨⟨h4, h5⟩, h6⟩ => ⟨h4, _, h5, h6⟩
      · intro h2
        refine ⟨h2.mono fun _ _ h => h.1, ?_⟩
        obtain ⟨g, hg, h4⟩ := exists_Fnd hl h0 (P := fun z b => b ∈ app S (app f z) ∧ a = trN S x b) (fun x z hx hz hxz hzx b => by rw [(mem_Fnd.1 hf).2 x hx z hz hxz hzx]; exact id)
          (h2.mono fun z hz ⟨_, b, hb, h5⟩ => ⟨b, hS.mem_of_mem (Fnd_app hf hz) hb, hb, h5⟩)
        refine ⟨app c g, (mem_app_ulS h hS hc hf).2 ⟨g, hg, rfl, h4.mono fun _ _ h => h.1⟩, ?_⟩
        obtain ⟨z, -, h5, h6⟩ := Cn.exists isDegree_Dg (h4.and isDegree_Dg (trN_ulS h hS hc x hg))
        rw [h5.2, h6]
    rw [h2]
    rcases Fnd_dich h hf (P := fun b => a ∈ faN S x b) with h3 | h3
    · exact h3.mono fun z _ h4 => iff_of_true h3 h4
    · exact h3.mono fun z _ h4 => iff_of_false (fun h5 => h5.not isDegree_Dg h3) h4
  have h2 : Cn Dg fun z => ∀ k, k ∈ (omega : V) → app E k ∈ repl l (trN S x) → (app E k ∈ faN (ulS S l c) x (app c f) ↔ app E k ∈ faN S x (app f z)) :=
    Cn.all h isDegree_Dg (P := fun k z => app E k ∈ repl l (trN S x) → (app E k ∈ faN (ulS S l c) x (app c f) ↔ app E k ∈ faN S x (app f z))) fun k _ => by
      by_cases h3 : app E k ∈ repl l (trN S x)
      · exact (key _ h3).mono fun _ _ h4 _ => h4
      · exact Cn.of_forall fun _ _ h4 => (h3 h4).elim
  refine (h2.and isDegree_Dg (trN_ulS h hS hc x hf)).mono fun z hz ⟨h3, h4⟩ => ?_
  rw [clN, clN, h4]
  congr 1
  have h5 : ∀ a, a ∈ repl l (trN S x) → (a ∈ faN (ulS S l c) x (app c f) ↔ a ∈ faN S x (app f z)) := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := hE2 a ha; exact h3 k hk ha
  refine SetModel.ext fun a => ⟨fun ha => (h5 a ?_).1 ha, fun ha => (h5 a ?_).2 ha⟩
  · obtain ⟨-, b, hb, rfl⟩ := mem_faN.1 ha
    obtain ⟨g, hg, rfl, -⟩ := (mem_app_ulS h hS hc hf).1 hb
    obtain ⟨z', hz', h6⟩ := Cn.exists isDegree_Dg (trN_ulS h hS hc x hg)
    rw [h6]; exact mem_repl_of_mem (Fnd_app hg hz')
  · obtain ⟨-, b, hb, rfl⟩ := mem_faN.1 ha
    exact mem_repl_of_mem (hS.mem_of_mem (Fnd_app hf hz) hb)

omit h hS hc in
/-- If every class of the code `S'` at a real is a class of the code `S` at this real, then `S'` has an indexing with the numbers of a given indexing of `S`. -/
theorem IsIndexing.transfer {S' : V} (hκ : IsOrd κ) (hI : IsIndexing κ S l g I) (hS' : ∀ x i, x ∈ Rl V → i ∈ l' → ∃ j, j ∈ l ∧ clN S x j = clN S' x i) : ∃ I', IsIndexing κ S' l' g I' := by
  let N : V → V → V := fun x i => lst fun β => ∃ j, j ∈ l ∧ clN S x j = clN S' x i ∧ app I (opair x j) = β
  have hNd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => N (f c) (g c) := fun hf hg => by prove_def
  have h1 : ∀ x i, x ∈ Rl V → i ∈ l' → ∃ j, j ∈ l ∧ clN S x j = clN S' x i ∧ app I (opair x j) = N x i := fun x i hx hi => by
    obtain ⟨j, hj, h2⟩ := hS' x i hx hi
    exact (lst_spec (P := fun β => ∃ j, j ∈ l ∧ clN S x j = clN S' x i ∧ app I (opair x j) = β)
      ((hκ.mem ((mem_Fnd.1 hI.bd).1.app_mem hx)).mem (hI.val x j hx hj)) ⟨j, hj, h2, rfl⟩).2.1
  have h2 : ∀ x i, x ∈ Rl V → i ∈ l' → app (lam (prod (Rl V) l') fun p => N (pfst p) (psnd p)) (opair x i) = N x i := fun x i hx hi => by
    rw [app_lam (opair_mem_prod.2 ⟨hx, hi⟩), pfst_opair, psnd_opair]
  refine ⟨lam (prod (Rl V) l') fun p => N (pfst p) (psnd p), hI.bd, fun x i hx hi => ?_, fun x y i hx hy hxy hyx hi => ?_, fun x i j hx hi hj h3 => ?_⟩
  · rw [h2 x i hx hi]
    obtain ⟨j, hj, -, h3⟩ := h1 x i hx hi
    rw [← h3]; exact hI.val x j hx hj
  · rw [h2 x i hx hi, h2 y i hy hi]
    change lst _ = lst _
    congr 1
    refine funext fun β => propext (exists_congr fun j => and_congr_right fun hj => ?_)
    rw [clN_congr hxy hyx, clN_congr hxy hyx, hI.inv x y j hx hy hxy hyx hj]
  · rw [h2 x i hx hi, h2 x j hx hj] at h3
    obtain ⟨a, ha, h4, h5⟩ := h1 x i hx hi
    obtain ⟨b, hb, h6, h7⟩ := h1 x j hx hj
    rw [← h4, ← h6]
    exact hI.cls x a b hx ha hb (by rw [h5, h7, h3])

/-- **An indexing of the ultrapower** with the numbers of a given indexing of the code. -/
theorem IsIndexing.exists_ulS (hκ : IsOrd κ) (hI : IsIndexing κ S l g I) : ∃ I', IsIndexing κ (ulS S l c) (ulL l c) g I' :=
  hI.transfer hκ fun x i hx hi => by
    obtain ⟨f, hf, rfl⟩ := mem_ulL.1 hi
    obtain ⟨z, hz, h1⟩ := Cn.exists isDegree_Dg (clN_ulS h hS hc x hf)
    exact ⟨_, Fnd_app hf hz, h1.symm⟩

end Ultrapower

/-! ### Codes for types -/

section TypeCodes

variable {T κ κ₁ c e : V}

/-- A type over `T` is the set coded by a node of the ultrapower of `tcS T κ`, and so is its complement. At a real `x` the node is the one of the first sequence whose type agrees with `e` on the
reals computed from `x`. -/
theorem AD.exists_cdA_type (h : AD V) (hκ : IsOrd κ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hc : IsUltRk (tcL T κ) c) (he : IsType T κ e) :
    (∃ i, i ∈ ulL (tcL T κ) c ∧ cdA (ulS (tcS T κ) (tcL T κ) c) i = e) ∧ ∃ i, i ∈ ulL (tcL T κ) c ∧ cdA (ulS (tcS T κ) (tcL T κ) c) i = Rl V \ e := by
  have hS := isCode_tcS hκ hT
  have hμ : rkU T κ ∈ succ (rkU T κ) := mem_succ.2 (.inr rfl)
  have h0 := empty_mem_FinSeq κ
  obtain ⟨m, -, he'⟩ := he
  -- the sequences whose type agrees with `e` on the reals computed from `x`
  let A : V → V := fun x => sep (FinSeq κ) fun s => ∀ y, y ∈ Rl V → Dg y x → (y ∈ e ↔ y ∈ typ T κ s)
  have hA : ∀ x s, s ∈ A x ↔ s ∈ FinSeq κ ∧ ∀ y, y ∈ Rl V → Dg y x → (y ∈ e ↔ y ∈ typ T κ s) := fun x s => mem_sep
  have hAd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => A (f c) := fun hf => by prove_def
  have h1 : ∀ x, leastSeq (A x) ∈ FinSeq κ ∧ ∀ y, y ∈ Rl V → Dg y x → (y ∈ e ↔ y ∈ typ T κ (leastSeq (A x))) := fun x => by
    obtain ⟨s, hs, -, h2⟩ := he'.exists_on (Dg.countable x) (F := fun a => a) fun a ha => ((mem_sep).1 ha).1
    exact (hA x _).1 (leastSeq_mem hκ (fun s hs => ((hA x s).1 hs).1) (nonempty_iff.2 ⟨s, (hA x s).2 ⟨hs, fun y hy hyx => h2 y ((mem_sep).2 ⟨hy, hyx⟩)⟩⟩))
  have h2 : ∀ x y, Dg x y → Dg y x → A x = A y := fun x y hxy hyx => SetModel.ext fun s => by
    rw [hA, hA]
    exact and_congr_right fun _ => forall_congr' fun z => imp_congr_right fun _ => imp_congr_left ⟨fun h => h.trans hxy, fun h => h.trans hyx⟩
  have key : ∀ (j : ℕ) (B : V), j < 11 → B ⊆ Rl V → (∀ y s, y ∈ Rl V → s ∈ FinSeq κ → (Tru (tcS T κ) y (tcn T κ (rkU T κ) (num j) s ∅) ↔ (y ∈ typ T κ s ↔ (y ∈ e ↔ y ∈ B)))) →
      ∃ i, i ∈ ulL (tcL T κ) c ∧ cdA (ulS (tcS T κ) (tcL T κ) c) i = B := fun j B hj hB h3 => by
    have h4 : ∀ x, x ∈ Rl V → app (lam (Rl V) fun x => tcn T κ (rkU T κ) (num j) (leastSeq (A x)) ∅) x = tcn T κ (rkU T κ) (num j) (leastSeq (A x)) ∅ := fun x hx => app_lam hx
    have hf : lam (Rl V) (fun x => tcn T κ (rkU T κ) (num j) (leastSeq (A x)) ∅) ∈ Fnd (tcL T κ) := by
      refine mem_Fnd.2 ⟨(isFn_lam _).isFunc fun x hx => ?_, fun x hx y hy hxy hyx => by rw [h4 x hx, h4 y hy, h2 x y hxy hyx]⟩
      rw [h4 x hx]
      exact tcn_mem hκ hT (mem_tcN.2 ⟨hμ, num_mem_num hj, (h1 x).1, h0⟩)
    refine ⟨_, mem_ulL.2 ⟨_, hf, rfl⟩, SetModel.ext fun y => ?_⟩
    rw [mem_cdA, tru_ulS h hS hc hf]
    have h5 : ∀ x, x ∈ Rl V → y ∈ Rl V → Dg y x → (Tru (tcS T κ) y (app (lam (Rl V) fun x => tcn T κ (rkU T κ) (num j) (leastSeq (A x)) ∅) x) ↔ y ∈ B) := fun x hx hy hyx => by
      rw [h4 x hx, h3 y _ hy (h1 x).1, ← (h1 x).2 y hy hyx]; tauto
    constructor
    · rintro ⟨hy, h6⟩
      obtain ⟨x, hx, h7, h8⟩ := Cn.exists isDegree_Dg ((cn_cone hy).and isDegree_Dg h6)
      exact (h5 x hx hy h7).1 h8
    · intro hy
      exact ⟨hB y hy, y, hB y hy, fun x hx hyx => (h5 x hx (hB y hy) hyx).2 hy⟩
  refine ⟨key 10 e (by decide) he'.1 fun y s hy hs => ?_, key 9 _ (by decide) (fun y hy => (mem_sdiff.1 hy).1) fun y s hy hs => ?_⟩
  · rw [tru_tcn_ten_iff hκ hT hω hy hs h0]; tauto
  · rw [tru_tcn_nine_iff hκ hT hω hy hs h0, mem_sdiff]; tauto

/-- **Codes for types.** Under AD and dependent choice for `Fnd (tcL T κ)`, a type `e` over the tree `T` and its complement are coded by nodes of one code, and this code has an indexing whose
bound is the one of the standard indexing of the code `tcS T κ`. It depends on `T` and `κ` only. -/
theorem AD.exists_code_type (h : AD V) (hκ : IsOrd κ) (hω : omega ⊆ κ) (hT : IsTreeOn T κ) (hκ₁ : IsOmega1 κ₁) (hD : DCon (Fnd (tcL T κ))) :
    ∃ S l I, IsCode S l ∧ IsIndexing κ₁ S l (gmN (tcS T κ) (tcL T κ)) I ∧ ∀ e, IsType T κ e → (∃ i, i ∈ l ∧ cdA S i = e) ∧ ∃ i, i ∈ l ∧ cdA S i = Rl V \ e := by
  have hS := isCode_tcS hκ hT
  obtain ⟨c, hc⟩ := exists_isUltRk h hD
  obtain ⟨I, hI⟩ := (h.isIndexing_std hκ₁ hS).exists_ulS h hS hc hκ₁.1
  exact ⟨_, _, I, isCode_ulS h hS hc, hI, fun e he => h.exists_cdA_type hκ hω hT hc he⟩

end TypeCodes

end SetModel
