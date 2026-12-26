module

public import UltimateL.Basic.SetTheory.FinSeqOrder
public import UltimateL.Basic.UniversallyBaire.TreeAbsoluteness

/-!
# The Brouwer–Kleene order

Well-orders are sets of pairs (`IsWellOn`), and everything is proved in ZF.

* `memR α`: the order of an ordinal. `lexR R A S B`: the lexicographic order of `A × B` (`isWellOn_lexR`). `IsWellOn.of_inj`: the preimage of a well-order under an
  injective operation. `IsWellOn.wrk_mem`, `IsWellOn.ran_wrk_mem`: ranks and order types below a cardinal.
* `KBLt R s t`, `kbR R A`: the Brouwer–Kleene order of the finite sequences of elements of a set `A` with the well-order `R`. The sequence `s` is before `t` if it is a proper
  extension of `t`, or if it has the smaller value at the first place where they differ. A set `S` of finite sequences is well-ordered by it if there is no infinite sequence
  all of whose initial segments have extensions in `S` (`isWellOn_kbR`).
* `bkR κ`: the order of the pairs `(u, t)` of finite sequences of the same length, of numbers and of elements of the ordinal `κ`, for the lexicographic order of `ω × κ`
  (`opair_mem_bkR`, `isWellOn_bkR`).
* `leftmost R A T`: the leftmost branch of the tree `T` of finite sequences of elements of `A` (`exists_leftmost`).
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Well-orders -/

namespace IsWellOn

variable {R R' S T l x : V}

theorem mono (h : IsWellOn R S) (hT : T ⊆ S) : IsWellOn R T :=
  ⟨fun x hx y hy z hz => h.1 x (hT x hx) y (hT y hy) z (hT z hz), fun x hx y hy => h.2.1 x (hT x hx) y (hT y hy),
    fun B hB => h.2.2 B fun z hz => hT z (hB z hz)⟩

/-- **Preimages.** An operation that is injective on `T` carries a well-order back to `T`. -/
theorem of_inj (h : IsWellOn R S) {F : V → V} (hFS : ∀ x, x ∈ T → F x ∈ S) (hinj : ∀ x y, x ∈ T → y ∈ T → F x = F y → x = y)
    (hR : ∀ x y, x ∈ T → y ∈ T → (opair x y ∈ R' ↔ opair (F x) (F y) ∈ R)) (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsWellOn R' T := by
  refine ⟨fun x hx y hy z hz h1 h2 => (hR x z hx hz).2 (h.1 _ (hFS x hx) _ (hFS y hy) _ (hFS z hz) ((hR x y hx hy).1 h1) ((hR y z hy hz).1 h2)),
    fun x hx y hy => ?_, fun B hB ⟨x₀, hx₀⟩ => ?_⟩
  · rw [hR x y hx hy, hR y x hy hx]
    exact (h.2.1 _ (hFS x hx) _ (hFS y hy)).imp_right fun h1 => h1.imp_left (hinj x y hx hy)
  · obtain ⟨z, hz, h1⟩ := h.2.2 (repl B F) (fun z hz => by obtain ⟨x, hx, rfl⟩ := (mem_repl hF).1 hz; exact hFS x (hB x hx)) ⟨_, mem_repl_of_mem hx₀ hF⟩
    obtain ⟨x, hx, rfl⟩ := (mem_repl hF).1 hz
    exact ⟨x, hx, fun y hy hyx => h1 _ (mem_repl_of_mem hy hF) ((hR y x (hB y hy) (hB x hx)).1 hyx)⟩

/-- A well-ordered set injects into an ordinal. -/
theorem wellOrderable (h : IsWellOn R S) : WellOrderable S :=
  ⟨_, h.isOrd_ran_wrk, leC_of (F := fun x => app (wrk R S) x) (fun _ hx => h.isFunc_wrk.app_mem hx) fun _ _ => h.wrk_inj⟩

/-- An element with fewer than `l` predecessors has a rank below the cardinal `l`. -/
theorem wrk_mem (h : IsWellOn R S) (hl : IsCard l) (hx : x ∈ S) (hs : SizeLt (sep S fun y => opair y x ∈ R) l) : app (wrk R S) x ∈ l := by
  refine ((h.isOrd_wrk hx).mem_or_subset hl.1).resolve_right fun h1 => ?_
  obtain ⟨β, hβ, h2⟩ := hs
  refine hl.2 β hβ ((leC_of_subset h1).trans ((leC_of_bij (F := fun y => app (wrk R S) y) (fun z hz => ?_) fun y z hy hz => ?_).trans h2))
  · obtain ⟨y, hy, hyx, rfl⟩ := (h.isRkOn_wrk.mem_iff hx).1 hz
    exact ⟨y, (mem_sep).2 ⟨hy, hyx⟩, rfl⟩
  · exact h.wrk_inj ((mem_sep).1 hy).1 ((mem_sep).1 hz).1

theorem mem_ran_wrk (h : IsWellOn R S) {z : V} : z ∈ ran (wrk R S) ↔ ∃ x, x ∈ S ∧ app (wrk R S) x = z := by
  refine mem_ran.trans ⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, hx, h1⟩ => ⟨x, h1 ▸ h.isFunc_wrk.opair_app_mem hx⟩⟩
  have hxS := (opair_mem_prod.1 (h.isFunc_wrk.1 _ hx)).1
  exact ⟨x, hxS, ((h.isFunc_wrk.opair_mem_iff hxS).1 hx).symm⟩

/-- A set of size less than the cardinal `l` has an order type below `l`. -/
theorem ran_wrk_mem (h : IsWellOn R S) (hl : IsCard l) (hs : SizeLt S l) : ran (wrk R S) ∈ l := by
  refine (h.isOrd_ran_wrk.mem_or_subset hl.1).resolve_right fun h1 => ?_
  obtain ⟨β, hβ, h2⟩ := hs
  exact hl.2 β hβ ((leC_of_subset h1).trans ((leC_of_bij (F := fun y => app (wrk R S) y) (fun z hz => h.mem_ran_wrk.1 hz) fun _ _ => h.wrk_inj).trans h2))

end IsWellOn

/-- The order of the elements of `α`, as a set of pairs. -/
noncomputable def memR (α : V) : V := sep (prod α α) fun p => pfst p ∈ psnd p

@[defn] protected theorem DT.memR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => memR (f c) := by unfold SetModel.memR; prove_def

theorem opair_mem_memR {α x y : V} : opair x y ∈ memR α ↔ x ∈ α ∧ y ∈ α ∧ x ∈ y := by
  rw [memR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, and_assoc]

theorem isWellOn_memR {α : V} (hα : IsOrd α) : IsWellOn (memR α) α := by
  refine ⟨fun x hx y hy z hz h1 h2 => opair_mem_memR.2 ⟨hx, hz, (hα.mem hz).trans (opair_mem_memR.1 h1).2.2 (opair_mem_memR.1 h2).2.2⟩, fun x hx y hy => ?_,
    fun B hB ⟨x₀, hx₀⟩ => ?_⟩
  · exact ((hα.mem hx).trichotomy (hα.mem hy)).imp (fun h => opair_mem_memR.2 ⟨hx, hy, h⟩) fun h => h.imp_right fun h => opair_mem_memR.2 ⟨hy, hx, h⟩
  · obtain ⟨x, hx, h1⟩ := exists_disjoint (nonempty_iff.2 ⟨x₀, hx₀⟩)
    exact ⟨x, hx, fun y hy h2 => h1 y (opair_mem_memR.1 h2).2.2 hy⟩

/-- The lexicographic order of `A × B` for the orders `R` of `A` and `S` of `B`. -/
noncomputable def lexR (R A S B : V) : V := sep (prod (prod A B) (prod A B)) fun p =>
  opair (pfst (pfst p)) (pfst (psnd p)) ∈ R ∨ (pfst (pfst p) = pfst (psnd p) ∧ opair (psnd (pfst p)) (psnd (psnd p)) ∈ S)

@[defn] protected theorem DT.lexR {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DT fun c => lexR (f c) (g c) (h c) (k c) := by unfold SetModel.lexR; prove_def

theorem opair_mem_lexR {R A S B a b a' b' : V} : opair (opair a b) (opair a' b') ∈ lexR R A S B ↔
    ((a ∈ A ∧ b ∈ B) ∧ a' ∈ A ∧ b' ∈ B) ∧ (opair a a' ∈ R ∨ (a = a' ∧ opair b b' ∈ S)) := by
  rw [lexR, mem_sep, opair_mem_prod, opair_mem_prod, opair_mem_prod]; simp only [pfst_opair, psnd_opair]

/-- **Lexicographic products of well-orders are well-orders.** -/
theorem isWellOn_lexR {R A S B : V} (hR : IsWellOn R A) (hS : IsWellOn S B) : IsWellOn (lexR R A S B) (prod A B) := by
  refine ⟨fun x hx y hy z hz h1 h2 => ?_, fun x hx y hy => ?_, fun D hD ⟨x₀, hx₀⟩ => ?_⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hx
    obtain ⟨a', b', ha', hb', rfl⟩ := mem_prod.1 hy
    obtain ⟨a'', b'', ha'', hb'', rfl⟩ := mem_prod.1 hz
    refine opair_mem_lexR.2 ⟨⟨⟨ha, hb⟩, ha'', hb''⟩, ?_⟩
    rcases (opair_mem_lexR.1 h1).2 with h3 | ⟨rfl, h3⟩ <;> rcases (opair_mem_lexR.1 h2).2 with h4 | ⟨rfl, h4⟩
    · exact .inl (hR.1 _ ha _ ha' _ ha'' h3 h4)
    · exact .inl h3
    · exact .inl h4
    · exact .inr ⟨rfl, hS.1 _ hb _ hb' _ hb'' h3 h4⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hx
    obtain ⟨a', b', ha', hb', rfl⟩ := mem_prod.1 hy
    rw [opair_mem_lexR, opair_mem_lexR]
    rcases hR.2.1 a ha a' ha' with h | rfl | h
    · exact .inl ⟨⟨⟨ha, hb⟩, ha', hb'⟩, .inl h⟩
    · rcases hS.2.1 b hb b' hb' with h | rfl | h
      · exact .inl ⟨⟨⟨ha, hb⟩, ha', hb'⟩, .inr ⟨rfl, h⟩⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨⟨⟨ha', hb'⟩, ha, hb⟩, .inr ⟨rfl, h⟩⟩)
    · exact .inr (.inr ⟨⟨⟨ha', hb'⟩, ha, hb⟩, .inl h⟩)
  · obtain ⟨a₀, b₀, ha₀, hb₀, rfl⟩ := mem_prod.1 (hD _ hx₀)
    have h1 : ∀ a, a ∈ sep A (fun a => ∃ b, opair a b ∈ D) ↔ a ∈ A ∧ ∃ b, opair a b ∈ D := fun a => mem_sep
    obtain ⟨a, ha, h2⟩ := hR.2.2 _ (fun a ha => ((h1 a).1 ha).1) ⟨a₀, (h1 _).2 ⟨ha₀, b₀, hx₀⟩⟩
    obtain ⟨haA, b₁, hb₁⟩ := (h1 a).1 ha
    have h3 : ∀ b, b ∈ sep B (fun b => opair a b ∈ D) ↔ b ∈ B ∧ opair a b ∈ D := fun b => mem_sep
    obtain ⟨b, hb, h4⟩ := hS.2.2 _ (fun b hb => ((h3 b).1 hb).1) ⟨b₁, (h3 _).2 ⟨(opair_mem_prod.1 (hD _ hb₁)).2, hb₁⟩⟩
    refine ⟨_, ((h3 b).1 hb).2, fun y hy h5 => ?_⟩
    obtain ⟨a', b', ha', hb', rfl⟩ := mem_prod.1 (hD _ hy)
    rcases (opair_mem_lexR.1 h5).2 with h6 | ⟨rfl, h6⟩
    · exact h2 a' ((h1 a').2 ⟨ha', b', hy⟩) h6
    · exact h4 b' ((h3 b').2 ⟨hb', hy⟩) h6

/-! ### The Brouwer–Kleene order of finite sequences -/

/-- `s` is a proper extension of `t`, or it has the value that is smaller in the order `R` at the first place where they differ. -/
def KBLt (R s t : V) : Prop := ∃ m, m ∈ dom s ∧ rst s m = rst t m ∧ (m = dom t ∨ (m ∈ dom t ∧ opair (app s m) (app t m) ∈ R))

@[defn] protected theorem DP.kBLt {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => KBLt (f c) (g c) (h c) := by
  unfold KBLt; prove_def

section KB

variable {R A r s t a : V}

theorem rst_eq_of_mem_dom {X l m : V} (hs : s ∈ FinSeq X) (ht : t ∈ FinSeq X) (hl : l ⊆ dom s) (hl' : l ⊆ dom t) (hm : m ∈ l) (hml : m ⊆ l)
    (h : rst s l = rst t l) : rst s m = rst t m ∧ app s m = app t m := by
  refine ⟨by rw [← rst_rst hml, h, rst_rst hml], ?_⟩
  rw [← (mem_FinSeq_dom hs).2.app_rst hl hm, h, (mem_FinSeq_dom ht).2.app_rst hl' hm]

theorem KBLt.irrefl (hR : IsWellOn R A) (hs : s ∈ FinSeq A) : ¬ KBLt R s s := by
  rintro ⟨m, hm, -, rfl | ⟨-, h⟩⟩
  · exact mem_irrefl _ hm
  · exact hR.irrefl ((mem_FinSeq_dom hs).2.app_mem hm) h

theorem KBLt.trans (hR : IsWellOn R A) (hr : r ∈ FinSeq A) (hs : s ∈ FinSeq A) (ht : t ∈ FinSeq A) (h : KBLt R r s) (h' : KBLt R s t) : KBLt R r t := by
  obtain ⟨m, hm, h1, h2⟩ := h
  obtain ⟨l, hl, h3, h4⟩ := h'
  obtain ⟨hr1, hrf⟩ := mem_FinSeq_dom hr
  obtain ⟨hs1, hsf⟩ := mem_FinSeq_dom hs
  obtain ⟨ht1, htf⟩ := mem_FinSeq_dom ht
  have hro := isOrd_of_mem_omega hr1
  have hso := isOrd_of_mem_omega hs1
  have hto := isOrd_of_mem_omega ht1
  have hlt : l ⊆ dom t := h4.elim (fun h => h ▸ Subset.refl _) fun h => hto.1 l h.1
  have hms : m ⊆ dom s := h2.elim (fun h => h ▸ Subset.refl _) fun h => hso.1 m h.1
  rcases (hro.mem hm).trichotomy (hso.mem hl) with h5 | rfl | h5
  · obtain ⟨h6, h7⟩ := rst_eq_of_mem_dom hs ht (hso.1 l hl) hlt h5 ((hso.mem hl).1 m h5) h3
    refine ⟨m, hm, h1.trans h6, .inr ⟨hlt m h5, ?_⟩⟩
    rcases h2 with rfl | ⟨-, h2⟩
    · exact (mem_asymm hl h5).elim
    · rwa [← h7]
  · refine ⟨m, hm, h1.trans h3, ?_⟩
    rcases h2 with rfl | ⟨-, h2⟩
    · exact (mem_irrefl _ hl).elim
    · exact h4.imp_right fun h4 => ⟨h4.1, hR.1 _ (hrf.app_mem hm) _ (hsf.app_mem hl) _ (htf.app_mem h4.1) h2 h4.2⟩
  · obtain ⟨h6, h7⟩ := rst_eq_of_mem_dom hr hs (hro.1 m hm) hms h5 ((hro.mem hm).1 l h5) h1
    exact ⟨l, hro.trans h5 hm, h6.trans h3, h4.imp_right fun h4 => ⟨h4.1, h7 ▸ h4.2⟩⟩

theorem kbLt_trichotomy (hR : IsWellOn R A) (hs : s ∈ FinSeq A) (ht : t ∈ FinSeq A) : KBLt R s t ∨ s = t ∨ KBLt R t s := by
  obtain ⟨hs1, hsf⟩ := mem_FinSeq_dom hs
  obtain ⟨ht1, htf⟩ := mem_FinSeq_dom ht
  have hso := isOrd_of_mem_omega hs1
  have hto := isOrd_of_mem_omega ht1
  obtain ⟨m, hm, h1, h2⟩ := hso.exists_least (P := fun m => m = dom s ∨ m = dom t ∨ app s m ≠ app t m) (.inl rfl)
  have hms : m ⊆ dom s := (hso.mem_or_subset hm).resolve_left fun h => h2 _ h (.inl rfl)
  have hmt : m ⊆ dom t := (hto.mem_or_subset hm).resolve_left fun h => h2 _ h (.inr (.inl rfl))
  have h3 : rst s m = rst t m := (hsf.rst hms).ext (htf.rst hmt) fun i hi => by
    rw [hsf.app_rst hms hi, htf.app_rst hmt hi]
    by_contra h; exact h2 i hi (.inr (.inr h))
  rcases (hm.subset_iff hso).1 hms with hs2 | rfl
  · rcases (hm.subset_iff hto).1 hmt with ht2 | rfl
    · have h4 : app s m ≠ app t m := by
        rcases h1 with rfl | rfl | h1
        · exact (mem_irrefl _ hs2).elim
        · exact (mem_irrefl _ ht2).elim
        · exact h1
      rcases hR.2.1 _ (hsf.app_mem hs2) _ (htf.app_mem ht2) with h5 | h5 | h5
      · exact .inl ⟨m, hs2, h3, .inr ⟨ht2, h5⟩⟩
      · exact (h4 h5).elim
      · exact .inr (.inr ⟨m, ht2, h3.symm, .inr ⟨hs2, h5⟩⟩)
    · exact .inl ⟨_, hs2, h3, .inl rfl⟩
  · rcases (hso.subset_iff hto).1 hmt with ht2 | h4
    · exact .inr (.inr ⟨_, ht2, h3.symm, .inl rfl⟩)
    · refine .inr (.inl ?_)
      rwa [hsf.rst_self, h4, htf.rst_self] at h3

/-- The Brouwer–Kleene order of the finite sequences of elements of `A`, as a set of pairs. -/
noncomputable def kbR (R A : V) : V := sep (prod (FinSeq A) (FinSeq A)) fun p => KBLt R (pfst p) (psnd p)

@[defn] protected theorem DT.kbR {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => kbR (f c) (g c) := by unfold SetModel.kbR; prove_def

theorem opair_mem_kbR : opair s t ∈ kbR R A ↔ s ∈ FinSeq A ∧ t ∈ FinSeq A ∧ KBLt R s t := by
  rw [kbR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, and_assoc]

/-- **The Brouwer–Kleene order.** A set `S` of finite sequences is well-ordered by it if no infinite sequence has extensions in `S` of all its initial segments. -/
theorem isWellOn_kbR {S : V} (hR : IsWellOn R A) (hS : S ⊆ FinSeq A)
    (h : ¬ ∃ y, IsFunc y omega A ∧ ∀ n, n ∈ (omega : V) → ∃ s, s ∈ S ∧ n ⊆ dom s ∧ rst s n = rst y n) : IsWellOn (kbR R A) S := by
  refine ⟨fun x hx y hy z hz h1 h2 => ?_, fun x hx y hy => ?_, fun B hB ⟨x₀, hx₀⟩ => ?_⟩
  · exact opair_mem_kbR.2 ⟨hS x hx, hS z hz, (opair_mem_kbR.1 h1).2.2.trans hR (hS x hx) (hS y hy) (hS z hz) (opair_mem_kbR.1 h2).2.2⟩
  · exact (kbLt_trichotomy hR (hS x hx) (hS y hy)).imp (fun h => opair_mem_kbR.2 ⟨hS x hx, hS y hy, h⟩) fun h => h.imp_right fun h =>
      opair_mem_kbR.2 ⟨hS y hy, hS x hx, h⟩
  by_contra hcon
  push Not at hcon
  have hBF : ∀ s, s ∈ B → s ∈ FinSeq A := fun s hs => hS s (hB s hs)
  -- `s` has an extension in `B`, and it is before the elements of `B` that do not extend it
  let D : V := sep (FinSeq A) fun s => (∃ t, t ∈ B ∧ dom s ⊆ dom t ∧ rst t (dom s) = s) ∧ ∀ t, t ∈ B → (dom s ⊆ dom t ∧ rst t (dom s) = s) ∨ KBLt R s t
  have hD : ∀ s, s ∈ D ↔ s ∈ FinSeq A ∧ (∃ t, t ∈ B ∧ dom s ⊆ dom t ∧ rst t (dom s) = s) ∧
      ∀ t, t ∈ B → (dom s ⊆ dom t ∧ rst t (dom s) = s) ∨ KBLt R s t := fun s => mem_sep
  have h0 : ∀ t, dom (∅ : V) ⊆ dom t ∧ rst t (dom ∅) = ∅ := fun t => by
    rw [dom_empty, rst_empty]; exact ⟨fun z hz => (notMem_empty z hz).elim, rfl⟩
  obtain ⟨β, hβ, hDβ⟩ := hR.wellOrderable.finSeq.subset (X := D) fun s hs => ((hD s).1 hs).1
  obtain ⟨f, hf, hf0, hfs⟩ := exists_dc_of_leC_ord hβ hDβ (s₀ := ∅) (R := fun _ s s' => ∃ a, a ∈ A ∧ s' = snoc s a) (by prove_def)
    ((hD _).2 ⟨empty_mem_FinSeq A, ⟨x₀, hx₀, h0 x₀⟩, fun t _ => .inl (h0 t)⟩) fun _ _ s hs => by
      obtain ⟨hsF, ⟨t₀, ht₀, h1, h1'⟩, h2⟩ := (hD s).1 hs
      obtain ⟨hs1, hsf⟩ := mem_FinSeq_dom hsF
      have hso := isOrd_of_mem_omega hs1
      -- some element of `B` is a proper extension of `s`
      obtain ⟨t₁, ht₁, h3, h4⟩ : ∃ t, t ∈ B ∧ dom s ∈ dom t ∧ rst t (dom s) = s := by
        by_contra hno
        push Not at hno
        have h5 : ∀ t, t ∈ B → dom s ⊆ dom t → rst t (dom s) = s → t = s := fun t ht h5 h6 => by
          rcases (hso.subset_iff (isOrd_of_mem_omega (mem_FinSeq_dom (hBF t ht)).1)).1 h5 with h7 | h7
          · exact (hno t ht h7 h6).elim
          · rwa [h7, (mem_FinSeq_dom (hBF t ht)).2.rst_self] at h6
        obtain rfl := h5 t₀ ht₀ h1 h1'
        obtain ⟨y, hy, h6⟩ := hcon t₀ ht₀
        have h6 := (opair_mem_kbR.1 h6).2.2
        rcases h2 y hy with h7 | h7
        · rw [h5 y hy h7.1 h7.2] at h6; exact KBLt.irrefl hR hsF h6
        · exact KBLt.irrefl hR hsF (h7.trans hR hsF (hBF y hy) hsF h6)
      -- the least next value
      let A' : V := sep A fun a => ∃ t, t ∈ B ∧ dom s ∈ dom t ∧ rst t (dom s) = s ∧ app t (dom s) = a
      have hA' : ∀ a, a ∈ A' ↔ a ∈ A ∧ ∃ t, t ∈ B ∧ dom s ∈ dom t ∧ rst t (dom s) = s ∧ app t (dom s) = a := fun a => mem_sep
      obtain ⟨a, ha, h5⟩ := hR.2.2 A' (fun a ha => ((hA' a).1 ha).1) ⟨_, (hA' _).2 ⟨(mem_FinSeq_dom (hBF t₁ ht₁)).2.app_mem h3, t₁, ht₁, h3, h4, rfl⟩⟩
      obtain ⟨haA, t₂, ht₂, h6, h7, h8⟩ := (hA' a).1 ha
      have hd := dom_snoc hsF haA
      have hsaF := snoc_mem_FinSeq hsF haA
      have hext : ∀ t, t ∈ B → dom s ∈ dom t → rst t (dom s) = s → app t (dom s) = a → dom (snoc s a) ⊆ dom t ∧ rst t (dom (snoc s a)) = snoc s a :=
        fun t ht h9 h10 h11 => by
          obtain ⟨ht1, htf⟩ := mem_FinSeq_dom (hBF t ht)
          have h12 := succ_subset_of_mem ht1 h9
          rw [hd]
          refine ⟨h12, (htf.rst h12).ext (isFunc_snoc hsf haA) fun i hi => ?_⟩
          rw [htf.app_rst h12 hi]
          rcases mem_succ.1 hi with hi | rfl
          · rw [app_snoc_of_mem hsf haA hi, ← htf.app_rst (fun z hz => h12 z (mem_succ.2 (.inl hz))) hi, h10]
          · rw [app_snoc_last hsf haA, h11]
      refine ⟨snoc s a, (hD _).2 ⟨hsaF, ⟨t₂, ht₂, hext t₂ ht₂ h6 h7 h8⟩, fun t ht => ?_⟩, a, haA, rfl⟩
      obtain ⟨ht1, htf⟩ := mem_FinSeq_dom (hBF t ht)
      have hdd : dom s ∈ dom (snoc s a) := by rw [hd]; exact mem_succ.2 (.inr rfl)
      have hrr : rst (snoc s a) (dom s) = s := by rw [rst_snoc_of_subset hsF haA (Subset.refl _), hsf.rst_self]
      rcases h2 t ht with ⟨h9, h10⟩ | ⟨m, hm, h9, h10⟩
      · rcases (hso.subset_iff (isOrd_of_mem_omega ht1)).1 h9 with h11 | h11
        · have hb := htf.app_mem h11
          have hbA := (hA' _).2 ⟨hb, t, ht, h11, h10, rfl⟩
          rcases hR.2.1 a haA _ hb with h12 | h12 | h12
          · exact .inr ⟨dom s, hdd, by rw [hrr, h10], .inr ⟨h11, by rwa [app_snoc_last hsf haA]⟩⟩
          · exact .inl (hext t ht h11 h10 h12.symm)
          · exact (h5 _ hbA h12).elim
        · exact .inr ⟨dom s, hdd, by rw [hrr, h10], .inl h11⟩
      · refine .inr ⟨m, by rw [hd]; exact mem_succ.2 (.inl hm), by rw [rst_snoc_of_subset hsF haA (hso.1 m hm), h9], ?_⟩
        rwa [app_snoc_of_mem hsf haA hm]
  have hfD := fun i hi => (hD _).1 (hf.app_mem (a := i) hi)
  have hd : ∀ i, i ∈ (omega : V) → dom (app f i) = i := fun i hi => by
    refine omega_induction (P := fun i => dom (app f i) = i) (by prove_def) (by rw [hf0, dom_empty]) (fun i hi ih => ?_) hi
    obtain ⟨a, ha, h1⟩ := hfs i hi
    rw [h1, dom_snoc (hfD i hi).1 ha, ih]
  obtain ⟨y, hy, h1, -⟩ := exists_glue (c := f) (Y := A) fun i hi => by
    obtain ⟨a, ha, h1⟩ := hfs i hi
    refine ⟨(mem_FinSeq_dom (hfD i hi).1).1, (mem_FinSeq_dom (hfD i hi).1).2, by rw [hd i hi, hd _ (succ_mem_omega hi)], ?_⟩
    rw [h1, (mem_FinSeq_dom (hfD i hi).1).2.rst_snoc ha]
  refine h ⟨y, hy, fun i hi => ?_⟩
  obtain ⟨-, ⟨t, ht, h2, h3⟩, -⟩ := hfD i hi
  have h4 := h1 i hi
  rw [hd i hi] at h2 h3 h4
  exact ⟨t, hB t ht, h2, h3.trans h4⟩

/-- A set of finite sequences of bounded length is well-ordered by the Brouwer–Kleene order. -/
theorem isWellOn_kbR_of_bounded {S N : V} (hR : IsWellOn R A) (hS : S ⊆ FinSeq A) (hN : N ∈ (omega : V)) (h : ∀ s, s ∈ S → dom s ⊆ N) : IsWellOn (kbR R A) S :=
  isWellOn_kbR hR hS fun ⟨_, _, h1⟩ => by
    obtain ⟨s, hs, h2, -⟩ := h1 _ (succ_mem_omega hN)
    exact mem_irrefl _ (h s hs _ (h2 _ (mem_succ.2 (.inr rfl))))

end KB

/-! ### Pairs of finite sequences -/

/-- The pairs `(u, t)` of a finite sequence of numbers and a finite sequence of elements of `κ` of the same length. -/
noncomputable def seqP (κ : V) : V := sep (prod (FinSeq omega) (FinSeq κ)) fun p => dom (pfst p) = dom (psnd p)

@[defn] protected theorem DT.seqP {f : (Fin n → V) → V} (hf : DT f) : DT fun c => seqP (f c) := by unfold SetModel.seqP; prove_def

/-- The Brouwer–Kleene order of the pairs `(u, t)`, for the lexicographic order of `ω × κ`. -/
noncomputable def bkR (κ : V) : V := sep (prod (seqP κ) (seqP κ)) fun p =>
  KBLt (lexR (memR omega) omega (memR κ) κ) (zp (pfst (pfst p)) (psnd (pfst p))) (zp (pfst (psnd p)) (psnd (psnd p)))

@[defn] protected theorem DT.bkR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => bkR (f c) := by unfold SetModel.bkR; prove_def

section Pairs

variable {κ u t u' t' m S : V}

theorem mem_seqP {p : V} : p ∈ seqP κ ↔ ∃ u t, u ∈ FinSeq (omega : V) ∧ t ∈ FinSeq κ ∧ dom u = dom t ∧ p = opair u t := by
  rw [seqP, mem_sep]
  constructor
  · rintro ⟨h, h1⟩
    obtain ⟨u, t, hu, ht, rfl⟩ := mem_prod.1 h
    rw [pfst_opair, psnd_opair] at h1
    exact ⟨u, t, hu, ht, h1, rfl⟩
  · rintro ⟨u, t, hu, ht, h1, rfl⟩
    rw [pfst_opair, psnd_opair]
    exact ⟨opair_mem_prod.2 ⟨hu, ht⟩, h1⟩

theorem opair_mem_seqP : opair u t ∈ seqP κ ↔ u ∈ FinSeq (omega : V) ∧ t ∈ FinSeq κ ∧ dom u = dom t := by
  rw [seqP, mem_sep, opair_mem_prod, pfst_opair, psnd_opair, and_assoc]

theorem dom_zp (u t : V) : dom (zp u t) = dom u := (isFn_lam _).dom_eq

theorem app_zp (hm : m ∈ dom u) : app (zp u t) m = opair (app u m) (app t m) := app_lam hm

theorem zp_mem_FinSeq (h : opair u t ∈ seqP κ) : zp u t ∈ FinSeq (prod omega κ) := by
  obtain ⟨hu, ht, h1⟩ := opair_mem_seqP.1 h
  obtain ⟨hu1, huf⟩ := mem_FinSeq_dom hu
  refine mem_FinSeq.2 ⟨dom u, hu1, (isFn_lam _).isFunc fun m hm => ?_⟩
  rw [app_lam hm]
  exact opair_mem_prod.2 ⟨huf.app_mem hm, (mem_FinSeq_dom ht).2.app_mem (h1 ▸ hm)⟩

/-- Two sequences of pairs agree below `m` if and only if both components agree below `m`. -/
theorem rst_zp_eq_iff (h : opair u t ∈ seqP κ) (h' : opair u' t' ∈ seqP κ) (hm : m ⊆ dom u) (hm' : m ⊆ dom u') :
    rst (zp u t) m = rst (zp u' t') m ↔ rst u m = rst u' m ∧ rst t m = rst t' m := by
  obtain ⟨hu, ht, h1⟩ := opair_mem_seqP.1 h
  obtain ⟨hu', ht', h1'⟩ := opair_mem_seqP.1 h'
  have huf := (mem_FinSeq_dom hu).2; have htf := (mem_FinSeq_dom ht).2
  have huf' := (mem_FinSeq_dom hu').2; have htf' := (mem_FinSeq_dom ht').2
  have hz : IsFn (zp u t) (dom u) := isFn_lam _
  have hz' : IsFn (zp u' t') (dom u') := isFn_lam _
  have hmt : m ⊆ dom t := h1 ▸ hm
  have hmt' : m ⊆ dom t' := h1' ▸ hm'
  constructor
  · intro h2
    have h3 : ∀ k, k ∈ m → app u k = app u' k ∧ app t k = app t' k := fun k hk => by
      rw [← opair_inj, ← app_zp (hm k hk), ← app_zp (hm' k hk), ← hz.app_rst hm hk, h2, hz'.app_rst hm' hk]
    exact ⟨(huf.rst hm).ext (huf'.rst hm') fun k hk => by rw [huf.app_rst hm hk, huf'.app_rst hm' hk, (h3 k hk).1],
      (htf.rst hmt).ext (htf'.rst hmt') fun k hk => by rw [htf.app_rst hmt hk, htf'.app_rst hmt' hk, (h3 k hk).2]⟩
  · rintro ⟨h2, h3⟩
    refine (hz.rst hm).ext (hz'.rst hm') fun k hk => ?_
    rw [hz.app_rst hm hk, hz'.app_rst hm' hk, app_zp (hm k hk), app_zp (hm' k hk), ← huf.app_rst hm hk, h2, huf'.app_rst hm' hk, ← htf.app_rst hmt hk, h3,
      htf'.app_rst hmt' hk]

theorem zp_inj (h : opair u t ∈ seqP κ) (h' : opair u' t' ∈ seqP κ) (he : zp u t = zp u' t') : u = u' ∧ t = t' := by
  have hd : dom u = dom u' := by rw [← dom_zp u t, he, dom_zp]
  obtain ⟨hu, ht, h1⟩ := opair_mem_seqP.1 h
  obtain ⟨hu', ht', h1'⟩ := opair_mem_seqP.1 h'
  obtain ⟨h2, h3⟩ := (rst_zp_eq_iff h h' (Subset.refl _) (hd ▸ Subset.refl _)).1 (by rw [he])
  rw [(mem_FinSeq_dom hu).2.rst_self, hd, (mem_FinSeq_dom hu').2.rst_self] at h2
  rw [h1, (mem_FinSeq_dom ht).2.rst_self, ← h1, hd, h1', (mem_FinSeq_dom ht').2.rst_self] at h3
  exact ⟨h2, h3⟩

/-- **The Brouwer–Kleene order of pairs of sequences**: `(u, t)` is before `(u', t')` if it is a proper extension of `(u', t')`, or if at the first place `m` where they differ
`(u(m), t(m))` is lexicographically below `(u'(m), t'(m))`. -/
theorem opair_mem_bkR : opair (opair u t) (opair u' t') ∈ bkR κ ↔ opair u t ∈ seqP κ ∧ opair u' t' ∈ seqP κ ∧
    ((dom u' ∈ dom u ∧ rst u (dom u') = u' ∧ rst t (dom u') = t') ∨
      ∃ m, m ∈ dom u ∧ m ∈ dom u' ∧ rst u m = rst u' m ∧ rst t m = rst t' m ∧ (app u m ∈ app u' m ∨ (app u m = app u' m ∧ app t m ∈ app t' m))) := by
  rw [bkR, mem_sep, opair_mem_prod]
  simp only [pfst_opair, psnd_opair]
  rw [and_assoc]
  refine and_congr_right fun h => and_congr_right fun h' => ?_
  obtain ⟨hu, ht, h1⟩ := opair_mem_seqP.1 h
  obtain ⟨hu', ht', h1'⟩ := opair_mem_seqP.1 h'
  have hdo := isOrd_of_mem_omega (mem_FinSeq_dom hu).1
  have hdo' := isOrd_of_mem_omega (mem_FinSeq_dom hu').1
  have key : ∀ m, m ∈ dom u → m ∈ dom u' → (opair (app (zp u t) m) (app (zp u' t') m) ∈ lexR (memR omega) omega (memR κ) κ ↔
      (app u m ∈ app u' m ∨ (app u m = app u' m ∧ app t m ∈ app t' m))) := fun m hm hm' => by
    have h2 := (mem_FinSeq_dom hu).2.app_mem hm
    have h3 := (mem_FinSeq_dom hu').2.app_mem hm'
    have h4 := (mem_FinSeq_dom ht).2.app_mem (h1 ▸ hm)
    have h5 := (mem_FinSeq_dom ht').2.app_mem (h1' ▸ hm')
    rw [app_zp hm, app_zp hm', opair_mem_lexR, opair_mem_memR, opair_mem_memR]
    simp only [h2, h3, h4, h5, true_and, and_self]
  unfold KBLt
  rw [dom_zp, dom_zp]
  constructor
  · rintro ⟨m, hm, h2, rfl | ⟨hm', h3⟩⟩
    · obtain ⟨h4, h5⟩ := (rst_zp_eq_iff h h' (hdo.1 _ hm) (Subset.refl _)).1 h2
      rw [(mem_FinSeq_dom hu').2.rst_self] at h4
      rw [h1', (mem_FinSeq_dom ht').2.rst_self, ← h1'] at h5
      exact .inl ⟨hm, h4, h5⟩
    · obtain ⟨h4, h5⟩ := (rst_zp_eq_iff h h' (hdo.1 _ hm) (hdo'.1 _ hm')).1 h2
      exact .inr ⟨m, hm, hm', h4, h5, (key m hm hm').1 h3⟩
  · rintro (⟨hm, h4, h5⟩ | ⟨m, hm, hm', h4, h5, h3⟩)
    · refine ⟨_, hm, (rst_zp_eq_iff h h' (hdo.1 _ hm) (Subset.refl _)).2 ⟨?_, ?_⟩, .inl rfl⟩
      · rw [h4, (mem_FinSeq_dom hu').2.rst_self]
      · rw [h5, h1', (mem_FinSeq_dom ht').2.rst_self]
    · exact ⟨m, hm, (rst_zp_eq_iff h h' (hdo.1 _ hm) (hdo'.1 _ hm')).2 ⟨h4, h5⟩, .inr ⟨hm', (key m hm hm').2 h3⟩⟩

/-- **A set `S` of pairs of finite sequences is well-ordered by the Brouwer–Kleene order** if there is no infinite pair `(y, z)` such that every `(y ↾ n, z ↾ n)` has an
extension in `S`. -/
theorem isWellOn_bkR (hκ : IsOrd κ) (hS : S ⊆ seqP κ) (h : ¬ ∃ y z, IsFunc y omega omega ∧ IsFunc z omega κ ∧ ∀ n, n ∈ (omega : V) →
    ∃ u t, opair u t ∈ S ∧ n ⊆ dom u ∧ rst u n = rst y n ∧ rst t n = rst z n) : IsWellOn (bkR κ) S := by
  have hR := isWellOn_lexR (isWellOn_memR (isOrd_omega (V := V))) (isWellOn_memR hκ)
  let F : V → V := fun p => zp (pfst p) (psnd p)
  have hFd : DT fun c : Fin 1 → V => F (c 0) := by prove_def
  have hF : ∀ u t, F (opair u t) = zp u t := fun u t => by simp only [F, pfst_opair, psnd_opair]
  have hm : ∀ s, s ∈ repl S F ↔ ∃ p, p ∈ S ∧ s = F p := fun s => mem_repl hFd
  have h1 : IsWellOn (kbR (lexR (memR omega) omega (memR κ) κ) (prod omega κ)) (repl S F) := by
    refine isWellOn_kbR hR (fun s hs => ?_) fun ⟨x, hx, h2⟩ => h ?_
    · obtain ⟨p, hp, rfl⟩ := (hm s).1 hs
      obtain ⟨u, t, -, -, -, rfl⟩ := mem_seqP.1 (hS p hp)
      rw [hF]; exact zp_mem_FinSeq (hS _ hp)
    have h3 : ∀ k, k ∈ (omega : V) → ∃ a b, a ∈ (omega : V) ∧ b ∈ κ ∧ app x k = opair a b := fun k hk => mem_prod.1 (hx.app_mem hk)
    have hy : IsFunc (lam omega fun k => pfst (app x k)) omega omega := (isFn_lam _).isFunc fun k hk => by
      obtain ⟨a, b, ha, -, h4⟩ := h3 k hk
      rw [app_lam hk, h4, pfst_opair]; exact ha
    have hz : IsFunc (lam omega fun k => psnd (app x k)) omega κ := (isFn_lam _).isFunc fun k hk => by
      obtain ⟨a, b, -, hb, h4⟩ := h3 k hk
      rw [app_lam hk, h4, psnd_opair]; exact hb
    refine ⟨_, _, hy, hz, fun n hn => ?_⟩
    obtain ⟨s, hs, h4, h5⟩ := h2 n hn
    obtain ⟨p, hp, rfl⟩ := (hm s).1 hs
    obtain ⟨u, t, hu, ht, hut, rfl⟩ := mem_seqP.1 (hS p hp)
    rw [hF] at h4 h5
    rw [dom_zp] at h4
    have hnω := mem_omega_subset hn
    have h6 : ∀ k, k ∈ n → app x k = opair (app u k) (app t k) := fun k hk => by
      rw [← hx.app_rst hnω hk, ← h5, ← app_zp (h4 k hk)]
      exact (isFn_lam _).app_rst h4 hk
    have huf := (mem_FinSeq_dom hu).2
    have htf := (mem_FinSeq_dom ht).2
    refine ⟨u, t, hp, h4, (huf.rst h4).ext (hy.rst hnω) fun k hk => ?_, (htf.rst (hut ▸ h4)).ext (hz.rst hnω) fun k hk => ?_⟩
    · rw [huf.app_rst h4 hk, hy.app_rst hnω hk, app_lam (hnω k hk), h6 k hk, pfst_opair]
    · rw [htf.app_rst (hut ▸ h4) hk, hz.app_rst hnω hk, app_lam (hnω k hk), h6 k hk, psnd_opair]
  refine h1.of_inj (F := F) (fun p hp => (hm _).2 ⟨p, hp, rfl⟩) (fun p q hp hq he => ?_) (fun p q hp hq => ?_) hFd
  · obtain ⟨u, t, -, -, -, rfl⟩ := mem_seqP.1 (hS p hp)
    obtain ⟨u', t', -, -, -, rfl⟩ := mem_seqP.1 (hS q hq)
    rw [hF, hF] at he
    obtain ⟨rfl, rfl⟩ := zp_inj (hS _ hp) (hS _ hq) he
    rfl
  · obtain ⟨u, t, -, -, -, rfl⟩ := mem_seqP.1 (hS p hp)
    obtain ⟨u', t', -, -, -, rfl⟩ := mem_seqP.1 (hS q hq)
    rw [hF, hF, bkR, mem_sep, opair_mem_prod, opair_mem_kbR]
    simp only [pfst_opair, psnd_opair]
    exact and_congr (iff_of_true ⟨hS _ hp, hS _ hq⟩ (zp_mem_FinSeq (hS _ hp))) (and_iff_right (zp_mem_FinSeq (hS _ hq))).symm

/-- A set of pairs of finite sequences of bounded length is well-ordered by the Brouwer–Kleene order. -/
theorem isWellOn_bkR_of_bounded (hκ : IsOrd κ) (hS : S ⊆ seqP κ) {N : V} (hN : N ∈ (omega : V)) (h : ∀ u t, opair u t ∈ S → dom u ⊆ N) : IsWellOn (bkR κ) S :=
  isWellOn_bkR hκ hS fun ⟨_, _, _, _, h1⟩ => by
    obtain ⟨u, t, hs, h2, -⟩ := h1 _ (succ_mem_omega hN)
    exact mem_irrefl _ (h u t hs _ (h2 _ (mem_succ.2 (.inr rfl))))

end Pairs

/-! ### Leftmost branches -/

/-- `y` is the leftmost branch of the tree `T` of finite sequences of elements of `A`, for the order `R` of `A`: at the first difference with another branch it has the value
that comes first. -/
def IsLeftBr (R A T y : V) : Prop := (IsFunc y omega A ∧ ∀ n, n ∈ (omega : V) → rst y n ∈ T) ∧
  ∀ z, IsFunc z omega A → (∀ n, n ∈ (omega : V) → rst z n ∈ T) → ∀ n, n ∈ (omega : V) → rst y n = rst z n → app y n = app z n ∨ opair (app y n) (app z n) ∈ R

@[defn] protected theorem DP.isLeftBr {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => IsLeftBr (f c) (g c) (h c) (k c) := by unfold IsLeftBr; prove_def

/-- The leftmost branch of `T`. -/
noncomputable def leftmost (R A T : V) : V := sUnion (sep (funcs omega A) (IsLeftBr R A T))

@[defn] protected theorem DT.leftmost {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => leftmost (f c) (g c) (h c) := by
  unfold SetModel.leftmost; prove_def

section Leftmost

variable {R A T y z : V}

theorem IsLeftBr.unique (hR : IsWellOn R A) (h : IsLeftBr R A T y) (h' : IsLeftBr R A T z) : y = z := by
  have key : ∀ n, n ∈ (omega : V) → rst y n = rst z n := fun n hn => by
    refine omega_induction (P := fun n => rst y n = rst z n) (by prove_def) (by rw [rst_empty, rst_empty]) (fun n hn ih => ?_) hn
    have h1 := h.1.1.app_mem hn
    have h2 := h'.1.1.app_mem hn
    have h3 : app y n = app z n := by
      rcases h.2 z h'.1.1 h'.1.2 n hn ih with h3 | h3
      · exact h3
      rcases h'.2 y h.1.1 h.1.2 n hn ih.symm with h4 | h4
      · exact h4.symm
      · exact (hR.irrefl h1 (hR.1 _ h1 _ h2 _ h1 h3 h4)).elim
    rw [← h.1.1.snoc_rst hn, ← h'.1.1.snoc_rst hn, ih, h3]
  exact h.1.1.eq_of_rst h'.1.1 key

/-- **A tree on a well-ordered set that has an infinite branch has a leftmost one.** -/
theorem exists_leftmost (hR : IsWellOn R A) (h : ∃ y, IsFunc y omega A ∧ ∀ n, n ∈ (omega : V) → rst y n ∈ T) : IsLeftBr R A T (leftmost R A T) := by
  obtain ⟨b, hb⟩ := h
  suffices h : ∃ y, IsLeftBr R A T y by
    obtain ⟨y, hy⟩ := h
    have h1 : leftmost R A T = y := ext fun z => by
      rw [leftmost, mem_sUnion]
      refine ⟨fun ⟨w, hw, hz⟩ => ?_, fun hz => ⟨y, (mem_sep).2 ⟨mem_funcs.2 hy.1.1, hy⟩, hz⟩⟩
      rwa [hy.unique hR ((mem_sep).1 hw).2]
    rwa [h1]
  let Br : V → Prop := fun z => IsFunc z omega A ∧ ∀ n, n ∈ (omega : V) → rst z n ∈ T
  -- the initial segments of branches
  let S : V := sep (FinSeq A) fun s => ∃ y, Br y ∧ rst y (dom s) = s
  have hS : ∀ s, s ∈ S ↔ s ∈ FinSeq A ∧ ∃ y, Br y ∧ rst y (dom s) = s := fun s => mem_sep
  obtain ⟨β, hβ, hSβ⟩ := hR.wellOrderable.finSeq.subset (X := S) fun s hs => ((hS s).1 hs).1
  obtain ⟨f, hf, hf0, hfs⟩ := exists_dc_of_leC_ord hβ hSβ (s₀ := ∅) (R := fun _ s s' => ∃ a, a ∈ A ∧ s' = snoc s a ∧
      ∀ y, Br y → rst y (dom s) = s → a = app y (dom s) ∨ opair a (app y (dom s)) ∈ R) (by prove_def)
    ((hS _).2 ⟨empty_mem_FinSeq A, b, hb, by rw [dom_empty, rst_empty]⟩) fun _ _ s hs => by
      obtain ⟨hsF, y, hy, hys⟩ := (hS s).1 hs
      have hd := (mem_FinSeq_dom hsF).1
      have hA' : ∀ a, a ∈ sep A (fun a => ∃ z, Br z ∧ rst z (dom s) = s ∧ app z (dom s) = a) ↔ a ∈ A ∧ ∃ z, Br z ∧ rst z (dom s) = s ∧ app z (dom s) = a := fun a => mem_sep
      obtain ⟨a, ha, hmin⟩ := hR.2.2 _ (fun a ha => ((hA' a).1 ha).1) ⟨_, (hA' _).2 ⟨hy.1.app_mem hd, y, hy, hys, rfl⟩⟩
      obtain ⟨haA, z, hz, hzs, hza⟩ := (hA' a).1 ha
      refine ⟨snoc s a, (hS _).2 ⟨snoc_mem_FinSeq hsF haA, z, hz, ?_⟩, a, haA, rfl, fun y' hy' hys' => ?_⟩
      · rw [dom_snoc hsF haA, ← hz.1.snoc_rst hd, hzs, hza]
      · have h1 := hy'.1.app_mem hd
        rcases hR.2.1 a haA _ h1 with h2 | h2 | h2
        · exact .inr h2
        · exact .inl h2
        · exact (hmin _ ((hA' _).2 ⟨h1, y', hy', hys', rfl⟩) h2).elim
  have hfS := fun i hi => (hS _).1 (hf.app_mem (a := i) hi)
  have hd : ∀ i, i ∈ (omega : V) → dom (app f i) = i := fun i hi => by
    refine omega_induction (P := fun i => dom (app f i) = i) (by prove_def) (by rw [hf0, dom_empty]) (fun i hi ih => ?_) hi
    obtain ⟨a, ha, h1, -⟩ := hfs i hi
    rw [h1, dom_snoc (hfS i hi).1 ha, ih]
  obtain ⟨y, hy, h1, -⟩ := exists_glue (c := f) (Y := A) fun i hi => by
    obtain ⟨a, ha, h1, -⟩ := hfs i hi
    refine ⟨(mem_FinSeq_dom (hfS i hi).1).1, (mem_FinSeq_dom (hfS i hi).1).2, by rw [hd i hi, hd _ (succ_mem_omega hi)], ?_⟩
    rw [h1, (mem_FinSeq_dom (hfS i hi).1).2.rst_snoc ha]
  have h2 : ∀ i, i ∈ (omega : V) → app f i = rst y i := fun i hi => by have := h1 i hi; rwa [hd i hi] at this
  refine ⟨y, ⟨hy, fun i hi => ?_⟩, fun y' hy' hyT i hi hyy' => ?_⟩
  · obtain ⟨-, z, hz, hzi⟩ := hfS i hi
    rw [hd i hi, h2 i hi] at hzi
    exact hzi ▸ hz.2 i hi
  · obtain ⟨a, ha, h3, h4⟩ := hfs i hi
    have h5 := h4 y' ⟨hy', hyT⟩ (by rw [hd i hi, h2 i hi, hyy'])
    have h6 := app_snoc_last (mem_FinSeq_dom (hfS i hi).1).2 ha
    rw [← h3, hd i hi, h2 _ (succ_mem_omega hi), hy.app_rst (mem_omega_subset (succ_mem_omega hi)) (by simp)] at h6
    rw [h6]; rwa [hd i hi] at h5

end Leftmost

/-! ### Uniform definitions -/

section Uniform

variable {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.memR (hf : UT f) : UT fun A c => memR (f A c) := by unfold SetModel.memR; prove_up

@[defnu] protected theorem UT.lexR (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) : UT fun A c => lexR (f A c) (g A c) (h A c) (k A c) := by
  unfold SetModel.lexR; prove_up

@[defnu] protected theorem UP.kBLt (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => KBLt (f A c) (g A c) (h A c) := by unfold KBLt; prove_up

@[defnu] protected theorem UT.kbR (hf : UT f) (hg : UT g) : UT fun A c => kbR (f A c) (g A c) := by unfold SetModel.kbR; prove_up

@[defnu] protected theorem UT.zp (hf : UT f) (hg : UT g) : UT fun A c => zp (f A c) (g A c) := by unfold SetModel.zp; prove_up

@[defnu] protected theorem UT.seqP (hf : UT f) : UT fun A c => seqP (f A c) := by unfold SetModel.seqP; prove_up

@[defnu] protected theorem UT.bkR (hf : UT f) : UT fun A c => bkR (f A c) := by unfold SetModel.bkR; prove_up

@[defnu] protected theorem UP.isLeftBr (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) : UP fun A c => IsLeftBr (f A c) (g A c) (h A c) (k A c) := by
  unfold IsLeftBr; prove_up

@[defnu] protected theorem UT.leftmost (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => leftmost (f A c) (g A c) (h A c) := by
  unfold SetModel.leftmost; prove_up

end Uniform

end SetModel
