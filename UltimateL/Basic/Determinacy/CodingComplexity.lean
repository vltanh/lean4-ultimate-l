module

public import UltimateL.Basic.Determinacy.CodingLemma
public import UltimateL.Basic.Determinacy.ScaleUniformization
public import UltimateL.Basic.Determinacy.Theta

/-!
# Pointclasses and the relations in them

`IsPtCl Γ` says that `Γ` is a set of sets of reals that contains the clopen sets and is closed under continuous preimages, countable unions and intersections, and existential quantifiers over the
reals. `IsSdPtCl Γ` adds closure under complements.

`InP Γ P` says that the property `P` of reals is given by a set in `Γ`. `InT Γ c x` says that the object `x v`, for a real `v`, has a code under the coding map `c`, and that the relation between codes
and `v` is in `Γ`. The coding map is the identity for terms with real values (`InR`) and `tg` for terms with values in `ω` (`InN`). The closure properties of `Γ` are stated for these predicates, so
that a relation is shown to be in `Γ` by following the formula that defines it. The tactic `prove_inp` does this. The rules that it uses are given by `macro_rules` for `inp_step`, and other modules
add rules for their own operations.

* `IsPtCl.mem_Un`, `IsPtCl.mem_Uc`: the universal sets of the coding lemma relative to two predicates are in `Γ`, uniformly in the predicates. `IsPtCl.graph_cf`: the graph of the evaluation of
  codes of functions is in `Γ`.
* `IsNmIn Γ X π l`: `π` maps the set `X` of reals onto the ordinal `l`, and its prewellorder is in `Γ`. `IsNmIn.mem_cdS`, `IsPtCl.coding_set`, `AD.exists_subset_mem`: the coding lemma for `π` with
  sets in `Γ`.
* `IsPtCl.opn`: the open sets are in `Γ`. `IsSdPtCl.isRealClass`, `IsSdPtCl.real`, `IsSdPtCl.of_UR`, `IsSdPtCl.of_URT`: a pointclass that is closed under complements is closed under real formulas.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Section 3.
* Y. N. Moschovakis, *Descriptive set theory*, 7D.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Pointclasses -/

/-- `Γ` is a set of sets of reals that contains the clopen sets and is closed under continuous preimages, countable unions and intersections, and existential quantifiers over the reals. -/
structure IsPtCl (Γ : V) : Prop where
  sub : ∀ A, A ∈ Γ → A ⊆ Rl V
  pre : ∀ f A, IsCts f → A ∈ Γ → SetModel.pre (Rl V) f A ∈ Γ
  clopen : ∀ O, IsOpenR O → IsOpenR (Rl V \ O) → O ∈ Γ
  union : ∀ X, (∀ n, n ∈ (omega : V) → app X n ∈ Γ) → bigU omega (app X) ∈ Γ
  inter : ∀ X, (∀ n, n ∈ (omega : V) → app X n ∈ Γ) → sep (Rl V) (fun x => ∀ n, n ∈ (omega : V) → x ∈ app X n) ∈ Γ
  ex : ∀ A, A ∈ Γ → sep (Rl V) (fun x => ∃ y, y ∈ Rl V ∧ jn x y ∈ A) ∈ Γ

theorem isPtCl_iff {Γ : V} : IsPtCl Γ ↔ (∀ A, A ∈ Γ → A ⊆ Rl V) ∧ (∀ f A, IsCts f → A ∈ Γ → SetModel.pre (Rl V) f A ∈ Γ) ∧
    (∀ O, IsOpenR O → IsOpenR (Rl V \ O) → O ∈ Γ) ∧ (∀ X, (∀ n, n ∈ (omega : V) → app X n ∈ Γ) → bigU omega (app X) ∈ Γ) ∧
    (∀ X, (∀ n, n ∈ (omega : V) → app X n ∈ Γ) → sep (Rl V) (fun x => ∀ n, n ∈ (omega : V) → x ∈ app X n) ∈ Γ) ∧
    ∀ A, A ∈ Γ → sep (Rl V) (fun x => ∃ y, y ∈ Rl V ∧ jn x y ∈ A) ∈ Γ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩

@[defn] protected theorem DP.isPtCl {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsPtCl (f c) := by simp only [isPtCl_iff]; prove_def

/-- A pointclass that is closed under complements. -/
structure IsSdPtCl (Γ : V) : Prop extends IsPtCl Γ where
  compl : ∀ A, A ∈ Γ → Rl V \ A ∈ Γ

theorem isSdPtCl_iff {Γ : V} : IsSdPtCl Γ ↔ IsPtCl Γ ∧ ∀ A, A ∈ Γ → Rl V \ A ∈ Γ := ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

@[defn] protected theorem DP.isSdPtCl {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsSdPtCl (f c) := by simp only [isSdPtCl_iff]; prove_def

/-! ### Properties of reals that are given by sets of a pointclass -/

/-- Some set in `Γ` consists of the reals with the property `P`. -/
def InP (Γ : V) (P : V → Prop) : Prop := ∃ A, A ∈ Γ ∧ ∀ v, v ∈ Rl V → (v ∈ A ↔ P v)

/-- The function `x` on the reals has values in the image of the reals under `c`, and the relation `c b = x v` between the reals `v` and `b` is given by a set in `Γ`. The real `b` is a code of the
value for the coding map `c`. -/
def InT (Γ : V) (c x : V → V) : Prop := (∀ v, v ∈ Rl V → ∃ b, b ∈ Rl V ∧ c b = x v) ∧ InP Γ fun w => c (odd w) = x (evn w)

/-- The function `x` on the reals has reals as values, and its graph is given by a set in `Γ`. -/
abbrev InR (Γ : V) (x : V → V) : Prop := InT Γ (fun b => b) x

/-- The function `x` on the reals has numbers as values, and its graph is given by a set in `Γ`. A number is coded by the reals with this number as first digit. -/
abbrev InN (Γ : V) (x : V → V) : Prop := InT Γ tg x

/-- `t` is a continuous function on the reals. -/
def CtT (t : V → V) : Prop := ∃ f, IsCts f ∧ ∀ v, v ∈ Rl V → app f v = t v

section CtT

variable {s t : V → V} {a : V}

theorem CtT.mem (ht : CtT t) {v : V} (hv : v ∈ Rl V) : t v ∈ Rl V := by obtain ⟨f, hf, h⟩ := ht; rw [← h v hv]; exact hf.1.app_mem hv

theorem CtT.id : CtT fun v : V => v := ⟨_, isCts_id, fun _ hv => app_lam hv⟩

theorem CtT.const (ha : a ∈ Rl V) : CtT fun _ : V => a := ⟨_, isCts_const ha, fun _ hv => app_lam (F := fun _ => a) hv⟩

theorem CtT.comp (hs : CtT s) (ht : CtT t) : CtT fun v => s (t v) :=
  let ⟨_, hf, h⟩ := hs; let ⟨_, hg, h'⟩ := ht; ⟨_, hf.comp hg, fun v hv => by rw [app_lam hv, h _ (hg.1.app_mem hv), h' v hv]⟩

theorem CtT.evn (ht : CtT t) : CtT fun v => evn (t v) := let ⟨_, hf, h⟩ := ht; ⟨_, isCts_evn.comp hf, fun v hv => by
  rw [app_lam hv, app_lam (hf.1.app_mem hv), h v hv]⟩

theorem CtT.odd (ht : CtT t) : CtT fun v => odd (t v) := let ⟨_, hf, h⟩ := ht; ⟨_, isCts_odd.comp hf, fun v hv => by
  rw [app_lam hv, app_lam (hf.1.app_mem hv), h v hv]⟩

theorem CtT.jn (hs : CtT s) (ht : CtT t) : CtT fun v => jn (s v) (t v) :=
  let ⟨_, hf, h⟩ := hs; let ⟨_, hg, h'⟩ := ht; ⟨_, hf.jn hg, fun v hv => by rw [app_lam hv, h v hv, h' v hv]⟩

theorem ctT_evn : CtT fun v : V => SetModel.evn v := .evn .id

theorem ctT_odd : CtT fun v : V => SetModel.odd v := .odd .id

/-- The first digits of the values of a continuous function are locally constant. -/
theorem CtT.nbd_rst (ht : CtT t) {v m : V} (hv : v ∈ Rl V) (hm : m ∈ (omega : V)) : Nbd v fun w => rst (t w) m = rst (t v) m := by
  obtain ⟨f, hf, h⟩ := ht
  suffices H : Nbd v fun w => rst (app f w) m = rst (app f v) m from H.mono fun w hw h1 => by rwa [← h w hw, ← h v hv]
  refine omega_induction (P := fun m => Nbd v fun w => rst (app f w) m = rst (app f v) m) (by unfold Nbd; prove_def)
    ⟨∅, empty_mem_omega, fun _ _ _ => by beta_reduce; rw [rst_empty, rst_empty]⟩ (fun m hm ih => ?_) hm
  refine (ih.and (hf.nbd hv hm)).mono fun w hw ⟨h1, h2⟩ => ?_
  have h3 := mem_omega_subset (succ_mem_omega hm)
  have h4 := mem_omega_subset hm
  refine ((mem_Rl.1 (hf.1.app_mem hw)).rst h3).ext ((mem_Rl.1 (hf.1.app_mem hv)).rst h3) fun k hk => ?_
  rw [(mem_Rl.1 (hf.1.app_mem hw)).app_rst h3 hk, (mem_Rl.1 (hf.1.app_mem hv)).app_rst h3 hk]
  rcases mem_succ.1 hk with hk | rfl
  · rw [← (mem_Rl.1 (hf.1.app_mem hw)).app_rst h4 hk, h1, (mem_Rl.1 (hf.1.app_mem hv)).app_rst h4 hk]
  · exact h2

theorem CtT.nbd (ht : CtT t) {v k : V} (hv : v ∈ Rl V) (hk : k ∈ (omega : V)) : Nbd v fun w => app (t w) k = app (t v) k :=
  let ⟨_, hf, h⟩ := ht; (hf.nbd hv hk).mono fun w hw h1 => by rwa [← h w hw, ← h v hv]

end CtT

section InP

variable {Γ : V} {P Q : V → Prop} {c c' x y t : V → V} {A : V}

theorem InP.congr (h : InP Γ P) (h' : ∀ v, v ∈ Rl V → (Q v ↔ P v)) : InP Γ Q :=
  let ⟨A, hA, h⟩ := h; ⟨A, hA, fun v hv => (h v hv).trans (h' v hv).symm⟩

theorem InP.of_mem (hA : A ∈ Γ) : InP Γ fun v => v ∈ A := ⟨A, hA, fun _ _ => Iff.rfl⟩

/-- A set of reals is in `Γ` if membership in it is given by a set in `Γ`. -/
theorem InP.mem (hΓ : IsPtCl Γ) (h : InP Γ fun v => v ∈ A) (hA : A ⊆ Rl V) : A ∈ Γ := by
  obtain ⟨B, hB, h⟩ := h
  rwa [show A = B from SetModel.ext fun v => ⟨fun hv => (h v (hA v hv)).2 hv, fun hv => (h v (hΓ.sub B hB v hv)).1 hv⟩]

theorem InP.sep_mem (hΓ : IsPtCl Γ) (h : InP Γ P) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : sep (Rl V) P ∈ Γ :=
  (h.congr fun _ hv => (mem_sep hP).trans (and_iff_right hv)).mem hΓ fun _ hv => ((mem_sep hP).1 hv).1

theorem inP_sep (h : sep (Rl V) P ∈ Γ) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : InP Γ P := ⟨_, h, fun _ hv => (mem_sep hP).trans (and_iff_right hv)⟩

theorem InT.congr (h : InT Γ c x) (h' : ∀ v, v ∈ Rl V → y v = x v) : InT Γ c y :=
  ⟨fun v hv => by rw [h' v hv]; exact h.1 v hv, h.2.congr fun w hw => by rw [h' _ (evn_mem hw)]⟩

theorem InR.mem (h : InR Γ x) {v : V} (hv : v ∈ Rl V) : x v ∈ Rl V := by obtain ⟨b, hb, h1⟩ := h.1 v hv; exact h1 ▸ hb

theorem InN.mem (h : InN Γ x) {v : V} (hv : v ∈ Rl V) : x v ∈ (omega : V) := by obtain ⟨b, hb, h1⟩ := h.1 v hv; exact h1 ▸ tg_mem hb

end InP

namespace IsPtCl

variable {Γ : V} (hΓ : IsPtCl Γ) {P Q : V → Prop} {c c' c₁ c₂ x y t : V → V} {A X : V}
include hΓ

/-! ### Connectives and quantifiers -/

theorem comp_ct (h : InP Γ P) (ht : CtT t) : InP Γ fun v => P (t v) := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨f, hf, h1⟩ := ht
  exact ⟨_, hΓ.pre f A hf hA, fun v hv => by rw [mem_pre, and_iff_right hv, h _ (hf.1.app_mem hv), h1 v hv]⟩

theorem and (h : InP Γ P) (h' : InP Γ Q) : InP Γ fun v => P v ∧ Q v := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  have h1 : ∀ k, k ∈ (omega : V) → app (lam omega fun k => sep (A ∪ B) fun v => (k = ∅ ∧ v ∈ A) ∨ (k ≠ ∅ ∧ v ∈ B)) k = sep (A ∪ B) fun v => (k = ∅ ∧ v ∈ A) ∨ (k ≠ ∅ ∧ v ∈ B) :=
    fun k hk => app_lam hk
  have h2 : ∀ k : V, (k = ∅ ∧ (sep (A ∪ B) fun v => (k = ∅ ∧ v ∈ A) ∨ (k ≠ ∅ ∧ v ∈ B)) = A) ∨ (k ≠ ∅ ∧ (sep (A ∪ B) fun v => (k = ∅ ∧ v ∈ A) ∨ (k ≠ ∅ ∧ v ∈ B)) = B) := fun k => by
    by_cases hk : k = ∅
    · exact .inl ⟨hk, SetModel.ext fun v => by rw [mem_sep, mem_union]; tauto⟩
    · exact .inr ⟨hk, SetModel.ext fun v => by rw [mem_sep, mem_union]; tauto⟩
  have h3 : ∀ {k}, k ∈ (omega : V) → app (lam omega fun k => sep (A ∪ B) fun v => (k = ∅ ∧ v ∈ A) ∨ (k ≠ ∅ ∧ v ∈ B)) k ∈ Γ := fun {k} hk => by
    rw [h1 k hk]
    rcases h2 k with ⟨-, h3⟩ | ⟨-, h3⟩ <;> rwa [h3]
  refine ⟨_, hΓ.inter _ fun k hk => h3 hk, fun v hv => ?_⟩
  beta_reduce
  rw [mem_sep, and_iff_right hv, ← h v hv, ← h' v hv]
  constructor
  · intro h4
    have h5 := h4 ∅ empty_mem_omega
    have h6 := h4 _ (succ_mem_omega empty_mem_omega)
    rw [h1 _ empty_mem_omega, ((h2 ∅).resolve_right fun h => h.1 rfl).2] at h5
    rw [h1 _ (succ_mem_omega empty_mem_omega), ((h2 (succ ∅)).resolve_left fun h => succ_ne_empty _ h.1).2] at h6
    exact ⟨h5, h6⟩
  · rintro ⟨h4, h5⟩ k hk
    rw [h1 k hk]
    rcases h2 k with ⟨-, h3⟩ | ⟨-, h3⟩ <;> rwa [h3]

theorem or (h : InP Γ P) (h' : InP Γ Q) : InP Γ fun v => P v ∨ Q v := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB, h'⟩ := h'
  let X : V := lam omega fun k => sep (A ∪ B) fun v => (k = ∅ ∧ v ∈ A) ∨ (k ≠ ∅ ∧ v ∈ B)
  have h1 : ∀ k, k ∈ (omega : V) → (k = ∅ ∧ app X k = A) ∨ (k ≠ ∅ ∧ app X k = B) := fun k hk => by
    rw [app_lam hk]
    by_cases hk : k = ∅
    · exact .inl ⟨hk, SetModel.ext fun v => by rw [mem_sep, mem_union]; tauto⟩
    · exact .inr ⟨hk, SetModel.ext fun v => by rw [mem_sep, mem_union]; tauto⟩
  refine ⟨_, hΓ.union X fun k hk => ?_, fun v hv => ?_⟩
  · rcases h1 k hk with ⟨-, h3⟩ | ⟨-, h3⟩ <;> rwa [h3]
  · beta_reduce
    rw [mem_bigU, ← h v hv, ← h' v hv]
    constructor
    · rintro ⟨k, hk, h4⟩
      rcases h1 k hk with ⟨-, h3⟩ | ⟨-, h3⟩ <;> rw [h3] at h4
      exacts [.inl h4, .inr h4]
    · rintro (h4 | h4)
      · exact ⟨∅, empty_mem_omega, by rwa [((h1 ∅ empty_mem_omega).resolve_right fun h => h.1 rfl).2]⟩
      · have h5 := succ_mem_omega (empty_mem_omega (V := V))
        exact ⟨_, h5, by rwa [((h1 _ h5).resolve_left fun h => succ_ne_empty _ h.1).2]⟩

theorem ex' {P : V → V → Prop} (h : InP Γ fun w => P (evn w) (odd w)) : InP Γ fun v => ∃ y, y ∈ Rl V ∧ P v y := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨_, hΓ.ex A hA, fun v hv => ?_⟩
  rw [mem_sep, and_iff_right hv]
  exact exists_congr fun y => and_congr_right fun hy => by rw [h _ (jn_mem hv hy)]; beta_reduce; rw [evn_jn hv hy, odd_jn hv hy]

/-- An existential quantifier over the objects that have codes for the map `c`. -/
theorem exT {P : V → V → Prop} (hc : ∀ s, s ∈ X ↔ ∃ b, b ∈ Rl V ∧ c b = s) (h : InP Γ fun w => P (evn w) (c (odd w))) : InP Γ fun v => ∃ s, s ∈ X ∧ P v s :=
  (hΓ.ex' (P := fun v b => P v (c b)) h).congr fun _ _ =>
    ⟨fun ⟨s, hs, h1⟩ => let ⟨b, hb, h2⟩ := (hc s).1 hs; ⟨b, hb, h2 ▸ h1⟩, fun ⟨b, hb, h1⟩ => ⟨c b, (hc _).2 ⟨b, hb, rfl⟩, h1⟩⟩

omit hΓ in
theorem mem_omega_iff_tg (s : V) : s ∈ (omega : V) ↔ ∃ b, b ∈ Rl V ∧ tg b = s :=
  ⟨fun hs => ⟨cstR s, cstR_mem hs, app_cstR empty_mem_omega⟩, by rintro ⟨b, hb, rfl⟩; exact tg_mem hb⟩

theorem exN {P : V → V → Prop} (h : InP Γ fun w => P (evn w) (tg (odd w))) : InP Γ fun v => ∃ k, k ∈ (omega : V) ∧ P v k := hΓ.exT mem_omega_iff_tg h

theorem allN {P : V → V → Prop} (h : InP Γ fun w => P (evn w) (tg (odd w))) : InP Γ fun v => ∀ k, k ∈ (omega : V) → P v k := by
  obtain ⟨A, hA, h⟩ := h
  have h1 : ∀ k, k ∈ (omega : V) → app (lam omega fun k => sep (Rl V) fun v => jn v (cstR k) ∈ A) k = sep (Rl V) fun v => jn v (cstR k) ∈ A := fun k hk => app_lam hk
  refine ⟨_, hΓ.inter (lam omega fun k => sep (Rl V) fun v => jn v (cstR k) ∈ A) fun k hk => ?_, fun v hv => ?_⟩
  · rw [h1 k hk]
    exact (hΓ.comp_ct (InP.of_mem hA) (CtT.id.jn (.const (cstR_mem hk)))).sep_mem hΓ
  · rw [mem_sep, and_iff_right hv]
    refine forall_congr' fun k => imp_congr_right fun hk => ?_
    have hk' := cstR_mem hk
    rw [h1 k hk, mem_sep, and_iff_right hv, h _ (jn_mem hv hk')]
    beta_reduce
    rw [evn_jn hv hk', odd_jn hv hk', tg, app_cstR empty_mem_omega]

/-! ### Locally constant functions -/

/-- A property of the value of a definable locally constant function. -/
theorem of_nbd {F : V → V} (hF : ∀ v, v ∈ Rl V → Nbd v fun w => F w = F v) (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) (hF' : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    InP Γ fun v => P (F v) := by
  have h1 : DP fun c : Fin 1 → V => P (F (c 0)) := DP.comp₁ hP hF'
  have h2 : IsOpenR (sep (Rl V) fun v => P (F v)) := isOpenR_sep (fun v hv h => (hF v hv).mono fun w _ h3 => h3 ▸ h) h1
  have h3 : IsOpenR (Rl V \ sep (Rl V) fun v => P (F v)) := by
    rw [show Rl V \ sep (Rl V) (fun v => P (F v)) = sep (Rl V) fun v => ¬ P (F v) from SetModel.ext fun v => by rw [mem_sdiff, mem_sep h1, mem_sep h1.not]; tauto]
    exact isOpenR_sep (fun v hv h => (hF v hv).mono fun w _ h3 => h3 ▸ h) h1.not
  exact ⟨_, hΓ.clopen _ h2 h3, fun v hv => (mem_sep h1).trans (and_iff_right hv)⟩

theorem inN_of_nbd {F : V → V} (h : ∀ v, v ∈ Rl V → F v ∈ (omega : V)) (hF : ∀ v, v ∈ Rl V → Nbd v fun w => F w = F v) (hF' : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    InN Γ F := by
  have hF'' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF'.subst (t := fun _ => _) fun _ => hf
  refine ⟨fun v hv => (mem_omega_iff_tg _).1 (h v hv), ?_⟩
  refine (hΓ.of_nbd (P := fun p => pfst p = psnd p) (F := fun w => opair (tg (odd w)) (F (evn w))) fun v hv => ?_).congr fun w _ => by rw [pfst_opair, psnd_opair]
  obtain ⟨m, hm, h1⟩ := hF _ (evn_mem hv)
  refine ((ctT_odd.nbd hv empty_mem_omega).and (ctT_evn.nbd_rst hv hm)).mono fun w hw ⟨h2, h3⟩ => ?_
  rw [h1 _ (evn_mem hw) h3, tg, h2, tg]

/-! ### Substitution of terms -/

/-- Substitution of a term for a variable. -/
theorem inst (hx : InT Γ c x) {P : V → V → Prop} (h : InP Γ fun w => P (evn w) (c (odd w))) : InP Γ fun v => P v (x v) :=
  (hΓ.ex' (P := fun v b => c b = x v ∧ P v (c b)) (hΓ.and hx.2 h)).congr fun v hv =>
    ⟨fun h => let ⟨b, hb, h1⟩ := hx.1 v hv; ⟨b, hb, h1, h1 ▸ h⟩, fun ⟨_, _, h1, h2⟩ => h1 ▸ h2⟩

theorem inT_comp_ct (hx : InT Γ c x) (ht : CtT t) : InT Γ c fun v => x (t v) :=
  ⟨fun v hv => hx.1 _ (ht.mem hv), (hΓ.comp_ct hx.2 ((ht.comp (CtT.evn .id)).jn (CtT.odd .id))).congr fun w hw => by
    rw [evn_jn (ht.mem (evn_mem hw)) (odd_mem hw), odd_jn (ht.mem (evn_mem hw)) (odd_mem hw)]⟩

/-- Substitution of a real term. -/
theorem comp (h : InP Γ P) (hx : InR Γ x) : InP Γ fun v => P (x v) := hΓ.inst (P := fun _ y => P y) hx (hΓ.comp_ct h (.odd .id))

/-- Substitution of terms in a relation between codes. -/
theorem rel₂ {R : V → V → Prop} (h : InP Γ fun w => R (c₁ (evn w)) (c₂ (odd w))) (hx : InT Γ c₁ x) (hy : InT Γ c₂ y) : InP Γ fun v => R (x v) (y v) := by
  refine hΓ.inst (P := fun v s => R s (y v)) hx (hΓ.inst (P := fun w t => R (c₁ (odd w)) t) (hΓ.inT_comp_ct hy (.evn .id)) ?_)
  refine (hΓ.comp_ct h ((CtT.odd (.evn .id)).jn (.odd .id))).congr fun u hu => ?_
  rw [evn_jn (odd_mem (evn_mem hu)) (odd_mem hu), odd_jn (odd_mem (evn_mem hu)) (odd_mem hu)]

theorem inT_map {F : V → V} (h : InT Γ c' fun b => F (c b)) (hx : InT Γ c x) : InT Γ c' fun v => F (x v) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨b, hb, h1⟩ := hx.1 v hv
    beta_reduce
    rw [← h1]; exact h.1 b hb
  · refine hΓ.inst (P := fun w s => c' (odd w) = F s) (hΓ.inT_comp_ct hx (.evn .id)) ?_
    refine (hΓ.comp_ct h.2 ((CtT.odd .id).jn (.odd (.evn .id)))).congr fun u hu => ?_
    beta_reduce
    rw [evn_jn (odd_mem hu) (odd_mem (evn_mem hu)), odd_jn (odd_mem hu) (odd_mem (evn_mem hu))]

theorem inT_map₂ {F : V → V → V} (h : InT Γ c' fun w => F (c₁ (evn w)) (c₂ (odd w))) (hx : InT Γ c₁ x) (hy : InT Γ c₂ y) : InT Γ c' fun v => F (x v) (y v) := by
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨a, ha, h1⟩ := hx.1 v hv
    obtain ⟨b, hb, h2⟩ := hy.1 v hv
    have h3 := h.1 _ (jn_mem ha hb)
    beta_reduce at h3 ⊢
    rwa [evn_jn ha hb, odd_jn ha hb, h1, h2] at h3
  · have h1 := hΓ.inT_comp_ct hx (.evn .id)
    have h2 := hΓ.inT_comp_ct hy (.evn .id)
    refine hΓ.inst (P := fun w s => c' (odd w) = F s (y (evn w))) h1 (hΓ.inst (P := fun w t => c' (odd (evn w)) = F (c₁ (odd w)) t) (hΓ.inT_comp_ct h2 (.evn .id)) ?_)
    refine (hΓ.comp_ct h.2 ((CtT.jn (.odd (.evn .id)) (.odd .id)).jn (.odd (.evn (.evn .id))))).congr fun u hu => ?_
    have h3 := odd_mem (evn_mem hu)
    have h4 := odd_mem hu
    have h5 := odd_mem (evn_mem (evn_mem hu))
    beta_reduce
    rw [evn_jn (jn_mem h3 h4) h5, odd_jn (jn_mem h3 h4) h5, evn_jn h3 h4, odd_jn h3 h4]

/-- A variable for the objects with codes for the map `c`, if the equality of these objects is given by a set in `Γ`. -/
theorem inT_code (h : InT Γ c c) (hx : InR Γ x) : InT Γ c fun v => c (x v) := hΓ.inT_map (F := c) h hx

/-! ### Numbers -/

theorem inN_tg (hx : InR Γ x) : InN Γ fun v => tg (x v) := hΓ.inT_code (hΓ.inN_of_nbd (fun _ hv => tg_mem hv) fun _ hv => CtT.id.nbd hv empty_mem_omega) hx

/-- A definable property of numbers. -/
theorem relN {R : V → Prop} (hx : InN Γ x) (hR : DP fun c : Fin 1 → V => R (c 0) := by prove_def) : InP Γ fun v => R (x v) :=
  hΓ.inst (P := fun _ k => R k) hx (hΓ.of_nbd (F := fun w => tg (odd w)) fun _ hv => (CtT.odd .id).nbd hv empty_mem_omega)

/-- A definable relation between two numbers. -/
theorem relN₂ {R : V → V → Prop} (hx : InN Γ x) (hy : InN Γ y) (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) : InP Γ fun v => R (x v) (y v) := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) := fun hf hg => DP.comp₂ hR hf hg
  refine hΓ.rel₂ ((hΓ.of_nbd (P := fun p => R (pfst p) (psnd p)) (F := fun w => opair (tg (evn w)) (tg (odd w))) fun v hv => ?_).congr fun w _ => by rw [pfst_opair, psnd_opair]) hx hy
  exact ((ctT_evn.nbd hv empty_mem_omega).and (ctT_odd.nbd hv empty_mem_omega)).mono fun w _ ⟨h1, h2⟩ => by rw [tg, h1, tg, h2]; rfl

/-- A definable function on the numbers. -/
theorem mapN {F : V → V} (hx : InN Γ x) (h : ∀ k, k ∈ (omega : V) → F k ∈ (omega : V)) (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : InN Γ fun v => F (x v) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  exact hΓ.inT_map (F := F) (hΓ.inN_of_nbd (fun _ hv => h _ (tg_mem hv)) fun v hv => (CtT.id.nbd hv empty_mem_omega).mono fun w _ h1 => by rw [tg, h1, tg]) hx

/-- A definable function of two numbers. -/
theorem mapN₂ {F : V → V → V} (hx : InN Γ x) (hy : InN Γ y) (h : ∀ k m, k ∈ (omega : V) → m ∈ (omega : V) → F k m ∈ (omega : V))
    (hF : DT fun c : Fin 2 → V => F (c 0) (c 1) := by prove_def) : InN Γ fun v => F (x v) (y v) := by
  have hF' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => F (f c) (g c) := fun hf hg => hF.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  refine hΓ.inT_map₂ (F := F) (c₁ := tg) (c₂ := tg) (hΓ.inN_of_nbd (fun _ hv => h _ _ (tg_mem (evn_mem hv)) (tg_mem (odd_mem hv))) fun v hv => ?_) hx hy
  exact ((ctT_evn.nbd hv empty_mem_omega).and (ctT_odd.nbd hv empty_mem_omega)).mono fun w _ ⟨h1, h2⟩ => by rw [tg, h1, tg, h2]; rfl

theorem eqN (hx : InN Γ x) (hy : InN Γ y) : InP Γ fun v => x v = y v := hΓ.relN₂ (R := fun k m => k = m) hx hy

theorem neN (hx : InN Γ x) (hy : InN Γ y) : InP Γ fun v => x v ≠ y v := hΓ.relN₂ (R := fun k m => k ≠ m) hx hy

theorem memN (hx : InN Γ x) (hy : InN Γ y) : InP Γ fun v => x v ∈ y v := hΓ.relN₂ (R := fun k m => k ∈ m) hx hy

theorem inN_const {k : V} (hk : k ∈ (omega : V)) : InN Γ fun _ => k := hΓ.inN_of_nbd (F := fun _ => k) (fun _ _ => hk) fun _ _ => ⟨∅, empty_mem_omega, fun _ _ _ => rfl⟩

theorem inN_app (hx : InR Γ x) (hy : InN Γ y) : InN Γ fun v => app (x v) (y v) := by
  refine hΓ.inT_map₂ (F := app) (c₁ := fun b => b) (c₂ := tg) (hΓ.inN_of_nbd (fun _ hv => (mem_Rl.1 (evn_mem hv)).app_mem (tg_mem (odd_mem hv))) fun v hv => ?_) hx hy
  exact ((ctT_evn.nbd hv (tg_mem (odd_mem hv))).and (ctT_odd.nbd hv empty_mem_omega)).mono fun w _ ⟨h1, h2⟩ => by
    rw [show tg (odd w) = tg (odd v) from h2]; exact h1

theorem inN_encn (hx : InR Γ x) (hy : InN Γ y) : InN Γ fun v => encn (x v) (y v) := by
  refine hΓ.inT_map₂ (F := encn) (c₁ := fun b => b) (c₂ := tg) (hΓ.inN_of_nbd (fun _ hv => encn_mem (evn_mem hv) (tg_mem (odd_mem hv))) fun v hv => ?_) hx hy
  exact ((ctT_evn.nbd_rst hv (tg_mem (odd_mem hv))).and (ctT_odd.nbd hv empty_mem_omega)).mono fun w hw ⟨h1, h2⟩ => by
    rw [show tg (odd w) = tg (odd v) from h2]; exact encn_congr (evn_mem hw) (evn_mem hv) (tg_mem (odd_mem hv)) h1

/-- The least number at which a term is not zero. -/
theorem inN_lst {f : V → V → V} (h : InN Γ fun w => f (evn w) (tg (odd w))) (hf : ∀ v, DT fun c : Fin 1 → V => f v (c 0) := by intro v; prove_def) :
    InN Γ fun v => lst fun k => k ∈ (omega : V) ∧ f v k ≠ ∅ := by
  have h1 : ∀ v, DP fun d : Fin 1 → V => d 0 ∈ (omega : V) ∧ f v (d 0) ≠ ∅ := fun v => .and (by prove_def) (DP.eq (hf v) (.const ∅)).not
  have h2 : ∀ v, lst (fun k => k ∈ (omega : V) ∧ f v k ≠ ∅) ∈ (omega : V) := fun v => by
    rcases lst_eq_iff.1 (rfl : lst (fun k => k ∈ (omega : V) ∧ f v k ≠ ∅) = _) with h | ⟨-, h⟩
    · exact h.2.1.1
    · rw [h]; exact empty_mem_omega
  refine ⟨fun v _ => (mem_omega_iff_tg _).1 (h2 v), ?_⟩
  -- `f` at the variables `v` and `k` of `((v, b), k)`
  have h3 : InN Γ fun w => f (evn (evn w)) (tg (odd w)) := (hΓ.inT_comp_ct h (((CtT.evn .id).evn).jn (.odd .id))).congr fun w hw => by
    rw [evn_jn (evn_mem (evn_mem hw)) (odd_mem hw), odd_jn (evn_mem (evn_mem hw)) (odd_mem hw)]
  have h4 : InN Γ fun w => f (evn w) (tg (odd w)) := h
  have h5 := hΓ.inN_const (empty_mem_omega (V := V))
  have h6 : InN Γ fun w => tg (odd (evn w)) := hΓ.inN_of_nbd (F := fun w => tg (odd (evn w))) (fun _ hv => tg_mem (odd_mem (evn_mem hv))) fun _ hv => (CtT.odd (.evn .id)).nbd hv empty_mem_omega
  have h7 : InN Γ fun w => tg (odd w) := hΓ.inN_of_nbd (F := fun w => tg (odd w)) (fun _ hv => tg_mem (odd_mem hv)) fun _ hv => (CtT.odd .id).nbd hv empty_mem_omega
  refine (hΓ.or (hΓ.and (hΓ.neN h4 h5) (hΓ.allN (P := fun w i => tg (odd w) ⊆ i ∨ f (evn w) i = ∅) (hΓ.or (hΓ.relN₂ (R := fun a b => a ⊆ b) h6 h7) (hΓ.eqN h3 h5))))
    (hΓ.and (hΓ.allN (P := fun w i => f (evn w) i = ∅) (hΓ.eqN h3 h5)) (hΓ.eqN h7 h5))).congr fun w hw => ?_
  have hk := tg_mem (odd_mem hw)
  rw [lst_eq_iff]
  constructor
  · rintro (⟨-, h8, h9⟩ | ⟨h8, h9⟩)
    · refine .inl ⟨h8.2, fun i hi => ?_⟩
      rcases (isOrd_of_mem_omega hi).mem_or_subset (isOrd_of_mem_omega hk) with h10 | h10
      · exact .inr (by_contra fun h11 => h9 i h10 ⟨hi, h11⟩)
      · exact .inl h10
    · refine .inr ⟨fun i hi => by_contra fun h10 => ?_, h9⟩
      exact h8 _ (lst_spec (P := fun k => k ∈ (omega : V) ∧ f (evn w) k ≠ ∅) (isOrd_of_mem_omega hi) ⟨hi, h10⟩ (h1 _))
  · rintro (⟨h8, h9⟩ | ⟨h8, h9⟩)
    · refine .inl ⟨isOrd_of_mem_omega hk, ⟨hk, h8⟩, fun i hi h10 => ?_⟩
      exact h10.2 ((h9 i h10.1).resolve_left fun h11 => mem_irrefl i (h11 i hi))
    · exact .inr ⟨fun i h10 => h10.2.1.2 (h8 i h10.2.1.1), h9⟩

/-! ### Reals -/

theorem inR_ct (ht : CtT t) : InR Γ t := by
  refine ⟨fun _ hv => ⟨_, ht.mem hv, rfl⟩, ?_⟩
  obtain ⟨f, hf, h⟩ := ht
  have hf' : CtT (app f) := ⟨f, hf, fun _ _ => rfl⟩
  refine (hΓ.allN (P := fun w k => app (odd w) k = app (app f (evn w)) k) ?_).congr fun w hw =>
    ⟨fun h1 k _ => by rw [show odd w = _ from h1, h _ (evn_mem hw)], fun h1 => by rw [← h _ (evn_mem hw)]; exact Rl_ext (odd_mem hw) (hf.1.app_mem (evn_mem hw)) h1⟩
  refine (hΓ.of_nbd (P := fun p => pfst p = psnd p) (F := fun w => opair (app (odd (evn w)) (tg (odd w))) (app (app f (evn (evn w))) (tg (odd w)))) fun v hv => ?_).congr
    fun w _ => by rw [pfst_opair, psnd_opair]
  have hk := tg_mem (odd_mem hv)
  refine (((CtT.odd .id).nbd hv empty_mem_omega).and (((CtT.odd (.evn .id)).nbd hv hk).and ((hf'.comp (.evn (.evn .id))).nbd hv hk))).mono fun w _ ⟨h1, h2, h3⟩ => ?_
  rw [show tg (odd w) = tg (odd v) from h1, h2, h3]

/-- A term with real values is given by its digits. -/
theorem inR_of_app (h : ∀ v, v ∈ Rl V → x v ∈ Rl V) (h' : InN Γ fun w => app (x (evn w)) (tg (odd w))) : InR Γ x := by
  refine ⟨fun _ hv => ⟨_, h _ hv, rfl⟩, (hΓ.allN (P := fun w k => app (odd w) k = app (x (evn w)) k) ?_).congr fun w hw =>
    ⟨fun h1 k _ => by rw [show odd w = _ from h1], fun h1 => Rl_ext (odd_mem hw) (h _ (evn_mem hw)) h1⟩⟩
  refine hΓ.eqN (hΓ.inN_app (hΓ.inR_ct (.odd (.evn .id))) (hΓ.inN_tg (hΓ.inR_ct (.odd .id)))) ?_
  refine (hΓ.inT_comp_ct h' ((CtT.evn (.evn .id)).jn (.odd .id))).congr fun w hw => ?_
  rw [evn_jn (evn_mem (evn_mem hw)) (odd_mem hw), odd_jn (evn_mem (evn_mem hw)) (odd_mem hw)]

/-- Substitution of a real term in a term. -/
theorem inT_comp (hx : InT Γ c x) (ht : InR Γ t) : InT Γ c fun v => x (t v) :=
  ⟨fun _ hv => hx.1 _ (ht.mem hv), hΓ.rel₂ (R := fun a b => c b = x a) hx.2 (hΓ.inT_comp_ct ht (.evn .id)) (hΓ.inR_ct (.odd .id))⟩

theorem inR_id : InR Γ fun v => v := hΓ.inR_ct .id

theorem inR_const {a : V} (ha : a ∈ Rl V) : InR Γ fun _ => a := hΓ.inR_ct (.const ha)

theorem inR_evn (hx : InR Γ x) : InR Γ fun v => evn (x v) := hΓ.inT_comp (hΓ.inR_ct (.evn .id)) hx

theorem inR_odd (hx : InR Γ x) : InR Γ fun v => odd (x v) := hΓ.inT_comp (hΓ.inR_ct (.odd .id)) hx

theorem eqR (hx : InR Γ x) (hy : InR Γ y) : InP Γ fun v => x v = y v := (hΓ.rel₂ (R := fun a b => b = a) (hΓ.inR_id).2 hx hy).congr fun _ _ => eq_comm

theorem inR_jn (hx : InR Γ x) (hy : InR Γ y) : InR Γ fun v => jn (x v) (y v) :=
  hΓ.inT_map₂ (F := jn) (c₁ := fun b => b) (c₂ := fun b => b) ((hΓ.inR_id).congr fun _ hv => jn_evn_odd hv) hx hy

theorem inR_cstR (hx : InN Γ x) : InR Γ fun v => cstR (x v) :=
  hΓ.inR_of_app (fun _ hv => cstR_mem (hx.mem hv)) ((hΓ.inT_comp hx (hΓ.inR_ct (.evn .id))).congr fun _ hw => app_cstR (tg_mem (odd_mem hw)))

theorem inR_mk (hx : InN Γ x) (hy : InR Γ y) : InR Γ fun v => SetModel.mk (x v) (y v) := hΓ.inR_jn (hΓ.inR_cstR hx) hy

/-- Evaluation of codes of functions. -/
theorem inR_cf (hx : InR Γ x) (hy : InR Γ y) : InR Γ fun v => cf (x v) (y v) := by
  refine hΓ.inT_map₂ (F := cf) (c₁ := fun b => b) (c₂ := fun b => b) (hΓ.inR_of_app (fun _ hv => cf_mem (evn_mem hv) (odd_mem hv)) ?_) hx hy
  have h1 : ∀ {t : V → V}, CtT t → InR Γ t := hΓ.inR_ct
  refine InT.congr ?_ fun _ hw => app_cf (tg_mem (odd_mem hw))
  have hk : InN Γ fun w => tg (odd w) := hΓ.inN_tg (h1 (.odd .id))
  have h2 : InN Γ fun w => dcd (evn (evn w)) (odd (evn w)) (tg (odd w)) := by
    refine hΓ.inN_lst (f := fun w n => app (evn (evn w)) (pr (tg (odd w)) (encn (odd (evn w)) n))) ?_
    exact hΓ.inN_app (h1 (.evn (.evn (.evn .id)))) (hΓ.mapN₂ (F := pr) (hΓ.inN_tg (h1 (.odd (.evn .id)))) (hΓ.inN_encn (h1 (.odd (.evn (.evn .id)))) hk) fun _ _ => pr_mem)
  exact hΓ.mapN (F := sUnion) (hΓ.inN_app (h1 (.evn (.evn .id))) (hΓ.mapN₂ (F := pr) hk (hΓ.inN_encn (h1 (.odd (.evn .id))) h2) fun _ _ => pr_mem)) fun _ => sUnion_mem_omega

/-- The rows of a real. -/
theorem inR_row (hx : InN Γ x) (hy : InR Γ y) : InR Γ fun v => row (x v) (y v) := by
  refine hΓ.inT_map₂ (F := row) (c₁ := tg) (c₂ := fun b => b) (hΓ.inR_of_app (fun _ hv => row_mem (odd_mem hv) (tg_mem (evn_mem hv))) ?_) hx hy
  have h1 : ∀ {t : V → V}, CtT t → InR Γ t := hΓ.inR_ct
  refine InT.congr (hΓ.inN_app (h1 (.odd (.evn .id))) (hΓ.mapN (F := sUnion) (hΓ.mapN₂ (F := pr) (hΓ.inN_tg (h1 (.evn (.evn .id)))) (hΓ.inN_tg (h1 (.odd .id)))
    fun _ _ => pr_mem) fun _ => sUnion_mem_omega)) fun w hw => ?_
  have h2 := tg_mem (evn_mem (evn_mem hw))
  have h3 := tg_mem (odd_mem hw)
  rcases omega_cases (pr_mem h2 h3) with h | ⟨k, hk, h⟩
  · exact (pr_ne h2 h3 h).elim
  · rw [h, sUnion_succ (isOrd_of_mem_omega hk).1]; exact app_row h2 h3 hk h.symm

theorem inN_dcd (hx : InR Γ x) (hy : InR Γ y) {z : V → V} (hz : InN Γ z) : InN Γ fun v => dcd (x v) (y v) (z v) := by
  have h1 : ∀ {t : V → V}, CtT t → InR Γ t := hΓ.inR_ct
  refine hΓ.inN_lst (f := fun v n => app (x v) (pr (z v) (encn (y v) n))) (hΓ.inN_app (hΓ.inT_comp hx (h1 (.evn .id))) (hΓ.mapN₂ (F := pr) (hΓ.inT_comp hz (h1 (.evn .id)))
    (hΓ.inN_encn (hΓ.inT_comp hy (h1 (.evn .id))) (hΓ.inN_tg (h1 (.odd .id)))) fun _ _ => pr_mem))

theorem inN_succ (hx : InN Γ x) : InN Γ fun v => succ (x v) := hΓ.mapN (F := succ) hx fun _ => succ_mem_omega

theorem inN_dbl (hx : InN Γ x) : InN Γ fun v => dbl (x v) := hΓ.mapN (F := dbl) hx fun _ => dbl_mem

theorem inN_sUnion (hx : InN Γ x) : InN Γ fun v => sUnion (x v) := hΓ.mapN (F := sUnion) hx fun _ => sUnion_mem_omega

theorem inN_pr (hx : InN Γ x) (hy : InN Γ y) : InN Γ fun v => pr (x v) (y v) := hΓ.mapN₂ (F := pr) hx hy fun _ _ => pr_mem

theorem subsetN (hx : InN Γ x) (hy : InN Γ y) : InP Γ fun v => x v ⊆ y v := hΓ.relN₂ (R := fun k m => k ⊆ m) hx hy

theorem mem (hA : A ∈ Γ) (hx : InR Γ x) : InP Γ fun v => x v ∈ A := hΓ.comp (.of_mem hA) hx

/-- A statement without the variable. -/
theorem const (p : Prop) : InP Γ fun _ => p := by
  by_cases h : p
  · exact (hΓ.eqR hΓ.inR_id hΓ.inR_id).congr fun _ _ => iff_of_true h rfl
  · exact (hΓ.neN (hΓ.inN_const empty_mem_omega) (hΓ.inN_const empty_mem_omega)).congr fun _ _ => iff_of_false h fun h1 => h1 rfl

omit hΓ in
/-- A universal quantifier over the reals, for a pointclass that is closed under it. -/
theorem all_of (ha : ∀ A, A ∈ Γ → sep (Rl V) (fun x => ∀ y, y ∈ Rl V → jn x y ∈ A) ∈ Γ) {P : V → V → Prop} (h : InP Γ fun w => P (evn w) (odd w)) :
    InP Γ fun v => ∀ y, y ∈ Rl V → P v y := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨_, ha A hA, fun v hv => ?_⟩
  rw [mem_sep, and_iff_right hv]
  exact forall_congr' fun y => imp_congr_right fun hy => by rw [h _ (jn_mem hv hy)]; beta_reduce; rw [evn_jn hv hy, odd_jn hv hy]

end IsPtCl

/-! ### Pointclasses that are closed under complements -/

namespace IsSdPtCl

variable {Γ X : V} (hΓ : IsSdPtCl Γ) {P Q : V → Prop} {c : V → V}
include hΓ

theorem not (h : InP Γ P) : InP Γ fun v => ¬ P v :=
  let ⟨A, hA, h⟩ := h; ⟨_, hΓ.compl A hA, fun v hv => by rw [mem_sdiff, and_iff_right hv, h v hv]⟩

theorem imp (h : InP Γ P) (h' : InP Γ Q) : InP Γ fun v => P v → Q v := (hΓ.or (hΓ.not h) h').congr fun _ _ => imp_iff_not_or

theorem iff (h : InP Γ P) (h' : InP Γ Q) : InP Γ fun v => P v ↔ Q v := (hΓ.and (hΓ.imp h h') (hΓ.imp h' h)).congr fun _ _ => iff_iff_implies_and_implies

theorem all' {P : V → V → Prop} (h : InP Γ fun w => P (evn w) (odd w)) : InP Γ fun v => ∀ y, y ∈ Rl V → P v y :=
  (hΓ.not (hΓ.ex' (P := fun v y => ¬ P v y) (hΓ.not h))).congr fun _ _ => by simp

/-- A universal quantifier over the objects that have codes for the map `c`. -/
theorem allT {P : V → V → Prop} (hc : ∀ s, s ∈ X ↔ ∃ b, b ∈ Rl V ∧ c b = s) (h : InP Γ fun w => P (evn w) (c (odd w))) : InP Γ fun v => ∀ s, s ∈ X → P v s :=
  (hΓ.not (hΓ.exT (P := fun v s => ¬ P v s) hc (hΓ.not h))).congr fun _ _ => by simp

end IsSdPtCl

section Tactic

/-! ### The tactic for properties of reals -/

/-- Finds in the context that `Γ` is a pointclass that is closed under complements. Other modules add rules. -/
syntax "sdptcl" : tactic

macro_rules | `(tactic| sdptcl) => `(tactic| assumption)

/-- Finds in the context that `Γ` is a pointclass. -/
macro "ptcl" : tactic => `(tactic| first | assumption | exact IsSdPtCl.toIsPtCl (by sdptcl))

/-- The extensible list of rules of `prove_inp`. -/
syntax "inp_step" : tactic

/-- Proves goals `InP Γ P` and `InT Γ c x`: that a set in the pointclass `Γ` gives the property `P` of reals or the graph of the term `x`. The assumptions on `Γ`, on the sets that occur, and on the
terms that occur are taken from the context. -/
macro "prove_inp" : tactic =>
  `(tactic| first | ((repeat' inp_step); done) | fail "prove_inp: some goals are left; run `repeat' inp_step` to see them")

macro_rules | `(tactic| inp_step) => `(tactic| apply_assumption -exfalso -symm)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inT_comp (by ptcl) (by assumption) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.comp (by ptcl) (by assumption) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsSdPtCl.not (by sdptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsPtCl.eqR (by ptcl) ?_ ?_) <;> prove_inp)
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsPtCl.eqN (by ptcl) ?_ ?_) <;> prove_inp)
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsPtCl.neN (by ptcl) ?_ ?_) <;> prove_inp)
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsPtCl.memN (by ptcl) ?_ ?_) <;> prove_inp)
macro_rules | `(tactic| inp_step) => `(tactic| (with_reducible refine IsPtCl.subsetN (by ptcl) ?_ ?_) <;> prove_inp)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.mem (by ptcl) (by assumption) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsSdPtCl.imp (by sdptcl) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsSdPtCl.iff (by sdptcl) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.and (by ptcl) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.or (by ptcl) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.ex' (by ptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.exN (by ptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.all_of (by assumption) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsSdPtCl.all' (by sdptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.allN (by ptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible exact IsPtCl.const (by ptcl) _)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inR_evn (by ptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inR_odd (by ptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inR_jn (by ptcl) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inR_cstR (by ptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inR_mk (by ptcl) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inR_cf (by ptcl) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inR_row (by ptcl) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inN_app (by ptcl) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inN_tg (by ptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inN_encn (by ptcl) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inN_dcd (by ptcl) ?_ ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inN_succ (by ptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inN_dbl (by ptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inN_sUnion (by ptcl) ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible refine IsPtCl.inN_pr (by ptcl) ?_ ?_)
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible exact IsPtCl.inR_id (by ptcl))
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible exact IsPtCl.inR_const (by ptcl) (by assumption))
macro_rules | `(tactic| inp_step) => `(tactic| with_reducible exact IsPtCl.inN_const (by ptcl) (by first | assumption | exact empty_mem_omega | exact num_mem_omega _))
macro_rules | `(tactic| inp_step) => `(tactic| assumption)

end Tactic

/-! ### Universal sets -/

namespace IsPtCl

variable {Γ : V} (hΓ : IsPtCl Γ)
include hΓ

/-- **The graph of the evaluation of codes of functions is in every pointclass.** -/
theorem graph_cf : sep (Rl V) (fun w => odd w = cf (evn (evn w)) (odd (evn w))) ∈ Γ :=
  InP.sep_mem (P := fun w => odd w = cf (evn (evn w)) (odd (evn w))) hΓ (by prove_inp)

/-- Properties of reals that are given by sets in `Γ` for each number `k` are given uniformly in `k`. -/
theorem of_forall_num {P : V → V → Prop} (h : ∀ k, k ∈ (omega : V) → InP Γ fun v => P v k) (hP : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) :
    InP Γ fun w => P (evn w) (tg (odd w)) := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hP hf hg
  have h1 : ∀ k, k ∈ (omega : V) → app (lam omega fun k => sep (Rl V) fun w => tg (odd w) = k ∧ P (evn w) k) k = sep (Rl V) fun w => tg (odd w) = k ∧ P (evn w) k := fun k hk => app_lam hk
  refine ⟨_, hΓ.union (lam omega fun k => sep (Rl V) fun w => tg (odd w) = k ∧ P (evn w) k) fun k hk => ?_, fun w hw => ?_⟩
  · rw [h1 k hk]
    have h2 := h k hk
    exact InP.sep_mem hΓ (hΓ.and (by prove_inp) (hΓ.comp h2 (by prove_inp)))
  · rw [mem_bigU]
    constructor
    · rintro ⟨k, hk, h2⟩
      rw [h1 k hk, mem_sep] at h2
      obtain ⟨-, rfl, h2⟩ := h2; exact h2
    · intro h2
      have hk := tg_mem (odd_mem hw)
      exact ⟨_, hk, by rw [h1 _ hk, mem_sep]; exact ⟨hw, rfl, h2⟩⟩

section Un

variable {A C : V → V}

/-- **The universal sets are in the pointclass, uniformly in the predicates.** The sets `A a` and `C a` of reals are given by sets in `Γ`, uniformly in the real `a`. -/
theorem mem_Un (hA : InP Γ fun w => odd w ∈ A (evn w)) (hC : InP Γ fun w => odd w ∈ C (evn w)) (hAR : ∀ a, a ∈ Rl V → A a ⊆ Rl V)
    (hAd : DT fun c : Fin 1 → V => A (c 0) := by prove_def) (hCd : DT fun c : Fin 1 → V => C (c 0) := by prove_def) : InP Γ fun w => odd w ∈ Un (A (evn w)) (C (evn w)) := by
  have hAd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => A (f c) := fun hf => hAd.subst (t := fun _ => _) fun _ => hf
  have hCd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => C (f c) := fun hf => hCd.subst (t := fun _ => _) fun _ => hf
  have hA' : ∀ {a x : V → V}, InR Γ a → InR Γ x → InP Γ fun v => x v ∈ A (a v) := fun ha hx => hΓ.rel₂ (R := fun a x => x ∈ A a) hA ha hx
  have hC' : ∀ {a x : V → V}, InR Γ a → InR Γ x → InP Γ fun v => x v ∈ C (a v) := fun ha hx => hΓ.rel₂ (R := fun a x => x ∈ C a) hC ha hx
  have key : ∀ k, k ∈ (omega : V) → InP Γ fun w => odd w ∈ Us (A (evn w)) (C (evn w)) k := fun k hk => by
    refine omega_induction (P := fun k => InP Γ fun w => odd w ∈ Us (A (evn w)) (C (evn w)) k) (by unfold InP; prove_def)
      ((hΓ.const False).congr fun w _ => by rw [Us_empty]; exact iff_of_false (notMem_empty _) id) (fun k hk ih => ?_) hk
    have hX : ∀ {a x : V → V}, InR Γ a → InR Γ x → InP Γ fun v => x v ∈ Us (A (a v)) (C (a v)) k := fun ha hx => hΓ.rel₂ (R := fun a x => x ∈ Us (A a) (C a) k) ih ha hx
    refine InP.congr (P := fun w => (tg (evn (odd w)) = num 0 ∧ ∃ y, y ∈ Rl V ∧ jn (cf (odd (evn (odd w))) y) (odd (odd w)) ∈ Us (A (evn w)) (C (evn w)) k) ∨
      (tg (evn (odd w)) = num 1 ∧ ∃ z, z ∈ Rl V ∧ z ∈ A (evn w) ∧ jn (cf (odd (evn (odd w))) (SetModel.mk (num 2) (jn (evn (odd w)) z))) (odd (odd w)) ∈ Us (A (evn w)) (C (evn w)) k) ∨
      (tg (evn (odd w)) = num 2 ∧ odd (odd (evn (odd w))) ∈ C (evn w) ∧ jn (evn (odd (evn (odd w)))) (odd (odd w)) ∈ Us (A (evn w)) (C (evn w)) k) ∨
      (tg (evn (odd w)) = num 3 ∧ ((evn (odd (evn (odd w))) ∈ A (evn w) ∧ odd (odd w) = evn (odd (odd (evn (odd w))))) ∨
        jn (odd (odd (odd (evn (odd w))))) (odd (odd w)) ∈ Us (A (evn w)) (C (evn w)) k)) ∨
      (tg (evn (odd w)) = num 4 ∧ jn (cf (odd (evn (odd w))) (evn (odd w))) (odd (odd w)) ∈ Us (A (evn w)) (C (evn w)) k)) ?_ fun w hw => ?_
    · prove_inp
    · rw [Us_succ _ _ hk, mem_St, and_iff_right (odd_mem hw), StC]
      refine or_congr Iff.rfl (or_congr (and_congr_right fun _ => exists_congr fun z => ?_) Iff.rfl)
      rw [← and_assoc, and_iff_right_of_imp (hAR _ (evn_mem hw) z)]
  exact (hΓ.exN (P := fun w k => odd w ∈ Us (A (evn w)) (C (evn w)) k) (hΓ.of_forall_num key)).congr fun w _ => mem_Un'

/-- The relation `p ∈ Uc (A a) (C a) e` between reals `a`, `e`, `p`. -/
theorem mem_Uc (hA : InP Γ fun w => odd w ∈ A (evn w)) (hC : InP Γ fun w => odd w ∈ C (evn w)) (hAR : ∀ a, a ∈ Rl V → A a ⊆ Rl V)
    {a e p : V → V} (ha : InR Γ a) (he : InR Γ e) (hp : InR Γ p)
    (hAd : DT fun c : Fin 1 → V => A (c 0) := by prove_def) (hCd : DT fun c : Fin 1 → V => C (c 0) := by prove_def) : InP Γ fun v => p v ∈ Uc (A (a v)) (C (a v)) (e v) := by
  have hU : InP Γ fun w => odd w ∈ Un (A (evn w)) (C (evn w)) := hΓ.mem_Un (A := A) (C := C) hA hC hAR hAd hCd
  have h := hΓ.rel₂ (c₁ := fun b => b) (c₂ := fun b => b) (R := fun a x => x ∈ Un (A a) (C a)) hU ha (hΓ.inR_jn he hp)
  refine h.congr fun v hv => ?_
  rw [SetModel.mem_Uc, and_iff_right (hp.mem hv)]

end Un

/-- **The universal sets for sections of sets in the pointclass.** If `A` and `C` are in `Γ`, the relation `w ∈ Un A_a C_a` between reals `a` and `w` is in `Γ`, where `A_a` is the section of `A` at
`a`. -/
theorem Uc_mem {A C : V} (hA : A ∈ Γ) (hC : C ∈ Γ) :
    sep (Rl V) (fun w => odd w ∈ Un (sep (Rl V) fun b => jn (evn w) b ∈ A) (sep (Rl V) fun b => jn (evn w) b ∈ C)) ∈ Γ := by
  refine InP.sep_mem hΓ (hΓ.mem_Un (A := fun a => sep (Rl V) fun b => jn a b ∈ A) (C := fun a => sep (Rl V) fun b => jn a b ∈ C) ?_ ?_ fun _ _ _ h => ((mem_sep).1 h).1)
  · exact InP.congr (P := fun w => jn (evn w) (odd w) ∈ A) (by prove_inp) fun w hw => (mem_sep).trans (and_iff_right (odd_mem hw))
  · exact InP.congr (P := fun w => jn (evn w) (odd w) ∈ C) (by prove_inp) fun w hw => (mem_sep).trans (and_iff_right (odd_mem hw))

end IsPtCl

/-! ### Norms in a pointclass -/

/-- The set of the reals that code a pair of elements of `X` with the same value of `π`. -/
noncomputable def pwE (X π : V) : V := sep (Rl V) fun w => evn w ∈ X ∧ odd w ∈ X ∧ app π (evn w) = app π (odd w)

@[defn] protected theorem DT.pwE {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => pwE (f c) (g c) := by unfold SetModel.pwE; prove_def

/-- The set of the reals that code a pair of an element `x` of `X` and a real `y` that is outside of `X` or has a larger value of `π`. -/
noncomputable def pwL (X π : V) : V := sep (Rl V) fun w => evn w ∈ X ∧ (odd w ∉ X ∨ app π (evn w) ∈ app π (odd w))

@[defn] protected theorem DT.pwL {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => pwL (f c) (g c) := by unfold SetModel.pwL; prove_def

/-- The set of the reals that code a pair of an element `x` of `X` and a real `y` that is outside of `X` or has a value of `π` that is not smaller. -/
noncomputable def pwW (X π : V) : V := sep (Rl V) fun w => evn w ∈ X ∧ (odd w ∉ X ∨ app π (evn w) ⊆ app π (odd w))

@[defn] protected theorem DT.pwW {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => pwW (f c) (g c) := by unfold SetModel.pwW; prove_def

/-- The function `π` maps the set `X` of reals onto the ordinal `l`, and its prewellorder is in the pointclass `Γ`: the set `X`, the equivalence relation on `X`, and the strict relation between
elements of `X` and reals, where the reals outside of `X` are above the elements of `X`. -/
structure IsNmIn (Γ X π l : V) : Prop where
  nm : IsNm X π l
  dom : X ∈ Γ
  eqv : pwE X π ∈ Γ
  lt : pwL X π ∈ Γ

theorem isNmIn_iff {Γ X π l : V} : IsNmIn Γ X π l ↔ IsNm X π l ∧ X ∈ Γ ∧ pwE X π ∈ Γ ∧ pwL X π ∈ Γ := ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

@[defn] protected theorem DP.isNmIn {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => IsNmIn (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by simp only [isNmIn_iff]; prove_def

section Norm

variable {Γ X π l Z B : V} {x y e p : V → V}

/-- The three conditions on the prewellorder follow from the ones on its two relations between elements of `X` and reals. -/
theorem IsNmIn.of_le_lt (hΓ : IsPtCl Γ) (h : IsNm X π l) (hX : X ⊆ Rl V) (h1 : pwW X π ∈ Γ) (h2 : pwL X π ∈ Γ) : IsNmIn Γ X π l := by
  have hm : ∀ {a b}, a ∈ Rl V → b ∈ Rl V → (jn a b ∈ pwW X π ↔ a ∈ X ∧ (b ∉ X ∨ app π a ⊆ app π b)) := fun ha hb => by
    rw [pwW, mem_sep, and_iff_right (jn_mem ha hb), evn_jn ha hb, odd_jn ha hb]
  refine ⟨h, InP.mem hΓ (InP.congr (P := fun v => jn v v ∈ pwW X π) (by prove_inp) fun v hv => ?_) hX,
    InP.sep_mem hΓ (InP.congr (P := fun w => jn (evn w) (odd w) ∈ pwW X π ∧ jn (odd w) (evn w) ∈ pwW X π) (by prove_inp) fun w hw => ?_), h2⟩
  · rw [hm hv hv]; exact ⟨fun h => ⟨h, .inr (Subset.refl _)⟩, And.left⟩
  · rw [hm (evn_mem hw) (odd_mem hw), hm (odd_mem hw) (evn_mem hw)]
    constructor
    · rintro ⟨h3, h4, h5⟩; exact ⟨⟨h3, .inr (h5 ▸ Subset.refl _)⟩, h4, .inr (h5 ▸ Subset.refl _)⟩
    · rintro ⟨⟨h3, h4⟩, h5, h6⟩
      exact ⟨h3, h5, Subset.antisymm (h4.resolve_left (not_not.2 h5)) (h6.resolve_left (not_not.2 h3))⟩

namespace IsNmIn

variable (h : IsNmIn Γ X π l) (hΓ : IsPtCl Γ)
include h hΓ

theorem sub : X ⊆ Rl V := hΓ.sub X h.dom

/-- Equality of the values of two elements of `X`. -/
theorem eq_rel (hx : InR Γ x) (hy : InR Γ y) : InP Γ fun v => x v ∈ X ∧ y v ∈ X ∧ app π (x v) = app π (y v) :=
  (hΓ.mem h.eqv (hΓ.inR_jn hx hy)).congr fun v hv => by
    rw [pwE, mem_sep, and_iff_right (jn_mem (hx.mem hv) (hy.mem hv)), evn_jn (hx.mem hv) (hy.mem hv), odd_jn (hx.mem hv) (hy.mem hv)]

/-- The strict relation between an element of `X` and a real. -/
theorem lt_rel (hx : InR Γ x) (hy : InR Γ y) : InP Γ fun v => x v ∈ X ∧ (y v ∉ X ∨ app π (x v) ∈ app π (y v)) :=
  (hΓ.mem h.lt (hΓ.inR_jn hx hy)).congr fun v hv => by
    rw [pwL, mem_sep, and_iff_right (jn_mem (hx.mem hv) (hy.mem hv)), evn_jn (hx.mem hv) (hy.mem hv), odd_jn (hx.mem hv) (hy.mem hv)]

/-- **The universal set relative to the predicates of `π` at an element of `X`**, uniformly in all arguments. -/
theorem mem_Uc {q : V → V} (hq : InR Γ q) (hp : InR Γ p) (he : InR Γ e) : InP Γ fun v => q v ∈ X ∧ p v ∈ Uc (fib X π (app π (q v))) (abv X π (app π (q v))) (e v) := by
  -- the predicates at `a`, where the condition `a ∈ X` is added
  let A : V → V := fun a => sep X fun b => a ∈ X ∧ app π b = app π a
  let C : V → V := fun a => sep (Rl V) fun b => a ∈ X ∧ (b ∉ X ∨ app π a ∈ app π b)
  have hX := h.dom
  have hA : InP Γ fun w => odd w ∈ A (evn w) := (h.eq_rel hΓ (x := evn) (y := odd) (by prove_inp) (by prove_inp)).congr fun w _ => by
    rw [mem_sep]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩
  have hC : InP Γ fun w => odd w ∈ C (evn w) := (h.lt_rel hΓ (x := evn) (y := odd) (by prove_inp) (by prove_inp)).congr fun w hw => by
    rw [mem_sep]; exact and_iff_right (odd_mem hw)
  have h1 := hΓ.mem_Uc (a := q) hA hC (fun _ _ b hb => h.sub hΓ b ((mem_sep).1 hb).1) hq he hp
  refine (hΓ.and (P := fun v => q v ∈ X) (by prove_inp) h1).congr fun v hv => and_congr_right fun h2 => ?_
  rw [show fib X π (app π (q v)) = A (q v) from SetModel.ext fun b => by rw [mem_fib, mem_sep, and_iff_right h2],
    show abv X π (app π (q v)) = C (q v) from SetModel.ext fun b => by rw [mem_abv, mem_sep, and_iff_right h2]]

/-- **The sets that the coding lemma gives, uniformly in the code**: the relation `p ∈ cdS X π e` between reals. -/
theorem mem_cdS (hp : InR Γ p) (he : InR Γ e) : InP Γ fun v => p v ∈ cdS X π (e v) :=
  (h.mem_Uc hΓ (hΓ.inR_evn hp) hp he).congr fun v hv => by rw [SetModel.mem_cdS, and_iff_right (hp.mem hv)]

/-- **The subsets of the length of the norm that the coding lemma gives, uniformly in the code.** -/
theorem mem_cds (hp : InR Γ p) (he : InR Γ e) : InP Γ fun v => p v ∈ X ∧ app π (p v) ∈ cds l π (e v) := by
  have h1 := h.mem_Uc hΓ (q := fun w => p (evn w)) (p := odd) (e := fun w => e (evn w)) (hΓ.inT_comp hp (by prove_inp)) (by prove_inp) (hΓ.inT_comp he (by prove_inp))
  refine (hΓ.ex' (P := fun v q => p v ∈ X ∧ q ∈ Uc (fib X π (app π (p v))) (abv X π (app π (p v))) (e v)) h1).congr fun v hv => ?_
  constructor
  · rintro ⟨h2, h3⟩
    obtain ⟨-, q, hq⟩ := (SetModel.mem_cds h.nm.2.1).1 h3
    exact ⟨q, (SetModel.mem_Uc.1 hq).1, h2, hq⟩
  · rintro ⟨q, -, h2, h3⟩; exact ⟨h2, (SetModel.mem_cds h.nm.2.1).2 ⟨h.nm.2.1.app_mem h2, q, h3⟩⟩

/-- **The complexity of the coding lemma.** The set `cdS X π e` is in each pointclass that contains the prewellorder of `π`. -/
theorem cdS_mem {e : V} (he : e ∈ Rl V) : cdS X π e ∈ Γ := (h.mem_cdS hΓ (p := fun v => v) (e := fun _ => e) (by prove_inp) (by prove_inp)).mem hΓ fun _ hp => (SetModel.mem_cdS.1 hp).1

end IsNmIn

/-- **The complexity of the coding lemma**, for a function `π` on a set `X` of reals. -/
theorem IsPtCl.coding_set (hΓ : IsPtCl Γ) (h : IsNm X π l) (hX : X ∈ Γ) (h1 : pwE X π ∈ Γ) (h2 : pwL X π ∈ Γ) {e : V} (he : e ∈ Rl V) : cdS X π e ∈ Γ :=
  IsNmIn.cdS_mem ⟨h, hX, h1, h2⟩ hΓ he

/-- **The coding lemma with a set in a pointclass** that contains the prewellorder: every set `Z` of pairs of reals has a subset in `Γ` that meets the same sections of `π`. -/
theorem AD.exists_subset_mem (hAD : AD V) (hΓ : IsPtCl Γ) (h : IsNmIn Γ X π l) (hZ : Z ⊆ Rl V) :
    ∃ Z', Z' ∈ Γ ∧ Z' ⊆ Z ∧ (∀ q, q ∈ Z' → evn q ∈ X) ∧ ∀ p, p ∈ Z → evn p ∈ X → ∃ q, q ∈ Z' ∧ app π (evn q) = app π (evn p) := by
  obtain ⟨e, he, h1, h2⟩ := hAD.coding_set (h.sub hΓ) h.nm.1 h.nm.2.1 hZ
  exact ⟨_, h.cdS_mem hΓ he, h1, fun q hq => (SetModel.mem_cdS.1 hq).2.1, h2⟩

/-- A norm on all reals whose prewellorder is in a pointclass that is closed under complements. -/
theorem IsSdPtCl.isNmIn (hΓ : IsSdPtCl Γ) (h : IsNm (Rl V) π l) (h1 : nmR π ∈ Γ) : IsNmIn Γ (Rl V) π l := by
  have hle : ∀ {x y : V → V}, InR Γ x → InR Γ y → InP Γ fun v => app π (x v) ⊆ app π (y v) := fun {x y} hx hy =>
    (hΓ.mem h1 (hΓ.inR_jn hx hy)).congr fun v hv => (jn_mem_nmR (hx.mem hv) (hy.mem hv)).symm
  refine .of_le_lt hΓ.toIsPtCl h (Subset.refl _) (InP.sep_mem hΓ.toIsPtCl ?_) (InP.sep_mem hΓ.toIsPtCl ?_)
  · exact (hle (x := evn) (y := odd) (by prove_inp) (by prove_inp)).congr fun w hw => by
      rw [and_iff_right (evn_mem hw), or_iff_right (not_not.2 (odd_mem hw))]
  · exact (hΓ.not (hle (x := odd) (y := evn) (by prove_inp) (by prove_inp))).congr fun w hw => by
      rw [and_iff_right (evn_mem hw), or_iff_right (not_not.2 (odd_mem hw)), h.mem_iff (evn_mem hw) (odd_mem hw)]

end Norm

/-! ### Real formulas -/

section RealFormulas

variable {Γ E O : V}

/-- A pointclass contains the open sets. -/
theorem IsPtCl.opn (hΓ : IsPtCl Γ) (hO : IsOpenR O) : O ∈ Γ := by
  obtain ⟨r, hr, h⟩ := hO.exists_code
  exact InP.mem hΓ (InP.congr (P := fun v => ∃ m, m ∈ (omega : V) ∧ app r (encn v m) ≠ ∅) (by prove_inp) fun v hv => h v hv) hO.1

/-- **A pointclass that is closed under complements is closed under real formulas.** -/
theorem IsSdPtCl.isRealClass (hΓ : IsSdPtCl Γ) : IsRealClass fun E => E ∈ Γ where
  opn _ hO := hΓ.opn hO
  compl := hΓ.compl
  inter E F hE hF := by
    refine InP.mem hΓ.toIsPtCl (InP.congr (P := fun v => v ∈ E ∧ v ∈ F) (by prove_inp) fun v _ => mem_inter) fun v hv => hΓ.sub E hE v (mem_inter.1 hv).1
  pre E f hE hf := hΓ.pre f E hf hE
  ex := hΓ.ex

/-- A real formula for a set in `Γ` gives a relation in `Γ` between real terms. -/
theorem IsSdPtCl.real (hΓ : IsSdPtCl Γ) (hE : E ∈ Γ) : ∀ {k : ℕ} (φ : RF k) {x : Fin k → V → V}, (∀ i, InR Γ (x i)) → InP Γ fun v => φ.Real E fun i => x i v
  | _, .falsum, _, _ => hΓ.const False
  | _, .mem i, _, hx => hΓ.mem hE (hx i)
  | _, .jn i j k, _, hx => hΓ.and (hΓ.eqR (hΓ.inR_evn (hx i)) (hx j)) (hΓ.eqR (hΓ.inR_odd (hx i)) (hx k))
  | _, .sec i j k, _, hx => hΓ.eqR (hx i) (hΓ.inR_row (hΓ.inN_tg (hx k)) (hx j))
  | _, .val i j k, _, hx => hΓ.eqN (hΓ.inN_app (hx i) (hΓ.inN_tg (hx j))) (hΓ.inN_tg (hx k))
  | _, .suc i j, _, hx => hΓ.eqN (hΓ.inN_tg (hx j)) (hΓ.inN_succ (hΓ.inN_tg (hx i)))
  | _, .imp φ ψ, _, hx => hΓ.imp (hΓ.real hE φ hx) (hΓ.real hE ψ hx)
  | k, .all φ, x, hx => by
    refine hΓ.all' (P := fun v y => φ.Real E (Fin.snoc (fun i => x i v) y)) ((hΓ.real hE φ (x := Fin.snoc (α := fun _ => V → V) (fun i w => x i (evn w)) odd) ?_).congr fun w _ => ?_)
    · refine Fin.lastCases ?_ fun i => ?_
      · rw [Fin.snoc_last]; exact hΓ.inR_odd hΓ.inR_id
      · rw [Fin.snoc_castSucc]; exact hΓ.inT_comp (hx i) (hΓ.inR_evn hΓ.inR_id)
    · exact iff_of_eq (congrArg _ (funext fun i => Fin.lastCases (by simp) (fun i => by simp) i))

/-- A relation that one real formula defines in all models gives a relation in `Γ` between real terms. -/
theorem IsSdPtCl.of_UR (hΓ : IsSdPtCl Γ) (hE : E ∈ Γ) {k : ℕ} {P : ∀ A : ZModel.{u}, A → (Fin k → A) → Prop} (h : UR P) {x : Fin k → V → V} (hx : ∀ i, InR Γ (x i)) :
    InP Γ fun v => P ⟨V⟩ E fun i => x i v :=
  let ⟨φ, h⟩ := h; (hΓ.real hE φ hx).congr fun _ hv => h ⟨V⟩ E _ fun i => (hx i).mem hv

/-- A function with real values whose graph one real formula defines in all models gives real terms from real terms. -/
theorem IsSdPtCl.of_URT (hΓ : IsSdPtCl Γ) (hE : E ∈ Γ) {k : ℕ} {f : ∀ A : ZModel.{u}, A → (Fin k → A) → A} (h : URT f) {x : Fin k → V → V} (hx : ∀ i, InR Γ (x i)) :
    InR Γ fun v => f ⟨V⟩ E fun i => x i v := by
  refine ⟨fun v hv => ⟨_, h.1 ⟨V⟩ E _ fun i => (hx i).mem hv, rfl⟩, ?_⟩
  refine (hΓ.of_UR hE h.2 (x := Fin.snoc (α := fun _ => V → V) (fun i w => x i (evn w)) odd) ?_).congr fun w _ => ?_
  · refine Fin.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last]; exact hΓ.inR_odd hΓ.inR_id
    · rw [Fin.snoc_castSucc]; exact hΓ.inT_comp (hx i) (hΓ.inR_evn hΓ.inR_id)
  · simp [Fin.init_def]

end RealFormulas

end SetModel
