module

public import UltimateL.Basic.Determinacy.LevelWitness

/-!
# Set models with levels

The models of an iteration tree are transitive sets `M` with these properties.

* `IsLvl M Q`: the set `Q ∈ M` is a level of `M`. It is a rank-initial segment of `M` (`IsLvl.eq_inter`), satisfies Zermelo set theory
  (`IsLvl.isZT`), and its satisfaction relation, its rank function and a choice function for it belong to `M`. For `M = V_θ`, the sets `V_η`
  for limit ordinals `η` with `ω < η < θ` are levels. The definition has only bounded quantifiers (`D0.lvD`), and a level `L` of `M` with
  `Q ∈ L` recognizes whether `Q` is a level (`IsLvl.iff_of_mem`).
* `IsMdl M`: `M` is transitive, closed under sequences of length `ω`, and each of its elements belongs to a level.
* `IsMdl.sep_mem`, `IsMdl.exists_fun`: a model contains the sets and the functions that are defined by bounded formulas.
* `SmallCard.isMdl`: `V_θ` is a model for an uncountable regular cardinal `θ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

theorem D0.dp_snoc {k : ℕ} {P : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop} (hP : D0 P) (c : Fin k → V) :
    DP fun d : Fin 1 → V => P ⟨V⟩ (Fin.snoc c (d 0)) := by
  obtain ⟨φ, -, hP⟩ := hP
  refine ((DP.of_formula φ).subst (t := Fin.snoc (fun i _ => c i) fun d => d 0) fun i => ?_).congr fun d => ?_
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using DT.var 0
    · simpa using DT.const (c i)
  · rw [hP]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases (by simp) (fun i => by simp) i

/-- The closure properties of a level `Q`, for `o = ω` and `W = V_ω`. -/
def ClW (o W Q : V) : Prop := (∀ x, x ∈ Q → ∀ y, y ∈ x → y ∈ Q) ∧ W ∈ Q ∧ o ∈ Q ∧ (∀ x, x ∈ Q → ∀ y, y ∈ Q → ∃ z, z ∈ Q ∧ z = upair x y) ∧
  (∀ x, x ∈ Q → ∃ z, z ∈ Q ∧ (∀ y, y ∈ x → ∀ w, w ∈ y → w ∈ z) ∧ ∀ w, w ∈ z → ∃ y, y ∈ x ∧ w ∈ y) ∧
  (∀ x, x ∈ Q → ∃ z, z ∈ Q ∧ (∀ y, y ∈ z → ∀ w, w ∈ y → w ∈ x) ∧ ∀ y, y ∈ Q → (∀ w, w ∈ y → w ∈ x) → y ∈ z) ∧
  ∀ x, x ∈ Q → ∃ t, t ∈ Q ∧ x ∈ t ∧ ∀ y, y ∈ t → ∀ z, z ∈ y → z ∈ t

/-- `Q` contains the sets that are defined over `Q` in its elements; `F` is the set of the finite sequences and `S` the satisfaction relation. -/
def DfW (o W Q F S : V) : Prop := ∀ a, a ∈ Q → ∀ c, c ∈ W → ∀ s, s ∈ F → ∃ z, z ∈ Q ∧ (∀ x, x ∈ z → x ∈ a ∧ ∃ t, t ∈ F ∧ SnocW o t s x ∧ t ∈ app S c) ∧
  ∀ x, x ∈ a → (∃ t, t ∈ F ∧ SnocW o t s x ∧ t ∈ app S c) → x ∈ z

/-- `g` is a choice function on `Q`. -/
def ChW (Q g : V) : Prop := IsFunc g Q Q ∧ ∀ x, x ∈ Q → (∃ y, y ∈ x ∧ y ∈ x) → ∃ y, y ∈ x ∧ y = app g x

/-- `Q` contains the sets of `M` whose rank is smaller than the rank `r x` of an element `x` of `Q`, or equal to it. -/
def FlW (M Q r : V) : Prop := ∀ y, y ∈ M → (∀ z, z ∈ y → z ∈ Q) → (∃ x, x ∈ Q ∧ ∀ z, z ∈ y → app r z ∈ app r x) → y ∈ Q

/-- The sets `F`, `S`, `g`, `r` are the finite sequences, the satisfaction relation, a choice function and the rank function of the level `Q`
of `M`. -/
def LvW (n₀ n₁ n₂ n₃ o W M Q F S g r : V) : Prop := NumW n₀ n₁ n₂ n₃ ∧ SeqW o Q F ∧ SatW n₀ n₁ n₂ n₃ o W Q F S ∧ RkW Q r ∧
  (∀ x, x ∈ Q → ∃ y, y ∈ Q ∧ y = app r x) ∧ ClW o W Q ∧ DfW o W Q F S ∧ ChW Q g ∧ FlW M Q r

/-- The definition of levels, for `o = ω` and `W = V_ω`. All quantifiers are bounded. -/
def LvD (o W M Q : V) : Prop := Q ∈ M ∧ ∃ n₀, n₀ ∈ o ∧ ∃ n₁, n₁ ∈ o ∧ ∃ n₂, n₂ ∈ o ∧ ∃ n₃, n₃ ∈ o ∧ ∃ F, F ∈ M ∧ ∃ S, S ∈ M ∧ ∃ g, g ∈ M ∧ ∃ r, r ∈ M ∧
  LvW n₀ n₁ n₂ n₃ o W M Q F S g r

/-- `Q` is a level of `M`. -/
def IsLvl (M Q : V) : Prop := LvD omega (Vs omega) M Q

@[defn] protected theorem DP.isLvl {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsLvl (f c) (g c) := by
  have h1 : ∀ {n : ℕ} {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ : (Fin n → V) → V}, DT f₀ → DT f₁ → DT f₂ → DT f₃ → DT f₄ → DT f₅ → DT f₆ → DT f₇ →
      DT f₈ → DT f₉ → DT f₁₀ → DT f₁₁ → DP fun c => LvW (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) (f₉ c) (f₁₀ c) (f₁₁ c) := by
    intros
    unfold SetModel.LvW NumW SeqW SatW RkW ClW DfW ChW FlW StepW TagW SnocW
    prove_def
  unfold SetModel.IsLvl LvD
  prove_def

theorem isLvl_iff {M Q : V} : IsLvl M Q ↔ Q ∈ M ∧ FinSeq Q ∈ M ∧ lam (Vs omega) (Sat Q) ∈ M ∧ lam Q rk ∈ M ∧ (∀ x, x ∈ Q → rk x ∈ Q) ∧ ClW omega (Vs omega) Q ∧
    DfW omega (Vs omega) Q (FinSeq Q) (lam (Vs omega) (Sat Q)) ∧ (∃ g, g ∈ M ∧ ChW Q g) ∧ FlW M Q (lam Q rk) := by
  constructor
  · rintro ⟨h1, n₀, -, n₁, -, n₂, -, n₃, -, F, hF, S, hS, g, hg, r, hr, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := numW_iff.1 h2
    obtain rfl := seqW_iff.1 h3
    have hT : IsTrans Q := h7.1
    obtain rfl := (satW_iff (hT _ h7.2.2.1 _ empty_mem_omega)).1 h4
    obtain rfl := (rkW_iff hT).1 h5
    refine ⟨h1, hF, hS, hr, fun x hx => ?_, h7, h8, ⟨g, hg, h9⟩, h10⟩
    obtain ⟨y, hy, rfl⟩ := h6 x hx
    rwa [app_lam hx] at hy
  · rintro ⟨h1, hF, hS, hr, h6, h7, h8, ⟨g, hg, h9⟩, h10⟩
    have hT : IsTrans Q := h7.1
    have h0 := empty_mem_omega (V := V)
    have h2 := succ_mem_omega (succ_mem_omega h0)
    exact ⟨h1, _, h0, _, succ_mem_omega h0, _, h2, _, succ_mem_omega h2, _, hF, _, hS, _, hg, _, hr, numW_iff.2 ⟨rfl, rfl, rfl, rfl⟩, seqW_iff.2 rfl,
      (satW_iff (hT _ h7.2.2.1 _ h0)).2 rfl, (rkW_iff hT).2 rfl, fun x hx => ⟨_, h6 x hx, by rw [app_lam hx]⟩, h7, h8, h9, h10⟩

namespace IsLvl

variable {M Q : V} (h : IsLvl M Q)

include h

theorem mem : Q ∈ M := h.1

theorem trans : IsTrans Q := (isLvl_iff.1 h).2.2.2.2.2.1.1

theorem codes : Vs omega ∈ Q := (isLvl_iff.1 h).2.2.2.2.2.1.2.1

theorem nat : omega ∈ Q := (isLvl_iff.1 h).2.2.2.2.2.1.2.2.1

theorem finSeq : FinSeq Q ∈ M := (isLvl_iff.1 h).2.1

theorem sat : lam (Vs omega) (Sat Q) ∈ M := (isLvl_iff.1 h).2.2.1

theorem rank : lam Q rk ∈ M := (isLvl_iff.1 h).2.2.2.1

theorem rk_mem {x : V} (hx : x ∈ Q) : rk x ∈ Q := (isLvl_iff.1 h).2.2.2.2.1 x hx

theorem mem_of_rk {y : V} (hy : y ∈ M) (h1 : y ⊆ Q) {x : V} (hx : x ∈ Q) (h2 : ∀ z, z ∈ y → rk z ∈ rk x) : y ∈ Q :=
  (isLvl_iff.1 h).2.2.2.2.2.2.2.2 y hy h1 ⟨x, hx, fun z hz => by rw [app_lam (h1 z hz), app_lam hx]; exact h2 z hz⟩

theorem full (x : V) (hx : x ∈ Q) (y : V) (hy : y ∈ M) (hyx : y ⊆ x) : y ∈ Q :=
  h.mem_of_rk hy (fun z hz => h.trans x hx z (hyx z hz)) hx fun z hz => SetModel.rk_mem (hyx z hz)

theorem pair (x : V) (hx : x ∈ Q) (y : V) (hy : y ∈ Q) : upair x y ∈ Q := by
  obtain ⟨z, hz, rfl⟩ := (isLvl_iff.1 h).2.2.2.2.2.1.2.2.2.1 x hx y hy; exact hz

theorem union (x : V) (hx : x ∈ Q) : sUnion x ∈ Q := by
  obtain ⟨z, hz, h1, h2⟩ := (isLvl_iff.1 h).2.2.2.2.2.1.2.2.2.2.1 x hx
  rwa [show sUnion x = z from SetModel.ext fun w => ⟨fun hw => let ⟨y, hy, hw⟩ := mem_sUnion.1 hw; h1 y hy w hw, fun hw => mem_sUnion.2 (h2 w hw)⟩]

theorem pow (x : V) (hx : x ∈ Q) : power x ∩ Q ∈ Q := by
  obtain ⟨z, hz, h1, h2⟩ := (isLvl_iff.1 h).2.2.2.2.2.1.2.2.2.2.2.1 x hx
  rwa [show power x ∩ Q = z from SetModel.ext fun w => ⟨fun hw => h2 w (mem_inter.1 hw).2 (mem_power.1 (mem_inter.1 hw).1),
    fun hw => mem_inter.2 ⟨mem_power.2 (h1 w hw), h.trans _ hz _ hw⟩⟩]

theorem tc (x : V) (hx : x ∈ Q) : ∃ t, t ∈ Q ∧ x ∈ t ∧ IsTrans t := (isLvl_iff.1 h).2.2.2.2.2.1.2.2.2.2.2.2 x hx

theorem dfn_mem (a : V) (ha : a ∈ Q) (c : V) (hc : c ∈ Vs (omega : V)) (s : V) (hs : s ∈ FinSeq Q) : sep a (fun x => snoc s x ∈ Sat Q c) ∈ Q := by
  obtain ⟨z, hz, h1, h2⟩ := (isLvl_iff.1 h).2.2.2.2.2.2.1 a ha c hc s hs
  rwa [show sep a (fun x => snoc s x ∈ Sat Q c) = z from SetModel.ext fun x => ?_]
  rw [mem_sep]
  constructor
  · rintro ⟨h3, h4⟩
    exact h2 x h3 ⟨_, snoc_mem_FinSeq hs (h.trans a ha x h3), (snocW_iff hs).2 rfl, by rwa [app_lam hc]⟩
  · intro h3
    obtain ⟨h4, t, -, h5, h6⟩ := h1 x h3
    rw [app_lam hc, (snocW_iff hs).1 h5] at h6
    exact ⟨h4, h6⟩

theorem choice : ∃ g, g ∈ M ∧ IsFunc g Q Q ∧ ∀ x, x ∈ Q → x ≠ ∅ → app g x ∈ x := by
  obtain ⟨g, hg, h1, h2⟩ := (isLvl_iff.1 h).2.2.2.2.2.2.2.1
  refine ⟨g, hg, h1, fun x hx hx0 => ?_⟩
  obtain ⟨y, hy⟩ := nonempty_iff.1 hx0
  obtain ⟨_, h3, rfl⟩ := h2 x hx ⟨y, hy, hy⟩
  exact h3

theorem isZT : IsZT (setSub Q) := by
  have hT := h.trans
  have hext : ∀ {x : setSub Q} {P : V → Prop}, (∀ z, z ∈ (x : V) ↔ P z) → ∀ z : setSub Q, z ∈ x ↔ P z :=
    fun h z => SetModel.coe_mem_coe.symm.trans (h z)
  have hω := h.nat
  refine { ext := fun x y h => Subtype.ext (SetModel.ext fun z => ?_), pair := fun x y => ?_, union := fun x => ?_, power := fun x => ?_,
           infinity := ?_, foundation := fun x h => ?_, sep := fun P hP a => ?_, trans := fun x => ?_ }
  · constructor
    · exact fun hz => SetModel.coe_mem_coe.2 ((h ⟨z, hT _ x.2 z hz⟩).1 (SetModel.coe_mem_coe.1 hz))
    · exact fun hz => SetModel.coe_mem_coe.2 ((h ⟨z, hT _ y.2 z hz⟩).2 (SetModel.coe_mem_coe.1 hz))
  · exact ⟨⟨_, h.pair _ x.2 _ y.2⟩, fun z => (hext (fun z => mem_upair) z).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)⟩
  · refine ⟨⟨_, h.union _ x.2⟩, fun z => (hext (fun z => mem_sUnion) z).trans ?_⟩
    exact ⟨fun ⟨y, hy, hz⟩ => ⟨⟨y, hT _ x.2 y hy⟩, SetModel.coe_mem_coe.1 hy, SetModel.coe_mem_coe.1 hz⟩,
      fun ⟨y, hy, hz⟩ => ⟨y, SetModel.coe_mem_coe.2 hy, SetModel.coe_mem_coe.2 hz⟩⟩
  · refine ⟨⟨_, h.pow _ x.2⟩, fun y => (hext (fun z => mem_inter) y).trans ?_⟩
    rw [mem_power, and_iff_left (show (y : V) ∈ Q from y.2)]
    exact ⟨fun h z hz => SetModel.coe_mem_coe.1 (h z (SetModel.coe_mem_coe.2 hz)),
      fun h z hz => SetModel.coe_mem_coe.2 (h ⟨z, hT _ y.2 z hz⟩ (SetModel.coe_mem_coe.1 hz))⟩
  · refine ⟨⟨_, hω⟩, ⟨⟨∅, hT _ hω _ empty_mem_omega⟩, SetModel.coe_mem_coe.1 empty_mem_omega,
      fun z hz => notMem_empty _ (SetModel.coe_mem_coe.2 hz)⟩, fun x hx => ?_⟩
    have hx' : succ (x : V) ∈ (omega : V) := succ_mem_omega (SetModel.coe_mem_coe.2 hx)
    exact ⟨⟨_, hT _ hω _ hx'⟩, SetModel.coe_mem_coe.1 hx',
      fun z => (hext (fun z => mem_succ) z).trans (or_congr SetModel.coe_mem_coe Subtype.ext_iff.symm)⟩
  · obtain ⟨y, hy⟩ := h
    obtain ⟨z, hz, h⟩ := IsZ.foundation (x : V) ⟨y, SetModel.coe_mem_coe.2 hy⟩
    exact ⟨⟨z, hT _ x.2 z hz⟩, SetModel.coe_mem_coe.1 hz, fun w hw hw' =>
      h w (SetModel.coe_mem_coe.2 hw) (SetModel.coe_mem_coe.2 hw')⟩
  · obtain ⟨n, φ, d, hφ⟩ := hP.exists_formula
    have hd : ∀ x, x ∈ Q → ∀ i, (Fin.append (fun i => (d i : V)) (fun _ => x) : Fin (n + 1) → V) i ∈ Q := fun x hx i => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]; exact (d i).2
      · rw [Fin.append_right]; exact hx
    have h1 : ∀ x : setSub Q, P x ↔ RIn Q φ (Fin.append (fun i => (d i : V)) fun _ => (x : V)) := fun x => by
      rw [hφ fun _ => x, ← rIn_iff]
      refine iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    have h2 : ∀ x, x ∈ Q → (snoc (sq fun i => (d i : V)) x ∈ Sat Q (code φ) ↔ RIn Q φ (Fin.append (fun i => (d i : V)) fun _ => x)) :=
      fun x hx => by
        rw [← sq_mem_Sat φ (hd x hx)]
        refine iff_of_eq (congrArg (· ∈ Sat Q (code φ)) ?_)
        change _ = snoc (sq fun i : Fin n => (Fin.append (fun i => (d i : V)) (fun _ => x) : Fin (n + 1) → V) i.castSucc)
          ((Fin.append (fun i => (d i : V)) (fun _ => x) : Fin (n + 1) → V) (Fin.last n))
        congr 1
        · refine congrArg sq (funext fun i => ?_)
          exact (Fin.append_left (fun i => (d i : V)) (fun _ : Fin 1 => x) i).symm
        · exact (Fin.append_right (fun i => (d i : V)) (fun _ : Fin 1 => x) 0).symm
    refine ⟨⟨_, h.dfn_mem a a.2 _ (code_mem_Vs φ) _ (sq_mem_FinSeq (c := fun i => (d i : V)) fun i => (d i).2)⟩, fun x => (hext (P := fun z => z ∈ (a : V) ∧ snoc (sq fun i => (d i : V)) z ∈ Sat Q (code φ))
        (fun z => mem_sep (P := fun z => snoc (sq fun i => (d i : V)) z ∈ Sat Q (code φ))) x).trans ?_⟩
    rw [h2 x x.2, ← h1 x, SetModel.coe_mem_coe]
  · obtain ⟨t, ht, hx, htr⟩ := h.tc x x.2
    exact ⟨⟨t, ht⟩, SetModel.coe_mem_coe.1 hx, fun y hy z hz => SetModel.coe_mem_coe.1
      (htr y (SetModel.coe_mem_coe.2 hy) z (SetModel.coe_mem_coe.2 hz))⟩

/-- A level contains the sets that are defined in its elements by bounded formulas. -/
theorem sep_mem {k : ℕ} {P : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop} (hP : D0 P) {c : Fin k → V} (hc : ∀ i, c i ∈ Q) {a : V} (ha : a ∈ Q) :
    sep a (fun x => P ⟨V⟩ (Fin.snoc c x)) ∈ Q := by
  have := h.isZT
  have hD := hP.dp_snoc c
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨b, hb⟩ := IsZ.sep (fun x : setSub Q => φ.Realize Empty.elim (Fin.snoc (fun i => ⟨c i, hc i⟩) x : Fin (k + 1) → setSub Q)) (by
    refine (((DP.of_formula φ).subst (t := Fin.snoc (fun i _ => ⟨c i, hc i⟩) fun d => d 0) fun i => ?_).congr fun d => ?_)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using DT.var 0
      · simpa using DT.const _
    · refine iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases (by simp) (fun i => by simp) i) ⟨a, ha⟩
  have hs : ∀ x : setSub Q, (P ⟨V⟩ (Fin.snoc c x) ↔ φ.Realize Empty.elim (Fin.snoc (fun i => ⟨c i, hc i⟩) x : Fin (k + 1) → setSub Q)) := fun x => by
    rw [← (setEmb h.trans).realize_delta0 hφ, hP]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases (by simp) (fun i => by simp) i
  rw [show sep a (fun x => P ⟨V⟩ (Fin.snoc c x)) = b from SetModel.ext fun z => by
    rw [mem_sep hD]
    constructor
    · rintro ⟨h1, h2⟩
      have hz := h.trans _ ha z h1
      exact SetModel.coe_mem_coe.2 ((hb ⟨z, hz⟩).2 ⟨SetModel.coe_mem_coe.1 h1, (hs ⟨z, hz⟩).1 h2⟩)
    · intro h1
      have hz := h.trans _ b.2 z h1
      obtain ⟨h2, h3⟩ := (hb ⟨z, hz⟩).1 (SetModel.coe_mem_coe.1 h1)
      exact ⟨SetModel.coe_mem_coe.2 h2, (hs ⟨z, hz⟩).2 h3⟩]
  exact b.2

theorem empty_mem : (∅ : V) ∈ Q := h.trans _ h.nat _ empty_mem_omega

theorem nat_mem {i : V} (hi : i ∈ (omega : V)) : i ∈ Q := h.trans _ h.nat _ hi

theorem opair_mem {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) : opair x y ∈ Q := h.pair _ (h.pair _ hx _ hx) _ (h.pair _ hx _ hy)

theorem prod_mem {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) : prod x y ∈ Q := by
  have := h.isZT
  have h1 := (setEmb h.trans).map_prod ⟨x, hx⟩ ⟨y, hy⟩
  exact h1 ▸ (prod (⟨x, hx⟩ : setSub Q) ⟨y, hy⟩).2

theorem app_mem {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) : app x y ∈ Q := by
  have := h.isZT
  have h1 := (setEmb h.trans).map_app ⟨x, hx⟩ ⟨y, hy⟩
  exact h1 ▸ (app (⟨x, hx⟩ : setSub Q) ⟨y, hy⟩).2

theorem sdiff_mem {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) : x \ y ∈ Q := by
  have := h.isZT
  have h1 := (setEmb h.trans).map_sdiff ⟨x, hx⟩ ⟨y, hy⟩
  exact h1 ▸ ((⟨x, hx⟩ : setSub Q) \ ⟨y, hy⟩).2

theorem union_mem {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) : x ∪ y ∈ Q := h.union _ (h.pair _ hx _ hy)

/-- An element of `M` whose rank is smaller than the rank of the level `Q` belongs to `Q`. -/
theorem mem_iff_rk (hM : IsTrans M) {y : V} (hy : y ∈ M) : y ∈ Q ↔ rk y ∈ rk Q := by
  refine ⟨SetModel.rk_mem, fun h1 => ?_⟩
  refine mem_induction (P := fun y => y ∈ M → rk y ∈ rk Q → y ∈ Q) (by prove_def) (fun y ih hy h1 => ?_) y hy h1
  obtain ⟨x, hx, h2⟩ := mem_rk.1 h1
  have h3 : ∀ z, z ∈ y → rk z ∈ rk x := fun z hz => by
    rcases mem_succ.1 h2 with h2 | h2
    · exact (isOrd_rk x).1 _ h2 _ (SetModel.rk_mem hz)
    · exact h2 ▸ SetModel.rk_mem hz
  exact h.mem_of_rk hy (fun z hz => ih z hz (hM y hy z hz) ((isOrd_rk Q).1 _ (SetModel.rk_mem hx) _ (h3 z hz))) hx h3

/-- A level is a rank-initial segment of the model. -/
theorem eq_inter (hM : IsTrans M) : Q = Vs (rk Q) ∩ M := SetModel.ext fun y => by
  rw [mem_inter, mem_Vs (isOrd_rk Q)]
  exact ⟨fun hy => ⟨SetModel.rk_mem hy, hM _ h.mem _ hy⟩, fun ⟨h1, h2⟩ => (h.mem_iff_rk hM h2).2 h1⟩

omit h in
/-- Being a level is a property that a level `L` recognizes, also for another set `M` that has the same subsets of the elements of `L`. -/
theorem iff_of_full {M' L : V} (hL : IsLvl M' L) (hM : IsTrans M) (hLM : L ⊆ M) (hfull : ∀ x, x ∈ L → ∀ y, y ∈ M → y ⊆ x → y ∈ L) (hQ : Q ∈ L) :
    IsLvl M Q ↔ IsLvl L Q := by
  constructor
  · intro h
    have hsub : ∀ {x y : V}, x ⊆ y → y ∈ L → x ∈ M → x ∈ L := fun h1 h2 h3 => hfull _ h2 _ h3 h1
    have hF1 : ∀ s, s ∈ FinSeq Q → s ∈ L := fun s hs => by
      obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
      exact hsub hs.1 (hL.prod_mem (hL.nat_mem hk) hQ) (hM _ h.finSeq _ (mem_FinSeq.2 ⟨k, hk, hs⟩))
    have hFL : FinSeq Q ∈ L := hsub (fun s hs => mem_inter.2 ⟨mem_power.2 (let ⟨k, hk, h1⟩ := mem_FinSeq.1 hs; fun p hp => by
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h1.1 p hp)
      exact mem_prod.2 ⟨a, b, isOrd_omega.1 k hk a ha, hb, rfl⟩ : s ⊆ prod omega Q), hF1 s hs⟩) (hL.pow _ (hL.prod_mem hL.nat hQ)) h.finSeq
    obtain ⟨hQM, hF, hS, hr, h1, h2, h3, ⟨g, hg, h4⟩, h5⟩ := isLvl_iff.1 h
    have hMM := hM
    have hSM : ∀ c, c ∈ Vs (omega : V) → Sat Q c ∈ M := fun c hc => by
      have h6 := hM _ hS _ ((mem_lam).2 ⟨c, hc, rfl⟩)
      exact hM _ (hM _ h6 (upair c (Sat Q c)) (by simp [opair])) _ (by simp)
    refine isLvl_iff.2 ⟨hQ, hFL, hsub (y := prod (Vs omega) (power (FinSeq Q) ∩ L)) (fun p hp => ?_) (hL.prod_mem hL.codes (hL.pow _ hFL)) hS,
      hsub (y := prod Q Q) (fun p hp => ?_) (hL.prod_mem hQ hQ) hr, h1, h2, h3, ⟨g, hsub h4.1.1 (hL.prod_mem hQ hQ) hg, h4⟩,
      fun y hy => h5 y (hLM _ hy)⟩
    · obtain ⟨c, hc, rfl⟩ := (mem_lam).1 hp
      exact opair_mem_prod.2 ⟨hc, mem_inter.2 ⟨mem_power.2 (Sat_subset _ _), hsub (Sat_subset _ _) hFL (hSM c hc)⟩⟩
    · obtain ⟨x, hx, rfl⟩ := (mem_lam).1 hp
      exact opair_mem_prod.2 ⟨hx, h1 x hx⟩
  · intro h
    obtain ⟨hQL, hF, hS, hr, h1, h2, h3, ⟨g, hg, h4⟩, h5⟩ := isLvl_iff.1 h
    refine isLvl_iff.2 ⟨hLM _ hQL, hLM _ hF, hLM _ hS, hLM _ hr, h1, h2, h3, ⟨g, hLM _ hg, h4⟩, fun y hy hyQ h6 => h5 y ?_ hyQ h6⟩
    exact hfull _ hQL _ hy hyQ

omit h in
/-- Being a level is a property that levels recognize. -/
theorem iff_of_mem {L : V} (hM : IsTrans M) (hL : IsLvl M L) (hQ : Q ∈ L) : IsLvl M Q ↔ IsLvl L Q := iff_of_full hL hM (hM _ hL.mem) hL.full hQ

end IsLvl

namespace D0

variable {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄)
  (h₅ : Vr f₅) (h₆ : Vr f₆) (h₇ : Vr f₇) (h₈ : Vr f₈) (h₉ : Vr f₉) (h₁₀ : Vr f₁₀) (h₁₁ : Vr f₁₁)

include h₀ in
theorem isTrans : D0 fun A c => ∀ x, x ∈ f₀ A c → ∀ y, y ∈ x → y ∈ f₀ A c :=
  .ball h₀ (.ball ⟨_, fun _ _ => rfl⟩ (.mem ⟨_, fun _ _ => rfl⟩ h₀.init.init))

include h₀ h₁ h₂ in
theorem clW : D0 fun A c => ClW (f₀ A c) (f₁ A c) (f₂ A c) := by
  unfold SetModel.ClW
  refine .and (.isTrans h₂) (.and (.mem h₁ h₂) (.and (.mem h₀ h₂) (.and (.ball h₂ (.ball h₂.init (.bex h₂.init.init
    (.isUpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))) (.and (.ball h₂ (.bex h₂.init ?_)) (.and (.ball h₂ (.bex h₂.init ?_))
    (.ball h₂ (.bex h₂.init (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.isTrans ⟨_, fun _ _ => rfl⟩)))))))))
  · prove_d0
  · refine .and (by prove_d0) (.ball h₂.init.init (.imp (.subset ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))

include h₀ h₁ h₂ h₃ h₄ in
theorem dfW : D0 fun A c => DfW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) := by
  unfold SetModel.DfW
  refine .ball h₂ (.ball h₁.init (.ball h₃.init.init (.bex h₂.init.init.init (.and (.ball ⟨_, fun _ _ => rfl⟩ (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    ?_)) (.ball ⟨_, fun _ _ => rfl⟩ (.imp ?_ (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))))
  all_goals exact .bex h₃.init.init.init.init.init (.and (.snocW h₀.init.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    (.memApp h₄.init.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))

include h₀ h₁ in
theorem chW : D0 fun A c => ChW (f₀ A c) (f₁ A c) := by
  unfold SetModel.ChW
  exact .and (.isFunc h₁ h₀ h₀) (.ball h₀ (.imp (.bex ⟨_, fun _ _ => rfl⟩ (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))
    (.bex ⟨_, fun _ _ => rfl⟩ (.eqApp h₁.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))

include h₀ h₁ h₂ in
theorem flW : D0 fun A c => FlW (f₀ A c) (f₁ A c) (f₂ A c) := by
  unfold SetModel.FlW
  exact .ball h₀ (.imp (.ball ⟨_, fun _ _ => rfl⟩ (.mem ⟨_, fun _ _ => rfl⟩ h₁.init.init)) (.imp (.bex h₁.init (.ball ⟨_, fun _ _ => rfl⟩
    (.appMemApp h₂.init.init.init ⟨_, fun _ _ => rfl⟩ h₂.init.init.init ⟨_, fun _ _ => rfl⟩))) (.mem ⟨_, fun _ _ => rfl⟩ h₁.init)))

include h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ in
theorem lvW : D0 fun A c => LvW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) (f₈ A c) (f₉ A c) (f₁₀ A c) (f₁₁ A c) := by
  unfold SetModel.LvW
  exact .and (.numW h₀ h₁ h₂ h₃) (.and (.seqW h₄ h₇ h₈) (.and (.satW h₀ h₁ h₂ h₃ h₄ h₅ h₇ h₈ h₉) (.and (.rkW h₇ h₁₁)
    (.and (.ball h₇ (.bex h₇.init (.eqApp h₁₁.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))) (.and (.clW h₄ h₅ h₇) (.and (.dfW h₄ h₅ h₇ h₈ h₉)
      (.and (.chW h₇ h₁₀) (.flW h₆ h₇ h₁₁))))))))

include h₀ h₁ h₂ h₃ in
theorem lvD : D0 fun A c => LvD (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) := by
  unfold SetModel.LvD
  exact .and (.mem h₃ h₂) (.bex h₀ (.bex h₀.init (.bex h₀.init.init (.bex h₀.init.init.init (.bex h₂.init.init.init.init (.bex h₂.init.init.init.init.init
    (.bex h₂.init.init.init.init.init.init (.bex h₂.init.init.init.init.init.init.init (.lvW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
      ⟨_, fun _ _ => rfl⟩ h₀.init.init.init.init.init.init.init.init h₁.init.init.init.init.init.init.init.init h₂.init.init.init.init.init.init.init.init
      h₃.init.init.init.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))))))

end D0

/-- `M` is a transitive set, closed under sequences of length `ω`, whose elements belong to its levels. -/
structure IsMdl (M : V) : Prop where
  trans : IsTrans M
  omCl : OmCl M
  lvl : ∀ x, x ∈ M → ∃ Q, IsLvl M Q ∧ x ∈ Q

theorem isMdl_iff {M : V} : IsMdl M ↔ IsTrans M ∧ OmCl M ∧ ∀ x, x ∈ M → ∃ Q, IsLvl M Q ∧ x ∈ Q :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

@[defn] protected theorem DP.isMdl {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsMdl (f c) :=
  (by prove_def : DP fun c => _).congr fun _ => isMdl_iff

namespace IsMdl

variable {M : V} (h : IsMdl M)

include h

theorem tw_mem {x y : V} (hx : x ∈ M) (hy : y ∈ M) : tw x y ∈ M := h.omCl _ (isFunc_tw hx hy)

/-- Finitely many elements belong to one level. -/
theorem exists_lvl : ∀ {k : ℕ} (c : Fin k → V), (∀ i, c i ∈ M) → ∀ x, x ∈ M → ∃ Q, IsLvl M Q ∧ x ∈ Q ∧ ∀ i, c i ∈ Q
  | 0, _, _, x, hx => let ⟨Q, hQ, h1⟩ := h.lvl x hx; ⟨Q, hQ, h1, fun i => i.elim0⟩
  | k + 1, c, hc, x, hx => by
    obtain ⟨Q, hQ, h1, h2⟩ := exists_lvl (fun i => c i.castSucc) (fun i => hc _) _ (h.tw_mem hx (hc (Fin.last k)))
    have h3 := hQ.app_mem h1 (hQ.nat_mem empty_mem_omega)
    have h4 := hQ.app_mem h1 (hQ.nat_mem one_mem_omega)
    rw [app_tw_zero] at h3
    rw [app_tw_one] at h4
    exact ⟨Q, hQ, h3, Fin.lastCases h4 h2⟩

theorem sep_mem {k : ℕ} {P : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop} (hP : D0 P) {c : Fin k → V} (hc : ∀ i, c i ∈ M) {a : V} (ha : a ∈ M) :
    sep a (fun x => P ⟨V⟩ (Fin.snoc c x)) ∈ M := by
  obtain ⟨Q, hQ, h1, h2⟩ := h.exists_lvl c hc a ha
  exact h.trans _ hQ.mem _ (hQ.sep_mem hP h2 h1)

omit [IsZF V] h in
theorem _root_.SetModel.D0.snoc₂ {k m : ℕ} {R : ∀ A : ZModel.{u}, (Fin (k + 2) → A) → Prop} (hR : D0 R)
    {t : Fin k → ∀ A : ZModel.{u}, (Fin m → A) → A} (ht : ∀ i, Vr (t i)) {f g : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : Vr f) (hg : Vr g) :
    D0 fun A c => R A (Fin.snoc (Fin.snoc (fun i => t i A c) (f A c) : Fin (k + 1) → A) (g A c)) := by
  refine (hR.subst (t := Fin.snoc (Fin.snoc t f : Fin (k + 1) → _) g) (Fin.lastCases (by simpa using hg) fun i => ?_)).congr fun A c => ?_
  · refine iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases (by simp) (fun i => ?_) i
    refine Fin.lastCases (by simp) (fun i => by simp) i
  · rw [Fin.snoc_castSucc]
    exact Fin.lastCases (by simpa using hf) (fun i => by simpa using ht i) i

omit [IsZF V] h in
/-- The graph of the function that chooses, by `g`, an element `y ∈ b` with `R x y`. -/
theorem _root_.SetModel.D0.pickGraph {k : ℕ} {R : ∀ A : ZModel.{u}, (Fin (k + 2) → A) → Prop} (hR : D0 R) :
    D0 fun A (e : Fin (k + 5) → A) => ∃ x, x ∈ e (Fin.last k).castSucc.castSucc.castSucc.castSucc ∧
      ∃ y, y ∈ e (Fin.last (k + 1)).castSucc.castSucc.castSucc ∧ e (Fin.last _) = opair x y ∧ ∃ S, S ∈ e (Fin.last (k + 3)).castSucc ∧
        (∀ w, w ∈ S → w ∈ e (Fin.last (k + 1)).castSucc.castSucc.castSucc) ∧
        (∀ w, w ∈ e (Fin.last (k + 1)).castSucc.castSucc.castSucc →
          (w ∈ S ↔ R A (Fin.snoc (Fin.snoc (fun i => e i.castSucc.castSucc.castSucc.castSucc.castSucc) x : Fin (k + 1) → A) w))) ∧
        y = app (e (Fin.last (k + 2)).castSucc.castSucc) S := by
  refine .bex ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.and (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    (.bex ⟨_, fun _ _ => rfl⟩ (.and (.ball ⟨_, fun _ _ => rfl⟩ (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))
      (.and (.ball ⟨_, fun _ _ => rfl⟩ (.iff (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
        (hR.snoc₂ (fun i => ⟨i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc, fun _ _ => rfl⟩)
          ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))) (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))

/-- A model contains functions with a property that is given by a bounded formula. -/
theorem exists_fun {k : ℕ} {R : ∀ A : ZModel.{u}, (Fin (k + 2) → A) → Prop} (hR : D0 R) {c : Fin k → V} (hc : ∀ i, c i ∈ M) {a b : V}
    (ha : a ∈ M) (hb : b ∈ M) (hab : ∀ x, x ∈ a → ∃ y, y ∈ b ∧ R ⟨V⟩ (Fin.snoc (Fin.snoc c x : Fin (k + 1) → V) y)) :
    ∃ f, f ∈ M ∧ IsFunc f a b ∧ ∀ x, x ∈ a → R ⟨V⟩ (Fin.snoc (Fin.snoc c x : Fin (k + 1) → V) (app f x)) := by
  obtain ⟨Q, hQ, h1, h2⟩ := h.exists_lvl (Fin.snoc c a : Fin (k + 1) → V) (Fin.lastCases (by simpa using ha) fun i => by simpa using hc i) b hb
  have haQ : a ∈ Q := by simpa using h2 (Fin.last k)
  have hcQ : ∀ i, c i ∈ Q := fun i => by simpa using h2 i.castSucc
  obtain ⟨g, hg, hgQ, hg'⟩ := hQ.choice
  have hR' : ∀ {n : ℕ} {f₁ f₂ : (Fin n → V) → V}, DT f₁ → DT f₂ → DP fun d => R ⟨V⟩ (Fin.snoc (Fin.snoc c (f₁ d) : Fin (k + 1) → V) (f₂ d)) := by
    intro n f₁ f₂ hf₁ hf₂
    obtain ⟨φ, -, hφ⟩ := hR
    refine ((DP.of_formula φ).subst (t := Fin.snoc (Fin.snoc (fun i _ => c i) f₁ : Fin (k + 1) → _) f₂) fun i => ?_).congr fun d => ?_
    · refine Fin.lastCases (by simpa using hf₂) (fun i => ?_) i
      rw [Fin.snoc_castSucc]
      exact Fin.lastCases (by simpa using hf₁) (fun i => by simpa using DT.const (c i)) i
    · rw [hφ]
      refine iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases (by simp) (fun i => ?_) i
      refine Fin.lastCases (by simp) (fun i => by simp) i
  let S : V → V := fun x => sep b fun y => R ⟨V⟩ (Fin.snoc (Fin.snoc c x : Fin (k + 1) → V) y)
  have hS : ∀ x y, y ∈ S x ↔ y ∈ b ∧ R ⟨V⟩ (Fin.snoc (Fin.snoc c x : Fin (k + 1) → V) y) := fun x y => mem_sep (hR' (.const x) (.var 0))
  have hSQ : ∀ x, x ∈ a → S x ∈ Q := fun x hx =>
    hQ.sep_mem hR (c := (Fin.snoc c x : Fin (k + 1) → V)) (Fin.lastCases (by simpa using hQ.trans _ haQ x hx) fun i => by simpa using hcQ i) h1
  have hSg : ∀ x, x ∈ a → app g (S x) ∈ S x := fun x hx => hg' _ (hSQ x hx) (by
    obtain ⟨y, hy⟩ := hab x hx
    exact fun h0 => notMem_empty y (h0 ▸ (hS x y).2 hy))
  have hDS : DT fun d : Fin 1 → V => app g (S (d 0)) := .app (.const g) (.sep (.const b) (hR' (.var _) (.var _)))
  have hF : IsFunc (lam a fun x => app g (S x)) a b := (isFn_lam a hDS).isFunc fun x hx => by
    rw [app_lam hx hDS]; exact ((hS _ _).1 (hSg x hx)).1
  refine ⟨_, ?_, hF, fun x hx => by rw [app_lam hx hDS]; exact ((hS _ _).1 (hSg x hx)).2⟩
  have h3 := h.sep_mem hR.pickGraph (c := (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc c a : Fin (k + 1) → V) b : Fin (k + 2) → V) g : Fin (k + 3) → V) Q :
    Fin (k + 4) → V)) (Fin.lastCases (by simpa using hQ.mem) fun i => by
      rw [Fin.snoc_castSucc]
      refine Fin.lastCases (by simpa using hg) (fun i => ?_) i
      rw [Fin.snoc_castSucc]
      refine Fin.lastCases (by simpa using hb) (fun i => ?_) i
      rw [Fin.snoc_castSucc]
      exact Fin.lastCases (by simpa using ha) (fun i => by simpa using hc i) i) (h.trans _ hQ.mem _ (hQ.prod_mem haQ h1))
  convert h3 using 1
  refine SetModel.ext fun p => ?_
  rw [mem_sep (hR.pickGraph.dp_snoc _), mem_lam hDS]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h4 := (hS _ _).1 (hSg x hx)
    exact ⟨opair_mem_prod.2 ⟨hx, h4.1⟩, x, hx, _, h4.1, rfl, S x, hSQ x hx, fun w hw => ((hS x w).1 hw).1,
      fun w hw => (hS x w).trans (and_iff_right hw), rfl⟩
  · rintro ⟨-, x, hx, y, -, rfl, S', -, h4, h5, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [show S' = S x from SetModel.ext fun w => ⟨fun hw => (hS x w).2 ⟨h4 w hw, (h5 w (h4 w hw)).1 hw⟩,
      fun hw => (h5 w ((hS x w).1 hw).1).2 ((hS x w).1 hw).2⟩]

end IsMdl

/-! ### Rank-initial segments of the universe -/

theorem SmallCard.omCl_Vs {θ : V} (hθ : SmallCard θ) : OmCl (Vs θ) := fun s hs => by
  have hl := hθ.1.1
  obtain ⟨β, hβ, h1⟩ := hθ.bounded hθ.omega_lt (F := fun i => rk (app s i)) (by prove_def) fun i hi => (SetModel.mem_Vs hl.1).1 (hs.app_mem hi)
  refine isTrans_mem_Vs hl (fun p hp => ?_) (prod_mem_Vs hl (ord_mem_Vs hl hθ.2.1) (Vs_mem_Vs hl hβ))
  obtain ⟨i, x, hi, -, rfl⟩ := mem_prod.1 (hs.1 p hp)
  rw [(hs.opair_mem_iff hi).1 hp]
  exact mem_prod.2 ⟨i, _, hi, (SetModel.mem_Vs (hl.1.mem hβ)).2 (h1 i hi), rfl⟩

end ZF

section ZFC

variable [IsZFC V]

theorem isLvl_Vs {θ η : V} (hθ : IsLim θ) (hη : IsLim η) (hω : omega ∈ η) (h : η ∈ θ) : IsLvl (Vs θ) (Vs η) := by
  have hQ := Vs_mem_Vs hθ h
  have hωθ : Vs (omega : V) ∈ Vs θ := isTrans_Vs hθ.1 _ hQ _ (Vs_mem_Vs hη hω)
  have hsub : ∀ {x y : V}, x ⊆ y → y ∈ Vs θ → x ∈ Vs θ := fun h1 h2 => isTrans_mem_Vs hθ h1 h2
  have hF : FinSeq (Vs η) ∈ Vs θ := hsub (fun s hs => mem_power.2 (let ⟨k, hk, h1⟩ := mem_FinSeq.1 hs; fun p hp => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h1.1 p hp)
    exact mem_prod.2 ⟨a, b, isOrd_omega.1 k hk a ha, hb, rfl⟩ : s ⊆ prod omega (Vs η)))
      (power_mem_Vs hθ (prod_mem_Vs hθ (ord_mem_Vs hθ (hθ.1.trans hω h)) hQ))
  have hT := isTrans_Vs hη.1
  have hW := hsub (x := prod (Vs omega) (power (FinSeq (Vs η)))) (Subset.refl _) (prod_mem_Vs hθ hωθ (power_mem_Vs hθ hF))
  refine isLvl_iff.2 ⟨hQ, hF, hsub ((isFn_lam _).isFunc (y := power (FinSeq (Vs η))) fun c hc => by
      rw [app_lam hc]; exact mem_power.2 (Sat_subset _ _)).1 hW, hsub ((isFn_lam _).isFunc (y := Vs η) fun x hx => by
        rw [app_lam hx]; exact ord_mem_Vs hη ((SetModel.mem_Vs hη.1).1 hx)).1 (prod_mem_Vs hθ hQ hQ),
      fun x hx => ord_mem_Vs hη ((SetModel.mem_Vs hη.1).1 hx),
      ⟨hT, Vs_mem_Vs hη hω, ord_mem_Vs hη hω, fun x hx y hy => ⟨_, upair_mem_Vs hη hx hy, rfl⟩,
        fun x hx => ⟨_, sUnion_mem_Vs hη hx, fun y hy w hw => mem_sUnion.2 ⟨y, hy, hw⟩, fun w hw => mem_sUnion.1 hw⟩,
        fun x hx => ⟨_, power_mem_Vs hη hx, fun y hy => mem_power.1 hy, fun y _ hy => mem_power.2 hy⟩, fun x hx => ?_⟩, fun a ha c hc s hs => ?_, ?_,
      fun y hy hyQ ⟨x, hx, h1⟩ => ?_⟩
  · obtain ⟨α, hα, hx⟩ := mem_Vs'.1 hx
    have h1 := hη.2.2 _ hα
    exact ⟨_, Vs_mem_Vs hη h1, by rw [Vs_succ (hη.1.mem hα)]; exact mem_power.2 hx, isTrans_Vs (hη.1.mem h1)⟩
  · refine ⟨sep a fun x => snoc s x ∈ Sat (Vs η) c, isTrans_mem_Vs hη (fun z hz => ((mem_sep).1 hz).1) ha, fun x hx => ?_, fun x hx ⟨t, _, h2, h3⟩ => ?_⟩
    · obtain ⟨h1, h2⟩ := (mem_sep).1 hx
      exact ⟨h1, _, snoc_mem_FinSeq hs (hT a ha x h1), (snocW_iff hs).2 rfl, by rwa [app_lam hc]⟩
    · rw [app_lam hc, (snocW_iff hs).1 h2] at h3
      exact (mem_sep).2 ⟨hx, h3⟩
  · classical
    obtain ⟨g, hg⟩ := exists_choice (Vs η)
    have h0 : (∅ : V) ∈ Vs η := ord_mem_Vs hη (empty_mem_lim hη)
    have h1 : ∀ x, x ∈ Vs η → sUnion (sep (Vs η) fun y => y = app g x ∧ x ≠ ∅) = if x = ∅ then ∅ else app g x := fun x hx => by
      split_ifs with h2
      · refine eq_empty_iff.2 fun z hz => ?_
        obtain ⟨y, hy, -⟩ := mem_sUnion.1 hz
        exact ((mem_sep).1 hy).2.2 h2
      · refine SetModel.ext fun z => mem_sUnion.trans ⟨fun ⟨y, hy, hz⟩ => ((mem_sep).1 hy).2.1 ▸ hz, fun hz => ?_⟩
        exact ⟨_, (mem_sep).2 ⟨hT x hx _ (hg x (hT x hx) h2), rfl, h2⟩, hz⟩
    have h2 : IsFunc (lam (Vs η) fun x => sUnion (sep (Vs η) fun y => y = app g x ∧ x ≠ ∅)) (Vs η) (Vs η) := (isFn_lam _).isFunc fun x hx => by
      rw [app_lam hx, h1 x hx]
      split_ifs with h2
      · exact h0
      · exact hT x hx _ (hg x (hT x hx) h2)
    refine ⟨_, hsub h2.1 (prod_mem_Vs hθ hQ hQ), h2, fun x hx ⟨y, hy, _⟩ => ?_⟩
    have hx0 : x ≠ ∅ := nonempty_iff.2 ⟨y, hy⟩
    rw [app_lam hx, h1 x hx, ite_eq_right hx0]
    exact ⟨_, hg x (hT x hx) hx0, rfl⟩
  · refine (SetModel.mem_Vs hη.1).2 ((isOrd_rk y).mem_of_subset_of_mem hη.1 (rk_subset (isOrd_rk x) fun z hz => ?_) ((SetModel.mem_Vs hη.1).1 hx))
    have := h1 z hz
    rwa [app_lam (hyQ z hz), app_lam hx] at this

/-- For an uncountable regular cardinal `θ`, the elements of `V_θ` belong to levels `V_η` with `η < θ`. -/
theorem SmallCard.exists_lvl {θ x : V} (hθ : SmallCard θ) (hx : x ∈ Vs θ) :
    ∃ η, η ∈ θ ∧ IsLim η ∧ omega ∈ η ∧ x ∈ Vs η ∧ IsLvl (Vs θ) (Vs η) := by
  have hl := hθ.1.1
  have hx' := (SetModel.mem_Vs hl.1).1 hx
  obtain ⟨η, hη, hηl, h1, -⟩ := hθ.exists_isLim (hl.1.union_mem hx' hθ.2.1)
  have hO := hηl.1
  have h2 : rk x ∈ η := (isOrd_rk x).mem_of_subset_of_mem hO (fun z hz => mem_union.2 (.inl hz)) h1
  have h3 : omega ∈ η := isOrd_omega.mem_of_subset_of_mem hO (fun z hz => mem_union.2 (.inr hz)) h1
  exact ⟨η, hη, hηl, h3, (SetModel.mem_Vs hO).2 h2, isLvl_Vs hl hηl h3 hη⟩

/-- `V_θ` is a model for an uncountable regular cardinal `θ`. -/
theorem SmallCard.isMdl {θ : V} (hθ : SmallCard θ) : IsMdl (Vs θ) :=
  ⟨isTrans_Vs hθ.isOrd, hθ.omCl_Vs, fun _ hx => let ⟨_, _, _, _, h1, h2⟩ := hθ.exists_lvl hx; ⟨_, h2, h1⟩⟩

end ZFC

end SetModel
