module

public import UltimateL.Basic.Determinacy.Extenders

/-!
# Set models with levels

The models of an iteration tree are transitive sets `M` with these properties.

* `IsLvl M Q`: the set `Q ∈ M` is a level of `M`. It is transitive, contains the sets of `M` that are included in its elements, satisfies
  Zermelo set theory (`IsLvl.isZT`), and its satisfaction relation and a choice function for it belong to `M`. For `M = V_θ`, the sets
  `V_η` for limit ordinals `η` with `ω < η < θ` are levels.
* `IsMdl M`: `M` is transitive, closed under sequences of length `ω`, and each of its elements belongs to a level.
* `IsMdl.sep_mem`, `IsMdl.exists_fun`: a model contains the sets and the functions that are defined by bounded formulas.
* `SmallCard.isMdl`: `V_θ` is a model for an uncountable regular cardinal `θ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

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

/-- `Q` is a level of `M`. -/
structure IsLvl (M Q : V) : Prop where
  mem : Q ∈ M
  trans : IsTrans Q
  codes : Vs omega ∈ Q
  nat : omega ∈ Q
  full : ∀ x, x ∈ Q → ∀ y, y ∈ M → y ⊆ x → y ∈ Q
  pair : ∀ x, x ∈ Q → ∀ y, y ∈ Q → upair x y ∈ Q
  union : ∀ x, x ∈ Q → sUnion x ∈ Q
  pow : ∀ x, x ∈ Q → power x ∩ Q ∈ Q
  tc : ∀ x, x ∈ Q → ∃ t, t ∈ Q ∧ x ∈ t ∧ IsTrans t
  dfn : ∀ a, a ∈ Q → ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq Q → sep a (fun x => snoc s x ∈ Sat Q c) ∈ M
  sat : lam (Vs omega) (Sat Q) ∈ M
  choice : ∃ g, g ∈ M ∧ IsFunc g Q Q ∧ ∀ x, x ∈ Q → x ≠ ∅ → app g x ∈ x

theorem isLvl_iff {M Q : V} : IsLvl M Q ↔ (Q ∈ M ∧ IsTrans Q ∧ Vs omega ∈ Q ∧ omega ∈ Q ∧ (∀ x, x ∈ Q → ∀ y, y ∈ M → y ⊆ x → y ∈ Q) ∧
    (∀ x, x ∈ Q → ∀ y, y ∈ Q → upair x y ∈ Q) ∧ (∀ x, x ∈ Q → sUnion x ∈ Q) ∧ (∀ x, x ∈ Q → power x ∩ Q ∈ Q)) ∧
    (∀ x, x ∈ Q → ∃ t, t ∈ Q ∧ x ∈ t ∧ IsTrans t) ∧
    (∀ a, a ∈ Q → ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq Q → sep a (fun x => snoc s x ∈ Sat Q c) ∈ M) ∧
    lam (Vs omega) (Sat Q) ∈ M ∧ ∃ g, g ∈ M ∧ IsFunc g Q Q ∧ ∀ x, x ∈ Q → x ≠ ∅ → app g x ∈ x :=
  ⟨fun h => ⟨⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩, h.9, h.10, h.11, h.12⟩, fun ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9, h10, h11, h12⟩ =>
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

@[defn] protected theorem DP.isLvl {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsLvl (f c) (g c) :=
  (by prove_def : DP fun c => _).congr fun _ => isLvl_iff

namespace IsLvl

variable {M Q : V} (h : IsLvl M Q)

include h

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
    refine ⟨⟨_, h.full a a.2 _ (h.dfn a a.2 _ (code_mem_Vs φ) _ (sq_mem_FinSeq (c := fun i => (d i : V)) fun i => (d i).2))
      fun z hz => ((mem_sep).1 hz).1⟩, fun x => (hext (P := fun z => z ∈ (a : V) ∧ snoc (sq fun i => (d i : V)) z ∈ Sat Q (code φ))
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

end IsLvl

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

omit [IsZFC V] h in
theorem _root_.SetModel.D0.snoc₂ {k m : ℕ} {R : ∀ A : ZModel.{u}, (Fin (k + 2) → A) → Prop} (hR : D0 R)
    {t : Fin k → ∀ A : ZModel.{u}, (Fin m → A) → A} (ht : ∀ i, Vr (t i)) {f g : ∀ A : ZModel.{u}, (Fin m → A) → A} (hf : Vr f) (hg : Vr g) :
    D0 fun A c => R A (Fin.snoc (Fin.snoc (fun i => t i A c) (f A c) : Fin (k + 1) → A) (g A c)) := by
  refine (hR.subst (t := Fin.snoc (Fin.snoc t f : Fin (k + 1) → _) g) (Fin.lastCases (by simpa using hg) fun i => ?_)).congr fun A c => ?_
  · refine iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.lastCases (by simp) (fun i => ?_) i
    refine Fin.lastCases (by simp) (fun i => by simp) i
  · rw [Fin.snoc_castSucc]
    exact Fin.lastCases (by simpa using hf) (fun i => by simpa using ht i) i

omit [IsZFC V] h in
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

theorem isLvl_Vs {θ η : V} (hθ : IsLim θ) (hη : IsLim η) (hω : omega ∈ η) (h : η ∈ θ) : IsLvl (Vs θ) (Vs η) := by
  have hQ := Vs_mem_Vs hθ h
  have hωθ : Vs (omega : V) ∈ Vs θ := isTrans_Vs hθ.1 _ hQ _ (Vs_mem_Vs hη hω)
  have hsub : ∀ {x y : V}, x ⊆ y → y ∈ Vs θ → x ∈ Vs θ := fun h1 h2 => isTrans_mem_Vs hθ h1 h2
  have hF : FinSeq (Vs η) ∈ Vs θ := hsub (fun s hs => mem_power.2 (let ⟨k, hk, h1⟩ := mem_FinSeq.1 hs; fun p hp => by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (h1.1 p hp)
    exact mem_prod.2 ⟨a, b, isOrd_omega.1 k hk a ha, hb, rfl⟩ : s ⊆ prod omega (Vs η)))
      (power_mem_Vs hθ (prod_mem_Vs hθ (ord_mem_Vs hθ (hθ.1.trans hω h)) hQ))
  refine { mem := hQ, trans := isTrans_Vs hη.1, codes := Vs_mem_Vs hη hω, nat := ord_mem_Vs hη hω,
           full := fun x hx y _ hyx => isTrans_mem_Vs hη hyx hx, pair := fun x hx y hy => upair_mem_Vs hη hx hy, union := fun x hx => sUnion_mem_Vs hη hx,
           pow := fun x hx => isTrans_mem_Vs hη (fun z hz => (mem_inter.1 hz).1) (power_mem_Vs hη hx), tc := fun x hx => ?_,
           dfn := fun a ha c _ s _ => hsub (fun z hz => ((mem_sep).1 hz).1) (isTrans_Vs hθ.1 _ hQ a ha), sat := ?_, choice := ?_ }
  · obtain ⟨α, hα, hx⟩ := mem_Vs'.1 hx
    have h1 := hη.2.2 _ hα
    exact ⟨_, Vs_mem_Vs hη h1, by rw [Vs_succ (hη.1.mem hα)]; exact mem_power.2 hx, isTrans_Vs (hη.1.mem h1)⟩
  · refine hsub ((isFn_lam _).isFunc (y := power (FinSeq (Vs η))) fun c hc => ?_).1 (prod_mem_Vs hθ hωθ (power_mem_Vs hθ hF))
    rw [app_lam hc]; exact mem_power.2 (Sat_subset _ _)
  · classical
    obtain ⟨g, hg⟩ := exists_choice (Vs η)
    have hT := isTrans_Vs hη.1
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
    refine ⟨_, hsub h2.1 (prod_mem_Vs hθ hQ hQ), h2, fun x hx hx0 => ?_⟩
    rw [app_lam hx, h1 x hx, ite_eq_right hx0]
    exact hg x (hT x hx) hx0

theorem SmallCard.omCl_Vs {θ : V} (hθ : SmallCard θ) : OmCl (Vs θ) := fun s hs => by
  have hl := hθ.1.1
  obtain ⟨β, hβ, h1⟩ := hθ.bounded hθ.omega_lt (F := fun i => rk (app s i)) (by prove_def) fun i hi => (SetModel.mem_Vs hl.1).1 (hs.app_mem hi)
  refine isTrans_mem_Vs hl (fun p hp => ?_) (prod_mem_Vs hl (ord_mem_Vs hl hθ.2.1) (Vs_mem_Vs hl hβ))
  obtain ⟨i, x, hi, -, rfl⟩ := mem_prod.1 (hs.1 p hp)
  rw [(hs.opair_mem_iff hi).1 hp]
  exact mem_prod.2 ⟨i, _, hi, (SetModel.mem_Vs (hl.1.mem hβ)).2 (h1 i hi), rfl⟩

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

end SetModel
